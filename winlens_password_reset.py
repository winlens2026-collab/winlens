"""
WinLens Studio — Automated "Forgot Password" Email Reset Router (FastAPI)
Zero extra pip dependencies (uses `requests` + stdlib + existing `bcrypt` & `psycopg2`).

Supports either free email provider (₹0 forever):
- Resend API (recommended): 3,000 emails/mo (100/day) -> set RESEND_API_KEY
- Brevo API  (backup):      300 emails/day           -> set BREVO_API_KEY

Environment variables (backend server only — NEVER commit to GitHub):
    RESEND_API_KEY=re_xxxxxxxxx            # or BREVO_API_KEY=xkeysib-xxxx
    RESET_FROM_EMAIL=WinLens Studio <support@winlens.online>
    RESET_BASE_URL=https://winlens.online

Security:
- Stores ONLY SHA-256 hash of one-time reset token (never plain token in DB).
- 15-minute expiry, single-use (`used = TRUE`), prior unused tokens invalidated.
- Per-IP (5/10min) and per-email (3/10min) rate limiting.
- Generic response on /forgot-password + BackgroundTasks email sending prevents email enumeration & timing leaks.
- Updates `studios.password` using existing `bcrypt` hashing and bumps `password_changed_at` to revoke old JWTs.
"""
from __future__ import annotations

import asyncio
import hashlib
import html as html_lib
import logging
import os
import re
import secrets
import threading
import time
from collections import deque
from datetime import datetime, timedelta, timezone
from typing import Any, Callable, Deque, Dict, Optional

import requests
from fastapi import APIRouter, BackgroundTasks, HTTPException, Request
from pydantic import BaseModel, Field

logger = logging.getLogger("winlens.password_reset")

router = APIRouter(prefix="/api/auth", tags=["Password Reset"])

# Injected from main.py during setup (avoids circular imports)
_get_db_conn: Optional[Callable[[], Any]] = None
_hash_password: Optional[Callable[[str], str]] = None
_reserve_email_fn: Optional[Callable[[str, int], bool]] = None
_refund_email_fn: Optional[Callable[[str], Any]] = None

TOKEN_TTL_MINUTES = 15
DAILY_RESET_EMAIL_CAP = 15
_daily_reset_cap = DAILY_RESET_EMAIL_CAP
IP_LIMIT_MAX = 5
EMAIL_LIMIT_MAX = 3
LIMIT_WINDOW_SECONDS = 600  # 10 minutes

_rate_lock = threading.Lock()
_ip_buckets: Dict[str, Deque[float]] = {}
_email_buckets: Dict[str, Deque[float]] = {}

_EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")
_table_ready = False
_table_lock = threading.Lock()


def configure_password_reset(
    get_db_connection_fn: Callable[[], Any],
    hash_password_fn: Callable[[str], str],
    reserve_email_fn: Optional[Callable[[str, int], bool]] = None,
    refund_email_fn: Optional[Callable[[str], Any]] = None,
    daily_resend_cap: int = DAILY_RESET_EMAIL_CAP,
) -> None:
    """Bind main.py's existing DB pool, bcrypt hasher, and optional daily email quota hooks."""
    global _get_db_conn, _hash_password, _reserve_email_fn, _refund_email_fn, _daily_reset_cap
    _get_db_conn = get_db_connection_fn
    _hash_password = hash_password_fn
    _reserve_email_fn = reserve_email_fn
    _refund_email_fn = refund_email_fn
    _daily_reset_cap = max(1, int(daily_resend_cap or DAILY_RESET_EMAIL_CAP))


def _ensure_table() -> None:
    global _table_ready
    if _table_ready or _get_db_conn is None:
        return
    with _table_lock:
        if _table_ready:
            return
        conn = _get_db_conn()
        try:
            cur = conn.cursor()
            cur.execute(
                """
                CREATE TABLE IF NOT EXISTS password_reset_tokens (
                    id SERIAL PRIMARY KEY,
                    studio_id TEXT NOT NULL,
                    email TEXT NOT NULL,
                    token_hash TEXT UNIQUE NOT NULL,
                    expires_at TIMESTAMPTZ NOT NULL,
                    used BOOLEAN NOT NULL DEFAULT FALSE,
                    created_at TIMESTAMPTZ NOT NULL DEFAULT CURRENT_TIMESTAMP
                )
                """
            )
            cur.execute(
                "CREATE INDEX IF NOT EXISTS idx_prt_email ON password_reset_tokens (email)"
            )
            conn.commit()
            try:
                cur.execute("ALTER TABLE studios ADD COLUMN IF NOT EXISTS password_changed_at TIMESTAMPTZ")
                conn.commit()
            except Exception as col_exc:
                conn.rollback()
                logger.warning("password_changed_at column check skipped: %s", col_exc)
            cur.close()
            _table_ready = True
        finally:
            conn.close()


def _get_client_ip(request: Request) -> str:
    cf_ip = request.headers.get("CF-Connecting-IP")
    if cf_ip:
        return cf_ip.strip()
    fwd = request.headers.get("X-Forwarded-For")
    if fwd:
        return fwd.split(",")[0].strip()
    x_real = request.headers.get("X-Real-IP")
    if x_real:
        return x_real.strip()
    return request.client.host if (request.client and request.client.host) else "unknown"


def _allow_hit(buckets: Dict[str, Deque[float]], key: str, max_hits: int) -> bool:
    now = time.monotonic()
    cutoff = now - LIMIT_WINDOW_SECONDS
    with _rate_lock:
        if len(buckets) > 1000:
            stale_keys = [k for k, v in buckets.items() if not v or v[-1] < cutoff]
            for k in stale_keys:
                buckets.pop(k, None)
        q = buckets.setdefault(key, deque())
        while q and q[0] < cutoff:
            q.popleft()
        if len(q) >= max_hits:
            return False
        q.append(now)
        return True


def _hash_token(raw_token: str) -> str:
    return hashlib.sha256(raw_token.encode("utf-8")).hexdigest()


def _provider_name() -> str:
    if os.getenv("RESEND_API_KEY", "").strip():
        return "resend"
    if os.getenv("BREVO_API_KEY", "").strip():
        return "brevo"
    return "unconfigured"


def _build_reset_email_html(studio_name: str, reset_url: str) -> str:
    safe_name = html_lib.escape(studio_name or "Studio Owner")
    safe_url = html_lib.escape(reset_url, quote=True)
    return f"""
    <div style="font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif;max-width:520px;margin:0 auto;background:#ffffff;border:1px solid #e2e8f0;border-radius:14px;overflow:hidden;">
      <div style="background:#0f172a;padding:20px 24px;border-bottom:3px solid #c9922a;">
        <span style="color:#ffffff;font-size:18px;font-weight:800;letter-spacing:0.4px;">Win<span style="color:#e5b84f;">Lens</span> Studio</span>
      </div>
      <div style="padding:26px 24px;color:#0f172a;line-height:1.55;">
        <h2 style="margin:0 0 10px;font-size:20px;">Reset your password</h2>
        <p style="margin:0 0 14px;font-size:14.5px;color:#334155;">Hi {safe_name},</p>
        <p style="margin:0 0 20px;font-size:14.5px;color:#334155;">
          We received a request to reset your WinLens Studio password. Click the button below to choose a new password. This link expires in <strong>{TOKEN_TTL_MINUTES} minutes</strong> and works only once.
        </p>
        <div style="text-align:center;margin:24px 0;">
          <a href="{safe_url}" style="display:inline-block;background:#c9922a;color:#0f172a;text-decoration:none;font-weight:700;font-size:14.5px;padding:12px 24px;border-radius:10px;">
            Reset Password →
          </a>
        </div>
        <p style="margin:18px 0 8px;font-size:12.5px;color:#64748b;">
          If the button doesn't open, copy and paste this link into your browser:<br>
          <a href="{safe_url}" style="color:#a37320;word-break:break-all;">{safe_url}</a>
        </p>
        <p style="margin:14px 0 0;font-size:12.5px;color:#64748b;">
          Didn't request this? You can safely ignore this email — your password won't change.
        </p>
      </div>
      <div style="background:#f8fafc;padding:12px 24px;text-align:center;font-size:11.5px;color:#64748b;border-top:1px solid #e2e8f0;">
        WinLens Studio · <a href="mailto:support@winlens.online" style="color:#a37320;text-decoration:none;">support@winlens.online</a>
      </div>
    </div>
    """.strip()


def _send_reset_email_sync(to_email: str, studio_name: str, reset_url: str) -> bool:
    subject = "Reset your WinLens Studio password"
    html = _build_reset_email_html(studio_name, reset_url)
    text_body = (
        f"Hi {studio_name or 'Studio Owner'},\n\n"
        f"Reset your WinLens Studio password using this link (expires in {TOKEN_TTL_MINUTES} minutes):\n"
        f"{reset_url}\n\n"
        f"If you did not request this, ignore this email."
    )

    from_full = os.getenv("RESET_FROM_EMAIL", "WinLens Studio <support@winlens.online>").strip()
    resend_key = os.getenv("RESEND_API_KEY", "").strip()
    brevo_key = os.getenv("BREVO_API_KEY", "").strip()

    # 1) Try Resend first (respecting shared daily_email_quota when configured)
    if resend_key:
        reserved = False
        if _reserve_email_fn is not None:
            try:
                reserved = bool(_reserve_email_fn("password_reset", _daily_reset_cap))
            except Exception as q_exc:
                logger.warning("Password reset quota check error: %s", q_exc)
                reserved = False
        else:
            reserved = True

        if reserved:
            try:
                r = requests.post(
                    "https://api.resend.com/emails",
                    headers={
                        "Authorization": f"Bearer {resend_key}",
                        "Content-Type": "application/json",
                    },
                    json={
                        "from": from_full,
                        "to": [to_email],
                        "subject": subject,
                        "html": html,
                        "text": text_body,
                    },
                    timeout=10,
                )
                if 200 <= r.status_code < 300:
                    return True
                logger.warning(
                    "Resend password reset failed HTTP %s: %s",
                    r.status_code,
                    (r.text or "")[:200],
                )
            except Exception as exc:
                logger.warning("Resend password reset request error: %s", exc)

            # Reached only when Resend failed -> refund reserved daily quota
            if _refund_email_fn is not None:
                try:
                    _refund_email_fn("password_reset")
                except Exception as r_exc:
                    logger.warning("Password reset quota refund error: %s", r_exc)
        else:
            logger.warning(
                "Resend password_reset daily quota cap (%s) reached; attempting backup provider.",
                _daily_reset_cap,
            )

    # 2) Fallback to Brevo if configured
    if brevo_key:
        match = re.match(r"^(.*)<([^>]+)>$", from_full)
        if match:
            sender_name = match.group(1).strip().strip('"').strip("'") or "WinLens Studio"
            sender_email = match.group(2).strip() or "support@winlens.online"
        else:
            sender_name = "WinLens Studio"
            sender_email = from_full or "support@winlens.online"
        try:
            r = requests.post(
                "https://api.brevo.com/v3/smtp/email",
                headers={
                    "api-key": brevo_key,
                    "Content-Type": "application/json",
                },
                json={
                    "sender": {"name": sender_name, "email": sender_email},
                    "to": [{"email": to_email}],
                    "subject": subject,
                    "htmlContent": html,
                    "textContent": text_body,
                },
                timeout=10,
            )
            if 200 <= r.status_code < 300:
                return True
            logger.warning(
                "Brevo password reset failed HTTP %s: %s",
                r.status_code,
                (r.text or "")[:200],
            )
        except Exception as exc:
            logger.warning("Brevo password reset request error: %s", exc)

    logger.warning("All configured email providers failed for password reset to %s", to_email)
    return False


# ---------------------------------------------------------------------------
# Pydantic Models
# ---------------------------------------------------------------------------
class ForgotPasswordRequest(BaseModel):
    email: str = Field(..., min_length=1, max_length=256)


def _validate_strong_password(password: str) -> None:
    if len(password) < 8:
        raise HTTPException(status_code=400, detail="Password must be at least 8 characters long.")
    if not re.search(r"[A-Z]", password):
        raise HTTPException(status_code=400, detail="Password must include at least 1 capital letter (A-Z).")
    if not re.search(r"[0-9]", password):
        raise HTTPException(status_code=400, detail="Password must include at least 1 number (0-9).")
    if not re.search(r"[^A-Za-z0-9]", password):
        raise HTTPException(status_code=400, detail="Password must include at least 1 special character (!@#$%&*).")


class ResetPasswordRequest(BaseModel):
    token: str = Field(..., min_length=1, max_length=256)
    new_password: str = Field(..., min_length=1, max_length=256)


# ---------------------------------------------------------------------------
# Endpoints
# ---------------------------------------------------------------------------
@router.get("/reset-health")
async def reset_health() -> Dict[str, Any]:
    backup = (
        "brevo"
        if (os.getenv("RESEND_API_KEY", "").strip() and os.getenv("BREVO_API_KEY", "").strip())
        else None
    )
    return {
        "status": "ok",
        "email_provider": _provider_name(),
        "backup_provider": backup,
        "quota_shared": _reserve_email_fn is not None,
        "token_ttl_minutes": TOKEN_TTL_MINUTES,
    }


@router.post("/forgot-password")
async def forgot_password(
    body: ForgotPasswordRequest,
    request: Request,
    background_tasks: BackgroundTasks,
) -> Dict[str, str]:
    if _get_db_conn is None or _hash_password is None:
        raise HTTPException(status_code=503, detail="Password reset is not configured yet.")

    ip = _get_client_ip(request)
    if not _allow_hit(_ip_buckets, ip, IP_LIMIT_MAX):
        raise HTTPException(status_code=429, detail="Too many requests. Please wait 10 minutes and try again.")

    email = body.email.strip().lower()
    if not _EMAIL_RE.match(email):
        raise HTTPException(status_code=400, detail="Please enter a valid email address.")

    generic_msg = "If an account exists for that email, a password reset link has been sent."

    if not _allow_hit(_email_buckets, email, EMAIL_LIMIT_MAX):
        # Return generic success so rate limit doesn't leak whether email exists
        return {"message": generic_msg}

    if _provider_name() == "unconfigured":
        raise HTTPException(
            status_code=503,
            detail="Automated email reset is being activated. Please email support@winlens.online for now.",
        )

    await asyncio.to_thread(_ensure_table)

    def _create_token_if_exists() -> Optional[tuple]:
        conn = _get_db_conn()
        try:
            cur = conn.cursor()
            cur.execute("SELECT id, name, email FROM studios WHERE LOWER(email) = %s FOR UPDATE", (email,))
            row = cur.fetchone()
            if not row:
                cur.close()
                return None
            studio_id, studio_name, real_email = row[0], row[1] or "", row[2] or email
            raw_token = secrets.token_urlsafe(32)
            token_hash = _hash_token(raw_token)
            expires_at = datetime.now(timezone.utc) + timedelta(minutes=TOKEN_TTL_MINUTES)

            # Invalidate previous unused tokens for this studio
            cur.execute(
                "UPDATE password_reset_tokens SET used = TRUE WHERE studio_id = %s AND used = FALSE",
                (studio_id,),
            )
            cur.execute(
                """
                INSERT INTO password_reset_tokens (studio_id, email, token_hash, expires_at, used)
                VALUES (%s, %s, %s, %s, FALSE)
                """,
                (studio_id, real_email.lower(), token_hash, expires_at),
            )
            conn.commit()

            # Best-effort cleanup of already-used or expired (>1h buffer) tokens
            try:
                cur.execute(
                    "DELETE FROM password_reset_tokens "
                    "WHERE used = TRUE OR expires_at < NOW() - INTERVAL '1 hour'"
                )
                conn.commit()
            except Exception as cleanup_exc:
                try:
                    conn.rollback()
                except Exception:
                    pass
                logger.warning("Password reset token cleanup skipped: %s", cleanup_exc)
            cur.close()
            return (real_email, studio_name, raw_token)
        finally:
            conn.close()

    found = await asyncio.to_thread(_create_token_if_exists)
    if found:
        real_email, studio_name, raw_token = found
        base_url = os.getenv("RESET_BASE_URL", "https://winlens.online").rstrip("/")
        reset_url = f"{base_url}/?reset_token={raw_token}"
        background_tasks.add_task(_send_reset_email_sync, real_email, studio_name, reset_url)

    return {"message": generic_msg}


@router.post("/reset-password")
async def reset_password(body: ResetPasswordRequest, request: Request) -> Dict[str, str]:
    if _get_db_conn is None or _hash_password is None:
        raise HTTPException(status_code=503, detail="Password reset is not configured yet.")

    ip = _get_client_ip(request)
    if not _allow_hit(_ip_buckets, f"reset:{ip}", IP_LIMIT_MAX * 2):
        raise HTTPException(status_code=429, detail="Too many attempts. Please wait a few minutes.")

    raw_token = body.token.strip()
    if len(raw_token) < 20:
        raise HTTPException(status_code=400, detail="This reset link is invalid or has expired. Please request a new one.")
    new_pwd = body.new_password
    _validate_strong_password(new_pwd)

    await asyncio.to_thread(_ensure_table)
    token_hash = _hash_token(raw_token)
    if len(new_pwd.encode("utf-8")) > 72:
        raise HTTPException(status_code=400, detail="Password must be 72 characters or fewer.")
    new_hash = await asyncio.to_thread(_hash_password, new_pwd)

    def _consume_token_and_update() -> bool:
        conn = _get_db_conn()
        try:
            cur = conn.cursor()
            cur.execute(
                """
                UPDATE password_reset_tokens
                SET used = TRUE
                WHERE token_hash = %s
                  AND used = FALSE
                  AND expires_at > CURRENT_TIMESTAMP
                RETURNING studio_id
                """,
                (token_hash,),
            )
            row = cur.fetchone()
            if not row:
                conn.rollback()
                cur.close()
                return False
            studio_id = row[0]
            cur.execute(
                "UPDATE studios SET password = %s, password_changed_at = CURRENT_TIMESTAMP WHERE id = %s",
                (new_hash, studio_id),
            )
            if cur.rowcount == 0:
                conn.rollback()
                cur.close()
                return False
            conn.commit()
            cur.close()
            return True
        finally:
            conn.close()

    ok = await asyncio.to_thread(_consume_token_and_update)
    if not ok:
        raise HTTPException(
            status_code=400,
            detail="This reset link is invalid or has expired. Please request a new one.",
        )

    return {"message": "Password updated successfully! You can now sign in with your new password."}
