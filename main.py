import html as html_lib
import os
import hmac
import re
import uuid
import io
import time
import base64
import hashlib
import logging
import datetime
import threading
import traceback
import linecache
from collections import defaultdict
from typing import Optional
from urllib.parse import urlparse

import bcrypt
import jwt
import requests as http_requests
from cryptography.fernet import Fernet
from PIL import Image, ImageOps, ImageDraw, ImageFont

try:
    from pillow_heif import register_heif_opener
    register_heif_opener()
except ImportError:
    pass
from fastapi import FastAPI, File, UploadFile, Form, HTTPException, Depends, Header, Request
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import JSONResponse, Response, RedirectResponse
from fastapi.exceptions import RequestValidationError
from pydantic import BaseModel
import cloudinary
import cloudinary.api
import cloudinary.uploader
import cloudinary.utils
import psycopg2
from psycopg2 import IntegrityError
from psycopg2.pool import ThreadedConnectionPool
import razorpay
import boto3
from botocore.exceptions import ClientError

app = FastAPI(title="WinLens Backend", docs_url=None, redoc_url=None, openapi_url=None)

# WinLens AI Support Chatbot (/api/bot/chat, /api/bot/health)
from winlens_bot import router as winlens_bot_router
app.include_router(winlens_bot_router)

ALLOWED_ORIGINS = [
    o.strip()
    for o in os.environ.get("ALLOWED_ORIGINS", "https://winlens.online,https://www.winlens.online,https://admin.aswinkaral6369.workers.dev").split(",")
    if o.strip()
]
app.add_middleware(
    CORSMiddleware,
    allow_origins=ALLOWED_ORIGINS,
    allow_methods=["*"],
    allow_headers=["*"],
)

@app.middleware("http")
async def add_security_headers(request: Request, call_next):
    response = await call_next(request)
    response.headers.setdefault("X-Content-Type-Options", "nosniff")
    response.headers.setdefault("X-Frame-Options", "DENY")
    response.headers.setdefault("Referrer-Policy", "strict-origin-when-cross-origin")
    response.headers.setdefault("Permissions-Policy", "camera=(self), microphone=()")
    return response


@app.get("/ping")
def ping():
    return {"ok": True}

@app.middleware("http")
async def monitor_slow_requests(request: Request, call_next):
    start = time.perf_counter()
    response = await call_next(request)
    elapsed_ms = (time.perf_counter() - start) * 1000.0
    path = request.url.path
    if 200 <= response.status_code < 400 and path != "/health":
        _maybe_send_telegram_recovery(
            endpoint=path,
            verified_note=f"Live {request.method} request returned HTTP {response.status_code} ({int(elapsed_ms)}ms)",
        )
    if elapsed_ms >= SLOW_REQUEST_THRESHOLD_MS and path not in ("/health", "/api/client-error"):
        record_error(
            layer="SLOW",
            severity="warning",
            endpoint=path,
            method=request.method,
            error_type="SlowRequest",
            message=f"Endpoint took {int(elapsed_ms)}ms (threshold: {SLOW_REQUEST_THRESHOLD_MS}ms)",
            file_name="main.py",
            line_no=0,
            fix_hint="Check Neon DB cold start, Cloudinary API speed, AWS Rekognition latency, or Render free-tier wake-up.",
        )
    return response


@app.exception_handler(RequestValidationError)
async def validation_exception_handler(request: Request, exc: RequestValidationError):
    """Log exact missing/invalid fields on HTTP 422 so upload/form errors show immediately in journalctl."""
    errs = [
        {"loc": list(e.get("loc", [])), "msg": e.get("msg", ""), "type": e.get("type", "")}
        for e in (exc.errors() or [])
    ]
    logger.warning(f"422 ValidationError {request.method} {request.url.path} -> {errs}")
    first_msg = errs[0]["msg"] if errs else "Invalid request payload"
    return JSONResponse(status_code=422, content={"detail": first_msg, "errors": errs})


@app.exception_handler(Exception)
async def global_exception_handler(request: Request, exc: Exception):
    logger.exception("Unhandled exception")
    err_id = record_error(
        exc=exc,
        layer="BACKEND",
        severity="critical",
        endpoint=request.url.path,
        method=request.method,
    )
    return JSONResponse(
        status_code=500,
        content={
            "status": "error",
            "detail": "Internal server error. Please try again.",
            "error_id": err_id,
        },
    )


# ==========================================
# WINLENS BUSINESS LOGIC & SECURITY CONFIG
# ==========================================
FREE_PHOTO_LIMIT = 100
FREE_EVENT_LIMIT = 1
FREE_EVENT_EXPIRY_DAYS = 14
EVENT_PASS_PHOTO_LIMIT = 500
EVENT_PASS_EVENT_LIMIT = 1
EVENT_PASS_EXPIRY_DAYS = 30
PRO_MONTHLY_PHOTO_LIMIT = 3000
PRO_YEARLY_PHOTO_LIMIT = 21000
PLUS_MONTHLY_PHOTO_LIMIT = 6500
PLUS_YEARLY_PHOTO_LIMIT = 45000
STORAGE_LIMIT_GB_BY_PLAN = {
    "free": 1.0,
    "event_149": 5.0,
    "pro": 35.0,
    "pro_yearly": 100.0,
    "plus_monthly": 90.0,
    "plus_yearly": 250.0,
    "developer": 500.0,
}
REFERRAL_QUALIFYING_PLANS = ("pro", "pro_yearly", "plus_monthly", "plus_yearly")
REFERRER_BONUS_PHOTOS = 300
REFEREE_BONUS_PHOTOS = 500

DISPOSABLE_EMAIL_DOMAINS = {
    "tempmail.com", "temp-mail.org", "temp-mail.io", "mailinator.com",
    "10minutemail.com", "10minutemail.net", "guerrillamail.com", "guerrillamail.info",
    "guerrillamailblock.com", "sharklasers.com", "yopmail.com", "yopmail.fr",
    "trashmail.com", "trashmail.net", "throwawaymail.com", "getnada.com",
    "fakeinbox.com", "dispostable.com", "maildrop.cc", "mohmal.com",
    "emailondeck.com", "mytemp.email", "burnermail.io", "inboxbear.com",
    "mintemail.com", "spamgourmet.com", "mailnesia.com", "nada.email",
}


def normalize_email_for_dedup(email: str) -> str:
    clean = (email or "").strip().lower()
    if "@" not in clean:
        return clean
    local, domain = clean.split("@", 1)
    if domain == "googlemail.com":
        domain = "gmail.com"
    if "+" in local:
        local = local.split("+", 1)[0]
    if domain == "gmail.com":
        local = local.replace(".", "")
    return f"{local}@{domain}"


def is_disposable_email(email: str) -> bool:
    clean = (email or "").strip().lower()
    if "@" not in clean:
        return False
    domain = clean.split("@", 1)[1].strip()
    return domain in DISPOSABLE_EMAIL_DOMAINS


def _is_free_event_expired(created_at, plan_type: str, plan_expiry=None) -> tuple[bool, int]:
    """Returns (is_expired, days_left) for Free (14d from event creation) & event_149 (studios.plan_expiry)."""
    p = (plan_type or "free").strip().lower()
    now_utc = datetime.datetime.now(datetime.timezone.utc)
    if p == "free":
        if created_at is None:
            return False, -1
        dt = created_at if created_at.tzinfo else created_at.replace(tzinfo=datetime.timezone.utc)
        elapsed_days = (now_utc - dt).total_seconds() / 86400.0
        days_left = max(0, int(FREE_EVENT_EXPIRY_DAYS - elapsed_days + 0.9999))
        return elapsed_days >= FREE_EVENT_EXPIRY_DAYS, days_left
    if p == "event_149":
        if plan_expiry is not None:
            exp_dt = plan_expiry if plan_expiry.tzinfo else plan_expiry.replace(tzinfo=datetime.timezone.utc)
            remaining_days = (exp_dt - now_utc).total_seconds() / 86400.0
            if remaining_days <= 0:
                return True, 0
            return False, max(1, int(remaining_days + 0.9999))
        if created_at is None:
            return False, -1
        dt = created_at if created_at.tzinfo else created_at.replace(tzinfo=datetime.timezone.utc)
        elapsed_days = (now_utc - dt).total_seconds() / 86400.0
        days_left = max(0, int(EVENT_PASS_EXPIRY_DAYS - elapsed_days + 0.9999))
        return elapsed_days >= EVENT_PASS_EXPIRY_DAYS, days_left
    return False, -1


def _generate_referral_code(cursor) -> str:
    import secrets
    alphabet = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
    for _ in range(20):
        code = "WL" + "".join(secrets.choice(alphabet) for _ in range(6))
        cursor.execute("SELECT 1 FROM studios WHERE referral_code = %s LIMIT 1", (code,))
        if not cursor.fetchone():
            return code
    return "WL" + uuid.uuid4().hex[:6].upper()


def _resolve_valid_referrer(cursor, ref_code: str, new_canonical_email: str, new_ip: str, exclude_studio_id: str = ""):
    clean = (ref_code or "").strip().upper()
    if not clean:
        return None
    cursor.execute(
        "SELECT id, canonical_email, email, signup_ip FROM studios WHERE UPPER(referral_code) = %s LIMIT 1",
        (clean,)
    )
    row = cursor.fetchone()
    if not row:
        return None
    ref_id, ref_canon, ref_email, ref_ip = row
    if exclude_studio_id and ref_id == exclude_studio_id:
        return None
    ref_canon_eff = ref_canon or normalize_email_for_dedup(ref_email or "")
    if new_canonical_email and ref_canon_eff and ref_canon_eff == new_canonical_email:
        return None
    if new_ip and ref_ip and new_ip not in ("", "unknown") and ref_ip == new_ip:
        return None
    return ref_id


def _photo_limit_for_plan(plan_type: str, bonus_credits: int = 0, event_pass_bonus: int = 0) -> int:
    p = (plan_type or "free").strip().lower()
    b = bonus_credits or 0
    if p == "developer":
        return 1_000_000 + b
    if p == "event_149":
        return EVENT_PASS_PHOTO_LIMIT + b + (event_pass_bonus or 0)
    if p == "pro":
        return PRO_MONTHLY_PHOTO_LIMIT + b
    if p == "pro_yearly":
        return PRO_YEARLY_PHOTO_LIMIT + b
    if p == "plus_monthly":
        return PLUS_MONTHLY_PHOTO_LIMIT + b
    if p == "plus_yearly":
        return PLUS_YEARLY_PHOTO_LIMIT + b
    return FREE_PHOTO_LIMIT + b
DATABASE_URL = os.environ.get("DATABASE_URL", "")
JWT_SECRET = os.environ.get("JWT_SECRET", "")
if len(JWT_SECRET) < 32:
    raise RuntimeError("JWT_SECRET env variable must be set (32+ chars)")
JWT_ALGORITHM = "HS256"
JWT_EXPIRY_DAYS = 7
DEVELOPER_CODE = os.environ.get("DEVELOPER_CODE", "")
ADMIN_SECRET_KEY = os.environ.get("ADMIN_KEY", "")
GOOGLE_CLIENT_ID = os.environ.get("GOOGLE_CLIENT_ID", "").strip()

logging.basicConfig(level=logging.INFO)
logger = logging.getLogger("winlens")

# ==========================================
# ERROR MONITOR ENGINE (FULL-STACK TELEMETRY)
# ==========================================
SERVER_STARTED_AT = time.time()
IST_TZ = datetime.timezone(datetime.timedelta(hours=5, minutes=30))
SERVER_STARTED_IST = datetime.datetime.now(IST_TZ).strftime("%Y-%m-%d %I:%M:%S %p IST")
SLOW_REQUEST_THRESHOLD_MS = 5000
ERROR_LOG_MAX_ROWS = 100
ERROR_LOG_RETENTION_DAYS = 14
TELEGRAM_BOT_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
TELEGRAM_RECOVERY_BOT_TOKEN = os.environ.get("TELEGRAM_RECOVERY_BOT_TOKEN", "").strip()

_error_mem_lock = threading.Lock()
_error_mem_logs = {}  # fingerprint -> dict (fallback when DB is unreachable)
_telegram_last_sent = {}  # fingerprint -> unix timestamp

_SECRET_PATTERNS = [
    (re.compile(r"postgres(?:ql)?://[^\s'\"]+", re.I), "postgresql://[REDACTED]"),
    (re.compile(r"Bearer\s+[A-Za-z0-9\-._~+/]+=*", re.I), "Bearer [REDACTED]"),
    (re.compile(r"eyJ[A-Za-z0-9_\-]+\.[A-Za-z0-9_\-]+\.[A-Za-z0-9_\-]+"), "[JWT_REDACTED]"),
    (re.compile(r"(api[_-]?secret|api[_-]?key|id[_-]?token|password|passwd|secret[_-]?key|x-admin-key|admin[_-]?key|access[_-]?token|authorization)['\"]?\s*[:=]\s*['\"]?[^\s'\",;}]+", re.I), r"\1=[REDACTED]"),
    (re.compile(r"AKIA[0-9A-Z]{16}"), "[AWS_KEY_REDACTED]"),
    (re.compile(r"rzp_(?:live|test)_[A-Za-z0-9]+"), "[RZP_KEY_REDACTED]"),
    (re.compile(r"\bre_[A-Za-z0-9_]{20,}\b"), "[RESEND_KEY_REDACTED]"),
    (re.compile(r"(reset_token|razorpay_signature|otp)\s*[:=]\s*['\"]?[^\s'\",;&}]+", re.I), r"\1=[REDACTED]"),
]


def sanitize_text(val: str, max_len: int = 500) -> str:
    if val is None:
        return ""
    s = str(val)
    for pat, repl in _SECRET_PATTERNS:
        s = pat.sub(repl, s)
    if len(s) > max_len:
        s = s[:max_len] + "..."
    return s


_HEALTH_DB_WAS_DOWN = False
_TELEGRAM_ACTIVE_CRITICAL = {}


def _maybe_send_telegram_recovery(endpoint: str, verified_note: str):
    """Send a REAL Telegram recovery message ONLY if a CRITICAL alert was actually sent for this endpoint."""
    if not endpoint or not (TELEGRAM_BOT_TOKEN and TELEGRAM_CHAT_ID):
        return
    with _error_mem_lock:
        prev = _TELEGRAM_ACTIVE_CRITICAL.pop(endpoint, None)
    if not prev:
        return
    ts_now = datetime.datetime.now(IST_TZ).strftime("%Y-%m-%d %I:%M:%S %p IST")
    _send_telegram_text(
        f"✅ WinLens Error Fixed / Recovered\n"
        f"Layer: {prev.get('layer', 'BACKEND')} | {endpoint}\n"
        f"Previous: {prev.get('error_type', 'Error')} ({prev.get('file_name', 'main.py')} · Line {prev.get('line_no', 0)})\n"
        f"Verified: {verified_note}\n"
        f"Time: {ts_now}",
        use_recovery_bot=True,
    )


def _send_telegram_text(text: str, use_recovery_bot: bool = False):
    token = (TELEGRAM_RECOVERY_BOT_TOKEN or TELEGRAM_BOT_TOKEN) if use_recovery_bot else TELEGRAM_BOT_TOKEN
    if not token or not TELEGRAM_CHAT_ID:
        return

    def _worker():
        try:
            http_requests.post(
                f"https://api.telegram.org/bot{token}/sendMessage",
                json={"chat_id": TELEGRAM_CHAT_ID, "text": text},
                timeout=5,
            )
        except Exception:
            pass

    threading.Thread(target=_worker, daemon=True).start()


def _send_telegram_alert(entry: dict):
    if not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        return
    if entry.get("severity") != "critical":
        return
    fp = entry.get("fingerprint", "")
    now = time.time()
    with _error_mem_lock:
        if len(_telegram_last_sent) > 500:
            _cutoff = now - 3600
            for _k in [k for k, v in list(_telegram_last_sent.items()) if v < _cutoff]:
                _telegram_last_sent.pop(_k, None)
        if now - _telegram_last_sent.get(fp, 0) < 300:
            return
        _telegram_last_sent[fp] = now
    ep_key = (entry.get("endpoint") or "").strip()
    if ep_key and entry.get("error_type") not in ("DowngradeOrderPaid", "WebhookAmountMismatch"):
        with _error_mem_lock:
            _TELEGRAM_ACTIVE_CRITICAL[ep_key] = {
                "layer": entry.get("layer", "BACKEND"),
                "error_type": entry.get("error_type", "Error"),
                "file_name": entry.get("file_name", "main.py"),
                "line_no": entry.get("line_no", 0),
                "since": now,
            }

    def _worker():
        try:
            text = (
                f"🚨 WinLens Critical Error\n"
                f"Layer: {entry.get('layer')} | {entry.get('endpoint')}\n"
                f"Where: {entry.get('file_name')} · Line {entry.get('line_no')}\n"
                f"Error: {entry.get('error_type')}: {entry.get('message')}\n"
                f"Fix: {entry.get('fix_hint')}"
            )
            http_requests.post(
                f"https://api.telegram.org/bot{TELEGRAM_BOT_TOKEN}/sendMessage",
                json={"chat_id": TELEGRAM_CHAT_ID, "text": text},
                timeout=5,
            )
        except Exception:
            pass

    threading.Thread(target=_worker, daemon=True).start()


def extract_frame_info(exc: Exception = None, fallback_file: str = "main.py"):
    """Returns (file_name, line_no, func_name, code_line) pointing to the innermost app frame."""
    try:
        if exc is not None and exc.__traceback__ is not None:
            frames = traceback.extract_tb(exc.__traceback__)
        else:
            frames = traceback.extract_stack()[:-2]
        app_frames = [fr for fr in frames if os.path.basename(fr.filename) == "main.py"]
        chosen = app_frames[-1] if app_frames else (frames[-1] if frames else None)
        if chosen:
            code_line = (chosen.line or linecache.getline(chosen.filename, chosen.lineno) or "").strip()
            return (
                os.path.basename(chosen.filename),
                int(chosen.lineno or 0),
                chosen.name or "",
                sanitize_text(code_line, 240),
            )
    except Exception:
        pass
    return (fallback_file, 0, "", "")


def classify_and_suggest_fix(layer: str, error_type: str, message: str, endpoint: str = ""):
    et = (error_type or "").lower()
    msg = (message or "").lower()
    ep = (endpoint or "").lower()

    if layer == "FRONTEND":
        if "failed to fetch" in msg or "networkerror" in msg or "load failed" in msg:
            return "FRONTEND", "Browser could not reach backend API. Check Render backend status, internet connection, or ALLOWED_ORIGINS CORS config."
        if "cannot read propert" in msg or "null" in msg or "undefined" in msg:
            return "FRONTEND", "JavaScript accessed a missing DOM element or null value. Add a null check (`el?.textContent`) at the reported line."
        if "cors" in msg:
            return "FRONTEND", "CORS blocked the request. Verify the origin domain is listed in ALLOWED_ORIGINS env var on Render."
        if "syntaxerror" in et or "unexpected token" in msg:
            return "FRONTEND", "JavaScript syntax error on frontend page. Inspect the exact file and line in Browser DevTools."
        return "FRONTEND", "Check the reported browser file and line number in DevTools Console for the exact variable/event causing the error."

    if layer == "SECURITY":
        return "SECURITY", "Someone sent an invalid X-Admin-Key to an admin route. Verify you are using the latest ADMIN_KEY; if repeated, rotate ADMIN_KEY in Render."

    if layer == "SLOW":
        return "SLOW", "Endpoint exceeded 5s. Check Neon DB cold start, heavy Cloudinary sync, AWS Rekognition latency, or Render free-tier wake-up."

    # Auto-detect SQL
    if layer == "SQL" or any(k in et for k in ("operationalerror", "programmingerror", "integrityerror", "databaseerror", "interfaceerror")) or "ssl connection" in msg or "psycopg2" in et:
        if "ssl connection" in msg or "connection closed" in msg or "could not connect" in msg or "timeout" in msg:
            return "SQL", "PostgreSQL/Neon idle connection dropped or DB was sleeping. Ensure DB pool reconnects cleanly and verify DATABASE_URL in Render."
        if "does not exist" in msg or "undefinedcolumn" in et or "syntax error" in msg:
            return "SQL", "SQL query referenced a missing table/column or invalid syntax. Check the exact line's SQL statement and run schema migration."
        if "duplicate key" in msg or "unique constraint" in msg or "integrityerror" in et:
            return "SQL", "Duplicate value violated a UNIQUE constraint (e.g., email or photo hash already exists). Handle gracefully with ON CONFLICT or check before insert."
        return "SQL", "Check DATABASE_URL, Neon dashboard health, and the exact SQL query at the reported line."

    # Auto-detect External APIs
    if layer == "API" or any(k in msg for k in ("cloudinary", "rekognition", "razorpay", "google", "invalidaccesskeyid", "throttling", "signature")) or "clienterror" in et or "botocore" in et or "/connect-cloudinary" in ep or "/create-order" in ep or "/verify-payment" in ep or "/google-auth" in ep:
        if "invalidaccesskeyid" in msg or "signaturedoesnotmatch" in msg or "unrecognizedclient" in msg:
            return "API", "AWS Rekognition credentials are invalid. Verify AWS_ACCESS_KEY_ID, AWS_SECRET_ACCESS_KEY, and AWS_REGION in Render."
        if "throttling" in msg or "provisionedthroughput" in msg:
            return "API", "AWS Rekognition rate limit hit. Retry with exponential backoff or check AWS quota limits."
        if "resourcenotfound" in msg and "collection" in msg:
            return "API", "AWS Rekognition face collection is missing. Ensure ensure_collection() ran before indexing/searching."
        if "invalidimage" in msg or "image" in msg and "format" in msg:
            return "API", "Corrupt or unsupported image sent to AWS Rekognition. Validate JPEG/PNG bytes and size before calling Rekognition."
        if "cloudinary" in msg or "cloud_name" in msg or "/connect-cloudinary" in ep:
            return "API", "Cloudinary rejected the request. Check the studio's Cloud Name, API Key, API Secret, and Cloudinary storage quota."
        if "razorpay" in msg or "payment" in msg or "/create-order" in ep or "/verify-payment" in ep:
            return "API", "Razorpay error. Verify RAZORPAY_KEY_ID, RAZORPAY_KEY_SECRET, payment signature order_id|payment_id, and live/test mode match."
        if "google" in msg or "audience" in msg or "/google-auth" in ep:
            return "API", "Google OAuth token verification failed. Check GOOGLE_CLIENT_ID on Render matches the frontend OAuth client ID."
        return "API", "External API call failed. Check network connectivity, API keys, and rate limits for this service in Render."

    # Generic Python Backend hints
    if "keyerror" in et:
        return "BACKEND", "Dictionary/JSON key was missing at this line. Use `.get('key')` with a safe default or validate input payload first."
    if "attributeerror" in et:
        return "BACKEND", "Tried to access an attribute on None or wrong type. Add an `if obj is not None:` guard before this line."
    if "typeerror" in et:
        return "BACKEND", "Wrong data type or missing argument at this line. Check function parameters and convert types safely."
    if "valueerror" in et:
        return "BACKEND", "Invalid value passed (e.g., bad int/JSON parse). Validate and handle user input before processing."
    if "indexerror" in et:
        return "BACKEND", "List/tuple index out of range. Check `len(...)` before indexing at this line."
    if "zerodivisionerror" in et:
        return "BACKEND", "Division by zero detected. Guard the denominator with `if denom:` before dividing."
    if "jwt" in msg or "token" in msg:
        return "BACKEND", "JWT token error. Ensure JWT_SECRET is consistent (32+ chars) and handle expired tokens cleanly."
    return "BACKEND", "Inspect the exact file, line number, and code snippet above; add validation or exception handling for this edge case."


def _prune_error_logs_db(cursor):
    cursor.execute(
        "DELETE FROM error_logs WHERE last_seen < NOW() - make_interval(days => %s)", (ERROR_LOG_RETENTION_DAYS,)
    )
    cursor.execute(
        """
        DELETE FROM error_logs
        WHERE id NOT IN (
            SELECT id FROM error_logs ORDER BY last_seen DESC LIMIT %s
        )
        """,
        (ERROR_LOG_MAX_ROWS,),
    )


def record_error(
    exc: Exception = None,
    layer: str = "BACKEND",
    severity: str = "critical",
    endpoint: str = "",
    method: str = "",
    error_type: str = "",
    message: str = "",
    file_name: str = "",
    line_no: int = 0,
    func_name: str = "",
    code_line: str = "",
    fix_hint: str = "",
    persist_db: bool = True,
) -> str:
    """Thread-safe, sanitized, deduplicated error logger (DB + in-memory fallback)."""
    try:
        if exc is not None:
            if not error_type:
                error_type = type(exc).__name__
            if not message:
                message = str(exc) or type(exc).__name__
            if not file_name or not line_no:
                f_name, l_no, fn_name, c_line = extract_frame_info(exc)
                file_name = file_name or f_name
                line_no = line_no or l_no
                func_name = func_name or fn_name
                code_line = code_line or c_line

        message = sanitize_text(message, 480)
        code_line = sanitize_text(code_line, 240)
        endpoint = sanitize_text(endpoint, 180)
        method = sanitize_text(method, 16).upper()
        error_type = sanitize_text(error_type or "Error", 80)
        file_name = sanitize_text(file_name or "main.py", 120)
        func_name = sanitize_text(func_name, 80)

        auto_layer, auto_fix = classify_and_suggest_fix(layer, error_type, message, endpoint)
        final_layer = auto_layer
        final_fix = sanitize_text(fix_hint or auto_fix, 360)
        sev = "warning" if severity not in ("critical", "warning") and final_layer in ("SLOW", "SECURITY") else (severity if severity in ("critical", "warning") else "critical")

        fp_raw = f"{final_layer}|{error_type}|{file_name}|{line_no}|{endpoint}"
        fingerprint = hashlib.sha256(fp_raw.encode("utf-8")).hexdigest()[:32]
        err_id = str(uuid.uuid4())[:12]
        now_utc = datetime.datetime.now(datetime.timezone.utc).replace(tzinfo=None)
        now_ist = datetime.datetime.now(IST_TZ).strftime("%Y-%m-%d %I:%M:%S %p IST")

        entry = {
            "id": err_id,
            "fingerprint": fingerprint,
            "layer": final_layer,
            "severity": sev,
            "endpoint": endpoint,
            "method": method,
            "file_name": file_name,
            "line_no": int(line_no or 0),
            "func_name": func_name,
            "code_line": code_line,
            "error_type": error_type,
            "message": message,
            "fix_hint": final_fix,
            "count": 1,
            "resolved": False,
            "first_seen": now_ist,
            "last_seen": now_ist,
            "last_seen_ts": now_utc.isoformat(),
        }

        # Always keep in-memory copy updated
        with _error_mem_lock:
            existing = _error_mem_logs.get(fingerprint)
            if existing:
                existing["count"] = existing.get("count", 1) + 1
                existing["last_seen"] = now_ist
                existing["last_seen_ts"] = now_utc.isoformat()
                existing["message"] = message
                existing["code_line"] = code_line or existing.get("code_line", "")
                existing["resolved"] = False
                entry = existing.copy()
            else:
                if len(_error_mem_logs) >= ERROR_LOG_MAX_ROWS:
                    oldest_fp = min(_error_mem_logs, key=lambda k: _error_mem_logs[k].get("last_seen_ts", ""))
                    _error_mem_logs.pop(oldest_fp, None)
                _error_mem_logs[fingerprint] = entry

        # Persist to PostgreSQL error_logs (unless we're already inside a broken DB alert)
        if persist_db and DATABASE_URL:
            conn_err = None
            try:
                conn_err = get_db_connection()
                cur_err = conn_err.cursor()
                cur_err.execute(
                    """
                    INSERT INTO error_logs (
                        id, fingerprint, layer, severity, endpoint, method,
                        file_name, line_no, func_name, code_line, error_type,
                        message, fix_hint, count, resolved, first_seen, last_seen
                    )
                    VALUES (%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,1,FALSE,NOW(),NOW())
                    ON CONFLICT (fingerprint) DO UPDATE SET
                        count = error_logs.count + 1,
                        message = EXCLUDED.message,
                        code_line = COALESCE(NULLIF(EXCLUDED.code_line, ''), error_logs.code_line),
                        fix_hint = EXCLUDED.fix_hint,
                        severity = EXCLUDED.severity,
                        resolved = FALSE,
                        last_seen = NOW()
                    RETURNING id, count
                    """,
                    (
                        err_id, fingerprint, final_layer, sev, endpoint, method,
                        file_name, int(line_no or 0), func_name, code_line, error_type,
                        message, final_fix,
                    ),
                )
                row = cur_err.fetchone()
                if row:
                    entry["id"] = row[0]
                    entry["count"] = row[1]
                _prune_error_logs_db(cur_err)
                conn_err.commit()
            except Exception:
                if conn_err:
                    try:
                        conn_err.rollback()
                    except Exception:
                        pass
            finally:
                if conn_err:
                    try:
                        conn_err.close()
                    except Exception:
                        pass

        _send_telegram_alert(entry)
        return entry["id"]
    except Exception:
        return ""



# ==========================================
# CLOUDINARY SECRET ENCRYPTION & RATE LIMITER
# ==========================================
def _build_fernet() -> Fernet:
    raw_key = os.environ.get("CLOUDINARY_ENC_KEY", "").strip()
    if raw_key:
        return Fernet(raw_key.encode("utf-8"))
    derived = base64.urlsafe_b64encode(
        hashlib.sha256(b"winlens-cloudinary-secret-v1:" + JWT_SECRET.encode("utf-8")).digest()
    )
    return Fernet(derived)


_fernet = _build_fernet()
ENC_SECRET_PREFIX = "enc:v1:"


def encrypt_api_secret(secret: str) -> str:
    if not secret:
        return ""
    if secret.startswith(ENC_SECRET_PREFIX):
        return secret
    return ENC_SECRET_PREFIX + _fernet.encrypt(secret.encode("utf-8")).decode("utf-8")


def decrypt_api_secret(stored: str) -> str:
    if not stored:
        return ""
    if stored.startswith(ENC_SECRET_PREFIX):
        return _fernet.decrypt(stored[len(ENC_SECRET_PREFIX):].encode("utf-8")).decode("utf-8")
    return stored


class RateLimiter:
    def __init__(self):
        self._lock = threading.Lock()
        self._hits = defaultdict(list)

    def check(self, bucket: str, key: str, limit: int, window_seconds: int):
        now = time.monotonic()
        cutoff = now - window_seconds
        full_key = f"{bucket}:{key}"
        with self._lock:
            if len(self._hits) > 2000:
                stale_cutoff = now - max(window_seconds, 86400)
                for k in [k for k, v in list(self._hits.items()) if not v or v[-1] < stale_cutoff]:
                    self._hits.pop(k, None)
            recent = [t for t in self._hits[full_key] if t > cutoff]
            if len(recent) >= limit:
                self._hits[full_key] = recent
                raise HTTPException(
                    status_code=429,
                    detail="Too many requests. Please wait a moment and try again."
                )
            recent.append(now)
            self._hits[full_key] = recent


rate_limiter = RateLimiter()


def get_client_ip(request: Request) -> str:
    cf_ip = request.headers.get("cf-connecting-ip", "").strip()
    if cf_ip:
        return cf_ip
    xff = request.headers.get("x-forwarded-for", "")
    if xff:
        return xff.split(",")[0].strip()
    x_real = request.headers.get("x-real-ip", "")
    if x_real:
        return x_real.strip()
    return request.client.host if request.client else "unknown"

# --- AWS REKOGNITION SETUP ---
AWS_ACCESS_KEY = os.environ.get("AWS_ACCESS_KEY_ID", "")
AWS_SECRET_KEY = os.environ.get("AWS_SECRET_ACCESS_KEY", "")
AWS_REGION = os.environ.get("AWS_REGION", "ap-south-1")

rekognition_client = boto3.client(
    "rekognition",
    aws_access_key_id=AWS_ACCESS_KEY,
    aws_secret_access_key=AWS_SECRET_KEY,
    region_name=AWS_REGION,
)

# --- RAZORPAY SETUP ---
RAZORPAY_KEY_ID = os.environ.get("RAZORPAY_KEY_ID", "")
RAZORPAY_KEY_SECRET = os.environ.get("RAZORPAY_KEY_SECRET", "")
razorpay_client = razorpay.Client(auth=(RAZORPAY_KEY_ID, RAZORPAY_KEY_SECRET))


# ==========================================
# PASSWORD HASHING & JWT HELPERS
# ==========================================
def validate_password_length(plain_password: str):
    if len(plain_password.encode("utf-8")) > 72:
        raise HTTPException(status_code=400, detail="Password must be 72 characters or fewer.")

def hash_password(plain_password: str) -> str:
    validate_password_length(plain_password)
    salt = bcrypt.gensalt()
    return bcrypt.hashpw(plain_password.encode("utf-8"), salt).decode("utf-8")


def verify_password(plain_password: str, stored_password: str) -> tuple[bool, bool]:
    """
    Returns (is_valid, needs_rehash).
    Supports both bcrypt hashes and legacy plaintext passwords so existing users aren't locked out.
    """
    if not stored_password:
        return False, False
    if stored_password.startswith("$2b$") or stored_password.startswith("$2a$"):
        try:
            valid = bcrypt.checkpw(plain_password.encode("utf-8"), stored_password.encode("utf-8"))
            return valid, False
        except Exception:
            return False, False
    # Legacy plaintext fallback -> auto-upgrade on successful login
    return hmac.compare_digest(plain_password.encode("utf-8"), stored_password.encode("utf-8")), True


def create_access_token(subject: str, role: str, extra: Optional[dict] = None) -> str:
    payload = {
        "sub": subject,
        "role": role,
        "iat": datetime.datetime.now(datetime.timezone.utc),
        "exp": datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(days=JWT_EXPIRY_DAYS),
    }
    if extra:
        payload.update(extra)
    return jwt.encode(payload, JWT_SECRET, algorithm=JWT_ALGORITHM)


def decode_token(authorization: Optional[str] = Header(default=None)) -> dict:
    if not authorization or not authorization.startswith("Bearer "):
        raise HTTPException(status_code=401, detail="Missing or invalid Authorization header")
    token = authorization.split(" ", 1)[1].strip()
    try:
        return jwt.decode(token, JWT_SECRET, algorithms=[JWT_ALGORITHM])
    except jwt.ExpiredSignatureError:
        raise HTTPException(status_code=401, detail="Session expired. Please sign in again.")
    except jwt.InvalidTokenError:
        raise HTTPException(status_code=401, detail="Invalid authentication token")


def require_studio(payload: dict = Depends(decode_token)) -> dict:
    if payload.get("role") != "studio":
        raise HTTPException(status_code=403, detail="Studio access required")
    studio_id = payload.get("sub")
    token_iat = payload.get("iat")
    if studio_id and token_iat is not None:
        conn = get_db_connection()
        try:
            cur = conn.cursor()
            cur.execute("SELECT password_changed_at FROM studios WHERE id = %s", (studio_id,))
            row = cur.fetchone()
            cur.close()
            if not row:
                raise HTTPException(status_code=401, detail="Studio account not found.")
            pwd_changed_at = row[0]
            if pwd_changed_at is not None:
                if pwd_changed_at.tzinfo is None:
                    pwd_changed_at = pwd_changed_at.replace(tzinfo=datetime.timezone.utc)
                if int(token_iat) < int(pwd_changed_at.timestamp()) - 2:
                    raise HTTPException(status_code=401, detail="Session expired after password reset. Please sign in again.")
        finally:
            conn.close()
    return payload


def require_client_or_studio(payload: dict = Depends(decode_token)) -> dict:
    role = payload.get("role")
    if role not in ("client", "studio"):
        raise HTTPException(status_code=403, detail="Access denied")
    if role == "studio":
        return require_studio(payload)
    return payload


# ==========================================
# DATABASE SETUP & HELPERS
# ==========================================
_db_pool = None

class PooledConn:
    """Wraps a pooled psycopg2 connection so .close() returns it to the pool."""
    def __init__(self, pool, conn):
        self._pool = pool
        self._conn = conn
        self._closed = False
    def cursor(self, *args, **kwargs):
        return self._conn.cursor(*args, **kwargs)
    def commit(self):
        return self._conn.commit()
    def rollback(self):
        return self._conn.rollback()
    def close(self):
        if not self._closed:
            self._closed = True
            try:
                self._conn.rollback()
            except Exception:
                pass
            self._pool.putconn(self._conn, close=bool(getattr(self._conn, 'closed', 0)))
    def __del__(self):
        try:
            self.close()
        except Exception:
            pass

def _create_db_pool():
    return ThreadedConnectionPool(
        minconn=1,
        maxconn=25,
        dsn=DATABASE_URL,
        connect_timeout=10,
        keepalives=1,
        keepalives_idle=30,
        keepalives_interval=10,
        keepalives_count=5,
    )


_db_pool_lock = threading.Lock()


def get_db_connection():
    global _db_pool
    if not DATABASE_URL:
        raise Exception("DATABASE_URL is not set!")
    last_err = RuntimeError("Could not obtain an active DB connection")
    for attempt in range(3):
        if _db_pool is None or getattr(_db_pool, "closed", False):
            with _db_pool_lock:
                if _db_pool is None or getattr(_db_pool, "closed", False):
                    _db_pool = _create_db_pool()
        conn = None
        try:
            conn = _db_pool.getconn()
            if getattr(conn, "closed", 0):
                _db_pool.putconn(conn, close=True)
                conn = None
                continue
            cur = conn.cursor()
            cur.execute("SELECT 1")
            cur.close()
            return PooledConn(_db_pool, conn)
        except Exception as e:
            last_err = e
            if conn is not None:
                try:
                    _db_pool.putconn(conn, close=True)
                except Exception:
                    pass
            # Discard only the stale connection instead of closeall() so active concurrent requests stay healthy
            if attempt >= 1:
                time.sleep(0.25)
    raise last_err


def init_db():
    if not DATABASE_URL:
        print("Waiting for DATABASE_URL...")
        return
    conn = get_db_connection()
    cursor = conn.cursor()

    cursor.execute('''
        CREATE TABLE IF NOT EXISTS studios (
            id TEXT PRIMARY KEY,
            name TEXT,
            email TEXT UNIQUE,
            password TEXT,
            cloud_name TEXT,
            api_key TEXT,
            api_secret TEXT,
            plan_type TEXT DEFAULT 'free',
            photos_uploaded INTEGER DEFAULT 0,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            plan_expiry TIMESTAMP
        )
    ''')
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS events (
            id TEXT PRIMARY KEY,
            studio_id TEXT,
            name TEXT,
            client_email TEXT UNIQUE,
            client_password TEXT,
            cloudinary_prefix TEXT,
            collection_id TEXT,
            FOREIGN KEY(studio_id) REFERENCES studios(id)
        )
    ''')
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS photo_faces (
            id TEXT PRIMARY KEY,
            event_id TEXT,
            photo_url TEXT,
            face_id TEXT,
            photo_hash TEXT,
            FOREIGN KEY(event_id) REFERENCES events(id)
        )
    ''')
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS event_photos (
            id TEXT PRIMARY KEY,
            event_id TEXT,
            photo_url TEXT,
            photo_hash TEXT,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            UNIQUE(event_id, photo_hash)
        )
    ''')
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS photo_favorites (
            id TEXT PRIMARY KEY,
            event_id TEXT,
            photo_url TEXT,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            UNIQUE(event_id, photo_url)
        )
    ''')
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS payment_orders (
            order_id TEXT PRIMARY KEY,
            studio_id TEXT NOT NULL,
            plan_duration TEXT NOT NULL,
            amount INTEGER NOT NULL,
            status TEXT DEFAULT 'created',
            payment_id TEXT,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
        )
    ''')
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS studio_feedback (
            id SERIAL PRIMARY KEY,
            studio_id TEXT NOT NULL,
            studio_name TEXT,
            studio_email TEXT,
            rating INTEGER NOT NULL,
            message TEXT,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
        )
    ''')
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS daily_email_quota (
            day_ist TEXT NOT NULL,
            category TEXT NOT NULL,
            sent_count INTEGER DEFAULT 0,
            PRIMARY KEY (day_ist, category)
        )
    ''')
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS signup_otps (
            canonical_email TEXT PRIMARY KEY,
            email TEXT NOT NULL,
            otp_hash TEXT NOT NULL,
            expires_at TIMESTAMP NOT NULL,
            attempts INTEGER DEFAULT 0,
            created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
        )
    ''')
    cursor.execute('''
        CREATE TABLE IF NOT EXISTS error_logs (
            id TEXT PRIMARY KEY,
            fingerprint TEXT UNIQUE,
            layer TEXT NOT NULL,
            severity TEXT DEFAULT 'critical',
            endpoint TEXT,
            method TEXT,
            file_name TEXT,
            line_no INTEGER DEFAULT 0,
            func_name TEXT,
            code_line TEXT,
            error_type TEXT,
            message TEXT,
            fix_hint TEXT,
            count INTEGER DEFAULT 1,
            resolved BOOLEAN DEFAULT FALSE,
            first_seen TIMESTAMP DEFAULT CURRENT_TIMESTAMP,
            last_seen TIMESTAMP DEFAULT CURRENT_TIMESTAMP
        )
    ''')
    conn.commit()

    for stmt in [
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS plan_type TEXT DEFAULT 'free'",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS photos_uploaded INTEGER DEFAULT 0",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS plan_expiry TIMESTAMP",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS bonus_photo_credits INTEGER DEFAULT 0",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS event_pass_bonus_photos INTEGER DEFAULT 0",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS custom_qr_logo TEXT",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS quota_reset_at TIMESTAMP",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS lifetime_photos_uploaded INTEGER DEFAULT 0",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS guest_scans_used INTEGER DEFAULT 0",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS password_changed_at TIMESTAMPTZ",
        "ALTER TABLE events ADD COLUMN IF NOT EXISTS collection_id TEXT",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS canonical_email TEXT",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS signup_ip TEXT",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS duplicate_ip_flag BOOLEAN DEFAULT FALSE",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS referral_code TEXT",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS referred_by TEXT",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS referral_rewarded BOOLEAN DEFAULT FALSE",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS referral_count INTEGER DEFAULT 0",
        "ALTER TABLE events ADD COLUMN IF NOT EXISTS event_date TEXT",
        "ALTER TABLE events ADD COLUMN IF NOT EXISTS created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP",
        "ALTER TABLE photo_faces ADD COLUMN IF NOT EXISTS face_id TEXT",
        "ALTER TABLE photo_faces ADD COLUMN IF NOT EXISTS photo_hash TEXT",
        "ALTER TABLE event_photos ADD COLUMN IF NOT EXISTS created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP",
        "ALTER TABLE events ADD COLUMN IF NOT EXISTS expiry_warned_5d BOOLEAN DEFAULT FALSE",
        "ALTER TABLE studios ADD COLUMN IF NOT EXISTS plan_warned_5d BOOLEAN DEFAULT FALSE",
    ]:
        try:
            cursor.execute(stmt)
            conn.commit()
        except Exception:
            conn.rollback()

    for idx_stmt in [
        "CREATE INDEX IF NOT EXISTS idx_event_photos_hash ON event_photos(event_id, photo_hash)",
        "CREATE INDEX IF NOT EXISTS idx_photo_favorites_event ON photo_favorites(event_id)",
        "CREATE INDEX IF NOT EXISTS idx_photo_faces_event_face ON photo_faces(event_id, face_id)",
        "CREATE INDEX IF NOT EXISTS idx_photo_faces_event_url ON photo_faces(event_id, photo_url)",
        "CREATE UNIQUE INDEX IF NOT EXISTS uq_event_photos_event_hash ON event_photos(event_id, photo_hash) WHERE photo_hash IS NOT NULL AND photo_hash <> ''",
    ]:
        try:
            cursor.execute(idx_stmt)
            conn.commit()
        except Exception:
            conn.rollback()

    # Encrypt any legacy plaintext Cloudinary api_secret rows on startup
    try:
        cursor.execute(
            "SELECT id, api_secret FROM studios WHERE api_secret IS NOT NULL AND api_secret != '' AND api_secret NOT LIKE %s",
            (f"{ENC_SECRET_PREFIX}%",)
        )
        for sid, raw_secret in cursor.fetchall():
            cursor.execute(
                "UPDATE studios SET api_secret = %s WHERE id = %s",
                (encrypt_api_secret(raw_secret), sid)
            )
        conn.commit()
    except Exception as enc_err:
        conn.rollback()
        logger.warning(f"API secret migration warning: {enc_err}")

    # Backfill canonical_email for existing studios
    try:
        cursor.execute("SELECT id, email FROM studios WHERE (canonical_email IS NULL OR canonical_email = '') AND email IS NOT NULL")
        for sid, em in cursor.fetchall():
            cursor.execute("UPDATE studios SET canonical_email = %s WHERE id = %s", (normalize_email_for_dedup(em), sid))
        conn.commit()
    except Exception as ce_err:
        conn.rollback()
        logger.warning(f"canonical_email backfill warning: {ce_err}")

    # Enforce unique canonical_email to prevent concurrent alias signup races
    try:
        cursor.execute(
            "CREATE UNIQUE INDEX IF NOT EXISTS idx_studios_canonical_email "
            "ON studios (canonical_email) "
            "WHERE canonical_email IS NOT NULL AND canonical_email <> ''"
        )
        conn.commit()
    except Exception as idx_err:
        conn.rollback()
        logger.warning(f"idx_studios_canonical_email warning: {idx_err}")

    # Backfill referral_code for existing studios
    try:
        cursor.execute("SELECT id FROM studios WHERE referral_code IS NULL OR referral_code = ''")
        for (sid,) in cursor.fetchall():
            cursor.execute("UPDATE studios SET referral_code = %s WHERE id = %s", (_generate_referral_code(cursor), sid))
        conn.commit()
    except Exception as rf_err:
        conn.rollback()
        logger.warning(f"referral_code backfill warning: {rf_err}")

    conn.close()


try:
    init_db()
except Exception:
    logger.exception("Startup init_db() failed; app booting in degraded mode")


def check_and_sync_plan(cursor, conn, studio_id: str) -> str:
    """Checks if a paid plan has expired and downgrades it to free automatically."""
    cursor.execute(
        """
        SELECT plan_type,
               (plan_expiry IS NOT NULL AND CURRENT_TIMESTAMP > plan_expiry) AS is_expired
        FROM studios
        WHERE id = %s
        """,
        (studio_id,)
    )
    row = cursor.fetchone()
    if not row:
        return "free"
    plan_type, is_expired = row[0] or "free", bool(row[1])
    if plan_type in ("event_149", "pro", "pro_yearly", "plus_monthly", "plus_yearly") and is_expired:
        cursor.execute(
            "UPDATE studios SET plan_type = 'free', plan_expiry = NULL, event_pass_bonus_photos = 0 WHERE id = %s",
            (studio_id,)
        )
        return "free"
    return plan_type

def compute_photo_hash(file_bytes: bytes) -> str:
    return hashlib.sha256(file_bytes).hexdigest()


def compress_image(file_bytes: bytes, max_bytes: int = 4500000) -> bytes:
    """Ensure image is JPEG/PNG (AWS Rekognition compatible) and <= max_bytes."""
    try:
        is_jpeg_or_png = (
            file_bytes.startswith(b"\xff\xd8\xff")
            or file_bytes.startswith(b"\x89PNG\r\n\x1a\n")
        )
        if is_jpeg_or_png and len(file_bytes) <= max_bytes:
            return file_bytes
        img = Image.open(io.BytesIO(file_bytes))
        img = ImageOps.exif_transpose(img)
        img = img.convert("RGB")
        if len(file_bytes) > max_bytes:
            img.thumbnail((1920, 1920), Image.Resampling.LANCZOS)
        quality = 85
        while quality >= 20:
            output = io.BytesIO()
            img.save(output, format="JPEG", quality=quality)
            compressed = output.getvalue()
            if len(compressed) <= max_bytes:
                return compressed
            quality -= 10
        img.thumbnail((800, 800), Image.Resampling.LANCZOS)
        output = io.BytesIO()
        img.save(output, format="JPEG", quality=60)
        return output.getvalue()
    except Exception as e:
        print(f"Image compression error: {e}")
        return file_bytes


# ==========================================
# AWS REKOGNITION HELPER FUNCTIONS
# ==========================================
def rekognition_create_collection(event_id: str) -> str:
    collection_id = f"winlens_{event_id}".replace("-", "_")
    for _ in range(3):
        try:
            rekognition_client.create_collection(CollectionId=collection_id)
            return collection_id
        except rekognition_client.exceptions.ResourceAlreadyExistsException:
            return collection_id
        except ClientError as e:
            if e.response["Error"]["Code"] == "ThrottlingException":
                time.sleep(2)
                continue
            raise HTTPException(status_code=500, detail=f"Collection create failed: {e}")
    raise HTTPException(status_code=500, detail="Collection create failed after retries")


# ==========================================
# CLOUDFLARE R2 DUAL-MODE STORAGE HELPERS
# ==========================================
STORAGE_MODE = os.environ.get("STORAGE_MODE", "cloudinary").strip().lower()
R2_ENDPOINT_URL = os.environ.get("R2_ENDPOINT_URL", "").strip()
R2_ACCESS_KEY_ID = os.environ.get("R2_ACCESS_KEY_ID", "").strip()
R2_SECRET_ACCESS_KEY = os.environ.get("R2_SECRET_ACCESS_KEY", "").strip()
R2_BUCKET = os.environ.get("R2_BUCKET", "winlens-photos").strip()
R2_PUBLIC_BASE_URL = os.environ.get("R2_PUBLIC_BASE_URL", "").strip().rstrip("/")
_r2_client_instance = None

ALLOWED_R2_IMAGE_TYPES = {
    "image/jpeg": "jpg",
    "image/jpg": "jpg",
    "image/png": "png",
    "image/webp": "webp",
    "image/heic": "heic",
    "image/heif": "heif",
}


def is_r2_configured() -> bool:
    return bool(
        R2_ENDPOINT_URL
        and R2_ACCESS_KEY_ID
        and R2_SECRET_ACCESS_KEY
        and R2_BUCKET
        and R2_PUBLIC_BASE_URL
    )


def get_r2_client():
    global _r2_client_instance
    if _r2_client_instance is None:
        if not is_r2_configured():
            raise RuntimeError("Cloudflare R2 is not configured")
        _r2_client_instance = boto3.client(
            "s3",
            endpoint_url=R2_ENDPOINT_URL,
            aws_access_key_id=R2_ACCESS_KEY_ID,
            aws_secret_access_key=R2_SECRET_ACCESS_KEY,
            region_name="auto",
        )
    return _r2_client_instance


def extract_r2_key_from_url(photo_url: str):
    if not R2_PUBLIC_BASE_URL or not photo_url:
        return None
    base = R2_PUBLIC_BASE_URL.rstrip("/") + "/"
    if photo_url.startswith(base):
        return photo_url[len(base):]
    return None


def is_valid_event_r2_url(photo_url: str, event_id: str) -> bool:
    try:
        if not R2_PUBLIC_BASE_URL or not photo_url or not event_id:
            return False
        if re.search(r'[\s"\'<>`\\]', photo_url):
            return False
        parsed = urlparse(photo_url)
        base_parsed = urlparse(R2_PUBLIC_BASE_URL)
        if parsed.scheme != "https" or parsed.hostname != base_parsed.hostname:
            return False
        base_path = base_parsed.path.rstrip("/")
        expected_prefix = f"{base_path}/events/{event_id}/"
        if not parsed.path.startswith(expected_prefix):
            return False
        if parsed.query or parsed.fragment:
            return False
        if ".." in parsed.path or "%2e" in parsed.path.lower():
            return False
        return True
    except Exception:
        return False


def r2_delete_object_by_url(photo_url: str) -> bool:
    key = extract_r2_key_from_url(photo_url)
    if not key or not is_r2_configured():
        return False
    get_r2_client().delete_object(Bucket=R2_BUCKET, Key=key)
    return True


def r2_get_download_url(photo_url: str, expires_in: int = 3600) -> str:
    """Return a presigned R2 GET URL with Content-Disposition: attachment for direct download."""
    key = extract_r2_key_from_url(photo_url)
    if not key or not is_r2_configured():
        return photo_url
    try:
        filename = key.rsplit("/", 1)[-1] or "photo.jpg"
        safe_name = re.sub(r'[^A-Za-z0-9._-]', '_', filename)
        return get_r2_client().generate_presigned_url(
            ClientMethod="get_object",
            Params={
                "Bucket": R2_BUCKET,
                "Key": key,
                "ResponseContentDisposition": f'attachment; filename="{safe_name}"',
            },
            ExpiresIn=expires_in,
        )
    except Exception as e:
        logger.warning(f"R2 presigned download URL failed: {e}")
        return photo_url


def r2_delete_event_prefix(event_id: str) -> int:
    if not is_r2_configured() or not event_id:
        return 0
    s3 = get_r2_client()
    prefix = f"events/{event_id}/"
    deleted = 0
    paginator = s3.get_paginator("list_objects_v2")
    for page in paginator.paginate(Bucket=R2_BUCKET, Prefix=prefix):
        items = page.get("Contents", [])
        if not items:
            continue
        objs = [{"Key": obj["Key"]} for obj in items]
        s3.delete_objects(Bucket=R2_BUCKET, Delete={"Objects": objs, "Quiet": True})
        deleted += len(objs)
    return deleted


def rekognition_index_faces_from_url(collection_id: str, image_url: str) -> list:
    img_data = None
    try:
        r2_key = extract_r2_key_from_url(image_url)
        if r2_key and is_r2_configured():
            try:
                img_data = get_r2_client().get_object(Bucket=R2_BUCKET, Key=r2_key)["Body"].read()
            except Exception as r2_err:
                print(f"R2 direct read fallback for indexing: {r2_err}")
        MAX_REK_DL = 25 * 1024 * 1024
        def _stream_download(url_to_get: str):
            with http_requests.get(url_to_get, timeout=15, allow_redirects=False, stream=True) as resp:
                resp.raise_for_status()
                chunks = []
                total = 0
                for ch in resp.iter_content(chunk_size=65536):
                    if not ch:
                        continue
                    total += len(ch)
                    if total > MAX_REK_DL:
                        raise ValueError("Image exceeded 25 MB download cap")
                    chunks.append(ch)
                return b"".join(chunks)
        # Fetch lightweight 1600px JPEG for AWS Rekognition (original full-res stays untouched in Cloudinary/DB)
        if img_data is None and "res.cloudinary.com/" in image_url and "/upload/" in image_url:
            ai_url = image_url.replace("/upload/", "/upload/w_1600,q_85,f_jpg/", 1)
            try:
                cand = _stream_download(ai_url)
                if cand:
                    img_data = cand
            except Exception:
                pass
        if img_data is None:
            img_data = _stream_download(image_url)
        img_data = compress_image(img_data)
    except Exception as e:
        print(f"Image download failed: {e}")
        return []

    try:
        response = rekognition_client.index_faces(
            CollectionId=collection_id,
            Image={"Bytes": img_data},
            ExternalImageId=str(uuid.uuid4())[:64],
            DetectionAttributes=[],
            MaxFaces=1000,
            QualityFilter="AUTO",
        )
        face_records = response.get("FaceRecords", [])
        return [r["Face"]["FaceId"] for r in face_records]
    except ClientError as e:
        record_error(exc=e, layer="API", severity="warning", endpoint="rekognition.index_faces", method="INTERNAL")
        print(f"Index faces error: {e}")
        return []


def rekognition_search_faces_by_image(collection_id: str, selfie_bytes: bytes) -> list:
    selfie_bytes = compress_image(selfie_bytes)
    try:
        response = rekognition_client.search_faces_by_image(
            CollectionId=collection_id,
            Image={"Bytes": selfie_bytes},
            FaceMatchThreshold=85,
            MaxFaces=250,
        )
        matches = response.get("FaceMatches", [])
        return [m["Face"]["FaceId"] for m in matches]
    except ClientError as e:
        error_code = e.response["Error"]["Code"]
        if error_code == "InvalidParameterException":
            return []
        if error_code == "InvalidImageFormatException":
            raise HTTPException(status_code=400, detail="Unsupported image format. Please upload a valid JPEG or PNG selfie.")
        logger.warning(f"Search faces error ({error_code}): {e}")
        raise HTTPException(status_code=500, detail="Face search failed. Please try a different selfie.")


def rekognition_delete_collection(collection_id: str):
    try:
        rekognition_client.delete_collection(CollectionId=collection_id)
    except ClientError as e:
        print(f"Collection delete warning: {e}")


# ==========================================
# STUDIO AUTH & PROFILE ROUTES
# ==========================================
DAILY_SIGNUP_OTP_CAP = 40
DAILY_EXPIRY_REMINDER_CAP = 25
DAILY_PAYMENT_EMAIL_CAP = 20
DAILY_PASSWORD_RESET_CAP = 15


def _today_ist_str() -> str:
    tz = datetime.timezone(datetime.timedelta(hours=5, minutes=30))
    return datetime.datetime.now(tz).strftime("%Y-%m-%d")


def _try_reserve_daily_email(category: str, limit: int) -> bool:
    """Atomically reserve 1 daily email slot in PostgreSQL (shared across workers)."""
    day = _today_ist_str()
    conn = get_db_connection()
    cur = conn.cursor()
    try:
        cur.execute(
            "INSERT INTO daily_email_quota (day_ist, category, sent_count) VALUES (%s, %s, 0) ON CONFLICT DO NOTHING",
            (day, category),
        )
        cur.execute(
            "UPDATE daily_email_quota SET sent_count = sent_count + 1 WHERE day_ist = %s AND category = %s AND sent_count < %s RETURNING sent_count",
            (day, category, limit),
        )
        ok = cur.fetchone() is not None
        conn.commit()
        return ok
    except Exception:
        conn.rollback()
        return False
    finally:
        conn.close()


def _refund_daily_email(category: str):
    """Release a reserved slot if the email API call failed."""
    day = _today_ist_str()
    conn = get_db_connection()
    cur = conn.cursor()
    try:
        cur.execute(
            "UPDATE daily_email_quota SET sent_count = GREATEST(0, sent_count - 1) WHERE day_ist = %s AND category = %s",
            (day, category),
        )
        conn.commit()
    except Exception:
        conn.rollback()
    finally:
        conn.close()


def _validate_strong_password(password: str):
    if len(password) < 8:
        raise HTTPException(status_code=400, detail="Password must be at least 8 characters long.")
    if not re.search(r"[A-Z]", password):
        raise HTTPException(status_code=400, detail="Password must include at least 1 capital letter (A-Z).")
    if not re.search(r"[0-9]", password):
        raise HTTPException(status_code=400, detail="Password must include at least 1 number (0-9).")
    if not re.search(r"[^A-Za-z0-9]", password):
        raise HTTPException(status_code=400, detail="Password must include at least 1 special character (!@#$%&*).")


def _hash_signup_otp(canonical_email: str, otp: str) -> str:
    key = (JWT_SECRET or "").encode("utf-8")
    return hmac.new(key, f"signup-otp:{canonical_email}:{otp}".encode("utf-8"), hashlib.sha256).hexdigest()


@app.post("/api/studio/send-signup-otp")
def send_signup_otp(
    request: Request,
    name: str = Form(...),
    email: str = Form(...),
    password: str = Form(...),
):
    import secrets
    _otp_ip = get_client_ip(request)
    rate_limiter.check("signup_otp", _otp_ip, limit=3, window_seconds=300)
    rate_limiter.check("signup_otp_day", _otp_ip, limit=5, window_seconds=86400)
    clean_name = name.strip()
    if not clean_name or len(clean_name) > 100:
        raise HTTPException(status_code=400, detail="Studio name must be between 1 and 100 characters.")
    validate_password_length(password)
    _validate_strong_password(password)
    clean_email = email.strip().lower()
    if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", clean_email):
        raise HTTPException(status_code=400, detail="Please enter a valid email address.")
    if is_disposable_email(clean_email):
        raise HTTPException(status_code=400, detail="Temporary/disposable emails are not allowed. Please use a real email address.")
    canonical_email = normalize_email_for_dedup(clean_email)

    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute("SELECT id FROM studios WHERE canonical_email = %s LIMIT 1", (canonical_email,))
        if cursor.fetchone():
            raise HTTPException(status_code=400, detail="An account with this email already exists. Please sign in.")
        cursor.execute(
            "SELECT EXTRACT(EPOCH FROM (CURRENT_TIMESTAMP - created_at)) FROM signup_otps WHERE canonical_email = %s",
            (canonical_email,),
        )
        prev_otp = cursor.fetchone()
        if prev_otp and prev_otp[0] is not None and float(prev_otp[0]) < 60:
            raise HTTPException(
                status_code=429,
                detail="Please wait a minute before requesting a new verification code.",
            )
    finally:
        conn.close()

    if not _try_reserve_daily_email("signup_otp", DAILY_SIGNUP_OTP_CAP):
        raise HTTPException(
            status_code=429,
            detail="Email verification is temporarily busy. Please use Continue with Google for instant signup!",
        )
    otp = f"{secrets.randbelow(900000) + 100000}"
    otp_hash = _hash_signup_otp(canonical_email, otp)
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            """
            INSERT INTO signup_otps (canonical_email, email, otp_hash, expires_at, attempts, created_at)
            VALUES (%s, %s, %s, CURRENT_TIMESTAMP + INTERVAL '10 minutes', 0, CURRENT_TIMESTAMP)
            ON CONFLICT (canonical_email) DO UPDATE SET
                email = EXCLUDED.email,
                otp_hash = EXCLUDED.otp_hash,
                expires_at = EXCLUDED.expires_at,
                attempts = 0,
                created_at = CURRENT_TIMESTAMP
            """,
            (canonical_email, clean_email, otp_hash),
        )
        conn.commit()
    except Exception:
        _refund_daily_email("signup_otp")
        raise
    finally:
        conn.close()

    subject = f"{otp} is your WinLens Studio verification code"
    text_body = (
        f"Hi {clean_name},\n\n"
        f"Your WinLens Studio verification code is: {otp}\n"
        f"This code expires in 10 minutes. Do not share it with anyone.\n\n"
        f"If you did not request this, you can safely ignore this email."
    )
    html_body = (
        '<div style="font-family:Inter,Arial,sans-serif;background:#f8fafc;padding:24px;">'
        '<div style="max-width:480px;margin:0 auto;background:#ffffff;border:1px solid #e2e8f0;border-radius:14px;overflow:hidden;">'
        '<div style="background:#0f172a;padding:16px 22px;color:#e5c158;font-weight:800;font-size:16px;">WinLens Studio</div>'
        '<div style="padding:22px;color:#1e293b;text-align:center;">'
        f'<p style="margin:0 0 8px;font-size:14px;">Hi <strong>{html_lib.escape(clean_name)}</strong>,</p>'
        '<p style="margin:0 0 16px;font-size:13px;color:#475569;">Enter this 6-digit code to verify your email and activate your free studio account:</p>'
        f'<div style="display:inline-block;background:#0f172a;color:#f5d76e;font-size:28px;font-weight:800;letter-spacing:8px;padding:12px 24px;border-radius:12px;margin:4px 0 16px;">{otp}</div>'
        '<p style="margin:0;font-size:12px;color:#64748b;">Expires in 10 minutes · Never share this code with anyone.</p>'
        '</div></div></div>'
    )
    sent = _send_winlens_email(clean_email, subject, html_body, text_body)
    if not sent:
        _refund_daily_email("signup_otp")
        _dc = None
        try:
            _dc = get_db_connection()
            _dcur = _dc.cursor()
            _dcur.execute("DELETE FROM signup_otps WHERE canonical_email = %s", (canonical_email,))
            _dc.commit()
        except Exception:
            pass
        finally:
            if _dc:
                _dc.close()
        raise HTTPException(
            status_code=503,
            detail="Could not send verification email right now. Please use Continue with Google or try again shortly."
        )
    return {"status": "success", "message": "Verification code sent to your email."}


@app.post("/api/studio/register")
def register_studio(
    request: Request,
    name: str = Form(...),
    email: str = Form(...),
    password: str = Form(...),
    cloud_name: str = Form(default=""),
    api_key: str = Form(default=""),
    api_secret: str = Form(default=""),
    developer_code: str = Form(default=""),
    referral_code: str = Form(default=""),
    otp: str = Form(default="")
):
    rate_limiter.check("register", get_client_ip(request), limit=5, window_seconds=300)
    clean_name = name.strip()
    if not clean_name or len(clean_name) > 100:
        raise HTTPException(status_code=400, detail="Studio name must be between 1 and 100 characters.")
    _validate_strong_password(password)
    cloud_name = cloud_name.strip()
    api_key = api_key.strip()
    api_secret = api_secret.strip()
    email = email.strip().lower()
    if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", email):
        raise HTTPException(status_code=400, detail="Please enter a valid email address.")
    if is_disposable_email(email):
        raise HTTPException(status_code=400, detail="Temporary/disposable emails are not allowed. Please use a real email address.")
    canonical_email = normalize_email_for_dedup(email)
    signup_ip = get_client_ip(request)

    has_cloudinary = bool(cloud_name and api_key and api_secret)
    if cloud_name or api_key or api_secret:
        if not has_cloudinary:
            raise HTTPException(
                status_code=400,
                detail="Please fill all 3 Cloudinary fields or leave them blank to connect later."
            )
        try:
            cloudinary.api.ping(cloud_name=cloud_name, api_key=api_key, api_secret=api_secret)
        except Exception:
            raise HTTPException(
                status_code=400,
                detail="Invalid Cloudinary credentials. Please check your Cloud Name, API Key and API Secret."
            )

    plan = "pro" if (DEVELOPER_CODE and hmac.compare_digest(developer_code.encode("utf-8"), DEVELOPER_CODE.encode("utf-8"))) else "free"
    hashed_pw = hash_password(password)
    encrypted_secret = encrypt_api_secret(api_secret) if has_cloudinary else ""
    conn = get_db_connection()
    cursor = conn.cursor()
    studio_id = f"studio_{uuid.uuid4().hex[:8]}"
    try:
        cursor.execute("SELECT id FROM studios WHERE canonical_email = %s LIMIT 1", (canonical_email,))
        if cursor.fetchone():
            raise HTTPException(status_code=400, detail="An account with this email already exists.")
        clean_otp = re.sub(r"\D", "", (otp or "").strip())
        if len(clean_otp) != 6:
            raise HTTPException(status_code=400, detail="Please enter the 6-digit verification code sent to your email.")
        cursor.execute(
            "SELECT otp_hash, CURRENT_TIMESTAMP > expires_at, COALESCE(attempts, 0) FROM signup_otps WHERE canonical_email = %s FOR UPDATE",
            (canonical_email,),
        )
        otp_row = cursor.fetchone()
        if not otp_row:
            raise HTTPException(status_code=400, detail="Verification code not found. Please request a new code.")
        stored_hash, is_expired, attempts = otp_row
        if is_expired:
            cursor.execute("DELETE FROM signup_otps WHERE canonical_email = %s", (canonical_email,))
            conn.commit()
            raise HTTPException(status_code=400, detail="Verification code expired. Please request a new code.")
        if int(attempts or 0) >= 5:
            cursor.execute("DELETE FROM signup_otps WHERE canonical_email = %s", (canonical_email,))
            conn.commit()
            raise HTTPException(status_code=400, detail="Too many wrong attempts. Please request a new verification code.")
        if not hmac.compare_digest(_hash_signup_otp(canonical_email, clean_otp), stored_hash):
            cursor.execute("UPDATE signup_otps SET attempts = COALESCE(attempts, 0) + 1 WHERE canonical_email = %s", (canonical_email,))
            conn.commit()
            raise HTTPException(status_code=400, detail="Invalid verification code. Please check your email and try again.")
        cursor.execute("DELETE FROM signup_otps WHERE canonical_email = %s", (canonical_email,))
        cursor.execute("SELECT COUNT(*) FROM studios WHERE signup_ip = %s AND signup_ip IS NOT NULL AND signup_ip != ''", (signup_ip,))
        dup_ip_flag = bool((cursor.fetchone() or [0])[0] >= 1 and signup_ip not in ("", "unknown"))
        my_ref_code = _generate_referral_code(cursor)
        referrer_id = _resolve_valid_referrer(cursor, referral_code, canonical_email, signup_ip, exclude_studio_id=studio_id)
        cursor.execute(
            "INSERT INTO studios (id, name, email, canonical_email, signup_ip, duplicate_ip_flag, referral_code, referred_by, referral_rewarded, referral_count, password, cloud_name, api_key, api_secret, plan_type, photos_uploaded) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, FALSE, 0, %s, %s, %s, %s, %s, 0)",
            (studio_id, clean_name, email, canonical_email, signup_ip, dup_ip_flag, my_ref_code, referrer_id, hashed_pw, cloud_name, api_key, encrypted_secret, plan)
        )
        if dup_ip_flag:
            record_error(
                layer="SECURITY",
                severity="warning",
                endpoint="/api/studio/register",
                method="POST",
                error_type="DuplicateSignupIP",
                message=f"Multiple studio signups from same IP ({signup_ip}) — new studio: {clean_name} ({email})",
                file_name="main.py",
                fix_hint="Review in Admin Console if this is a free-tier multi-account signup or shared studio Wi-Fi.",
            )
        conn.commit()
        token = create_access_token(studio_id, "studio", {"name": clean_name})
        return {
            "status": "success",
            "access_token": token,
            "studio_id": studio_id,
            "studio_name": clean_name,
            "plan_type": plan,
            "photos_uploaded": 0,
            "free_limit": _photo_limit_for_plan(plan),
            "plan_expiry": None,
            "cloudinary_connected": has_cloudinary,
        }
    except IntegrityError:
        conn.rollback()
        raise HTTPException(status_code=400, detail="Email already exists")
    finally:
        conn.close()


@app.post("/api/studio/login")
def studio_login(request: Request, email: str = Form(...), password: str = Form(...)):
    rate_limiter.check("studio_login", get_client_ip(request), limit=10, window_seconds=60)
    email = email.strip().lower()
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        "SELECT id, name, password, plan_type, photos_uploaded, TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD'), cloud_name, api_key, api_secret, COALESCE(bonus_photo_credits, 0), custom_qr_logo, COALESCE(event_pass_bonus_photos, 0) FROM studios WHERE LOWER(email)=%s",
        (email,)
    )
    studio = cursor.fetchone()
    if not studio:
        conn.close()
        raise HTTPException(status_code=401, detail="Invalid credentials")

    studio_id, studio_name, stored_pw, _, photos_uploaded, expiry_str, c_name, a_key, a_secret, bonus_credits, custom_qr_logo, event_pass_bonus = studio
    is_valid, needs_rehash = verify_password(password, stored_pw)
    if not is_valid:
        conn.close()
        raise HTTPException(status_code=401, detail="Invalid credentials")

    if needs_rehash:
        cursor.execute("UPDATE studios SET password = %s WHERE id = %s", (hash_password(password), studio_id))
        conn.commit()

    active_plan = check_and_sync_plan(cursor, conn, studio_id)
    conn.commit()
    conn.close()

    token = create_access_token(studio_id, "studio", {"name": studio_name})
    return {
        "status": "success",
        "access_token": token,
        "studio_id": studio_id,
        "studio_name": studio_name,
        "plan_type": active_plan,
        "photos_uploaded": photos_uploaded or 0,
        "free_limit": _photo_limit_for_plan(active_plan, bonus_credits or 0, event_pass_bonus or 0),
        "plan_expiry": expiry_str if active_plan in ("event_149", "pro", "pro_yearly", "plus_monthly", "plus_yearly") else None,
        "cloudinary_connected": bool(c_name and a_key and a_secret),
        "custom_qr_logo": (custom_qr_logo or "") if active_plan in ("pro", "pro_yearly", "plus_monthly", "plus_yearly", "developer") else "",
    }


@app.post("/api/studio/google-auth")
def studio_google_auth(request: Request, credential: str = Form(...), referral_code: str = Form(default="")):
    rate_limiter.check("google_auth", get_client_ip(request), limit=15, window_seconds=60)
    if not GOOGLE_CLIENT_ID:
        raise HTTPException(
            status_code=503,
            detail="Google Sign-In is not configured yet. Set GOOGLE_CLIENT_ID in backend environment."
        )
    try:
        resp = http_requests.get(
            "https://oauth2.googleapis.com/tokeninfo",
            params={"id_token": credential},
            timeout=10,
        )
    except Exception as g_err:
        record_error(exc=g_err, layer="API", severity="warning", endpoint="/api/studio/google-auth", method="POST")
        raise HTTPException(status_code=502, detail="Could not reach Google to verify login.")

    if resp.status_code != 200:
        raise HTTPException(status_code=401, detail="Invalid Google token.")

    info = resp.json()
    if info.get("aud") != GOOGLE_CLIENT_ID:
        raise HTTPException(status_code=401, detail="Google token audience mismatch.")
    if info.get("iss") not in ("accounts.google.com", "https://accounts.google.com"):
        raise HTTPException(status_code=401, detail="Invalid Google token issuer.")
    if str(info.get("email_verified")).lower() != "true":
        raise HTTPException(status_code=401, detail="Google email is not verified.")

    email = (info.get("email") or "").strip().lower()
    if not email:
        raise HTTPException(status_code=400, detail="Google account email missing.")

    google_name = (info.get("name") or email.split("@")[0]).strip()[:100]

    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            "SELECT id, name, plan_type, photos_uploaded, TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD'), cloud_name, api_key, api_secret, COALESCE(bonus_photo_credits, 0), custom_qr_logo, COALESCE(event_pass_bonus_photos, 0) FROM studios WHERE LOWER(email)=%s",
            (email,)
        )
        studio = cursor.fetchone()
        is_new = False
        if studio:
            studio_id, studio_name, _, photos_uploaded, expiry_str, c_name, a_key, a_secret, bonus_credits, custom_qr_logo, event_pass_bonus = studio
            active_plan = check_and_sync_plan(cursor, conn, studio_id)
            conn.commit()
            cloudinary_connected = bool(c_name and a_key and a_secret)
        else:
            if is_disposable_email(email):
                raise HTTPException(status_code=400, detail="Temporary/disposable emails are not allowed.")
            canonical_email = normalize_email_for_dedup(email)
            cursor.execute("SELECT id FROM studios WHERE canonical_email = %s LIMIT 1", (canonical_email,))
            if cursor.fetchone():
                raise HTTPException(status_code=400, detail="An account with this Gmail address already exists.")
            signup_ip = get_client_ip(request)
            cursor.execute("SELECT COUNT(*) FROM studios WHERE signup_ip = %s AND signup_ip IS NOT NULL AND signup_ip != ''", (signup_ip,))
            dup_ip_flag = bool((cursor.fetchone() or [0])[0] >= 1 and signup_ip not in ("", "unknown"))
            is_new = True
            studio_id = f"studio_{uuid.uuid4().hex[:8]}"
            studio_name = google_name
            random_pw = hash_password(uuid.uuid4().hex + uuid.uuid4().hex)
            my_ref_code = _generate_referral_code(cursor)
            referrer_id = _resolve_valid_referrer(cursor, referral_code, canonical_email, signup_ip, exclude_studio_id=studio_id)
            try:
                cursor.execute(
                    "INSERT INTO studios (id, name, email, canonical_email, signup_ip, duplicate_ip_flag, referral_code, referred_by, referral_rewarded, referral_count, password, cloud_name, api_key, api_secret, plan_type, photos_uploaded) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, FALSE, 0, %s, '', '', '', 'free', 0)",
                    (studio_id, studio_name, email, canonical_email, signup_ip, dup_ip_flag, my_ref_code, referrer_id, random_pw)
                )
            except IntegrityError:
                conn.rollback()
                raise HTTPException(status_code=409, detail="An account with this email already exists. Please try signing in again.")
            if dup_ip_flag:
                record_error(
                    layer="SECURITY",
                    severity="warning",
                    endpoint="/api/studio/google-auth",
                    method="POST",
                    error_type="DuplicateSignupIP",
                    message=f"Multiple Google studio signups from same IP ({signup_ip}) — new studio: {studio_name} ({email})",
                    file_name="main.py",
                    fix_hint="Review in Admin Console if this is a free-tier multi-account signup or shared studio Wi-Fi.",
                )
            conn.commit()
            active_plan = "free"
            photos_uploaded = 0
            bonus_credits = 0
            event_pass_bonus = 0
            custom_qr_logo = ""
            expiry_str = None
            cloudinary_connected = False

        token = create_access_token(studio_id, "studio", {"name": studio_name})
        return {
            "status": "success",
            "is_new": is_new,
            "access_token": token,
            "studio_id": studio_id,
            "studio_name": studio_name,
            "plan_type": active_plan,
            "photos_uploaded": photos_uploaded or 0,
            "free_limit": _photo_limit_for_plan(active_plan, bonus_credits or 0, event_pass_bonus or 0),
            "plan_expiry": expiry_str if active_plan in ("event_149", "pro", "pro_yearly", "plus_monthly", "plus_yearly") else None,
            "cloudinary_connected": cloudinary_connected,
            "custom_qr_logo": (custom_qr_logo or "") if active_plan in ("pro", "pro_yearly", "plus_monthly", "plus_yearly", "developer") else "",
        }
    finally:
        conn.close()


@app.post("/api/studio/connect-cloudinary")
def connect_studio_cloudinary(
    cloud_name: str = Form(...),
    api_key: str = Form(...),
    api_secret: str = Form(...),
    auth: dict = Depends(require_studio)
):
    studio_id = auth["sub"]
    cloud_name = cloud_name.strip()
    api_key = api_key.strip()
    api_secret = api_secret.strip()
    if not (cloud_name and api_key and api_secret):
        raise HTTPException(status_code=400, detail="Please enter Cloud Name, API Key and API Secret.")
    try:
        cloudinary.api.ping(cloud_name=cloud_name, api_key=api_key, api_secret=api_secret)
    except Exception as c_err:
        record_error(exc=c_err, layer="API", severity="warning", endpoint="/api/studio/connect-cloudinary", method="POST")
        raise HTTPException(
            status_code=400,
            detail="Invalid Cloudinary credentials. Please check your Cloud Name, API Key and API Secret."
        )
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            "UPDATE studios SET cloud_name = %s, api_key = %s, api_secret = %s WHERE id = %s",
            (cloud_name, api_key, encrypt_api_secret(api_secret), studio_id)
        )
        conn.commit()
    finally:
        conn.close()
    with _cloud_usage_lock:
        _cloud_usage_cache.pop(studio_id, None)
    return {"status": "success", "cloudinary_connected": True, "cloud_name": cloud_name}


_cloud_usage_cache = {}
_cloud_usage_lock = threading.Lock()
CLOUD_USAGE_CACHE_TTL = 300  # 5 minutes


def _compute_studio_r2_usage(studio_id: str) -> dict:
    """Sum Cloudflare R2 object sizes & counts for all events belonging to a studio."""
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        active_plan_key = check_and_sync_plan(cursor, conn, studio_id)
        conn.commit()
        cursor.execute("SELECT id FROM events WHERE studio_id = %s", (studio_id,))
        event_ids = [r[0] for r in cursor.fetchall()]
    finally:
        conn.close()

    total_bytes = 0
    object_count = 0
    s3 = get_r2_client()
    paginator = s3.get_paginator("list_objects_v2")
    for eid in event_ids:
        prefix = f"events/{eid}/"
        for page in paginator.paginate(Bucket=R2_BUCKET, Prefix=prefix):
            for obj in page.get("Contents", []) or []:
                total_bytes += int(obj.get("Size") or 0)
                object_count += 1

    used_mb = round(total_bytes / (1024 ** 2), 2)
    used_gb = round(total_bytes / (1024 ** 3), 3)
    limit_gb = STORAGE_LIMIT_GB_BY_PLAN.get((active_plan_key or "free").lower(), 1.0)
    used_percent = round(min(100.0, (total_bytes / (limit_gb * (1024 ** 3))) * 100.0), 2)
    return {
        "status": "success",
        "storage_mode": "r2",
        "provider": "WinLens Cloud (R2)",
        "plan_type": active_plan_key,
        "r2_used_bytes": total_bytes,
        "r2_used_mb": used_mb,
        "r2_used_gb": used_gb,
        "r2_photo_count": object_count,
        "r2_limit_gb": limit_gb,
        "r2_free_limit_gb": limit_gb,
        "storage_used_gb": round(total_bytes / (1024 ** 3), 2),
        "used_percent": used_percent,
    }


@app.get("/api/studio/storage-usage")
@app.get("/api/studio/cloudinary-usage")
def get_cloudinary_usage(auth: dict = Depends(require_studio)):
    studio_id = auth["sub"]
    now = time.monotonic()
    with _cloud_usage_lock:
        cached = _cloud_usage_cache.get(studio_id)
        if cached and cached[0] > now:
            return cached[1]

    # When STORAGE_MODE is R2, return live Cloudflare R2 usage instead of legacy Cloudinary credits
    if STORAGE_MODE == "r2" and is_r2_configured():
        try:
            payload = _compute_studio_r2_usage(studio_id)
            with _cloud_usage_lock:
                _cloud_usage_cache[studio_id] = (now + CLOUD_USAGE_CACHE_TTL, payload)
            return payload
        except Exception as e:
            record_error(exc=e, layer="API", severity="warning", endpoint="/api/studio/storage-usage", method="GET")
            logger.warning(f"R2 usage fetch failed for {studio_id}: {e}")
            return {
                "status": "success",
                "storage_mode": "r2",
                "provider": "WinLens Cloud (R2)",
                "r2_used_bytes": 0,
                "r2_used_mb": 0,
                "r2_used_gb": 0,
                "r2_photo_count": 0,
                "used_percent": 0,
            }

    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            "SELECT cloud_name, api_key, api_secret FROM studios WHERE id = %s",
            (studio_id,)
        )
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Studio not found")
        c_name, a_key, a_secret = row
        if not (c_name and a_key and a_secret):
            return {"status": "not_connected"}
        a_secret = decrypt_api_secret(a_secret)
    finally:
        conn.close()

    try:
        usage = cloudinary.api.usage(
            cloud_name=c_name, api_key=a_key, api_secret=a_secret
        )
        storage_bytes = float((usage.get("storage") or {}).get("usage") or 0)
        storage_used_gb = round(storage_bytes / (1024 ** 3), 2)

        credits_obj = usage.get("credits") or {}
        credits_used = round(float(credits_obj.get("usage") or 0), 2)
        credits_limit = round(float(credits_obj.get("limit") or 25), 2)
        credits_free = round(max(credits_limit - credits_used, 0), 2)
        used_percent = credits_obj.get("used_percent")
        if used_percent is None:
            used_percent = (credits_used / credits_limit * 100) if credits_limit > 0 else 0
        used_percent = round(min(100.0, max(0.0, float(used_percent))), 1)

        payload = {
            "status": "success",
            "plan": usage.get("plan") or "Free",
            "storage_used_gb": storage_used_gb,
            "credits_used": credits_used,
            "credits_limit": credits_limit,
            "credits_free": credits_free,
            "used_percent": used_percent,
        }
        with _cloud_usage_lock:
            _cloud_usage_cache[studio_id] = (now + CLOUD_USAGE_CACHE_TTL, payload)
        return payload
    except Exception as e:
        record_error(exc=e, layer="API", severity="warning", endpoint="/api/studio/cloudinary-usage", method="GET")
        logger.warning(f"Cloudinary usage fetch failed for {studio_id}: {e}")
        return {"status": "unavailable"}


@app.get("/api/studio/me")
def get_studio_me(auth: dict = Depends(require_studio)):
    studio_id = auth["sub"]
    conn = get_db_connection()
    cursor = conn.cursor()
    active_plan = check_and_sync_plan(cursor, conn, studio_id)
    cursor.execute(
        "SELECT name, photos_uploaded, TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD'), cloud_name, api_key, api_secret, COALESCE(bonus_photo_credits, 0), custom_qr_logo, COALESCE(referral_code, ''), COALESCE(referred_by, ''), COALESCE(referral_rewarded, FALSE), COALESCE(referral_count, 0), COALESCE(event_pass_bonus_photos, 0) FROM studios WHERE id = %s",
        (studio_id,)
    )
    row = cursor.fetchone()
    if not row:
        conn.close()
        raise HTTPException(status_code=404, detail="Studio not found")
    ref_code_val = row[8]
    if not ref_code_val:
        ref_code_val = _generate_referral_code(cursor)
        cursor.execute("UPDATE studios SET referral_code = %s WHERE id = %s", (ref_code_val, studio_id))
    conn.commit()
    conn.close()
    return {
        "status": "success",
        "studio_id": studio_id,
        "studio_name": row[0],
        "plan_type": active_plan,
        "photos_uploaded": row[1] or 0,
        "free_limit": _photo_limit_for_plan(active_plan, row[6] or 0, row[12] or 0),
        "bonus_photo_credits": row[6] or 0,
        "event_pass_bonus_photos": row[12] or 0,
        "plan_expiry": row[2] if active_plan in ("event_149", "pro", "pro_yearly", "plus_monthly", "plus_yearly") else None,
        "cloudinary_connected": bool(row[3] and row[4] and row[5]),
        "custom_qr_logo": (row[7] or "") if active_plan in ("pro", "pro_yearly", "plus_monthly", "plus_yearly", "developer") else "",
        "referral_code": ref_code_val,
        "has_referrer": bool(row[9]),
        "referral_rewarded": bool(row[10]),
        "referral_count": row[11] or 0,
    }


@app.post("/api/studio/apply-referral")
def apply_referral_code(
    referral_code: str = Form(...),
    auth: dict = Depends(require_studio)
):
    studio_id = auth["sub"]
    clean_code = (referral_code or "").strip().upper()
    if not clean_code or len(clean_code) < 4:
        raise HTTPException(status_code=400, detail="Enter a valid referral code.")
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            "SELECT canonical_email, email, signup_ip, referred_by, COALESCE(referral_rewarded, FALSE) FROM studios WHERE id = %s FOR UPDATE",
            (studio_id,)
        )
        me = cursor.fetchone()
        if not me:
            raise HTTPException(status_code=404, detail="Studio not found")
        my_canon, my_email, my_ip, existing_ref, already_rewarded = me
        if existing_ref or already_rewarded:
            raise HTTPException(status_code=400, detail="A referral code has already been applied to your studio.")
        my_canon_eff = my_canon or normalize_email_for_dedup(my_email or "")
        referrer_id = _resolve_valid_referrer(cursor, clean_code, my_canon_eff, my_ip or "", exclude_studio_id=studio_id)
        if not referrer_id:
            raise HTTPException(status_code=400, detail="Invalid or self/same-IP referral code.")
        cursor.execute("UPDATE studios SET referred_by = %s WHERE id = %s", (referrer_id, studio_id))
        conn.commit()
        return {
            "status": "success",
            "message": "Referral applied! Subscribe to ₹699+ Pro to unlock +500 bonus photos for you and +300 for your friend."
        }
    finally:
        conn.close()


@app.post("/api/studio/update-name")
def update_studio_name(
    name: str = Form(...),
    auth: dict = Depends(require_studio)
):
    clean_name = name.strip()
    if not clean_name or len(clean_name) > 100:
        raise HTTPException(status_code=400, detail="Studio name must be between 1 and 100 characters.")
    studio_id = auth["sub"]
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute("UPDATE studios SET name = %s WHERE id = %s", (clean_name, studio_id))
        conn.commit()
    finally:
        conn.close()
    return {"status": "success", "studio_name": clean_name}


PAID_QR_LOGO_PLANS = ("pro", "pro_yearly", "plus_monthly", "plus_yearly", "developer")
MAX_QR_LOGO_DATA_LEN = 160_000  # ~115 KB decoded image max


def _validate_qr_logo_data_url(logo_data: str) -> str:
    raw = (logo_data or "").strip()
    if not raw or len(raw) > MAX_QR_LOGO_DATA_LEN:
        raise HTTPException(status_code=400, detail="Logo must be under 115 KB (PNG, JPG, or WebP).")
    m = re.match(r"^data:image/(png|jpeg|webp);base64,([A-Za-z0-9+/=\s]+)$", raw)
    if not m:
        raise HTTPException(status_code=400, detail="Only PNG, JPG, or WebP images are supported (no SVG).")
    fmt, b64_part = m.group(1), re.sub(r"\s+", "", m.group(2))
    try:
        img_bytes = base64.b64decode(b64_part, validate=True)
    except Exception:
        raise HTTPException(status_code=400, detail="Invalid base64 image data.")
    if len(img_bytes) < 16 or len(img_bytes) > 120_000:
        raise HTTPException(status_code=400, detail="Logo file size is invalid.")
    # Verify real image magic bytes (blocks spoofed HTML/SVG/JS)
    is_png = img_bytes.startswith(b"\x89PNG\r\n\x1a\n")
    is_jpg = img_bytes.startswith(b"\xff\xd8\xff")
    is_webp = img_bytes[:4] == b"RIFF" and img_bytes[8:12] == b"WEBP"
    if (fmt == "png" and not is_png) or (fmt == "jpeg" and not is_jpg) or (fmt == "webp" and not is_webp):
        raise HTTPException(status_code=400, detail="Image content does not match its file format.")
    try:
        with Image.open(io.BytesIO(img_bytes)) as _im:
            _im.verify()
    except Exception:
        raise HTTPException(status_code=400, detail="Uploaded logo image is corrupted or invalid.")
    return f"data:image/{fmt};base64,{b64_part}"


@app.post("/api/studio/qr-logo")
def upload_studio_qr_logo(
    logo_data: str = Form(...),
    auth: dict = Depends(require_studio)
):
    studio_id = auth["sub"]
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        active_plan = check_and_sync_plan(cursor, conn, studio_id)
        if active_plan not in PAID_QR_LOGO_PLANS:
            conn.commit()
            raise HTTPException(status_code=403, detail="Custom QR logo is available on Pro & Studio Plus plans.")
        clean_logo = _validate_qr_logo_data_url(logo_data)
        cursor.execute("UPDATE studios SET custom_qr_logo = %s WHERE id = %s", (clean_logo, studio_id))
        conn.commit()
    finally:
        conn.close()
    return {"status": "success", "custom_qr_logo": clean_logo}


@app.delete("/api/studio/qr-logo")
def delete_studio_qr_logo(auth: dict = Depends(require_studio)):
    studio_id = auth["sub"]
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute("UPDATE studios SET custom_qr_logo = NULL WHERE id = %s", (studio_id,))
        conn.commit()
    finally:
        conn.close()
    return {"status": "success", "custom_qr_logo": ""}


@app.post("/api/studio/change-password")
def change_studio_password(
    current_password: str = Form(...),
    new_password: str = Form(...),
    auth: dict = Depends(require_studio)
):
    studio_id = auth["sub"]
    _validate_strong_password(new_password)
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("SELECT name, password FROM studios WHERE id = %s", (studio_id,))
    row = cursor.fetchone()
    if not row:
        conn.close()
        raise HTTPException(status_code=404, detail="Studio not found")
    studio_name, stored_password = row[0], row[1]
    is_valid, _ = verify_password(current_password, stored_password)
    if not is_valid:
        conn.close()
        raise HTTPException(status_code=401, detail="Current password is incorrect.")
    cursor.execute(
        "UPDATE studios SET password = %s, password_changed_at = CURRENT_TIMESTAMP WHERE id = %s",
        (hash_password(new_password), studio_id)
    )
    conn.commit()
    conn.close()
    new_token = create_access_token(studio_id, "studio", {"name": studio_name or ""})
    return {
        "status": "success",
        "message": "Password updated successfully. Older sessions have been signed out.",
        "access_token": new_token,
    }


# ==========================================
# STUDIO EVENTS & UPLOAD ROUTES
# ==========================================
@app.get("/api/studio/events/{studio_id}")
def get_studio_events(studio_id: str, auth: dict = Depends(require_studio)):
    if auth["sub"] != studio_id:
        raise HTTPException(status_code=403, detail="Unauthorized studio access")
    conn = get_db_connection()
    cursor = conn.cursor()
    active_plan = check_and_sync_plan(cursor, conn, studio_id)
    conn.commit()
    cursor.execute(
        """
        SELECT e.id, e.name, e.client_email,
               (SELECT COUNT(*) FROM event_photos ep WHERE ep.event_id = e.id) AS photo_count,
               (SELECT COUNT(*) FROM photo_favorites pf WHERE pf.event_id = e.id) AS fav_count,
               COALESCE(e.event_date, '') AS event_date,
               e.created_at,
               s.plan_expiry
        FROM events e
        JOIN studios s ON e.studio_id = s.id
        WHERE e.studio_id=%s
        ORDER BY e.created_at DESC NULLS LAST
        """,
        (studio_id,)
    )
    events = cursor.fetchall()
    conn.close()
    ev_list = []
    for e in events:
        is_exp, days_left = _is_free_event_expired(e[6], active_plan, e[7])
        ev_list.append({
            "id": e[0],
            "name": e[1],
            "client_email": e[2],
            "photo_count": e[3] or 0,
            "fav_count": e[4] or 0,
            "event_date": e[5] or "",
            "is_expired": is_exp,
            "expires_in_days": days_left,
        })
    return {
        "status": "success",
        "events": ev_list,
    }


@app.post("/api/studio/create-event")
def create_event(
    studio_id: str = Form(...),
    event_name: str = Form(...),
    client_email: str = Form(...),
    client_password: str = Form(...),
    event_date: str = Form(default=""),
    auth: dict = Depends(require_studio)
):
    if auth["sub"] != studio_id:
        raise HTTPException(status_code=403, detail="Unauthorized studio access")
    clean_date = (event_date or "").strip()
    if clean_date and not re.match(r"^\d{4}-\d{2}-\d{2}$", clean_date):
        raise HTTPException(status_code=400, detail="Invalid event date format (use YYYY-MM-DD)")

    lim_conn = get_db_connection()
    try:
        lim_cur = lim_conn.cursor()
        active_plan = check_and_sync_plan(lim_cur, lim_conn, studio_id)
        lim_conn.commit()
        if active_plan in ("free", "event_149"):
            max_ev = FREE_EVENT_LIMIT if active_plan == "free" else EVENT_PASS_EVENT_LIMIT
            lim_cur.execute("SELECT COUNT(*) FROM events WHERE studio_id = %s", (studio_id,))
            ev_count = (lim_cur.fetchone() or [0])[0]
            if ev_count >= max_ev:
                raise HTTPException(
                    status_code=403,
                    detail="FREE_EVENT_LIMIT_REACHED: Your current plan allows 1 active event only. Delete the existing event or upgrade to Pro/Studio Plus."
                )
    finally:
        lim_conn.close()

    clean_client_email = client_email.strip().lower()
    pre_conn = get_db_connection()
    try:
        pre_cur = pre_conn.cursor()
        pre_cur.execute("SELECT 1 FROM events WHERE LOWER(client_email) = %s LIMIT 1", (clean_client_email,))
        if pre_cur.fetchone():
            raise HTTPException(status_code=400, detail="Client email already used")
    finally:
        pre_conn.close()

    event_id = f"event_{uuid.uuid4().hex[:16]}"
    cloudinary_prefix = f"todostudio_events/{event_id}"
    hashed_client_pw = hash_password(client_password)
    collection_id = rekognition_create_collection(event_id)

    conn = get_db_connection()
    try:
        cursor = conn.cursor()
        cursor.execute("SELECT id FROM studios WHERE id = %s FOR UPDATE", (studio_id,))
        active_plan_tx = check_and_sync_plan(cursor, conn, studio_id)
        if active_plan_tx in ("free", "event_149"):
            max_ev_tx = FREE_EVENT_LIMIT if active_plan_tx == "free" else EVENT_PASS_EVENT_LIMIT
            cursor.execute("SELECT COUNT(*) FROM events WHERE studio_id = %s", (studio_id,))
            if (cursor.fetchone() or [0])[0] >= max_ev_tx:
                conn.rollback()
                if collection_id:
                    try:
                        rekognition_delete_collection(collection_id)
                    except Exception:
                        pass
                raise HTTPException(
                    status_code=403,
                    detail="FREE_EVENT_LIMIT_REACHED: Your current plan allows 1 active event only. Delete the existing event or upgrade to Pro/Studio Plus."
                )
        cursor.execute(
            "INSERT INTO events (id, studio_id, name, client_email, client_password, cloudinary_prefix, collection_id, event_date) VALUES (%s, %s, %s, %s, %s, %s, %s, %s)",
            (event_id, studio_id, event_name.strip(), clean_client_email, hashed_client_pw, cloudinary_prefix, collection_id, clean_date or None)
        )
        conn.commit()
        return {"status": "success", "event_id": event_id, "event_date": clean_date}
    except IntegrityError:
        conn.rollback()
        try:
            rekognition_delete_collection(collection_id)
        except Exception:
            logger.warning("Orphan Rekognition cleanup failed for %s", collection_id, exc_info=True)
        raise HTTPException(status_code=400, detail="Client email already used")
    except Exception:
        conn.rollback()
        try:
            rekognition_delete_collection(collection_id)
        except Exception:
            logger.warning("Orphan Rekognition cleanup failed for %s", collection_id, exc_info=True)
        raise
    finally:
        conn.close()


@app.post("/api/studio/rename-event")
def rename_event(
    event_id: str = Form(...),
    event_name: str = Form(...),
    event_date: Optional[str] = Form(default=None),
    auth: dict = Depends(require_studio)
):
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("SELECT studio_id FROM events WHERE id = %s", (event_id,))
    row = cursor.fetchone()
    if not row:
        conn.close()
        raise HTTPException(status_code=404, detail="Event not found")
    if row[0] != auth["sub"]:
        conn.close()
        raise HTTPException(status_code=403, detail="Unauthorized")
    if event_date is not None:
        clean_date = event_date.strip()
        if clean_date and not re.match(r"^\d{4}-\d{2}-\d{2}$", clean_date):
            conn.close()
            raise HTTPException(status_code=400, detail="Invalid event date format (use YYYY-MM-DD)")
        cursor.execute(
            "UPDATE events SET name = %s, event_date = %s WHERE id = %s",
            (event_name.strip(), clean_date or None, event_id),
        )
    else:
        cursor.execute("UPDATE events SET name = %s WHERE id = %s", (event_name.strip(), event_id))
    conn.commit()
    conn.close()
    return {"status": "success", "event_name": event_name.strip(), "event_date": (event_date or "").strip() if event_date is not None else None}


@app.post("/api/studio/reset-client-password")
def reset_client_password(
    event_id: str = Form(...),
    new_password: str = Form(default=""),
    auth: dict = Depends(require_studio)
):
    import secrets, string
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute("SELECT studio_id, name, client_email FROM events WHERE id = %s", (event_id,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Event not found")
        studio_id, event_name, client_email = row
        if studio_id != auth["sub"]:
            raise HTTPException(status_code=403, detail="Unauthorized")
        clean_new = (new_password or "").strip()
        if not clean_new:
            alphabet = string.ascii_letters + string.digits
            clean_new = "WL-" + "".join(secrets.choice(alphabet) for _ in range(6))
        elif len(clean_new) < 4:
            raise HTTPException(status_code=400, detail="Password must be at least 4 characters.")
        else:
            validate_password_length(clean_new)
        cursor.execute(
            "UPDATE events SET client_password = %s WHERE id = %s AND studio_id = %s",
            (hash_password(clean_new), event_id, studio_id)
        )
        conn.commit()
        return {
            "status": "success",
            "message": "Client password updated",
            "event_name": event_name,
            "client_email": client_email,
            "new_password": clean_new,
        }
    finally:
        conn.close()


# --- DIRECT BROWSER-TO-CLOUDINARY SIGNED UPLOAD ---
@app.post("/api/studio/upload-signature")
def get_upload_signature(
    event_id: str = Form(...),
    photo_hash: str = Form(...),
    auth: dict = Depends(require_studio)
):
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute('''
            SELECT e.cloudinary_prefix, s.cloud_name, s.api_key, s.api_secret, s.id, s.photos_uploaded, COALESCE(s.bonus_photo_credits, 0), COALESCE(s.event_pass_bonus_photos, 0)
            FROM events e JOIN studios s ON e.studio_id = s.id
            WHERE e.id = %s
        ''', (event_id,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Event not found")
        prefix, c_name, a_key, a_secret, studio_id, photos_uploaded, bonus_credits, event_pass_bonus = row
        if studio_id != auth["sub"]:
            raise HTTPException(status_code=403, detail="Unauthorized")
        if not (c_name and a_key and a_secret):
            raise HTTPException(status_code=400, detail="CLOUDINARY_NOT_CONNECTED")
        a_secret = decrypt_api_secret(a_secret)

        # Duplicate check before uploading to Cloudinary
        cursor.execute(
            "SELECT photo_url FROM event_photos WHERE event_id=%s AND photo_hash=%s",
            (event_id, photo_hash)
        )
        existing = cursor.fetchone()
        if existing:
            return {"status": "duplicate", "url": existing[0]}

        active_plan = check_and_sync_plan(cursor, conn, studio_id)
        conn.commit()
        if active_plan != "developer" and (photos_uploaded or 0) >= _photo_limit_for_plan(active_plan, bonus_credits or 0, event_pass_bonus or 0):
            err_code = "FREE_LIMIT_REACHED" if active_plan in ("free", "event_149") else "PLAN_LIMIT_REACHED"
            raise HTTPException(status_code=403, detail=err_code)

        timestamp = int(time.time())
        params_to_sign = {"folder": prefix, "timestamp": timestamp}
        signature = cloudinary.utils.api_sign_request(params_to_sign, a_secret)

        return {
            "status": "success",
            "cloud_name": c_name,
            "api_key": a_key,
            "timestamp": timestamp,
            "signature": signature,
            "folder": prefix,
        }
    finally:
        conn.close()


def is_valid_event_cloudinary_url(photo_url: str, cloud_name: str, prefix: str) -> bool:
    try:
        if re.search(r'[\s"\'<>`\\]', photo_url):
            return False
        parsed = urlparse(photo_url)
        if parsed.scheme != "https" or parsed.hostname != "res.cloudinary.com":
            return False
        if ".." in parsed.path or "%2e" in parsed.path.lower():
            return False
        expected_prefix = f"/{cloud_name}/image/upload/"
        if not parsed.path.startswith(expected_prefix):
            return False
        if parsed.query or parsed.fragment:
            return False
        if f"/{prefix}/" not in parsed.path:
            return False
        return True
    except Exception:
        return False


@app.post("/api/studio/r2-upload-url")
def get_r2_upload_url(
    event_id: str = Form(...),
    photo_hash: str = Form(...),
    filename: str = Form(default="photo.jpg"),
    content_type: str = Form(default="image/jpeg"),
    auth: dict = Depends(require_studio)
):
    if not is_r2_configured():
        raise HTTPException(status_code=503, detail="R2_NOT_CONFIGURED")

    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute("""
            SELECT s.id, s.photos_uploaded, COALESCE(s.bonus_photo_credits, 0), COALESCE(s.event_pass_bonus_photos, 0)
            FROM events e JOIN studios s ON e.studio_id = s.id
            WHERE e.id = %s
        """, (event_id,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Event not found")
        studio_id, photos_uploaded, bonus_credits, event_pass_bonus = row
        if studio_id != auth["sub"]:
            raise HTTPException(status_code=403, detail="Unauthorized")

        # Duplicate check before uploading to R2
        cursor.execute(
            "SELECT photo_url FROM event_photos WHERE event_id=%s AND photo_hash=%s",
            (event_id, photo_hash)
        )
        existing = cursor.fetchone()
        if existing:
            return {"status": "duplicate", "url": existing[0]}

        active_plan = check_and_sync_plan(cursor, conn, studio_id)
        conn.commit()
        if active_plan != "developer" and (photos_uploaded or 0) >= _photo_limit_for_plan(active_plan, bonus_credits or 0, event_pass_bonus or 0):
            err_code = "FREE_LIMIT_REACHED" if active_plan in ("free", "event_149") else "PLAN_LIMIT_REACHED"
            raise HTTPException(status_code=403, detail=err_code)

        ctype = (content_type or "image/jpeg").strip().lower()
        ext = ALLOWED_R2_IMAGE_TYPES.get(ctype)
        if not ext:
            fname_ext = (filename or "").rsplit(".", 1)[-1].lower() if "." in (filename or "") else ""
            if fname_ext in ("jpg", "jpeg", "png", "webp", "heic", "heif"):
                ext = "jpg" if fname_ext == "jpeg" else fname_ext
                ctype = "image/jpeg" if ext == "jpg" else f"image/{ext}"
            else:
                raise HTTPException(status_code=400, detail="Unsupported image format")

        object_key = f"events/{event_id}/{uuid.uuid4().hex}.{ext}"
        presigned_url = get_r2_client().generate_presigned_url(
            "put_object",
            Params={
                "Bucket": R2_BUCKET,
                "Key": object_key,
                "ContentType": ctype,
            },
            ExpiresIn=900,
        )
        public_url = f"{R2_PUBLIC_BASE_URL}/{object_key}"
        return {
            "status": "success",
            "storage": "r2",
            "upload_url": presigned_url,
            "public_url": public_url,
            "key": object_key,
            "content_type": ctype,
            "storage_mode": STORAGE_MODE,
        }
    finally:
        conn.close()


@app.post("/api/studio/register-photo")
def register_uploaded_photo(
    event_id: str = Form(...),
    photo_url: str = Form(...),
    photo_hash: str = Form(...),
    skip_ai: str = Form(default="0"),
    auth: dict = Depends(require_studio)
):
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute('''
            SELECT e.collection_id, e.cloudinary_prefix, s.id, s.cloud_name
            FROM events e JOIN studios s ON e.studio_id = s.id
            WHERE e.id = %s
        ''', (event_id,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Event not found")
        collection_id, prefix, studio_id, cloud_name = row
        if studio_id != auth["sub"]:
            raise HTTPException(status_code=403, detail="Unauthorized")

        # SSRF protection: ensure URL strictly belongs to this event (R2 or studio's Cloudinary)
        is_valid_r2 = is_valid_event_r2_url(photo_url, event_id)
        is_valid_cld = bool(cloud_name and prefix and is_valid_event_cloudinary_url(photo_url, cloud_name, prefix))
        if not (is_valid_r2 or is_valid_cld):
            raise HTTPException(status_code=400, detail="Invalid photo URL for this event")

        # Sync plan expiry BEFORE any INSERT so conn.commit() inside check_and_sync_plan never commits an uncounted photo
        active_plan = check_and_sync_plan(cursor, conn, studio_id)

        # Atomic duplicate check BEFORE incrementing counter or indexing faces
        cursor.execute(
            """
            INSERT INTO event_photos (id, event_id, photo_url, photo_hash)
            VALUES (%s, %s, %s, %s)
            ON CONFLICT (event_id, photo_hash) WHERE photo_hash IS NOT NULL AND photo_hash <> '' DO NOTHING
            RETURNING id
            """,
            (uuid.uuid4().hex, event_id, photo_url, photo_hash)
        )
        inserted = cursor.fetchone()
        if not inserted:
            cursor.execute(
                "SELECT photo_url FROM event_photos WHERE event_id=%s AND photo_hash=%s",
                (event_id, photo_hash)
            )
            existing = cursor.fetchone()
            conn.commit()
            return {
                "status": "duplicate",
                "url": existing[0] if existing else photo_url,
                "faces_detected": 0
            }
        if active_plan == "developer":
            cursor.execute(
                "UPDATE studios SET photos_uploaded = COALESCE(photos_uploaded, 0) + 1, lifetime_photos_uploaded = COALESCE(lifetime_photos_uploaded, 0) + 1 WHERE id = %s",
                (studio_id,)
            )
        elif active_plan == "event_149":
            cursor.execute(
                """
                UPDATE studios
                SET photos_uploaded = COALESCE(photos_uploaded, 0) + 1, lifetime_photos_uploaded = COALESCE(lifetime_photos_uploaded, 0) + 1
                WHERE id = %s AND COALESCE(photos_uploaded, 0) < %s + COALESCE(bonus_photo_credits, 0) + COALESCE(event_pass_bonus_photos, 0)
                RETURNING photos_uploaded
                """,
                (studio_id, EVENT_PASS_PHOTO_LIMIT)
            )
            if not cursor.fetchone():
                conn.rollback()
                raise HTTPException(status_code=403, detail="FREE_LIMIT_REACHED")
        elif active_plan == "free":
            cursor.execute(
                """
                UPDATE studios
                SET photos_uploaded = COALESCE(photos_uploaded, 0) + 1, lifetime_photos_uploaded = COALESCE(lifetime_photos_uploaded, 0) + 1
                WHERE id = %s AND COALESCE(photos_uploaded, 0) < %s + COALESCE(bonus_photo_credits, 0)
                RETURNING photos_uploaded
                """,
                (studio_id, FREE_PHOTO_LIMIT)
            )
            if not cursor.fetchone():
                conn.rollback()
                raise HTTPException(status_code=403, detail="FREE_LIMIT_REACHED")
        else:
            paid_lim = {
                "pro": PRO_MONTHLY_PHOTO_LIMIT,
                "pro_yearly": PRO_YEARLY_PHOTO_LIMIT,
                "plus_monthly": PLUS_MONTHLY_PHOTO_LIMIT,
                "plus_yearly": PLUS_YEARLY_PHOTO_LIMIT,
            }.get(active_plan, PRO_MONTHLY_PHOTO_LIMIT)
            cursor.execute(
                """
                UPDATE studios
                SET photos_uploaded = COALESCE(photos_uploaded, 0) + 1, lifetime_photos_uploaded = COALESCE(lifetime_photos_uploaded, 0) + 1
                WHERE id = %s AND COALESCE(photos_uploaded, 0) < %s + COALESCE(bonus_photo_credits, 0)
                RETURNING photos_uploaded
                """,
                (studio_id, paid_lim)
            )
            if not cursor.fetchone():
                conn.rollback()
                raise HTTPException(status_code=403, detail="PLAN_LIMIT_REACHED")

        conn.commit()
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
        record_error(exc=e, layer="SQL", severity="critical", endpoint="database_operation", method="SQL")
        logger.exception("Database error")
        raise HTTPException(status_code=500, detail="Database error occurred. Please try again.")
    finally:
        conn.close()

    faces_count = 0
    if str(skip_ai).strip() != "1":
        try:
            face_ids = rekognition_index_faces_from_url(collection_id, photo_url)
            faces_count = len(face_ids)
            if face_ids:
                conn3 = get_db_connection()
                cur3 = conn3.cursor()
                for fid in face_ids:
                    cur3.execute(
                        "INSERT INTO photo_faces (id, event_id, photo_url, face_id, photo_hash) VALUES (%s, %s, %s, %s, %s)",
                        (uuid.uuid4().hex, event_id, photo_url, fid, photo_hash)
                    )
                conn3.commit()
                conn3.close()
        except Exception as e:
            print(f"Face indexing warning: {e}")

    return {"status": "success", "url": photo_url, "faces_detected": faces_count}


# --- LEGACY FALLBACK UPLOAD ROUTE ---
@app.post("/api/studio/upload-photo")
def upload_photo(
    event_id: str = Form(...),
    file: UploadFile = File(...),
    auth: dict = Depends(require_studio)
):
    conn = get_db_connection()
    cursor = conn.cursor()

    try:
        cursor.execute('''
            SELECT e.cloudinary_prefix, e.collection_id,
                   s.cloud_name, s.api_key, s.api_secret,
                   s.id
            FROM events e JOIN studios s ON e.studio_id = s.id
            WHERE e.id = %s
        ''', (event_id,))
        row = cursor.fetchone()

        if not row:
            raise HTTPException(status_code=404, detail="Event not found")

        prefix, collection_id, c_name, a_key, a_secret, studio_id = row
        if studio_id != auth["sub"]:
            raise HTTPException(status_code=403, detail="Unauthorized")
        if not (c_name and a_key and a_secret):
            raise HTTPException(status_code=400, detail="Cloudinary is not configured for this studio. Use the R2 upload flow.")
        a_secret = decrypt_api_secret(a_secret)

        current_plan = check_and_sync_plan(cursor, conn, studio_id)

        file_bytes = file.file.read(15 * 1024 * 1024 + 1)
        if not file_bytes:
            raise HTTPException(status_code=400, detail="Uploaded photo is empty")
        if len(file_bytes) > 15 * 1024 * 1024:
            raise HTTPException(status_code=413, detail="Photo too large (max 15 MB)")
        photo_hash = compute_photo_hash(file_bytes)

        cursor.execute(
            "SELECT photo_url FROM event_photos WHERE event_id=%s AND photo_hash=%s",
            (event_id, photo_hash)
        )
        existing = cursor.fetchone()
        if existing:
            conn.commit()
            return {
                "status": "duplicate",
                "url": existing[0],
                "faces_detected": 0,
                "message": "This photo was already uploaded for this event."
            }

        if current_plan == "developer":
            cursor.execute(
                "UPDATE studios SET photos_uploaded = COALESCE(photos_uploaded, 0) + 1, lifetime_photos_uploaded = COALESCE(lifetime_photos_uploaded, 0) + 1 WHERE id = %s",
                (studio_id,)
            )
        elif current_plan == "event_149":
            cursor.execute(
                """
                UPDATE studios
                SET photos_uploaded = COALESCE(photos_uploaded, 0) + 1, lifetime_photos_uploaded = COALESCE(lifetime_photos_uploaded, 0) + 1
                WHERE id = %s AND COALESCE(photos_uploaded, 0) < %s + COALESCE(bonus_photo_credits, 0) + COALESCE(event_pass_bonus_photos, 0)
                RETURNING photos_uploaded
                """,
                (studio_id, EVENT_PASS_PHOTO_LIMIT)
            )
            if not cursor.fetchone():
                conn.commit()
                raise HTTPException(status_code=403, detail="FREE_LIMIT_REACHED")
        elif current_plan == "free":
            cursor.execute(
                """
                UPDATE studios
                SET photos_uploaded = COALESCE(photos_uploaded, 0) + 1, lifetime_photos_uploaded = COALESCE(lifetime_photos_uploaded, 0) + 1
                WHERE id = %s AND COALESCE(photos_uploaded, 0) < %s + COALESCE(bonus_photo_credits, 0)
                RETURNING photos_uploaded
                """,
                (studio_id, FREE_PHOTO_LIMIT)
            )
            if not cursor.fetchone():
                conn.commit()
                raise HTTPException(status_code=403, detail="FREE_LIMIT_REACHED")
        else:
            paid_lim = {
                "pro": PRO_MONTHLY_PHOTO_LIMIT,
                "pro_yearly": PRO_YEARLY_PHOTO_LIMIT,
                "plus_monthly": PLUS_MONTHLY_PHOTO_LIMIT,
                "plus_yearly": PLUS_YEARLY_PHOTO_LIMIT,
            }.get(current_plan, PRO_MONTHLY_PHOTO_LIMIT)
            cursor.execute(
                """
                UPDATE studios
                SET photos_uploaded = COALESCE(photos_uploaded, 0) + 1, lifetime_photos_uploaded = COALESCE(lifetime_photos_uploaded, 0) + 1
                WHERE id = %s AND COALESCE(photos_uploaded, 0) < %s + COALESCE(bonus_photo_credits, 0)
                RETURNING photos_uploaded
                """,
                (studio_id, paid_lim)
            )
            if not cursor.fetchone():
                conn.commit()
                raise HTTPException(status_code=403, detail="PLAN_LIMIT_REACHED")

        conn.commit()
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
        record_error(exc=e, layer="SQL", severity="critical", endpoint="database_operation", method="SQL")
        logger.exception("Database error")
        raise HTTPException(status_code=500, detail="Database error occurred. Please try again.")
    finally:
        conn.close()

    try:
        result = cloudinary.uploader.upload(
            file_bytes, folder=prefix, cloud_name=c_name, api_key=a_key, api_secret=a_secret
        )
        photo_url = result.get("secure_url")
    except Exception as e:
        try:
            conn2 = get_db_connection()
            cur2 = conn2.cursor()
            cur2.execute("UPDATE studios SET photos_uploaded = GREATEST(COALESCE(photos_uploaded, 0) - 1, 0), lifetime_photos_uploaded = GREATEST(COALESCE(lifetime_photos_uploaded, 0) - 1, 0) WHERE id = %s", (studio_id,))
            conn2.commit()
            conn2.close()
        except Exception:
            pass
        logger.exception("Cloudinary upload failed")
        raise HTTPException(status_code=500, detail="Photo upload failed. Please try again.")

    conn4 = None
    try:
        conn4 = get_db_connection()
        cur4 = conn4.cursor()
        cur4.execute(
            "INSERT INTO event_photos (id, event_id, photo_url, photo_hash) VALUES (%s, %s, %s, %s) "
            "ON CONFLICT (event_id, photo_hash) WHERE photo_hash IS NOT NULL AND photo_hash <> '' DO NOTHING RETURNING id",
            (uuid.uuid4().hex, event_id, photo_url, photo_hash)
        )
        inserted_row = cur4.fetchone()
        if not inserted_row:
            cur4.execute(
                "UPDATE studios SET photos_uploaded = GREATEST(COALESCE(photos_uploaded, 0) - 1, 0), "
                "lifetime_photos_uploaded = GREATEST(COALESCE(lifetime_photos_uploaded, 0) - 1, 0) WHERE id = %s",
                (studio_id,)
            )
        conn4.commit()
    except Exception as e:
        if conn4:
            conn4.rollback()
        print(f"event_photos insert warning: {e}")
    finally:
        if conn4:
            conn4.close()

    faces_count = 0
    try:
        face_ids = rekognition_index_faces_from_url(collection_id, photo_url)
        faces_count = len(face_ids)
        if face_ids:
            conn3 = get_db_connection()
            try:
                cur3 = conn3.cursor()
                for fid in face_ids:
                    cur3.execute(
                        "INSERT INTO photo_faces (id, event_id, photo_url, face_id, photo_hash) VALUES (%s, %s, %s, %s, %s)",
                        (uuid.uuid4().hex, event_id, photo_url, fid, photo_hash)
                    )
                conn3.commit()
            finally:
                conn3.close()
    except Exception as e:
        print(f"Face indexing warning: {e}")

    return {"status": "success", "url": photo_url, "faces_detected": faces_count}


@app.post("/api/studio/delete-photo")
def delete_single_photo(
    event_id: str = Form(...),
    photo_url: str = Form(...),
    auth: dict = Depends(require_studio)
):
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute('''
            SELECT e.cloudinary_prefix, s.cloud_name, s.api_key, s.api_secret, s.id
            FROM events e JOIN studios s ON e.studio_id = s.id
            WHERE e.id = %s
        ''', (event_id,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Event not found")

        prefix, c_name, a_key, a_secret, studio_id = row
        if studio_id != auth["sub"]:
            raise HTTPException(status_code=403, detail="Unauthorized")

        is_r2 = is_valid_event_r2_url(photo_url, event_id)
        is_cld = (not is_r2) and bool(c_name and a_key and a_secret and is_valid_event_cloudinary_url(photo_url, c_name, prefix))
        if not is_r2 and not is_cld:
            raise HTTPException(status_code=400, detail="Invalid photo URL for this event")

        cursor.execute("SELECT collection_id FROM events WHERE id=%s", (event_id,))
        ev_col = cursor.fetchone()
        cursor.execute("SELECT face_id FROM photo_faces WHERE event_id=%s AND photo_url=%s AND face_id IS NOT NULL", (event_id, photo_url))
        face_ids_to_del = [r[0] for r in cursor.fetchall()]

        # DB-first delete; do NOT decrement photos_uploaded so deleting photos cannot bypass AI/plan quotas
        cursor.execute("DELETE FROM photo_faces WHERE event_id=%s AND photo_url=%s", (event_id, photo_url))
        cursor.execute("DELETE FROM photo_favorites WHERE event_id=%s AND photo_url=%s", (event_id, photo_url))
        cursor.execute("DELETE FROM event_photos WHERE event_id=%s AND photo_url=%s", (event_id, photo_url))
        conn.commit()

        # Best-effort external storage & Rekognition cleanup after DB commit
        try:
            if is_r2:
                r2_delete_object_by_url(photo_url)
            else:
                dec_secret = decrypt_api_secret(a_secret)
                parsed_path = urlparse(photo_url).path
                start_index = parsed_path.find(prefix)
                public_id = parsed_path[start_index:].rsplit('.', 1)[0] if start_index >= 0 else ""
                cloudinary.uploader.destroy(public_id, cloud_name=c_name, api_key=a_key, api_secret=dec_secret)
        except Exception as st_err:
            logger.warning(f"Storage delete warning after DB commit ({event_id}): {st_err}")

        if ev_col and ev_col[0] and face_ids_to_del:
            try:
                rekognition_client.delete_faces(CollectionId=ev_col[0], FaceIds=face_ids_to_del[:4096])
            except Exception as re_err:
                logger.warning(f"Rekognition delete_faces warning: {re_err}")

        return {"status": "success", "message": "Photo deleted successfully"}
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
        record_error(exc=e, layer="SQL", severity="critical", endpoint="/api/studio/delete-photo", method="POST")
        logger.exception("Delete failed")
        raise HTTPException(status_code=500, detail="Delete failed. Please try again.")
    finally:
        conn.close()


@app.get("/api/studio/favorites/{event_id}")
def get_event_favorites(event_id: str, auth: dict = Depends(require_studio)):
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("SELECT studio_id, name FROM events WHERE id = %s", (event_id,))
    row = cursor.fetchone()
    if not row:
        conn.close()
        raise HTTPException(status_code=404, detail="Event not found")
    if row[0] != auth["sub"]:
        conn.close()
        raise HTTPException(status_code=403, detail="Unauthorized")
    cursor.execute("SELECT photo_url FROM photo_favorites WHERE event_id = %s ORDER BY created_at DESC", (event_id,))
    favs = [r[0] for r in cursor.fetchall()]
    conn.close()
    return {"status": "success", "event_name": row[1], "favorites": favs}


@app.delete("/api/studio/events/{event_id}")
def delete_event(event_id: str, auth: dict = Depends(require_studio)):
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute('''
            SELECT e.collection_id, e.cloudinary_prefix, s.id, s.cloud_name, s.api_key, s.api_secret
            FROM events e JOIN studios s ON e.studio_id = s.id
            WHERE e.id = %s
        ''', (event_id,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Event not found")

        collection_id, prefix, studio_id, c_name, a_key, a_secret = row
        if studio_id != auth["sub"]:
            raise HTTPException(status_code=403, detail="Unauthorized")
        if a_secret:
            try:
                a_secret = decrypt_api_secret(a_secret)
            except Exception:
                a_secret = ""

        # DB-first delete; do NOT decrement photos_uploaded so deleting events cannot bypass plan/AI quotas
        cursor.execute("DELETE FROM photo_favorites WHERE event_id=%s", (event_id,))
        cursor.execute("DELETE FROM photo_faces WHERE event_id=%s", (event_id,))
        cursor.execute("DELETE FROM event_photos WHERE event_id=%s", (event_id,))
        cursor.execute("DELETE FROM events WHERE id=%s", (event_id,))
        conn.commit()

        # Best-effort external cleanup after DB commit
        if collection_id:
            try:
                rekognition_delete_collection(collection_id)
            except Exception as rk_err:
                logger.warning(f"Rekognition cleanup warning for event {event_id}: {rk_err}")

        if is_r2_configured():
            try:
                r2_delete_event_prefix(event_id)
            except Exception as r2_err:
                logger.warning(f"R2 cleanup warning for event {event_id}: {r2_err}")

        if c_name and a_key and a_secret:
            try:
                for _ in range(10):
                    del_res = cloudinary.api.delete_resources_by_prefix(prefix, cloud_name=c_name, api_key=a_key, api_secret=a_secret)
                    if not (isinstance(del_res, dict) and del_res.get("partial")):
                        break
            except Exception as cl_err:
                logger.warning(f"Cloudinary cleanup warning for event {event_id}: {cl_err}")

        return {"status": "success", "message": "Event deleted successfully"}
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
        record_error(exc=e, layer="BACKEND", severity="critical", endpoint="backend_route", method="POST")
        logger.exception("Internal server error")
        raise HTTPException(status_code=500, detail="Internal server error. Please try again.")
    finally:
        conn.close()


# ==========================================
# RAZORPAY PAYMENT ROUTES (REPLAY & TAMPER SAFE)
# ==========================================
@app.post("/api/studio/create-order")
def create_payment_order(
    plan_type: str = Form(default="monthly"),
    auth: dict = Depends(require_studio)
):
    studio_id = auth["sub"]
    PLAN_AMOUNTS = {
        "event_149": 14900,
        "addon_199": 19900,
        "addon_849": 84900,
        "monthly": 69900,
        "pro": 69900,
        "yearly": 499900,
        "pro_yearly": 499900,
        "plus_monthly": 149900,
        "plus_yearly": 1199900,
    }
    raw_plan = (plan_type or "monthly").strip().lower()
    if raw_plan == "pro":
        clean_plan = "monthly"
    elif raw_plan in PLAN_AMOUNTS:
        clean_plan = raw_plan
    else:
        raise HTTPException(status_code=400, detail="Invalid plan_type")
    TARGET_DB_PLAN = {
        "event_149": "event_149",
        "addon_199": "addon_199",
        "addon_849": "addon_849",
        "monthly": "pro",
        "yearly": "pro_yearly",
        "pro_yearly": "pro_yearly",
        "plus_monthly": "plus_monthly",
        "plus_yearly": "plus_yearly",
    }
    PLAN_RANK = {"free": 0, "event_149": 1, "pro": 2, "pro_yearly": 3, "plus_monthly": 4, "plus_yearly": 5, "developer": 99}
    target_db_plan = TARGET_DB_PLAN.get(clean_plan, "pro")
    chk_conn = get_db_connection()
    try:
        chk_cur = chk_conn.cursor()
        active_plan = check_and_sync_plan(chk_cur, chk_conn, studio_id)
        chk_conn.commit()
        if clean_plan in ("addon_199", "addon_849"):
            if active_plan not in ("pro", "pro_yearly", "plus_monthly", "plus_yearly", "developer"):
                raise HTTPException(
                    status_code=400,
                    detail="Photo Boosters are available for active Pro (₹699+) and Studio Plus plans only. Please upgrade to Pro first!"
                )
        elif PLAN_RANK.get(active_plan, 0) > PLAN_RANK.get(target_db_plan, 0):
            raise HTTPException(
                status_code=400,
                detail="You already have an active higher plan. Please contact support@winlens.online to change your plan."
            )
    finally:
        chk_conn.close()

    amount = PLAN_AMOUNTS[clean_plan]
    order_data = {
        "amount": amount,
        "currency": "INR",
        "receipt": f"rcpt_{uuid.uuid4().hex[:8]}",
        "payment_capture": 1,
        "notes": {"studio_id": studio_id, "plan_duration": clean_plan}
    }
    try:
        payment_order = razorpay_client.order.create(data=order_data)
        conn = get_db_connection()
        cursor = conn.cursor()
        cursor.execute(
            "INSERT INTO payment_orders (order_id, studio_id, plan_duration, amount, status) VALUES (%s, %s, %s, %s, 'created')",
            (payment_order["id"], studio_id, clean_plan, amount)
        )
        conn.commit()
        conn.close()
        return {"status": "success", "order_id": payment_order["id"], "amount": amount}
    except Exception as e:
        record_error(exc=e, layer="API", severity="critical", endpoint="/api/studio/create-order", method="POST")
        logger.exception("Razorpay order creation failed")
        raise HTTPException(status_code=500, detail="Payment initialization failed. Please try again.")



def _send_payment_confirmation_email_async(studio_id: str, plan_key: str, order_id: str, payment_id: str):
    """Send a branded Royal Midnight Gold payment confirmation email to the studio's registered email in a background thread."""
    def _worker():
        try:
            PLAN_META = {
                "event_149": ("Single Event Pass", "₹149", "500 AI Photos · 1 Event · 30 Days Validity"),
                "pro": ("Pro Monthly Plan", "₹699", "3,000 AI Photos/mo · Unlimited Events · Custom QR Logo"),
                "monthly": ("Pro Monthly Plan", "₹699", "3,000 AI Photos/mo · Unlimited Events · Custom QR Logo"),
                "pro_yearly": ("Pro Yearly Plan", "₹4,999", "21,000 AI Photos/yr · Unlimited Events · Custom QR Logo"),
                "yearly": ("Pro Yearly Plan", "₹4,999", "21,000 AI Photos/yr · Unlimited Events · Custom QR Logo"),
                "plus_monthly": ("Studio Plus Monthly", "₹1,499", "6,500 AI Photos/mo · White-Label QR · Priority Support"),
                "plus_yearly": ("Studio Plus Yearly", "₹11,999", "45,000 AI Photos/yr · White-Label QR · Priority Support"),
                "addon_199": ("Photo Booster (+1,000)", "₹199", "+1,000 Bonus AI Photo Credits added to your account"),
                "addon_849": ("Photo Booster (+5,000)", "₹849", "+5,000 Bonus AI Photo Credits added to your account"),
            }
            plan_label, amount_str, benefit_str = PLAN_META.get(
                (plan_key or "").strip().lower(),
                ("WinLens Studio Plan", "Paid", "Your account has been upgraded"),
            )
            c = get_db_connection()
            try:
                cur = c.cursor()
                cur.execute("SELECT COALESCE(name, 'Studio'), email FROM studios WHERE id = %s", (studio_id,))
                row = cur.fetchone()
            finally:
                c.close()
            if not row or not row[1]:
                return
            studio_name, to_email = str(row[0] or "Studio"), str(row[1]).strip()
            if not _try_reserve_daily_email("payment_receipt", DAILY_PAYMENT_EMAIL_CAP):
                logger.info(f"Payment receipt email deferred (daily cap reached) for order {order_id}")
                return
            subject = f"Payment Confirmed — {plan_label} Active on WinLens Studio"
            text_body = (
                f"Hi {studio_name},\n\n"
                f"Congratulations! Your payment of {amount_str} was successful.\n"
                f"Plan / Pack: {plan_label}\n"
                f"Benefits: {benefit_str}\n"
                f"Order ID: {order_id}\n"
                f"Payment ID: {payment_id}\n\n"
                f"Open your Dashboard: https://winlens.online\n"
                f"Need help? Reply to support@winlens.online\n\n"
                f"— WinLens Studio (Built in Tamil Nadu)"
            )
            safe_name = html_lib.escape(studio_name)
            order_id_safe = html_lib.escape(str(order_id))
            payment_id_safe = html_lib.escape(str(payment_id))
            html_body = f"""<!DOCTYPE html>
<html><body style="margin:0;padding:0;background:#0f172a;font-family:-apple-system,Segoe UI,Roboto,Arial,sans-serif;">
  <div style="max-width:520px;margin:24px auto;background:#ffffff;border-radius:14px;overflow:hidden;border:1px solid #e2e8f0;">
    <div style="background:#0f172a;padding:24px 28px;text-align:center;border-bottom:3px solid #c9922a;">
      <div style="color:#fbbf24;font-size:12px;font-weight:700;letter-spacing:1.2px;text-transform:uppercase;">WinLens Studio</div>
      <div style="display:inline-block;margin:14px auto 8px;width:52px;height:52px;line-height:52px;border-radius:50%;background:#10b981;color:#ffffff;font-size:26px;font-weight:800;">&#10003;</div>
      <h1 style="margin:4px 0 4px;color:#ffffff;font-size:22px;">Congratulations!</h1>
      <p style="margin:0;color:#cbd5e1;font-size:14px;">Your payment was successful</p>
    </div>
    <div style="padding:24px 28px;color:#1e293b;font-size:14px;line-height:1.6;">
      <p style="margin:0 0 14px;">Hi <strong>{safe_name}</strong>, your <strong>{plan_label}</strong> is now live!</p>
      <div style="background:#fffbeb;border:1px solid #fcd34d;border-radius:10px;padding:14px 16px;margin-bottom:18px;">
        <div style="font-size:15px;font-weight:700;color:#0f172a;margin-bottom:4px;">{plan_label} &mdash; {amount_str}</div>
        <div style="font-size:13px;color:#92400e;">{benefit_str}</div>
      </div>
      <table style="width:100%;border-collapse:collapse;font-size:13px;margin-bottom:20px;">
        <tr><td style="padding:6px 0;color:#64748b;border-bottom:1px solid #f1f5f9;">Order ID</td><td style="padding:6px 0;text-align:right;font-family:monospace;border-bottom:1px solid #f1f5f9;">{order_id_safe}</td></tr>
        <tr><td style="padding:6px 0;color:#64748b;">Payment ID</td><td style="padding:6px 0;text-align:right;font-family:monospace;">{payment_id_safe}</td></tr>
      </table>
      <div style="text-align:center;margin:20px 0;">
        <a href="https://winlens.online" style="display:inline-block;background:#c9922a;color:#ffffff;text-decoration:none;font-weight:700;padding:12px 28px;border-radius:8px;font-size:14px;">Open Dashboard &rarr;</a>
      </div>
      <p style="margin:18px 0 0;font-size:12px;color:#64748b;text-align:center;">Questions? Email <a href="mailto:support@winlens.online" style="color:#b45309;">support@winlens.online</a> &bull; Built in Tamil Nadu</p>
    </div>
  </div>
</body></html>"""
            sent = _send_winlens_email(to_email, subject, html_body, text_body)
            if not sent:
                _refund_daily_email("payment_receipt")
                logger.warning(f"Payment receipt email failed for order {order_id}; quota refunded.")
        except Exception as e:
            logger.warning(f"Payment receipt email error for order {order_id}: {e}")

    try:
        threading.Thread(target=_worker, daemon=True).start()
    except Exception as e:
        logger.warning(f"Could not start payment email thread: {e}")


def _redeem_paid_order(order_id: str, studio_id: str, payment_id: str):
    """Atomically redeems a paid order exactly once using the server-stored plan_duration."""
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            "SELECT studio_id, plan_duration, status FROM payment_orders WHERE order_id = %s FOR UPDATE",
            (order_id,)
        )
        order_row = cursor.fetchone()
        if not order_row:
            raise HTTPException(status_code=404, detail="Order not found")
        db_studio_id, db_plan_duration, db_status = order_row
        if db_studio_id != studio_id:
            raise HTTPException(status_code=403, detail="Order does not belong to this studio")
        if db_status == "paid":
            return db_plan_duration  # already redeemed, idempotent & replay-safe

        cursor.execute(
            "UPDATE payment_orders SET status = 'paid', payment_id = %s WHERE order_id = %s AND status != 'paid'",
            (payment_id, order_id)
        )
        ADDON_CREDITS = {
            "addon_199": 1000,
            "addon_849": 5000,
        }
        if db_plan_duration in ADDON_CREDITS:
            add_cnt = ADDON_CREDITS[db_plan_duration]
            cursor.execute(
                "UPDATE studios SET bonus_photo_credits = COALESCE(bonus_photo_credits, 0) + %s WHERE id = %s",
                (add_cnt, studio_id)
            )
            conn.commit()
            _send_payment_confirmation_email_async(studio_id, db_plan_duration, order_id, payment_id)
            return db_plan_duration

        REDEEM_MAP = {
            "event_149": ("event_149", "30 days"),
            "monthly": ("pro", "1 month"),
            "pro": ("pro", "1 month"),
            "yearly": ("pro_yearly", "1 year"),
            "pro_yearly": ("pro_yearly", "1 year"),
            "plus_monthly": ("plus_monthly", "1 month"),
            "plus_yearly": ("plus_yearly", "1 year"),
        }
        new_db_plan, interval = REDEEM_MAP.get(db_plan_duration, ("pro", "1 month"))
        cursor.execute("SELECT COALESCE(event_pass_bonus_photos, 0) FROM studios WHERE id = %s FOR UPDATE", (studio_id,))
        _evb_row = cursor.fetchone()
        cur_ev_bonus = int(_evb_row[0] or 0) if _evb_row else 0
        cur_plan = check_and_sync_plan(cursor, conn, studio_id) or "free"
        plan_rank = {"free": 0, "event_149": 1, "pro": 2, "pro_yearly": 3, "plus_monthly": 4, "plus_yearly": 5, "developer": 99}
        downgrade_skipped = False
        if cur_plan == new_db_plan:
            if new_db_plan == "event_149":
                cursor.execute(
                    "UPDATE studios SET plan_type = %s, plan_warned_5d = FALSE, event_pass_bonus_photos = COALESCE(event_pass_bonus_photos, 0) + 500, plan_expiry = GREATEST(COALESCE(plan_expiry, CURRENT_TIMESTAMP), CURRENT_TIMESTAMP) + (%s)::interval WHERE id = %s",
                    (new_db_plan, interval, studio_id)
                )
                cursor.execute(
                    "UPDATE events SET created_at = CURRENT_TIMESTAMP, expiry_warned_5d = FALSE "
                    "WHERE id = (SELECT id FROM events WHERE studio_id = %s ORDER BY created_at DESC NULLS LAST LIMIT 1)",
                    (studio_id,)
                )
            else:
                base_cap = _photo_limit_for_plan(new_db_plan, 0, 0)
                cursor.execute(
                    "UPDATE studios SET plan_type = %s, plan_warned_5d = FALSE, "
                    "bonus_photo_credits = GREATEST(0, COALESCE(bonus_photo_credits, 0) - GREATEST(0, COALESCE(photos_uploaded, 0) - %s)), "
                    "photos_uploaded = 0, quota_reset_at = CURRENT_TIMESTAMP, "
                    "plan_expiry = GREATEST(COALESCE(plan_expiry, CURRENT_TIMESTAMP), CURRENT_TIMESTAMP) + (%s)::interval "
                    "WHERE id = %s",
                    (new_db_plan, base_cap, interval, studio_id)
                )
        elif plan_rank.get(cur_plan, 0) > plan_rank.get(new_db_plan, 0):
            downgrade_skipped = True
            logger.warning(f"Skipped accidental downgrade for studio {studio_id}: keeping {cur_plan} instead of {new_db_plan}")
        else:
            if new_db_plan == "event_149":
                cursor.execute(
                    "UPDATE studios SET plan_type = %s, plan_warned_5d = FALSE, event_pass_bonus_photos = 0, photos_uploaded = 0, quota_reset_at = CURRENT_TIMESTAMP, plan_expiry = CURRENT_TIMESTAMP + (%s)::interval WHERE id = %s",
                    (new_db_plan, interval, studio_id)
                )
                cursor.execute(
                    "UPDATE events SET created_at = CURRENT_TIMESTAMP, expiry_warned_5d = FALSE "
                    "WHERE id = (SELECT id FROM events WHERE studio_id = %s ORDER BY created_at DESC NULLS LAST LIMIT 1)",
                    (studio_id,)
                )
            else:
                cur_base_cap = _photo_limit_for_plan(cur_plan, 0, cur_ev_bonus)
                cursor.execute(
                    "UPDATE studios SET plan_type = %s, plan_warned_5d = FALSE, event_pass_bonus_photos = 0, "
                    "bonus_photo_credits = CASE WHEN %s = 'free' THEN COALESCE(bonus_photo_credits, 0) ELSE GREATEST(0, COALESCE(bonus_photo_credits, 0) - GREATEST(0, COALESCE(photos_uploaded, 0) - %s)) END, "
                    "photos_uploaded = 0, quota_reset_at = CURRENT_TIMESTAMP, plan_expiry = CURRENT_TIMESTAMP + (%s)::interval WHERE id = %s",
                    (new_db_plan, cur_plan, cur_base_cap, interval, studio_id)
                )
        # Referral reward trigger: ONLY on ₹699+ qualifying paid plans (NOT free, NOT ₹149 event pass)
        if not downgrade_skipped and new_db_plan in REFERRAL_QUALIFYING_PLANS:
            cursor.execute(
                "SELECT referred_by, COALESCE(referral_rewarded, FALSE) FROM studios WHERE id = %s FOR UPDATE",
                (studio_id,)
            )
            rf_row = cursor.fetchone()
            if rf_row and rf_row[0] and not rf_row[1]:
                referrer_id = rf_row[0]
                cursor.execute(
                    "UPDATE studios SET bonus_photo_credits = COALESCE(bonus_photo_credits, 0) + %s, referral_rewarded = TRUE WHERE id = %s",
                    (REFEREE_BONUS_PHOTOS, studio_id)
                )
                cursor.execute(
                    "UPDATE studios SET bonus_photo_credits = COALESCE(bonus_photo_credits, 0) + %s, referral_count = COALESCE(referral_count, 0) + 1 WHERE id = %s",
                    (REFERRER_BONUS_PHOTOS, referrer_id)
                )
        conn.commit()
        with _LIVE_PAYMENTS_LOCK:
            _LIVE_PAYMENTS_CACHE["ts"] = 0.0
            _LIVE_PAYMENTS_CACHE["data"] = None
        if downgrade_skipped:
            record_error(
                layer="API",
                severity="critical",
                endpoint="/api/studio/verify-payment",
                method="POST",
                error_type="DowngradeOrderPaid",
                message=f"Studio {studio_id} paid order {order_id} ({new_db_plan}) while on {cur_plan}. Plan kept unchanged; manual extend/refund check needed.",
                file_name="main.py",
                fix_hint="Verify payment in Razorpay and manually extend or refund this studio.",
            )
        else:
            _send_payment_confirmation_email_async(studio_id, db_plan_duration, order_id, payment_id)
        return db_plan_duration
    except HTTPException:
        conn.rollback()
        raise
    except Exception as e:
        conn.rollback()
        record_error(exc=e, layer="SQL", severity="critical", endpoint="/api/studio/verify-payment", method="POST")
        logger.exception("Order redemption failed")
        raise HTTPException(status_code=500, detail="Order redemption failed. Please contact support.")
    finally:
        conn.close()


@app.post("/api/studio/verify-payment")
def verify_payment(
    razorpay_order_id: str = Form(...),
    razorpay_payment_id: str = Form(...),
    razorpay_signature: str = Form(...),
    studio_id: str = Form(...),
    plan_duration: str = Form(default="monthly"),
    auth: dict = Depends(require_studio)
):
    if auth["sub"] != studio_id:
        raise HTTPException(status_code=403, detail="Unauthorized")
    try:
        razorpay_client.utility.verify_payment_signature({
            'razorpay_order_id': razorpay_order_id,
            'razorpay_payment_id': razorpay_payment_id,
            'razorpay_signature': razorpay_signature
        })
    except Exception as rzp_err:
        record_error(exc=rzp_err, layer="API", severity="critical", endpoint="/api/studio/verify-payment", method="POST")
        raise HTTPException(status_code=400, detail="Invalid payment signature")

    redeemed_plan = _redeem_paid_order(razorpay_order_id, studio_id, razorpay_payment_id)
    return {"status": "success", "message": f"Upgraded successfully ({redeemed_plan})!"}


@app.post("/api/studio/check-payment-status")
def check_payment_status(
    order_id: str = Form(...),
    studio_id: str = Form(...),
    plan_duration: str = Form(default="monthly"),
    auth: dict = Depends(require_studio)
):
    if auth["sub"] != studio_id:
        raise HTTPException(status_code=403, detail="Unauthorized")
    try:
        chk_conn = get_db_connection()
        try:
            chk_cur = chk_conn.cursor()
            chk_cur.execute("SELECT studio_id, status, amount FROM payment_orders WHERE order_id = %s", (order_id,))
            ord_row = chk_cur.fetchone()
        finally:
            chk_conn.close()
        if not ord_row or ord_row[0] != studio_id:
            raise HTTPException(status_code=403, detail="Order not found for this studio")
        db_amount = ord_row[2]
        if (ord_row[1] or "").lower() == "paid":
            return {"status": "success", "message": "Payment confirmed"}
        payments = razorpay_client.order.payments(order_id)
        captured = next((p for p in payments.get("items", []) if p.get("status") == "captured"), None)
        if captured:
            cap_amount = captured.get("amount")
            if db_amount is not None and cap_amount is not None and int(cap_amount) != int(db_amount):
                record_error(
                    layer="API",
                    severity="critical",
                    endpoint="/api/studio/check-payment-status",
                    method="POST",
                    error_type="PaymentAmountMismatch",
                    message=f"Order {order_id} captured {cap_amount} paise != expected {db_amount} paise.",
                    file_name="main.py",
                )
                raise HTTPException(status_code=400, detail="Payment amount mismatch. Please contact support.")
            _redeem_paid_order(order_id, studio_id, captured.get("id", "captured"))
            return {"status": "success", "message": "Payment confirmed"}
        return {"status": "pending", "message": "Payment not yet captured"}
    except HTTPException:
        raise
    except Exception as e:
        record_error(exc=e, layer="API", severity="warning", endpoint="/api/studio/check-payment-status", method="POST")
        logger.exception("Payment status check failed")
        raise HTTPException(status_code=500, detail="Payment status check failed. Please try again.")


@app.post("/api/payments/razorpay-webhook")
async def razorpay_webhook(request: Request):
    """Server-to-server Razorpay webhook (HMAC-SHA256 verified, amount-matched, idempotent)."""
    import json
    import hmac as _hmac
    webhook_secret = os.getenv("RAZORPAY_WEBHOOK_SECRET", "").strip()
    if not webhook_secret:
        raise HTTPException(status_code=503, detail="Webhook secret not configured")

    raw_body = await request.body()
    signature = request.headers.get("X-Razorpay-Signature", "").strip()
    expected = _hmac.new(
        webhook_secret.encode("utf-8"),
        raw_body,
        hashlib.sha256,
    ).hexdigest()
    if not signature or not _hmac.compare_digest(expected.encode("utf-8"), signature.encode("utf-8")):
        record_error(
            layer="API",
            severity="warning",
            endpoint="/api/payments/razorpay-webhook",
            method="POST",
            error_type="InvalidWebhookSignature",
            message="Rejected Razorpay webhook with missing or invalid signature.",
            file_name="main.py",
        )
        raise HTTPException(status_code=400, detail="Invalid webhook signature")

    try:
        event_data = json.loads(raw_body.decode("utf-8"))
    except Exception:
        raise HTTPException(status_code=400, detail="Invalid JSON payload")

    event_name = (event_data.get("event") or "").strip()
    if event_name not in ("payment.captured", "order.paid"):
        return {"status": "ignored", "event": event_name}

    payload = event_data.get("payload") or {}
    payment_entity = (payload.get("payment") or {}).get("entity") or {}
    order_entity = (payload.get("order") or {}).get("entity") or {}

    order_id = (payment_entity.get("order_id") or order_entity.get("id") or "").strip()
    payment_id = (payment_entity.get("id") or "webhook_paid").strip()
    amount_paid = payment_entity.get("amount") if payment_entity.get("amount") is not None else order_entity.get("amount_paid")

    if not order_id:
        return {"status": "ignored", "reason": "missing_order_id"}

    conn = get_db_connection()
    try:
        cur = conn.cursor()
        cur.execute(
            "SELECT studio_id, amount FROM payment_orders WHERE order_id = %s",
            (order_id,),
        )
        order_row = cur.fetchone()
    finally:
        conn.close()

    if not order_row:
        return {"status": "ignored", "reason": "unknown_order"}

    db_studio_id, db_amount = order_row
    if db_amount is not None:
        if amount_paid is None:
            raise HTTPException(status_code=400, detail="Missing payment amount")
        try:
            if int(amount_paid) != int(db_amount):
                record_error(
                    layer="API",
                    severity="critical",
                    endpoint="/api/payments/razorpay-webhook",
                    method="POST",
                    error_type="WebhookAmountMismatch",
                    message=f"Order {order_id}: expected {db_amount} paise, received {amount_paid} paise.",
                    file_name="main.py",
                )
                raise HTTPException(status_code=400, detail="Amount mismatch")
        except ValueError:
            raise HTTPException(status_code=400, detail="Invalid amount")

    redeemed_plan = _redeem_paid_order(order_id, db_studio_id, payment_id)
    return {"status": "success", "event": event_name, "plan": redeemed_plan}


# ==========================================
# CLIENT & GUEST API ROUTES
# ==========================================
@app.post("/api/client/login")
def client_login(request: Request, email: str = Form(...), password: str = Form(...)):
    rate_limiter.check("client_login", get_client_ip(request), limit=10, window_seconds=60)
    email = email.strip().lower()
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        "SELECT id, name, client_password FROM events WHERE LOWER(client_email)=%s",
        (email,)
    )
    event = cursor.fetchone()
    if not event:
        conn.close()
        raise HTTPException(status_code=401, detail="Invalid credentials")

    event_id, event_name, stored_pw = event
    is_valid, needs_rehash = verify_password(password, stored_pw)
    if not is_valid:
        conn.close()
        raise HTTPException(status_code=401, detail="Invalid credentials")

    if needs_rehash:
        cursor.execute("UPDATE events SET client_password = %s WHERE id = %s", (hash_password(password), event_id))
        conn.commit()

    conn.close()
    token = create_access_token(event_id, "client", {"event_name": event_name})
    return {
        "status": "success",
        "access_token": token,
        "event_id": event_id,
        "event_name": event_name,
    }


@app.get("/api/client/all-photos/{event_id}")
def get_all_photos(event_id: str, auth: dict = Depends(require_client_or_studio)):
    conn = get_db_connection()
    try:
        cursor = conn.cursor()
        cursor.execute('''
            SELECT e.studio_id, e.name, e.cloudinary_prefix, s.cloud_name, s.api_key, s.api_secret, s.plan_type, e.created_at, s.plan_expiry
            FROM events e JOIN studios s ON e.studio_id = s.id WHERE e.id = %s
        ''', (event_id,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Event not found")

        studio_id, event_name, prefix, c_name, a_key, a_secret, plan_type, ev_created_at, plan_expiry = row
        if a_secret:
            try:
                a_secret = decrypt_api_secret(a_secret)
            except Exception:
                a_secret = ""
        if auth["role"] == "client" and auth["sub"] != event_id:
            raise HTTPException(status_code=403, detail="Unauthorized event access")
        if auth["role"] == "studio" and auth["sub"] != studio_id:
            raise HTTPException(status_code=403, detail="Unauthorized studio access")

        plan_type = check_and_sync_plan(cursor, conn, studio_id)
        conn.commit()
        if auth["role"] == "client":
            is_exp, _ = _is_free_event_expired(ev_created_at, plan_type, plan_expiry)
            if is_exp:
                raise HTTPException(status_code=403, detail="This event gallery has expired. Please contact the studio.")

        cursor.execute("SELECT photo_url FROM event_photos WHERE event_id = %s ORDER BY created_at DESC NULLS LAST", (event_id,))
        photos = [r[0] for r in cursor.fetchall()]

        if not photos and c_name and a_key and a_secret:  # legacy Cloudinary fallback
            if plan_type in ('pro', 'pro_yearly', 'plus_monthly', 'plus_yearly', 'developer'):
                next_cursor = None
                for _ in range(10):
                    resources = cloudinary.api.resources(
                        type="upload", prefix=prefix, max_results=500, next_cursor=next_cursor,
                        cloud_name=c_name, api_key=a_key, api_secret=a_secret
                    )
                    photos.extend([r["secure_url"] for r in resources.get("resources", [])])
                    next_cursor = resources.get("next_cursor")
                    if not next_cursor:
                        break
            else:
                resources = cloudinary.api.resources(
                    type="upload", prefix=prefix, max_results=FREE_PHOTO_LIMIT,
                    cloud_name=c_name, api_key=a_key, api_secret=a_secret
                )
                photos = [r["secure_url"] for r in resources.get("resources", [])]

        cursor.execute("SELECT photo_url FROM photo_favorites WHERE event_id = %s", (event_id,))
        fav_set = {r[0] for r in cursor.fetchall()}
    finally:
        conn.close()

    items = [{"url": url, "is_favorite": url in fav_set} for url in photos]
    return {"status": "success", "event_name": event_name, "photos": photos, "items": items}


@app.post("/api/client/toggle-favorite")
def toggle_favorite(
    event_id: str = Form(...),
    photo_url: str = Form(...),
    auth: dict = Depends(require_client_or_studio)
):
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute("SELECT studio_id FROM events WHERE id = %s", (event_id,))
        ev_row = cursor.fetchone()
        if not ev_row:
            raise HTTPException(status_code=404, detail="Event not found")
        if auth["role"] == "client" and auth["sub"] != event_id:
            raise HTTPException(status_code=403, detail="Unauthorized event access")
        if auth["role"] == "studio" and auth["sub"] != ev_row[0]:
            raise HTTPException(status_code=403, detail="Unauthorized studio access")

        cursor.execute(
            """
            SELECT 1 FROM event_photos WHERE event_id = %s AND photo_url = %s
            UNION
            SELECT 1 FROM photo_faces WHERE event_id = %s AND photo_url = %s
            LIMIT 1
            """,
            (event_id, photo_url, event_id, photo_url)
        )
        if not cursor.fetchone():
            raise HTTPException(status_code=400, detail="Photo does not belong to this event")

        cursor.execute(
            "SELECT id FROM photo_favorites WHERE event_id = %s AND photo_url = %s",
            (event_id, photo_url)
        )
        existing = cursor.fetchone()
        if existing:
            cursor.execute("DELETE FROM photo_favorites WHERE id = %s", (existing[0],))
            conn.commit()
            return {"status": "success", "is_favorite": False}
        else:
            cursor.execute(
                "INSERT INTO photo_favorites (id, event_id, photo_url) VALUES (%s, %s, %s) ON CONFLICT (event_id, photo_url) DO NOTHING",
                (uuid.uuid4().hex, event_id, photo_url)
            )
            conn.commit()
            return {"status": "success", "is_favorite": True}
    finally:
        conn.close()


_DEFAULT_OG_IMAGE_URL = "https://winlens.online/og-preview.png?v=47"
_WHITE_LABEL_OG_PLANS = ("plus_monthly", "plus_yearly", "developer")


def _load_og_font(size: int, bold: bool = False):
    candidates = (
        [
            "/usr/share/fonts/truetype/noto/NotoSansTamil-Bold.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
        ]
        if bold
        else [
            "/usr/share/fonts/truetype/noto/NotoSansTamil-Regular.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
            "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
        ]
    )
    for fp in candidates:
        if os.path.exists(fp):
            try:
                return ImageFont.truetype(fp, size)
            except Exception:
                pass
    try:
        return ImageFont.load_default(size=size)
    except Exception:
        return ImageFont.load_default()


def _fit_og_text(draw, text: str, max_width: int, start_size: int, min_size: int, bold: bool = True):
    clean = " ".join(str(text or "").split()).strip()
    if not clean:
        return "", _load_og_font(start_size, bold=bold)
    for sz in range(start_size, min_size - 1, -2):
        font = _load_og_font(sz, bold=bold)
        bbox = draw.textbbox((0, 0), clean, font=font)
        if (bbox[2] - bbox[0]) <= max_width:
            return clean, font
    font = _load_og_font(min_size, bold=bold)
    while len(clean) > 4:
        trial = clean.rstrip() + "…"
        bbox = draw.textbbox((0, 0), trial, font=font)
        if (bbox[2] - bbox[0]) <= max_width:
            return trial, font
        clean = clean[:-1]
    return clean, font


def _render_studio_og_banner(logo_data_url: str, event_name: str, studio_name: str, white_label: bool = False) -> bytes:
    """Renders a 1200x630 Royal Midnight Gold WhatsApp OG banner featuring the studio's uploaded logo."""
    W, H = 1200, 630
    bg = Image.new("RGB", (W, H), (11, 18, 32))
    draw = ImageDraw.Draw(bg)

    # Subtle outer & inner gold frame
    gold = (201, 150, 59)
    gold_light = (232, 196, 118)
    draw.rounded_rectangle([18, 18, W - 18, H - 18], radius=24, outline=gold, width=4)
    draw.rounded_rectangle([32, 32, W - 32, H - 32], radius=18, outline=(95, 74, 34), width=1)

    # Decode uploaded studio logo
    header, b64_part = logo_data_url.split(",", 1)
    logo_bytes = base64.b64decode(b64_part)
    logo_img = Image.open(io.BytesIO(logo_bytes))
    logo_img = ImageOps.exif_transpose(logo_img).convert("RGBA")

    # White circular badge with gold ring centered near the top
    badge_size = 248
    bx = (W - badge_size) // 2
    by = 68 if not white_label else 88
    draw.ellipse([bx - 8, by - 8, bx + badge_size + 8, by + badge_size + 8], fill=gold)

    # Compose logo safely inside circular white badge with clipped alpha mask (prevents square corners poking out)
    badge = Image.new("RGBA", (badge_size, badge_size), (255, 255, 255, 255))
    inner_max = int(badge_size * 0.70)  # 173px -> diagonal ~245px < 248px badge
    logo_copy = logo_img.copy()
    logo_copy.thumbnail((inner_max, inner_max), Image.Resampling.LANCZOS)
    lx = (badge_size - logo_copy.width) // 2
    ly = (badge_size - logo_copy.height) // 2
    badge.alpha_composite(logo_copy, (lx, ly))

    mask = Image.new("L", (badge_size, badge_size), 0)
    ImageDraw.Draw(mask).ellipse([0, 0, badge_size - 1, badge_size - 1], fill=255)
    bg.paste(badge.convert("RGB"), (bx, by), mask)

    # Studio name in gold
    s_txt, s_font = _fit_og_text(draw, studio_name, max_width=1020, start_size=50, min_size=28, bold=True)
    sb = draw.textbbox((0, 0), s_txt, font=s_font)
    sy = by + badge_size + 36
    draw.text(((W - (sb[2] - sb[0])) // 2, sy), s_txt, fill=gold_light, font=s_font)

    # Event name in crisp white
    e_txt, e_font = _fit_og_text(draw, event_name, max_width=1020, start_size=34, min_size=22, bold=False)
    eb = draw.textbbox((0, 0), e_txt, font=e_font)
    ey = sy + (sb[3] - sb[1]) + 20
    draw.text(((W - (eb[2] - eb[0])) // 2, ey), e_txt, fill=(241, 245, 249), font=e_font)

    # Subtle bottom branding for Pro plans (omitted on Studio Plus for pure white-label)
    if not white_label:
        foot = "WINLENS · AI-POWERED EVENT GALLERY"
        f_font = _load_og_font(20, bold=False)
        fb = draw.textbbox((0, 0), foot, font=f_font)
        draw.text(((W - (fb[2] - fb[0])) // 2, H - 76), foot, fill=(148, 163, 184), font=f_font)

    out = io.BytesIO()
    bg.save(out, format="PNG", optimize=True)
    return out.getvalue()


@app.get("/api/guest/event-info/{event_id}")
def get_guest_event_info(event_id: str):
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            "SELECT e.name, s.name, e.created_at, s.id, COALESCE(s.custom_qr_logo, ''), s.plan_expiry FROM events e JOIN studios s ON e.studio_id = s.id WHERE e.id = %s",
            (event_id,)
        )
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Event not found")
        active_plan = check_and_sync_plan(cursor, conn, row[3])
        conn.commit()
    finally:
        conn.close()
    is_exp, days_left = _is_free_event_expired(row[2], active_plan, row[5])
    raw_logo = row[4] or ""
    has_custom_logo = bool(raw_logo and active_plan in PAID_QR_LOGO_PLANS and raw_logo.startswith("data:image/"))
    is_wl = active_plan in _WHITE_LABEL_OG_PLANS
    cache_seed = f"{row[0] or ''}|{row[1] or ''}|{int(is_wl)}|{raw_logo}"
    logo_ver = hashlib.sha256(cache_seed.encode("utf-8")).hexdigest()[:8] if has_custom_logo else ""
    return {
        "status": "success",
        "event_name": row[0],
        "studio_name": row[1],
        "is_expired": is_exp,
        "expires_in_days": days_left,
        "plan_type": "free" if active_plan == "free" else "paid",
        "has_custom_logo": has_custom_logo,
        "logo_ver": logo_ver,
    }


@app.api_route("/api/guest/event-og-image/{event_id}.png", methods=["GET", "HEAD"])
def get_guest_event_og_image(event_id: str, request: Request):
    rate_limiter.check("og_img_ip", get_client_ip(request), limit=60, window_seconds=60)
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            "SELECT e.name, s.name, s.id, COALESCE(s.custom_qr_logo, '') FROM events e JOIN studios s ON e.studio_id = s.id WHERE e.id = %s",
            (event_id,)
        )
        row = cursor.fetchone()
        if not row:
            return RedirectResponse(url=_DEFAULT_OG_IMAGE_URL, status_code=302)
        active_plan = check_and_sync_plan(cursor, conn, row[2])
        conn.commit()
    finally:
        conn.close()

    event_name, studio_name, _, raw_logo = row
    if active_plan not in PAID_QR_LOGO_PLANS or not raw_logo or not raw_logo.startswith("data:image/"):
        return RedirectResponse(url=_DEFAULT_OG_IMAGE_URL, status_code=302)
    if request.method == "HEAD":
        return Response(
            content=b"",
            media_type="image/png",
            headers={"Cache-Control": "public, max-age=3600"},
        )
    try:
        png_bytes = _render_studio_og_banner(
            raw_logo,
            event_name or "Event Gallery",
            studio_name or "WinLens Studio",
            white_label=(active_plan in _WHITE_LABEL_OG_PLANS),
        )
        return Response(
            content=png_bytes,
            media_type="image/png",
            headers={"Cache-Control": "public, max-age=3600"},
        )
    except Exception:
        logger.warning("Failed to render studio OG banner for %s", event_id, exc_info=True)
        return RedirectResponse(url=_DEFAULT_OG_IMAGE_URL, status_code=302)


@app.post("/api/guest/search")
def guest_search(request: Request, event_id: str = Form(...), selfie: UploadFile = File(...)):
    rate_limiter.check("guest_ip", get_client_ip(request), limit=120, window_seconds=60)
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("SELECT e.collection_id, e.created_at, e.studio_id, s.plan_expiry FROM events e JOIN studios s ON e.studio_id = s.id WHERE e.id=%s", (event_id,))
    row = cursor.fetchone()
    if not row or not row[0]:
        conn.close()
        raise HTTPException(status_code=404, detail="Event or Collection not found")
    active_plan = check_and_sync_plan(cursor, conn, row[2])
    conn.commit()
    conn.close()
    is_exp, _ = _is_free_event_expired(row[1], active_plan, row[3])
    if is_exp:
        raise HTTPException(status_code=403, detail="This event gallery has expired. Please contact the studio.")
    rate_limiter.check("guest_event", event_id, limit=300, window_seconds=60)
    collection_id = row[0]

    selfie_bytes = selfie.file.read(10 * 1024 * 1024 + 1)
    if not selfie_bytes:
        raise HTTPException(status_code=400, detail="Please upload a valid selfie image.")
    if len(selfie_bytes) > 10 * 1024 * 1024:
        raise HTTPException(status_code=413, detail="Selfie image too large (max 10 MB)")
    matched_face_ids = rekognition_search_faces_by_image(collection_id, selfie_bytes)

    if not matched_face_ids:
        return {"status": "success", "photos": []}

    conn = get_db_connection()
    cursor = conn.cursor()
    placeholders = ",".join(["%s"] * len(matched_face_ids))
    cursor.execute(
        f"SELECT DISTINCT photo_url FROM photo_faces WHERE event_id=%s AND face_id IN ({placeholders})",
        [event_id] + matched_face_ids
    )
    photo_urls = [r[0] for r in cursor.fetchall()]
    conn.close()

    photos = []
    for url in photo_urls:
        if "res.cloudinary.com/" in url and "/upload/" in url:
            download_url = url.replace("/upload/", "/upload/fl_attachment/", 1)
        elif extract_r2_key_from_url(url):
            download_url = r2_get_download_url(url)
        else:
            download_url = url
        photos.append({"preview": url, "download": download_url})

    return {"status": "success", "photos": photos}


# ==========================================
# ADMIN API ROUTES
# ==========================================
def verify_admin_key(request: Request, x_admin_key: str = Header(default="")):
    client_ip = get_client_ip(request)
    rate_limiter.check("admin", client_ip, limit=30, window_seconds=60)
    if not ADMIN_SECRET_KEY or not hmac.compare_digest(
        x_admin_key.encode("utf-8"), ADMIN_SECRET_KEY.encode("utf-8")
    ):
        user_agent = (request.headers.get("user-agent") or "unknown")[:120]
        record_error(
            layer="SECURITY",
            severity="warning",
            endpoint=request.url.path,
            method=request.method,
            error_type="InvalidAdminKey",
            message=f"Failed admin login attempt with invalid X-Admin-Key | IP: {client_ip} | UA: {user_agent}",
            file_name="main.py",
        )
        raise HTTPException(status_code=401, detail="Invalid Admin Key")


@app.get("/api/admin/studios", dependencies=[Depends(verify_admin_key)])
def admin_get_studios():
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("""
        SELECT 
            id, name, email, plan_type, photos_uploaded, cloud_name, 
            TO_CHAR(created_at AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD HH12:MI AM'),
            TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD'),
            COALESCE(bonus_photo_credits, 0),
            COALESCE(signup_ip, ''),
            COALESCE(duplicate_ip_flag, FALSE),
            COALESCE(referral_code, ''),
            COALESCE(referral_count, 0)
        FROM studios ORDER BY created_at DESC NULLS LAST
    """)
    studios = cursor.fetchall()
    conn.close()

    result = []
    for s in studios:
        p = (s[3] or "free").strip().lower()
        exp = s[7]
        if p == "free":
            dur = "Lifetime"
        elif p in ("plus_yearly", "pro_yearly"):
            dur = "1 Year"
        elif p == "event_149":
            dur = "30 Days"
        elif p in ("plus_monthly", "pro"):
            dur = "1 Month"
        elif p == "developer":
            dur = "No Expiry"
        else:
            dur = p.replace("_", " ").title()
        result.append({
            "id": s[0],
            "name": s[1],
            "email": s[2],
            "plan": p,
            "photos": s[4] or 0,
            "cloud_name": s[5] or "No Cloud",
            "created_at": s[6] or "N/A",
            "plan_expiry": exp or ("Lifetime" if p == "free" else "N/A"),
            "plan_duration": dur,
            "expiry_date": exp,
            "bonus_credits": s[8] or 0,
            "signup_ip": s[9] or "",
            "duplicate_ip_flag": bool(s[10]),
            "referral_code": s[11] or "",
            "referral_count": s[12] or 0,
        })
    return {"status": "success", "studios": result}


@app.post("/api/admin/update-plan", dependencies=[Depends(verify_admin_key)])
def admin_update_plan(email: str = Form(...), plan_type: str = Form(...)):
    plan_type = plan_type.strip().lower()
    email = email.strip().lower()
    if plan_type not in ("free", "event_149", "pro", "pro_yearly", "developer", "plus_monthly", "plus_yearly"):
        raise HTTPException(status_code=400, detail="plan_type must be free, event_149, pro, pro_yearly, plus_monthly, plus_yearly or developer")
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        if plan_type in ('free', 'developer'):
            cursor.execute(
                "UPDATE studios SET plan_type = %s, plan_expiry = NULL, event_pass_bonus_photos = 0 WHERE LOWER(email) = %s "
                "RETURNING TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD')",
                (plan_type, email)
            )
            row = cursor.fetchone()
            dur = "Lifetime" if plan_type == 'free' else "No Expiry"
        elif plan_type == 'event_149':
            cursor.execute(
                "UPDATE studios SET plan_type = %s, plan_warned_5d = FALSE, event_pass_bonus_photos = 0, photos_uploaded = 0, quota_reset_at = CURRENT_TIMESTAMP, "
                "plan_expiry = CURRENT_TIMESTAMP + INTERVAL '30 days' WHERE LOWER(email) = %s "
                "RETURNING TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD')",
                (plan_type, email)
            )
            row = cursor.fetchone()
            if row:
                cursor.execute(
                    "UPDATE events SET created_at = CURRENT_TIMESTAMP, expiry_warned_5d = FALSE "
                    "WHERE id = (SELECT id FROM events WHERE studio_id = (SELECT id FROM studios WHERE LOWER(email) = %s LIMIT 1) ORDER BY created_at DESC NULLS LAST LIMIT 1)",
                    (email,)
                )
            dur = "30 Days"
        elif plan_type in ('plus_yearly', 'pro_yearly'):
            cursor.execute(
                "UPDATE studios SET plan_type = %s, plan_warned_5d = FALSE, event_pass_bonus_photos = 0, photos_uploaded = 0, quota_reset_at = CURRENT_TIMESTAMP, "
                "plan_expiry = CURRENT_TIMESTAMP + INTERVAL '1 year' WHERE LOWER(email) = %s "
                "RETURNING TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD')",
                (plan_type, email)
            )
            row = cursor.fetchone()
            dur = "1 Year"
        else:
            cursor.execute(
                "UPDATE studios SET plan_type = %s, plan_warned_5d = FALSE, event_pass_bonus_photos = 0, photos_uploaded = 0, quota_reset_at = CURRENT_TIMESTAMP, "
                "plan_expiry = CURRENT_TIMESTAMP + INTERVAL '1 month' WHERE LOWER(email) = %s "
                "RETURNING TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD')",
                (plan_type, email)
            )
            row = cursor.fetchone()
            dur = "1 Month"
        if not row:
            conn.rollback()
            raise HTTPException(status_code=404, detail="Studio not found")
        new_exp = row[0]
        conn.commit()
        return {"status": "success", "plan": plan_type, "plan_duration": dur, "expiry_date": new_exp}
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
        record_error(exc=e, layer="BACKEND", severity="critical", endpoint="/api/admin/update-plan", method="POST")
        logger.exception("Internal server error")
        raise HTTPException(status_code=500, detail="Internal server error. Please try again.")
    finally:
        conn.close()

@app.post("/api/admin/extend-days", dependencies=[Depends(verify_admin_key)])
def admin_extend_days(email: str = Form(...), days: int = Form(...)):
    email = email.strip().lower()
    if days < 1 or days > 365:
        raise HTTPException(status_code=400, detail="days must be between 1 and 365")
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute("SELECT plan_type FROM studios WHERE LOWER(email) = %s", (email,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Studio not found")
        plan_type = (row[0] or "free").strip().lower()
        if plan_type in ("free", "developer"):
            raise HTTPException(status_code=400, detail="Only paid plans with expiry can be extended")
        cursor.execute(
            """
            UPDATE studios
            SET plan_warned_5d = FALSE, plan_expiry = GREATEST(COALESCE(plan_expiry, CURRENT_TIMESTAMP), CURRENT_TIMESTAMP) + make_interval(days => %s)
            WHERE LOWER(email) = %s
            RETURNING TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD')
            """,
            (days, email)
        )
        updated = cursor.fetchone()
        new_exp = updated[0] if updated else None
        conn.commit()
        return {"status": "success", "email": email, "days_added": days, "plan": plan_type, "expiry_date": new_exp}
    except HTTPException:
        conn.rollback()
        raise
    except Exception as e:
        conn.rollback()
        record_error(exc=e, layer="BACKEND", severity="critical", endpoint="/api/admin/extend-days", method="POST")
        logger.exception("Internal server error")
        raise HTTPException(status_code=500, detail="Internal server error. Please try again.")
    finally:
        conn.close()


@app.post("/api/admin/add-bonus-credits", dependencies=[Depends(verify_admin_key)])
def admin_add_bonus_credits(email: str = Form(...), credits: int = Form(...)):
    email = email.strip().lower()
    if credits == 0 or credits < -10000 or credits > 10000:
        raise HTTPException(status_code=400, detail="credits must be between -10000 and 10000 (non-zero)")
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            """
            UPDATE studios
            SET bonus_photo_credits = GREATEST(0, COALESCE(bonus_photo_credits, 0) + %s)
            WHERE LOWER(email) = %s
            RETURNING COALESCE(bonus_photo_credits, 0)
            """,
            (credits, email)
        )
        row = cursor.fetchone()
        if not row:
            conn.rollback()
            raise HTTPException(status_code=404, detail="Studio not found")
        total_bonus = row[0] or 0
        conn.commit()
        return {"status": "success", "email": email, "credits_added": credits, "bonus_credits": total_bonus}
    except HTTPException:
        conn.rollback()
        raise
    except Exception as e:
        conn.rollback()
        record_error(exc=e, layer="BACKEND", severity="critical", endpoint="/api/admin/add-bonus-credits", method="POST")
        logger.exception("Internal server error")
        raise HTTPException(status_code=500, detail="Internal server error. Please try again.")
    finally:
        conn.close()


@app.post("/api/admin/reset-bonus-credits", dependencies=[Depends(verify_admin_key)])
def admin_reset_bonus_credits(email: str = Form(...)):
    email = email.strip().lower()
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            "UPDATE studios SET bonus_photo_credits = 0 WHERE LOWER(email) = %s RETURNING COALESCE(bonus_photo_credits, 0)",
            (email,)
        )
        row = cursor.fetchone()
        if not row:
            conn.rollback()
            raise HTTPException(status_code=404, detail="Studio not found")
        conn.commit()
        return {"status": "success", "email": email, "bonus_credits": 0}
    except HTTPException:
        conn.rollback()
        raise
    except Exception as e:
        conn.rollback()
        record_error(exc=e, layer="BACKEND", severity="critical", endpoint="/api/admin/reset-bonus-credits", method="POST")
        logger.exception("Internal server error")
        raise HTTPException(status_code=500, detail="Internal server error. Please try again.")
    finally:
        conn.close()


@app.post("/api/admin/delete-studio", dependencies=[Depends(verify_admin_key)])
def admin_delete_studio(email: str = Form(...)):
    email = email.strip().lower()
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute("SELECT id, cloud_name, api_key, api_secret FROM studios WHERE LOWER(email) = %s", (email,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Studio not found")
        studio_id, c_name, a_key = row[0], row[1], row[2]
        a_secret = None
        if row[3]:
            try:
                a_secret = decrypt_api_secret(row[3])
            except Exception as _dec_err:
                logger.warning(f"admin_delete_studio decrypt_api_secret skipped for studio {studio_id}: {_dec_err}")
                a_secret = None

        cursor.execute("SELECT id, collection_id, cloudinary_prefix FROM events WHERE studio_id = %s", (studio_id,))
        events = cursor.fetchall()

        # DB-first commit so failed DB deletes never destroy live files/collections
        for ev in events:
            ev_id = ev[0]
            cursor.execute("DELETE FROM photo_favorites WHERE event_id = %s", (ev_id,))
            cursor.execute("DELETE FROM photo_faces WHERE event_id = %s", (ev_id,))
            cursor.execute("DELETE FROM event_photos WHERE event_id = %s", (ev_id,))

        # Clean up password_reset_tokens safely even if table has not been initialized yet
        cursor.execute("SAVEPOINT sp_prt_del")
        try:
            cursor.execute("DELETE FROM password_reset_tokens WHERE studio_id = %s", (studio_id,))
            cursor.execute("RELEASE SAVEPOINT sp_prt_del")
        except Exception:
            cursor.execute("ROLLBACK TO SAVEPOINT sp_prt_del")

        cursor.execute("DELETE FROM events WHERE studio_id = %s", (studio_id,))
        cursor.execute("DELETE FROM studios WHERE id = %s", (studio_id,))
        conn.commit()

        # Best-effort external cleanup after DB commit
        for ev in events:
            ev_id, coll_id, cl_prefix = ev[0], ev[1], ev[2]
            if coll_id:
                try:
                    rekognition_delete_collection(coll_id)
                except Exception as _rk_err:
                    logger.warning(f"Rekognition cleanup failed while deleting studio {studio_id} event {ev_id}: {_rk_err}")
            if is_r2_configured():
                try:
                    r2_delete_event_prefix(ev_id)
                except Exception as _r2_err:
                    logger.warning(f"R2 cleanup failed while deleting studio {studio_id} event {ev_id}: {_r2_err}")
            if cl_prefix and c_name and a_key and a_secret:
                try:
                    for _ in range(10):
                        del_res = cloudinary.api.delete_resources_by_prefix(cl_prefix, cloud_name=c_name, api_key=a_key, api_secret=a_secret)
                        if not (isinstance(del_res, dict) and del_res.get("partial")):
                            break
                except Exception as _cl_err:
                    logger.warning(f"Cloudinary cleanup failed while deleting studio {studio_id} event {ev_id}: {_cl_err}")

        return {"status": "success", "message": "Studio and all related data deleted"}
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
        record_error(exc=e, layer="BACKEND", severity="critical", endpoint="backend_route", method="POST")
        logger.exception("Internal server error")
        raise HTTPException(status_code=500, detail="Internal server error. Please try again.")
    finally:
        conn.close()


@app.post("/api/admin/sync-photo-count", dependencies=[Depends(verify_admin_key)])
def admin_sync_photo_count(email: str = Form(...)):
    email = email.strip().lower()
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute("SELECT id, quota_reset_at FROM studios WHERE LOWER(email) = %s", (email,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Studio not found")
        studio_id, quota_reset_at = row[0], row[1]

        cursor.execute(
            """
            SELECT COUNT(DISTINCT url) FROM (
                SELECT ep.photo_url AS url FROM event_photos ep JOIN events e ON ep.event_id = e.id WHERE e.studio_id = %s
                UNION
                SELECT pf.photo_url AS url FROM photo_faces pf JOIN events e ON pf.event_id = e.id WHERE e.studio_id = %s
            ) AS combined_life
            """,
            (studio_id, studio_id)
        )
        lifetime_count = int(cursor.fetchone()[0] or 0)

        if quota_reset_at is None:
            actual_count = lifetime_count
        else:
            cursor.execute(
                """
                SELECT COUNT(DISTINCT url) FROM (
                    SELECT ep.photo_url AS url
                    FROM event_photos ep
                    JOIN events e ON ep.event_id = e.id
                    WHERE e.studio_id = %s AND ep.created_at >= %s
                    UNION
                    SELECT pf.photo_url AS url
                    FROM photo_faces pf
                    JOIN events e ON pf.event_id = e.id
                    WHERE e.studio_id = %s
                      AND EXISTS (
                          SELECT 1 FROM event_photos ep2
                          WHERE ep2.event_id = pf.event_id
                            AND ep2.photo_url = pf.photo_url
                            AND ep2.created_at >= %s
                      )
                ) AS combined_current
                """,
                (studio_id, quota_reset_at, studio_id, quota_reset_at)
            )
            actual_count = int(cursor.fetchone()[0] or 0)

        cursor.execute(
            """
            UPDATE studios
            SET photos_uploaded = GREATEST(COALESCE(photos_uploaded, 0), %s),
                lifetime_photos_uploaded = GREATEST(COALESCE(lifetime_photos_uploaded, 0), %s)
            WHERE id = %s
            """,
            (actual_count, lifetime_count, studio_id)
        )
        conn.commit()
        return {"status": "success", "new_count": actual_count, "lifetime_count": lifetime_count}
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
        record_error(exc=e, layer="BACKEND", severity="critical", endpoint="backend_route", method="POST")
        logger.exception("Internal server error")
        raise HTTPException(status_code=500, detail="Internal server error. Please try again.")
    finally:
        conn.close()


@app.post("/api/admin/sync-all-photo-counts", dependencies=[Depends(verify_admin_key)])
def admin_sync_all_photo_counts():
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            """
            UPDATE studios s
            SET photos_uploaded = GREATEST(COALESCE(s.photos_uploaded, 0), COALESCE((
                    SELECT COUNT(DISTINCT url) FROM (
                        SELECT ep.photo_url AS url
                        FROM event_photos ep
                        JOIN events e ON ep.event_id = e.id
                        WHERE e.studio_id = s.id
                          AND (s.quota_reset_at IS NULL OR ep.created_at >= s.quota_reset_at)
                        UNION
                        SELECT pf.photo_url AS url
                        FROM photo_faces pf
                        JOIN events e ON pf.event_id = e.id
                        WHERE e.studio_id = s.id
                          AND (
                              s.quota_reset_at IS NULL
                              OR EXISTS (
                                  SELECT 1 FROM event_photos ep2
                                  WHERE ep2.event_id = pf.event_id
                                    AND ep2.photo_url = pf.photo_url
                                    AND ep2.created_at >= s.quota_reset_at
                              )
                          )
                    ) AS combined_current
                ), 0)),
                lifetime_photos_uploaded = GREATEST(COALESCE(s.lifetime_photos_uploaded, 0), COALESCE((
                    SELECT COUNT(DISTINCT url) FROM (
                        SELECT ep.photo_url AS url FROM event_photos ep JOIN events e ON ep.event_id = e.id WHERE e.studio_id = s.id
                        UNION
                        SELECT pf.photo_url AS url FROM photo_faces pf JOIN events e ON pf.event_id = e.id WHERE e.studio_id = s.id
                    ) AS combined_life
                ), 0))
            """
        )
        affected = cursor.rowcount
        conn.commit()
        return {"status": "success", "studios_updated": affected}
    except Exception as e:
        conn.rollback()
        record_error(exc=e, layer="BACKEND", severity="critical", endpoint="backend_route", method="POST")
        logger.exception("Internal server error")
        raise HTTPException(status_code=500, detail="Internal server error. Please try again.")
    finally:
        conn.close()

@app.get("/api/admin/studio-photos/{studio_id}", dependencies=[Depends(verify_admin_key)])
def admin_get_studio_photos(studio_id: str):
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            """
            SELECT e.id, e.name, ep.photo_url
            FROM events e
            LEFT JOIN event_photos ep ON ep.event_id = e.id
            WHERE e.studio_id = %s
            ORDER BY e.created_at DESC NULLS LAST
            """,
            (studio_id,)
        )
        rows = cursor.fetchall()
        events_map = {}
        all_photos = []
        for eid, ename, purl in rows:
            if eid not in events_map:
                events_map[eid] = {"event_id": eid, "event_name": ename, "photos": []}
            if purl:
                events_map[eid]["photos"].append(purl)
                all_photos.append(purl)
        return {
            "status": "success",
            "events": list(events_map.values()),
            "photos": all_photos
        }
    finally:
        conn.close()


# ==========================================
# HEALTH, FRONTEND ERRORS & ADMIN ERROR MONITOR
# ==========================================
class ClientErrorPayload(BaseModel):
    message: str = ""
    source: str = ""
    line: int = 0
    column: int = 0
    page: str = ""
    kind: str = "js_error"


class ErrorResolvePayload(BaseModel):
    id: str
    resolved: bool = True


class ErrorClearPayload(BaseModel):
    only_resolved: bool = False


@app.api_route("/health", methods=["GET", "HEAD"])
def health_check():
    """Lightweight ping endpoint for Admin Console & external UptimeRobot monitoring."""
    global _HEALTH_DB_WAS_DOWN
    db_status = "down"
    db_latency_ms = None
    conn = None
    t0 = time.perf_counter()
    try:
        try:
            conn = get_db_connection()
            cur = conn.cursor()
            cur.execute("SELECT 1")
            cur.fetchone()
            cur.close()
        except Exception:
            if conn:
                try:
                    conn.close()
                except Exception:
                    pass
                conn = None
            conn = get_db_connection()
            cur = conn.cursor()
            cur.execute("SELECT 1")
            cur.fetchone()
            cur.close()
        db_status = "up"
        db_latency_ms = int((time.perf_counter() - t0) * 1000)
        if _HEALTH_DB_WAS_DOWN:
            _HEALTH_DB_WAS_DOWN = False
            _maybe_send_telegram_recovery(
                endpoint="/health",
                verified_note=f"Live SELECT 1 passed — Database back UP ({db_latency_ms}ms)",
            )
    except Exception as e:
        _HEALTH_DB_WAS_DOWN = True
        record_error(
            exc=e,
            layer="SQL",
            severity="critical",
            endpoint="/health",
            method="GET",
            persist_db=False,
        )
    finally:
        if conn:
            try:
                conn.close()
            except Exception:
                pass
    uptime_seconds = int(time.time() - SERVER_STARTED_AT)
    return {
        "status": "healthy" if db_status == "up" else "degraded",
        "db": db_status,
        "db_latency_ms": db_latency_ms,
        "uptime_seconds": uptime_seconds,
        "started_at_ist": SERVER_STARTED_IST,
        "timestamp_ist": datetime.datetime.now(IST_TZ).strftime("%Y-%m-%d %I:%M:%S %p IST"),
    }


@app.post("/api/client-error")
def report_client_error(payload: ClientErrorPayload, request: Request):
    """Rate-limited endpoint to capture winlens.online browser JS & Promise errors."""
    rate_limiter.check("client_error", get_client_ip(request), limit=15, window_seconds=60)
    msg = sanitize_text(payload.message, 420)
    if not msg:
        return {"status": "ignored"}
    src_file = os.path.basename(urlparse(payload.source or "").path) or (payload.source or "winlens.online")
    page_path = urlparse(payload.page or "").path or "/"
    err_type = "PromiseRejection" if payload.kind == "promise_rejection" else "JavaScriptError"
    err_id = record_error(
        layer="FRONTEND",
        severity="warning",
        endpoint=f"PAGE {page_path}",
        method="BROWSER",
        error_type=err_type,
        message=msg,
        file_name=sanitize_text(src_file, 100),
        line_no=max(0, int(payload.line or 0)),
        func_name=f"col {max(0, int(payload.column or 0))}" if payload.column else "",
    )
    return {"status": "logged", "id": err_id}


@app.get("/api/admin/error-logs", dependencies=[Depends(verify_admin_key)])
def admin_get_error_logs():
    logs = []
    db_status = "up"
    pending_payments = []
    conn = None
    try:
        conn = get_db_connection()
        cur = conn.cursor()
        cur.execute("SELECT 1")
        cur.fetchone()

        cur.execute(
            """
            SELECT
                id, fingerprint, layer, severity, endpoint, method,
                file_name, line_no, func_name, code_line, error_type,
                message, fix_hint, count, resolved,
                TO_CHAR(first_seen AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD HH12:MI AM'),
                TO_CHAR(last_seen AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD HH12:MI AM'),
                last_seen
            FROM error_logs
            ORDER BY resolved ASC, last_seen DESC
            LIMIT 100
            """
        )
        for r in cur.fetchall():
            last_dt = r[17]
            if last_dt and last_dt.tzinfo is None:
                last_dt = last_dt.replace(tzinfo=datetime.timezone.utc)
            logs.append({
                "id": r[0],
                "fingerprint": r[1],
                "layer": r[2],
                "severity": r[3],
                "endpoint": r[4] or "",
                "method": r[5] or "",
                "file_name": r[6] or "main.py",
                "line_no": r[7] or 0,
                "func_name": r[8] or "",
                "code_line": r[9] or "",
                "error_type": r[10] or "Error",
                "message": r[11] or "",
                "fix_hint": r[12] or "",
                "count": r[13] or 1,
                "resolved": bool(r[14]),
                "first_seen": r[15] or "",
                "last_seen": r[16] or "",
                "last_seen_ts": last_dt.isoformat() if last_dt else "",
            })

        # Proactive watch: non-paid payment orders (failed / created / stuck)
        cur.execute(
            """
            SELECT
                po.order_id, po.studio_id, COALESCE(s.name, 'Unknown'),
                po.plan_duration, po.amount, po.status,
                TO_CHAR(po.created_at AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD HH12:MI AM')
            FROM payment_orders po
            LEFT JOIN studios s ON s.id = po.studio_id
            WHERE LOWER(COALESCE(po.status, '')) != 'paid'
            ORDER BY po.created_at DESC
            LIMIT 20
            """
        )
        for p in cur.fetchall():
            pending_payments.append({
                "order_id": p[0],
                "studio_id": p[1],
                "studio_name": p[2],
                "plan_duration": p[3],
                "amount_inr": round((p[4] or 0) / 100.0, 2),
                "status": p[5] or "created",
                "created_at": p[6] or "",
            })
        cur.close()
    except Exception as e:
        db_status = "down"
        record_error(exc=e, layer="SQL", severity="critical", endpoint="/api/admin/error-logs", method="GET", persist_db=False)
        with _error_mem_lock:
            logs = sorted(_error_mem_logs.values(), key=lambda x: (x.get("resolved", False), x.get("last_seen_ts", "")), reverse=True)
            logs.sort(key=lambda x: x.get("resolved", False))
    finally:
        if conn:
            try:
                conn.close()
            except Exception:
                pass

    # Merge any in-memory errors when DB is up? No, DB is source of truth when up.
    now_utc = datetime.datetime.now(datetime.timezone.utc)
    now_ist_date = datetime.datetime.now(IST_TZ).strftime("%Y-%m-%d")

    hourly_counts = [0] * 24
    hourly_labels = []
    for h in range(23, -1, -1):
        dt_h = (now_utc - datetime.timedelta(hours=h)).astimezone(IST_TZ)
        hourly_labels.append(dt_h.strftime("%H"))

    today_errors = 0
    for item in logs:
        if (item.get("last_seen") or "").startswith(now_ist_date):
            today_errors += int(item.get("count", 1))
        ts = item.get("last_seen_ts")
        if ts:
            try:
                dt = datetime.datetime.fromisoformat(ts.replace("Z", "+00:00"))
                if dt.tzinfo is None:
                    dt = dt.replace(tzinfo=datetime.timezone.utc)
                diff_h = int((now_utc - dt).total_seconds() // 3600)
                if 0 <= diff_h < 24:
                    hourly_counts[23 - diff_h] += int(item.get("count", 1))
            except Exception:
                pass

    unresolved_logs = [x for x in logs if not x.get("resolved")]
    critical_count = sum(1 for x in unresolved_logs if x.get("severity") == "critical")
    warning_count = sum(1 for x in unresolved_logs if x.get("severity") == "warning")

    return {
        "status": "success",
        "logs": logs,
        "summary": {
            "total": len(logs),
            "unresolved": len(unresolved_logs),
            "critical": critical_count,
            "warnings": warning_count,
            "db_status": db_status,
            "uptime_seconds": int(time.time() - SERVER_STARTED_AT),
            "started_at_ist": SERVER_STARTED_IST,
            "today_errors": today_errors,
            "pending_payments_count": len(pending_payments),
            "telegram_configured": bool(TELEGRAM_BOT_TOKEN and TELEGRAM_CHAT_ID),
        },
        "hourly_24h": [
            {"label": hourly_labels[i], "count": hourly_counts[i]}
            for i in range(24)
        ],
        "pending_payments": pending_payments,
    }




_LIVE_PAYMENTS_LOCK = threading.Lock()
_LIVE_PAYMENTS_CACHE = {"ts": 0.0, "data": None}
_LIVE_PAYMENTS_TTL = 60  # seconds — prevents Razorpay rate-limit spam on auto-poll


def _fetch_razorpay_order_live(order_row: dict) -> dict:
    """Enrich a payment_orders row with live Razorpay payment status, method & failure reason."""
    oid = order_row["order_id"]
    db_status = (order_row["db_status"] or "created").lower()
    method_label = "Checkout"
    live_status = "pending"
    reason = ""
    note = "Checkout opened · Not attempted yet"
    payment_id = order_row["payment_id"] or ""

    if db_status == "paid":
        live_status = "success"
        note = "Captured · Payment received"

    if not (RAZORPAY_KEY_ID and RAZORPAY_KEY_SECRET):
        return {
            **order_row,
            "live_status": live_status,
            "method": method_label,
            "reason": "",
            "note": note if db_status == "paid" else "Razorpay keys not configured on server",
            "payment_id": payment_id,
        }

    try:
        resp = razorpay_client.order.payments(oid)
        items = resp.get("items", []) if isinstance(resp, dict) else []
        if items:
            # Prefer captured/authorized over failed, otherwise inspect most recent attempt
            items_sorted = sorted(items, key=lambda x: x.get("created_at", 0), reverse=True)
            captured = next((x for x in items_sorted if x.get("status") == "captured"), None)
            refunded = next((x for x in items_sorted if x.get("status") == "refunded"), None)
            authorized = next((x for x in items_sorted if x.get("status") == "authorized"), None)
            chosen = captured or refunded or authorized or items_sorted[0]

            rz_status = (chosen.get("status") or "").lower()
            raw_method = (chosen.get("method") or "").strip().lower()
            method_map = {
                "upi": "UPI",
                "card": "Card",
                "netbanking": "NetBanking",
                "wallet": "Wallet",
                "emi": "EMI",
                "paylater": "PayLater",
            }
            method_label = method_map.get(raw_method, raw_method.upper() if raw_method else "Checkout")
            payment_id = chosen.get("id") or payment_id

            if rz_status == "captured" or db_status == "paid":
                live_status = "success"
                note = "Captured · Payment received"
                reason = ""
            elif rz_status == "refunded":
                live_status = "refunded"
                note = "Payment refunded"
                reason = ""
            elif rz_status == "authorized":
                live_status = "pending"
                note = "Authorized · Awaiting capture"
                reason = ""
            elif rz_status == "failed":
                live_status = "failed"
                err_desc = sanitize_text(chosen.get("error_description") or "", 140)
                err_rsn = sanitize_text(chosen.get("error_reason") or "", 80).replace("_", " ").strip()
                err_code = sanitize_text(chosen.get("error_code") or "", 60)
                reason = err_desc or (err_rsn.capitalize() if err_rsn else err_code or "Payment failed")
                note = f"Reason: {reason}"
            else:
                live_status = "pending"
                note = "Checkout opened · Awaiting payment"
    except Exception as e:
        note = note if db_status == "paid" else "Could not fetch live Razorpay status"
        print(f"Razorpay live check failed for {oid}: {e}")

    return {
        "order_id": oid,
        "payment_id": payment_id,
        "studio_name": order_row["studio_name"],
        "plan_duration": order_row["plan_duration"],
        "amount_inr": order_row["amount_inr"],
        "live_status": live_status,
        "method": method_label,
        "reason": reason,
        "note": note,
        "created_at": order_row["created_at"],
    }


@app.get("/api/admin/payments-live", dependencies=[Depends(verify_admin_key)])
def admin_get_live_payments(force: int = 0):
    now_ts = time.time()
    with _LIVE_PAYMENTS_LOCK:
        _cached_lp = _LIVE_PAYMENTS_CACHE["data"]
        _cached_ts = _LIVE_PAYMENTS_CACHE["ts"]
    if not force and _cached_lp and (now_ts - _cached_ts) < _LIVE_PAYMENTS_TTL:
        cached_resp = dict(_cached_lp)
        cached_resp["cached"] = True
        return cached_resp

    rows = []
    conn = None
    try:
        conn = get_db_connection()
        cur = conn.cursor()
        cur.execute(
            """
            SELECT
                p.order_id,
                COALESCE(s.name, 'Studio'),
                COALESCE(p.plan_duration, 'monthly'),
                COALESCE(p.amount, 0),
                COALESCE(p.status, 'created'),
                COALESCE(p.payment_id, ''),
                TO_CHAR(p.created_at AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD HH12:MI AM')
            FROM payment_orders p
            LEFT JOIN studios s ON s.id = p.studio_id
            ORDER BY p.created_at DESC
            LIMIT 20
            """
        )
        for r in cur.fetchall():
            rows.append({
                "order_id": r[0],
                "studio_name": r[1],
                "plan_duration": r[2],
                "amount_inr": int((r[3] or 0) / 100),
                "db_status": r[4],
                "payment_id": r[5],
                "created_at": r[6] or "",
            })
    except Exception as e:
        record_error(exc=e, layer="SQL", severity="warning", endpoint="/api/admin/payments-live", method="GET")
        raise HTTPException(status_code=500, detail="Could not load payment orders")
    finally:
        if conn:
            try:
                conn.close()
            except Exception:
                pass

    from concurrent.futures import ThreadPoolExecutor
    payments = []
    if rows:
        with ThreadPoolExecutor(max_workers=6) as pool:
            payments = list(pool.map(_fetch_razorpay_order_live, rows))

    summary = {
        "total": len(payments),
        "success": sum(1 for p in payments if p["live_status"] == "success"),
        "failed": sum(1 for p in payments if p["live_status"] == "failed"),
        "pending": sum(1 for p in payments if p["live_status"] == "pending"),
        "refunded": sum(1 for p in payments if p["live_status"] == "refunded"),
    }
    ist_tz = datetime.timezone(datetime.timedelta(hours=5, minutes=30))
    payload = {
        "status": "success",
        "razorpay_configured": bool(RAZORPAY_KEY_ID and RAZORPAY_KEY_SECRET),
        "cached": False,
        "checked_at_ist": datetime.datetime.now(ist_tz).strftime("%I:%M:%S %p"),
        "summary": summary,
        "payments": payments,
    }
    with _LIVE_PAYMENTS_LOCK:
        _LIVE_PAYMENTS_CACHE["ts"] = now_ts
        _LIVE_PAYMENTS_CACHE["data"] = payload
    return payload



class DeletePaymentOrderPayload(BaseModel):
    order_id: str


@app.post("/api/admin/payments-live/delete", dependencies=[Depends(verify_admin_key)])
def admin_delete_payment_order(payload: DeletePaymentOrderPayload):
    oid = (payload.order_id or "").strip()
    if not oid.startswith("order_"):
        raise HTTPException(status_code=400, detail="Invalid order_id")
    conn = None
    try:
        conn = get_db_connection()
        cur = conn.cursor()
        cur.execute("SELECT status FROM payment_orders WHERE order_id = %s", (oid,))
        row = cur.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Order not found")
        if (row[0] or "").lower() == "paid":
            raise HTTPException(status_code=400, detail="Cannot delete a paid order")
        cur.execute("DELETE FROM payment_orders WHERE order_id = %s AND COALESCE(status, 'created') != 'paid'", (oid,))
        conn.commit()
        with _LIVE_PAYMENTS_LOCK:
            _LIVE_PAYMENTS_CACHE["ts"] = 0.0
            _LIVE_PAYMENTS_CACHE["data"] = None
        return {"status": "deleted", "order_id": oid}
    except HTTPException:
        if conn:
            conn.rollback()
        raise
    except Exception as e:
        if conn:
            conn.rollback()
        record_error(exc=e, layer="SQL", severity="warning", endpoint="/api/admin/payments-live/delete", method="POST")
        raise HTTPException(status_code=500, detail="Could not delete order")
    finally:
        if conn:
            try:
                conn.close()
            except Exception:
                pass


@app.post("/api/admin/error-logs/resolve", dependencies=[Depends(verify_admin_key)])
def admin_resolve_error_log(payload: ErrorResolvePayload):
    with _error_mem_lock:
        for item in _error_mem_logs.values():
            if item.get("id") == payload.id:
                item["resolved"] = payload.resolved
    conn = get_db_connection()
    cur = conn.cursor()
    try:
        cur.execute("UPDATE error_logs SET resolved = %s WHERE id = %s", (payload.resolved, payload.id))
        conn.commit()
        return {"status": "success", "id": payload.id, "resolved": payload.resolved}
    finally:
        cur.close()
        conn.close()


@app.post("/api/admin/error-logs/clear", dependencies=[Depends(verify_admin_key)])
def admin_clear_error_logs(payload: ErrorClearPayload):
    with _error_mem_lock:
        if payload.only_resolved:
            for k in [k for k, v in _error_mem_logs.items() if v.get("resolved")]:
                _error_mem_logs.pop(k, None)
        else:
            _error_mem_logs.clear()
    conn = get_db_connection()
    cur = conn.cursor()
    try:
        if payload.only_resolved:
            cur.execute("DELETE FROM error_logs WHERE resolved = TRUE")
        else:
            cur.execute("DELETE FROM error_logs")
        conn.commit()
        return {"status": "success"}
    finally:
        cur.close()
        conn.close()


# WinLens Automated Forgot Password (/api/auth/forgot-password, /api/auth/reset-password)
from winlens_password_reset import router as winlens_reset_router, configure_password_reset
configure_password_reset(
    get_db_connection,
    hash_password,
    reserve_email_fn=_try_reserve_daily_email,
    refund_email_fn=_refund_daily_email,
    daily_resend_cap=DAILY_PASSWORD_RESET_CAP,
)
app.include_router(winlens_reset_router)

# ==========================================
# 5-DAY EXPIRY REMINDER EMAILS (RESEND API)
# ==========================================
EXPIRY_REMINDER_INTERVAL_SECONDS = 6 * 3600  # Check every 6 hours
_expiry_worker_started = False


def _send_winlens_email(to_email: str, subject: str, html: str, text_body: str) -> bool:
    if not to_email:
        return False
    resend_key = os.getenv("RESEND_API_KEY", "").strip()
    brevo_key = os.getenv("BREVO_API_KEY", "").strip()
    from_full = os.getenv("RESET_FROM_EMAIL", "WinLens Studio <support@winlens.online>").strip()
    if "<" in from_full and ">" in from_full:
        sender_name = from_full.split("<", 1)[0].strip() or "WinLens Studio"
        sender_email = from_full.split("<", 1)[1].split(">", 1)[0].strip()
    else:
        sender_name = "WinLens Studio"
        sender_email = from_full
    # 1) Try Resend first
    if resend_key:
        try:
            r = http_requests.post(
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
                    "text": text_body or "",
                },
                timeout=10,
            )
            if 200 <= r.status_code < 300:
                return True
            logger.warning(f"WinLens Resend email HTTP {r.status_code}: {r.text[:200]}")
        except Exception as e:
            logger.warning(f"WinLens Resend email failed to {to_email}: {e}")
    # 2) Fallback to Brevo
    if brevo_key:
        try:
            r = http_requests.post(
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
                    "textContent": text_body or "",
                },
                timeout=10,
            )
            if 200 <= r.status_code < 300:
                return True
            logger.warning(f"WinLens Brevo email HTTP {r.status_code}: {r.text[:200]}")
        except Exception as e:
            logger.warning(f"WinLens Brevo email failed to {to_email}: {e}")
    return False


def _build_reminder_html(studio_name: str, heading: str, body_line: str, cta_label: str = "Open Dashboard & Upgrade") -> str:
    safe_studio = html_lib.escape(studio_name or "Studio Owner")
    safe_heading = html_lib.escape(heading)
    safe_body = html_lib.escape(body_line)
    return (
        '<div style="font-family:Inter,Arial,sans-serif;background:#f8fafc;padding:24px;">'
        '<div style="max-width:520px;margin:0 auto;background:#ffffff;border:1px solid #e2e8f0;border-radius:14px;overflow:hidden;">'
        '<div style="background:#0f172a;padding:18px 22px;color:#e5c158;font-weight:800;font-size:16px;">WinLens Studio</div>'
        '<div style="padding:22px;color:#1e293b;line-height:1.55;">'
        f'<h2 style="margin:0 0 10px;font-size:18px;color:#0f172a;">{safe_heading}</h2>'
        f'<p style="margin:0 0 12px;font-size:14px;">Hi {safe_studio},</p>'
        f'<p style="margin:0 0 18px;font-size:14px;color:#334155;">{safe_body}</p>'
        f'<a href="https://winlens.online/" style="display:inline-block;background:#c9963b;color:#0f172a;text-decoration:none;font-weight:700;padding:10px 18px;border-radius:8px;font-size:13px;">{html_lib.escape(cta_label)} →</a>'
        '<p style="margin:18px 0 0;font-size:12px;color:#64748b;">Need help? Reply to support@winlens.online · WinLens Studio</p>'
        '</div></div></div>'
    )


def run_expiry_reminder_sweep() -> dict:
    """Send one-time 5-day reminder emails for expiring events & paid plans without holding DB connections."""
    if not os.getenv("RESEND_API_KEY", "").strip() and not os.getenv("BREVO_API_KEY", "").strip():
        return {"skipped": "no_email_key"}
    events_sent = 0
    plans_sent = 0
    event_rows = []
    plan_rows = []

    conn = get_db_connection()
    try:
        cursor = conn.cursor()
        cursor.execute(
            """
            SELECT e.id, e.name, s.name, s.email, COALESCE(s.plan_type, 'free'),
                   GREATEST(1, CEIL(EXTRACT(EPOCH FROM (
                       (e.created_at + INTERVAL '14 days')
                       - CURRENT_TIMESTAMP
                   )) / 86400.0))::int AS days_left
            FROM events e
            JOIN studios s ON s.id = e.studio_id
            WHERE COALESCE(s.plan_type, 'free') = 'free'
              AND COALESCE(e.expiry_warned_5d, FALSE) = FALSE
              AND e.created_at IS NOT NULL
              AND (e.created_at + INTERVAL '14 days') > CURRENT_TIMESTAMP
              AND (e.created_at + INTERVAL '14 days') <= CURRENT_TIMESTAMP + INTERVAL '5 days'
            LIMIT 50
            """
        )
        event_rows = cursor.fetchall()
        cursor.execute(
            """
            SELECT id, name, email, plan_type,
                   GREATEST(1, CEIL(EXTRACT(EPOCH FROM (plan_expiry - CURRENT_TIMESTAMP)) / 86400.0))::int AS days_left
            FROM studios
            WHERE plan_type IN ('event_149', 'pro', 'pro_yearly', 'plus_monthly', 'plus_yearly')
              AND plan_expiry IS NOT NULL
              AND COALESCE(plan_warned_5d, FALSE) = FALSE
              AND plan_expiry > CURRENT_TIMESTAMP
              AND plan_expiry <= CURRENT_TIMESTAMP + INTERVAL '5 days'
            LIMIT 50
            """
        )
        plan_rows = cursor.fetchall()
    except Exception as e:
        conn.rollback()
        logger.warning(f"Expiry reminder sweep fetch error: {e}")
    finally:
        conn.close()

    def _mark_warned(sql_stmt: str, rec_id: str):
        wc = get_db_connection()
        try:
            wcur = wc.cursor()
            wcur.execute(sql_stmt, (rec_id,))
            wc.commit()
        finally:
            wc.close()

    for eid, ename, sname, semail, splan, days_left in event_rows:
        if not semail:
            continue
        subject = f"Action needed: '{ename}' photos expire in {days_left} day{'s' if days_left != 1 else ''}"
        body = (
            f"Your event gallery '{ename}' on WinLens Studio will expire in {days_left} day{'s' if days_left != 1 else ''}. "
            "Please download your photos or upgrade your plan to keep the gallery and QR link active without interruption."
        )
        html_body = _build_reminder_html(sname, f"Event expiring in {days_left} days", body, "Open Event & Upgrade")
        if not _try_reserve_daily_email("expiry_reminder", DAILY_EXPIRY_REMINDER_CAP):
            break
        if _send_winlens_email(semail, subject, html_body, body):
            try:
                _mark_warned("UPDATE events SET expiry_warned_5d = TRUE WHERE id = %s", eid)
            except Exception as mk_e:
                logger.warning(f"Expiry reminder mark event warned error: {mk_e}")
            events_sent += 1
        else:
            _refund_daily_email("expiry_reminder")

    for sid, sname, semail, ptype, days_left in plan_rows:
        if not semail:
            continue
        subject = f"Reminder: Your WinLens Studio plan expires in {days_left} day{'s' if days_left != 1 else ''}"
        body = (
            f"Your WinLens Studio ({ptype}) plan is expiring in {days_left} day{'s' if days_left != 1 else ''}. "
            "Renew from your dashboard to keep your galleries live, avoid photo expiry, and preserve your Pro QR branding."
        )
        html_body = _build_reminder_html(sname, f"Your plan expires in {days_left} days", body, "Renew Plan Now")
        if not _try_reserve_daily_email("expiry_reminder", DAILY_EXPIRY_REMINDER_CAP):
            break
        if _send_winlens_email(semail, subject, html_body, body):
            try:
                _mark_warned("UPDATE studios SET plan_warned_5d = TRUE WHERE id = %s", sid)
            except Exception as mk_e:
                logger.warning(f"Expiry reminder mark plan warned error: {mk_e}")
            plans_sent += 1
        else:
            _refund_daily_email("expiry_reminder")

    return {"events_sent": events_sent, "plans_sent": plans_sent}


def _expiry_reminder_loop():
    time.sleep(60)
    while True:
        try:
            res = run_expiry_reminder_sweep()
            if res.get("events_sent") or res.get("plans_sent"):
                logger.info(f"Expiry reminder sweep sent: {res}")
        except Exception as e:
            logger.warning(f"Expiry reminder loop error: {e}")
        time.sleep(EXPIRY_REMINDER_INTERVAL_SECONDS)


def _start_expiry_reminder_worker():
    global _expiry_worker_started
    if _expiry_worker_started:
        return
    _expiry_worker_started = True
    t = threading.Thread(target=_expiry_reminder_loop, daemon=True, name="expiry-reminder")
    t.start()


_start_expiry_reminder_worker()


# ==========================================
# ADMIN: REFERRALS TRACKER & PER-STUDIO PROFIT
# ==========================================
@app.get("/api/admin/referrals", dependencies=[Depends(verify_admin_key)])
def admin_get_referrals():
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            """
            SELECT s.id, s.name, s.email, COALESCE(s.plan_type, 'free'),
                   COALESCE(s.referral_rewarded, FALSE),
                   s.referred_by,
                   r.name AS referrer_name,
                   r.referral_code AS referrer_code,
                   TO_CHAR(s.created_at AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD HH24:MI')
            FROM studios s
            LEFT JOIN studios r ON r.id = s.referred_by
            WHERE s.referred_by IS NOT NULL AND s.referred_by != ''
            ORDER BY s.created_at DESC NULLS LAST
            """
        )
        rows = cursor.fetchall()
        referrals = []
        rewarded = 0
        for r in rows:
            is_rew = bool(r[4])
            if is_rew:
                rewarded += 1
            referrals.append({
                "new_studio_id": r[0],
                "new_studio_name": r[1],
                "new_studio_email": r[2],
                "plan_type": r[3],
                "referral_rewarded": is_rew,
                "referrer_id": r[5],
                "referrer_name": r[6] or "Unknown Studio",
                "referrer_code": r[7] or "—",
                "registered_at": r[8] or "—",
            })
        total = len(referrals)
        pending = max(0, total - rewarded)
        conv = round((rewarded / total * 100.0), 1) if total > 0 else 0.0
        bonus_photos = rewarded * 800  # +300 referrer + +500 new subscriber
        est_bonus_cost = rewarded * 85  # ~₹32 + ~₹53 AWS Rekognition est.
        return {
            "status": "success",
            "summary": {
                "total_referrals": total,
                "rewarded_count": rewarded,
                "pending_count": pending,
                "conversion_pct": conv,
                "bonus_photos_granted": bonus_photos,
                "est_bonus_cost_inr": est_bonus_cost,
            },
            "referrals": referrals,
        }
    finally:
        conn.close()


@app.get("/api/admin/studio-profit", dependencies=[Depends(verify_admin_key)])
def admin_get_studio_profit():
    """Unit-economics breakdown per studio based on real paid Razorpay orders & lifetime photo usage."""
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            """
            SELECT s.id, s.name, s.email, COALESCE(s.plan_type, 'free'),
                   COALESCE(s.photos_uploaded, 0),
                   GREATEST(COALESCE(s.lifetime_photos_uploaded, 0), COALESCE(s.photos_uploaded, 0)),
                   COALESCE(s.bonus_photo_credits, 0),
                   COALESCE(s.referral_rewarded, FALSE),
                   COALESCE(s.referral_count, 0),
                   COALESCE(pay.paid_paise, 0),
                   COALESCE(pay.order_count, 0)
            FROM studios s
            LEFT JOIN (
                SELECT studio_id, SUM(amount) AS paid_paise, COUNT(*) AS order_count
                FROM payment_orders
                WHERE status = 'paid'
                GROUP BY studio_id
            ) pay ON pay.studio_id = s.id
            ORDER BY COALESCE(pay.paid_paise, 0) DESC, GREATEST(COALESCE(s.lifetime_photos_uploaded, 0), COALESCE(s.photos_uploaded, 0)) DESC
            """
        )
        rows = cursor.fetchall()
        studios = []
        total_paid = 0.0
        total_cost = 0.0
        for r in rows:
            sid, sname, semail, plan, photos, life_photos, bonus_credits, ref_rew, ref_cnt, paid_paise, order_cnt = r
            paid_inr = round(float(paid_paise or 0) / 100.0, 2)
            ai_cost = round(float(life_photos) * 0.15, 2)
            pg_cost = round(paid_inr * 0.0236, 2) if paid_inr > 0 else 0.0
            ref_cost = 85.0 if ref_rew else 0.0
            est_cost = round(ai_cost + pg_cost + ref_cost, 2)
            net_profit = round(paid_inr - est_cost, 2)
            margin_pct = round((net_profit / paid_inr * 100.0), 1) if paid_inr > 0 else None

            total_paid += paid_inr
            total_cost += est_cost
            studios.append({
                "studio_id": sid,
                "studio_name": sname,
                "email": semail,
                "plan_type": plan,
                "paid_inr": round(paid_inr, 2),
                "order_count": int(order_cnt or 0),
                "photos_uploaded": int(photos or 0),
                "lifetime_photos_uploaded": int(life_photos or 0),
                "bonus_photo_credits": int(bonus_credits or 0),
                "referral_rewarded": bool(ref_rew),
                "referral_count": int(ref_cnt or 0),
                "ai_cost_inr": ai_cost,
                "pg_cost_inr": pg_cost,
                "ref_cost_inr": ref_cost,
                "est_cost_inr": est_cost,
                "net_profit_inr": net_profit,
                "margin_pct": margin_pct,
            })
        total_paid = round(total_paid, 2)
        total_cost = round(total_cost, 2)
        total_profit = round(total_paid - total_cost, 2)
        overall_margin = round((total_profit / total_paid * 100.0), 1) if total_paid > 0 else 0.0
        return {
            "status": "success",
            "assumptions": {
                "ai_per_photo_inr": 0.15,
                "razorpay_fee_pct": 2.36,
                "referral_bonus_inr": 85,
            },
            "summary": {
                "total_paid_inr": total_paid,
                "total_est_cost_inr": total_cost,
                "total_net_profit_inr": total_profit,
                "overall_margin_pct": overall_margin,
            },
            "studios": studios,
        }
    finally:
        conn.close()

@app.post("/api/studio/feedback")
def submit_studio_feedback(
    rating: int = Form(...),
    message: str = Form(default=""),
    auth: dict = Depends(require_studio),
):
    studio_id = auth["sub"]
    rate_limiter.check("studio_feedback", studio_id, limit=5, window_seconds=3600)
    if rating < 1 or rating > 5:
        raise HTTPException(status_code=400, detail="Rating must be between 1 and 5 stars.")
    clean_msg = (message or "").strip()[:1000]
    conn = get_db_connection()
    cur = conn.cursor()
    try:
        cur.execute("SELECT name, email FROM studios WHERE id = %s", (studio_id,))
        row = cur.fetchone()
        sname = row[0] if row else "Studio"
        semail = row[1] if row else ""
        cur.execute(
            "INSERT INTO studio_feedback (studio_id, studio_name, studio_email, rating, message) VALUES (%s, %s, %s, %s, %s)",
            (studio_id, sname, semail, int(rating), clean_msg),
        )
        conn.commit()
        return {"status": "success", "message": "Thank you for your feedback!"}
    finally:
        conn.close()


@app.get("/api/admin/feedback", dependencies=[Depends(verify_admin_key)])
def admin_get_feedback():
    conn = get_db_connection()
    cur = conn.cursor()
    try:
        cur.execute(
            """
            SELECT id, studio_name, studio_email, rating, COALESCE(message, ''),
                   TO_CHAR(created_at AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD HH24:MI')
            FROM studio_feedback
            ORDER BY created_at DESC
            LIMIT 100
            """
        )
        rows = cur.fetchall()
        items = [
            {
                "id": r[0],
                "studio_name": r[1] or "Studio",
                "studio_email": r[2] or "",
                "rating": int(r[3] or 0),
                "message": r[4] or "",
                "created_at": r[5] or "",
            }
            for r in rows
        ]
        total = len(items)
        avg = round(sum(i["rating"] for i in items) / total, 1) if total > 0 else 0.0
        return {"status": "success", "summary": {"total_count": total, "avg_rating": avg}, "feedback": items}
    finally:
        conn.close()
