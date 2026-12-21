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
from collections import defaultdict
from typing import Optional
from urllib.parse import urlparse

import bcrypt
import jwt
import requests as http_requests
from cryptography.fernet import Fernet
from PIL import Image
from fastapi import FastAPI, File, UploadFile, Form, HTTPException, Depends, Header, Request
from fastapi.middleware.cors import CORSMiddleware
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

app = FastAPI(title="WinLens Backend")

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

# ==========================================
# WINLENS BUSINESS LOGIC & SECURITY CONFIG
# ==========================================
FREE_PHOTO_LIMIT = 150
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
    return payload


def require_client_or_studio(payload: dict = Depends(decode_token)) -> dict:
    if payload.get("role") not in ("client", "studio"):
        raise HTTPException(status_code=403, detail="Access denied")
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
            self._pool.putconn(self._conn)
    def __del__(self):
        try:
            self.close()
        except Exception:
            pass

def get_db_connection():
    global _db_pool
    if not DATABASE_URL:
        raise Exception("DATABASE_URL is not set!")
    if _db_pool is None:
        _db_pool = ThreadedConnectionPool(minconn=1, maxconn=15, dsn=DATABASE_URL)
    conn = _db_pool.getconn()
    try:
        cur = conn.cursor()
        cur.execute("SELECT 1")
        cur.close()
    except Exception:
        _db_pool.putconn(conn, close=True)
        conn = _db_pool.getconn()
    return PooledConn(_db_pool, conn)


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
    conn.commit()

    for stmt in [
        "ALTER TABLE studios ADD COLUMN plan_type TEXT DEFAULT 'free'",
        "ALTER TABLE studios ADD COLUMN photos_uploaded INTEGER DEFAULT 0",
        "ALTER TABLE studios ADD COLUMN created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP",
        "ALTER TABLE studios ADD COLUMN plan_expiry TIMESTAMP",
        "ALTER TABLE events ADD COLUMN collection_id TEXT",
        "ALTER TABLE photo_faces ADD COLUMN face_id TEXT",
        "ALTER TABLE photo_faces ADD COLUMN photo_hash TEXT",
        "ALTER TABLE event_photos ADD COLUMN created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP",
    ]:
        try:
            cursor.execute(stmt)
            conn.commit()
        except Exception:
            conn.rollback()

    for idx_stmt in [
        "CREATE INDEX IF NOT EXISTS idx_event_photos_hash ON event_photos(event_id, photo_hash)",
        "CREATE INDEX IF NOT EXISTS idx_photo_favorites_event ON photo_favorites(event_id)",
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

    conn.close()


init_db()


def check_and_sync_plan(cursor, conn, studio_id: str) -> str:
    """Checks if a Pro plan has expired and downgrades it to free automatically."""
    cursor.execute("SELECT plan_type, plan_expiry FROM studios WHERE id = %s", (studio_id,))
    row = cursor.fetchone()
    if not row:
        return "free"
    plan_type, plan_expiry = row[0] or "free", row[1]
    if plan_type == "pro" and plan_expiry is not None:
        cursor.execute("SELECT CURRENT_TIMESTAMP > %s", (plan_expiry,))
        expired = cursor.fetchone()[0]
        if expired:
            cursor.execute(
                "UPDATE studios SET plan_type = 'free', plan_expiry = NULL WHERE id = %s",
                (studio_id,)
            )
            conn.commit()
            return "free"
    return plan_type


def compute_photo_hash(file_bytes: bytes) -> str:
    return hashlib.sha256(file_bytes).hexdigest()


def compress_image(file_bytes: bytes, max_bytes: int = 4500000) -> bytes:
    if len(file_bytes) <= max_bytes:
        return file_bytes
    try:
        img = Image.open(io.BytesIO(file_bytes))
        img = img.convert("RGB")
        img.thumbnail((1920, 1920), Image.LANCZOS)
        quality = 85
        while quality >= 20:
            output = io.BytesIO()
            img.save(output, format="JPEG", quality=quality)
            compressed = output.getvalue()
            if len(compressed) <= max_bytes:
                return compressed
            quality -= 10
        img.thumbnail((800, 800), Image.LANCZOS)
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


def rekognition_index_faces_from_url(collection_id: str, image_url: str) -> list:
    try:
        img_data = http_requests.get(image_url, timeout=15, allow_redirects=False).content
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
        print(f"Index faces error: {e}")
        return []


def rekognition_search_faces_by_image(collection_id: str, selfie_bytes: bytes) -> list:
    selfie_bytes = compress_image(selfie_bytes)
    try:
        response = rekognition_client.search_faces_by_image(
            CollectionId=collection_id,
            Image={"Bytes": selfie_bytes},
            FaceMatchThreshold=80,
            MaxFaces=250,
        )
        matches = response.get("FaceMatches", [])
        return [m["Face"]["FaceId"] for m in matches]
    except ClientError as e:
        error_code = e.response["Error"]["Code"]
        if error_code == "InvalidParameterException":
            return []
        print(f"Search faces error: {e}")
        raise HTTPException(status_code=500, detail=f"Face search failed: {e}")


def rekognition_delete_collection(collection_id: str):
    try:
        rekognition_client.delete_collection(CollectionId=collection_id)
    except ClientError as e:
        print(f"Collection delete warning: {e}")


# ==========================================
# STUDIO AUTH & PROFILE ROUTES
# ==========================================
@app.post("/api/studio/register")
def register_studio(
    request: Request,
    name: str = Form(...),
    email: str = Form(...),
    password: str = Form(...),
    cloud_name: str = Form(default=""),
    api_key: str = Form(default=""),
    api_secret: str = Form(default=""),
    developer_code: str = Form(default="")
):
    rate_limiter.check("register", get_client_ip(request), limit=5, window_seconds=300)
    clean_name = name.strip()
    if not clean_name or len(clean_name) > 100:
        raise HTTPException(status_code=400, detail="Studio name must be between 1 and 100 characters.")
    if len(password) < 6:
        raise HTTPException(status_code=400, detail="Password must be at least 6 characters.")
    cloud_name = cloud_name.strip()
    api_key = api_key.strip()
    api_secret = api_secret.strip()
    email = email.strip().lower()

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

    plan = "pro" if (DEVELOPER_CODE and developer_code == DEVELOPER_CODE) else "free"
    hashed_pw = hash_password(password)
    encrypted_secret = encrypt_api_secret(api_secret) if has_cloudinary else ""
    conn = get_db_connection()
    cursor = conn.cursor()
    studio_id = f"studio_{uuid.uuid4().hex[:8]}"
    try:
        cursor.execute(
            "INSERT INTO studios (id, name, email, password, cloud_name, api_key, api_secret, plan_type, photos_uploaded) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, 0)",
            (studio_id, clean_name, email, hashed_pw, cloud_name, api_key, encrypted_secret, plan)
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
            "free_limit": FREE_PHOTO_LIMIT,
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
        "SELECT id, name, password, plan_type, photos_uploaded, TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD'), cloud_name, api_key, api_secret FROM studios WHERE LOWER(email)=%s",
        (email,)
    )
    studio = cursor.fetchone()
    if not studio:
        conn.close()
        raise HTTPException(status_code=401, detail="Invalid credentials")

    studio_id, studio_name, stored_pw, _, photos_uploaded, expiry_str, c_name, a_key, a_secret = studio
    is_valid, needs_rehash = verify_password(password, stored_pw)
    if not is_valid:
        conn.close()
        raise HTTPException(status_code=401, detail="Invalid credentials")

    if needs_rehash:
        cursor.execute("UPDATE studios SET password = %s WHERE id = %s", (hash_password(password), studio_id))
        conn.commit()

    active_plan = check_and_sync_plan(cursor, conn, studio_id)
    conn.close()

    token = create_access_token(studio_id, "studio", {"name": studio_name})
    return {
        "status": "success",
        "access_token": token,
        "studio_id": studio_id,
        "studio_name": studio_name,
        "plan_type": active_plan,
        "photos_uploaded": photos_uploaded or 0,
        "free_limit": FREE_PHOTO_LIMIT,
        "plan_expiry": expiry_str if active_plan == "pro" else None,
        "cloudinary_connected": bool(c_name and a_key and a_secret),
    }


@app.post("/api/studio/google-auth")
def studio_google_auth(request: Request, credential: str = Form(...)):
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
    except Exception:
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
            "SELECT id, name, plan_type, photos_uploaded, TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD'), cloud_name, api_key, api_secret FROM studios WHERE LOWER(email)=%s",
            (email,)
        )
        studio = cursor.fetchone()
        is_new = False
        if studio:
            studio_id, studio_name, _, photos_uploaded, expiry_str, c_name, a_key, a_secret = studio
            active_plan = check_and_sync_plan(cursor, conn, studio_id)
            cloudinary_connected = bool(c_name and a_key and a_secret)
        else:
            is_new = True
            studio_id = f"studio_{uuid.uuid4().hex[:8]}"
            studio_name = google_name
            random_pw = hash_password(uuid.uuid4().hex + uuid.uuid4().hex)
            cursor.execute(
                "INSERT INTO studios (id, name, email, password, cloud_name, api_key, api_secret, plan_type, photos_uploaded) VALUES (%s, %s, %s, %s, '', '', '', 'free', 0)",
                (studio_id, studio_name, email, random_pw)
            )
            conn.commit()
            active_plan = "free"
            photos_uploaded = 0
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
            "free_limit": FREE_PHOTO_LIMIT,
            "plan_expiry": expiry_str if active_plan == "pro" else None,
            "cloudinary_connected": cloudinary_connected,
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
    except Exception:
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


@app.get("/api/studio/cloudinary-usage")
def get_cloudinary_usage(auth: dict = Depends(require_studio)):
    studio_id = auth["sub"]
    now = time.monotonic()
    with _cloud_usage_lock:
        cached = _cloud_usage_cache.get(studio_id)
        if cached and cached[0] > now:
            return cached[1]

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
        logger.warning(f"Cloudinary usage fetch failed for {studio_id}: {e}")
        return {"status": "unavailable"}


@app.get("/api/studio/me")
def get_studio_me(auth: dict = Depends(require_studio)):
    studio_id = auth["sub"]
    conn = get_db_connection()
    cursor = conn.cursor()
    active_plan = check_and_sync_plan(cursor, conn, studio_id)
    cursor.execute(
        "SELECT name, photos_uploaded, TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD'), cloud_name, api_key, api_secret FROM studios WHERE id = %s",
        (studio_id,)
    )
    row = cursor.fetchone()
    conn.close()
    if not row:
        raise HTTPException(status_code=404, detail="Studio not found")
    return {
        "status": "success",
        "studio_id": studio_id,
        "studio_name": row[0],
        "plan_type": active_plan,
        "photos_uploaded": row[1] or 0,
        "free_limit": FREE_PHOTO_LIMIT,
        "plan_expiry": row[2] if active_plan == "pro" else None,
        "cloudinary_connected": bool(row[3] and row[4] and row[5]),
    }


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


@app.post("/api/studio/change-password")
def change_studio_password(
    current_password: str = Form(...),
    new_password: str = Form(...),
    auth: dict = Depends(require_studio)
):
    studio_id = auth["sub"]
    if len(new_password) < 6:
        raise HTTPException(status_code=400, detail="New password must be at least 6 characters.")
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("SELECT password FROM studios WHERE id = %s", (studio_id,))
    row = cursor.fetchone()
    if not row:
        conn.close()
        raise HTTPException(status_code=404, detail="Studio not found")
    is_valid, _ = verify_password(current_password, row[0])
    if not is_valid:
        conn.close()
        raise HTTPException(status_code=401, detail="Current password is incorrect.")
    cursor.execute("UPDATE studios SET password = %s WHERE id = %s", (hash_password(new_password), studio_id))
    conn.commit()
    conn.close()
    return {"status": "success", "message": "Password updated successfully."}


# ==========================================
# STUDIO EVENTS & UPLOAD ROUTES
# ==========================================
@app.get("/api/studio/events/{studio_id}")
def get_studio_events(studio_id: str, auth: dict = Depends(require_studio)):
    if auth["sub"] != studio_id:
        raise HTTPException(status_code=403, detail="Unauthorized studio access")
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        """
        SELECT e.id, e.name, e.client_email,
               (SELECT COUNT(*) FROM event_photos ep WHERE ep.event_id = e.id) AS photo_count,
               (SELECT COUNT(*) FROM photo_favorites pf WHERE pf.event_id = e.id) AS fav_count
        FROM events e WHERE e.studio_id=%s
        ORDER BY e.id DESC
        """,
        (studio_id,)
    )
    events = cursor.fetchall()
    conn.close()
    return {
        "status": "success",
        "events": [
            {
                "id": e[0],
                "name": e[1],
                "client_email": e[2],
                "photo_count": e[3] or 0,
                "fav_count": e[4] or 0,
            }
            for e in events
        ]
    }


@app.post("/api/studio/create-event")
def create_event(
    studio_id: str = Form(...),
    event_name: str = Form(...),
    client_email: str = Form(...),
    client_password: str = Form(...),
    auth: dict = Depends(require_studio)
):
    if auth["sub"] != studio_id:
        raise HTTPException(status_code=403, detail="Unauthorized studio access")
    event_id = f"event_{uuid.uuid4().hex[:16]}"
    cloudinary_prefix = f"todostudio_events/{event_id}"
    hashed_client_pw = hash_password(client_password)
    collection_id = rekognition_create_collection(event_id)

    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            "INSERT INTO events (id, studio_id, name, client_email, client_password, cloudinary_prefix, collection_id) VALUES (%s, %s, %s, %s, %s, %s, %s)",
            (event_id, studio_id, event_name.strip(), client_email.strip().lower(), hashed_client_pw, cloudinary_prefix, collection_id)
        )
        conn.commit()
        return {"status": "success", "event_id": event_id}
    except IntegrityError:
        conn.rollback()
        raise HTTPException(status_code=400, detail="Client email already used")
    finally:
        conn.close()


@app.post("/api/studio/rename-event")
def rename_event(
    event_id: str = Form(...),
    event_name: str = Form(...),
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
    cursor.execute("UPDATE events SET name = %s WHERE id = %s", (event_name.strip(), event_id))
    conn.commit()
    conn.close()
    return {"status": "success", "event_name": event_name.strip()}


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
            SELECT e.cloudinary_prefix, s.cloud_name, s.api_key, s.api_secret, s.id, s.photos_uploaded
            FROM events e JOIN studios s ON e.studio_id = s.id
            WHERE e.id = %s
        ''', (event_id,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Event not found")
        prefix, c_name, a_key, a_secret, studio_id, photos_uploaded = row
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
        if active_plan == "free" and (photos_uploaded or 0) >= FREE_PHOTO_LIMIT:
            raise HTTPException(status_code=403, detail="FREE_LIMIT_REACHED")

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
        expected_prefix = f"/{cloud_name}/image/upload/"
        if not parsed.path.startswith(expected_prefix):
            return False
        if f"/{prefix}/" not in parsed.path:
            return False
        return True
    except Exception:
        return False


@app.post("/api/studio/register-photo")
def register_uploaded_photo(
    event_id: str = Form(...),
    photo_url: str = Form(...),
    photo_hash: str = Form(...),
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

        # SSRF protection: ensure URL strictly belongs to this studio's Cloudinary & event folder
        if not is_valid_event_cloudinary_url(photo_url, cloud_name, prefix):
            raise HTTPException(status_code=400, detail="Invalid Cloudinary photo URL for this event")

        # Sync plan expiry BEFORE any INSERT so conn.commit() inside check_and_sync_plan never commits an uncounted photo
        active_plan = check_and_sync_plan(cursor, conn, studio_id)

        # Atomic duplicate check BEFORE incrementing counter or indexing faces
        cursor.execute(
            """
            INSERT INTO event_photos (id, event_id, photo_url, photo_hash)
            VALUES (%s, %s, %s, %s)
            ON CONFLICT (event_id, photo_hash) DO NOTHING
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
        if active_plan == "free":
            cursor.execute(
                """
                UPDATE studios
                SET photos_uploaded = photos_uploaded + 1
                WHERE id = %s AND photos_uploaded < %s
                RETURNING photos_uploaded
                """,
                (studio_id, FREE_PHOTO_LIMIT)
            )
            if not cursor.fetchone():
                conn.rollback()
                raise HTTPException(status_code=403, detail="FREE_LIMIT_REACHED")
        else:
            cursor.execute(
                "UPDATE studios SET photos_uploaded = photos_uploaded + 1 WHERE id = %s",
                (studio_id,)
            )

        conn.commit()
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
        logger.exception("Database error")
        raise HTTPException(status_code=500, detail="Database error occurred. Please try again.")
    finally:
        conn.close()

    faces_count = 0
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
        a_secret = decrypt_api_secret(a_secret)
        if studio_id != auth["sub"]:
            raise HTTPException(status_code=403, detail="Unauthorized")

        current_plan = check_and_sync_plan(cursor, conn, studio_id)

        file_bytes = file.file.read(15 * 1024 * 1024 + 1)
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

        if current_plan == "free":
            cursor.execute(
                """
                UPDATE studios
                SET photos_uploaded = photos_uploaded + 1
                WHERE id = %s AND photos_uploaded < %s
                RETURNING photos_uploaded
                """,
                (studio_id, FREE_PHOTO_LIMIT)
            )
            updated = cursor.fetchone()
            if not updated:
                conn.commit()
                raise HTTPException(status_code=403, detail="FREE_LIMIT_REACHED")
        else:
            cursor.execute(
                "UPDATE studios SET photos_uploaded = photos_uploaded + 1 WHERE id = %s",
                (studio_id,)
            )

        conn.commit()
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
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
            cur2.execute("UPDATE studios SET photos_uploaded = GREATEST(photos_uploaded - 1, 0) WHERE id = %s", (studio_id,))
            conn2.commit()
            conn2.close()
        except Exception:
            pass
        logger.exception("Cloudinary upload failed")
        raise HTTPException(status_code=500, detail="Photo upload failed. Please try again.")

    try:
        conn4 = get_db_connection()
        cur4 = conn4.cursor()
        cur4.execute("SELECT id FROM event_photos WHERE event_id=%s AND photo_hash=%s", (event_id, photo_hash))
        if not cur4.fetchone():
            cur4.execute(
                "INSERT INTO event_photos (id, event_id, photo_url, photo_hash) VALUES (%s, %s, %s, %s)",
                (uuid.uuid4().hex, event_id, photo_url, photo_hash)
            )
        conn4.commit()
        conn4.close()
    except Exception as e:
        print(f"event_photos insert warning: {e}")

    faces_count = 0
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
        a_secret = decrypt_api_secret(a_secret)
        if studio_id != auth["sub"]:
            raise HTTPException(status_code=403, detail="Unauthorized")

        if not is_valid_event_cloudinary_url(photo_url, c_name, prefix):
            raise HTTPException(status_code=400, detail="Invalid photo URL for this event")
        start_index = photo_url.find(prefix)

        public_id = photo_url[start_index:].rsplit('.', 1)[0]

        cloudinary.uploader.destroy(public_id, cloud_name=c_name, api_key=a_key, api_secret=a_secret)

        cursor.execute("SELECT collection_id FROM events WHERE id=%s", (event_id,))
        ev_col = cursor.fetchone()
        cursor.execute("SELECT face_id FROM photo_faces WHERE event_id=%s AND photo_url=%s AND face_id IS NOT NULL", (event_id, photo_url))
        face_ids_to_del = [r[0] for r in cursor.fetchall()]
        if ev_col and ev_col[0] and face_ids_to_del:
            try:
                rekognition_client.delete_faces(CollectionId=ev_col[0], FaceIds=face_ids_to_del[:4096])
            except Exception as re_err:
                print(f"Rekognition delete_faces warning: {re_err}")

        cursor.execute("DELETE FROM photo_faces WHERE event_id=%s AND photo_url=%s", (event_id, photo_url))
        cursor.execute("DELETE FROM photo_favorites WHERE event_id=%s AND photo_url=%s", (event_id, photo_url))
        cursor.execute("DELETE FROM event_photos WHERE event_id=%s AND photo_url=%s", (event_id, photo_url))
        if cursor.rowcount > 0:
            cursor.execute("UPDATE studios SET photos_uploaded = GREATEST(photos_uploaded - 1, 0) WHERE id = %s", (studio_id,))

        conn.commit()
        return {"status": "success", "message": "Photo deleted successfully"}
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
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
        a_secret = decrypt_api_secret(a_secret)
        if studio_id != auth["sub"]:
            raise HTTPException(status_code=403, detail="Unauthorized")

        cursor.execute("SELECT COUNT(*) FROM event_photos WHERE event_id=%s", (event_id,))
        photo_count_row = cursor.fetchone()
        photos_in_event = photo_count_row[0] if photo_count_row else 0

        if collection_id:
            rekognition_delete_collection(collection_id)

        try:
            cloudinary.api.delete_resources_by_prefix(prefix, cloud_name=c_name, api_key=a_key, api_secret=a_secret)
        except Exception as e:
            print(f"Cloudinary cleanup warning for event {event_id}: {e}")

        if photos_in_event > 0:
            cursor.execute(
                "UPDATE studios SET photos_uploaded = GREATEST(photos_uploaded - %s, 0) WHERE id = %s",
                (photos_in_event, studio_id)
            )

        cursor.execute("DELETE FROM photo_favorites WHERE event_id=%s", (event_id,))
        cursor.execute("DELETE FROM photo_faces WHERE event_id=%s", (event_id,))
        cursor.execute("DELETE FROM event_photos WHERE event_id=%s", (event_id,))
        cursor.execute("DELETE FROM events WHERE id=%s", (event_id,))
        conn.commit()
        return {"status": "success", "message": "Event deleted successfully"}
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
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
    clean_plan = "yearly" if plan_type == "yearly" else "monthly"
    amount = 499900 if clean_plan == "yearly" else 69900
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
        logger.exception("Razorpay order creation failed")
        raise HTTPException(status_code=500, detail="Payment initialization failed. Please try again.")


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
        interval = "1 year" if db_plan_duration == "yearly" else "1 month"
        cursor.execute(
            f"UPDATE studios SET plan_type = 'pro', plan_expiry = GREATEST(COALESCE(plan_expiry, CURRENT_TIMESTAMP), CURRENT_TIMESTAMP) + INTERVAL '{interval}' WHERE id = %s",
            (studio_id,)
        )
        conn.commit()
        return db_plan_duration
    except HTTPException:
        conn.rollback()
        raise
    except Exception as e:
        conn.rollback()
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
    except Exception:
        raise HTTPException(status_code=400, detail="Invalid payment signature")

    redeemed_plan = _redeem_paid_order(razorpay_order_id, studio_id, razorpay_payment_id)
    return {"status": "success", "message": f"Upgraded to Pro ({redeemed_plan})!"}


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
        payments = razorpay_client.order.payments(order_id)
        captured = next((p for p in payments.get("items", []) if p.get("status") == "captured"), None)
        if captured:
            _redeem_paid_order(order_id, studio_id, captured.get("id", "captured"))
            return {"status": "success", "message": "Payment confirmed"}
        return {"status": "pending", "message": "Payment not yet captured"}
    except HTTPException:
        raise
    except Exception as e:
        logger.exception("Payment status check failed")
        raise HTTPException(status_code=500, detail="Payment status check failed. Please try again.")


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
            SELECT e.studio_id, e.name, e.cloudinary_prefix, s.cloud_name, s.api_key, s.api_secret, s.plan_type
            FROM events e JOIN studios s ON e.studio_id = s.id WHERE e.id = %s
        ''', (event_id,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Event not found")

        studio_id, event_name, prefix, c_name, a_key, a_secret, plan_type = row
        a_secret = decrypt_api_secret(a_secret)
        if auth["role"] == "client" and auth["sub"] != event_id:
            raise HTTPException(status_code=403, detail="Unauthorized event access")
        if auth["role"] == "studio" and auth["sub"] != studio_id:
            raise HTTPException(status_code=403, detail="Unauthorized studio access")

        cursor.execute("SELECT photo_url FROM event_photos WHERE event_id = %s ORDER BY created_at DESC NULLS LAST", (event_id,))
        photos = [r[0] for r in cursor.fetchall()]

        if not photos:  # legacy fallback
            if plan_type in ('pro', 'developer'):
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
                "INSERT INTO photo_favorites (id, event_id, photo_url) VALUES (%s, %s, %s)",
                (uuid.uuid4().hex, event_id, photo_url)
            )
            conn.commit()
            return {"status": "success", "is_favorite": True}
    finally:
        conn.close()


@app.get("/api/guest/event-info/{event_id}")
def get_guest_event_info(event_id: str):
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        "SELECT e.name, s.name FROM events e JOIN studios s ON e.studio_id = s.id WHERE e.id = %s",
        (event_id,)
    )
    row = cursor.fetchone()
    conn.close()
    if not row:
        raise HTTPException(status_code=404, detail="Event not found")
    return {"status": "success", "event_name": row[0], "studio_name": row[1]}


@app.post("/api/guest/search")
def guest_search(event_id: str = Form(...), selfie: UploadFile = File(...)):
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("SELECT collection_id FROM events WHERE id=%s", (event_id,))
    row = cursor.fetchone()
    conn.close()
    if not row or not row[0]:
        raise HTTPException(status_code=404, detail="Event or Collection not found")
    collection_id = row[0]

    selfie_bytes = selfie.file.read(10 * 1024 * 1024 + 1)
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
        download_url = url.replace("/upload/", "/upload/fl_attachment/")
        photos.append({"preview": url, "download": download_url})

    return {"status": "success", "photos": photos}


# ==========================================
# ADMIN API ROUTES
# ==========================================
def verify_admin_key(request: Request, x_admin_key: str = Header(default="")):
    rate_limiter.check("admin", get_client_ip(request), limit=30, window_seconds=60)
    if not ADMIN_SECRET_KEY or not hmac.compare_digest(
        x_admin_key.encode("utf-8"), ADMIN_SECRET_KEY.encode("utf-8")
    ):
        raise HTTPException(status_code=401, detail="Invalid Admin Key")


@app.get("/api/admin/studios", dependencies=[Depends(verify_admin_key)])
def admin_get_studios():
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("""
        SELECT 
            id, name, email, plan_type, photos_uploaded, cloud_name, 
            TO_CHAR(created_at AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD HH12:MI AM'),
            TO_CHAR(plan_expiry AT TIME ZONE 'UTC' AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD') 
        FROM studios ORDER BY id DESC
    """)
    studios = cursor.fetchall()
    conn.close()

    result = []
    for s in studios:
        result.append({
            "id": s[0],
            "name": s[1],
            "email": s[2],
            "plan": s[3] or "free",
            "photos": s[4] or 0,
            "cloud_name": s[5] or "No Cloud",
            "created_at": s[6] or "N/A",
            "plan_expiry": s[7] or ("Lifetime" if s[3] == "pro" else "N/A")
        })
    return {"status": "success", "studios": result}


@app.post("/api/admin/update-plan", dependencies=[Depends(verify_admin_key)])
def admin_update_plan(email: str = Form(...), plan_type: str = Form(...)):
    plan_type = plan_type.strip().lower()
    email = email.strip().lower()
    if plan_type not in ("free", "pro", "developer"):
        raise HTTPException(status_code=400, detail="plan_type must be free, pro or developer")
    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        if plan_type == 'free':
            cursor.execute("UPDATE studios SET plan_type = %s, plan_expiry = NULL WHERE email = %s", (plan_type, email))
        else:
            cursor.execute("UPDATE studios SET plan_type = %s, plan_expiry = CURRENT_TIMESTAMP + INTERVAL '1 month' WHERE email = %s", (plan_type, email))
        conn.commit()
        return {"status": "success"}
    except Exception as e:
        conn.rollback()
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
        cursor.execute("SELECT id FROM studios WHERE email = %s", (email,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Studio not found")
        studio_id = row[0]

        cursor.execute("SELECT id, collection_id FROM events WHERE studio_id = %s", (studio_id,))
        events = cursor.fetchall()

        for ev in events:
            ev_id, coll_id = ev[0], ev[1]
            cursor.execute("DELETE FROM photo_favorites WHERE event_id = %s", (ev_id,))
            cursor.execute("DELETE FROM photo_faces WHERE event_id = %s", (ev_id,))
            cursor.execute("DELETE FROM event_photos WHERE event_id = %s", (ev_id,))
            if coll_id:
                rekognition_delete_collection(coll_id)

        cursor.execute("DELETE FROM events WHERE studio_id = %s", (studio_id,))
        cursor.execute("DELETE FROM studios WHERE id = %s", (studio_id,))
        conn.commit()
        return {"status": "success", "message": "Studio and all related data deleted"}
    except Exception as e:
        conn.rollback()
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
        cursor.execute("SELECT id FROM studios WHERE email = %s", (email,))
        row = cursor.fetchone()
        if not row:
            raise HTTPException(status_code=404, detail="Studio not found")
        studio_id = row[0]

        cursor.execute(
            """
            SELECT COUNT(DISTINCT url) FROM (
                SELECT photo_url AS url FROM event_photos ep JOIN events e ON ep.event_id = e.id WHERE e.studio_id = %s
                UNION
                SELECT photo_url AS url FROM photo_faces pf JOIN events e ON pf.event_id = e.id WHERE e.studio_id = %s
            ) AS combined_photos
            """,
            (studio_id, studio_id)
        )
        actual_count = cursor.fetchone()[0]
        cursor.execute("UPDATE studios SET photos_uploaded = %s WHERE id = %s", (actual_count, studio_id))
        conn.commit()
        return {"status": "success", "new_count": actual_count}
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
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
            SET photos_uploaded = COALESCE((
                SELECT COUNT(DISTINCT url) FROM (
                    SELECT photo_url AS url FROM event_photos ep JOIN events e ON ep.event_id = e.id WHERE e.studio_id = s.id
                    UNION
                    SELECT photo_url AS url FROM photo_faces pf JOIN events e ON pf.event_id = e.id WHERE e.studio_id = s.id
                ) AS combined
            ), 0)
            """
        )
        affected = cursor.rowcount
        conn.commit()
        return {"status": "success", "studios_updated": affected}
    except Exception as e:
        conn.rollback()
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
            ORDER BY e.id DESC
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
