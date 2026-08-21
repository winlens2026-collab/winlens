import os
import uuid
import io
import time
import hashlib
from PIL import Image
from fastapi import FastAPI, File, UploadFile, Form, HTTPException
from fastapi.middleware.cors import CORSMiddleware
import cloudinary
import cloudinary.api
import cloudinary.uploader
import psycopg2
from psycopg2 import IntegrityError
import razorpay
import boto3
from botocore.exceptions import ClientError

app = FastAPI(title="WinLens Backend")

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_methods=["*"],
    allow_headers=["*"],
)

# ==========================================
# WINLENS BUSINESS LOGIC CONFIG
# ==========================================
FREE_PHOTO_LIMIT = 150
# ==========================================

DATABASE_URL = os.environ.get("DATABASE_URL", "")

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
# ------------------------------

# --- RAZORPAY SETUP ---
RAZORPAY_KEY_ID = os.environ.get("RAZORPAY_KEY_ID", "")
RAZORPAY_KEY_SECRET = os.environ.get("RAZORPAY_KEY_SECRET", "")
razorpay_client = razorpay.Client(auth=(RAZORPAY_KEY_ID, RAZORPAY_KEY_SECRET))
# ----------------------


def get_db_connection():
    if not DATABASE_URL:
        raise Exception("DATABASE_URL is not set!")
    return psycopg2.connect(DATABASE_URL)


def init_db():
    if not DATABASE_URL:
        print("Waiting for DATABASE_URL...")
        return
    conn = get_db_connection()
    cursor = conn.cursor()

    # FIX: Added plan_expiry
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
    conn.commit()

    for stmt in [
        "ALTER TABLE studios ADD COLUMN plan_type TEXT DEFAULT 'free'",
        "ALTER TABLE studios ADD COLUMN photos_uploaded INTEGER DEFAULT 0",
        "ALTER TABLE studios ADD COLUMN created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP",
        "ALTER TABLE studios ADD COLUMN plan_expiry TIMESTAMP",
        "ALTER TABLE events ADD COLUMN collection_id TEXT",
        "ALTER TABLE photo_faces ADD COLUMN face_id TEXT",
        "ALTER TABLE photo_faces ADD COLUMN photo_hash TEXT",
        """CREATE TABLE IF NOT EXISTS event_photos (
            id TEXT PRIMARY KEY,
            event_id TEXT,
            photo_url TEXT,
            photo_hash TEXT,
            UNIQUE(event_id, photo_hash)
        )""",
    ]:
        try:
            cursor.execute(stmt)
            conn.commit()
        except Exception:
            conn.rollback()

    try:
        cursor.execute("CREATE INDEX IF NOT EXISTS idx_event_photos_hash ON event_photos(event_id, photo_hash)")
        conn.commit()
    except Exception:
        conn.rollback()

    conn.close()


init_db()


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
    for attempt in range(3):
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
    import requests as req
    try:
        img_data = req.get(image_url, timeout=15).content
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
            MaxFaces=250,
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
# STUDIO API ROUTES
# ==========================================
DEVELOPER_CODE = os.environ.get("DEVELOPER_CODE", "")


@app.post("/api/studio/register")
async def register_studio(
    name: str = Form(...), email: str = Form(...), password: str = Form(...),
    cloud_name: str = Form(...), api_key: str = Form(...), api_secret: str = Form(...),
    developer_code: str = Form(default="")
):
    # முன்னாடி, பின்னாடி இருக்கிற Space-ஐ ஆட்டோமேட்டிக்கா அழிச்சிடும்!
    cloud_name = cloud_name.strip()
    api_key = api_key.strip()
    api_secret = api_secret.strip()

    # Cloudinary credentials validate பண்றோம்
    try:
        cloudinary.config(
            cloud_name=cloud_name,
            api_key=api_key,
            api_secret=api_secret
        )
        cloudinary.api.ping()
    except Exception:
        raise HTTPException(
            status_code=400,
            detail="Invalid Cloudinary credentials. Please check your Cloud Name, API Key and API Secret."
        )

    plan = "pro" if developer_code == DEVELOPER_CODE else "free"
    conn = get_db_connection()
    cursor = conn.cursor()
    studio_id = f"studio_{uuid.uuid4().hex[:8]}"
    try:
        cursor.execute(
            "INSERT INTO studios (id, name, email, password, cloud_name, api_key, api_secret, plan_type, photos_uploaded) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, 0)",
            (studio_id, name, email, password, cloud_name, api_key, api_secret, plan)
        )
        conn.commit()
        return {"status": "success", "studio_id": studio_id}
    except IntegrityError:
        raise HTTPException(status_code=400, detail="Email already exists")
    finally:
        conn.close()


@app.post("/api/studio/login")
async def studio_login(email: str = Form(...), password: str = Form(...)):
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("SELECT id, name, plan_type FROM studios WHERE email=%s AND password=%s", (email, password))
    studio = cursor.fetchone()
    conn.close()
    if not studio:
        raise HTTPException(status_code=401, detail="Invalid credentials")
    return {"status": "success", "studio_id": studio[0], "studio_name": studio[1], "plan_type": studio[2]}


@app.get("/api/studio/events/{studio_id}")
async def get_studio_events(studio_id: str):
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("SELECT id, name, client_email FROM events WHERE studio_id=%s", (studio_id,))
    events = cursor.fetchall()
    conn.close()
    return {
        "status": "success",
        "events": [{"id": e[0], "name": e[1], "client_email": e[2]} for e in events]
    }


@app.post("/api/studio/create-event")
async def create_event(
    studio_id: str = Form(...), event_name: str = Form(...),
    client_email: str = Form(...), client_password: str = Form(...)
):
    event_id = f"event_{uuid.uuid4().hex[:8]}"
    cloudinary_prefix = f"todostudio_events/{event_id}"
    collection_id = rekognition_create_collection(event_id)

    conn = get_db_connection()
    cursor = conn.cursor()
    try:
        cursor.execute(
            "INSERT INTO events (id, studio_id, name, client_email, client_password, cloudinary_prefix, collection_id) VALUES (%s, %s, %s, %s, %s, %s, %s)",
            (event_id, studio_id, event_name, client_email, client_password, cloudinary_prefix, collection_id)
        )
        conn.commit()
        return {"status": "success", "event_id": event_id}
    except IntegrityError:
        raise HTTPException(status_code=400, detail="Client email already used")
    finally:
        conn.close()


@app.post("/api/studio/upload-photo")
async def upload_photo(event_id: str = Form(...), file: UploadFile = File(...)):
    conn = get_db_connection()
    cursor = conn.cursor()

    try:
        cursor.execute('''
            SELECT e.cloudinary_prefix, e.collection_id,
                   s.cloud_name, s.api_key, s.api_secret,
                   s.id, s.plan_type
            FROM events e JOIN studios s ON e.studio_id = s.id
            WHERE e.id = %s
        ''', (event_id,))
        row = cursor.fetchone()

        if not row:
            raise HTTPException(status_code=404, detail="Event not found")

        prefix, collection_id, c_name, a_key, a_secret, studio_id, plan_type = row
        current_plan = plan_type or "free"

        file_bytes = await file.read()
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
        raise HTTPException(status_code=500, detail=f"DB error: {e}")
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
        raise HTTPException(status_code=500, detail=f"Cloudinary upload failed: {e}")

    # FIX: Safe Insert without ON CONFLICT to avoid DB constraint crashes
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
async def delete_single_photo(event_id: str = Form(...), photo_url: str = Form(...)):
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

        start_index = photo_url.find(prefix)
        if start_index == -1:
            raise HTTPException(status_code=400, detail="Invalid photo URL for this event")

        public_id = photo_url[start_index:].rsplit('.', 1)[0]

        cloudinary.config(cloud_name=c_name, api_key=a_key, api_secret=a_secret)
        cloudinary.uploader.destroy(public_id)

        cursor.execute("DELETE FROM photo_faces WHERE photo_url=%s", (photo_url,))
        cursor.execute("DELETE FROM event_photos WHERE photo_url=%s", (photo_url,))
        cursor.execute("UPDATE studios SET photos_uploaded = GREATEST(photos_uploaded - 1, 0) WHERE id = %s", (studio_id,))

        conn.commit()
        return {"status": "success", "message": "Photo deleted successfully"}

    except Exception as e:
        conn.rollback()
        raise HTTPException(status_code=500, detail=f"Delete failed: {str(e)}")
    finally:
        conn.close()


@app.delete("/api/studio/events/{event_id}")
async def delete_event(event_id: str):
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

        cursor.execute(
            "SELECT COUNT(*) FROM event_photos WHERE event_id=%s",
            (event_id,)
        )
        photo_count_row = cursor.fetchone()
        photos_in_event = photo_count_row[0] if photo_count_row else 0

        if collection_id:
            rekognition_delete_collection(collection_id)

        try:
            cloudinary.config(cloud_name=c_name, api_key=a_key, api_secret=a_secret)
            cloudinary.api.delete_resources_by_prefix(prefix)
        except Exception as e:
            print(f"Cloudinary cleanup warning for event {event_id}: {e}")

        if photos_in_event > 0:
            cursor.execute(
                "UPDATE studios SET photos_uploaded = GREATEST(photos_uploaded - %s, 0) WHERE id = %s",
                (photos_in_event, studio_id)
            )

        cursor.execute("DELETE FROM photo_faces WHERE event_id=%s", (event_id,))
        cursor.execute("DELETE FROM event_photos WHERE event_id=%s", (event_id,))
        cursor.execute("DELETE FROM events WHERE id=%s", (event_id,))
        conn.commit()
        return {"status": "success", "message": "Event deleted successfully"}
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
        raise HTTPException(status_code=500, detail=str(e))
    finally:
        conn.close()


# --- RAZORPAY PAYMENT ROUTES ---
@app.post("/api/studio/create-order")
async def create_payment_order(plan_type: str = Form(default="monthly")):
    if plan_type == "yearly":
        amount = 499900  # <--- 'if' kku ulla 4 space thalli irukkanum
    else:
        amount = 69900

    order_data = {
        "amount": amount,
        "currency": "INR",
        "receipt": f"rcpt_{uuid.uuid4().hex[:8]}",
        "payment_capture": 1
    }
    try:
        payment_order = razorpay_client.order.create(data=order_data)
        return {"status": "success", "order_id": payment_order["id"], "amount": amount}
    except Exception as e:
        raise HTTPException(status_code=500, detail=f"Razorpay Error: {str(e)}")


@app.post("/api/studio/verify-payment")
async def verify_payment(
    razorpay_order_id: str = Form(...),
    razorpay_payment_id: str = Form(...),
    razorpay_signature: str = Form(...),
    studio_id: str = Form(...),
    plan_duration: str = Form(default="monthly") # FIX: Plan Duration Logic
):
    try:
        razorpay_client.utility.verify_payment_signature({
            'razorpay_order_id': razorpay_order_id,
            'razorpay_payment_id': razorpay_payment_id,
            'razorpay_signature': razorpay_signature
        })
    except Exception:
        raise HTTPException(status_code=400, detail="Invalid payment signature")

    conn = get_db_connection()
    cursor = conn.cursor()
    
    # FIX: Calculate expiry
    interval = "1 year" if plan_duration == "yearly" else "1 month"
    
    cursor.execute(
        f"UPDATE studios SET plan_type = 'pro', plan_expiry = CURRENT_TIMESTAMP + INTERVAL '{interval}' WHERE id = %s", 
        (studio_id,)
    )
    conn.commit()
    conn.close()

    return {"status": "success", "message": f"Upgraded to Pro ({plan_duration})!"}


@app.post("/api/studio/check-payment-status")
async def check_payment_status(
    order_id: str = Form(...),
    studio_id: str = Form(...)
):
    try:
        payments = razorpay_client.order.payments(order_id)
        paid = any(p.get("status") == "captured" for p in payments.get("items", []))

        if paid:
            conn = get_db_connection()
            cursor = conn.cursor()
            cursor.execute("SELECT plan_type FROM studios WHERE id = %s", (studio_id,))
            row = cursor.fetchone()

            if row and row[0] != "pro":
                cursor.execute(
                    "UPDATE studios SET plan_type = 'pro', plan_expiry = CURRENT_TIMESTAMP + INTERVAL '1 month' WHERE id = %s",
                    (studio_id,)
                )
                conn.commit()
            conn.close()

            return {"status": "success", "message": "Payment confirmed"}
        else:
            return {"status": "pending", "message": "Payment not yet captured"}

    except Exception as e:
        raise HTTPException(status_code=500, detail=f"Status check failed: {str(e)}")


# ==========================================
# CLIENT & GUEST API ROUTES
# ==========================================
@app.post("/api/client/login")
async def client_login(email: str = Form(...), password: str = Form(...)):
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute(
        "SELECT id, name FROM events WHERE client_email=%s AND client_password=%s",
        (email, password)
    )
    event = cursor.fetchone()
    conn.close()
    if not event:
        raise HTTPException(status_code=401, detail="Invalid credentials")
    return {"status": "success", "event_id": event[0], "event_name": event[1]}


@app.get("/api/client/all-photos/{event_id}")
async def get_all_photos(event_id: str):
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute('''
        SELECT e.cloudinary_prefix, s.cloud_name, s.api_key, s.api_secret, s.plan_type
        FROM events e JOIN studios s ON e.studio_id = s.id WHERE e.id = %s
    ''', (event_id,))
    row = cursor.fetchone()
    conn.close()

    if not row:
        raise HTTPException(status_code=404, detail="Event not found")

    prefix, c_name, a_key, a_secret, plan_type = row
    cloudinary.config(cloud_name=c_name, api_key=a_key, api_secret=a_secret)

    photos = []

    if plan_type in ('pro', 'developer'):
        next_cursor = None
        for _ in range(3):
            resources = cloudinary.api.resources(
                type="upload",
                prefix=prefix,
                max_results=500,
                next_cursor=next_cursor
            )
            photos.extend([r["secure_url"] for r in resources.get("resources", [])])
            next_cursor = resources.get("next_cursor")
            if not next_cursor:
                break
    else:
        resources = cloudinary.api.resources(
            type="upload",
            prefix=prefix,
            max_results=FREE_PHOTO_LIMIT
        )
        photos = [r["secure_url"] for r in resources.get("resources", [])]

    return {"status": "success", "photos": photos}


@app.post("/api/guest/search")
async def guest_search(event_id: str = Form(...), selfie: UploadFile = File(...)):
    conn = get_db_connection()
    cursor = conn.cursor()
    cursor.execute("SELECT collection_id FROM events WHERE id=%s", (event_id,))
    row = cursor.fetchone()
    conn.close()
    if not row or not row[0]:
        raise HTTPException(status_code=404, detail="Event or Collection not found")
    collection_id = row[0]

    selfie_bytes = await selfie.read()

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
ADMIN_SECRET_KEY = os.environ.get("ADMIN_KEY", "winlens_admin_777")


@app.get("/api/admin/studios")
async def admin_get_studios(admin_key: str):
    if admin_key != ADMIN_SECRET_KEY:
        raise HTTPException(status_code=401, detail="Invalid Admin Key")

    conn = get_db_connection()
    cursor = conn.cursor()
    # FIX: Expiry Date in API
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


@app.post("/api/admin/update-plan")
async def admin_update_plan(email: str = Form(...), plan_type: str = Form(...), admin_key: str = Form(...)):
    if admin_key != ADMIN_SECRET_KEY:
        raise HTTPException(status_code=401, detail="Invalid Admin Key")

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
        raise HTTPException(status_code=500, detail=str(e))
    finally:
        conn.close()


@app.post("/api/admin/delete-studio")
async def admin_delete_studio(email: str = Form(...), admin_key: str = Form(...)):
    if admin_key != ADMIN_SECRET_KEY:
        raise HTTPException(status_code=401, detail="Invalid Admin Key")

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
        raise HTTPException(status_code=500, detail=str(e))
    finally:
        conn.close()


# --- FIX: SYNC PHOTO COUNT (COMBINED LOGIC) ---
@app.post("/api/admin/sync-photo-count")
async def admin_sync_photo_count(email: str = Form(...), admin_key: str = Form(...)):
    if admin_key != ADMIN_SECRET_KEY:
        raise HTTPException(status_code=401, detail="Invalid Admin Key")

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

        cursor.execute(
            "UPDATE studios SET photos_uploaded = %s WHERE id = %s",
            (actual_count, studio_id)
        )
        conn.commit()
        return {"status": "success", "new_count": actual_count}
    except HTTPException:
        raise
    except Exception as e:
        conn.rollback()
        raise HTTPException(status_code=500, detail=str(e))
    finally:
        conn.close()


# --- FIX: SYNC ALL STUDIOS AT ONCE (COMBINED LOGIC) ---
@app.post("/api/admin/sync-all-photo-counts")
async def admin_sync_all_photo_counts(admin_key: str = Form(...)):
    if admin_key != ADMIN_SECRET_KEY:
        raise HTTPException(status_code=401, detail="Invalid Admin Key")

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
        raise HTTPException(status_code=500, detail=str(e))
    finally:
        conn.close()