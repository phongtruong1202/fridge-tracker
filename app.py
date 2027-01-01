#!/usr/bin/env python3
"""Fridge inventory tracker for Raspberry Pi Zero 2 W.

Stdlib only -- no pip installs needed. Run:  python3 app.py
Then open http://<pi-ip>:8080 on your phone (same Wi-Fi).
Data lives in fridge.db next to this file (SQLite).
Local network only: do NOT port-forward this to the internet.
Remote access: use Tailscale (private VPN), never a router port-forward.
API clients (e.g. Apple Shortcuts) send Authorization: Bearer <API_TOKEN>,
where API_TOKEN comes from FRIDGE_API_TOKEN or api_token.txt (separate from
the login password, so it can be revoked on its own).
Auth: set FRIDGE_PASSWORD env var, or put the password in password.txt
next to this file (chmod 600). Without a password, auth is OFF and anyone
on the LAN can use the app -- set one before enabling remote access.
"""
import base64
import calendar
import gzip
import shutil
import struct
import subprocess
import threading
import unicodedata
import urllib.request
import wave
import zlib
import hashlib
import io
import hmac
import json
import math
import re
import os
import time
import sqlite3
from datetime import date, datetime, timedelta, timezone
from zoneinfo import ZoneInfo
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

HERE = os.path.dirname(os.path.abspath(__file__))
APP_VERSION = "5.39"
APP_UPDATED = "2027-01-01 14:30 PST"
DB = os.path.join(HERE, "fridge.db")
PORT = int(os.environ.get("FRIDGE_PORT", "8080"))
BIND = os.environ.get("FRIDGE_BIND", "0.0.0.0")
COOKIE_DAYS = 30
MAX_BODY = 32768  # 32 KB; plenty for batch receipt uploads, safe for Pi RAM
MAX_VOICE_BYTES = 1_000_000  # 1 MB cap (~31s of 16 kHz mono 16-bit WAV)
MAX_BATCH = 100
MAX_QTY = 100000
_login_attempts = {}  # ip -> [timestamps of failed logins]
_login_lock = threading.Lock()
_ocr_sem = threading.Semaphore(1)  # one tesseract/zbar at a time (Pi RAM)
_ai_sem = threading.Semaphore(2)  # bound concurrent Gemini calls
_thumb_sem = threading.Semaphore(1)  # one Pillow thumbnail decode at a time (Pi RAM)
_voice_sem = threading.Semaphore(1)  # one Vosk recognizer at a time (Pi RAM)
_vosk_lock = threading.Lock()
_vosk_model_obj = None
_scan_attempts = {}
_scan_lock = threading.Lock()
_ai_attempts = {}
_ai_lock = threading.Lock()
_db_ready = False
_db_lock = threading.Lock()


def _password():
    pw = os.environ.get("FRIDGE_PASSWORD", "").strip()
    if pw:
        return pw
    try:
        with open(os.path.join(HERE, "password.txt")) as f:
            return f.read().strip()
    except OSError:
        return ""


PASSWORD = _password()


def _api_token():
    tok = os.environ.get("FRIDGE_API_TOKEN", "").strip()
    if tok:
        return tok
    try:
        with open(os.path.join(HERE, "api_token.txt")) as f:
            return f.read().strip()
    except OSError:
        return ""


API_TOKEN = _api_token()


def _valid_bearer(header):
    if not API_TOKEN or not header:
        return False
    scheme, _, token = header.strip().partition(" ")
    return scheme.lower() == "bearer" and bool(token) and \
        hmac.compare_digest(token.strip().encode(), API_TOKEN.encode())


LOCATIONS = ("Freezer", "Fridge", "Crisper", "Door")


def _parse_item(d):
    """Validate and normalize a single item dict; returns tuple or None."""
    if not isinstance(d, dict):
        return None
    name = str(d.get("name", "")).strip()
    if not name:
        return None
    try:
        qty = float(d.get("qty", 1))
        if not math.isfinite(qty) or qty < 0 or qty > MAX_QTY:
            qty = 1.0
    except (TypeError, ValueError):
        qty = 1.0
    unit = str(d.get("unit") or "").strip()[:20]
    raw_loc = str(d.get("location") or "Fridge").strip()[:20]
    location = raw_loc if raw_loc in LOCATIONS else "Fridge"
    expiry = str(d.get("expiry") or "").strip()[:10]
    try:
        datetime.strptime(expiry, "%Y-%m-%d")
    except ValueError:
        expiry = ""
    kind = str(d.get("kind") or "raw").lower()
    if kind not in ("raw", "cooked"):
        kind = "raw"
    if kind == "cooked" and not expiry:
        expiry = (_today() + timedelta(days=3)).isoformat()
    return (name[:100], qty, unit, location, expiry, _today().isoformat(), kind)


_SPOKEN_NUMS = {
    "a": 1, "an": 1, "one": 1, "two": 2, "three": 3, "four": 4, "five": 5,
    "six": 6, "seven": 7, "eight": 8, "nine": 9, "ten": 10, "eleven": 11,
    "twelve": 12, "thirteen": 13, "fourteen": 14, "fifteen": 15,
    "sixteen": 16, "seventeen": 17, "eighteen": 18, "nineteen": 19,
    "twenty": 20, "half": 0.5, "quarter": 0.25,
}
_SPOKEN_UNITS = {
    "pcs": "Pcs", "pc": "Pcs", "piece": "Pcs", "pieces": "Pcs",
    "pack": "pack", "packs": "pack", "pkg": "pack", "pkgs": "pack",
    "package": "pack", "packages": "pack", "pkt": "pack",
    "bag": "bag", "bags": "bag", "box": "box", "boxes": "box",
    "bottle": "bottle", "bottles": "bottle", "can": "can", "cans": "can",
    "jar": "jar", "jars": "jar", "carton": "carton", "cartons": "carton",
    "tray": "tray", "trays": "tray", "tub": "tub", "tubs": "tub",
    "loaf": "loaf", "loaves": "loaf", "bunch": "bunch", "bunches": "bunch",
    "dozen": "dozen", "doz": "dozen",
    "lb": "lb", "lbs": "lb", "pound": "lb", "pounds": "lb",
    "oz": "oz", "ounce": "oz", "ounces": "oz",
    "kg": "kg", "kgs": "kg", "kilo": "kg", "kilos": "kg",
    "kilogram": "kg", "kilograms": "kg",
    "g": "g", "gram": "g", "grams": "g",
    "ml": "ml", "milliliter": "ml", "milliliters": "ml",
    "l": "L", "liter": "L", "liters": "L", "litre": "L", "litres": "L",
    "gal": "gallon", "gallon": "gallon", "gallons": "gallon",
}
_SPOKEN_MONTHS = {
    "jan": 1, "january": 1, "feb": 2, "february": 2, "mar": 3, "march": 3,
    "apr": 4, "april": 4, "may": 5, "jun": 6, "june": 6, "jul": 7, "july": 7,
    "aug": 8, "august": 8, "sep": 9, "sept": 9, "september": 9,
    "oct": 10, "october": 10, "nov": 11, "november": 11,
    "dec": 12, "december": 12,
}
_SPOKEN_WEEKDAYS = {
    "mon": 0, "monday": 0, "tue": 1, "tues": 1, "tuesday": 1,
    "wed": 2, "wednesday": 2, "thu": 3, "thur": 3, "thurs": 3, "thursday": 3,
    "fri": 4, "friday": 4, "sat": 5, "saturday": 5, "sun": 6, "sunday": 6,
}
_SPOKEN_LOCS = [
    ("fridge door", "Door"), ("refrigerator door", "Door"), ("door bin", "Door"), ("door", "Door"),
    ("deep freeze", "Freezer"), ("freezer", "Freezer"),
    ("crisper drawer", "Crisper"), ("produce drawer", "Crisper"),
    ("veggie drawer", "Crisper"), ("vegetable drawer", "Crisper"), ("crisper", "Crisper"),
    ("refrigerator", "Fridge"), ("fridge", "Fridge"), ("cooler", "Fridge"),
    ("main shelf", "Fridge"), ("top shelf", "Fridge"),
]
_EXP_PREFIX = (
    r"(?:(?:expires?|expiring|expiry|best\s+before|best\s+by|good\s+(?:until|til|thru|through|for)|"
    r"use\s+(?:by|within)|exp\.?|by|on)\s+)"
)
_NUM_ALT = r"(?:\d+(?:\.\d+)?|" + "|".join(sorted(_SPOKEN_NUMS.keys(), key=len, reverse=True)) + r")"
_UNIT_ALT = "|".join(sorted(_SPOKEN_UNITS.keys(), key=len, reverse=True))
_MONTH_ALT = "|".join(sorted(_SPOKEN_MONTHS.keys(), key=len, reverse=True))
_WD_ALT = "|".join(sorted(_SPOKEN_WEEKDAYS.keys(), key=len, reverse=True))
_LOC_ALT = "|".join(re.escape(k) for k, _ in _SPOKEN_LOCS)
_LOC_LOOKUP = dict(_SPOKEN_LOCS)


def _add_months(base, months):
    total = (base.month - 1) + months
    year = base.year + total // 12
    month = (total % 12) + 1
    day = min(base.day, calendar.monthrange(year, month)[1])
    return date(year, month, day)


def _parse_num_token(tok):
    low = tok.lower()
    if low in _SPOKEN_NUMS:
        return _SPOKEN_NUMS[low]
    try:
        v = float(low)
        if not math.isfinite(v) or v <= 0 or v > MAX_QTY:
            return None
        return int(v) if v.is_integer() else v
    except ValueError:
        return None


def _safe_month_day(today, month, day, year=None):
    y = year if year is not None else today.year
    try:
        d = date(y, month, day)
    except ValueError:
        if month == 2 and day == 29 and year is None:
            for offset in range(1, 5):
                try:
                    return date(today.year + offset, 2, 29)
                except ValueError:
                    continue
        return None
    if year is None and d < today:
        try:
            d = date(today.year + 1, month, day)
        except ValueError:
            return None
    return d


def _strip_span(s, m):
    return s[:m.start()] + " " + s[m.end():]


def parse_spoken_item(text, today=None):
    """Pure stdlib natural-language parser for spoken/typed grocery item drafts.

    Never writes to SQLite. Preserves Unicode/Vietnamese characters cleanly.
    """
    raw = unicodedata.normalize("NFC", str(text or "")).strip()
    ref_today = today if isinstance(today, date) else _today()
    work = raw
    expiry = ""

    # 1) Extract expiry date FIRST so date numbers never collide with qty.
    m = re.search(rf"(?i)(?:{_EXP_PREFIX})?\b(20\d{{2}})-(\d{{1,2}})-(\d{{1,2}})\b", work)
    if m:
        try:
            expiry = date(int(m.group(1)), int(m.group(2)), int(m.group(3))).isoformat()
            work = _strip_span(work, m)
        except ValueError:
            pass

    if not expiry:
        m = re.search(
            rf"(?i)(?:{_EXP_PREFIX})?\b(?:in|within|for)\s+({_NUM_ALT})\s+(day|days|week|weeks|month|months)\b",
            work)
        if m:
            n = _parse_num_token(m.group(1))
            if n is not None:
                unit_t = m.group(2).lower()
                if unit_t.startswith("day"):
                    expiry = (ref_today + timedelta(days=round(n))).isoformat()
                elif unit_t.startswith("week"):
                    expiry = (ref_today + timedelta(days=round(n * 7))).isoformat()
                else:
                    expiry = _add_months(ref_today, max(1, round(n))).isoformat()
                work = _strip_span(work, m)

    if not expiry:
        m = re.search(rf"(?i)(?:{_EXP_PREFIX})?\b(today|tomorrow)\b", work)
        if m:
            offset = 1 if m.group(1).lower() == "tomorrow" else 0
            expiry = (ref_today + timedelta(days=offset)).isoformat()
            work = _strip_span(work, m)

    if not expiry:
        m = re.search(
            rf"(?i)(?:({_EXP_PREFIX})|(this|next)\s+)(?:(this|next)\s+)?\b({_WD_ALT})\b",
            work)
        if m:
            qual = (m.group(2) or m.group(3) or "").lower()
            wd = _SPOKEN_WEEKDAYS[m.group(4).lower()]
            delta = (wd - ref_today.weekday()) % 7
            if qual == "next":
                days = delta + 7 if delta > 0 else 7
            elif qual == "this":
                days = delta
            else:
                days = delta or 7
            expiry = (ref_today + timedelta(days=days)).isoformat()
            work = _strip_span(work, m)

    if not expiry:
        m = re.search(
            rf"(?i)(?:{_EXP_PREFIX})?\b({_MONTH_ALT})\.?\s+(\d{{1,2}})(?:st|nd|rd|th)?(?:,?\s*(20\d{{2}}))?\b",
            work)
        if m:
            mon = _SPOKEN_MONTHS[m.group(1).lower()]
            day = int(m.group(2))
            yr = int(m.group(3)) if m.group(3) else None
            d_obj = _safe_month_day(ref_today, mon, day, yr)
            if d_obj:
                expiry = d_obj.isoformat()
                work = _strip_span(work, m)

    if not expiry:
        # Numeric M/D requires an explicit expiry prefix so "80/20 ground beef" is never misparsed.
        m = re.search(
            rf"(?i){_EXP_PREFIX}(\d{{1,2}})/(\d{{1,2}})(?:/(20\d{{2}}|\d{{2}}))?\b",
            work)
        if m:
            mon, day = int(m.group(1)), int(m.group(2))
            yr = None
            if m.group(3):
                yr = int(m.group(3))
                if yr < 100:
                    yr += 2000
            d_obj = _safe_month_day(ref_today, mon, day, yr)
            if d_obj:
                expiry = d_obj.isoformat()
                work = _strip_span(work, m)

    # 2) Extract location (strip prepositional phrases; preserve standalone "frozen" in name).
    location = ""
    m = re.search(
        rf"(?i)(?:(?<![\w])(?:in|into|to|on|inside|for)\s+(?:the\s+)?({_LOC_ALT})(?![\w]))",
        work)
    if m:
        location = _LOC_LOOKUP[m.group(1).lower()]
        work = _strip_span(work, m)
    else:
        m = re.search(r"(?i)(?<![\w])frozen(?![\w])", work)
        if m:
            location = "Freezer"

    # 3) Strip leading action filler words.
    work = re.sub(
        r"(?i)^\s*(?:(?:please|add|put|save|store|log|track|got|bought)\s+)+",
        "", work)

    # 4) Extract quantity + unit.
    qty = 1
    unit = ""
    m = re.search(
        rf"(?i)(?<![\w])(?:(half|quarter)\s+(?:a|an)\s+|(?:a|an)\s+(half|quarter)\s+)({_UNIT_ALT})(?![\w])(?:\s+of\b)?",
        work)
    if m:
        word = (m.group(1) or m.group(2)).lower()
        qty = _SPOKEN_NUMS[word]
        unit = _SPOKEN_UNITS[m.group(3).lower()]
        work = _strip_span(work, m)
    else:
        m = re.search(
            rf"(?i)(?<![\w/%])({_NUM_ALT})(?![/%])\s*(?:x\s*)?({_UNIT_ALT})(?![\w])(?:\s+of\b)?",
            work)
        if m:
            n = _parse_num_token(m.group(1))
            if n is not None:
                qty = n
                unit = _SPOKEN_UNITS[m.group(2).lower()]
                work = _strip_span(work, m)
        else:
            m = re.search(
                rf"(?i)(?<![\w/%])({_NUM_ALT})(?![/%])\s*x(?![\w])",
                work)
            if m:
                n = _parse_num_token(m.group(1))
                if n is not None:
                    qty = n
                    work = _strip_span(work, m)
            else:
                # Leading bare quantity like "3 apples", "two avocados", "a banana".
                m = re.search(rf"(?i)^\s*({_NUM_ALT})(?![/%])(?:\s+of)?(?=\s+[\w])", work)
                if m:
                    n = _parse_num_token(m.group(1))
                    if n is not None:
                        qty = n
                        work = work[m.end():]

    # 5) Clean remaining item name while preserving Unicode/Vietnamese diacritics.
    name = re.sub(r"\s+", " ", work).strip(" ,.-;:")
    name = re.sub(r"(?i)^(?:(?:of|the|in|into|to|on|for|at)\s+)+", "", name)
    name = re.sub(r"(?i)(?:\s+(?:of|the|in|into|to|on|for|at|and))+$", "", name)
    name = re.sub(r"\s+", " ", name).strip(" ,.-;:")[:100]
    if isinstance(qty, float) and qty.is_integer():
        qty = int(qty)

    return {
        "name": name,
        "qty": qty,
        "unit": unit,
        "location": location,
        "expiry": expiry,
        "raw_text": raw,
    }


def _find_vosk_model_dir():
    candidates = [
        os.environ.get("FRIDGE_VOSK_MODEL", "").strip(),
        os.path.join(HERE, "vosk-model"),
        os.path.join(HERE, "vosk-model-small-en-us-0.15"),
    ]
    for path in candidates:
        if path and os.path.isdir(path):
            return path
    return ""


def _vosk_model():
    """Lazily load and reuse a single shared Vosk Model instance (zero duplicate RAM)."""
    global _vosk_model_obj
    if _vosk_model_obj is not None:
        return _vosk_model_obj
    with _vosk_lock:
        if _vosk_model_obj is not None:
            return _vosk_model_obj
        try:
            import vosk
        except ImportError:
            raise RuntimeError("vosk_unavailable")
        model_dir = _find_vosk_model_dir()
        if not model_dir:
            raise RuntimeError("vosk_unavailable")
        try:
            vosk.SetLogLevel(-1)
        except Exception:
            pass
        _vosk_model_obj = vosk.Model(model_dir)
        return _vosk_model_obj


def _transcribe_wav(raw_bytes):
    """Validate a 16-bit mono PCM WAV and transcribe with the shared Vosk model."""
    if not raw_bytes or len(raw_bytes) < 44 or len(raw_bytes) > MAX_VOICE_BYTES:
        raise ValueError("invalid audio size")
    try:
        wf = wave.open(io.BytesIO(raw_bytes), "rb")
    except (wave.Error, EOFError, struct.error):
        raise ValueError("invalid WAV audio")
    with wf:
        if wf.getnchannels() != 1 or wf.getsampwidth() != 2:
            raise ValueError("mono 16-bit PCM WAV required")
        rate = wf.getframerate()
        if not (8000 <= rate <= 48000) or wf.getnframes() <= 0:
            raise ValueError("invalid WAV sample rate or length")
        model = _vosk_model()
        import vosk
        with _voice_sem:
            rec = vosk.KaldiRecognizer(model, rate)
            while True:
                chunk = wf.readframes(4096)
                if not chunk:
                    break
                rec.AcceptWaveform(chunk)
            res = json.loads(rec.FinalResult() or "{}")
    return str(res.get("text") or "").strip()


def _token(exp):
    return hmac.new(PASSWORD.encode(), str(exp).encode(), hashlib.sha256).hexdigest()


def _valid_cookie(header):
    if not PASSWORD:
        return False
    for part in (header or "").split(";"):
        name, _, value = part.strip().partition("=")
        if name == "fridge_auth":
            exp, _, tok = value.partition(".")
            if exp.isdigit() and int(exp) > time.time():
                return hmac.compare_digest(tok.encode(errors="ignore"), _token(int(exp)).encode())
    return False


class _ClosingConnection(sqlite3.Connection):
    """with conn: commits/rolls back AND closes the handle."""
    def __exit__(self, exc_type, exc_value, traceback):
        try:
            return super().__exit__(exc_type, exc_value, traceback)
        finally:
            self.close()


def db():
    global _db_ready
    if not _db_ready:
        with _db_lock:
            if not _db_ready:
                _init_db()
                _db_ready = True
    conn = sqlite3.connect(DB, timeout=10, factory=_ClosingConnection)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA busy_timeout=5000")
    conn.execute("PRAGMA temp_store=MEMORY")
    conn.execute("PRAGMA synchronous=" + ("NORMAL" if os.environ.get("FRIDGE_SQLITE_SYNCHRONOUS", "FULL").upper() == "NORMAL" else "FULL"))
    return conn


def _init_db():
    conn = sqlite3.connect(DB, timeout=10)
    conn.row_factory = sqlite3.Row
    conn.execute(
        """CREATE TABLE IF NOT EXISTS items (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL,
            qty REAL NOT NULL DEFAULT 1,
            unit TEXT NOT NULL DEFAULT '',
            location TEXT NOT NULL DEFAULT 'Fridge',
            expiry TEXT NOT NULL DEFAULT '',
            added TEXT NOT NULL DEFAULT ''
        )"""
    )
    cols = [r[1] for r in conn.execute("PRAGMA table_info(items)")]
    if "photo" not in cols:
        conn.execute("ALTER TABLE items ADD COLUMN photo INTEGER NOT NULL DEFAULT 0")
    if "kind" not in cols:
        conn.execute("ALTER TABLE items ADD COLUMN kind TEXT NOT NULL DEFAULT 'raw'")
    if "canonical" not in cols:
        conn.execute("ALTER TABLE items ADD COLUMN canonical TEXT NOT NULL DEFAULT ''")
    if "planned_qty" not in cols:
        conn.execute("ALTER TABLE items ADD COLUMN planned_qty REAL NOT NULL DEFAULT 0")
    conn.execute(
        """CREATE TABLE IF NOT EXISTS canonical_map (
            name_norm TEXT PRIMARY KEY,
            canonical TEXT NOT NULL
        )""")
    conn.execute(
        """CREATE TABLE IF NOT EXISTS staples (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL UNIQUE COLLATE NOCASE,
            min_qty REAL NOT NULL DEFAULT 1,
            unit TEXT NOT NULL DEFAULT ''
        )""")
    conn.execute(
        """CREATE TABLE IF NOT EXISTS presets (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL UNIQUE COLLATE NOCASE,
            qty REAL NOT NULL DEFAULT 1,
            unit TEXT NOT NULL DEFAULT '',
            location TEXT NOT NULL DEFAULT 'Fridge',
            expiry_days INTEGER NOT NULL DEFAULT 0
        )"""
    )
    conn.execute(
        """CREATE TABLE IF NOT EXISTS shopping (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL,
            qty REAL NOT NULL DEFAULT 1,
            unit TEXT NOT NULL DEFAULT '',
            added TEXT NOT NULL DEFAULT ''
        )"""
    )
    conn.execute(
        """CREATE TABLE IF NOT EXISTS push_subs (
            endpoint TEXT PRIMARY KEY,
            p256dh TEXT NOT NULL,
            auth TEXT NOT NULL,
            created TEXT NOT NULL DEFAULT ''
        )"""
    )
    conn.execute(
        """CREATE TABLE IF NOT EXISTS learned_names (
            original TEXT PRIMARY KEY COLLATE NOCASE,
            display TEXT NOT NULL
        )"""
    )
    conn.execute(
        """CREATE TABLE IF NOT EXISTS history (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL,
            qty REAL NOT NULL DEFAULT 1,
            unit TEXT NOT NULL DEFAULT '',
            location TEXT NOT NULL DEFAULT '',
            expiry TEXT NOT NULL DEFAULT '',
            added TEXT NOT NULL DEFAULT '',
            removed TEXT NOT NULL DEFAULT '',
            reason TEXT NOT NULL DEFAULT 'used_up',
            wasted INTEGER NOT NULL DEFAULT 0
        )"""
    )
    pcols = [r[1] for r in conn.execute("PRAGMA table_info(presets)")]
    if "kind" not in pcols:
        conn.execute("ALTER TABLE presets ADD COLUMN kind TEXT NOT NULL DEFAULT 'raw'")
    hcols = [r[1] for r in conn.execute("PRAGMA table_info(history)")]
    if "canonical" not in hcols:
        conn.execute("ALTER TABLE history ADD COLUMN canonical TEXT NOT NULL DEFAULT ''")
    if "kind" not in hcols:
        conn.execute("ALTER TABLE history ADD COLUMN kind TEXT NOT NULL DEFAULT 'raw'")
    conn.execute(
        """CREATE TABLE IF NOT EXISTS settings (
            key TEXT PRIMARY KEY,
            value TEXT NOT NULL DEFAULT ''
        )"""
    )
    conn.execute(
        """CREATE TABLE IF NOT EXISTS notes (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            text TEXT NOT NULL,
            author TEXT NOT NULL DEFAULT '',
            created TEXT NOT NULL DEFAULT ''
        )"""
    )
    conn.execute(
        """CREATE TABLE IF NOT EXISTS api_logs (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            ts TEXT NOT NULL DEFAULT '',
            actor TEXT NOT NULL DEFAULT '',
            client TEXT NOT NULL DEFAULT '',
            ip TEXT NOT NULL DEFAULT '',
            method TEXT NOT NULL DEFAULT '',
            path TEXT NOT NULL DEFAULT '',
            status INTEGER NOT NULL DEFAULT 0,
            ms INTEGER NOT NULL DEFAULT 0
        )"""
    )
    conn.execute(
        """CREATE TABLE IF NOT EXISTS cook_plan (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            title TEXT NOT NULL,
            uses_json TEXT NOT NULL DEFAULT '[]',
            missing_json TEXT NOT NULL DEFAULT '[]',
            steps TEXT NOT NULL DEFAULT '',
            cuisine TEXT NOT NULL DEFAULT 'any',
            meal_style TEXT NOT NULL DEFAULT 'any',
            diet TEXT NOT NULL DEFAULT 'none',
            priority INTEGER NOT NULL DEFAULT 0,
            created TEXT NOT NULL DEFAULT '',
            item_id INTEGER,
            planned_qty REAL NOT NULL DEFAULT 0,
            target_date TEXT NOT NULL DEFAULT '',
            item_ids_json TEXT NOT NULL DEFAULT '[]',
            item_qtys_json TEXT NOT NULL DEFAULT '{}'
        )"""
    )
    cpcols = [r[1] for r in conn.execute("PRAGMA table_info(cook_plan)")]
    if "item_id" not in cpcols:
        conn.execute("ALTER TABLE cook_plan ADD COLUMN item_id INTEGER")
    if "planned_qty" not in cpcols:
        conn.execute("ALTER TABLE cook_plan ADD COLUMN planned_qty REAL NOT NULL DEFAULT 0")
    if "target_date" not in cpcols:
        conn.execute("ALTER TABLE cook_plan ADD COLUMN target_date TEXT NOT NULL DEFAULT ''")
    if "item_ids_json" not in cpcols:
        conn.execute("ALTER TABLE cook_plan ADD COLUMN item_ids_json TEXT NOT NULL DEFAULT '[]'")
    if "item_qtys_json" not in cpcols:
        conn.execute("ALTER TABLE cook_plan ADD COLUMN item_qtys_json TEXT NOT NULL DEFAULT '{}'")
    if conn.execute("SELECT COUNT(*) FROM presets").fetchone()[0] == 0:
        conn.executemany(
            "INSERT OR IGNORE INTO presets (name, qty, unit, location, expiry_days) VALUES (?,?,?,?,?)",
            [("Eggs", 12, "Pcs", "Door", 21), ("Milk", 1, "gallon", "Door", 10),
             ("Spinach", 1, "bag", "Crisper", 5), ("Tofu", 1, "pack", "Fridge", 7),
             ("Chicken Breast", 1, "lb", "Fridge", 3), ("Ground Beef", 1, "lb", "Fridge", 3),
             ("Cheese", 1, "pack", "Fridge", 30), ("Yogurt", 1, "tub", "Fridge", 14),
             ("Frozen Dumplings", 1, "bag", "Freezer", 90), ("Carrots", 1, "bag", "Crisper", 14)])
        conn.commit()
    conn.execute("CREATE INDEX IF NOT EXISTS idx_items_name "
                 "ON items(name COLLATE NOCASE)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_items_expiry ON items(expiry)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_shopping_name "
                 "ON shopping(name COLLATE NOCASE)")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_history_name "
                 "ON history(name COLLATE NOCASE)")
    conn.execute("PRAGMA journal_mode=WAL")
    conn.commit()
    conn.close()


def _parse_preset(d):
    if not isinstance(d, dict):
        return None
    name = str(d.get("name", "")).strip()
    if not name:
        return None
    try:
        qty = float(d.get("qty", 1))
        if not math.isfinite(qty) or qty < 0 or qty > MAX_QTY:
            qty = 1.0
    except (TypeError, ValueError):
        qty = 1.0
    try:
        days = int(d.get("expiry_days", 0))
        days = max(0, min(days, 3650))
    except (TypeError, ValueError):
        days = 0
    raw_loc = str(d.get("location") or "Fridge").strip()[:20]
    loc = raw_loc if raw_loc in LOCATIONS else "Fridge"
    kind = "cooked" if str(d.get("kind") or "").lower() == "cooked" else "raw"
    return (name[:100], qty, str(d.get("unit") or "").strip()[:20], loc, days, kind)


COOK_STYLE_LABELS = {
    "any": "",
    "quick": "quick (under 20 minutes)",
    "high-protein": "high-protein",
    "one-pan": "one-pan / easy cleanup",
    "healthy": "healthy and light",
    "comfort": "comfort food",
    "soup": "soup or stew",
    "meal-prep": "meal-prep friendly",
}
COOK_DIET_LABELS = {
    "none": "",
    "low-carb": "low-carb / keto",
    "vegetarian": "vegetarian",
    "pescatarian": "pescatarian",
    "gluten-free": "gluten-free",
    "dairy-free": "dairy-free",
    "low-sodium": "low-sodium",
}
_PANTRY_BASICS = frozenset({
    "salt", "sea salt", "kosher salt", "table salt", "fine salt", "flaky salt",
    "pepper", "black pepper", "white pepper", "ground pepper", "ground black pepper",
    "cracked pepper", "cracked black pepper", "freshly ground black pepper",
    "salt and pepper", "salt & pepper", "salt/pepper",
    "water", "warm water", "cold water", "hot water", "boiling water", "ice water",
    "oil", "cooking oil", "neutral oil", "vegetable oil", "canola oil",
    "olive oil", "extra virgin olive oil", "extra-virgin olive oil", "sesame oil",
    "soy sauce", "light soy sauce", "dark soy sauce", "fish sauce",
    "sugar", "white sugar", "brown sugar", "granulated sugar",
    "butter", "unsalted butter", "salted butter",
    "vinegar", "white vinegar", "rice vinegar", "apple cider vinegar",
    "garlic powder", "onion powder", "paprika", "chili flakes", "red pepper flakes",
    "cayenne", "cayenne pepper", "dried oregano", "dried thyme", "dried basil",
    "cornstarch", "corn starch", "flour", "all-purpose flour", "all purpose flour",
    "baking soda", "baking powder", "seasoning", "spices", "basic spices",
    "muoi", "muối", "tieu", "tiêu", "duong", "đường", "dau an", "dầu ăn",
    "nuoc", "nước", "nuoc mam", "nước mắm", "nuoc tuong", "nước tương",
    "bot ngot", "bột ngọt", "hat nem", "hạt nêm",
})
_PANTRY_LEAD_RE = re.compile(
    r"^(?:a\s+|an\s+|some\s+|pinch\s+of\s+|dash\s+of\s+|splash\s+of\s+|"
    r"\d+(?:[./]\d+)?\s*(?:tsp|tbsp|teaspoons?|tablespoons?|cups?|oz|g|ml|pinch(?:es)?|dash(?:es)?)?\s*(?:of\s+)?)+",
    re.IGNORECASE,
)


def _is_pantry_basic(item_name):
    s = unicodedata.normalize("NFC", str(item_name or "")).strip().lower()
    if not s:
        return True
    s = re.sub(r"\([^)]*\)", "", s).strip()
    s = re.sub(r"\b(?:to taste|optional|as needed|for frying|for cooking|for sautéing|for sauteing)\b", "", s).strip(" ,.-")
    s = _PANTRY_LEAD_RE.sub("", s).strip(" ,.-")
    s = re.sub(r"\s+", " ", s)
    if not s or s in _PANTRY_BASICS:
        return True
    # Catch compound phrases like "salt & black pepper" or "olive oil and salt"
    parts = [p.strip() for p in re.split(r"\s*(?:,|&|/|\band\b|\bor\b)\s*", s) if p.strip()]
    if parts and all(p in _PANTRY_BASICS for p in parts):
        return True
    return False


def _filter_pantry_basics(items_list):
    out = []
    for raw in items_list or []:
        txt = str(raw or "").strip()[:60]
        if txt and not _is_pantry_basic(txt):
            out.append(txt)
    return out[:10]


_ING_PREP_WORDS = frozenset({
    "fresh", "organic", "raw", "frozen", "cooked", "baby", "chopped", "diced",
    "sliced", "minced", "grated", "shredded", "crushed", "peeled", "whole",
    "large", "medium", "small", "extra", "boneless", "skinless", "lean",
    "plain", "unsalted", "salted", "fillet", "fillets", "clove", "cloves",
    "leaf", "leaves", "stalk", "stalks", "head", "heads", "sprig", "sprigs",
    "ripe", "unsweetened", "natural", "free", "range", "cage", "wild", "caught",
    "some", "more", "little", "bit", "of", "the", "a", "an",
})


def _singular_tok(w):
    if len(w) > 4 and w.endswith("ies"):
        return w[:-3] + "y"
    if len(w) > 4 and w.endswith(("oes", "ches", "shes", "xes")):
        return w[:-2]
    if len(w) > 3 and w.endswith("s") and not w.endswith(("ss", "us", "is")):
        return w[:-1]
    return w


def _ing_tokens(text):
    s = unicodedata.normalize("NFC", str(text or "")).strip().lower()
    s = re.sub(r"\([^)]*\)", "", s)
    s = _PANTRY_LEAD_RE.sub("", s)
    raw = [_singular_tok(w) for w in re.findall(r"[^\W_]{2,}", s, re.UNICODE)]
    core = [w for w in raw if w not in _ING_PREP_WORDS]
    return set(core if core else raw)


def _match_fridge_item(ing_text, inv_rows):
    """Match an ingredient string to a live fridge item row, or None."""
    ing_toks = _ing_tokens(ing_text)
    if not ing_toks:
        return None
    best = None
    best_score = -1
    for idx, r in enumerate(inv_rows):
        item_toks = _ing_tokens(r["name"])
        if not item_toks:
            continue
        if ing_toks == item_toks:
            score = 100
        elif ing_toks < item_toks:
            score = 75 - min(15, len(item_toks) - len(ing_toks))
        elif len(item_toks) >= 2 and item_toks < ing_toks:
            score = 62 - min(10, len(ing_toks) - len(item_toks))
        else:
            continue
        # Prefer raw/fresh ingredients over cooked leftovers unless exact match
        kind = str(r["kind"] or "raw").lower() if "kind" in r.keys() else "raw"
        if kind != "cooked":
            score += 4
        # Tie-break by soonest expiry (inv_rows is already ordered expiry ASC)
        key = (score, -idx)
        if best is None or key > best_score:
            best = r
            best_score = key
    return best


def _valid_target_date(raw):
    s = str(raw or "").strip()[:10]
    if not s:
        return ""
    try:
        date.fromisoformat(s)
        return s
    except ValueError:
        return None


def _reconcile_plan_ingredients(inv_rows, raw_ids=None, raw_uses=None, raw_missing=None,
                                prompt_text="", keep_basics=False, preserve_prompt_basics=False):
    """Partition plan ingredients into green matched fridge_item_ids and yellow missing list."""
    by_id = {int(r["id"]): r for r in inv_rows}
    matched_ids = []
    seen_ids = set()

    def _add_id(iid):
        if iid in by_id and iid not in seen_ids:
            seen_ids.add(iid)
            matched_ids.append(iid)

    for x in (raw_ids or []):
        try:
            _add_id(int(x))
        except (TypeError, ValueError):
            pass

    extra_uses = []
    seen_extra = set()
    for raw in (raw_uses or []):
        txt = str(raw or "").strip()[:60]
        if not txt:
            continue
        hit = _match_fridge_item(txt, inv_rows)
        if hit is not None:
            _add_id(int(hit["id"]))
        else:
            low = txt.lower()
            if low not in seen_extra:
                seen_extra.add(low)
                extra_uses.append(txt)

    prompt_low = unicodedata.normalize("NFC", str(prompt_text or "")).lower()
    if prompt_low.strip():
        p_toks = set(_singular_tok(w) for w in re.findall(r"[^\W_]{2,}", prompt_low, re.UNICODE))
        for r in inv_rows:
            it_toks = _ing_tokens(r["name"])
            if it_toks and it_toks <= p_toks:
                _add_id(int(r["id"]))

    missing = []
    seen_miss = set()
    for raw in (raw_missing or []):
        txt = str(raw or "").strip()[:60]
        if not txt:
            continue
        hit = _match_fridge_item(txt, inv_rows)
        if hit is not None:
            _add_id(int(hit["id"]))
            continue
        if not keep_basics and _is_pantry_basic(txt):
            if not (preserve_prompt_basics and txt.lower() in prompt_low):
                continue
        low = txt.lower()
        if low not in seen_miss:
            seen_miss.add(low)
            missing.append(txt)

    uses = [by_id[iid]["name"] for iid in matched_ids]
    uses_low = {u.lower() for u in uses}
    for u in extra_uses:
        if u.lower() not in uses_low:
            uses.append(u)
            uses_low.add(u.lower())
    return matched_ids[:24], uses[:24], missing[:20]


def _local_cook_plan_assist(inv_rows, prompt_text, cur):
    """Deterministic offline AI-dish fallback for New/Edit Cook Plan modal."""
    p = unicodedata.normalize("NFC", str(prompt_text or "")).strip()
    p_low = p.lower()
    cur_title = str(cur.get("title") or "").strip()[:120]
    cur_ids = cur.get("fridge_item_ids") if isinstance(cur.get("fridge_item_ids"), list) else []
    cur_missing = cur.get("missing") if isinstance(cur.get("missing"), list) else []
    cur_notes = str(cur.get("steps") or cur.get("notes") or "").strip()[:800]

    is_revise = bool(cur_title) and any(
        k in p_low for k in ("add ", "also ", "include ", "make it ", "revise", "update", "more ", "less ", "spicy", "swap", "change", "without ")
    )
    seed_ids = list(cur_ids) if is_revise else []
    seed_missing = list(cur_missing) if is_revise else []

    # Pull explicit ingredient mentions after "with", "using", "add", "plus", "and"
    extracted = []
    for m in re.finditer(r"(?:\bwith\b|\busing\b|\badd\b|\bplus\b|\binclude\b)\s+([^.!?;]+)", p, re.IGNORECASE):
        chunk = m.group(1)
        for part in re.split(r",|\band\b|\b&\b", chunk, flags=re.IGNORECASE):
            cand = re.sub(r"\b(?:to the dish|to this|for dinner|for lunch|for breakfast|please|some|extra|a little)\b", "", part, flags=re.IGNORECASE).strip(" .,-")
            if 2 <= len(cand) <= 45 and len(cand.split()) <= 4:
                extracted.append(cand)

    # Also scan prompt words against fridge items (including single-word hits like "salmon" -> "Salmon Steak")
    p_words = [w for w in re.findall(r"[^\W_]{3,}", p_low, re.UNICODE)
               if w not in ("with", "from", "that", "this", "make", "cook", "dish", "meal", "plan", "dinner", "lunch", "breakfast", "quick", "easy", "healthy", "spicy", "using", "some", "have", "fridge", "please", "want", "high", "protein", "low", "carb")]
    for w in p_words:
        hit = _match_fridge_item(w, inv_rows)
        if hit is not None:
            seed_ids.append(int(hit["id"]))

    matched_ids, uses, missing = _reconcile_plan_ingredients(
        inv_rows,
        raw_ids=seed_ids,
        raw_missing=seed_missing + extracted,
        prompt_text=p,
        keep_basics=False,
        preserve_prompt_basics=True,
    )
    # If nothing matched yet, pick top 2-3 relevant/soonest-expiring fridge items
    if not matched_ids and inv_rows:
        ranked_ids, _ = _local_ai_sort(inv_rows, p)
        by_id = {int(r["id"]): r for r in inv_rows}
        pick_ids = [iid for iid in ranked_ids if iid in by_id and str(by_id[iid]["kind"] or "raw") != "cooked"][:3]
        if not pick_ids:
            pick_ids = ranked_ids[:2]
        matched_ids, uses, missing = _reconcile_plan_ingredients(
            inv_rows, raw_ids=pick_ids, raw_missing=missing, keep_basics=False, preserve_prompt_basics=True
        )

    if is_revise and cur_title:
        dish_name = cur_title
    else:
        # Derive concise dish name from prompt or matched fridge items
        clean_p = re.sub(r"^(?:make|cook|create|plan|suggest|give me|draft|build|prepare)\s+(?:a|an|me|some)?\s*", "", p, flags=re.IGNORECASE).strip(" .!?")
        if 3 <= len(clean_p) <= 55 and len(clean_p.split()) <= 7:
            dish_name = clean_p[:1].upper() + clean_p[1:]
        elif uses:
            dish_name = " & ".join(uses[:2]) + (" Bowl" if "bowl" in p_low else " Soup" if "soup" in p_low else " Stir-Fry" if "stir" in p_low else " Skillet")
        else:
            dish_name = clean_p[:55] or "Custom Home Dish"

    if is_revise and cur_notes:
        notes = (cur_notes.rstrip(".") + ". Updated: " + p[:180])[:800]
    else:
        use_str = ", ".join(uses[:4]) if uses else "your ingredients"
        miss_str = (f" Pick up {', '.join(missing[:4])} before cooking." if missing else "")
        style_hint = " Keep it quick over medium-high heat." if any(k in p_low for k in ("quick", "fast", "stir")) else " Season well and cook until tender."
        notes = f"Prep and combine {use_str}.{style_hint}{miss_str}"[:800]

    return {
        "dish_name": dish_name[:120],
        "fridge_item_ids": matched_ids,
        "uses": uses,
        "missing_ingredients": missing,
        "notes": notes,
        "source": "local",
    }


def _cp_item_qtys(row):
    qtys = {}
    if row is None:
        return qtys
    keys = row.keys()
    if "item_qtys_json" in keys:
        try:
            raw = json.loads(row["item_qtys_json"] or "{}")
        except Exception:
            raw = {}
        if isinstance(raw, dict):
            for k, v in raw.items():
                try:
                    ik = int(k)
                    fv = round(float(v), 6)
                    if fv > 0:
                        qtys[ik] = fv
                except (TypeError, ValueError):
                    pass
    if not qtys and "item_id" in keys and row["item_id"] is not None:
        try:
            pq = round(float(row["planned_qty"] or 0), 6)
            if pq > 0:
                qtys[int(row["item_id"])] = pq
        except (TypeError, ValueError):
            pass
    return qtys


def _deduct_or_release_cp_items(conn, cp, cooked):
    for iid, pq in _cp_item_qtys(cp).items():
        if pq <= 0:
            continue
        it = conn.execute("SELECT * FROM items WHERE id=?", (iid,)).fetchone()
        if not it:
            continue
        cur_q = float(it["qty"] or 0)
        new_p = round(max(0.0, float(it["planned_qty"] or 0) - pq), 6)
        if cooked:
            new_q = round(max(0.0, cur_q - pq), 6)
            if new_q <= 0:
                today = _today().isoformat()
                wasted = 1 if (it["expiry"] and it["expiry"] < today) else 0
                conn.execute(
                    "INSERT INTO history (name, qty, unit, location, expiry, added,"
                    " removed, reason, wasted, canonical, kind) VALUES (?,?,?,?,?,?,?,?,?,?,?)",
                    (it["name"], cur_q, it["unit"], it["location"],
                     it["expiry"], it["added"], today, "used_up", wasted,
                     it["canonical"] if "canonical" in it.keys() else "",
                     it["kind"] if "kind" in it.keys() and it["kind"] == "cooked" else "raw"))
                conn.execute("DELETE FROM items WHERE id=?", (it["id"],))
            else:
                conn.execute(
                    "UPDATE items SET qty=?, planned_qty=MIN(?, ?) WHERE id=?",
                    (new_q, new_p, new_q, it["id"]))
        else:
            conn.execute("UPDATE items SET planned_qty=? WHERE id=?", (new_p, it["id"]))


def _serialize_cook_plan(row):
    try:
        uses = json.loads(row["uses_json"] or "[]")
    except Exception:
        uses = []
    try:
        missing = json.loads(row["missing_json"] or "[]")
    except Exception:
        missing = []
    try:
        raw_ids = json.loads(row["item_ids_json"] or "[]") if "item_ids_json" in row.keys() else []
    except Exception:
        raw_ids = []
    item_ids = []
    for x in (raw_ids if isinstance(raw_ids, list) else []):
        try:
            xi = int(x)
            if xi not in item_ids:
                item_ids.append(xi)
        except (TypeError, ValueError):
            pass
    legacy_id = row["item_id"] if "item_id" in row.keys() else None
    if legacy_id is not None:
        try:
            li = int(legacy_id)
            if li not in item_ids:
                item_ids.insert(0, li)
        except (TypeError, ValueError):
            pass
    return {
        "id": row["id"],
        "title": row["title"],
        "target_date": (row["target_date"] or "") if "target_date" in row.keys() else "",
        "fridge_item_ids": item_ids,
        "uses": uses if isinstance(uses, list) else [],
        "missing": missing if isinstance(missing, list) else [],
        "steps": row["steps"] or "",
        "cuisine": row["cuisine"] or "any",
        "meal_style": row["meal_style"] or "any",
        "diet": row["diet"] or "none",
        "priority": int(row["priority"] or 0),
        "created": row["created"] or "",
        "item_id": legacy_id,
        "planned_qty": float(row["planned_qty"] or 0) if "planned_qty" in row.keys() else 0.0,
        "item_qtys": {str(k): v for k, v in _cp_item_qtys(row).items()},
    }


def _default_bought_location(conn, item_name):
    section_defaults = {
        "Produce": ("Crisper", 7), "Meat": ("Fridge", 3),
        "Seafood": ("Fridge", 2), "Dairy & Eggs": ("Fridge", 10),
        "Frozen": ("Freezer", 90), "Bakery": ("Fridge", 5),
        "Pantry": ("Fridge", 14), "Other": ("Fridge", 7),
    }
    location, expiry_days = section_defaults.get(_section(item_name), ("Fridge", 7))
    preset = conn.execute(
        "SELECT * FROM presets WHERE name=? COLLATE NOCASE", (item_name,)
    ).fetchone()
    prior = conn.execute(
        "SELECT * FROM items WHERE name=? COLLATE NOCASE ORDER BY id DESC LIMIT 1",
        (item_name,),
    ).fetchone()
    if prior is None:
        prior = conn.execute(
            "SELECT * FROM history WHERE name=? COLLATE NOCASE ORDER BY id DESC LIMIT 1",
            (item_name,),
        ).fetchone()
    unit = ""
    kind = None
    if prior is not None:
        if prior["location"] in LOCATIONS:
            location = prior["location"]
        unit = prior["unit"] or ""
        try:
            kind = prior["kind"]
        except (IndexError, KeyError):
            kind = None
    if preset is not None:
        if preset["location"] in LOCATIONS:
            location = preset["location"]
        unit = unit or (preset["unit"] or "")
        if preset["expiry_days"]:
            expiry_days = preset["expiry_days"]
    return location, expiry_days, unit, (kind if kind in ("raw", "cooked") else "raw")


def _local_ai_sort(rows, prompt_text):
    """Deterministic local smart-sort fallback when Gemini is unavailable/offline."""
    p = unicodedata.normalize("NFC", str(prompt_text or "")).lower().strip()
    today_s = _today().isoformat()
    tokens = [w for w in re.findall(r"[^\W_]{2,}", p, re.UNICODE)
              if w not in ("sort", "by", "for", "the", "and", "with", "first", "show", "items", "food", "use", "make", "best", "top", "my", "in", "to", "of", "a", "an")]
    want_protein = any(k in p for k in ("protein", "meat", "keto", "low-carb", "low carb", "gym", "muscle", "workout", "high-protein", "high protein"))
    want_breakfast = any(k in p for k in ("breakfast", "morning", "brunch"))
    want_quick = any(k in p for k in ("quick", "fast", "easy", "lunch", "leftover", "ready", "snack"))
    want_expiring = any(k in p for k in ("expir", "urgent", "soon", "waste", "oldest", "spoil", "tonight", "today"))
    want_healthy = any(k in p for k in ("healthy", "light", "salad", "veggie", "vegetable", "vegan", "vegetarian", "fresh", "green"))
    want_dinner = any(k in p for k in ("dinner", "supper", "cook", "meal", "soup", "stew", "stir"))
    want_freezer = any(k in p for k in ("freez", "frozen"))

    protein_kw = ("chicken", "beef", "steak", "pork", "salmon", "fish", "shrimp", "tuna", "turkey", "duck", "egg", "tofu", "yogurt", "greek yogurt", "cottage", "ham", "bacon", "sausage", "lamb", "thịt", "gà", "bò", "heo", "cá", "tôm", "trứng", "đậu")
    breakfast_kw = ("egg", "milk", "yogurt", "bread", "toast", "bacon", "sausage", "banana", "berry", "berries", "cheese", "avocado", "butter", "coffee", "juice", "ham", "trứng", "sữa", "bánh")
    healthy_kw = ("spinach", "lettuce", "kale", "greens", "avocado", "carrot", "tomato", "broccoli", "cucumber", "celery", "pepper", "mushroom", "tofu", "berry", "apple", "orange", "yogurt", "salmon", "salad", "rau", "cải")

    scored = []
    for idx, r in enumerate(rows):
        name = str(r["name"] or "").lower()
        loc = str(r["location"] or "").lower()
        exp = str(r["expiry"] or "")
        kind = str(r["kind"] or "raw").lower()
        score = 0.0
        # Direct token matches
        for tok in tokens:
            if tok in name:
                score += 6.0
            elif tok == loc:
                score += 4.0
        # Expiry urgency factor
        days = None
        if len(exp) == 10:
            try:
                days = (date.fromisoformat(exp) - date.fromisoformat(today_s)).days
            except ValueError:
                days = None
        if days is not None:
            if days <= 0:
                score += 12.0 if want_expiring else 2.5
            elif days <= 3:
                score += 9.0 if want_expiring else 2.0
            elif days <= 7:
                score += 4.0 if want_expiring else 1.0
        if want_protein and any(k in name for k in protein_kw):
            score += 8.0
        if want_breakfast and any(k in name for k in breakfast_kw):
            score += 8.0
        if want_quick and kind == "cooked":
            score += 7.5
        if want_healthy and (r["location"] == "Crisper" or any(k in name for k in healthy_kw)):
            score += 7.0
        if want_dinner and (any(k in name for k in protein_kw) or r["location"] == "Crisper" or kind == "cooked"):
            score += 4.5
        if want_freezer and r["location"] == "Freezer":
            score += 8.0
        scored.append((-score, exp or "9999-99-99", idx, r["id"]))
    scored.sort()
    ids = [x[3] for x in scored]
    reason = f'Smart-ranked locally for "{prompt_text}"'
    return ids, reason


def _frequent_items(conn, pinned_names, limit=8):
    """Aggregate SQLite history for items added 2+ times, excluding pinned items.

    Ranked by count DESC then recency DESC, capped at `limit`. Computes typical
    shelf-life days (`expiry_days`) from (expiry - added) so callers always
    derive a fresh expiry date relative to today.
    """
    rows = conn.execute(
        "SELECT name, qty, unit, location, expiry, added, removed, kind "
        "FROM history ORDER BY removed DESC, id DESC LIMIT 1000"
    ).fetchall()
    groups = {}
    for r in rows:
        name = str(r["name"] or "").strip()
        if not name:
            continue
        key = name.lower()
        if key in pinned_names:
            continue
        recency = str(r["removed"] or r["added"] or "")
        g = groups.get(key)
        if g is None:
            raw_loc = str(r["location"] or "Fridge").strip()
            loc = raw_loc if raw_loc in LOCATIONS else "Fridge"
            raw_kind = str(r["kind"] or "raw").lower()
            kind = "cooked" if raw_kind == "cooked" else "raw"
            g = {
                "name": name,
                "qty": r["qty"] if r["qty"] and r["qty"] > 0 else 1,
                "unit": str(r["unit"] or ""),
                "location": loc,
                "kind": kind,
                "count": 0,
                "last_seen": recency,
                "_spans": [],
            }
            groups[key] = g
        g["count"] += 1
        if recency > g["last_seen"]:
            g["last_seen"] = recency
        exp_s = str(r["expiry"] or "").strip()[:10]
        add_s = str(r["added"] or "").strip()[:10]
        if len(exp_s) == 10 and len(add_s) == 10:
            try:
                span = (date.fromisoformat(exp_s) - date.fromisoformat(add_s)).days
                if 1 <= span <= 365:
                    g["_spans"].append(span)
            except ValueError:
                pass
    out = []
    for g in groups.values():
        if g["count"] < 2:
            continue
        spans = sorted(g.pop("_spans"))
        if spans:
            mid = len(spans) // 2
            g["expiry_days"] = spans[mid] if len(spans) % 2 else round((spans[mid - 1] + spans[mid]) / 2)
        else:
            g["expiry_days"] = 0
        out.append(g)
    out.sort(key=lambda x: x["name"].lower())
    out.sort(key=lambda x: x["last_seen"], reverse=True)
    out.sort(key=lambda x: x["count"], reverse=True)
    return out[:limit]


PAGE = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="theme-color" content="#1e293b">
<link rel="manifest" href="/manifest.webmanifest">
<link rel="apple-touch-icon" href="/icon-192.png">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="default">
<title>Fridge Tracker</title>
<script>(function(){try{var d=document.documentElement;var t=localStorage.getItem('fridge-theme');if(t==='light'||t==='dark')d.setAttribute('data-theme',t);var a=localStorage.getItem('fridge-accent');if(a&&/^#[0-9a-fA-F]{6}$/.test(a))d.style.setProperty('--accent',a);if(localStorage.getItem('fridge-doors')==='0'||sessionStorage.getItem('fridge-doors-played')||matchMedia('(prefers-reduced-motion:reduce)').matches)d.classList.add('no-doors');else d.classList.add('doors-wait');}catch(e){}})();</script>
<style>
  :root{--accent:#0b7285;--dim:0.55;--bg:#f4f6f8;--card:rgba(255,255,255,.88);--text:#17212b;
    --muted:#64748b;--border:#edf1f4;--input:#fff;--dim-rgb:244,246,248;--soft:#e7f5f7}
  @media (prefers-color-scheme:dark){
    :root:not([data-theme="light"]){--bg:#0b1120;--card:rgba(30,41,59,.86);--text:#f1f5f9;
      --muted:#94a3b8;--border:rgba(255,255,255,.1);--input:rgba(15,23,42,.85);
      --dim-rgb:11,17,32;--soft:rgba(56,189,248,.16)}}
  :root[data-theme="dark"]{--bg:#0b1120;--card:rgba(30,41,59,.86);--text:#f1f5f9;
    --muted:#94a3b8;--border:rgba(255,255,255,.1);--input:rgba(15,23,42,.85);
    --dim-rgb:11,17,32;--soft:rgba(56,189,248,.16)}
  html{background:var(--bg)}
  html.doors-wait{background:#1e293b}
  html.no-doors #doors{display:none}
  body{font-family:-apple-system,system-ui,sans-serif;margin:0;overscroll-behavior-y:contain;background:transparent;color:var(--text);
    min-height:100vh}
  #bg{position:fixed;inset:0;z-index:-2;background-size:cover;background-position:center;
    background-repeat:no-repeat}
  #dimmer{position:fixed;inset:0;background:rgba(var(--dim-rgb),var(--dim));z-index:-1;pointer-events:none}
  .swatches{display:flex;gap:8px;flex-wrap:wrap}
  .swatch{width:38px;height:38px;flex:0 0 38px;border-radius:50%;padding:0;border:2px solid #fff;box-shadow:0 1px 4px rgba(0,0,0,.25)}
  input[type=range]{flex:1}
  .setting{padding:12px 0;border-bottom:1px solid var(--border)}
  .setting:last-child{border-bottom:0}
  .setting-body{padding:10px 0 14px}
  .setting h3{margin:0 0 6px;font-size:16px}
  .setting p{margin:0 0 10px;color:var(--muted);font-size:14px}
  header{background:var(--accent);color:#fff;padding:calc(12px + env(safe-area-inset-top)) 16px 14px}
  header h1{margin:0;font-size:22px}
  main{max-width:640px;margin:0 auto;padding:14px}
  .card{background:var(--card);border-radius:14px;padding:14px;margin-bottom:12px;box-shadow:0 1px 4px rgba(0,0,0,.08)}
  input,select,button{font-size:17px;padding:11px;border-radius:10px;border:1px solid #cbd5e1;background:var(--input);color:var(--text)}
  .row{display:flex;gap:8px;flex-wrap:wrap}
  .row>*{flex:1;min-width:90px}
  .row .wide{flex:2.2}
  button{background:var(--accent);color:#fff;border:0;font-weight:600;cursor:pointer}
  button.ghost{background:var(--soft);color:var(--accent);border:1px solid var(--accent)}
  button.danger{background:#e03131}
  .item{display:flex;align-items:center;gap:8px;padding:12px 0;border-bottom:1px solid var(--border);flex-wrap:wrap}
  .actions{display:none;gap:12px 10px;width:100%;justify-content:flex-end;flex-wrap:wrap;align-items:center;padding-top:4px}
  .item.open .actions{display:flex}
  .item{cursor:pointer}
  .actions button{font-size:15px;padding:8px 14px}
  .item:last-child{border-bottom:0}
  .grow{flex:1 1 150px;min-width:150px}
  .name{font-weight:650;font-size:18px;overflow-wrap:anywhere}
  .meta{color:var(--muted);font-size:14px;margin-top:2px}
  .soon{color:#d9480f;font-weight:700}
  .expired{color:#c92a2a;font-weight:700}
  .qtybtn{width:44px;height:44px;flex:0 0 44px;font-size:22px;padding:0}
  .qty{min-width:52px;text-align:center;font-weight:700;white-space:nowrap;font-variant-numeric:tabular-nums}
  .qtyctl{display:flex;align-items:center;gap:6px;flex:0 0 auto;margin-left:auto}
  .empty{color:var(--muted);text-align:center;padding:18px 0}
  .chips{display:flex;gap:6px;flex-wrap:wrap;margin-top:8px;align-items:center}
  .chips span{font-size:13px;color:var(--muted);margin-right:2px}
  .chip{flex:0 0 auto;font-size:14px;padding:6px 12px;border-radius:999px;background:var(--soft);color:#0b7285;font-weight:600}
  .chip.clear{background:#f1f5f9;color:#475569}
  #search{width:100%;box-sizing:border-box;margin-bottom:12px}
  .tabs{position:fixed;left:0;right:0;bottom:0;z-index:40;display:flex;gap:8px;
    padding:10px 14px calc(10px + env(safe-area-inset-bottom));
    background:var(--card);backdrop-filter:blur(16px);-webkit-backdrop-filter:blur(16px);
    border-top:1px solid var(--border)}
  main{padding-bottom:96px}
  body.splash .tabs{opacity:0;pointer-events:none}
  .urgent-strip{display:flex;gap:8px;flex-wrap:wrap;margin-bottom:10px}
  .urgent-strip:empty{display:none;margin-bottom:0}
  .urgent-pill{flex:0 0 auto;font-size:14px;padding:8px 14px;border-radius:999px;
    font-weight:700;border:1px solid var(--border);background:var(--card);color:var(--muted)}
  .urgent-pill.exp{background:rgba(220,38,38,.14);color:#dc2626}
  .urgent-pill.soon{background:rgba(234,88,12,.16);color:#d9480f}
  .urgent-pill.on-exp{background:#dc2626;color:#fff}
  .urgent-pill.on-soon{background:#d9480f;color:#fff}
  .tabs button{flex:1;background:var(--soft);color:var(--accent)}
  .tabs button.on{background:var(--accent);color:#fff}
  .subtabs{display:flex;background:var(--card);border-radius:12px;padding:4px;margin-bottom:12px}
  .subtabs button{flex:1;background:transparent;color:#475569;border-radius:9px;padding:9px}
  .subtabs button.on{background:var(--accent);color:#fff}
  .preset{flex:0 0 auto;font-size:15px;padding:8px 12px;border-radius:999px;background:#fff7e6;color:#8a5a00;border:1px solid #f2d492;font-weight:600}
  .preset .x{color:#c92a2a;margin-left:6px}
  .need{background:#fff7e6;color:#8a5a00}
  .expand-head{width:100%;display:flex;justify-content:space-between;align-items:center;
    background:none;border:none;font-size:17px;font-weight:600;padding:4px 2px;cursor:pointer;color:inherit}
  .chevron{display:inline-block;transition:transform .2s;font-size:15px;color:var(--muted)}
  .expand-head[aria-expanded="true"] .chevron{transform:rotate(90deg)}
  .item.cooked{background:rgba(249,115,22,.11);border:1px solid rgba(234,88,12,.38);
    border-radius:10px;padding:10px 8px;margin:4px 0}
  .item.household{background:rgba(100,116,139,.11);border:1px solid rgba(100,116,139,.32);
    border-radius:10px;padding:10px 8px;margin:4px 0}
  .household-badge{background:#64748b;color:#fff;font-size:11px;border-radius:8px;
    padding:1px 7px;margin-left:6px;vertical-align:2px}
  .cooked-badge{background:#f97316;color:#fff;font-size:11px;border-radius:8px;
    padding:1px 7px;margin-left:6px;vertical-align:2px}
  #toast{position:fixed;left:50%;transform:translateX(-50%);bottom:calc(92px + env(safe-area-inset-bottom));z-index:50;
    background:#1e293b;color:#fff;border-radius:14px;padding:12px 16px;display:none;
    gap:14px;align-items:center;box-shadow:0 8px 24px rgba(0,0,0,.35);max-width:92vw}
  #toast button{background:#38bdf8;border:none;color:#082f49;font-weight:700;
    border-radius:10px;padding:7px 14px;cursor:pointer}
  button{transition:transform .12s ease,opacity .12s ease,background .15s ease;
    -webkit-tap-highlight-color:transparent;touch-action:manipulation}
  button:active{transform:scale(.97);opacity:.88}
  .item{transition:transform .14s ease,opacity .18s ease}
  .item:active{transform:scale(.97)}
  .chip:active,.qtybtn:active{transform:scale(.92)}
  .tabs button:active{transform:scale(.98)}
  @keyframes fadeSlide{from{opacity:0;transform:translateY(6px)}to{opacity:1;transform:none}}
  @keyframes itemIn{from{opacity:0;transform:translateY(-8px) scale(.98)}to{opacity:1;transform:none}}
  .card{animation:fadeSlide .25s ease both}
  .item.item-enter{animation:itemIn .22s ease-out both}
  .item.item-leave{opacity:0;transform:translateX(24px) scale(.97);pointer-events:none}
  #toast{transition:opacity .2s ease,transform .2s ease}
  @media (prefers-reduced-motion:reduce){
    button,.item,.card,#toast{transition:none;animation:none}
    button:active,.item:active{transform:none}
    .item.item-enter,.item.item-leave{animation:none;transition:none}
  }
  header,main{transition:opacity .8s ease}
  body.splash header,body.splash main{opacity:0;pointer-events:none}
  #splash{position:fixed;inset:0;z-index:60;display:flex;flex-direction:column;
    align-items:center;justify-content:center;gap:10px;color:#fff;
    text-shadow:0 2px 14px rgba(0,0,0,.55);transition:opacity .8s ease;cursor:pointer}
  #splash .logo{font-size:64px;animation:fadeSlide .7s ease both}
  #splash .title{font-size:30px;font-weight:700;animation:fadeSlide .7s .15s ease both}
  #splash .sub{font-size:14px;opacity:.9;animation:fadeSlide .7s .3s ease both}
  body:not(.splash) #splash{opacity:0;pointer-events:none}
  @media (prefers-reduced-motion:reduce){header,main,#splash{transition:none}}
  .photo-btn{background:var(--soft);color:var(--accent-hi);
    border:1px solid color-mix(in srgb,var(--accent-hi) 32%,transparent);
    border-radius:12px;padding:10px 6px;font-size:13px;font-weight:600;
    cursor:pointer;flex:1;white-space:nowrap;display:inline-flex;
    align-items:center;justify-content:center;gap:4px}
  .exp-pill{display:inline-block;border-radius:999px;padding:2px 10px;font-weight:700;
    font-size:13px;background:#e0f2fe;color:#075985}
  .exp-pill.soon{background:#ffedd5;color:#c2410c}
  .exp-pill.expired{background:#fee2e2;color:#b91c1c}
  .date-input-wrap{position:relative;width:100%;max-width:100%;height:46px;box-sizing:border-box;
    overflow:hidden;border-radius:10px;border:1px solid #cbd5e1;background:var(--input)}
  :root[data-theme="dark"] .date-input-wrap{border-color:var(--border)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .date-input-wrap{border-color:var(--border)}}
  .cp-field .date-input-wrap{border-radius:12px;border-color:var(--ghost-border)}
  .ie-field .date-input-wrap{border-color:var(--ghost-border)}
  .date-input-wrap input[type="date"]{-webkit-appearance:none;appearance:none;display:block;
    width:100%;max-width:100%;min-width:0;height:100%;min-height:0;margin:0;padding:0 14px;
    box-sizing:border-box;border:none;background:transparent;font-size:16px;line-height:46px;
    color:var(--text);font-weight:500}
  input[type="date"]::-webkit-date-and-time-value{text-align:left;margin:0}
  .date-input-wrap .date-ph{position:absolute;inset:0;display:flex;align-items:center;
    padding:0 14px;color:var(--muted);font-size:16px;pointer-events:none;transition:opacity .12s}
  .date-input-wrap.has-val .date-ph,.date-input-wrap:focus-within .date-ph{opacity:0}
  .date-input-wrap:not(.has-val):not(:focus-within) input[type="date"]{color:transparent}
  .date-input-wrap.no-ph input[type="date"]{color:var(--text)}
  .item.expired-item{background:rgba(220,38,38,.12);border:2px solid #dc2626;
    border-radius:12px;padding:6px;}
  @keyframes deadPulse{0%,100%{box-shadow:0 0 0 0 rgba(220,38,38,.0)}
    50%{box-shadow:0 0 14px 2px rgba(220,38,38,.45)}}
  .dead-badge{background:#7f1d1d;color:#fff;font-size:12px;font-weight:800;
    border-radius:8px;padding:2px 9px;margin-left:6px;vertical-align:2px}
  @media (prefers-reduced-motion:reduce){.item.expired-item{animation:none}}
  .thumb{width:46px;height:46px;border-radius:12px;object-fit:cover;flex:0 0 46px;background:var(--soft);display:block}
  .thumb-emoji{width:46px;height:46px;border-radius:12px;flex:0 0 46px;display:flex;
    align-items:center;justify-content:center;font-size:26px;background:var(--soft)}

  :root[data-theme="dark"]{color-scheme:dark;--accent-hi:color-mix(in srgb,var(--accent) 55%,#ffffff)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]){color-scheme:dark;--accent-hi:color-mix(in srgb,var(--accent) 55%,#ffffff)}}
  :root[data-theme="dark"] input,:root[data-theme="dark"] select{border-color:var(--border)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) input,:root:not([data-theme="light"]) select{border-color:var(--border)}}
  #hist-from,#hist-to{background:transparent!important;color:var(--text)!important;border:none!important}
  :root[data-theme="dark"] .chip.clear{background:rgba(148,163,184,.2);color:var(--text)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .chip.clear{background:rgba(148,163,184,.2);color:var(--text)}}
  :root[data-theme="dark"] .urgent-pill.soon{background:rgba(15,23,42,.78);color:#fdba74;border-color:rgba(251,146,60,.45)}
  :root[data-theme="dark"] .urgent-pill.exp{background:rgba(15,23,42,.78);color:#fca5a5;border-color:rgba(248,113,113,.45)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .urgent-pill.soon{background:rgba(15,23,42,.78);color:#fdba74;border-color:rgba(251,146,60,.45)}
  :root:not([data-theme="light"]) .urgent-pill.exp{background:rgba(15,23,42,.78);color:#fca5a5;border-color:rgba(248,113,113,.45)}}
  .field{display:flex;flex-direction:column;gap:4px;flex:1;min-width:120px}
  .field label{font-size:12px;font-weight:600;color:var(--muted);padding-left:2px}
  .field input,.field select{width:100%;box-sizing:border-box}
  #shoplist .actions{display:flex!important;width:auto;margin-left:auto;flex:0 0 auto;align-items:center;padding-top:0;gap:10px}

  :root{--soft:color-mix(in srgb,var(--accent) 12%,transparent);--accent-hi:var(--accent)}
  :root[data-theme="dark"]{--soft:color-mix(in srgb,var(--accent) 22%,transparent);--accent-hi:color-mix(in srgb,var(--accent) 45%,#ffffff)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]){--soft:color-mix(in srgb,var(--accent) 22%,transparent);--accent-hi:color-mix(in srgb,var(--accent) 45%,#ffffff)}}
  button.ghost{background:var(--soft);color:var(--accent-hi);border:1px solid color-mix(in srgb,var(--accent-hi) 65%,transparent)}
  .tabs button:not(.on){background:var(--soft);color:var(--accent-hi)}

  :root{--bar:rgba(248,250,252,.82);--pop:#ffffff;--ghost-bg:rgba(15,23,42,.06);--ghost-border:rgba(15,23,42,.14);--ghost-text:#0f172a}
  :root[data-theme="dark"]{--bar:rgba(15,23,42,.80);--pop:#0f172a;--ghost-bg:rgba(255,255,255,.09);--ghost-border:rgba(255,255,255,.16);--ghost-text:#f1f5f9}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]){--bar:rgba(15,23,42,.80);--pop:#0f172a;--ghost-bg:rgba(255,255,255,.09);--ghost-border:rgba(255,255,255,.16);--ghost-text:#f1f5f9}}
  button.ghost{background:var(--ghost-bg)!important;color:var(--ghost-text)!important;border:1px solid var(--ghost-border)!important}
  .chip{background:var(--ghost-bg);color:var(--ghost-text);border:1px solid var(--ghost-border)}
  header{position:sticky;top:0;z-index:30;background:var(--bar);color:var(--text);backdrop-filter:blur(20px);-webkit-backdrop-filter:blur(20px);border-bottom:1px solid var(--border);padding:calc(10px + env(safe-area-inset-top)) 16px 10px}
  .tabs{background:var(--bar);backdrop-filter:blur(20px);-webkit-backdrop-filter:blur(20px);border-top:1px solid var(--border)}
  .tabs button{background:transparent!important;color:var(--muted);border:0;border-radius:12px;padding:6px 2px;display:flex;flex-direction:column;align-items:center;gap:2px;font-size:10.5px;font-weight:600;line-height:1.1;min-width:0}
  .tabs button .t-ico{font-size:20px;line-height:1;height:20px;display:inline-flex;align-items:center;justify-content:center}
  .tabs button.on{background:color-mix(in srgb,var(--accent) 18%,transparent)!important;color:var(--accent)}
  :root[data-theme="dark"] .tabs button.on{color:color-mix(in srgb,var(--accent) 45%,#ffffff)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .tabs button.on{color:color-mix(in srgb,var(--accent) 45%,#ffffff)}}
  .swatch.on{transform:scale(1.1);box-shadow:0 0 0 2px var(--card),0 0 0 4px var(--text)}

  header{background:color-mix(in srgb,var(--accent) 28%,var(--bar))}
  .tabs button{white-space:nowrap}
  .t-label{white-space:nowrap}

  #fridge-light{position:fixed;inset:0;z-index:25;pointer-events:none;opacity:0;
    background:radial-gradient(ellipse 95% 42% at 50% 0%,rgba(224,242,254,.44),rgba(255,255,255,.12) 48%,transparent 78%);
    transition:opacity .32s ease-out}
  #fridge-light.on{opacity:1}
  :root[data-theme="dark"] #fridge-light{background:radial-gradient(ellipse 95% 42% at 50% 0%,rgba(186,230,253,.20),rgba(224,242,254,.06) 48%,transparent 78%)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) #fridge-light{background:radial-gradient(ellipse 95% 42% at 50% 0%,rgba(186,230,253,.20),rgba(224,242,254,.06) 48%,transparent 78%)}}
  #vapor{position:fixed;inset:0;z-index:65;pointer-events:none;overflow:hidden;display:none}
  #vapor.puff{display:block}
  #vapor .wisp{position:absolute;top:14%;width:58vw;max-width:300px;height:30vh;max-height:240px;
    border-radius:50%;opacity:0;
    background:radial-gradient(ellipse at center,rgba(224,242,254,.55) 0%,rgba(241,245,249,.22) 48%,transparent 74%)}
  #vapor .w1{left:4%}
  #vapor .w2{left:24%;top:8%}
  #vapor .w3{right:4%;top:18%}
  @keyframes vaporDrift{
    0%{opacity:0;transform:translate3d(0,-12px,0) scale(.86)}
    24%{opacity:.65;transform:translate3d(0,18px,0) scale(1)}
    100%{opacity:0;transform:translate3d(0,96px,0) scale(1.18)}
  }
  #vapor.puff .w1{animation:vaporDrift .68s ease-out both}
  #vapor.puff .w2{animation:vaporDrift .72s .06s ease-out both}
  #vapor.puff .w3{animation:vaporDrift .66s .11s ease-out both}
  .freezer-head{position:relative;overflow:hidden;border-radius:8px}
  .freezer-head::after{content:'';position:absolute;inset:0;pointer-events:none;opacity:0;
    background:linear-gradient(110deg,transparent 20%,rgba(186,230,253,.55) 50%,transparent 80%);
    transform:translateX(-120%)}
  @keyframes frostSheen{
    0%{opacity:0;transform:translateX(-120%)}
    25%{opacity:.95}
    100%{opacity:0;transform:translateX(120%)}
  }
  .freezer-head.frost-sheen::after{animation:frostSheen .65s ease-out both}
  #doors{position:fixed;inset:0;z-index:70;-webkit-perspective:1200px;perspective:1200px;pointer-events:auto}
  #doors.gone{visibility:hidden;opacity:0;pointer-events:none}
  #doors .door{position:absolute;top:0;bottom:0;width:50.5%;overflow:hidden;
    background:linear-gradient(180deg,#334155,#1e293b);
    -webkit-transform-style:preserve-3d;transform-style:preserve-3d;
    -webkit-backface-visibility:hidden;backface-visibility:hidden;
    transition:transform .55s cubic-bezier(.3,.7,.3,1)}
  #doors.animating .door{will-change:transform}
  #doors .door.left{left:0;-webkit-transform-origin:left center;transform-origin:left center;border-right:1px solid rgba(255,255,255,.15)}
  #doors .door.right{right:0;-webkit-transform-origin:right center;transform-origin:right center;border-left:1px solid rgba(255,255,255,.15)}
  #doors .handle{position:absolute;top:38%;width:6px;height:22%;border-radius:3px;background:rgba(255,255,255,.55)}
  #doors .left .handle{right:14px} #doors .right .handle{left:14px}
  #doors.open .left{-webkit-transform:rotateY(-105deg);transform:rotateY(-105deg)}
  #doors.open .right{-webkit-transform:rotateY(105deg);transform:rotateY(105deg)}
  #doors .glow{position:absolute;inset:0;background:radial-gradient(ellipse at center,rgba(254,243,199,.35),transparent 65%);
    opacity:0;transition:opacity .4s;pointer-events:none}
  #doors.open .glow{opacity:1}
  *{box-sizing:border-box}
  input,select,textarea{max-width:100%;min-width:0}
  .row>*{min-width:0}
  .hdr-brand{display:flex;align-items:center;gap:10px;min-width:0}
  .hdr-logo{width:40px;height:40px;flex:0 0 40px;border-radius:12px;background:var(--accent);
    color:#fff;display:inline-flex;align-items:center;justify-content:center}
  .hdr-title-col{display:flex;flex-direction:column;align-items:flex-start;gap:3px;min-width:0}
  .hdr-pill{display:inline-flex;align-items:center;border-radius:999px;
    background:var(--ghost-bg);border:1px solid var(--ghost-border);overflow:hidden;flex:0 0 auto}
  .hdr-pill .hdr-btn{background:transparent;border:0;border-right:1px solid var(--ghost-border);
    color:var(--text);width:40px;height:38px;border-radius:0;cursor:pointer;display:inline-flex;
    align-items:center;justify-content:center;padding:0;font-size:17px;line-height:1}
  .hdr-pill .hdr-btn:last-child{border-right:0}
  #refresh-btn{background:var(--ghost-bg);border:1px solid var(--ghost-border);color:var(--text);
    height:24px;padding:0 9px 0 7px;border-radius:999px;cursor:pointer;display:inline-flex;
    align-items:center;gap:5px;font-size:11px;font-weight:600;line-height:1;white-space:nowrap}
  .sync-dot{width:7px;height:7px;border-radius:50%;background:#22c55e;flex:0 0 7px;display:inline-block}
  #theme-btn{color:#f59e0b}
  :root[data-theme="light"] #theme-btn{color:var(--text)}
  #sound-btn.muted{opacity:.55}
  #doors-open{position:absolute;left:50%;top:52%;transform:translate(-50%,-50%);z-index:2;
    background:rgba(15,23,42,.85);border:2px solid rgba(255,255,255,.85);color:#fff;
    border-radius:999px;padding:14px 34px;font-size:18px;font-weight:700;cursor:pointer;
    box-shadow:0 4px 18px rgba(0,0,0,.45);transition:opacity .2s}
  #doors.open #doors-open{opacity:0;pointer-events:none}
  .magnet{position:absolute;width:54%;max-width:140px;aspect-ratio:1;object-fit:cover;background:#fff;
    padding:4px 4px 14px;border-radius:3px;box-shadow:0 3px 10px rgba(0,0,0,.45);z-index:1;
    transform:rotate(var(--rot,0deg));cursor:pointer;pointer-events:auto}
  #doors.open .magnet,#doors.gone .magnet{pointer-events:none}
  @keyframes magnetWobble{
    0%{transform:rotate(var(--rot,0deg))}
    25%{transform:rotate(calc(var(--rot,0deg) + 5deg)) scale(1.03)}
    55%{transform:rotate(calc(var(--rot,0deg) - 3.5deg))}
    80%{transform:rotate(calc(var(--rot,0deg) + 1.5deg))}
    100%{transform:rotate(var(--rot,0deg))}
  }
  .magnet.wobble{animation:magnetWobble .36s cubic-bezier(.25,.8,.25,1) both}
  @media (prefers-reduced-motion:reduce){
    #doors .door,#doors .glow,#doors-open,#fridge-light{transition:none;animation:none}
    #vapor,.freezer-head::after{display:none!important}
    .magnet.wobble{animation:none}
  }
  .magnet-grid{display:grid;grid-template-columns:repeat(3,1fr);gap:8px;margin-top:6px}
  .magnet-slot{position:relative;border:1px dashed var(--ghost-border);border-radius:12px;
    background:var(--ghost-bg);aspect-ratio:1;display:flex;align-items:center;
    justify-content:center;overflow:hidden;color:var(--text)}
  .magnet-slot.filled{border-style:solid}
  .magnet-slot img{width:100%;height:100%;object-fit:cover;display:block;cursor:pointer}
  .magnet-slot .ms-add{width:100%;height:100%;background:transparent;border:0;color:var(--muted);
    font-size:13px;font-weight:600;display:flex;flex-direction:column;align-items:center;
    justify-content:center;gap:2px;padding:6px;cursor:pointer}
  .magnet-slot .ms-badge{position:absolute;left:5px;bottom:5px;background:rgba(15,23,42,.72);
    color:#fff;font-size:11px;font-weight:700;padding:2px 6px;border-radius:6px;pointer-events:none}
  .magnet-slot .ms-del{position:absolute;top:4px;right:4px;width:24px;height:24px;padding:0;
    border-radius:999px;background:rgba(15,23,42,.78);color:#fff;border:1px solid rgba(255,255,255,.35);
    font-size:13px;line-height:1;display:flex;align-items:center;justify-content:center;cursor:pointer}
  :root{--bay-bg:rgba(15,23,42,.055);--bay-border:rgba(15,23,42,.08);
    --dc-bg:#ffffff;--dc-rim:inset 0 1px 0 rgba(255,255,255,.85);
    --dc-shadow:0 14px 28px -8px rgba(15,23,42,.18),0 4px 10px rgba(15,23,42,.08);
    --dc-border-a:.36;--dc-glow-a:.16;
    --hud-bg:rgba(255,255,255,.98);--hud-text:#0f172a;--hud-sub:#475569;
    --hud-border:rgba(15,23,42,.12);--hud-green:#16a34a;--hud-green-bg:rgba(22,163,74,.14);
    --hud-accent:var(--hud-green);--hud-accent-bg:var(--hud-green-bg);
    --hud-shadow:0 16px 38px -8px rgba(15,23,42,.22),0 4px 14px rgba(15,23,42,.08)}
  :root[data-theme="dark"]{--bay-bg:rgba(2,6,23,.48);--bay-border:rgba(255,255,255,.06);
    --dc-bg:#1c2940;--dc-rim:inset 0 1px 0 rgba(255,255,255,.14);
    --dc-shadow:0 16px 34px -8px rgba(0,0,0,.58),0 4px 12px rgba(0,0,0,.35);
    --dc-border-a:.42;--dc-glow-a:.28;
    --hud-bg:rgba(15,23,42,.97);--hud-text:#f8fafc;--hud-sub:#94a3b8;
    --hud-border:rgba(255,255,255,.18);--hud-green:#22c55e;--hud-green-bg:rgba(34,197,94,.16);
    --hud-accent:var(--hud-green);--hud-accent-bg:var(--hud-green-bg);
    --hud-shadow:0 20px 44px -10px rgba(0,0,0,.62),0 4px 14px rgba(0,0,0,.36)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]){
    --bay-bg:rgba(2,6,23,.48);--bay-border:rgba(255,255,255,.06);
    --dc-bg:#1c2940;--dc-rim:inset 0 1px 0 rgba(255,255,255,.14);
    --dc-shadow:0 16px 34px -8px rgba(0,0,0,.58),0 4px 12px rgba(0,0,0,.35);
    --dc-border-a:.42;--dc-glow-a:.28;
    --hud-bg:rgba(15,23,42,.97);--hud-text:#f8fafc;--hud-sub:#94a3b8;
    --hud-border:rgba(255,255,255,.18);--hud-green:#22c55e;--hud-green-bg:rgba(34,197,94,.16);
    --hud-accent:var(--hud-green);--hud-accent-bg:var(--hud-green-bg);
    --hud-shadow:0 20px 44px -10px rgba(0,0,0,.62),0 4px 14px rgba(0,0,0,.36)}}
  @keyframes hudPop{
    0%{opacity:0;transform:scale(.86) translateY(6px)}
    65%{opacity:1;transform:scale(1.03) translateY(0)}
    100%{opacity:1;transform:scale(1) translateY(0)}
  }
  @keyframes chkRing{from{stroke-dashoffset:145}to{stroke-dashoffset:0}}
  @keyframes chkMark{from{stroke-dashoffset:36}to{stroke-dashoffset:0}}
  @keyframes hudIcoDraw{from{stroke-dashoffset:96}to{stroke-dashoffset:0}}
  #action-hud{position:fixed;inset:0;z-index:90;display:flex;align-items:center;justify-content:center;
    padding:20px;pointer-events:none;opacity:0;visibility:hidden}
  #action-hud.show{opacity:1;visibility:visible;transition:none}
  #action-hud.fading{opacity:0;visibility:visible;transition:opacity .22s ease}
  #action-hud.hud-shop{--hud-accent:#d97706;--hud-accent-bg:rgba(217,119,6,.15)}
  #action-hud.hud-cook{--hud-accent:#ea580c;--hud-accent-bg:rgba(234,88,12,.15)}
  #action-hud.hud-used{--hud-accent:#0284c7;--hud-accent-bg:rgba(2,132,199,.15)}
  :root[data-theme="dark"] #action-hud.hud-shop{--hud-accent:#fbbf24;--hud-accent-bg:rgba(251,191,36,.16)}
  :root[data-theme="dark"] #action-hud.hud-cook{--hud-accent:#fb923c;--hud-accent-bg:rgba(251,146,60,.16)}
  :root[data-theme="dark"] #action-hud.hud-used{--hud-accent:#38bdf8;--hud-accent-bg:rgba(56,189,248,.16)}
  @media (prefers-color-scheme:dark){
    :root:not([data-theme="light"]) #action-hud.hud-shop{--hud-accent:#fbbf24;--hud-accent-bg:rgba(251,191,36,.16)}
    :root:not([data-theme="light"]) #action-hud.hud-cook{--hud-accent:#fb923c;--hud-accent-bg:rgba(251,146,60,.16)}
    :root:not([data-theme="light"]) #action-hud.hud-used{--hud-accent:#38bdf8;--hud-accent-bg:rgba(56,189,248,.16)}
  }
  #action-hud .hud-card{display:flex;flex-direction:column;align-items:center;text-align:center;
    min-width:178px;max-width:min(280px,84vw);padding:18px 24px 16px;border-radius:20px;
    background:var(--hud-bg);border:1px solid var(--hud-border);box-shadow:var(--hud-shadow)}
  #action-hud.show .hud-card{animation:hudPop .22s cubic-bezier(.22,1,.36,1) both}
  #action-hud .hud-svg{display:block;margin-bottom:10px}
  #action-hud .hud-fill{fill:var(--hud-accent-bg)}
  #action-hud .hud-ring{stroke:var(--hud-accent);stroke-dasharray:145;stroke-dashoffset:145}
  #action-hud .hud-check{stroke:var(--hud-accent);stroke-dasharray:36;stroke-dashoffset:36}
  #action-hud .hud-ico{display:none}
  #action-hud:not(.hud-shop):not(.hud-cook):not(.hud-used) .hud-ico-ok{display:inline}
  #action-hud.hud-shop .hud-ico-shop{display:inline}
  #action-hud.hud-cook .hud-ico-cook{display:inline}
  #action-hud.hud-used .hud-ico-used{display:inline}
  #action-hud .hud-ico-path{stroke:var(--hud-accent);stroke-dasharray:96;stroke-dashoffset:96}
  #action-hud .hud-ico-dot{fill:var(--hud-accent);opacity:0}
  #action-hud.show .hud-ring{animation:chkRing .24s cubic-bezier(.33,1,.68,1) forwards}
  #action-hud.show .hud-check{animation:chkMark .18s cubic-bezier(.22,1,.36,1) .12s forwards}
  #action-hud.show .hud-ico-path{animation:hudIcoDraw .24s cubic-bezier(.22,1,.36,1) .10s forwards}
  #action-hud.show .hud-ico-dot{opacity:1;transition:opacity .15s ease .22s}
  #action-hud .hud-title{font-size:16px;font-weight:800;letter-spacing:-0.015em;color:var(--hud-text);line-height:1.2}
  #action-hud .hud-sub{font-size:12.5px;font-weight:600;color:var(--hud-sub);margin-top:4px;
    max-width:100%;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
  #action-hud .hud-sub:empty{display:none}
  @keyframes cardLift{from{opacity:.82;transform:translateY(4px) scale(.99)}to{opacity:1;transform:translateY(0) scale(1)}}
  @keyframes borderSweep{
    0%{opacity:0;transform:translate3d(-115%,-40%,0) rotate(18deg)}
    22%{opacity:.85}
    75%{opacity:.45}
    100%{opacity:0;transform:translate3d(135%,35%,0) rotate(18deg)}
  }
  .detail-bay{position:relative;z-index:12;margin:10px 0 12px;padding:10px 10px 12px;border-radius:20px;
    background:var(--bay-bg);border:1px solid var(--bay-border)}
  .detail-bay>.shelf-tray{position:relative;width:100%;background:var(--dc-bg);
    padding-left:18px;border-radius:16px;overflow:visible;
    border:1.5px solid rgba(var(--item-accent-rgb,56,189,248),var(--dc-border-a));
    box-shadow:var(--dc-rim),var(--dc-shadow),0 0 26px -6px rgba(var(--item-accent-rgb,56,189,248),var(--dc-glow-a))}
  .detail-bay>.shelf-tray::before{content:'';position:absolute;left:4px;top:14px;bottom:14px;width:3px;
    border-radius:999px;background:var(--item-accent,#38bdf8);pointer-events:none;z-index:3}
  .detail-bay>.shelf-tray.dc-lift{animation:cardLift .18s cubic-bezier(.22,1,.36,1) both}
  .dc-sweep{position:absolute;inset:0;border-radius:inherit;overflow:hidden;pointer-events:none;z-index:2}
  .dc-sweep::after{content:'';position:absolute;top:-35%;left:-20%;width:58%;height:170%;opacity:0;pointer-events:none;
    background:linear-gradient(105deg,transparent 0%,rgba(255,255,255,.04) 30%,rgba(var(--item-accent-rgb,56,189,248),.34) 48%,rgba(255,255,255,.46) 53%,transparent 74%)}
  .shelf-tray.dc-sweep-on .dc-sweep::after{animation:borderSweep .55s ease-out both}
  @media (prefers-reduced-motion:reduce){
    #action-hud{transition:none}
    #action-hud.show .hud-card,#action-hud.show .hud-ring,#action-hud.show .hud-check,#action-hud.show .hud-ico-path{animation:none}
    #action-hud.show .hud-ring,#action-hud.show .hud-check,#action-hud.show .hud-ico-path{stroke-dashoffset:0}
    #action-hud.show .hud-ico-dot{opacity:1;transition:none}
    .detail-bay>.shelf-tray.dc-lift,.shelf-tray.dc-sweep-on .dc-sweep::after{animation:none}
  }
  .tip-wrap{position:relative;display:flex;flex:1;min-width:0}
  .tip-wrap .photo-btn{width:100%}
  .info-pair{position:relative;display:inline-flex;align-items:center;max-width:100%}
  .chips .info-pair{margin-right:4px}
  .chips.has-tips{margin-top:12px;gap:12px 10px}
  .expand-row{display:flex;align-items:center;gap:6px}
  .expand-row .expand-head{flex:1;width:auto}
  .info-btn,.actions .info-btn{width:22px;height:22px;flex:0 0 22px;padding:0;border-radius:999px;
    background:var(--input);color:var(--muted);border:1px solid var(--ghost-border);
    font-size:12px;font-weight:700;font-style:italic;font-family:Georgia,serif;
    display:inline-flex;align-items:center;justify-content:center;line-height:1;cursor:pointer}
  .info-btn.on,.actions .info-btn.on{background:var(--accent);color:#fff;border-color:var(--accent)}
  .tip-wrap .info-btn,.info-pair .info-btn{position:absolute;top:-8px;right:-6px;z-index:2}
  #info-tip{position:fixed;left:50%;transform:translateX(-50%);bottom:calc(92px + env(safe-area-inset-bottom));
    z-index:55;background:#1e293b;color:#f8fafc;border:1px solid rgba(255,255,255,.18);
    border-radius:14px;padding:12px 14px;display:none;gap:10px;align-items:flex-start;
    width:min(360px,92vw);max-width:92vw}
  #info-tip .it-body{flex:1;min-width:0}
  #info-tip .it-title{font-weight:700;font-size:14px;margin-bottom:3px;color:#fff}
  #info-tip .it-text{font-size:13px;line-height:1.4;color:#e2e8f0}
  #info-tip .it-close{width:26px;height:26px;flex:0 0 26px;padding:0;border-radius:999px;
    background:rgba(255,255,255,.14);color:#fff;border:0;font-size:13px;line-height:1;
    display:inline-flex;align-items:center;justify-content:center;cursor:pointer}
  ::selection{background:color-mix(in srgb,var(--accent) 24%,transparent)}
  input,textarea{caret-color:var(--accent)}
  :focus-visible{outline:2px solid var(--accent);outline-offset:2px}
  header h1{letter-spacing:-0.02em}
  .voice-bar{display:flex;align-items:center;gap:6px;margin-bottom:10px}
  .voice-bar input{flex:1;min-width:0;font-size:15px;padding:9px 10px;height:44px}
  .voice-btn{width:44px;height:44px;flex:0 0 44px;padding:0;border-radius:11px;
    background:var(--soft);color:var(--accent-hi);border:1px solid color-mix(in srgb,var(--accent-hi) 35%,transparent);
    display:inline-flex;align-items:center;justify-content:center;cursor:pointer}
  .voice-btn.listening{background:#dc2626;color:#fff;border-color:#dc2626}
  .voice-fill{flex:0 0 auto;font-size:14px;padding:0 14px;height:44px;white-space:nowrap}
  #voice-status{font-size:12px;color:var(--muted);margin:-4px 0 8px 2px;display:none}
  .inv-toolbar{position:relative;display:flex;align-items:center;gap:8px;margin-bottom:10px}
  .search-wrap{position:relative;flex:1;min-width:0;display:flex;align-items:center}
  .search-ico{position:absolute;left:13px;color:var(--muted);pointer-events:none;display:inline-flex;align-items:center}
  .search-wrap #search{width:100%;height:44px;border-radius:999px;padding:0 74px 0 38px;margin-bottom:0;
    font-size:15px;border:1px solid var(--ghost-border);background:var(--input)}
  .search-clear{position:absolute;right:44px;width:26px;height:26px;padding:0;border-radius:999px;
    background:var(--ghost-bg);color:var(--muted);border:0;font-size:12px;line-height:1;
    display:none;align-items:center;justify-content:center;cursor:pointer}
  .search-clear.on{display:inline-flex}
  .search-wrap #search-voice-btn{position:absolute;right:5px;width:34px;height:34px;flex:0 0 34px;
    border-radius:999px;padding:0}
  .inv-ctl-pill{display:inline-flex;align-items:center;border-radius:999px;height:44px;
    background:var(--card);border:1px solid var(--ghost-border);overflow:hidden;flex:0 0 auto}
  .inv-ctl-pill button{width:42px;height:42px;padding:0;border:0;border-radius:0;
    background:transparent;color:var(--text);display:inline-flex;align-items:center;
    justify-content:center;cursor:pointer;border-right:1px solid var(--ghost-border)}
  .inv-ctl-pill button:last-child{border-right:0}
  .inv-ctl-pill button.on{background:var(--soft);color:var(--accent-hi)}
  .search-suggest{position:absolute;left:0;right:0;top:50px;z-index:28;display:none;
    background:var(--pop);border:1px solid var(--ghost-border);border-radius:16px;padding:10px 12px}
  .search-suggest.open{display:block}
  .ss-row{display:flex;align-items:center;gap:6px;flex-wrap:wrap}
  .ss-lbl{font-size:11px;font-weight:800;letter-spacing:.04em;color:var(--muted);margin-right:2px}
  .ss-chip{padding:6px 11px;border-radius:999px;font-size:13px;font-weight:600;min-height:32px;
    background:var(--ghost-bg);color:var(--text);border:1px solid var(--ghost-border);cursor:pointer}
  .ss-chip.voice{background:var(--soft);color:var(--accent-hi);border-color:color-mix(in srgb,var(--accent-hi) 45%,transparent)}
  .sort-popover{position:absolute;right:0;top:50px;width:min(360px,100%);z-index:29;display:none;
    background:var(--pop);border:1px solid var(--ghost-border);border-radius:18px;padding:12px}
  .sort-popover.open{display:block}
  .ai-sort-card{border-radius:14px;padding:11px;margin-bottom:12px;
    border:1.5px solid #6366f1;
    background:linear-gradient(135deg,rgba(99,102,241,.13),rgba(6,182,212,.13))}
  .ai-sort-head{display:flex;align-items:center;justify-content:space-between;margin-bottom:8px}
  .ai-sort-title{font-size:14px;font-weight:800;color:var(--text);display:inline-flex;align-items:center;gap:5px}
  .ai-badge{font-size:10px;font-weight:800;letter-spacing:.05em;padding:2px 8px;border-radius:999px;
    color:#fff;background:linear-gradient(90deg,#6366f1,#06b6d4)}
  .ai-sort-row{display:flex;gap:6px;align-items:center}
  .ai-sort-row input{flex:1;min-width:0;height:38px;border-radius:999px;font-size:13px;padding:0 12px;
    border:1px solid rgba(99,102,241,.45);background:var(--input);color:var(--text)}
  .ai-go-btn{height:38px;padding:0 14px;border-radius:999px;font-size:13px;font-weight:700;
    color:#fff;border:0;background:linear-gradient(135deg,#6366f1,#06b6d4);flex:0 0 auto}
  .ai-presets{display:flex;flex-wrap:wrap;gap:6px;margin-top:8px}
  .ai-preset{padding:5px 10px;border-radius:999px;font-size:12px;font-weight:600;
    background:var(--input);color:#4338ca;border:1px solid rgba(99,102,241,.28);cursor:pointer}
  :root[data-theme="dark"] .ai-preset{color:#c7d2fe;background:rgba(15,23,42,.72);border-color:rgba(129,140,248,.38)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .ai-preset{color:#c7d2fe;background:rgba(15,23,42,.72);border-color:rgba(129,140,248,.38)}}
  .sp-sec{margin-bottom:10px}
  .sp-lbl{font-size:11px;font-weight:800;letter-spacing:.05em;color:var(--muted);margin-bottom:6px;text-transform:uppercase}
  .sp-pills{display:flex;flex-wrap:wrap;gap:6px}
  .sp-pill{padding:6px 11px;border-radius:999px;font-size:12.5px;font-weight:600;min-height:32px;
    background:var(--ghost-bg);color:var(--text);border:1px solid var(--ghost-border);cursor:pointer}
  .sp-pill.on{background:var(--accent);color:#fff;border-color:var(--accent)}
  .sp-pill.sp-cook{border-color:rgba(234,179,8,.48)}
  .sp-pill.sp-cook.on{background:#d97706;color:#fff;border-color:#d97706}
  .sp-foot{display:flex;align-items:center;justify-content:space-between;padding-top:9px;
    border-top:1px solid var(--border);font-size:12.5px;color:var(--muted)}
  .sp-reset{background:transparent;border:0;color:var(--accent-hi);font-size:12.5px;font-weight:700;padding:4px 6px}
  .ai-active-bar{display:none;align-items:center;justify-content:space-between;gap:8px;
    padding:8px 12px;border-radius:12px;margin-bottom:10px;font-size:12.5px;font-weight:600;
    background:linear-gradient(135deg,rgba(99,102,241,.14),rgba(6,182,212,.14));
    border:1px solid rgba(99,102,241,.42);color:var(--text)}
  .ai-active-bar.on{display:flex}
  .ai-active-bar button{padding:4px 10px;font-size:12px;border-radius:999px;flex:0 0 auto}
  .draft-flash{background:color-mix(in srgb,var(--accent) 16%,var(--input))!important;
    border-color:var(--accent)!important;transition:background .3s ease,border-color .3s ease}
  #door-hud{position:absolute;left:50%;top:calc(14px + env(safe-area-inset-top));transform:translateX(-50%);z-index:2;
    min-width:182px;padding:9px 16px;border-radius:14px;text-align:center;
    background:linear-gradient(180deg,rgba(15,23,42,.92),rgba(30,41,59,.88));
    border:1px solid rgba(186,230,253,.42);color:#e0f2fe;
    transition:opacity .2s ease,transform .14s ease;cursor:pointer;pointer-events:auto}
  #door-hud:active{transform:translateX(-50%) scale(.97)}
  #door-hud .dh-temp{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:17px;
    font-weight:700;letter-spacing:.6px;color:#bae6fd;font-variant-numeric:tabular-nums;
    display:inline-flex;align-items:center;gap:6px}
  #door-hud .dh-dot{width:6px;height:6px;border-radius:50%;background:#38bdf8;display:inline-block}
  #door-hud .dh-meta{font-size:12px;color:#cbd5e1;margin-top:3px;font-weight:600;font-variant-numeric:tabular-nums}
  #door-hud .dh-alert{display:inline-block;margin-top:5px;padding:2px 9px;border-radius:999px;
    font-size:11px;font-weight:700;background:rgba(249,115,22,.28);color:#fed7aa;
    border:1px solid rgba(251,146,60,.5)}
  #door-hud .dh-alert.exp{background:rgba(220,38,38,.34);color:#fecaca;border-color:rgba(248,113,113,.55)}
  #doors.open #door-hud,#doors.open #door-note{opacity:0;pointer-events:none}
  #door-note{position:absolute;left:50%;bottom:calc(20px + env(safe-area-inset-bottom));transform:translateX(-50%) rotate(-1.5deg);z-index:2;
    max-width:74vw;min-width:154px;padding:10px 14px;border-radius:4px 4px 12px 4px;
    background:linear-gradient(180deg,#fef08a,#fde047);color:#422006;
    border:1px solid #eab308;border-top:4px solid #ca8a04;font-size:13px;font-weight:600;
    line-height:1.35;text-align:left;cursor:pointer;transition:opacity .2s ease,transform .15s ease}
  #door-note:active{transform:translateX(-50%) rotate(0deg) scale(.97)}
  #door-note .dn-lbl{display:block;font-size:10px;text-transform:uppercase;letter-spacing:.6px;
    color:#854d0e;margin-bottom:2px}
  .view-seg{display:flex;gap:4px;padding:3px;border-radius:12px;margin:0 0 8px;
    background:var(--card);border:1px solid var(--border)}
  .view-seg button{flex:1;padding:8px 10px;font-size:13px;font-weight:700;border-radius:9px;
    background:transparent;color:var(--muted);border:0;display:inline-flex;align-items:center;
    justify-content:center;gap:6px;min-height:38px}
  .view-seg button.on{background:var(--accent);color:#fff}
  .cook-card{padding:10px 14px;margin-bottom:10px}
  .fridge-cab{position:relative;border-radius:18px;overflow:hidden;margin-bottom:12px;
    border:2px solid rgba(148,163,184,.55);
    background:linear-gradient(180deg,rgba(240,249,255,.97),rgba(248,250,252,.95) 52%,rgba(226,232,240,.93))}
  :root[data-theme="dark"] .fridge-cab{border-color:rgba(148,163,184,.32);
    background:linear-gradient(180deg,rgba(20,33,54,.96),rgba(15,23,42,.96) 55%,rgba(11,17,32,.97))}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .fridge-cab{
    border-color:rgba(148,163,184,.32);
    background:linear-gradient(180deg,rgba(20,33,54,.96),rgba(15,23,42,.96) 55%,rgba(11,17,32,.97))}}
  .fridge-led{height:8px;width:100%;
    background:radial-gradient(ellipse 68% 100% at 50% 0%,rgba(255,255,255,.98),rgba(186,230,253,.45) 58%,transparent 100%);
    border-bottom:1px solid rgba(186,230,253,.45)}
  :root[data-theme="dark"] .fridge-led{
    background:radial-gradient(ellipse 68% 100% at 50% 0%,rgba(224,242,254,.75),rgba(56,189,248,.22) 60%,transparent 100%);
    border-bottom-color:rgba(56,189,248,.22)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .fridge-led{
    background:radial-gradient(ellipse 68% 100% at 50% 0%,rgba(224,242,254,.75),rgba(56,189,248,.22) 60%,transparent 100%);
    border-bottom-color:rgba(56,189,248,.22)}}
  .fzone{padding:10px 10px 12px;border-bottom:1px solid rgba(148,163,184,.32)}
  .fzone:last-child{border-bottom:0}
  .fzone-freezer{background:linear-gradient(180deg,rgba(186,230,253,.34),rgba(224,242,254,.16))}
  .fzone-crisper{background:linear-gradient(180deg,rgba(220,252,231,.34),rgba(209,250,229,.16))}
  .fzone-door{background:linear-gradient(180deg,rgba(226,232,240,.34),rgba(241,245,249,.18))}
  .fzone-legacy{background:linear-gradient(180deg,rgba(254,243,199,.32),rgba(254,249,195,.14))}
  .fzone-freezer .fzone-tag{color:#0369a1}
  .fzone-crisper .fzone-tag{color:#15803d}
  .fzone-door .fzone-tag{color:#475569}
  .fzone-legacy .fzone-tag{color:#b45309}
  :root[data-theme="dark"] .fzone-freezer{background:linear-gradient(180deg,rgba(56,189,248,.16),rgba(14,165,233,.06))}
  :root[data-theme="dark"] .fzone-crisper{background:linear-gradient(180deg,rgba(34,197,94,.13),rgba(16,185,129,.05))}
  :root[data-theme="dark"] .fzone-door{background:linear-gradient(180deg,rgba(148,163,184,.14),rgba(51,65,85,.08))}
  :root[data-theme="dark"] .fzone-legacy{background:linear-gradient(180deg,rgba(245,158,11,.14),rgba(180,83,9,.06))}
  :root[data-theme="dark"] .fzone-freezer .fzone-tag{color:#bae6fd}
  :root[data-theme="dark"] .fzone-crisper .fzone-tag{color:#86efac}
  :root[data-theme="dark"] .fzone-door .fzone-tag{color:#cbd5e1}
  :root[data-theme="dark"] .fzone-legacy .fzone-tag{color:#fcd34d}
  @media (prefers-color-scheme:dark){
    :root:not([data-theme="light"]) .fzone-freezer{background:linear-gradient(180deg,rgba(56,189,248,.16),rgba(14,165,233,.06))}
    :root:not([data-theme="light"]) .fzone-crisper{background:linear-gradient(180deg,rgba(34,197,94,.13),rgba(16,185,129,.05))}
    :root:not([data-theme="light"]) .fzone-door{background:linear-gradient(180deg,rgba(148,163,184,.14),rgba(51,65,85,.08))}
    :root:not([data-theme="light"]) .fzone-legacy{background:linear-gradient(180deg,rgba(245,158,11,.14),rgba(180,83,9,.06))}
    :root:not([data-theme="light"]) .fzone-freezer .fzone-tag{color:#bae6fd}
    :root:not([data-theme="light"]) .fzone-crisper .fzone-tag{color:#86efac}
    :root:not([data-theme="light"]) .fzone-door .fzone-tag{color:#cbd5e1}
    :root:not([data-theme="light"]) .fzone-legacy .fzone-tag{color:#fcd34d}
  }
  .fzone-bar{display:flex;align-items:center;gap:6px}
  .fzone-head{flex:1;display:flex;align-items:center;justify-content:space-between;
    background:transparent;border:0;padding:4px 4px 6px;font-size:14px;font-weight:800;
    letter-spacing:-0.015em;color:var(--text);cursor:pointer;text-align:left;min-width:0}
  .fzone-title{display:inline-flex;align-items:center;gap:6px;min-width:0;flex-wrap:wrap}
  .fzone-ico{width:28px;height:28px;flex:0 0 28px;border-radius:9px;display:inline-flex;
    align-items:center;justify-content:center;font-size:15px;line-height:1;
    background:rgba(59,130,246,.16)}
  .fzone-freezer .fzone-ico{background:rgba(14,165,233,.20)}
  .fzone-crisper .fzone-ico{background:rgba(34,197,94,.20)}
  .fzone-door .fzone-ico{background:rgba(139,92,246,.20)}
  .fzone-legacy .fzone-ico{background:rgba(245,158,11,.20)}
  .fzone-cnt{display:inline-flex;align-items:center;justify-content:center;min-width:22px;height:22px;
    padding:0 6px;border-radius:999px;font-size:11px;font-weight:700;
    background:var(--ghost-bg);color:var(--text);font-variant-numeric:tabular-nums}
  .fzone-tag{font-size:11.5px;font-weight:600;color:var(--muted)}
  .fzone-hint{font-size:11px;font-weight:500;color:var(--muted);margin-left:auto;margin-right:6px;white-space:nowrap}
  .fzone-add{width:30px;height:30px;flex:0 0 30px;padding:0;border-radius:999px;
    background:var(--ghost-bg);color:var(--text);border:1px solid var(--ghost-border);
    font-size:16px;font-weight:700;line-height:1;display:inline-flex;align-items:center;justify-content:center}
  .list-stack{display:flex;flex-direction:column;gap:8px;margin-top:8px}
  .list-row{display:flex;align-items:center;gap:10px;padding:10px 11px;border-radius:14px;
    background:var(--card);border:1px solid var(--border);cursor:pointer;
    transition:transform .14s ease,opacity .18s ease,border-color .15s ease}
  .list-row:active{transform:scale(.98)}
  .list-row.in-plan{border-color:rgba(234,179,8,.55);background:color-mix(in srgb,rgba(234,179,8,.10) 45%,var(--card))}
  .list-row.cooked{background:rgba(249,115,22,.10);border-color:rgba(234,88,12,.42)}
  .list-row.expired-item{border:1.5px solid rgba(220,38,38,.6);background:rgba(220,38,38,.10)}
  .list-row.item-leave{opacity:0;transform:translateX(20px);pointer-events:none}
  .list-row .lr-grow{flex:1;min-width:0;display:flex;flex-direction:column;gap:4px}
  .list-row .lr-name{font-size:15px;font-weight:700;line-height:1.22;color:var(--text);overflow-wrap:anywhere}
  .list-row .st-exp-pill{font-size:11.5px;padding:2px 9px}
  .list-detail-card{display:flex;gap:10px;align-items:stretch}
  .list-detail-card>.shelf-tray{grid-column:auto;flex:1;width:100%}
  .list-detail-card .ld-thumb{display:flex;align-items:flex-start;padding-top:2px}
  .drawer-grip{width:54px;height:5px;border-radius:999px;margin:0 auto 6px;
    background:rgba(100,116,139,.35)}
  .shelf-block{margin-top:6px}
  .shelf-grid{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:8px;align-items:stretch;padding:0 2px}
  .shelf-grid.cols-2{grid-template-columns:repeat(2,minmax(0,1fr))}
  .shelf-ledge{height:7px;margin-top:4px;border-radius:4px;
    border-top:1px solid rgba(255,255,255,.88);border-bottom:1px solid rgba(100,116,139,.25);
    background:linear-gradient(180deg,rgba(255,255,255,.82),rgba(186,230,253,.42) 55%,rgba(148,163,184,.22))}
  :root[data-theme="dark"] .shelf-ledge{border-top-color:rgba(224,242,254,.32);border-bottom-color:rgba(15,23,42,.55);
    background:linear-gradient(180deg,rgba(224,242,254,.24),rgba(56,189,248,.14) 55%,rgba(15,23,42,.3))}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .shelf-ledge{
    border-top-color:rgba(224,242,254,.32);border-bottom-color:rgba(15,23,42,.55);
    background:linear-gradient(180deg,rgba(224,242,254,.24),rgba(56,189,248,.14) 55%,rgba(15,23,42,.3))}}
  .door-rail{height:6px;margin-top:4px;border-radius:999px;
    border:1px solid rgba(148,163,184,.42);
    background:linear-gradient(90deg,rgba(255,255,255,.55),rgba(203,213,225,.7),rgba(255,255,255,.55))}
  .shelf-item{position:relative;display:flex;flex-direction:column;align-items:center;
    justify-content:space-between;text-align:center;min-height:112px;
    gap:4px;padding:8px 5px 7px;border-radius:12px;background:var(--card);
    border:1px solid var(--border);cursor:pointer;min-width:0;
    transition:transform .14s ease,opacity .18s ease,border-color .15s ease}
  .shelf-item:active{transform:scale(.96)}
  .shelf-item.in-plan{border-color:rgba(234,179,8,.55);background:color-mix(in srgb,rgba(234,179,8,.10) 45%,var(--card))}
  .shelf-item.sel{border:2px solid var(--accent);background:var(--input)}
  .shelf-item.item-leave{opacity:0;transform:scale(.88);pointer-events:none}
  .shelf-item.cooked{background:rgba(249,115,22,.10);border:1px solid rgba(234,88,12,.42)}
  .shelf-item.expired-item{border:2px solid #dc2626;background:rgba(220,38,38,.12)}
  .shelf-item .si-cooked{position:absolute;top:4px;right:4px;font-size:11px;line-height:1}
  .shelf-item .si-name{font-size:12px;font-weight:700;line-height:1.22;color:var(--text);
    display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden;
    overflow-wrap:anywhere;width:100%}
  .shelf-item .si-qty{font-size:11px;font-weight:700;color:var(--muted);white-space:nowrap;
    overflow:hidden;text-overflow:ellipsis;max-width:100%;font-variant-numeric:tabular-nums}
  .shelf-item .si-exp{font-size:10px;font-weight:700;padding:2px 7px;border-radius:999px;
    background:#e0f2fe;color:#075985;white-space:nowrap;font-variant-numeric:tabular-nums}
  .shelf-item .si-exp.soon{background:#ffedd5;color:#c2410c}
  .shelf-item .si-exp.expired{background:#dc2626;color:#fff}
  .detail-full{position:relative;z-index:12;width:100%}
  .detail-block{position:relative;z-index:12;padding:0 2px}
  .shelf-tray{width:100%;margin:0;padding:12px 13px;border-radius:16px;background:var(--input);
    border:1.5px solid var(--accent);display:flex;flex-direction:column;justify-content:space-between;gap:10px;min-width:0;
    transition:opacity .15s ease,transform .15s ease}
  .shelf-tray .st-top{display:flex;align-items:center;gap:12px;width:100%;min-width:0}
  .shelf-tray .st-hero-ico{flex:0 0 68px;width:68px;height:68px;display:flex;align-items:center;justify-content:center}
  .shelf-tray .st-hero-ico .thumb,.shelf-tray .st-hero-ico .thumb-emoji{width:68px;height:68px;flex:0 0 68px;border-radius:16px}
  .shelf-tray .st-hero-ico .thumb-emoji{font-size:36px}
  .shelf-tray .st-right-col{flex:1;min-width:0;display:flex;flex-direction:column;gap:7px}
  .shelf-tray .st-head{display:flex;align-items:center;justify-content:space-between;gap:8px;min-width:0}
  .shelf-tray .st-name{font-size:16px;font-weight:800;line-height:1.2;overflow-wrap:anywhere;min-width:0;flex:1}
  .shelf-tray .st-head-btns{display:inline-flex;align-items:center;gap:6px;flex:0 0 auto}
  .shelf-tray .st-ico-btn,.shelf-tray .st-close{width:30px;height:30px;flex:0 0 30px;padding:0;border-radius:999px;
    background:var(--ghost-bg);color:var(--text);border:1px solid var(--ghost-border);font-size:14px;line-height:1;
    display:inline-flex;align-items:center;justify-content:center;cursor:pointer}
  .shelf-tray .st-close{color:var(--muted)}
  .shelf-tray .cooked-badge,.list-row .cooked-badge{background:rgba(249,115,22,.16);color:#c2410c;
    border:1px solid rgba(249,115,22,.45);font-size:11px;font-weight:700;border-radius:999px;
    padding:2px 8px;margin-left:6px;vertical-align:1px}
  :root[data-theme="dark"] .shelf-tray .cooked-badge,:root[data-theme="dark"] .list-row .cooked-badge{
    background:rgba(249,115,22,.18);color:#fdba74;border-color:rgba(249,115,22,.48)}
  @media (prefers-color-scheme:dark){
    :root:not([data-theme="light"]) .shelf-tray .cooked-badge,:root:not([data-theme="light"]) .list-row .cooked-badge{
      background:rgba(249,115,22,.18);color:#fdba74;border-color:rgba(249,115,22,.48)}
  }
  .shelf-tray .st-exp{display:flex;align-items:center;flex-wrap:wrap;gap:5px 8px;font-size:12px;line-height:1.25}
  .shelf-tray .st-exp-pill,.st-exp-pill{display:inline-flex;align-items:center;gap:5px;padding:3px 9px;border-radius:999px;
    font-size:12px;font-weight:700;background:#e0f2fe;color:#075985;border:1px solid rgba(2,132,199,.28);
    white-space:nowrap;max-width:100%;overflow:hidden;text-overflow:ellipsis;vertical-align:middle}
  .shelf-tray .st-exp-pill.soon,.st-exp-pill.soon{background:#fff7ed;color:#b45309;border-color:rgba(245,158,11,.45)}
  .shelf-tray .st-exp-pill.expired,.st-exp-pill.expired{background:#fef2f2;color:#b91c1c;border-color:rgba(220,38,38,.45)}
  .shelf-tray .st-exp-pill.none,.st-exp-pill.none{background:var(--ghost-bg);color:var(--muted);border-color:var(--ghost-border)}
  :root[data-theme="dark"] .shelf-tray .st-exp-pill,:root[data-theme="dark"] .st-exp-pill{background:rgba(14,165,233,.18);color:#bae6fd;border-color:rgba(56,189,248,.38)}
  :root[data-theme="dark"] .shelf-tray .st-exp-pill.soon,:root[data-theme="dark"] .st-exp-pill.soon{background:rgba(245,158,11,.18);color:#fde68a;border-color:rgba(245,158,11,.45)}
  :root[data-theme="dark"] .shelf-tray .st-exp-pill.expired,:root[data-theme="dark"] .st-exp-pill.expired{background:rgba(220,38,38,.24);color:#fecaca;border-color:rgba(248,113,113,.45)}
  @media (prefers-color-scheme:dark){
    :root:not([data-theme="light"]) .shelf-tray .st-exp-pill,:root:not([data-theme="light"]) .st-exp-pill{background:rgba(14,165,233,.18);color:#bae6fd;border-color:rgba(56,189,248,.38)}
    :root:not([data-theme="light"]) .shelf-tray .st-exp-pill.soon,:root:not([data-theme="light"]) .st-exp-pill.soon{background:rgba(245,158,11,.18);color:#fde68a;border-color:rgba(245,158,11,.45)}
    :root:not([data-theme="light"]) .shelf-tray .st-exp-pill.expired,:root:not([data-theme="light"]) .st-exp-pill.expired{background:rgba(220,38,38,.24);color:#fecaca;border-color:rgba(248,113,113,.45)}
  }
  .st-added-wrap{position:relative;display:inline-flex;align-items:center}
  .st-added-btn{background:transparent;border:0;padding:1px 0;color:var(--muted);font-size:12px;font-weight:600;
    display:inline-flex;align-items:center;gap:4px;cursor:pointer}
  .st-added-btn span{text-decoration:underline;text-decoration-style:dotted;text-underline-offset:2px}
  .st-added-pop{display:none;position:absolute;left:0;top:calc(100% + 4px);z-index:12;white-space:nowrap;
    padding:6px 11px;border-radius:10px;background:var(--pop);color:var(--text);
    border:1px solid var(--ghost-border);font-size:12.5px;font-weight:500}
  .st-added-wrap.open .st-added-pop,.st-added-wrap:hover .st-added-pop{display:block}
  .st-mid-row{display:flex;align-items:center;justify-content:flex-start;gap:6px;width:100%;flex-wrap:wrap}
  .st-plan-wrap{position:relative;display:inline-flex}
  .st-plan-btn{height:32px;padding:0 11px;border-radius:999px;font-size:12.5px;font-weight:600;
    background:var(--ghost-bg);color:var(--text);border:1px solid var(--ghost-border);
    display:inline-flex;align-items:center;gap:5px;cursor:pointer;white-space:nowrap}
  .st-plan-btn.planned{background:rgba(234,179,8,.18);color:#a16207;border-color:rgba(234,179,8,.55)}
  :root[data-theme="dark"] .st-plan-btn.planned{background:rgba(234,179,8,.16);color:#fde047;border-color:rgba(250,204,21,.45)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .st-plan-btn.planned{background:rgba(234,179,8,.16);color:#fde047;border-color:rgba(250,204,21,.45)}}
  .st-plan-pop{display:none;position:absolute;right:0;top:calc(100% + 5px);z-index:16;width:258px;max-width:calc(100vw - 36px);
    padding:10px;border-radius:12px;background:var(--pop);border:1px solid rgba(234,179,8,.55);
    flex-direction:column;gap:8px}
  .st-plan-wrap.open .st-plan-pop{display:flex}
  .st-plan-pop-lbl{font-size:12px;font-weight:700;color:var(--text)}
  .st-plan-pop-row{display:flex;align-items:center;gap:6px}
  .st-plan-pop input{width:76px;height:34px;font-size:14px;padding:4px 8px;border-radius:8px}
  .st-plan-pop select,.st-plan-pop .plan-new-in{width:100%;height:34px;font-size:13.5px;padding:4px 9px;border-radius:8px;
    border:1px solid var(--ghost-border);background:var(--input);color:var(--text);box-sizing:border-box}
  .st-plan-pop-unit{font-size:12px;color:var(--muted);font-weight:600}
  .st-plan-pop-acts{display:flex;gap:6px;align-items:center;justify-content:flex-end}
  .st-plan-pop-acts button{font-size:12px;padding:5px 10px;border-radius:999px;min-height:28px}
  .qty-plan-num{color:#b45309;font-weight:800}
  :root[data-theme="dark"] .qty-plan-num{color:#fde047}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .qty-plan-num{color:#fde047}}
  .ie-form{display:flex;flex-direction:column;gap:7px}
  .ie-row{display:flex;gap:6px;flex-wrap:wrap}
  .ie-field{display:flex;flex-direction:column;gap:3px;flex:1;min-width:92px}
  .ie-field label{font-size:11px;font-weight:700;color:var(--muted);padding-left:2px}
  .ie-form input,.ie-form select{height:38px;font-size:14px;padding:6px 10px;border-radius:10px;
    border:1px solid var(--ghost-border);background:var(--input);color:var(--text);width:100%;box-sizing:border-box}
  .ie-chips{display:flex;gap:5px;flex-wrap:wrap;margin-top:10px;position:relative;z-index:1}
  .ie-chips button{font-size:11.5px;padding:4px 9px;min-height:26px;border-radius:999px}
  .ie-tools{display:flex;gap:6px;flex-wrap:wrap;align-items:center}
  .ie-tools button{font-size:12px;padding:5px 10px;min-height:28px;border-radius:999px}
  .ie-acts{display:flex;gap:8px;align-items:center;padding-top:4px;border-top:1px solid var(--border)}
  .ie-acts .ie-save{flex:1;border-radius:999px;font-size:13px;font-weight:700;min-height:34px;padding:6px 14px}
  .ie-acts .ie-cancel{flex:0 0 auto;border-radius:999px;font-size:13px;font-weight:600;min-height:34px;padding:6px 14px}
  .plan-note-wrap{position:relative;display:inline-flex;align-items:center;vertical-align:middle}
  .plan-note-btn{width:22px;height:22px;flex:0 0 22px;padding:0;border-radius:999px;
    background:rgba(234,179,8,.20);color:#a16207;border:1px solid rgba(234,179,8,.55);
    display:inline-flex;align-items:center;justify-content:center;cursor:pointer;line-height:1}
  :root[data-theme="dark"] .plan-note-btn{background:rgba(234,179,8,.18);color:#facc15;border-color:rgba(250,204,21,.52)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .plan-note-btn{background:rgba(234,179,8,.18);color:#facc15;border-color:rgba(250,204,21,.52)}}
  .plan-note-pop{display:none;position:absolute;right:0;bottom:calc(100% + 6px);z-index:18;width:210px;
    padding:7px 10px;border-radius:10px;background:var(--pop);color:var(--text);
    border:1px solid rgba(234,179,8,.55);font-size:12px;font-weight:500;line-height:1.35;text-align:left;white-space:normal}
  .plan-note-wrap.left-pop .plan-note-pop{left:0;right:auto}
  .plan-note-wrap.open .plan-note-pop,.plan-note-wrap:hover .plan-note-pop{display:block}
  .shelf-item .si-plan-note{position:absolute;top:4px;left:4px;z-index:3}
  .lr-qty-col{display:inline-flex;align-items:center;gap:6px;flex:0 0 auto}
  .st-stepper{display:inline-flex;align-items:center;border-radius:999px;height:32px;
    border:1px solid var(--ghost-border);background:var(--ghost-bg);overflow:hidden}
  .st-stepper button{width:30px;height:30px;padding:0;border:0;border-radius:0;background:transparent;
    color:var(--text);font-size:16px;font-weight:700;display:inline-flex;align-items:center;justify-content:center}
  .st-stepper .qty{padding:0 10px;min-width:44px;font-size:13px;font-weight:700;text-align:center;
    border-left:1px solid var(--ghost-border);border-right:1px solid var(--ghost-border);line-height:30px}
  .st-move-wrap{position:relative;display:inline-flex}
  .st-move-trigger{height:32px;padding:0 13px;border-radius:999px;font-size:12.5px;font-weight:600;
    background:var(--ghost-bg);color:var(--text);border:1px solid var(--ghost-border);
    display:inline-flex;align-items:center;gap:5px;cursor:pointer}
  .st-move-menu{display:none;position:absolute;right:0;top:calc(100% + 5px);z-index:14;min-width:144px;
    padding:6px;border-radius:12px;background:var(--pop);border:1px solid var(--ghost-border);
    flex-direction:column;gap:4px}
  .st-move-wrap.open .st-move-menu{display:flex}
  .st-move-opt{width:100%;text-align:left;padding:7px 10px;border-radius:8px;font-size:12.5px;font-weight:600;
    background:transparent;color:var(--text);border:0;cursor:pointer}
  .st-move-opt:hover{background:var(--ghost-bg)}
  .st-div{border-top:1px solid var(--border);margin:0}
  .shelf-tray .st-acts{display:flex;gap:8px;flex-wrap:nowrap;align-items:center;width:100%}
  .st-shop-btn{flex:1 1 0;min-width:0;justify-content:center;background:#fff7e6;color:#92400e;border:1px solid #f59e0b;border-radius:999px;
    font-size:13px;font-weight:700;padding:8px 14px;min-height:36px;display:inline-flex;align-items:center;gap:6px;white-space:nowrap}
  :root[data-theme="dark"] .st-shop-btn{background:rgba(245,158,11,.15);color:#fde68a;border-color:rgba(245,158,11,.5)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .st-shop-btn{background:rgba(245,158,11,.15);color:#fde68a;border-color:rgba(245,158,11,.5)}}
  .st-shop-btn.added{background:rgba(34,197,94,.16);color:#15803d;border-color:rgba(34,197,94,.55)}
  :root[data-theme="dark"] .st-shop-btn.added{background:rgba(34,197,94,.18);color:#86efac;border-color:rgba(74,222,128,.5)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .st-shop-btn.added{background:rgba(34,197,94,.18);color:#86efac;border-color:rgba(74,222,128,.5)}}
  .st-used-btn{flex:0 0 auto;border-radius:999px;font-size:13px;font-weight:700;padding:8px 18px;min-height:36px;white-space:nowrap}
  .st-toss-btn{flex:0 0 auto;background:#7f1d1d;color:#fff;border:0;border-radius:999px;font-size:12.5px;font-weight:700;padding:8px 14px;min-height:36px;white-space:nowrap}
  @media (max-width:520px){
    .detail-bay{padding:8px 8px 10px;border-radius:18px}
    .detail-bay>.shelf-tray{padding:10px 10px 10px 15px;gap:8px}
    .detail-bay .st-hero-ico{flex:0 0 56px;width:56px;height:56px}
    .detail-bay .st-hero-ico .thumb,.detail-bay .st-hero-ico .thumb-emoji{width:56px;height:56px;flex:0 0 56px;border-radius:14px}
    .detail-bay .st-hero-ico .thumb-emoji{font-size:30px}
    .shelf-tray{padding:10px 9px;gap:8px}
    .shelf-tray .st-top{gap:8px}
    .shelf-tray .st-right-col{gap:5px}
    .shelf-tray .st-name{font-size:15px}
    .shelf-tray .st-ico-btn,.shelf-tray .st-close{width:28px;height:28px;flex:0 0 28px}
    .shelf-tray .st-exp{gap:4px 6px}
    .shelf-tray .st-exp-pill{font-size:11px;padding:2px 8px}
    .shelf-tray .st-added-btn{font-size:11px}
    .shelf-tray .st-mid-row{gap:4px}
    .shelf-tray .st-stepper{height:28px}
    .shelf-tray .st-stepper button{width:21px;height:26px;font-size:14px}
    .shelf-tray .st-stepper .qty{padding:0 5px;min-width:28px;font-size:11px;line-height:26px}
    .shelf-tray .st-plan-btn,.shelf-tray .st-move-trigger{height:28px;padding:0 7px;font-size:10.5px;gap:3px}
    .shelf-tray .st-acts{gap:6px}
    .shelf-tray .st-shop-btn{font-size:11.5px;padding:7px 9px;min-height:34px;gap:4px;overflow:hidden;text-overflow:ellipsis}
    .shelf-tray .st-used-btn{font-size:11.5px;padding:7px 12px;min-height:34px}
    .shelf-tray .st-toss-btn{font-size:11px;padding:7px 9px;min-height:34px}
    .shelf-tray .st-acts.has-toss{gap:4px}
    .shelf-tray .st-acts.has-toss .st-shop-btn{font-size:10.5px;padding:7px 7px;gap:3px}
    .shelf-tray .st-acts.has-toss .st-toss-btn{font-size:10.5px;padding:7px 8px}
    .shelf-tray .st-acts.has-toss .st-used-btn{font-size:10.5px;padding:7px 9px}
    .list-row{gap:8px;padding:9px 10px}
    .list-row .st-exp-pill{font-size:11px;padding:2px 8px}
    .list-row .st-stepper{height:30px}
    .list-row .st-stepper button{width:26px;height:28px;font-size:15px}
    .list-row .st-stepper .qty{padding:0 7px;min-width:36px;font-size:12px;line-height:28px}
  }
  .move-row{display:flex;align-items:center;gap:5px;flex-wrap:wrap;width:100%}
  .move-row span{font-size:12px;font-weight:600;color:var(--muted)}
  .move-btn{font-size:12px!important;padding:6px 10px!important;border-radius:999px!important;min-height:32px}
  .shop-sort-row{width:100%;margin-top:8px;padding:9px 10px;border-radius:12px;
    background:var(--ghost-bg);border:1px solid var(--ghost-border);
    display:flex;align-items:center;gap:6px;flex-wrap:wrap}
  .shop-sort-lbl{font-size:12px;font-weight:700;color:var(--muted);margin-right:2px}
  .shop-zone-btn{padding:6px 10px;border-radius:999px;font-size:12.5px;font-weight:600;min-height:32px;
    background:var(--input);color:var(--text);border:1px solid var(--ghost-border);cursor:pointer}
  .shop-zone-btn.rec{background:var(--accent);color:#fff;border-color:var(--accent)}
  .shop-edit-form{width:100%;margin-top:8px;padding:10px;border-radius:12px;background:var(--ghost-bg);
    border:1px solid var(--ghost-border);display:flex;flex-direction:column;gap:8px}
  .shop-edit-row{display:flex;gap:6px;flex-wrap:wrap}
  .shop-edit-form input,.shop-edit-form select{height:38px;font-size:15px;padding:6px 10px;border-radius:10px;
    border:1px solid var(--ghost-border);background:var(--input);color:var(--text);box-sizing:border-box}
  .shop-edit-acts{display:flex;gap:6px;justify-content:flex-end}
  .shop-edit-acts button{font-size:13px;padding:6px 14px;border-radius:999px;min-height:32px}
  .shop-meta-row{display:flex;align-items:center;gap:8px;margin-top:4px;flex-wrap:wrap}
  .shop-ico-btn{width:34px;height:34px;flex:0 0 34px;padding:0!important;border-radius:999px;
    background:var(--ghost-bg);color:var(--text);border:1px solid var(--ghost-border);
    display:inline-flex;align-items:center;justify-content:center;cursor:pointer}
  .cp-cooked-prompt{margin-top:4px;padding:10px 11px;border-radius:12px;background:var(--ghost-bg);
    border:1px solid rgba(245,158,11,.5);display:flex;flex-direction:column;gap:8px}
  .cp-cooked-msg{font-size:13px;font-weight:700;color:var(--text);line-height:1.35}
  .cp-cooked-btns{display:flex;gap:6px;flex-wrap:wrap}
  .cp-cooked-btns button{font-size:12.5px;padding:6px 12px;border-radius:999px;min-height:32px}
  .cp-card{padding:12px;border-radius:14px;border:1px solid var(--border);background:var(--input);
    margin-bottom:10px;display:flex;flex-direction:column;gap:6px}
  .cp-card:last-child{margin-bottom:0}
  .cp-card.prio{border:2px solid #d97706;
    background:linear-gradient(135deg,rgba(245,158,11,.14),rgba(251,191,36,.05))}
  .cp-head{display:flex;align-items:flex-start;justify-content:space-between;gap:8px}
  .cp-title{font-size:16px;font-weight:800;line-height:1.25;color:var(--text)}
  .cp-prio-badge{display:inline-flex;align-items:center;gap:4px;padding:3px 9px;border-radius:999px;
    font-size:11px;font-weight:800;background:#f59e0b;color:#fff;white-space:nowrap;flex:0 0 auto}
  .cp-tags{display:flex;flex-wrap:wrap;gap:5px}
  .cp-tag{font-size:11px;font-weight:600;padding:2px 8px;border-radius:999px;
    background:var(--ghost-bg);color:var(--muted);border:1px solid var(--ghost-border)}
  .cp-acts{display:flex;flex-wrap:wrap;gap:6px;margin-top:4px;align-items:center}
  .cp-acts button{font-size:12.5px;padding:6px 11px;border-radius:999px;min-height:32px}
  .cp-prio-btn.on{background:#f59e0b!important;color:#fff!important;border-color:#f59e0b!important}
  .cook-sec-title{font-size:16px;font-weight:800;margin:0 0 8px;display:flex;align-items:center;justify-content:space-between;gap:8px}
  .cook-acc{padding:0;overflow:hidden}
  .cook-acc-bar{display:flex;align-items:center;gap:8px;padding:12px 14px}
  .cook-acc-head{flex:1;min-width:0;padding:0;font-size:16px;font-weight:800}
  .cook-acc-left{display:inline-flex;align-items:center;gap:10px;min-width:0;flex-wrap:wrap}
  .cook-acc-ico{width:34px;height:34px;border-radius:10px;background:var(--soft);display:inline-flex;
    align-items:center;justify-content:center;font-size:17px;flex:0 0 auto}
  .cook-acc-title{font-size:16px;font-weight:800;color:var(--text)}
  .cook-count-pill{font-size:12px;font-weight:700;padding:3px 9px;border-radius:999px;
    background:var(--soft);color:var(--accent);white-space:nowrap}
  .cook-acc-body{padding:0 14px 14px;border-top:1px solid var(--border)}
  .cp-toolbar{display:flex;align-items:center;gap:8px;flex-wrap:wrap;padding:12px 0 10px}
  .cp-new-btn{font-size:13.5px;font-weight:700;padding:8px 14px;border-radius:999px;min-height:36px}
  .cp-ai-btn{font-size:13.5px;font-weight:700;padding:8px 14px;border-radius:999px;min-height:36px;
    background:rgba(139,92,246,.12);color:#6d28d9;border:1.5px solid #8b5cf6}
  :root[data-theme="dark"] .cp-ai-btn{background:rgba(139,92,246,.18);color:#c4b5fd;border-color:#a78bfa}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .cp-ai-btn{background:rgba(139,92,246,.18);color:#c4b5fd;border-color:#a78bfa}}
  .cp-meta-txt{margin-left:auto;font-size:12px;font-weight:600;color:var(--muted)}
  .cp-empty{text-align:center;padding:18px 10px;border-radius:12px;border:1px dashed var(--border);
    color:var(--muted);font-size:14px;display:flex;flex-direction:column;align-items:center;gap:10px}
  .cp-empty button{font-size:14px;padding:8px 16px;border-radius:999px}
  .cp-badges{display:flex;align-items:center;gap:6px;flex-wrap:wrap;justify-content:flex-end;flex:0 0 auto}
  .cp-date-badge{display:inline-flex;align-items:center;gap:4px;padding:3px 9px;border-radius:999px;
    font-size:11.5px;font-weight:700;background:var(--soft);color:var(--accent);white-space:nowrap}
  .cp-ing-row{display:flex;flex-wrap:wrap;gap:6px;margin-top:2px}
  .cp-chip{display:inline-flex;align-items:center;gap:4px;padding:3px 9px;border-radius:999px;
    font-size:12px;font-weight:700;line-height:1.25;border:1px solid transparent;max-width:100%}
  .cp-chip-in{background:rgba(34,197,94,.14);color:#15803d;border-color:rgba(34,197,94,.48)}
  .cp-chip-miss{background:#fff7e6;color:#92400e;border-color:rgba(234,179,8,.6)}
  .cp-chip-extra{background:var(--ghost-bg);color:var(--muted);border-color:var(--ghost-border)}
  :root[data-theme="dark"] .cp-chip-in{background:rgba(34,197,94,.18);color:#4ade80;border-color:rgba(74,222,128,.45)}
  :root[data-theme="dark"] .cp-chip-miss{background:rgba(234,179,8,.16);color:#facc15;border-color:rgba(234,179,8,.5)}
  @media (prefers-color-scheme:dark){
    :root:not([data-theme="light"]) .cp-chip-in{background:rgba(34,197,94,.18);color:#4ade80;border-color:rgba(74,222,128,.45)}
    :root:not([data-theme="light"]) .cp-chip-miss{background:rgba(234,179,8,.16);color:#facc15;border-color:rgba(234,179,8,.5)}
  }
  .cp-qadd-tray{margin-top:6px;padding:10px;border-radius:12px;background:var(--ghost-bg);
    border:1px solid var(--ghost-border);display:flex;flex-direction:column;gap:8px}
  .cp-qadd-chips{display:flex;flex-wrap:wrap;gap:6px}
  .cp-qadd-chip{font-size:12px;font-weight:600;padding:4px 10px;border-radius:999px;min-height:28px;
    background:var(--input);color:var(--text);border:1px solid var(--ghost-border)}
  .cp-qadd-row{display:flex;gap:6px;align-items:center}
  .cp-qadd-row input{flex:1;min-width:0;height:36px;font-size:14px;padding:6px 10px;border-radius:9px}
  .cp-qadd-row button{flex:0 0 auto;height:36px;font-size:13px;padding:0 12px;border-radius:9px}
  .cp-modal{position:fixed;inset:0;z-index:80;background:rgba(2,6,23,.72);
    display:flex;align-items:flex-end;justify-content:center}
  @media (min-width:600px){.cp-modal{align-items:center;padding:16px}}
  .cp-sheet{width:100%;max-width:480px;max-height:92vh;background:var(--bg);color:var(--text);
    border:1px solid var(--border);border-radius:20px 20px 0 0;display:flex;flex-direction:column;overflow:hidden}
  @media (min-width:600px){.cp-sheet{border-radius:20px;max-height:88vh}}
  .cp-handle{width:38px;height:4px;border-radius:999px;background:var(--ghost-border);margin:8px auto 0}
  .cp-mhead{display:flex;align-items:center;justify-content:space-between;gap:10px;padding:10px 16px 8px}
  .cp-mhead h2{margin:0;font-size:19px;font-weight:800;color:var(--text)}
  .cp-mbody{padding:4px 16px 14px;overflow-y:auto;display:flex;flex-direction:column;gap:12px;-webkit-overflow-scrolling:touch}
  .cp-ai-undo{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:8px 11px;
    border-radius:11px;background:rgba(139,92,246,.14);border:1px solid rgba(139,92,246,.45);
    font-size:12.5px;font-weight:600;color:var(--text)}
  .cp-ai-undo button{font-size:12px;padding:5px 10px;border-radius:999px;min-height:28px;flex:0 0 auto}
  .cp-field{display:flex;flex-direction:column;gap:6px}
  .cp-field label{font-size:13px;font-weight:700;color:var(--muted)}
  .cp-field input,.cp-field textarea{width:100%;box-sizing:border-box;font-size:15px;padding:10px 12px;
    border-radius:12px;border:1px solid var(--ghost-border);background:var(--input);color:var(--text);font-family:inherit}
  .cp-field textarea{resize:vertical;min-height:74px;line-height:1.4}
  .cp-lbl-row{display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap}
  .cp-leg-green{font-size:12px;font-weight:700;color:#15803d}
  :root[data-theme="dark"] .cp-leg-green{color:#4ade80}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .cp-leg-green{color:#4ade80}}
  .cp-leg-yellow{font-size:11.5px;font-weight:700;padding:2px 9px;border-radius:999px;
    background:#fff7e6;color:#92400e;border:1px solid rgba(234,179,8,.65)}
  :root[data-theme="dark"] .cp-leg-yellow{background:rgba(234,179,8,.16);color:#facc15;border-color:rgba(234,179,8,.55)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .cp-leg-yellow{background:rgba(234,179,8,.16);color:#facc15;border-color:rgba(234,179,8,.55)}}
  .cp-pick-chips{display:flex;flex-wrap:wrap;gap:7px;max-height:165px;overflow-y:auto;padding:2px 0}
  .cp-fchip{font-size:13px;font-weight:700;padding:7px 12px;border-radius:999px;min-height:34px;
    background:var(--input);color:var(--text);border:1px solid var(--ghost-border);cursor:pointer}
  .cp-fchip.on{background:rgba(34,197,94,.16);color:#15803d;border-color:rgba(34,197,94,.65)}
  :root[data-theme="dark"] .cp-fchip.on{background:rgba(34,197,94,.2);color:#4ade80;border-color:rgba(74,222,128,.65)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .cp-fchip.on{background:rgba(34,197,94,.2);color:#4ade80;border-color:rgba(74,222,128,.65)}}
  .cp-miss-row{display:flex;gap:8px;align-items:center}
  .cp-miss-row input{flex:1;min-width:0}
  .cp-miss-add{flex:0 0 auto;height:42px;padding:0 16px;border-radius:12px;font-size:14px;font-weight:700}
  .cp-miss-chips{display:flex;flex-wrap:wrap;gap:6px;margin-top:2px}
  .cp-mchip{display:inline-flex;align-items:center;gap:6px;padding:5px 10px;border-radius:999px;
    font-size:12.5px;font-weight:700;background:#fff7e6;color:#92400e;border:1px solid rgba(234,179,8,.65)}
  :root[data-theme="dark"] .cp-mchip{background:rgba(234,179,8,.16);color:#facc15;border-color:rgba(234,179,8,.55)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .cp-mchip{background:rgba(234,179,8,.16);color:#facc15;border-color:rgba(234,179,8,.55)}}
  .cp-mchip button{background:none;border:0;color:inherit;padding:0 2px;font-size:15px;line-height:1;min-height:auto}
  .cp-ai-box{padding:11px;border-radius:14px;background:rgba(139,92,246,.1);
    border:1.5px solid rgba(139,92,246,.5);display:flex;flex-direction:column;gap:8px}
  .cp-ai-box-head{display:flex;align-items:center;justify-content:space-between;
    font-size:13px;font-weight:800;color:#6d28d9}
  :root[data-theme="dark"] .cp-ai-box-head{color:#c4b5fd}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .cp-ai-box-head{color:#c4b5fd}}
  .cp-ai-x{background:none;border:0;color:var(--muted);font-size:18px;padding:0 4px;line-height:1}
  .cp-ai-input-row{display:flex;gap:7px;align-items:center}
  .cp-ai-input-row input{flex:1;min-width:0;height:40px;font-size:14px;padding:8px 11px;border-radius:10px;
    border:1px solid rgba(139,92,246,.45);background:var(--input);color:var(--text)}
  .cp-ai-go{flex:0 0 auto;height:40px;padding:0 14px;border-radius:10px;font-size:13.5px;font-weight:700;
    background:#7c3aed;color:#fff;border:0}
  .cp-ai-status{font-size:12px;color:var(--muted);min-height:14px}
  .cp-mfoot{display:flex;align-items:center;gap:10px;padding:12px 16px calc(12px + env(safe-area-inset-bottom));
    border-top:1px solid var(--border);background:var(--bg)}
  .cp-ai-ico-btn{width:46px;height:46px;flex:0 0 46px;border-radius:13px;padding:0;font-size:20px;
    display:inline-flex;align-items:center;justify-content:center;
    background:rgba(139,92,246,.12);color:#7c3aed;border:1.5px solid #8b5cf6}
  :root[data-theme="dark"] .cp-ai-ico-btn{background:rgba(139,92,246,.18);color:#c4b5fd;border-color:#8b5cf6}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .cp-ai-ico-btn{background:rgba(139,92,246,.18);color:#c4b5fd;border-color:#8b5cf6}}
  .cp-ai-ico-btn.on{background:#7c3aed;color:#fff;border-color:#7c3aed}
  .cp-cancel-btn{flex:0 0 auto;height:46px;padding:0 18px;border-radius:13px;font-size:15px;font-weight:700}
  .cp-save-btn{flex:1;height:46px;border-radius:13px;font-size:16px;font-weight:700}
  @media (max-width:420px){
    .cp-acts button{font-size:12px;padding:6px 9px}
    .cp-cancel-btn{padding:0 14px;font-size:14px}
    .cp-save-btn{font-size:15px}
  }
  .empty-reset{margin-top:10px;font-size:14px;padding:8px 14px;border-radius:999px}
  .add-mode-seg{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:4px;
    padding:4px;border-radius:14px;margin:0 0 12px;background:var(--card);border:1px solid var(--border)}
  .add-mode-seg button{padding:8px 4px;font-size:12px;font-weight:700;border-radius:10px;
    background:transparent;color:var(--muted);border:0;display:inline-flex;flex-direction:column;
    align-items:center;justify-content:center;gap:3px;min-height:48px;line-height:1.1}
  .add-mode-seg button.on{background:var(--accent);color:#fff}
  .add-form .row{margin-top:10px}
  .add-form .row:first-child{margin-top:0}
  .add-form .field{min-width:0}
  .add-form input,.add-form select{height:46px;font-size:16px;line-height:1.25;padding:10px 12px;
    box-sizing:border-box;vertical-align:middle}
  .add-form select{padding:10px 8px 10px 10px;white-space:nowrap;text-overflow:ellipsis}
  .add-exp-chips{margin-top:10px;position:relative;z-index:1}
  .more-opt-wrap{margin-top:12px;padding-top:10px;border-top:1px solid var(--border)}
  .more-opt-head{font-size:14px;color:var(--muted);padding:4px 2px}
  .more-opt-box{margin-top:8px}
  .more-opt-box .chips.has-tips{margin-top:0}
  .add-cta{width:100%;height:48px;margin-top:12px;font-size:17px;border-radius:12px}
  .voice-panel-hint{font-size:13px;color:var(--muted);margin:8px 0 0;line-height:1.4}
  .scan-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:10px}
  .scan-grid .photo-btn{font-size:14px;padding:14px 8px;gap:5px;flex-direction:column;min-height:74px}
  .scan-grid .photo-btn .sc-ico{font-size:22px;line-height:1}
  .scan-grid .photo-btn.on{background:var(--accent);color:#fff;border-color:var(--accent)}
  .receipt-tray{margin-top:12px;padding-top:12px;border-top:1px solid var(--border)}
  .quick-sec{margin-bottom:14px}
  .quick-sec:last-child{margin-bottom:0}
  .quick-sec-head{display:flex;align-items:center;justify-content:space-between;gap:6px;margin-bottom:8px}
  .quick-sec-title{background:transparent;border:0;padding:2px 0;font-size:14px;font-weight:800;
    color:var(--text);display:inline-flex;align-items:center;gap:6px;cursor:default}
  .quick-chips{display:flex;flex-wrap:wrap;gap:8px}
  .quick-chip{display:inline-flex;align-items:center;gap:6px;padding:8px 12px;border-radius:999px;
    font-size:14px;font-weight:600;cursor:pointer;max-width:100%;min-height:38px;
    background:var(--ghost-bg);color:var(--text);border:1px solid var(--ghost-border)}
  .quick-chip.pinned{background:#fff7e6;color:#8a5a00;border-color:#f2d492}
  :root[data-theme="dark"] .quick-chip.pinned{background:rgba(245,158,11,.16);color:#fde68a;border-color:rgba(245,158,11,.42)}
  @media (prefers-color-scheme:dark){:root:not([data-theme="light"]) .quick-chip.pinned{background:rgba(245,158,11,.16);color:#fde68a;border-color:rgba(245,158,11,.42)}}
  .quick-chip .qc-meta{font-size:11px;font-weight:700;opacity:.75;font-variant-numeric:tabular-nums}
  .quick-chip .x{color:#c92a2a;margin-left:2px;font-size:16px;line-height:1;padding:0 2px}
  .quick-empty{font-size:13px;color:var(--muted);padding:4px 2px}
  .set-sublabel{font-size:13px;font-weight:700;color:var(--text);margin:12px 0 6px}
  .dev-tools-card{border:1px dashed var(--ghost-border)}
  .dev-tools-box{margin-top:8px;padding-top:6px;border-top:1px solid var(--border)}
  .note-item{display:flex;align-items:flex-start;gap:8px;padding:9px 0;border-bottom:1px solid var(--border)}
  .note-item:last-child{border-bottom:0}
  .note-text{font-size:14px;line-height:1.35;overflow-wrap:anywhere}
  .note-meta{font-size:11px;color:var(--muted);margin-top:2px;font-variant-numeric:tabular-nums}
  .log-list{max-height:300px;overflow:auto;margin-top:8px;border:1px solid var(--border);border-radius:10px;padding:0 8px}
  .log-row{padding:8px 0;border-bottom:1px solid var(--border);font-size:12px;line-height:1.35}
  .log-row:last-child{border-bottom:0}
  .log-top{display:flex;align-items:center;gap:6px;flex-wrap:wrap}
  .log-st{display:inline-block;padding:1px 6px;border-radius:6px;font-weight:700;font-size:11px;
    font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-variant-numeric:tabular-nums}
  .log-st.ok{background:rgba(34,197,94,.16);color:#15803d}
  .log-st.warn{background:rgba(245,158,11,.18);color:#b45309}
  .log-st.err{background:rgba(220,38,38,.16);color:#b91c1c}
  :root[data-theme="dark"] .log-st.ok{color:#86efac}
  :root[data-theme="dark"] .log-st.warn{color:#fcd34d}
  :root[data-theme="dark"] .log-st.err{color:#fca5a5}
  @media (prefers-color-scheme:dark){
    :root:not([data-theme="light"]) .log-st.ok{color:#86efac}
    :root:not([data-theme="light"]) .log-st.warn{color:#fcd34d}
    :root:not([data-theme="light"]) .log-st.err{color:#fca5a5}
  }
  .log-path{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-weight:700;color:var(--text);overflow-wrap:anywhere}
  .log-meta{color:var(--muted);font-size:11px;margin-top:2px;font-variant-numeric:tabular-nums}
  @media (prefers-reduced-motion:reduce){
    .draft-flash,#door-hud,#door-note,.shelf-item,.shelf-tray{transition:none}
    #door-hud:active,#door-note:active,.shelf-item:active{transform:none}
  }
</style></head><body>
<div id="bg"></div><div id="dimmer"></div><div id="fridge-light" aria-hidden="true"></div>
<div id="vapor" aria-hidden="true"><span class="wisp w1"></span><span class="wisp w2"></span><span class="wisp w3"></span></div>
<div id="doors"><div class="glow"></div><button type="button" id="door-hud" onclick="toggleTempUnit(event)" aria-label="Fridge temperature and status, tap to switch Fahrenheit or Celsius" aria-live="polite"><div class="dh-temp"><span class="dh-dot" aria-hidden="true"></span><span id="door-hud-temp">38°F · 0°F</span></div><div class="dh-meta" id="door-hud-meta">My Fridge</div><div id="door-hud-alert"></div></button><button id="doors-open" onclick="openDoors()">🧊 Open</button><button type="button" id="door-note" onclick="editDoorNote(event)" aria-label="Edit fridge door sticky note"><span class="dn-lbl">📝 Door Note</span><span id="door-note-text">Tap to leave a note…</span></button><div class="door left"><div class="handle"></div></div><div class="door right"><div class="handle"></div></div></div>
<header style="display:flex;justify-content:space-between;align-items:center;gap:8px">
<div class="hdr-brand">
<span class="hdr-logo" aria-hidden="true"><svg width="22" height="22" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><rect x="5" y="2" width="14" height="20" rx="2.5"/><line x1="5" y1="10" x2="19" y2="10"/><line x1="15.5" y1="5.5" x2="15.5" y2="7.5"/><line x1="15.5" y1="13" x2="15.5" y2="16.5"/></svg></span>
<div class="hdr-title-col">
<h1 style="white-space:nowrap;font-size:19px;line-height:1.1">My Fridge</h1>
<button id="refresh-btn" type="button" onclick="refreshPage(this)" aria-label="Refresh" title="Refresh">
<span class="sync-dot" aria-hidden="true"></span>
<span id="last-updated">Synced</span>
<svg id="refresh-icon" width="12" height="12" viewBox="0 0 24 24" fill="none"
  stroke="currentColor" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
<path d="M21 12a9 9 0 1 1-2.64-6.36"/><polyline points="21 3 21 9 15 9"/></svg>
</button>
</div>
</div>
<div class="hdr-pill">
<button id="close-door-btn" class="hdr-btn" type="button" onclick="closeDoors()" aria-label="Close fridge" title="Close fridge">
<svg width="19" height="19" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
<path d="M13 4h3a2 2 0 0 1 2 2v12a2 2 0 0 1-2 2h-3"/><path d="M4 5a2 2 0 0 1 2-2h7v18H6a2 2 0 0 1-2-2V5Z"/><circle cx="10" cy="12" r="1"/></svg>
</button>
<button id="sound-btn" class="hdr-btn" type="button" onclick="toggleSound()" aria-label="Mute sound effects" title="Sound">
<svg width="19" height="19" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
<polygon points="11 5 6 9 2 9 2 15 6 15 11 19 11 5"/><path d="M15.5 8.5a5 5 0 0 1 0 7"/><path d="M19 5a9 9 0 0 1 0 14"/></svg>
</button>
<button id="theme-btn" class="hdr-btn" type="button" onclick="toggleThemeQuick()" aria-label="Switch light or dark theme" title="Switch theme">
<svg width="19" height="19" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
<circle cx="12" cy="12" r="4"/><path d="M12 2v2"/><path d="M12 20v2"/><path d="m4.93 4.93 1.41 1.41"/><path d="m17.66 17.66 1.41 1.41"/><path d="M2 12h2"/><path d="M20 12h2"/><path d="m6.34 17.66-1.41 1.41"/><path d="m19.07 4.93-1.41 1.41"/></svg>
</button>
</div>
</header>
<main>
  <div class="tabs">
    <button id="tab-inv" class="on" onclick="show('inv')"><span class="t-ico"><svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="5" y="2" width="14" height="20" rx="2.5"/><line x1="5" y1="10" x2="19" y2="10"/><line x1="15.5" y1="5.5" x2="15.5" y2="7.5"/><line x1="15.5" y1="13" x2="15.5" y2="16.5"/></svg></span><span class="t-label">Fridge (<span id="itemcount">0</span>)</span></button>
    <button id="tab-add" onclick="show('add')"><span class="t-ico"><svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="12" cy="12" r="9"/><line x1="12" y1="8" x2="12" y2="16"/><line x1="8" y1="12" x2="16" y2="12"/></svg></span><span class="t-label">Add</span></button>
    <button id="tab-cook" onclick="show('cook')"><span class="t-ico"><svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6 13.87A4 4 0 0 1 7.41 6a5.11 5.11 0 0 1 1.05-1.54 5 5 0 0 1 7.08 0A5.11 5.11 0 0 1 16.59 6 4 4 0 0 1 18 13.87V21H6Z"/><line x1="6" y1="17" x2="18" y2="17"/></svg></span><span class="t-label">Cook (<span id="cookcount">0</span>)</span></button>
    <button id="tab-shop" onclick="show('shop')"><span class="t-ico"><svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="9" cy="20" r="1.5"/><circle cx="18" cy="20" r="1.5"/><path d="M2 3h3l2.4 11.2a2 2 0 0 0 2 1.6h8.2a2 2 0 0 0 2-1.5L21 7H6"/></svg></span><span class="t-label">Shop (<span id="shopcount">0</span>)</span></button>
    <button id="tab-set" onclick="show('set')"><span class="t-ico"><svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="12" cy="12" r="3"/><path d="M19.4 15a1.65 1.65 0 0 0 .33 1.82l.06.06a2 2 0 1 1-2.83 2.83l-.06-.06a1.65 1.65 0 0 0-1.82-.33 1.65 1.65 0 0 0-1 1.51V21a2 2 0 1 1-4 0v-.09a1.65 1.65 0 0 0-1-1.51 1.65 1.65 0 0 0-1.82.33l-.06.06a2 2 0 1 1-2.83-2.83l.06-.06a1.65 1.65 0 0 0 .33-1.82 1.65 1.65 0 0 0-1.51-1H3a2 2 0 1 1 0-4h.09a1.65 1.65 0 0 0 1.51-1 1.65 1.65 0 0 0-.33-1.82l-.06-.06a2 2 0 1 1 2.83-2.83l.06.06a1.65 1.65 0 0 0 1.82.33h.08a1.65 1.65 0 0 0 1-1.51V3a2 2 0 1 1 4 0v.09a1.65 1.65 0 0 0 1 1.51 1.65 1.65 0 0 0 1.82-.33l.06-.06a2 2 0 1 1 2.83 2.83l-.06.06a1.65 1.65 0 0 0-.33 1.82v.08a1.65 1.65 0 0 0 1.51 1H21a2 2 0 1 1 0 4h-.09a1.65 1.65 0 0 0-1.51 1z"/></svg></span><span class="t-label">Settings</span></button>
  </div>
  <div id="view-inv">
  <div id="sub-add" style="display:none">
  <div class="add-mode-seg" role="tablist" aria-label="Add item mode">
    <button type="button" id="add-mode-manual" class="on" role="tab" aria-selected="true" onclick="setAddMode('manual')">
      <svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 20h9"/><path d="M16.5 3.5a2.12 2.12 0 1 1 3 3L7 19l-4 1 1-4Z"/></svg>
      <span>Manual</span>
    </button>
    <button type="button" id="add-mode-voice" role="tab" aria-selected="false" onclick="setAddMode('voice')">
      <svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="9" y="2" width="6" height="12" rx="3"/><path d="M5 10a7 7 0 0 0 14 0"/><line x1="12" y1="17" x2="12" y2="22"/><line x1="8" y1="22" x2="16" y2="22"/></svg>
      <span>Voice</span>
    </button>
    <button type="button" id="add-mode-scan" role="tab" aria-selected="false" onclick="setAddMode('scan')">
      <svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3 7V5a2 2 0 0 1 2-2h2"/><path d="M17 3h2a2 2 0 0 1 2 2v2"/><path d="M21 17v2a2 2 0 0 1-2 2h-2"/><path d="M7 21H5a2 2 0 0 1-2-2v-2"/><circle cx="12" cy="12" r="3"/></svg>
      <span>Scan</span>
    </button>
    <button type="button" id="add-mode-quick" role="tab" aria-selected="false" onclick="setAddMode('quick')">
      <svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><polygon points="13 2 3 14 12 14 11 22 21 10 12 10 13 2"/></svg>
      <span>Quick</span>
    </button>
  </div>
  <input type="file" id="item-scan" accept="image/*" capture="environment" style="display:none" onchange="scanItem(this)">
  <input type="file" id="item-scan-file" accept="image/*" style="display:none" onchange="scanItem(this)">
  <input type="file" id="barcode-photo" accept="image/*" capture="environment" style="display:none" onchange="scanBarcode(this)">
  <input type="file" id="item-photo" accept="image/*" style="display:none" onchange="pickPhoto(this)">

  <div id="add-panel-manual">
  <div class="card">
    <div class="add-form">
      <div class="row">
        <div class="field" style="flex:1 0 100%"><label for="name">Item name</label>
        <input id="name" placeholder="Try: 2 lb ground beef" autocomplete="off" enterkeyhint="done" onblur="autoParseName()"></div>
      </div>
      <div class="row">
        <div class="field" style="flex:0.85"><label for="qty">Qty</label>
        <input id="qty" type="number" inputmode="decimal" min="0" step="any" value="1" aria-label="Quantity"></div>
        <div class="field" style="flex:1.45"><label for="unit">Unit</label>
        <select id="unit">
          <option value="">— unit —</option>
          <option value="Pcs">Pcs</option>
          <option value="pack">pack</option>
          <option value="bag">bag</option>
          <option value="box">box</option>
          <option value="bottle">bottle</option>
          <option value="can">can</option>
          <option value="jar">jar</option>
          <option value="carton">carton</option>
          <option value="tray">tray</option>
          <option value="tub">tub</option>
          <option value="loaf">loaf</option>
          <option value="bunch">bunch</option>
          <option value="dozen">dozen</option>
          <option value="lb">lb</option>
          <option value="oz">oz</option>
          <option value="kg">kg</option>
          <option value="g">g</option>
          <option value="ml">ml</option>
          <option value="L">L</option>
          <option value="gallon">gallon</option>
        </select></div>
      </div>
      <div class="row">
        <div class="field" style="flex:1.05"><label for="location">Location</label>
        <select id="location">
          <option value="Fridge">🧊 Fridge</option>
          <option value="Freezer">❄️ Freezer</option>
          <option value="Crisper">🥬 Crisper</option>
          <option value="Door">🚪 Door</option>
        </select></div>
        <div class="field" style="flex:1.25"><label for="kind">Type</label>
        <select id="kind" aria-label="Fresh or cooked leftover">
          <option value="raw">🥕 Fresh</option>
          <option value="cooked">🍱 Cooked / Leftover</option>
        </select></div>
      </div>
      <div class="row">
        <div class="field" style="flex:1 0 100%"><label for="expiry">Expiry date (optional)</label>
        <div class="date-input-wrap" id="expiry-wrap"><input id="expiry" type="date" aria-label="Expiry date" oninput="syncDateWrap(this)" onchange="syncDateWrap(this)"><span class="date-ph">No expiry date</span></div></div>
      </div>
      <div class="chips add-exp-chips">
        <button type="button" class="chip" onclick="setExpiry(3)">+3d</button>
        <button type="button" class="chip" onclick="setExpiry(7)">+1w</button>
        <button type="button" class="chip" onclick="setExpiry(14)">+2w</button>
        <button type="button" class="chip" onclick="setExpiry(30)">+1m</button>
        <button type="button" class="chip clear" onclick="setExpiry(0)">Clear</button>
      </div>
    </div>
    <div class="more-opt-wrap">
      <button type="button" class="expand-head more-opt-head" id="more-opt-head" aria-expanded="false" aria-controls="more-opt-box" onclick="toggleMoreOpts()">
        <span>⋯ More options</span><span class="chevron">▶</span>
      </button>
      <div id="more-opt-box" class="more-opt-box" style="display:none">
        <div class="chips has-tips">
          <span class="info-pair"><button type="button" class="chip" style="font-size:13px;padding:6px 10px" onclick="document.getElementById('item-photo').click()">📷 Icon photo</button><button type="button" class="info-btn" data-tip="iconPhoto" aria-label="Info: Icon photo">i</button></span>
          <span class="info-pair" id="edit-genicon-wrap" style="display:none"><button type="button" class="chip" style="font-size:13px;padding:6px 10px" onclick="genIconEditing(this)">🎨 Generate icon</button><button type="button" class="info-btn" data-tip="genIcon" aria-label="Info: Icon">i</button></span>
          <span class="info-pair"><button type="button" class="chip" style="font-size:13px;padding:6px 10px" onclick="savePreset()">★ Save quick-add</button><button type="button" class="info-btn" data-tip="savePreset" aria-label="Info: Save quick-add">i</button></span>
          <span id="photo-state" style="font-size:13px;color:var(--muted)"></span>
          <button type="button" class="chip clear" id="canceledit" style="display:none" onclick="cancelEdit()">Cancel edit</button>
        </div>
      </div>
    </div>
    <button id="addbtn" class="add-cta" onclick="add()">Add to Fridge</button>
  </div>
  </div>

  <div id="add-panel-voice" style="display:none">
  <div class="card">
    <div class="voice-bar" style="margin-bottom:0">
      <button type="button" id="voice-mic-btn" class="voice-btn" onclick="startVoiceDraft()" aria-label="Voice dictation" title="Voice dictation">
        <svg width="19" height="19" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="9" y="2" width="6" height="12" rx="3"/><path d="M5 10a7 7 0 0 0 14 0"/><line x1="12" y1="17" x2="12" y2="22"/><line x1="8" y1="22" x2="16" y2="22"/></svg>
      </button>
      <input id="voice-draft" maxlength="300" placeholder="Speak or type: 2 packs chicken in freezer 10d" autocomplete="off" enterkeyhint="go" onkeydown="if(event.key==='Enter'){event.preventDefault();fillFromVoice();}">
      <button type="button" id="voice-fill-btn" class="ghost voice-fill" onclick="fillFromVoice()">Fill</button>
      <button type="button" class="info-btn" data-tip="voiceDraft" aria-label="Info: Voice draft">i</button>
    </div>
    <div id="voice-status" style="margin-top:8px" aria-live="polite"></div>
    <p class="voice-panel-hint">Tap the mic (or type a phrase) and tap <strong>Fill</strong>. We’ll switch to Manual with all fields pre-filled so you can review before saving.</p>
  </div>
  </div>

  <div id="add-panel-scan" style="display:none">
  <div class="card">
    <div class="scan-grid">
      <div class="tip-wrap"><button type="button" class="photo-btn" onclick="document.getElementById('item-scan').click()"><span class="sc-ico">🔍</span><span>Scan item</span></button><button type="button" class="info-btn" data-tip="scan" aria-label="Info: Scan item">i</button></div>
      <div class="tip-wrap"><button type="button" class="photo-btn" onclick="document.getElementById('item-scan-file').click()"><span class="sc-ico">🖼️</span><span>From photo</span></button><button type="button" class="info-btn" data-tip="photo" aria-label="Info: From photo">i</button></div>
      <div class="tip-wrap"><button type="button" class="photo-btn" onclick="document.getElementById('barcode-photo').click()"><span class="sc-ico">🏷️</span><span>Barcode</span></button><button type="button" class="info-btn" data-tip="barcode" aria-label="Info: Barcode">i</button></div>
      <div class="tip-wrap"><button type="button" class="photo-btn" id="receipt-head" aria-expanded="false" aria-controls="receipt-box" onclick="toggleReceipt()"><span class="sc-ico">🧾</span><span>Import receipt</span></button><button type="button" class="info-btn" data-tip="receipt" aria-label="Info: Import receipt">i</button></div>
    </div>
    <p id="scan-status" class="voice-panel-hint" aria-live="polite" style="display:none"></p>
    <div id="receipt-box" class="receipt-tray" style="display:none">
      <div class="row">
        <button type="button" onclick="document.getElementById('receipt-photo').click()">📷 Scan receipt</button>
        <button type="button" class="ghost" onclick="document.getElementById('receipt-file').click()">🖼️ Upload from Photo/File</button>
        <input type="file" id="receipt-photo" accept="image/*" capture="environment"
          style="display:none" onchange="scanReceipt(this)">
        <input type="file" id="receipt-file" accept="image/*,.txt,text/plain"
          style="display:none" onchange="scanReceipt(this)">
      </div>
      <p id="receipt-status" style="color:var(--muted);font-size:14px;margin:8px 0">
        Point the camera at the receipt — the Pi reads it. Or upload a photo/file or paste text below.
        Review every line before adding; expiry is a suggestion.</p>
      <button class="expand-head" id="ocr-head" aria-expanded="false"
        aria-controls="ocr-box" onclick="toggleOcr()" style="font-size:15px">
        <span>Raw OCR text</span><span class="chevron">▶</span>
      </button>
      <div id="ocr-box" style="display:none">
      <textarea id="receipt-text" rows="6" style="width:100%;box-sizing:border-box;font-size:15px;padding:10px;border-radius:10px;border:1px solid #cbd5e1"
        placeholder="Paste receipt text here…"></textarea>
      <div class="row" style="margin-top:8px">
        <button onclick="parseReceipt()">Parse</button>
      </div>
      </div>
      <div id="receipt-review"></div>
    </div>
  </div>
  </div>

  <div id="add-panel-quick" style="display:none">
  <div class="card">
    <div class="quick-sec">
      <div class="quick-sec-head">
        <button type="button" class="quick-sec-title" id="quick-head">📌 Pinned</button>
        <button type="button" class="info-btn" data-tip="quickAdd" aria-label="Info: Quick-add">i</button>
      </div>
      <div class="quick-chips" id="presets"></div>
    </div>
    <div class="quick-sec">
      <div class="quick-sec-head">
        <span class="quick-sec-title">🔁 Frequent</span>
      </div>
      <div class="quick-chips" id="frequent-list"></div>
    </div>
  </div>
  </div>
  </div>
  <div id="sub-items">
  <div class="inv-toolbar" id="inv-toolbar">
    <div class="search-wrap">
      <span class="search-ico" aria-hidden="true"><svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><circle cx="11" cy="11" r="7"/><line x1="21" y1="21" x2="16.65" y2="16.65"/></svg></span>
      <input id="search" placeholder="Try 'avocado', 'chicken', or 'expired'…" autocomplete="off" onfocus="openSearchSuggest()" oninput="syncSearchClear();debouncedRender()">
      <button type="button" id="search-clear" class="search-clear" onclick="clearSearch()" aria-label="Clear search" title="Clear search">✕</button>
      <button type="button" id="search-voice-btn" class="voice-btn" onclick="startVoiceSearch()" aria-label="Voice search" title="Voice search">
        <svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="9" y="2" width="6" height="12" rx="3"/><path d="M5 10a7 7 0 0 0 14 0"/><line x1="12" y1="17" x2="12" y2="22"/><line x1="8" y1="22" x2="16" y2="22"/></svg>
      </button>
    </div>
    <div class="inv-ctl-pill">
      <button type="button" id="sort-menu-btn" onclick="toggleSortMenu(event)" aria-expanded="false" aria-controls="sort-popover" aria-label="Sort and filter" title="Sort &amp; Filter">
        <svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="m3 8 4-4 4 4"/><path d="M7 4v16"/><path d="m21 16-4 4-4-4"/><path d="M17 20V4"/></svg>
      </button>
      <button type="button" id="view-toggle-btn" onclick="toggleInvView()" aria-label="Switch between Fridge View and List View" title="Switch view">
        <svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><line x1="8" y1="6" x2="21" y2="6"/><line x1="8" y1="12" x2="21" y2="12"/><line x1="8" y1="18" x2="21" y2="18"/><line x1="3" y1="6" x2="3.01" y2="6"/><line x1="3" y1="12" x2="3.01" y2="12"/><line x1="3" y1="18" x2="3.01" y2="18"/></svg>
      </button>
    </div>
    <div id="search-suggest" class="search-suggest" role="region" aria-label="Search suggestions"></div>
    <div id="sort-popover" class="sort-popover" role="dialog" aria-label="Sort and filter items">
      <div class="ai-sort-card">
        <div class="ai-sort-head">
          <span class="ai-sort-title">✦ AI Sort</span>
          <span class="ai-badge">PROMPT</span>
        </div>
        <div class="ai-sort-row">
          <input id="ai-sort-input" maxlength="200" placeholder="e.g., high protein dinner, use expiring…" autocomplete="off" onkeydown="if(event.key==='Enter'){event.preventDefault();runAiSort();}">
          <button type="button" id="ai-sort-go" class="ai-go-btn" onclick="runAiSort()">Go</button>
        </div>
        <div class="ai-presets">
          <button type="button" class="ai-preset" onclick="runAiSort('High protein dinner')">High protein dinner</button>
          <button type="button" class="ai-preset" onclick="runAiSort('Quick breakfast')">Quick breakfast</button>
          <button type="button" class="ai-preset" onclick="runAiSort('Use expiring first')">Use expiring first</button>
        </div>
      </div>
      <div class="sp-sec">
        <div class="sp-lbl">Standard Sort</div>
        <div class="sp-pills" id="sp-sort-pills">
          <button type="button" class="sp-pill on" data-sort="expiry" onclick="setSortBy('expiry')">Expiry soonest</button>
          <button type="button" class="sp-pill sp-cook" data-sort="cook_plan" onclick="setSortBy('cook_plan')">🍳 Cook Plan first</button>
          <button type="button" class="sp-pill" data-sort="name" onclick="setSortBy('name')">Name A–Z</button>
          <button type="button" class="sp-pill" data-sort="recent" onclick="setSortBy('recent')">Recently added</button>
        </div>
      </div>
      <div class="sp-sec">
        <div class="sp-lbl">Filter</div>
        <div class="sp-pills" id="sp-filter-pills">
          <button type="button" class="sp-pill on" data-flt="all" onclick="setQuickFilter('all')">All</button>
          <button type="button" class="sp-pill sp-cook" id="sp-plan-filter" data-plan-flt="1" onclick="togglePlanFilter()">🍳 In Cook Plan</button>
          <button type="button" class="sp-pill" data-flt="exp" onclick="setQuickFilter('exp')">Expired</button>
          <button type="button" class="sp-pill" data-flt="soon" onclick="setQuickFilter('soon')">≤ 3d</button>
          <button type="button" class="sp-pill" data-flt="raw" onclick="setQuickFilter('raw')">🥕 Fresh</button>
          <button type="button" class="sp-pill" data-flt="cooked" onclick="setQuickFilter('cooked')">Leftovers</button>
        </div>
      </div>
      <div class="sp-sec">
        <div class="sp-lbl">Zone</div>
        <div class="sp-pills" id="sp-zone-pills">
          <button type="button" class="sp-pill on" data-zone="" onclick="setZoneFilter('')">All zones</button>
          <button type="button" class="sp-pill" data-zone="Freezer" onclick="setZoneFilter('Freezer')">❄️ Freezer</button>
          <button type="button" class="sp-pill" data-zone="Fridge" onclick="setZoneFilter('Fridge')">🧊 Fridge</button>
          <button type="button" class="sp-pill" data-zone="Crisper" onclick="setZoneFilter('Crisper')">🥬 Crisper</button>
          <button type="button" class="sp-pill" data-zone="Door" onclick="setZoneFilter('Door')">🚪 Door</button>
        </div>
      </div>
      <div class="sp-foot">
        <span id="sp-count">Showing <strong>0</strong> of 0</span>
        <button type="button" class="sp-reset" onclick="resetFilters()">Default</button>
      </div>
    </div>
  </div>
  <div class="urgent-strip" id="urgent-strip"></div>
  <div id="ai-sort-banner" class="ai-active-bar">
    <span id="ai-sort-text"></span>
    <button type="button" class="ghost" onclick="clearAiSort()">Reset</button>
  </div>
  <div class="card" id="list"></div>
  </div>
  </div>
  <div id="view-cook" style="display:none">
    <div class="card cook-acc" id="cook-sec-plan-card">
      <div class="cook-acc-bar">
        <button type="button" class="expand-head cook-acc-head" id="cook-plan-head"
          aria-expanded="true" aria-controls="cook-plan-body" onclick="toggleCookSection('plan')">
          <span class="cook-acc-left">
            <span class="cook-acc-ico" aria-hidden="true">📋</span>
            <span class="cook-acc-title">Cook Plan</span>
            <span class="cook-count-pill" id="cook-plan-badge">0 plans</span>
          </span>
          <span class="chevron" aria-hidden="true">▶</span>
        </button>
      </div>
      <div id="cook-plan-body" class="cook-acc-body">
        <div class="cp-toolbar">
          <button type="button" class="cp-new-btn" onclick="openCookPlanModal()">+ New Plan</button>
          <button type="button" class="cp-ai-btn" onclick="openCookPlanModal(null,true)">✦ Ask AI</button>
          <span id="cook-plan-meta" class="cp-meta-txt"></span>
        </div>
        <div id="cook-plan-list"></div>
      </div>
    </div>
    <div class="card cook-acc" id="cook-sec-ideas-card">
      <div class="cook-acc-bar">
        <button type="button" class="expand-head cook-acc-head" id="cook-ideas-head"
          aria-expanded="true" aria-controls="cook-ideas-body" onclick="toggleCookSection('ideas')">
          <span class="cook-acc-left">
            <span class="cook-acc-ico" aria-hidden="true">🍳</span>
            <span class="cook-acc-title">Cook from what we have</span>
          </span>
          <span class="chevron" aria-hidden="true">▶</span>
        </button>
        <button type="button" class="info-btn" data-tip="cook" aria-label="Info: Cook from what we have">i</button>
      </div>
      <div id="cook-ideas-body" class="cook-acc-body">
        <div class="row" style="margin-top:12px">
          <select id="cuisine" aria-label="Cuisine">
            <option value="any">Any cuisine</option><option>Vietnamese</option>
            <option>Chinese</option><option>Japanese</option><option>Korean</option>
            <option>Thai</option><option>American</option><option>Italian</option>
            <option>Mexican</option>
          </select>
          <select id="cook-style" aria-label="Meal style">
            <option value="any">Any meal style</option>
            <option value="quick">⚡ Quick (&lt;20m)</option>
            <option value="high-protein">💪 High-Protein</option>
            <option value="one-pan">🍳 One-Pan</option>
            <option value="healthy">🥗 Healthy / Light</option>
            <option value="comfort">🍲 Comfort Food</option>
            <option value="soup">🍜 Soup / Stew</option>
            <option value="meal-prep">🍱 Meal Prep</option>
          </select>
        </div>
        <div class="row" style="margin-top:8px">
          <select id="cook-diet" aria-label="Diet preference">
            <option value="none">No diet restriction</option>
            <option value="low-carb">🥑 Low-Carb / Keto</option>
            <option value="vegetarian">🥬 Vegetarian</option>
            <option value="pescatarian">🐟 Pescatarian</option>
            <option value="gluten-free">🌾 Gluten-Free</option>
            <option value="dairy-free">🥛 Dairy-Free</option>
            <option value="low-sodium">🧂 Low-Sodium</option>
          </select>
          <select id="cook-mode" onchange="renderCookPick()" aria-label="Ingredients">
            <option value="all">Use all ingredients</option>
            <option value="select">Select ingredients…</option>
          </select>
        </div>
        <div class="row" style="margin-top:10px">
          <button type="button" onclick="cookIdeas(this)">Suggest dishes</button>
          <button type="button" id="cook-clear-btn" class="ghost" style="display:none;flex:0 0 auto" onclick="clearCook()">Clear</button>
        </div>
        <div id="cook-pick" style="display:none;margin-top:8px;max-height:220px;overflow:auto"></div>
        <div id="cook-result" style="margin-top:10px"></div>
      </div>
    </div>
  </div>
  <div id="view-shop" style="display:none">
    <div class="card">
      <div class="row">
        <input id="shop-name" class="wide" placeholder="Need to buy…" autocomplete="off">
        <input id="shop-qty" type="number" min="0" step="any" value="1" aria-label="Quantity">
        <button onclick="addShop()">Add</button>
      </div>
    </div>
    <div class="card" id="shoplist"></div>
  </div>
  <div id="view-set" style="display:none">
    <div class="card">
      <div class="setting">
        <h3>🌗 Appearance</h3>
        <p>Light, dark, or follow your phone. Saved on this device.</p>
        <div>
          <select id="theme-sel" onchange="setTheme(this.value)" aria-label="Appearance">
            <option value="system">System</option><option value="light">Light</option>
            <option value="dark">Dark</option></select>
        </div>
        <div class="set-sublabel">Accent color</div>
        <div class="swatches" id="swatches"></div>
      </div>
      <div class="setting">
        <h3>🖼️ Photos &amp; Door Magnets</h3>
        <p>Pick a background photo; resized on your phone before upload.</p>
        <div class="row">
          <button onclick="document.getElementById('bgfile').click()">Upload photo</button>
          <button class="ghost" onclick="removeBg()">Remove</button>
        </div>
        <input id="bgfile" type="file" accept="image/*" style="display:none" onchange="uploadBg(this)">
        <div class="set-sublabel">Background dim</div>
        <div class="row"><input id="dim" type="range" min="0" max="90" value="55" oninput="setDim(this.value,true)" aria-label="Background dim"></div>
        <div class="set-sublabel">🧲 Door magnet photos (tap to set or replace)</div>
        <div class="magnet-grid" id="magnet-slots"></div>
      </div>
      <div class="setting">
        <h3>🔔 Expiry notifications</h3>
        <p id="push-status">Daily alert when items expire within 2 days. On iPhone, open this app from its Home Screen icon first.</p>
        <div class="row">
          <button onclick="enablePush()">Enable notifications</button>
          <button class="ghost" onclick="testPush()">Send test</button>
        </div>
      </div>
      <div class="setting">
        <h3>⭐ Staples (auto shopping list)</h3>
        <p style="color:var(--muted);font-size:14px;margin:0 0 8px">When a staple drops to its minimum, it is added to the shopping list automatically.</p>
        <div class="row">
          <input id="staple-name" class="wide" placeholder="e.g. Eggs" autocomplete="off">
          <input id="staple-min" type="number" min="0" step="any" value="2" aria-label="Minimum quantity" style="max-width:80px">
          <button onclick="addStaple()">Add</button>
        </div>
        <div id="staple-list" style="margin-top:8px"></div>
      </div>
      <div class="setting">
        <button class="expand-head" id="notes-head" aria-expanded="false"
          aria-controls="notes-box" onclick="toggleNotes()" style="font-size:16px">
          <span>📝 Feedback &amp; Notes</span><span class="chevron">▶</span>
        </button>
        <div id="notes-box" style="display:none;margin-top:8px">
          <p style="color:var(--muted);font-size:14px;margin:0 0 8px">Jot down household notes, feature ideas, or bugs to fix later. Saved on your Pi.</p>
          <div class="row">
            <input id="note-author" placeholder="Your name (optional)" maxlength="40" autocomplete="off" style="flex:1 0 100%;font-size:15px;padding:9px 10px">
          </div>
          <div class="row" style="margin-top:8px">
            <textarea id="note-text" rows="2" maxlength="1000" placeholder="Write a note or feedback…" style="width:100%;box-sizing:border-box;font-size:15px;padding:10px;border-radius:10px;border:1px solid #cbd5e1;background:var(--input);color:var(--text)"></textarea>
          </div>
          <div class="row" style="margin-top:8px">
            <button type="button" onclick="addNote()">Save note</button>
          </div>
          <div id="notes-list" style="margin-top:8px"></div>
        </div>
      </div>
    </div>
    <div class="card dev-tools-card">
      <button type="button" class="expand-head" id="dev-tools-head" aria-expanded="false"
        aria-controls="dev-tools-box" onclick="toggleDevTools()" style="font-size:16px">
        <span>🛠️ Developer &amp; Admin Tools</span><span class="chevron">▶</span>
      </button>
      <div id="dev-tools-box" class="dev-tools-box" style="display:none">
        <div class="setting">
          <button class="expand-head" id="logs-head" aria-expanded="false"
            aria-controls="logs-box" onclick="toggleApiLogs()" style="font-size:16px">
            <span>📡 API Call Logs</span><span class="chevron">▶</span>
          </button>
          <div id="logs-box" style="display:none;margin-top:8px">
            <p id="logs-summary" style="color:var(--muted);font-size:13px;margin:0 0 8px">Tracks who/what called the Pi API (last 200 calls; secrets are never logged).</p>
            <div class="row">
              <select id="log-actor" onchange="loadApiLogs()" aria-label="Filter by caller" style="flex:1">
                <option value="">All callers</option>
                <option value="Browser">Browser</option>
                <option value="API Token">API Token</option>
                <option value="Login">Login</option>
                <option value="Unauthenticated">Unauthenticated</option>
              </select>
              <select id="log-status" onchange="loadApiLogs()" aria-label="Filter by status" style="flex:1">
                <option value="">All statuses</option>
                <option value="err">Errors (4xx/5xx)</option>
              </select>
            </div>
            <div class="row" style="margin-top:8px">
              <button type="button" class="ghost" onclick="loadApiLogs()">↻ Refresh</button>
              <button type="button" class="ghost" onclick="exportApiLogs()">⬇ Export CSV</button>
              <button type="button" class="danger" onclick="clearApiLogs()">Clear logs</button>
            </div>
            <div id="logs-list" class="log-list"></div>
          </div>
        </div>
        <div class="setting">
          <button class="expand-head" id="hist-head" aria-expanded="false"
            aria-controls="hist-box" onclick="toggleHist()" style="font-size:16px">
            <span>📊 Consumption history</span><span class="chevron">▶</span>
          </button>
          <div id="hist-box" style="display:none;margin-top:8px">
            <p id="hist-summary" style="color:var(--muted);font-size:14px;margin:0 0 8px">Loading…</p>
            <div class="row">
              <div class="field"><label for="hist-from">From</label><div class="date-input-wrap no-ph"><input type="date" id="hist-from" aria-label="From date"></div></div>
              <div class="field"><label for="hist-to">To</label><div class="date-input-wrap no-ph"><input type="date" id="hist-to" aria-label="To date"></div></div>
            </div>
            <div class="row" style="margin-top:8px">
              <select id="hist-reason" aria-label="Reason filter" style="flex:1">
                <option value="">All reasons</option>
                <option value="used_up">Used up</option>
                <option value="zero">Qty to zero</option>
                <option value="manual">Removed manually</option>
                <option value="expired">☠️ Expired / tossed</option>
              </select>
              <select id="hist-wasted" aria-label="Wasted filter" style="flex:1">
                <option value="">Wasted: all</option>
                <option value="1">Wasted only</option>
                <option value="0">Not wasted</option>
              </select>
            </div>
            <div class="row" style="margin-top:8px">
              <select id="hist-sort" aria-label="Sort" style="flex:1 0 100%">
                <option value="removed_desc">Newest first</option>
                <option value="removed_asc">Oldest first</option>
                <option value="name">Name A–Z</option>
                <option value="canonical">Item group</option>
                <option value="qty_desc">Quantity high–low</option>
              </select>
            </div>
            <div class="row" style="margin-top:8px">
              <button class="ghost" onclick="previewHist()">👁 Preview</button>
              <button onclick="exportHist()">⬇ Export Excel (.xlsx)</button>
            </div>
            <p id="hist-preview-note" style="color:var(--muted);font-size:13px;margin:8px 0 0"></p>
            <div id="hist-list" style="font-size:14px"></div>
          </div>
        </div>
        <div class="setting">
          <h3>💾 Data &amp; backups</h3>
          <p>Export the inventory as a spreadsheet file, or download a full backup.
          Auto-backup runs daily on the Pi (keeps 14 days). Last: <span id="last-backup">—</span></p>
          <div class="row">
            <button class="ghost" onclick="downloadFile('/api/export.csv','fridge-inventory.csv')">Export CSV</button>
            <button class="ghost" onclick="downloadFile('/api/backup.db','fridge-backup.db')">Backup database</button>
          </div>
        </div>
        <div class="setting">
          <h3>🕒 Time zone</h3>
          <p style="color:var(--muted);font-size:14px;margin:0 0 8px">Used for expiry dates and the 8 a.m. reminder. Server time now: <span id="server-time">…</span></p>
          <select id="timezone" onchange="saveSetting('timezone',this.value);setTimeout(load,300)">
            <option value="America/Los_Angeles">Los Angeles (Pacific)</option>
            <option value="America/Denver">Denver (Mountain)</option>
            <option value="America/Chicago">Chicago (Central)</option>
            <option value="America/New_York">New York (Eastern)</option>
            <option value="Asia/Ho_Chi_Minh">Ho Chi Minh City</option>
            <option value="UTC">UTC</option>
          </select>
        </div>
        <div class="setting">
          <h3>🔑 Change password</h3>
          <p>Changing it logs out all devices; everyone signs in again with the new one.</p>
          <div class="row">
            <input id="pw-cur" type="password" placeholder="Current password" autocomplete="current-password" style="flex:1 0 100%">
            <input id="pw-new" type="password" placeholder="New password" autocomplete="new-password" style="flex:1 0 100%">
            <button onclick="changePw()" style="flex:1 0 100%">Change password</button>
          </div>
        </div>
      </div>
    </div>
    <p style="color:var(--muted);font-size:12px;text-align:center;margin:14px 0 4px">Barcode data: Open Food Facts (ODbL).</p>
    <p style="color:var(--muted);font-size:12px;text-align:center;margin:0">Fridge Tracker v__VERSION__ · updated __UPDATED__</p>
  </div>
</main>
<div id="cp-modal" class="cp-modal" role="dialog" aria-modal="true" aria-labelledby="cp-modal-title" style="display:none" onclick="if(event.target===this)closeCookPlanModal()">
  <div class="cp-sheet" onclick="event.stopPropagation()">
    <div class="cp-handle" aria-hidden="true"></div>
    <div class="cp-mhead">
      <h2 id="cp-modal-title">New Cook Plan</h2>
      <button type="button" class="st-close" onclick="closeCookPlanModal()" aria-label="Close">×</button>
    </div>
    <div class="cp-mbody">
      <div id="cp-ai-undo" class="cp-ai-undo" style="display:none">
        <span id="cp-ai-undo-msg">✦ Filled by AI — review before saving</span>
        <button type="button" class="ghost" onclick="undoCookPlanAiFill()">Undo AI fill</button>
      </div>
      <div class="cp-field">
        <label for="cp-title">Dish name *</label>
        <input id="cp-title" type="text" maxlength="120" placeholder="e.g., Garlic Butter Salmon" autocomplete="off">
      </div>
      <div class="cp-field">
        <label for="cp-date">Target date (optional)</label>
        <div class="date-input-wrap" id="cp-date-wrap"><input id="cp-date" type="date" aria-label="Target date" oninput="syncDateWrap(this)" onchange="syncDateWrap(this)"><span class="date-ph">No target date</span></div>
      </div>
      <div class="cp-field">
        <div class="cp-lbl-row">
          <label>Add from fridge</label>
          <span class="cp-leg-green">Green = in fridge</span>
        </div>
        <div id="cp-fridge-chips" class="cp-pick-chips"></div>
      </div>
      <div class="cp-field">
        <div class="cp-lbl-row">
          <label for="cp-miss-input">Other / Missing ingredients</label>
          <span class="cp-leg-yellow">Yellow = not in fridge</span>
        </div>
        <div class="cp-miss-row">
          <input id="cp-miss-input" type="text" maxlength="120" placeholder="e.g., garlic, soy sauce..." autocomplete="off"
            onkeydown="if(event.key==='Enter'){event.preventDefault();addCookPlanManualIng();}">
          <button type="button" class="ghost cp-miss-add" onclick="addCookPlanManualIng()">Add</button>
        </div>
        <div id="cp-miss-chips" class="cp-miss-chips"></div>
      </div>
      <div class="cp-field">
        <label for="cp-steps">Notes / Steps (optional)</label>
        <textarea id="cp-steps" rows="3" maxlength="800" placeholder="Quick cooking notes..."></textarea>
      </div>
      <div id="cp-ai-box" class="cp-ai-box" style="display:none">
        <div class="cp-ai-box-head">
          <span>✦ AI Dish Assistant</span>
          <button type="button" class="cp-ai-x" onclick="toggleCookPlanAiBox(false)" aria-label="Hide AI assistant">×</button>
        </div>
        <div class="cp-ai-input-row">
          <input id="cp-ai-prompt" type="text" maxlength="400" placeholder="e.g., Garlic salmon bowl with spinach, or make it spicy..."
            autocomplete="off" onkeydown="if(event.key==='Enter'){event.preventDefault();runCookPlanAiAssist();}">
          <button type="button" id="cp-ai-go" class="cp-ai-go" onclick="runCookPlanAiAssist()">Fill</button>
        </div>
        <div id="cp-ai-status" class="cp-ai-status"></div>
      </div>
    </div>
    <div class="cp-mfoot">
      <button type="button" id="cp-ai-toggle" class="cp-ai-ico-btn" onclick="toggleCookPlanAiBox()" aria-label="AI Dish Assistant" title="Ask AI to create or revise this dish" aria-expanded="false">✦</button>
      <button type="button" class="ghost cp-cancel-btn" onclick="closeCookPlanModal()">Cancel</button>
      <button type="button" id="cp-save-btn" class="cp-save-btn" onclick="saveCookPlanModal()">Save Plan</button>
    </div>
  </div>
</div>
<div id="toast"><span id="toast-text"></span><button id="toast-undo" onclick="doUndo()">Undo</button></div>
<div id="action-hud" class="action-hud" role="status" aria-live="polite" aria-atomic="true"><div class="hud-card"><svg class="hud-svg" width="54" height="54" viewBox="0 0 54 54" fill="none" aria-hidden="true"><circle class="hud-fill" cx="27" cy="27" r="24"/><circle class="hud-ring" cx="27" cy="27" r="23" stroke-width="2.75" stroke-linecap="round" transform="rotate(-90 27 27)"/><g class="hud-ico hud-ico-ok"><path class="hud-check" d="M17.5 27.8 L24.2 34.4 L37 20.6" stroke-width="3.2" stroke-linecap="round" stroke-linejoin="round"/></g><g class="hud-ico hud-ico-shop"><path class="hud-ico-path" d="M15.5 19.5 h3.4 l2.4 11.2 h13.8 l2.2 -7.8 h-14.6" stroke-width="2.6" stroke-linecap="round" stroke-linejoin="round"/><circle class="hud-ico-dot" cx="22.8" cy="35.6" r="2"/><circle class="hud-ico-dot" cx="33.4" cy="35.6" r="2"/></g><g class="hud-ico hud-ico-cook"><path class="hud-ico-path" d="M19 31 v3.5 h16 V31 M19 30 c-2.8 -.4 -4.5 -2.7 -4 -5.3 c.4 -2.2 2.4 -3.7 4.6 -3.5 c1 -2.7 3.7 -4.4 6.7 -4.2 c3.1 .2 5.6 2.1 6.4 4.8 c2.3 .2 4.1 2.1 4.1 4.4 c0 2.2 -1.6 3.9 -3.8 3.8" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"/></g><g class="hud-ico hud-ico-used"><path class="hud-check" d="M17.5 27.8 L24.2 34.4 L37 20.6" stroke-width="3.2" stroke-linecap="round" stroke-linejoin="round"/></g></svg><div class="hud-title" id="hud-title"></div><div class="hud-sub" id="hud-sub"></div></div></div>
<div id="info-tip" role="tooltip" aria-live="polite"><div class="it-body"><div class="it-title" id="info-tip-title"></div><div class="it-text" id="info-tip-text"></div></div><button type="button" class="it-close" onclick="hideInfo()" aria-label="Close">✕</button></div>
<script>
let items=[], presets=[], frequent=[], shopping=[], staples=[], cookPlan=[], lastRecipes=[], editingId=null, editingInlineId=null, addMode='manual', buyingShopId=null, editingShopId=null;
const EDIT_ICO='<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M11 4H4a2 2 0 0 0-2 2v14a2 2 0 0 0 2 2h14a2 2 0 0 0 2-2v-7"/><path d="M18.5 2.5a2.121 2.121 0 0 1 3 3L12 15l-4 1 1-4 9.5-9.5z"/></svg>';
let sortBy='expiry', quickFilter='all', planFilter=false, zoneFilter='', aiSortIds=null, aiSortPrompt='', aiSortReason='';
const TIPS={
  scan:['🔍 Scan item','Opens your camera. Take a clear photo of the front label or best-by date — AI reads the name, quantity, unit, and expiry, and uses it as the item’s icon.'],
  photo:['🖼️ From photo','Pick an existing photo from your library — AI reads the label or expiry date and uses the photo as the item’s icon.'],
  barcode:['🏷️ Barcode','Opens your camera. Snap a sharp, close-up photo of the barcode to look up the product name and size on Open Food Facts.'],
  iconPhoto:['📷 Click to add Icon photo','Attach a custom thumbnail photo from your phone for this item without running AI label scanning.'],
  savePreset:['★ Save as quick-add','Saves the current name, quantity, unit, location, and expiry days as a one-tap chip under ⚡ Quick-add.'],
  quickAdd:['⚡ Quick-add','One-tap shortcuts for groceries you buy often. Tap a chip to fill the form, or × to delete it.'],
  voiceDraft:['🎙️ Voice / Quick Draft','Speak or type a full phrase (e.g. “2 packs chicken in freezer expires in 10 days”) and tap Fill. Pre-fills the form for your review without auto-saving.'],
  receipt:['🧾 Import receipt','Scan a receipt photo or paste text to import multiple items at once. You can review and edit every line before adding.'],
  cook:['🍳 Cook from what we have','Suggests meal ideas using your current inventory, prioritizing items expiring soon and skipping pantry basics like salt & pepper.'],
  genIcon:['🎨 Icon','Generates a clean AI flat icon for this item (cached and reused across matching items; counts toward the daily AI cap).'],
  need:['🛒 Add to shopping list','Adds 1 of this item to your Shopping list without removing it from inventory.'],
  bought:['Bought ✓','Pick which fridge compartment to put this item into and move it from Shopping into Inventory.']
};
let infoKey=null, infoPinned=false, infoBtn=null;
function showInfo(key, pin, btn){
  const t=TIPS[key]; if(!t) return;
  const box=document.getElementById('info-tip'); if(!box) return;
  if(infoBtn && infoBtn!==btn) infoBtn.classList.remove('on');
  infoKey=key; infoPinned=Boolean(pin); infoBtn=btn||null;
  if(infoBtn) infoBtn.classList.add('on');
  const toast=document.getElementById('toast');
  if(toast) toast.style.display='none';
  document.getElementById('info-tip-title').textContent=t[0];
  document.getElementById('info-tip-text').textContent=t[1];
  box.style.display='flex';
}
function hideInfo(){
  const box=document.getElementById('info-tip');
  if(box) box.style.display='none';
  if(infoBtn){ infoBtn.classList.remove('on'); infoBtn=null; }
  infoKey=null; infoPinned=false;
}
document.addEventListener('click',e=>{
  const btn=e.target.closest('.info-btn[data-tip]');
  if(btn){
    e.preventDefault(); e.stopPropagation();
    const k=btn.dataset.tip;
    if(infoPinned && infoKey===k && infoBtn===btn) hideInfo();
    else showInfo(k, true, btn);
    return;
  }
  if(infoKey && !e.target.closest('#info-tip')) hideInfo();
  if(!e.target.closest('#inv-toolbar')){ closeSearchSuggest(); closeSortMenu(); }
  if(!e.target.closest('.st-move-wrap')) document.querySelectorAll('.st-move-wrap.open').forEach(x=>x.classList.remove('open'));
  if(!e.target.closest('.st-added-wrap')) document.querySelectorAll('.st-added-wrap.open').forEach(x=>x.classList.remove('open'));
  if(!e.target.closest('.st-plan-wrap')) document.querySelectorAll('.st-plan-wrap.open').forEach(x=>x.classList.remove('open'));
  if(!e.target.closest('.plan-note-wrap')) document.querySelectorAll('.plan-note-wrap.open').forEach(x=>x.classList.remove('open'));
},true);
document.addEventListener('pointerover',e=>{
  if(e.pointerType!=='mouse' || infoPinned) return;
  const btn=e.target.closest('.info-btn[data-tip]');
  if(btn) showInfo(btn.dataset.tip, false, btn);
});
document.addEventListener('pointerout',e=>{
  if(e.pointerType!=='mouse' || infoPinned) return;
  const btn=e.target.closest('.info-btn[data-tip]');
  if(btn && (!e.relatedTarget || !btn.contains(e.relatedTarget))) hideInfo();
});
document.addEventListener('keydown',e=>{
  if(e.key==='Escape'){
    closeCookPlanModal();
    if(infoKey) hideInfo();
    closeSearchSuggest();
    closeSortMenu();
    document.querySelectorAll('.st-move-wrap.open,.st-added-wrap.open,.st-plan-wrap.open,.plan-note-wrap.open').forEach(x=>x.classList.remove('open'));
  }
});
function setAddMode(m){
  hideInfo();
  if(m!=='voice') stopVoiceRec();
  addMode=['manual','voice','scan','quick'].includes(m)?m:'manual';
  for(const k of ['manual','voice','scan','quick']){
    const btn=document.getElementById('add-mode-'+k);
    const panel=document.getElementById('add-panel-'+k);
    if(btn){ btn.classList.toggle('on',k===addMode); btn.setAttribute('aria-selected',String(k===addMode)); }
    if(panel) panel.style.display=(k===addMode)?'':'none';
  }
  if(addMode==='quick') loadPresets();
}
function toggleMoreOpts(force){
  const b=document.getElementById('more-opt-box');
  const h=document.getElementById('more-opt-head');
  if(!b||!h) return;
  const open=(force!==undefined)?Boolean(force):(b.style.display==='none');
  b.style.display=open?'':'none';
  h.setAttribute('aria-expanded',String(open));
}
function showSub(k){ show(k==='add'?'add':'inv'); }
function show(v){
  hideInfo();
  stopVoiceRec();
  closeSearchSuggest();
  closeSortMenu();
  const view=(v==='add')?'inv':v;
  for(const k of ['inv','cook','shop','set']){
    const el=document.getElementById('view-'+k);
    if(el) el.style.display=view===k?'':'none';
  }
  for(const k of ['inv','add','cook','shop','set']){
    const tb=document.getElementById('tab-'+k);
    if(tb) tb.className=v===k?'on':'';
  }
  document.getElementById('sub-add').style.display=v==='add'?'':'none';
  document.getElementById('sub-items').style.display=v==='add'?'none':'';
  document.getElementById('urgent-strip').style.display=v==='add'?'none':'';
  if(v==='cook'){ syncCookSections(); renderCookPlan(); renderCookPick(); }
  window.scrollTo(0, 0);
  document.documentElement.scrollTop = 0;
  document.body.scrollTop = 0;
}
const ACCENTS=['#0b7285','#1971c2','#2b8a3e','#e8590c','#c2255c','#6741d9','#343a40'];
function renderSwatches(){
  document.getElementById('swatches').innerHTML=ACCENTS.map(c=>
    `<button type="button" class="swatch${c===getComputedStyle(document.documentElement).getPropertyValue('--accent').trim()?' on':''}" style="background:${c}" onclick="setAccent('${c}')" aria-label="Accent ${c}"></button>`).join('');
}
async function saveSetting(key,value){
  await fetch('/api/settings',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({[key]:String(value)})});
}
function syncThemeColor(){
  const dark=document.documentElement.getAttribute('data-theme')==='dark'||
    (!document.documentElement.hasAttribute('data-theme')&&
     matchMedia('(prefers-color-scheme: dark)').matches);
  const accent=getComputedStyle(document.documentElement).getPropertyValue('--accent').trim();
  const m=document.querySelector('meta[name="theme-color"]');
  if(m) m.content=dark?'#0f172a':(accent||'#0b7285');
}
function setAccent(c){document.documentElement.style.setProperty('--accent',c);try{localStorage.setItem('fridge-accent',c);}catch(e){}saveSetting('accent',c);syncThemeColor();renderSwatches();}
function initSettingsUI(){
try{
  const sel=document.getElementById('theme-sel');
  if(sel){
    const lab=document.createElement('label');
    lab.style.cssText='display:flex;align-items:center;gap:8px;margin-top:10px;font-size:15px';
    const cb=document.createElement('input'); cb.type='checkbox';
    cb.checked=localStorage.getItem('fridge-doors')!=='0';
    cb.onchange=()=>localStorage.setItem('fridge-doors',cb.checked?'1':'0');
    lab.appendChild(cb); lab.appendChild(document.createTextNode('Fridge door opening animation'));
    sel.parentNode.appendChild(lab);
  }
}catch(e){}

// Make every Settings section expandable/collapsible
document.querySelectorAll('#view-set .setting').forEach(sec=>{
  const h=sec.querySelector('h3');
  if(!h) return;
  const body=document.createElement('div');
  body.className='setting-body'; body.style.display='none';
  while(h.nextSibling) body.appendChild(h.nextSibling);
  const btn=document.createElement('button');
  btn.className='expand-head'; btn.setAttribute('aria-expanded','false');
  btn.innerHTML='<span>'+h.innerHTML+'</span><span class="chevron">▶</span>';
  btn.onclick=()=>{
    const open=body.style.display==='none';
    body.style.display=open?'':'none';
    btn.setAttribute('aria-expanded',String(open));
  };
  h.replaceWith(btn);
  sec.appendChild(body);
});
}
initSettingsUI();
function renderMagnetSlots(list){
  const ms=document.getElementById('magnet-slots'); if(!ms) return;
  const bySlot={};
  (list||[]).forEach(m=>{bySlot[m.slot]=m;});
  ms.innerHTML=[0,1,2,3,4,5].map(i=>{
    const m=bySlot[i];
    const inp=`<input id="magnetfile${i}" type="file" accept="image/*" style="display:none" onchange="uploadMagnet(this,${i})">`;
    if(m){
      return `<div class="magnet-slot filled">`+
        `<img src="/magnet/${i}?v=${m.v}" alt="Magnet ${i+1}" onclick="document.getElementById('magnetfile${i}').click()">`+
        `<span class="ms-badge">#${i+1}</span>`+
        `<button type="button" class="ms-del" aria-label="Remove magnet ${i+1}" onclick="event.stopPropagation();deleteMagnet(${i})">✕</button>`+
        `${inp}</div>`;
    }
    return `<div class="magnet-slot">`+
      `<button type="button" class="ms-add" onclick="document.getElementById('magnetfile${i}').click()"><span>🧲</span><span>Slot ${i+1}</span></button>`+
      `${inp}</div>`;
  }).join('');
}
renderMagnetSlots([]);
let dimTimer=null;
function setDim(v,save){
  document.documentElement.style.setProperty('--dim',v/100);
  if(save){clearTimeout(dimTimer);dimTimer=setTimeout(()=>saveSetting('dim',v),400);}
}
async function loadSettings(){
  const r=await fetch('/api/settings'); if(r.status===401){location.reload();return;}
  const st=await r.json();
  if(st.accent){document.documentElement.style.setProperty('--accent',st.accent);try{localStorage.setItem('fridge-accent',st.accent);}catch(e){}}
  renderSwatches();
  if(st.dim!==undefined){document.getElementById('dim').value=st.dim;setDim(st.dim,false);}
  if(st.timezone)document.getElementById('timezone').value=st.timezone;
  if(st.server_time)document.getElementById('server-time').textContent=st.server_time;
  if(st.last_backup)document.getElementById('last-backup').textContent=st.last_backup;
  if(st.has_background) document.getElementById('bg').style.backgroundImage=`url(/background?v=${st.bg_version||0})`;
  renderMagnets(st.magnets);
  renderDoorNote(st.door_note);
}
async function uploadBg(input){
  const file=input.files[0]; if(!file) return;
  const img=new Image();
  const objUrl=URL.createObjectURL(file);
  img.onload=async()=>{
    URL.revokeObjectURL(objUrl);
    const max=1600, scale=Math.min(1,max/Math.max(img.width,img.height));
    const canvas=document.createElement('canvas');
    canvas.width=Math.round(img.width*scale); canvas.height=Math.round(img.height*scale);
    canvas.getContext('2d').drawImage(img,0,0,canvas.width,canvas.height);
    canvas.toBlob(async blob=>{
      const r=await fetch('/api/background',{method:'POST',
        headers:{'Content-Type':'image/jpeg'},body:blob});
      if(r.ok){document.getElementById('bg').style.backgroundImage=`url(/background?t=${Date.now()})`;alert('Background updated.');}
      else alert('Upload failed.');
    },'image/jpeg',0.82);
  };
  img.onerror=()=>URL.revokeObjectURL(objUrl);
  img.src=objUrl;
  input.value='';
}
async function removeBg(){
  await fetch('/api/background',{method:'DELETE'});
  document.getElementById('bg').style.backgroundImage='';
}
async function changePw(){
  const cur=document.getElementById('pw-cur').value, nw=document.getElementById('pw-new').value;
  if(nw.length<8){alert('New password must be at least 8 characters.');return;}
  const r=await fetch('/api/password',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({current:cur,new:nw})});
  if(r.ok){alert('Password changed. Please log in again.');location.reload();}
  else{const d=await r.json().catch(()=>({}));alert(d.error||'Change failed.');}
}
async function loadPresets(){
  const r=await fetch('/api/quick'); if(r.status===401){location.reload();return;}
  const d=await r.json();
  presets=d.pinned||[]; frequent=d.frequent||[];
  renderPresets();
}
const ZONE_ICO={Freezer:'❄️',Fridge:'🧊',Crisper:'🥬',Door:'🚪'};
function renderPresets(){
  const pinEl=document.getElementById('presets');
  if(pinEl){
    pinEl.innerHTML=presets.length?presets.map(p=>
      `<button type="button" class="quick-chip pinned" onclick="fillPreset(${p.id})"><span>${ZONE_ICO[p.location]||'🧊'} ${esc(p.name)}</span>`+
      `<span class="qc-meta">${p.qty}${p.unit?' '+esc(p.unit):''}</span>`+
      `<span class="x" role="button" aria-label="Unpin ${escAttr(p.name)}" onclick="event.stopPropagation();delPreset(${p.id})">×</span></button>`
    ).join(''):'<div class="quick-empty">No pinned items yet. Save one from Manual → More options → ★ Save quick-add.</div>';
  }
  const freqEl=document.getElementById('frequent-list');
  if(freqEl){
    freqEl.innerHTML=frequent.length?frequent.map((f,idx)=>
      `<button type="button" class="quick-chip" onclick="fillFrequent(${idx})"><span>${ZONE_ICO[f.location]||'🧊'} ${esc(f.name)}</span>`+
      `<span class="qc-meta">×${f.count}</span></button>`
    ).join(''):'<div class="quick-empty">Items you add 2+ times will appear here automatically.</div>';
  }
}
function setUnit(u){
  const sel=document.getElementById('unit');
  const norm={'pcs':'Pcs','pc':'Pcs','piece':'Pcs','pieces':'Pcs','l':'L','liter':'L',
    'liters':'L','litre':'L','lbs':'lb','pound':'lb','pounds':'lb','ounce':'oz',
    'ounces':'oz','packs':'pack','bags':'bag','boxes':'box','bottles':'bottle',
    'cans':'can','jars':'jar','cartons':'carton','gallons':'gallon'};
  let v=(u||'').trim(); v=norm[v.toLowerCase()]||v;
  if(v && ![...sel.options].some(o=>o.value===v)){
    const o=document.createElement('option');o.value=v;o.textContent=v;sel.appendChild(o);
  }
  sel.value=v;
}
const FRIDGE_LOCS=['Freezer','Fridge','Crisper','Door'];
function flashFields(els){
  clearTimeout(_voiceFlashTimer);
  document.querySelectorAll('.draft-flash').forEach(x=>x.classList.remove('draft-flash'));
  els.forEach(x=>x&&x.classList.add('draft-flash'));
  _voiceFlashTimer=setTimeout(()=>els.forEach(x=>x&&x.classList.remove('draft-flash')),1000);
}
function applyQuickItem(q){
  if(!q) return;
  setAddMode('manual');
  const nameEl=document.getElementById('name');
  const qtyEl=document.getElementById('qty');
  const unitEl=document.getElementById('unit');
  const locEl=document.getElementById('location');
  const kindEl=document.getElementById('kind');
  const expEl=document.getElementById('expiry');
  nameEl.value=q.name||'';
  qtyEl.value=(q.qty!==undefined&&q.qty!==null)?q.qty:1;
  setUnit(q.unit||'');
  locEl.value=FRIDGE_LOCS.includes(q.location)?q.location:'Fridge';
  kindEl.value=(q.kind==='cooked'?'cooked':'raw');
  setExpiry(q.expiry_days||0);
  const filled=[nameEl,qtyEl,locEl,kindEl];
  if(q.unit) filled.push(unitEl);
  if(q.expiry_days) filled.push(expEl);
  flashFields(filled);
  haptic(8);
  showToast('Filled — review & tap Add to Fridge');
  nameEl.focus();
}
function fillPreset(id){
  const p=presets.find(x=>x.id===id); if(p) applyQuickItem(p);
}
function fillFrequent(idx){
  const f=frequent[idx]; if(f) applyQuickItem(f);
}
async function savePreset(){
  const name=document.getElementById('name').value.trim(); if(!name){alert('Type an item name first.');return;}
  const exp=document.getElementById('expiry').value;
  const days=exp?Math.max(0,daysLeft(exp)||0):0;
  await fetch('/api/presets',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({name,qty:(v=>Number.isFinite(v)?v:1)(parseFloat(document.getElementById('qty').value)),
      unit:document.getElementById('unit').value.trim(),
      location:document.getElementById('location').value,
      kind:document.getElementById('kind').value,
      expiry_days:days})});
  await loadPresets();
  showToast('📌 Pinned '+name+' to Quick');
}
async function delPreset(id){
  if(!confirm('Unpin this quick-add item?')) return;
  await fetch('/api/presets/'+id,{method:'DELETE'}); loadPresets();
}
async function loadShop(){
  const r=await fetch('/api/shopping'); if(r.status===401){location.reload();return;}
  shopping=await r.json(); renderShop(); render();
}
function renderShop(){
  document.getElementById('shopcount').textContent=shopping.length;
  document.getElementById('itemcount').textContent=items.length;
  const el=document.getElementById('shoplist');
  if(!shopping.length){el.innerHTML='<div class="empty">Shopping list is empty.</div>';return;}
  const order=['Produce','Meat','Seafood','Dairy & Eggs','Frozen','Bakery','Pantry','Other'];
  el.innerHTML=order.filter(sec=>shopping.some(i=>(i.section||'Other')===sec)).map(sec=>
    `<div style="font-weight:700;color:var(--muted);margin:12px 0 4px">${sec}</div>`+
    shopping.filter(i=>(i.section||'Other')===sec).map(i=>{
      const defLoc=FRIDGE_LOCS.includes(i.default_location)?i.default_location:'Fridge';
      const isEd=(editingShopId===i.id);
      const curU=String(i.unit||'');
      const unitList=INLINE_UNITS.includes(curU)?INLINE_UNITS:[...INLINE_UNITS,curU];
      const sortBar=(buyingShopId===i.id)?`<div class="shop-sort-row" onclick="event.stopPropagation()">`+
        `<span class="shop-sort-lbl">Put away in:</span>`+
        FRIDGE_LOCS.map(z=>`<button type="button" class="shop-zone-btn${z===defLoc?' rec':''}" onclick="confirmBought(${i.id},'${z}')">${ZONE_ICO[z]} ${z}</button>`).join('')+
        `<button type="button" class="ghost" style="padding:5px 9px;font-size:12px;border-radius:999px" onclick="cancelBought()">Cancel</button></div>`:'';
      const editBar=isEd?`<div class="shop-edit-form" onclick="event.stopPropagation()">`+
        `<input id="se-name-${i.id}" value="${escAttr(i.name)}" placeholder="Item name" autocomplete="off" onkeydown="if(event.key==='Enter'){event.preventDefault();saveShopEdit(${i.id});}">`+
        `<div class="shop-edit-row">`+
        `<input id="se-qty-${i.id}" type="number" inputmode="decimal" min="0.1" step="any" value="${fmtNum(i.qty)}" style="flex:.8;min-width:74px" aria-label="Quantity" onkeydown="if(event.key==='Enter'){event.preventDefault();saveShopEdit(${i.id});}">`+
        `<select id="se-unit-${i.id}" style="flex:1.2;min-width:96px" aria-label="Unit">${unitList.map(u=>`<option value="${escAttr(u)}"${u===curU?' selected':''}>${u?esc(u):'— unit —'}</option>`).join('')}</select>`+
        `</div>`+
        `<div class="shop-edit-acts">`+
        `<button type="button" class="ghost" onclick="cancelShopEdit()">Cancel</button>`+
        `<button type="button" onclick="saveShopEdit(${i.id})">Save</button>`+
        `</div></div>`:'';
      const qtyTxt=fmtNum(i.qty)+(i.unit?' '+esc(pluralUnit(i.qty,i.unit)):'');
      return `<div class="item" data-shop-id="${i.id}"><div class="grow"><div class="name">${esc(i.name)}</div>
    <div class="shop-meta-row"><div class="st-stepper" onclick="event.stopPropagation()">
      <button type="button" onclick="bumpShop(${i.id},-1)" aria-label="Decrease shopping quantity">−</button>
      <div class="qty">${qtyTxt}</div>
      <button type="button" onclick="bumpShop(${i.id},1)" aria-label="Increase shopping quantity">+</button>
    </div></div></div>
    <div class="actions"><button type="button" class="shop-ico-btn" onclick="startShopEdit(${i.id})" aria-label="Edit shopping item" title="Edit">${EDIT_ICO}</button>
    <span class="info-pair"><button class="ghost" onclick="bought(${i.id})">Bought ✓</button><button type="button" class="info-btn" data-tip="bought" aria-label="Info: Bought">i</button></span>
    <button class="danger" onclick="delShop(${i.id})">✕</button></div>${editBar}${sortBar}</div>`;
    }).join('')
  ).join('');
}
function startShopEdit(id){
  buyingShopId=null;
  editingShopId=(editingShopId===id?null:id);
  playDoorSound('tap');
  renderShop();
  if(editingShopId===id){
    const n=document.getElementById('se-qty-'+id)||document.getElementById('se-name-'+id);
    if(n) n.focus();
  }
}
function cancelShopEdit(){
  editingShopId=null;
  renderShop();
}
async function saveShopEdit(id){
  const name=(document.getElementById('se-name-'+id)?.value||'').trim();
  const qv=parseFloat(document.getElementById('se-qty-'+id)?.value);
  const unit=(document.getElementById('se-unit-'+id)?.value||'').trim();
  if(!name){ showToast('⚠️ Item name is required'); return; }
  if(!Number.isFinite(qv)||qv<=0){ showToast('⚠️ Enter a valid quantity'); return; }
  const r=await fetch('/api/shopping/'+id,{method:'PATCH',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({name,qty:qv,unit})});
  if(r.status===401){ location.reload(); return; }
  if(!r.ok){
    const d=await r.json().catch(()=>({}));
    showToast('⚠️ '+(d.error||'Save failed'));
    return;
  }
  editingShopId=null;
  haptic(10);
  await loadShop();
  showActionHud('Changes Saved', name+' · '+fmtNum(qv)+(unit?' '+unit:''));
}
async function bumpShop(id,delta){
  const s=shopping.find(x=>x.id===id); if(!s) return;
  const next=Math.round((Number(s.qty||1)+delta)*1000)/1000;
  if(next<=0){
    if(confirm('Remove '+s.name+' from shopping list?')){
      await delShop(id);
    }
    return;
  }
  const r=await fetch('/api/shopping/'+id,{method:'PATCH',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({qty:next})});
  if(r.status===401){ location.reload(); return; }
  if(r.ok){ haptic(6); await loadShop(); }
}
async function addShop(){
  const name=document.getElementById('shop-name').value.trim(); if(!name) return;
  await fetch('/api/shopping',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({name,qty:parseFloat(document.getElementById('shop-qty').value)||1})});
  document.getElementById('shop-name').value=''; document.getElementById('shop-qty').value='1';
  loadShop();
}
function findShoppingItem(i){
  const key=String((i&&i.name)||'').trim().toLowerCase();
  if(!key) return null;
  return shopping.find(s=>String(s.name||'').trim().toLowerCase()===key)||null;
}
function isInShopping(i){ return Boolean(findShoppingItem(i)); }
async function need(id){
  const i=items.find(x=>x.id===id); if(!i) return;
  const existing=findShoppingItem(i);
  if(existing){
    await fetch('/api/shopping/'+existing.id,{method:'DELETE'});
    await loadShop();
    showToast('Removed '+i.name+' from shopping list');
    return;
  }
  await fetch('/api/shopping',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({name:i.name,qty:1,unit:i.unit})});
  haptic(10);
  await loadShop();
  showActionHud('Added to Shopping', i.name, 'shop');
}
function bought(id){
  editingShopId=null;
  buyingShopId=(buyingShopId===id?null:id);
  playDoorSound('tap');
  renderShop();
}
function cancelBought(){
  buyingShopId=null;
  renderShop();
}
async function confirmBought(id,loc){
  buyingShopId=null;
  haptic(10);
  const r=await fetch('/api/shopping/'+id+'/bought',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({location:loc})});
  const d=await r.json().catch(()=>({}));
  if(r.ok&&d.id) lastAddedId=d.id;
  loadShop(); load();
  if(r.ok){
    const qtyLbl=fmtNum(d.qty)+(d.unit?' '+d.unit:'');
    showActionHud('Put Away', d.name+' ('+qtyLbl+') · '+d.location, 'ok');
  }
}
async function delShop(id){
  await fetch('/api/shopping/'+id,{method:'DELETE'}); loadShop();
}
function syncDateWrap(el){
  const w=el&&el.closest('.date-input-wrap');
  if(w) w.classList.toggle('has-val', Boolean(el.value));
}
function syncExpiryState(){
  syncDateWrap(document.getElementById('expiry'));
}
function setExpiry(days){
  const el=document.getElementById('expiry');
  if(!days){ el.value=''; syncExpiryState(); return; }
  const d=new Date();
  d.setDate(d.getDate()+days);
  const y=d.getFullYear(), m=String(d.getMonth()+1).padStart(2,'0'), day=String(d.getDate()).padStart(2,'0');
  el.value=`${y}-${m}-${day}`;
  syncExpiryState();
}
async function refreshPage(btn){
  const icon=document.getElementById('refresh-icon');
  icon.style.transition='transform .7s ease';
  icon.style.transform='rotate(360deg)';
  btn.disabled=true;
  await loadAll();
  btn.disabled=false;
  hideInfo();
  const t=document.getElementById('toast');
  document.getElementById('toast-undo').style.display='none';
  document.getElementById('toast-text').textContent=
    'Updated '+new Date().toLocaleTimeString([], {hour:'numeric',minute:'2-digit',second:'2-digit'});
  t.style.display='flex';
  clearTimeout(undoTimer);
  undoTimer=setTimeout(()=>{t.style.display='none';},2000);
  setTimeout(()=>{icon.style.transition='none';icon.style.transform='';},720);
}
const SUN_ICO='<svg width="19" height="19" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="12" cy="12" r="4"/><path d="M12 2v2"/><path d="M12 20v2"/><path d="m4.93 4.93 1.41 1.41"/><path d="m17.66 17.66 1.41 1.41"/><path d="M2 12h2"/><path d="M20 12h2"/><path d="m6.34 17.66-1.41 1.41"/><path d="m19.07 4.93-1.41 1.41"/></svg>';
const MOON_ICO='<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M21 12.79A9 9 0 1 1 11.21 3 7 7 0 0 0 21 12.79z"/></svg>';
function isDarkNow(){
  const a=document.documentElement.getAttribute('data-theme');
  return a==='dark'||(!a&&matchMedia('(prefers-color-scheme: dark)').matches);
}
function syncThemeBtn(){
  const b=document.getElementById('theme-btn'); if(!b) return;
  const dark=isDarkNow();
  b.innerHTML=dark?SUN_ICO:MOON_ICO;
  b.setAttribute('aria-label',dark?'Switch to light mode':'Switch to dark mode');
  b.setAttribute('title',dark?'Switch to light mode':'Switch to dark mode');
}
function toggleThemeQuick(){
  setTheme(isDarkNow()?'light':'dark');
  playDoorSound('tap');
  haptic(6);
}
function setTheme(t){
  if(t==='system') document.documentElement.removeAttribute('data-theme');
  else document.documentElement.setAttribute('data-theme',t);
  try{localStorage.setItem('fridge-theme',t);syncThemeColor();}catch(e){}
  const sel=document.getElementById('theme-sel'); if(sel) sel.value=t;
  syncThemeBtn();
}
try{const _t=localStorage.getItem('fridge-theme'); if(_t) setTheme(_t);}catch(e){}
syncThemeColor();
syncThemeBtn();
let urgentFilter='';
function setUrgent(f){ urgentFilter=(urgentFilter===f?'':f); render(); }
function renderUrgent(){
  const el=document.getElementById('urgent-strip'); if(!el) return;
  const exp=items.filter(i=>{const n=daysLeft(i.expiry);return n!==null&&n<=0;}).length;
  const soon=items.filter(i=>{const n=daysLeft(i.expiry);return n!==null&&n>0&&n<=3;}).length;
  try{
    if(exp&&navigator.setAppBadge) navigator.setAppBadge(exp);
    else if(navigator.clearAppBadge) navigator.clearAppBadge();
  }catch(e){}
  el.innerHTML=
    (exp?`<button class="urgent-pill exp ${urgentFilter==='exp'?'on-exp':''}" onclick="setUrgent('exp')">☠️ ${exp} expired</button>`:'')+
    (soon?`<button class="urgent-pill soon ${urgentFilter==='soon'?'on-soon':''}" onclick="setUrgent('soon')">⏰ ${soon} expiring soon</button>`:'')+
    ((exp||soon)&&urgentFilter?`<button class="urgent-pill" onclick="setUrgent('')">✕ Clear filter</button>`:'');
}

const MAGNET_POS=[
  ['left',16,16,-4], ['right',16,16,3],
  ['left',12,37,2],  ['right',12,37,-3],
  ['left',18,62,3],  ['right',18,62,-2]
];
let audioCtx=null;
function soundEnabled(){
  try{ return localStorage.getItem('fridge-sound')!=='0'; }catch(e){ return true; }
}
const SND_ON='<svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><polygon points="11 5 6 9 2 9 2 15 6 15 11 19 11 5"/><path d="M15.5 8.5a5 5 0 0 1 0 7"/><path d="M19 5a9 9 0 0 1 0 14"/></svg>';
const SND_OFF='<svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><polygon points="11 5 6 9 2 9 2 15 6 15 11 19 11 5"/><line x1="23" y1="9" x2="17" y2="15"/><line x1="17" y1="9" x2="23" y2="15"/></svg>';
function syncSoundBtn(){
  const b=document.getElementById('sound-btn'); if(!b) return;
  const on=soundEnabled();
  b.innerHTML=on?SND_ON:SND_OFF;
  b.classList.toggle('muted',!on);
  b.setAttribute('aria-pressed',String(on));
  b.setAttribute('aria-label',on?'Mute sound effects':'Unmute sound effects');
}
function toggleSound(){
  const next=!soundEnabled();
  try{ localStorage.setItem('fridge-sound',next?'1':'0'); }catch(e){}
  syncSoundBtn();
  if(next) playDoorSound('tap');
}
function getAudioCtx(){
  try{
    const AC=window.AudioContext||window.webkitAudioContext;
    if(!AC) return null;
    if(!audioCtx) audioCtx=new AC();
    if(audioCtx.state==='suspended') audioCtx.resume().catch(()=>{});
    return audioCtx;
  }catch(e){ return null; }
}
function playDoorSound(kind){
  if(!soundEnabled()) return;
  const ctx=getAudioCtx(); if(!ctx) return;
  try{
    const now=ctx.currentTime;
    if(kind==='open'){
      const len=Math.floor(ctx.sampleRate*0.13);
      const buf=ctx.createBuffer(1,len,ctx.sampleRate);
      const data=buf.getChannelData(0);
      for(let i=0;i<len;i++) data[i]=(Math.random()*2-1)*(1-i/len);
      const src=ctx.createBufferSource(); src.buffer=buf;
      const flt=ctx.createBiquadFilter(); flt.type='bandpass';
      flt.frequency.setValueAtTime(950,now);
      flt.frequency.exponentialRampToValueAtTime(380,now+0.12);
      flt.Q.value=1.8;
      const g=ctx.createGain();
      g.gain.setValueAtTime(0.001,now);
      g.gain.linearRampToValueAtTime(0.11,now+0.02);
      g.gain.exponentialRampToValueAtTime(0.001,now+0.13);
      src.connect(flt); flt.connect(g); g.connect(ctx.destination);
      src.start(now); src.stop(now+0.13);
      const osc=ctx.createOscillator(); osc.type='sine';
      osc.frequency.setValueAtTime(145,now);
      osc.frequency.exponentialRampToValueAtTime(88,now+0.07);
      const og=ctx.createGain();
      og.gain.setValueAtTime(0.06,now);
      og.gain.exponentialRampToValueAtTime(0.001,now+0.075);
      osc.connect(og); og.connect(ctx.destination);
      osc.start(now); osc.stop(now+0.08);
    }else if(kind==='close'){
      const reduce=matchMedia('(prefers-reduced-motion: reduce)').matches;
      const t=now+(reduce?0.01:0.46);
      const osc=ctx.createOscillator(); osc.type='sine';
      osc.frequency.setValueAtTime(112,t);
      osc.frequency.exponentialRampToValueAtTime(44,t+0.12);
      const og=ctx.createGain();
      og.gain.setValueAtTime(0.001,t);
      og.gain.linearRampToValueAtTime(0.18,t+0.012);
      og.gain.exponentialRampToValueAtTime(0.001,t+0.13);
      osc.connect(og); og.connect(ctx.destination);
      osc.start(t); osc.stop(t+0.14);
      const len=Math.floor(ctx.sampleRate*0.032);
      const buf=ctx.createBuffer(1,len,ctx.sampleRate);
      const data=buf.getChannelData(0);
      for(let i=0;i<len;i++) data[i]=(Math.random()*2-1)*(1-i/len);
      const src=ctx.createBufferSource(); src.buffer=buf;
      const flt=ctx.createBiquadFilter(); flt.type='lowpass'; flt.frequency.value=620;
      const g=ctx.createGain();
      g.gain.setValueAtTime(0.09,t);
      g.gain.exponentialRampToValueAtTime(0.001,t+0.032);
      src.connect(flt); flt.connect(g); g.connect(ctx.destination);
      src.start(t); src.stop(t+0.035);
    }else if(kind==='drawer'){
      const len=Math.floor(ctx.sampleRate*0.085);
      const buf=ctx.createBuffer(1,len,ctx.sampleRate);
      const data=buf.getChannelData(0);
      for(let i=0;i<len;i++){
        const env=Math.sin(Math.PI*(i/len));
        data[i]=(Math.random()*2-1)*env*0.35;
      }
      const src=ctx.createBufferSource(); src.buffer=buf;
      const flt=ctx.createBiquadFilter(); flt.type='bandpass'; flt.frequency.value=540; flt.Q.value=1.4;
      const g=ctx.createGain();
      g.gain.setValueAtTime(0.08,now);
      g.gain.exponentialRampToValueAtTime(0.001,now+0.09);
      src.connect(flt); flt.connect(g); g.connect(ctx.destination);
      src.start(now); src.stop(now+0.095);
    }else if(kind==='tap'){
      const osc=ctx.createOscillator(); osc.type='triangle';
      osc.frequency.setValueAtTime(520,now);
      osc.frequency.exponentialRampToValueAtTime(240,now+0.035);
      const g=ctx.createGain();
      g.gain.setValueAtTime(0.05,now);
      g.gain.exponentialRampToValueAtTime(0.001,now+0.04);
      osc.connect(g); g.connect(ctx.destination);
      osc.start(now); osc.stop(now+0.045);
    }
  }catch(e){}
}
function haptic(ms){
  try{ if(navigator.vibrate) navigator.vibrate(ms||10); }catch(e){}
}
syncSoundBtn();
function wobbleOne(img){
  if(!img||matchMedia('(prefers-reduced-motion: reduce)').matches) return;
  img.classList.remove('wobble');
  void img.offsetWidth;
  img.classList.add('wobble');
  const clear=()=>img.classList.remove('wobble');
  img.addEventListener('animationend',clear,{once:true});
  setTimeout(clear,420);
}
function wobbleMagnets(){
  if(matchMedia('(prefers-reduced-motion: reduce)').matches) return;
  document.querySelectorAll('#doors .magnet').forEach(wobbleOne);
}
function renderMagnets(list){
  document.querySelectorAll('#doors .magnet').forEach(m=>m.remove());
  const leftDoor=document.querySelector('#doors .door.left');
  const rightDoor=document.querySelector('#doors .door.right');
  if(leftDoor && rightDoor){
    (list||[]).forEach(m=>{
      const s=m.slot%6, pos=MAGNET_POS[s];
      const door=s%2===0?leftDoor:rightDoor;
      const img=document.createElement('img');
      img.className='magnet'; img.src=`/magnet/${m.slot}?v=${m.v}`;
      img.alt=''; img.decoding='async';
      img.style[pos[0]]=pos[1]+'%'; img.style.top=pos[2]+'%';
      img.style.setProperty('--rot',pos[3]+'deg');
      img.onclick=e=>{e.stopPropagation();wobbleOne(img);playDoorSound('tap');haptic(6);};
      door.appendChild(img);
    });
  }
  renderMagnetSlots(list);
}
async function uploadMagnet(input,slot){
  const file=input.files[0]; if(!file) return;
  const img=new Image();
  const objUrl=URL.createObjectURL(file);
  img.onload=()=>{
    URL.revokeObjectURL(objUrl);
    const max=480, scale=Math.min(1,max/Math.max(img.width,img.height));
    const canvas=document.createElement('canvas');
    canvas.width=Math.round(img.width*scale); canvas.height=Math.round(img.height*scale);
    canvas.getContext('2d').drawImage(img,0,0,canvas.width,canvas.height);
    canvas.toBlob(async blob=>{
      const r=await fetch('/api/magnet/'+slot,{method:'POST',headers:{'Content-Type':'image/jpeg'},body:blob});
      if(r.ok){await loadSettings(); showToast('🧲 Magnet #'+(slot+1)+' saved');}
      else showToast('⚠️ Magnet upload failed');
    },'image/jpeg',0.8);
  };
  img.onerror=()=>URL.revokeObjectURL(objUrl);
  img.src=objUrl;
  input.value='';
}
async function deleteMagnet(slot){
  const r=await fetch('/api/magnet/'+slot,{method:'DELETE'});
  if(r.ok){await loadSettings(); showToast('Magnet #'+(slot+1)+' removed');}
  else showToast('⚠️ Could not remove magnet');
}
let doorTimer=null, wobbleTimer=null, vaporTimer=null, frostTimer=null, doorsInit=false, lastAddedId=null;
function triggerVapor(){
  const v=document.getElementById('vapor');
  if(!v||matchMedia('(prefers-reduced-motion: reduce)').matches) return;
  clearTimeout(vaporTimer);
  v.classList.remove('puff');
  void v.offsetWidth;
  v.classList.add('puff');
  vaporTimer=setTimeout(()=>v.classList.remove('puff'),840);
}
function triggerFrostSheen(){
  if(matchMedia('(prefers-reduced-motion: reduce)').matches) return;
  clearTimeout(frostTimer);
  const el=document.querySelector('.freezer-head');
  if(!el) return;
  el.classList.remove('frost-sheen');
  void el.offsetWidth;
  el.classList.add('frost-sheen');
  frostTimer=setTimeout(()=>el.classList.remove('frost-sheen'),720);
}
function openDoors(){
  document.documentElement.classList.remove('doors-wait','no-doors');
  const d=document.getElementById('doors');
  const light=document.getElementById('fridge-light');
  clearTimeout(doorTimer); clearTimeout(wobbleTimer);
  playDoorSound('open');
  if(light) light.classList.add('on');
  if(!d){ endSplash(); return; }
  const reduce=matchMedia('(prefers-reduced-motion: reduce)').matches;
  if(reduce){
    d.classList.remove('animating');
    d.classList.add('open','gone');
    endSplash();
    return;
  }
  wobbleMagnets();
  d.classList.remove('gone');
  d.classList.add('animating','open');
  triggerVapor();
  setTimeout(triggerFrostSheen,220);
  doorTimer=setTimeout(()=>{
    d.classList.remove('animating');
    d.classList.add('gone');
    endSplash();
  },580);
}
function closeDoors(){
  hideInfo();
  document.documentElement.classList.remove('no-doors');
  const d=document.getElementById('doors'); if(!d) return;
  const light=document.getElementById('fridge-light');
  const v=document.getElementById('vapor');
  clearTimeout(doorTimer); clearTimeout(wobbleTimer); clearTimeout(vaporTimer);
  if(v) v.classList.remove('puff');
  if(light) light.classList.remove('on');
  playDoorSound('close');
  haptic(10);
  const reduce=matchMedia('(prefers-reduced-motion: reduce)').matches;
  if(reduce){
    d.classList.remove('animating','open','gone');
    return;
  }
  d.classList.remove('animating');
  d.classList.add('open');
  d.classList.remove('gone');
  void d.offsetWidth;
  d.classList.add('animating');
  d.classList.remove('open');
  wobbleTimer=setTimeout(wobbleMagnets,500);
  doorTimer=setTimeout(()=>d.classList.remove('animating'),580);
}
function maybeOpenDoors(){
  if(doorsInit) return;
  doorsInit=true;
  const d=document.getElementById('doors');
  const light=document.getElementById('fridge-light');
  if(!d){ document.documentElement.classList.remove('doors-wait'); return; }
  let play=true;
  try{
    if(localStorage.getItem('fridge-doors')==='0') play=false;
    if(sessionStorage.getItem('fridge-doors-played')) play=false;
    sessionStorage.setItem('fridge-doors-played','1');
  }catch(e){}
  if(!play || matchMedia('(prefers-reduced-motion: reduce)').matches){
    document.documentElement.classList.remove('doors-wait');
    d.classList.add('open','gone');
    if(light) light.classList.add('on');
    endSplash(); return;
  }
  d.classList.remove('open','gone');
}
let splashDone=false;
function endSplash(){
  if(splashDone) return; splashDone=true;
  document.body.classList.remove('splash');
  setTimeout(()=>{const sp=document.getElementById('splash'); if(sp) sp.remove();},900);
}
async function load(){ const r=await fetch('/api/items'); if(r.status===401){location.reload();return;} items=await r.json(); render(); }
async function loadAll(){
  const r=await fetch('/api/bootstrap');
  if(r.status===401){location.reload();return;}
  const d=await r.json();
  items=d.items; presets=d.presets; frequent=d.frequent||[]; shopping=d.shopping; staples=d.staples||[]; cookPlan=d.cook_plan||[]; renderStaples();
  document.getElementById('last-updated').textContent='Synced '+
    new Date().toLocaleTimeString([], {hour:'numeric',minute:'2-digit'});
  render(); renderPresets(); renderShop(); syncCookSections(); renderCookPlan(); applySettings(d.settings); maybeOpenDoors();
}
function applySettings(st){
  if(st.accent){document.documentElement.style.setProperty('--accent',st.accent);try{localStorage.setItem('fridge-accent',st.accent);}catch(e){}}
  renderSwatches(); syncThemeColor();
  if(st.last_backup) document.getElementById('last-backup').textContent=st.last_backup;
  if(st.dim!==undefined){document.getElementById('dim').value=st.dim;setDim(st.dim,false);}
  if(st.timezone)document.getElementById('timezone').value=st.timezone;
  if(st.server_time)document.getElementById('server-time').textContent=st.server_time;
  if(st.has_background) document.getElementById('bg').style.backgroundImage=`url(/background?v=${st.bg_version||0})`;
  renderMagnets(st.magnets);
  renderDoorNote(st.door_note);
}
function daysLeft(d){ if(!d) return null;
  return Math.round((new Date(d+'T00:00')-new Date(new Date().toDateString()))/864e5); }
function expiryHtml(d){ const n=daysLeft(d); if(n===null) return '';
  if(n<0) return '<span class="exp-pill expired">☠️ expired '+(-n)+'d ago</span>';
  if(n===0) return '<span class="exp-pill expired">⚠️ expires today</span>';
  if(n<=3) return '<span class="exp-pill soon">⏰ expires in '+n+'d</span>';
  return '<span class="exp-pill">📅 expires '+esc(d)+'</span>'; }
function localDateStr(d){
  return d.getFullYear()+'-'+String(d.getMonth()+1).padStart(2,'0')+'-'+
    String(d.getDate()).padStart(2,'0');
}
function escAttr(s){
  return esc(s).replace(/"/g,'&quot;').replace(/'/g,'&#39;');
}
function esc(s){ const e=document.createElement('div'); e.textContent=s; return e.innerHTML; }
const EMOJI=[[/egg/,'🥚'],[/milk/,'🥛'],[/cheese/,'🧀'],[/chicken/,'🍗'],[/beef|steak/,'🥩'],
[/pork|bacon|ham/,'🥓'],[/fish|salmon|tuna|shrimp/,'🐟'],[/rice/,'🍚'],[/bread|loaf|bun/,'🍞'],
[/tofu/,'⬜'],[/yogurt/,'🍦'],[/dumpling|gyoza/,'🥟'],[/noodle|ramen|pasta/,'🍜'],
[/apple/,'🍎'],[/banana/,'🍌'],[/orange|lemon|lime/,'🍊'],[/berry|berries/,'🫐'],
[/coconut/,'🥥'],[/avocado/,'🥑'],[/tomato/,'🍅'],[/carrot/,'🥕'],[/potato/,'🥔'],
[/onion|garlic/,'🧅'],[/spinach|lettuce|kale|greens/,'🥬'],[/mushroom/,'🍄'],
[/butter/,'🧈'],[/juice/,'🧃'],[/coffee/,'☕'],[/tea/,'🍵'],[/beer/,'🍺'],[/wine/,'🍷'],
[/cake|cookie|chocolate/,'🍰'],[/ice cream/,'🍨'],[/soup/,'🍲'],[/sauce|ketchup/,'🥫'],[/gà|vit|duck/,'🍗'],[/thịt|heo|bò/,'🥩'],
[/cá|mực/,'🐟'],[/tôm|cua/,'🦐'],[/trứng/,'🥚'],[/sữa/,'🥛'],[/gạo|cơm/,'🍚'],
[/phở|bún|mì/,'🍜'],[/rau|cải/,'🥬'],[/cà phê/,'☕'],[/trà/,'🍵'],
[/bánh/,'🍰'],[/chuối/,'🍌'],[/cam|chanh/,'🍊'],[/táo/,'🍎'],[/dừa/,'🥥'],
[/đậu|tofu/,'⬜'],[/nước mắm|tương/,'🥫'],[/ớt/,'🌶️'],[/tỏi|hành/,'🧅']];
const EMOJI_RE=EMOJI.map(([re,e])=>[new RegExp('(^|[^\\p{L}\\p{M}\\p{N}])(?:'+re.source+')s?(?![\\p{L}\\p{M}\\p{N}])','u'),e]);
function itemIcon(i){
  if(i.photo) return `<img class="thumb" width="46" height="46" decoding="async" src="/item-photo/${i.id}?v=${i.photo}" alt="">`;
  const n=i.name.toLowerCase();
  const hit=EMOJI_RE.find(([re])=>re.test(n));
  return `<div class="thumb-emoji">${hit?hit[1]:'🧊'}</div>`;
}
let pendingPhoto=null;
function setScanStatus(msg){
  const st=document.getElementById('scan-status');
  if(!st) return;
  st.textContent=msg||'';
  st.style.display=msg?'block':'none';
}
async function scanItem(input){
  const file=input.files[0]; if(!file) return;
  const pst=document.getElementById('photo-state');
  setScanStatus('Reading label…');
  try{
    const img=await createImageBitmap(file);
    const scale=Math.min(1.5,2000/Math.max(img.width,img.height));
    const c=document.createElement('canvas');
    c.width=Math.round(img.width*scale); c.height=Math.round(img.height*scale);
    const ctx=c.getContext('2d'); ctx.filter='grayscale(1)';
    ctx.drawImage(img,0,0,c.width,c.height);
    const r=await fetch('/api/item-scan',{method:'POST',
      headers:{'Content-Type':'application/json'},
      body:JSON.stringify({image:c.toDataURL('image/jpeg',0.92).split(',')[1]})});
    const d=await r.json();
    if(!r.ok){setScanStatus(d.error||'Scan failed');return;}
    const filled=[];
    if(d.name){ const el=document.getElementById('name'); el.value=d.name; filled.push(el); }
    if(d.qty){ const el=document.getElementById('qty'); el.value=d.qty; filled.push(el); }
    if(d.unit){ setUnit(d.unit); filled.push(document.getElementById('unit')); }
    if(d.expiry){ const el=document.getElementById('expiry'); el.value=d.expiry; syncExpiryState(); filled.push(el); }
    if(!pendingPhoto){
      const s2=Math.min(1,256/Math.max(img.width,img.height));
      const c2=document.createElement('canvas');
      c2.width=Math.round(img.width*s2); c2.height=Math.round(img.height*s2);
      c2.getContext('2d').drawImage(img,0,0,c2.width,c2.height);
      pendingPhoto=c2.toDataURL('image/jpeg',0.85).split(',')[1];
    }
    setScanStatus('');
    if(pst) pst.textContent='photo ready ✓';
    setAddMode('manual');
    toggleMoreOpts(true);
    flashFields(filled);
    showToast('Label read — review & tap Add to Fridge ✓');
  }catch(e){setScanStatus('Scan failed: '+e.message);}
  input.value='';
}
async function scanBarcode(input){
  const file=input.files[0]; if(!file) return;
  setScanStatus('Reading barcode…');
  try{
    const img=await createImageBitmap(file);
    const scale=Math.min(1,1600/Math.max(img.width,img.height));
    const c=document.createElement('canvas');
    c.width=Math.round(img.width*scale); c.height=Math.round(img.height*scale);
    c.getContext('2d').drawImage(img,0,0,c.width,c.height);
    const r=await fetch('/api/barcode',{method:'POST',
      headers:{'Content-Type':'application/json'},
      body:JSON.stringify({image:c.toDataURL('image/jpeg',0.92).split(',')[1]})});
    const d=await r.json();
    if(!r.ok){setScanStatus(d.error||'Barcode failed');return;}
    const filled=[];
    const nameEl=document.getElementById('name'); nameEl.value=d.name; filled.push(nameEl);
    if(d.qty){ const el=document.getElementById('qty'); el.value=d.qty; filled.push(el); }
    if(d.unit){ setUnit(d.unit); filled.push(document.getElementById('unit')); }
    setScanStatus('');
    setAddMode('manual');
    flashFields(filled);
    showToast('Found via Open Food Facts — review & tap Add to Fridge ✓');
  }catch(e){setScanStatus('Barcode failed: '+e.message);}
  input.value='';
}
async function pickPhoto(input){
  const file=input.files[0]; if(!file) return;
  const img=await createImageBitmap(file);
  const scale=Math.min(1,256/Math.max(img.width,img.height));
  const c=document.createElement('canvas');
  c.width=Math.round(img.width*scale); c.height=Math.round(img.height*scale);
  c.getContext('2d').drawImage(img,0,0,c.width,c.height);
  pendingPhoto=c.toDataURL('image/jpeg',0.85).split(',')[1];
  document.getElementById('photo-state').textContent='photo ready ✓';
  input.value='';
}
let doorNoteVal='';
function renderDoorNote(note){
  if(note!==undefined) doorNoteVal=String(note||'').trim();
  const el=document.getElementById('door-note-text');
  if(el) el.textContent=doorNoteVal||'Tap to leave a note…';
}
function editDoorNote(e){
  if(e) e.stopPropagation();
  const next=prompt('Fridge door sticky note (visible to everyone):',doorNoteVal);
  if(next===null) return;
  const clean=next.replace(/\\s+/g,' ').trim().slice(0,120);
  renderDoorNote(clean);
  saveSetting('door_note',clean);
  playDoorSound('tap');
  haptic(8);
}
let tempUnit='F';
try{ if(localStorage.getItem('fridge-temp-unit')==='C') tempUnit='C'; }catch(e){}
function toggleTempUnit(e){
  if(e) e.stopPropagation();
  tempUnit=(tempUnit==='C'?'F':'C');
  try{ localStorage.setItem('fridge-temp-unit',tempUnit); }catch(ex){}
  render();
  playDoorSound('tap');
  haptic(6);
}
function quickAddZone(loc){
  show('add');
  setAddMode('manual');
  const sel=document.getElementById('location');
  if(sel && FRIDGE_LOCS.includes(loc)) sel.value=loc;
  const n=document.getElementById('name');
  if(n) n.focus();
}
const SEARCH_HINTS=[
  "Try 'avocado', 'chicken', or 'expired'…",
  "Type or tap mic to search…",
  "Use mic for Vosk voice search…",
  "Search by item, leftover, or zone…"
];
let _hintIdx=0;
if(!matchMedia('(prefers-reduced-motion: reduce)').matches){
  setInterval(()=>{
    const s=document.getElementById('search');
    if(!s || document.activeElement===s || s.value) return;
    _hintIdx=(_hintIdx+1)%SEARCH_HINTS.length;
    s.placeholder=SEARCH_HINTS[_hintIdx];
  },3800);
}
function openSearchSuggest(){
  closeSortMenu();
  const box=document.getElementById('search-suggest'); if(!box) return;
  const sampleNames=[];
  for(const it of items){
    const n=String(it.name||'').trim().toLowerCase();
    if(n && !sampleNames.includes(n) && n.length<=18){
      sampleNames.push(n);
      if(sampleNames.length>=2) break;
    }
  }
  const chips=[
    `<button type="button" class="ss-chip voice" onclick="closeSearchSuggest();startVoiceSearch()">🎙️ Voice</button>`,
    `<button type="button" class="ss-chip" onclick="applySearchSuggest('flt','exp')">expired</button>`,
    `<button type="button" class="ss-chip" onclick="applySearchSuggest('flt','soon')">≤ 3d</button>`,
    `<button type="button" class="ss-chip" onclick="applySearchSuggest('flt','cooked')">leftover</button>`,
    ...sampleNames.map(n=>`<button type="button" class="ss-chip" onclick="applySearchSuggest('q','${escAttr(n)}')">${esc(n)}</button>`)
  ];
  box.innerHTML=`<div class="ss-row"><span class="ss-lbl">TRY:</span>${chips.join('')}</div>`;
  box.classList.add('open');
}
function closeSearchSuggest(){
  const box=document.getElementById('search-suggest');
  if(box) box.classList.remove('open');
}
function applySearchSuggest(type,val){
  closeSearchSuggest();
  if(type==='flt'){
    quickFilter=(quickFilter===val?'all':val);
    urgentFilter=(val==='exp'||val==='soon')?(quickFilter===val?val:''):'';
    render();
    return;
  }
  const s=document.getElementById('search');
  if(s){ s.value=val; syncSearchClear(); }
  render();
}
function toggleSortMenu(e){
  if(e) e.stopPropagation();
  closeSearchSuggest();
  const pop=document.getElementById('sort-popover');
  const btn=document.getElementById('sort-menu-btn');
  if(!pop||!btn) return;
  const open=!pop.classList.contains('open');
  pop.classList.toggle('open',open);
  btn.setAttribute('aria-expanded',String(open));
}
function closeSortMenu(){
  const pop=document.getElementById('sort-popover');
  const btn=document.getElementById('sort-menu-btn');
  if(pop) pop.classList.remove('open');
  if(btn) btn.setAttribute('aria-expanded','false');
}
function isInCookPlan(i){
  if(!i) return false;
  if(Number(i.planned_qty||0)>0) return true;
  return cookPlan.some(cp=>cp.item_id===i.id || (Array.isArray(cp.fridge_item_ids)&&cp.fridge_item_ids.includes(i.id)));
}
function sortInventoryItems(list){
  if(aiSortIds&&aiSortIds.length){
    const rank=new Map(aiSortIds.map((id,idx)=>[id,idx]));
    return [...list].sort((a,b)=>(rank.has(a.id)?rank.get(a.id):99999)-(rank.has(b.id)?rank.get(b.id):99999));
  }
  if(sortBy==='cook_plan'){
    return [...list].sort((a,b)=>{
      const pa=isInCookPlan(a)?1:0, pb=isInCookPlan(b)?1:0;
      if(pa!==pb) return pb-pa;
      const ex=(a.expiry||'9999').localeCompare(b.expiry||'9999');
      return ex!==0?ex:a.name.localeCompare(b.name);
    });
  }
  if(sortBy==='name') return [...list].sort((a,b)=>a.name.localeCompare(b.name));
  if(sortBy==='recent') return [...list].sort((a,b)=>b.id-a.id);
  return [...list].sort((a,b)=>(a.expiry||'9999').localeCompare(b.expiry||'9999')||a.name.localeCompare(b.name));
}
function setSortBy(v){
  sortBy=v;
  aiSortIds=null; aiSortPrompt=''; aiSortReason='';
  playDoorSound('tap');
  render();
}
function setQuickFilter(v){
  quickFilter=v;
  urgentFilter=(v==='exp'||v==='soon')?v:'';
  if(v==='all') planFilter=false;
  playDoorSound('tap');
  render();
}
function togglePlanFilter(){
  planFilter=!planFilter;
  playDoorSound('tap');
  render();
}
function setZoneFilter(v){
  zoneFilter=v;
  playDoorSound('tap');
  render();
}
function syncFilterUI(shownCount){
  document.querySelectorAll('#sp-sort-pills .sp-pill').forEach(b=>b.classList.toggle('on',!aiSortIds && b.dataset.sort===sortBy));
  const effFlt=urgentFilter||quickFilter;
  document.querySelectorAll('#sp-filter-pills .sp-pill[data-flt]').forEach(b=>{
    const isAll=(b.dataset.flt==='all');
    b.classList.toggle('on',isAll?(effFlt==='all'&&!planFilter):(b.dataset.flt===effFlt));
  });
  const pf=document.getElementById('sp-plan-filter');
  if(pf) pf.classList.toggle('on',Boolean(planFilter));
  document.querySelectorAll('#sp-zone-pills .sp-pill').forEach(b=>b.classList.toggle('on',b.dataset.zone===zoneFilter));
  const cnt=document.getElementById('sp-count');
  if(cnt) cnt.innerHTML=`Showing <strong>${shownCount}</strong> of ${items.length}`;
  const sb=document.getElementById('sort-menu-btn');
  if(sb) sb.classList.toggle('on',Boolean(aiSortIds||sortBy!=='expiry'||effFlt!=='all'||planFilter||zoneFilter));
  const bar=document.getElementById('ai-sort-banner');
  const txt=document.getElementById('ai-sort-text');
  if(bar&&txt){
    bar.classList.toggle('on',Boolean(aiSortIds));
    if(aiSortIds) txt.textContent='✦ '+aiSortReason;
  }
}
async function runAiSort(presetText){
  const inp=document.getElementById('ai-sort-input');
  const btn=document.getElementById('ai-sort-go');
  const promptText=String(presetText!==undefined?presetText:(inp?inp.value:'')).trim();
  if(!promptText){ if(inp) inp.focus(); return; }
  if(inp) inp.value=promptText;
  if(btn){ btn.disabled=true; btn.textContent='…'; }
  try{
    const r=await fetch('/api/ai-sort',{method:'POST',
      headers:{'Content-Type':'application/json'},
      body:JSON.stringify({prompt:promptText})});
    if(r.status===401){ location.reload(); return; }
    const d=await r.json().catch(()=>({}));
    if(!r.ok){ showToast('⚠️ '+(d.error||'AI sort failed')); return; }
    aiSortIds=Array.isArray(d.ids)?d.ids:null;
    aiSortPrompt=promptText;
    aiSortReason=d.reason||('Sorted for "'+promptText+'"');
    closeSortMenu();
    playDoorSound('tap');
    haptic(8);
    render();
    showToast('✦ '+aiSortReason);
  }catch(e){
    showToast('⚠️ Sort failed: '+e.message);
  }finally{
    if(btn){ btn.disabled=false; btn.textContent='Go'; }
  }
}
function clearAiSort(){
  aiSortIds=null; aiSortPrompt=''; aiSortReason='';
  const inp=document.getElementById('ai-sort-input'); if(inp) inp.value='';
  render();
}
function resetFilters(){
  const s=document.getElementById('search'); if(s) s.value='';
  sortBy='expiry'; quickFilter='all'; planFilter=false; zoneFilter=''; urgentFilter='';
  aiSortIds=null; aiSortPrompt=''; aiSortReason='';
  const inp=document.getElementById('ai-sort-input'); if(inp) inp.value='';
  syncSearchClear();
  closeSortMenu();
  render();
}
function updateDoorHud(){
  const tmp=document.getElementById('door-hud-temp');
  if(tmp) tmp.textContent=(tempUnit==='C'?'3°C · -18°C':'38°F · 0°F');
  const meta=document.getElementById('door-hud-meta');
  const al=document.getElementById('door-hud-alert');
  if(!meta||!al) return;
  meta.textContent=items.length+' item'+(items.length===1?'':'s')+' inside';
  const exp=items.filter(i=>{const n=daysLeft(i.expiry);return n!==null&&n<=0;}).length;
  const soon=items.filter(i=>{const n=daysLeft(i.expiry);return n!==null&&n>0&&n<=3;}).length;
  if(exp) al.innerHTML=`<span class="dh-alert exp">☠️ ${exp} expired</span>`;
  else if(soon) al.innerHTML=`<span class="dh-alert">⏰ ${soon} expiring soon</span>`;
  else al.innerHTML='';
}
function toggleCat(loc){
  const c=JSON.parse(localStorage.getItem('collapsedCats')||'{}');
  c[loc]=!c[loc];
  localStorage.setItem('collapsedCats',JSON.stringify(c));
  playDoorSound('drawer');
  haptic(6);
  render();
}
let invView='fridge', selectedShelfId=null;
try{ if(localStorage.getItem('fridge-view')==='list') invView='list'; }catch(e){}
function setInvView(v){
  invView=(v==='list'?'list':'fridge');
  selectedShelfId=null;
  try{ localStorage.setItem('fridge-view',invView); }catch(e){}
  syncInvViewBtns();
  playDoorSound('tap');
  render();
}
const VIEW_ICO_LIST='<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><line x1="8" y1="6" x2="21" y2="6"/><line x1="8" y1="12" x2="21" y2="12"/><line x1="8" y1="18" x2="21" y2="18"/><line x1="3" y1="6" x2="3.01" y2="6"/><line x1="3" y1="12" x2="3.01" y2="12"/><line x1="3" y1="18" x2="3.01" y2="18"/></svg>';
const VIEW_ICO_FRIDGE='<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="5" y="2" width="14" height="20" rx="2.5"/><line x1="5" y1="10" x2="19" y2="10"/><line x1="15.5" y1="5.5" x2="15.5" y2="7.5"/><line x1="15.5" y1="13" x2="15.5" y2="16.5"/></svg>';
function toggleInvView(){
  setInvView(invView==='fridge'?'list':'fridge');
}
function syncInvViewBtns(){
  const b=document.getElementById('view-toggle-btn');
  if(!b) return;
  const isFridge=(invView==='fridge');
  b.innerHTML=isFridge?VIEW_ICO_LIST:VIEW_ICO_FRIDGE;
  b.classList.toggle('on',!isFridge);
  b.setAttribute('aria-label',isFridge?'Switch to List View':'Switch to Fridge View');
  b.setAttribute('title',isFridge?'Switch to List View':'Switch to Fridge View');
}
syncInvViewBtns();
function toggleAddedPop(e,btn){
  if(e) e.stopPropagation();
  const w=btn&&btn.closest('.st-added-wrap'); if(!w) return;
  const open=!w.classList.contains('open');
  document.querySelectorAll('.st-added-wrap.open').forEach(x=>x.classList.remove('open'));
  if(open) w.classList.add('open');
}
function toggleMoveMenu(e,btn){
  if(e) e.stopPropagation();
  const w=btn&&btn.closest('.st-move-wrap'); if(!w) return;
  const open=!w.classList.contains('open');
  document.querySelectorAll('.st-move-wrap.open,.st-plan-wrap.open').forEach(x=>x.classList.remove('open'));
  if(open) w.classList.add('open');
}
function togglePlanPop(e,btn){
  if(e) e.stopPropagation();
  const w=btn&&btn.closest('.st-plan-wrap'); if(!w) return;
  const open=!w.classList.contains('open');
  document.querySelectorAll('.st-plan-wrap.open,.st-move-wrap.open').forEach(x=>x.classList.remove('open'));
  if(open){
    w.classList.add('open');
    const inp=w.querySelector('input');
    if(inp){ inp.focus(); inp.select(); }
  }
}
function togglePlanNote(e,btn){
  if(e) e.stopPropagation();
  const w=btn&&btn.closest('.plan-note-wrap'); if(!w) return;
  const open=!w.classList.contains('open');
  document.querySelectorAll('.plan-note-wrap.open').forEach(x=>x.classList.remove('open'));
  if(open) w.classList.add('open');
}
function fmtNum(v){
  const n=Math.round((Number(v)||0)*1000)/1000;
  return String(n);
}
function pluralUnit(qty,unit){
  const u=String(unit||'').trim();
  if(!u) return '';
  if(Math.abs(qty)===1) return u;
  const low=u.toLowerCase();
  if(['pcs','oz','kg','g','ml','l','dozen'].includes(low) || low.endsWith('s')) return u;
  if(low==='box') return 'boxes';
  if(low==='bunch') return 'bunches';
  if(low==='loaf') return 'loaves';
  return u+'s';
}
function itemQtyHtml(i){
  const total=Math.max(0,Number(i.qty)||0);
  const p=Math.min(total,Math.max(0,Number(i.planned_qty)||0));
  const u=i.unit?' '+esc(i.unit):'';
  if(p>0){
    const free=Math.max(0,Math.round((total-p)*1000)/1000);
    return `${fmtNum(free)} + <span class="qty-plan-num">${fmtNum(p)}</span>${u}`;
  }
  return `${fmtNum(total)}${u}`;
}
const NOTE_ICO='<svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M16 3H5a2 2 0 0 0-2 2v14a2 2 0 0 0 2 2h14a2 2 0 0 0 2-2V8Z"/><path d="M15 3v5h6"/><line x1="8" y1="13" x2="16" y2="13"/><line x1="8" y1="17" x2="13" y2="17"/></svg>';
function planNoteHtml(i,extraCls){
  const total=Math.max(0,Number(i.qty)||0);
  const p=Math.min(total,Math.max(0,Number(i.planned_qty)||0));
  const linked=cookPlan.filter(cp=>(cp.item_id===i.id||(Array.isArray(cp.fridge_item_ids)&&cp.fridge_item_ids.includes(i.id))) && !(cp.item_id===i.id && cp.title===i.name));
  if(p<=0 && !linked.length) return '';
  const uLabel=i.unit?' '+esc(pluralUnit(p,i.unit)):'';
  const lines=[];
  if(p>0) lines.push(`<strong class="qty-plan-num">${fmtNum(p)}${uLabel}</strong> reserved for cooking.`);
  if(linked.length) lines.push(`In: <strong>${linked.map(cp=>esc(cp.title)).slice(0,3).join(', ')}</strong>`);
  return `<span class="plan-note-wrap${extraCls?' '+extraCls:''}" onclick="event.stopPropagation()">`+
    `<button type="button" class="plan-note-btn" onclick="togglePlanNote(event,this)" aria-label="Added to Cook Plan note" title="Added to Cook Plan">${NOTE_ICO}</button>`+
    `<span class="plan-note-pop" role="tooltip">📝 <strong>Added to Cook Plan</strong><br>${lines.join('<br>')}</span></span>`;
}
const INLINE_UNITS=['','Pcs','pack','bag','box','bottle','can','jar','carton','tray','tub','loaf','bunch','dozen','lb','oz','kg','g','ml','L','gallon'];
function setInlineExpiry(id,days){
  const el=document.getElementById('ie-exp-'+id); if(!el) return;
  if(!days){ el.value=''; syncDateWrap(el); return; }
  const d=new Date(); d.setDate(d.getDate()+days);
  el.value=localDateStr(d);
  syncDateWrap(el);
}
function startInlineEdit(id){
  selectedShelfId=id;
  editingInlineId=id;
  playDoorSound('tap');
  render();
  const n=document.getElementById('ie-name-'+id);
  if(n) n.focus();
}
function cancelInlineEdit(){
  editingInlineId=null;
  render();
}
async function saveInlineEdit(id){
  const name=(document.getElementById('ie-name-'+id)?.value||'').trim();
  if(!name){ showToast('⚠️ Item name is required'); return; }
  const qv=parseFloat(document.getElementById('ie-qty-'+id)?.value);
  const payload={
    name,
    qty:Number.isFinite(qv)&&qv>=0?qv:1,
    unit:(document.getElementById('ie-unit-'+id)?.value||'').trim(),
    location:document.getElementById('ie-loc-'+id)?.value||'Fridge',
    kind:document.getElementById('ie-kind-'+id)?.value||'raw',
    expiry:document.getElementById('ie-exp-'+id)?.value||''
  };
  const r=await fetch('/api/items/'+id,{method:'PATCH',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify(payload)});
  if(r.status===401){ location.reload(); return; }
  if(!r.ok){
    const d=await r.json().catch(()=>({}));
    showToast('⚠️ '+(d.error||'Save failed'));
    return;
  }
  editingInlineId=null;
  haptic(10);
  await load();
  showActionHud('Changes Saved', name+' · '+payload.location);
}
async function uploadInlinePhoto(id,input){
  const file=input.files&&input.files[0]; if(!file) return;
  try{
    const img=await createImageBitmap(file);
    const scale=Math.min(1,256/Math.max(img.width,img.height));
    const c=document.createElement('canvas');
    c.width=Math.round(img.width*scale); c.height=Math.round(img.height*scale);
    c.getContext('2d').drawImage(img,0,0,c.width,c.height);
    const b64=c.toDataURL('image/jpeg',0.85).split(',')[1];
    const r=await fetch('/api/items/'+id+'/photo',{method:'POST',
      headers:{'Content-Type':'application/json'},body:JSON.stringify({image:b64})});
    if(r.ok){ await load(); showToast('📷 Photo updated'); }
    else showToast('⚠️ Photo upload failed');
  }catch(e){ showToast('⚠️ Photo upload failed'); }
  input.value='';
}
function syncPlanTarget(id){
  const sel=document.getElementById('plan-target-'+id);
  const newIn=document.getElementById('plan-new-title-'+id);
  if(!sel||!newIn) return;
  const isNew=(sel.value==='__new__');
  newIn.style.display=isNew?'':'none';
  if(isNew) newIn.focus();
}
async function confirmAddToPlan(id,clearOnly){
  const inp=document.getElementById('plan-qty-'+id);
  const qty=clearOnly?0:parseFloat(inp?inp.value:'0');
  if(!clearOnly && (!Number.isFinite(qty) || qty<=0)){
    showToast('⚠️ Enter a valid quantity');
    if(inp) inp.focus();
    return;
  }
  const body={qty,clear:Boolean(clearOnly)};
  if(!clearOnly){
    const sel=document.getElementById('plan-target-'+id);
    const val=sel?sel.value:'__new__';
    if(val==='__new__'){
      const tIn=document.getElementById('plan-new-title-'+id);
      const nt=(tIn?tIn.value:'').trim();
      body.create_new=true;
      if(nt) body.new_title=nt;
    } else if(val){
      body.cook_plan_id=parseInt(val,10);
    }
  }
  const r=await fetch('/api/items/'+id+'/plan',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify(body)});
  if(r.status===401){ location.reload(); return; }
  const d=await r.json().catch(()=>({}));
  if(!r.ok){ showToast('⚠️ '+(d.error||'Could not update Cook Plan')); return; }
  document.querySelectorAll('.st-plan-wrap.open').forEach(x=>x.classList.remove('open'));
  haptic(10);
  await Promise.all([load(), loadCookPlan()]);
  if(clearOnly) showToast('Removed from Cook Plan');
  else {
    const qtyLbl=fmtNum(qty)+(d.unit?' '+d.unit:'');
    const sub=d.plan_title?(qtyLbl+' · '+d.plan_title):qtyLbl;
    showActionHud('Added to Cook Plan', sub, 'cook');
  }
}
const ITEM_ACCENT_RULES=[
  [/dumpling|gyoza|ha cao|cheese|butter|banana|lemon|corn|egg|noodle|ramen|pasta|bread|loaf|bun|cake|cookie/, '#facc15', '250,204,21'],
  [/coconut|spinach|lettuce|kale|greens|avocado|broccoli|cucumber|celery|herb|cilantro|lime|rau|cải|dừa|green/, '#4ade80', '74,222,128'],
  [/yogurt|berry|berries|grape|plum|eggplant|ube|taro/, '#c084fc', '192,132,252'],
  [/beef|steak|pork|bacon|ham|tomato|apple|chili|pepper|sausage|meat|thịt|bò|heo|táo|ớt|sauce|ketchup/, '#f87171', '248,113,113'],
  [/carrot|orange|chicken|salmon|shrimp|mango|peach|pumpkin|soup|gà|tôm|cam|leftover/, '#fb923c', '251,146,60'],
  [/milk|fish|tuna|tofu|rice|ice|water|sữa|cá|gạo|đậu/, '#38bdf8', '56,189,248']
];
const iconAccentCache={};
function itemAccentFor(i){
  const key=i&&i.photo?(i.id+':'+i.photo):'';
  if(key&&iconAccentCache[key]) return iconAccentCache[key];
  const n=((i&&i.name)||'').toLowerCase();
  for(const [re,hex,rgb] of ITEM_ACCENT_RULES){
    if(re.test(n)) return {hex,rgb};
  }
  if(i&&i.kind==='cooked') return {hex:'#fb923c',rgb:'251,146,60'};
  return {hex:'#38bdf8',rgb:'56,189,248'};
}
function rgbToHex(r,g,b){
  return '#'+[r,g,b].map(v=>Math.max(0,Math.min(255,Math.round(v))).toString(16).padStart(2,'0')).join('');
}
function sampleItemIconAccent(item,cardEl){
  if(!item||!item.photo||!cardEl) return;
  const key=item.id+':'+item.photo;
  const apply=acc=>{
    if(!cardEl||!cardEl.isConnected) return;
    cardEl.style.setProperty('--item-accent',acc.hex);
    cardEl.style.setProperty('--item-accent-rgb',acc.rgb);
  };
  if(iconAccentCache[key]){ apply(iconAccentCache[key]); return; }
  const img=cardEl.querySelector('.st-hero-ico img.thumb');
  if(!img) return;
  const run=()=>{
    try{
      const c=document.createElement('canvas'); c.width=16; c.height=16;
      const ctx=c.getContext('2d',{willReadFrequently:true});
      ctx.drawImage(img,0,0,16,16);
      const d=ctx.getImageData(0,0,16,16).data;
      let rSum=0,gSum=0,bSum=0,wSum=0;
      for(let y=0;y<16;y++){
        for(let x=0;x<16;x++){
          const idx=(y*16+x)*4, a=d[idx+3];
          if(a<180) continue;
          const r=d[idx],g=d[idx+1],b=d[idx+2];
          const mx=Math.max(r,g,b), mn=Math.min(r,g,b), sat=mx?(mx-mn)/mx:0;
          if(sat<0.22||mx<45||(mn>232&&sat<0.12)) continue;
          const edge=(x<3||x>12||y<3||y>12)?1.8:1;
          const w=sat*sat*edge;
          rSum+=r*w; gSum+=g*w; bSum+=b*w; wSum+=w;
        }
      }
      if(wSum>0.05){
        let r=rSum/wSum, g=gSum/wSum, b=bSum/wSum;
        const lum=0.299*r+0.587*g+0.114*b;
        if(lum<115){ const boost=115/Math.max(lum,30); r=Math.min(255,r*boost); g=Math.min(255,g*boost); b=Math.min(255,b*boost); }
        const rr=Math.round(r), gg=Math.round(g), bb=Math.round(b);
        const acc={hex:rgbToHex(rr,gg,bb),rgb:`${rr},${gg},${bb}`};
        iconAccentCache[key]=acc;
        apply(acc);
      }
    }catch(e){}
  };
  if(img.complete&&img.naturalWidth>0) run();
  else img.addEventListener('load',run,{once:true});
}
let detailAnim=null;
function selectShelfItem(id){
  if(selectedShelfId===id){ selectedShelfId=null; editingInlineId=null; detailAnim=null; }
  else { selectedShelfId=id; detailAnim={id,lift:true,sweep:true}; if(editingInlineId!==id) editingInlineId=null; }
  playDoorSound('tap');
  haptic(6);
  render();
  if(selectedShelfId===id){
    const bay=document.querySelector('.detail-bay');
    if(bay) requestAnimationFrame(()=>{ try{ bay.scrollIntoView({block:'nearest',behavior:'smooth'}); }catch(e){} });
  }
}
async function moveZone(id,loc){
  const r=await fetch('/api/items/'+id,{method:'PATCH',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({location:loc})});
  if(r.status===401){ location.reload(); return; }
  if(r.ok){
    playDoorSound('drawer');
    haptic(10);
    selectedShelfId=null;
    await load();
    showToast('Moved to '+loc);
  }
}
function shortExpiryPill(d){
  const n=daysLeft(d); if(n===null) return '';
  if(n<0) return '<span class="si-exp expired">☠️ '+(-n)+'d</span>';
  if(n===0) return '<span class="si-exp expired">⚠️ Today</span>';
  if(n<=3) return '<span class="si-exp soon">⏰ '+n+'d</span>';
  return '<span class="si-exp">'+n+'d</span>';
}
function formatExactDate(d){
  if(!d) return '';
  const dt=new Date(d+'T00:00');
  if(Number.isNaN(dt.getTime())) return d;
  return dt.toLocaleDateString('en-US',{month:'short',day:'numeric',year:'numeric'});
}
function formatShortDate(d){
  if(!d) return '';
  const dt=new Date(d+'T00:00');
  if(Number.isNaN(dt.getTime())) return d;
  return dt.toLocaleDateString('en-US',{month:'short',day:'numeric'});
}
function detailExpiryHtml(d){
  if(!d) return '<span class="st-exp-pill none">No expiry date</span>';
  const n=daysLeft(d), fmt=esc(formatShortDate(d));
  if(n===null) return '<span class="st-exp-pill none">No expiry date</span>';
  if(n<0) return `<span class="st-exp-pill expired">☠️ expired ${-n}d ago · ${fmt}</span>`;
  if(n===0) return `<span class="st-exp-pill expired">⚠️ expires today · ${fmt}</span>`;
  if(n<=3) return `<span class="st-exp-pill soon">⏱️ expires in ${n}d · ${fmt}</span>`;
  return `<span class="st-exp-pill">📅 expires in ${n}d · ${fmt}</span>`;
}
let _renderTimer=null;
function debouncedRender(){clearTimeout(_renderTimer);_renderTimer=setTimeout(render,100);}
function render(){
  document.getElementById('itemcount').textContent=items.length;
  document.getElementById('shopcount').textContent=shopping.length;
  const cc=document.getElementById('cookcount'); if(cc) cc.textContent=cookPlan.length;
  updateDoorHud();
  syncInvViewBtns();
  const q=document.getElementById('search').value.trim().toLowerCase();
  const effFlt=urgentFilter||quickFilter;
  renderUrgent();
  let shown=items.filter(i=>{
    if(!q) return true;
    if(q==='expired'){ const n=daysLeft(i.expiry); return n!==null&&n<=0; }
    if(q==='leftover'||q==='leftovers'||q==='cooked') return i.kind==='cooked';
    return i.name.toLowerCase().includes(q) || (i.location||'').toLowerCase().includes(q);
  });
  if(effFlt==='exp') shown=shown.filter(i=>{const n=daysLeft(i.expiry);return n!==null&&n<=0;});
  else if(effFlt==='soon') shown=shown.filter(i=>{const n=daysLeft(i.expiry);return n!==null&&n>0&&n<=3;});
  else if(effFlt==='raw') shown=shown.filter(i=>i.kind!=='cooked');
  else if(effFlt==='cooked') shown=shown.filter(i=>i.kind==='cooked');
  if(planFilter) shown=shown.filter(isInCookPlan);
  if(zoneFilter) shown=shown.filter(i=>i.location===zoneFilter);
  shown=sortInventoryItems(shown);
  syncFilterUI(shown.length);
  const el=document.getElementById('list');
  const locIcon={Freezer:'❄️',Fridge:'🧊',Crisper:'🥬',Door:'🚪'};
  const zoneTag={Freezer:(tempUnit==='C'?'-18°C · Frozen':'0°F · Frozen'),Fridge:(tempUnit==='C'?'3°C · Shelves':'38°F · Shelves'),Crisper:'Produce Drawer',Door:'Door Bins'};
  if(!shown.length){
    el.className='card';
    const hasFilter=Boolean(q||zoneFilter||effFlt!=='all'||planFilter||aiSortIds);
    const emptyMsg=planFilter
      ? (q||zoneFilter||effFlt!=='all'?'No Cook Plan items match your current filter.':'No items are in your Cook Plan yet.')
      : 'No items match your current filter.';
    el.innerHTML=hasFilter
      ? `<div class="empty">${emptyMsg}<br><button type="button" class="ghost empty-reset" onclick="resetFilters()">Clear filter</button></div>`
      : '<div class="empty">Your fridge is empty. Tap Add to stock your first shelf.</div>';
    return;
  }
  const rest=shown.filter(i=>!FRIDGE_LOCS.includes(i.location));
  const collapsed=JSON.parse(localStorage.getItem('collapsedCats')||'{}');
  el.className='fridge-cab';
  const zones=FRIDGE_LOCS.filter(loc=>shown.some(i=>i.location===loc));
  if(rest.length) zones.push('Non-fridge');
  const editSvg=EDIT_ICO;
  const inlineEditHtml=i=>{
    const curU=String(i.unit||'');
    const unitList=INLINE_UNITS.includes(curU)?INLINE_UNITS:[...INLINE_UNITS,curU];
    const curLoc=FRIDGE_LOCS.includes(i.location)?i.location:'Fridge';
    const curKind=(i.kind==='cooked'?'cooked':'raw');
    const acc=itemAccentFor(i);
    return `<div class="detail-bay" onclick="event.stopPropagation()"><div class="shelf-tray" data-item-id="${i.id}" style="--item-accent:${acc.hex};--item-accent-rgb:${acc.rgb}" onclick="event.stopPropagation()">
      <span class="dc-sweep" aria-hidden="true"></span>
      <div class="st-head">
        <div class="st-name">✏️ Edit item</div>
        <button type="button" class="st-close" onclick="cancelInlineEdit()" aria-label="Cancel edit" title="Cancel">×</button>
      </div>
      <div class="ie-form">
        <div class="ie-field">
          <label for="ie-name-${i.id}">Name</label>
          <input id="ie-name-${i.id}" value="${escAttr(i.name)}" autocomplete="off" onkeydown="if(event.key==='Enter'){event.preventDefault();saveInlineEdit(${i.id});}">
        </div>
        <div class="ie-row">
          <div class="ie-field" style="flex:.75">
            <label for="ie-qty-${i.id}">Qty</label>
            <input id="ie-qty-${i.id}" type="number" inputmode="decimal" min="0" step="any" value="${fmtNum(i.qty)}">
          </div>
          <div class="ie-field" style="flex:1.25">
            <label for="ie-unit-${i.id}">Unit</label>
            <select id="ie-unit-${i.id}">${unitList.map(u=>`<option value="${escAttr(u)}"${u===curU?' selected':''}>${u?esc(u):'— unit —'}</option>`).join('')}</select>
          </div>
        </div>
        <div class="ie-row">
          <div class="ie-field">
            <label for="ie-loc-${i.id}">Location</label>
            <select id="ie-loc-${i.id}">
              <option value="Fridge"${curLoc==='Fridge'?' selected':''}>🧊 Fridge</option>
              <option value="Freezer"${curLoc==='Freezer'?' selected':''}>❄️ Freezer</option>
              <option value="Crisper"${curLoc==='Crisper'?' selected':''}>🥬 Crisper</option>
              <option value="Door"${curLoc==='Door'?' selected':''}>🚪 Door</option>
            </select>
          </div>
          <div class="ie-field">
            <label for="ie-kind-${i.id}">Type</label>
            <select id="ie-kind-${i.id}">
              <option value="raw"${curKind==='raw'?' selected':''}>🥕 Fresh</option>
              <option value="cooked"${curKind==='cooked'?' selected':''}>🍱 Cooked / Leftover</option>
            </select>
          </div>
        </div>
        <div class="ie-field">
          <label for="ie-exp-${i.id}">Expiry date</label>
          <div class="date-input-wrap${i.expiry?' has-val':''}" id="ie-exp-wrap-${i.id}"><input id="ie-exp-${i.id}" type="date" value="${escAttr(i.expiry||'')}" oninput="syncDateWrap(this)" onchange="syncDateWrap(this)"><span class="date-ph">No expiry date</span></div>
        </div>
        <div class="ie-chips">
          <button type="button" class="chip" onclick="setInlineExpiry(${i.id},3)">+3d</button>
          <button type="button" class="chip" onclick="setInlineExpiry(${i.id},7)">+1w</button>
          <button type="button" class="chip" onclick="setInlineExpiry(${i.id},14)">+2w</button>
          <button type="button" class="chip" onclick="setInlineExpiry(${i.id},30)">+1m</button>
          <button type="button" class="chip clear" onclick="setInlineExpiry(${i.id},0)">Clear</button>
        </div>
        <div class="ie-tools">
          <input type="file" id="ie-photo-${i.id}" accept="image/*" style="display:none" onchange="uploadInlinePhoto(${i.id},this)">
          <button type="button" class="ghost" onclick="document.getElementById('ie-photo-${i.id}').click()">📷 Photo</button>
          <button type="button" class="ghost" onclick="genIcon(${i.id},this)">🎨 Generate icon</button>
        </div>
        <div class="ie-acts">
          <button type="button" class="ie-save" onclick="saveInlineEdit(${i.id})">Save changes</button>
          <button type="button" class="ghost ie-cancel" onclick="cancelInlineEdit()">Cancel</button>
        </div>
      </div>
    </div></div>`;
  };
  const renderItemDetail=i=>{
    if(editingInlineId===i.id) return inlineEditHtml(i);
    const addedTxt=i.added?formatExactDate(i.added):'Unknown';
    const total=Math.max(0,Number(i.qty)||0);
    const p=Math.min(total,Math.max(0,Number(i.planned_qty)||0));
    const rem=Math.max(0,Math.round((total-p)*1000)/1000);
    const defAdd=rem>0?fmtNum(Math.min(1,rem)):fmtNum(Math.min(1,total));
    const inShop=isInShopping(i);
    const moveOpts=FRIDGE_LOCS.filter(z=>z!==i.location).map(z=>
      `<button type="button" class="st-move-opt" onclick="event.stopPropagation();moveZone(${i.id},'${z}')">${locIcon[z]} ${z}</button>`
    ).join('');
    const isExp=daysLeft(i.expiry)!==null&&daysLeft(i.expiry)<0;
    const acc=itemAccentFor(i);
    const anim=(detailAnim&&detailAnim.id===i.id)?detailAnim:null;
    const animCls=(anim&&anim.lift?' dc-lift':'')+(anim&&anim.sweep?' dc-sweep-on':'');
    return `<div class="detail-bay" onclick="event.stopPropagation()"><div class="shelf-tray${animCls}" data-item-id="${i.id}" style="--item-accent:${acc.hex};--item-accent-rgb:${acc.rgb}" onclick="event.stopPropagation()">
      <span class="dc-sweep" aria-hidden="true"></span>
      <div class="st-top">
        <div class="st-hero-ico">${itemIcon(i)}</div>
        <div class="st-right-col">
          <div class="st-head">
            <div class="st-name">${esc(i.name)}${i.kind==='cooked'?'<span class="cooked-badge">leftover</span>':''}</div>
            <div class="st-head-btns">
              <button type="button" class="st-ico-btn" onclick="startInlineEdit(${i.id})" aria-label="Edit item" title="Edit">${editSvg}</button>
              <button type="button" class="st-close" onclick="selectShelfItem(${i.id})" aria-label="Close item details" title="Close">×</button>
            </div>
          </div>
          <div class="st-exp">${detailExpiryHtml(i.expiry)}<span class="st-added-wrap"><button type="button" class="st-added-btn" onclick="toggleAddedPop(event,this)" aria-label="Show date added">📅 <span>Date added</span></button><div class="st-added-pop" role="tooltip">Added: <strong>${esc(addedTxt)}</strong></div></span>${planNoteHtml(i,'left-pop')}</div>
          <div class="st-mid-row">
            <div class="st-stepper">
              <button type="button" onclick="bump(${i.id},-1)" aria-label="Decrease quantity">−</button>
              <div class="qty">${itemQtyHtml(i)}</div>
              <button type="button" onclick="bump(${i.id},1)" aria-label="Increase quantity">+</button>
            </div>
            <div class="st-plan-wrap">
              <button type="button" class="st-plan-btn${isInCookPlan(i)?' planned':''}" onclick="togglePlanPop(event,this)" aria-label="Add to Cook Plan" title="Add to Cook Plan">🍳 Cook Plan</button>
              <div class="st-plan-pop" onclick="event.stopPropagation()">
                <div class="st-plan-pop-lbl">${rem>0?`Add to Cook Plan (max ${fmtNum(rem)}${i.unit?' '+esc(i.unit):''})`:'All quantity is in Cook Plan'}</div>
                ${rem>0?`<div class="st-plan-pop-row"><input id="plan-qty-${i.id}" type="number" inputmode="decimal" min="0.1" max="${fmtNum(rem)}" step="any" value="${defAdd}" aria-label="Quantity to add to Cook Plan" onkeydown="if(event.key==='Enter'){event.preventDefault();confirmAddToPlan(${i.id},false);}"><span class="st-plan-pop-unit">${esc(i.unit||'qty')}</span></div>`+
                  `<select id="plan-target-${i.id}" aria-label="Choose Cook Plan" onchange="syncPlanTarget(${i.id})">`+
                  (cookPlan.length?`<optgroup label="Existing Cook Plans">${cookPlan.map(cp=>{const linked=(cp.item_id===i.id||(Array.isArray(cp.fridge_item_ids)&&cp.fridge_item_ids.includes(i.id)));return `<option value="${cp.id}"${linked?' selected':''}>${esc(cp.title)}</option>`;}).join('')}</optgroup>`:'')+
                  `<option value="__new__"${cookPlan.length?'':' selected'}>＋ Create new Cook Plan…</option></select>`+
                  `<input id="plan-new-title-${i.id}" class="plan-new-in" type="text" maxlength="120" placeholder="New plan name (e.g. ${escAttr(i.name)} dish)" style="${cookPlan.length?'display:none':''}" autocomplete="off" onkeydown="if(event.key==='Enter'){event.preventDefault();confirmAddToPlan(${i.id},false);}">`:''}
                <div class="st-plan-pop-acts">
                  ${p>0?`<button type="button" class="ghost" onclick="confirmAddToPlan(${i.id},true)">Clear</button>`:''}
                  <button type="button" class="ghost" onclick="this.closest('.st-plan-wrap').classList.remove('open')">Cancel</button>
                  ${rem>0?`<button type="button" onclick="confirmAddToPlan(${i.id},false)">Confirm</button>`:''}
                </div>
              </div>
            </div>
            <div class="st-move-wrap">
              <button type="button" class="st-move-trigger" onclick="toggleMoveMenu(event,this)" aria-label="Move to another compartment">⇄ Move ▾</button>
              <div class="st-move-menu" role="menu">${moveOpts}</div>
            </div>
          </div>
        </div>
      </div>
      <div class="st-div"></div>
      <div class="st-acts${isExp?' has-toss':''}">
        <button type="button" class="st-shop-btn${inShop?' added':''}" onclick="need(${i.id})">${inShop?'✓ In shopping list':'🛒 Add to shopping list'}</button>
        ${isExp?`<button type="button" class="st-toss-btn" onclick="tossExpired(${i.id})">Toss expired</button>`:''}
        <button type="button" class="danger st-used-btn" onclick="used(${i.id})">✓ Used up</button>
      </div>
    </div></div>`;
  };
  const tileHtml=i=>{
    const inP=isInCookPlan(i);
    return `<div data-item-id="${i.id}" class="shelf-item${inP?' in-plan':''}${selectedShelfId===i.id?' sel':''}${i.kind==='cooked'?' cooked':''}${daysLeft(i.expiry)!==null&&daysLeft(i.expiry)<0?' expired-item':''}${i.id===lastAddedId?' item-enter':''}" onclick="selectShelfItem(${i.id})">
      ${inP?`<span class="si-plan-note">${planNoteHtml(i,'left-pop')}</span>`:''}
      ${i.kind==='cooked'?'<span class="si-cooked" title="Cooked leftover" aria-label="Cooked leftover">🍲</span>':''}
      ${itemIcon(i)}
      <div class="si-name">${esc(i.name)}</div>
      <div class="si-qty">${itemQtyHtml(i)}</div>
      ${shortExpiryPill(i.expiry)}
    </div>`;
  };
  const listRowHtml=i=>{
    if(selectedShelfId===i.id) return `<div class="detail-full">${renderItemDetail(i)}</div>`;
    const inP=isInCookPlan(i);
    return `<div data-item-id="${i.id}" class="list-row${inP?' in-plan':''}${i.kind==='cooked'?' cooked':''}${daysLeft(i.expiry)!==null&&daysLeft(i.expiry)<0?' expired-item':''}${i.id===lastAddedId?' item-enter':''}" onclick="selectShelfItem(${i.id})">
      ${itemIcon(i)}
      <div class="lr-grow">
        <div class="lr-name">${esc(i.name)}${i.kind==='cooked'?'<span class="cooked-badge">leftover</span>':''}</div>
        <div>${detailExpiryHtml(i.expiry)}</div>
      </div>
      <div class="lr-qty-col" onclick="event.stopPropagation()">
        ${planNoteHtml(i,'')}
        <div class="st-stepper">
          <button type="button" onclick="bump(${i.id},-1)" aria-label="Decrease quantity">−</button>
          <div class="qty">${itemQtyHtml(i)}</div>
          <button type="button" onclick="bump(${i.id},1)" aria-label="Increase quantity">+</button>
        </div>
      </div>
    </div>`;
  };
  el.innerHTML='<div class="fridge-led" aria-hidden="true"></div>'+zones.map(loc=>{
    const isLegacy=(loc==='Non-fridge');
    const rows=isLegacy?rest:shown.filter(i=>i.location===loc);
    const open=!collapsed[loc];
    const zCls=loc==='Freezer'?' fzone-freezer':loc==='Crisper'?' fzone-crisper':loc==='Door'?' fzone-door':isLegacy?' fzone-legacy':'';
    const ledgeCls=(loc==='Door'?'door-rail':'shelf-ledge');
    const selItem=open?rows.find(x=>x.id===selectedShelfId):null;
    let bodyHtml='';
    if(open){
      if(invView==='fridge'){
        const gridRows=selItem?rows.filter(x=>x.id!==selItem.id):rows;
        if(selItem){
          bodyHtml+=`<div class="shelf-block detail-block"><div class="detail-full">${renderItemDetail(selItem)}</div>`+
            `<div class="${ledgeCls}" aria-hidden="true"></div></div>`;
        }
        const gridCls=gridRows.length===2?'shelf-grid cols-2':'shelf-grid';
        for(let idx=0;idx<gridRows.length;idx+=3){
          const chunk=gridRows.slice(idx,idx+3);
          bodyHtml+=`<div class="shelf-block"><div class="${gridCls}">${chunk.map(tileHtml).join('')}</div>`+
            `<div class="${ledgeCls}" aria-hidden="true"></div></div>`;
        }
      } else {
        bodyHtml=`<div class="list-stack">${rows.map(listRowHtml).join('')}</div>`;
      }
    }
    const hintHtml=(open && !selItem)?'<span class="fzone-hint">Tap item for details</span>':'';
    const ico=isLegacy?'📦':(locIcon[loc]||'🧊');
    const zName=isLegacy?'Non-fridge (cleanup)':loc;
    const zSub=isLegacy?'Pantry & Other':(zoneTag[loc]||'');
    return `<section class="fzone${zCls}">`+
      (loc==='Crisper'?'<div class="drawer-grip" aria-hidden="true"></div>':'')+
      `<div class="fzone-bar"><button class="fzone-head${loc==='Freezer'?' freezer-head':''}" aria-expanded="${open}" onclick="toggleCat('${loc}')">`+
      `<span class="fzone-title"><span class="fzone-ico" aria-hidden="true">${ico}</span><span>${zName}</span><span class="fzone-cnt">${rows.length}</span>`+
      (zSub?`<span class="fzone-tag">${zSub}</span>`:'')+`</span>`+
      `${hintHtml}<span class="chevron">${open?'▼':'▶'}</span></button>`+
      (isLegacy?'':`<button type="button" class="fzone-add" onclick="event.stopPropagation();quickAddZone('${loc}')" aria-label="Add to ${loc}" title="Add to ${loc}">+</button>`)+
      `</div>`+bodyHtml+`</section>`;
  }).join('');
  lastAddedId=null;
  detailAnim=null;
  if(selectedShelfId){
    const selObj=items.find(x=>x.id===selectedShelfId);
    const cardEl=el.querySelector(`.detail-bay>.shelf-tray[data-item-id="${selectedShelfId}"]`);
    if(selObj&&cardEl) sampleItemIconAccent(selObj,cardEl);
  }
}
function edit(id){
  const i=items.find(x=>x.id===id); if(!i) return;
  editingId=id;
  showSub('add');
  setAddMode('manual');
  toggleMoreOpts(true);
  document.getElementById('name').value=i.name;
  document.getElementById('qty').value=i.qty;
  setUnit(i.unit);
  document.getElementById('location').value=FRIDGE_LOCS.includes(i.location)?i.location:'Fridge';
  document.getElementById('expiry').value=i.expiry||'';
  syncExpiryState();
  document.getElementById('kind').value=(i.kind==='cooked'?'cooked':'raw');
  document.getElementById('addbtn').textContent='Save changes';
  document.getElementById('canceledit').style.display='';
  const gw=document.getElementById('edit-genicon-wrap'); if(gw) gw.style.display='';
  window.scrollTo({top:0,behavior:'smooth'});
  document.getElementById('name').focus();
}
function cancelEdit(){
  editingId=null;
  pendingPhoto=null;
  document.getElementById('photo-state').textContent='';
  document.getElementById('name').value='';
  document.getElementById('qty').value='1';
  setUnit('');
  document.getElementById('expiry').value='';
  syncExpiryState();
  const vd=document.getElementById('voice-draft'); if(vd) vd.value='';
  setVoiceStatus('');
  document.getElementById('kind').value='raw';
  document.getElementById('addbtn').textContent='Add to Fridge';
  document.getElementById('canceledit').style.display='none';
  const gw=document.getElementById('edit-genicon-wrap'); if(gw) gw.style.display='none';
  toggleMoreOpts(false);
}
function genIconEditing(btn){
  if(editingId) genIcon(editingId,btn);
}
async function add(){
  const name=document.getElementById('name').value.trim();
  if(!name) return;
  const payload={name,
      qty:(v=>Number.isFinite(v)?v:1)(parseFloat(document.getElementById('qty').value)),
      unit:document.getElementById('unit').value.trim(),
      location:document.getElementById('location').value,
      kind:document.getElementById('kind').value,
      expiry:document.getElementById('expiry').value};
  if(payload.expiry&&payload.expiry<localDateStr(new Date())){
    if(!confirm('Expiry '+payload.expiry+' is in the past. Add anyway?')) return;
  }
  if(!editingId){
    const dup=items.find(i=>i.name.toLowerCase()===name.toLowerCase()
      &&(i.unit||'')===payload.unit&&i.location===payload.location
      &&(i.kind||'raw')===payload.kind);
    if(dup&&confirm(name+' already exists ('+dup.qty+(dup.unit?' '+dup.unit:'')+
        '). Merge into it instead of a second row?')){
      await fetch('/api/items/'+dup.id,{method:'PATCH',
        headers:{'Content-Type':'application/json'},
        body:JSON.stringify({name:dup.name,qty:dup.qty+payload.qty,unit:dup.unit,
          location:dup.location,kind:dup.kind||'raw',
          expiry:[dup.expiry,payload.expiry].filter(Boolean).sort()[0]||''})});
      document.getElementById('name').value='';
      document.getElementById('qty').value='1';
      setUnit('');
      document.getElementById('expiry').value='';
      syncExpiryState();
      haptic(10);
      await load();
      showActionHud('Changes Saved', dup.name+' · '+dup.location);
      return;
    }
  }
  const wasEdit=Boolean(editingId);
  let itemId=editingId;
  if(editingId){
    await fetch('/api/items/'+editingId,{method:'PATCH',headers:{'Content-Type':'application/json'},
      body:JSON.stringify(payload)});
    cancelEdit();
    showSub('items');
  } else {
    const r=await fetch('/api/items',{method:'POST',headers:{'Content-Type':'application/json'},
      body:JSON.stringify(payload)});
    const d=await r.json().catch(()=>({}));
    itemId=d.id;
    if(itemId) lastAddedId=itemId;
    haptic(10);
  }
  if(pendingPhoto&&itemId){
    await fetch('/api/items/'+itemId+'/photo',{method:'POST',
      headers:{'Content-Type':'application/json'},
      body:JSON.stringify({image:pendingPhoto})});
  }
  pendingPhoto=null;
  document.getElementById('photo-state').textContent='';
  document.getElementById('name').value='';
  document.getElementById('qty').value='1';
  setUnit('');
  document.getElementById('expiry').value='';
  syncExpiryState();
  const vd=document.getElementById('voice-draft'); if(vd) vd.value='';
  setVoiceStatus('');
  await load();
  showActionHud(wasEdit?'Changes Saved':'Item Added', name+' · '+payload.location);
}
let hudTimer=null, hudHideTimer=null;
function showActionHud(title,sub,kind,opts){
  hideInfo();
  if(!(opts&&opts.keepToast)){
    clearTimeout(undoTimer);
    const toastEl=document.getElementById('toast');
    if(toastEl) toastEl.style.display='none';
  }
  const hud=document.getElementById('action-hud');
  if(!hud) return;
  const tEl=document.getElementById('hud-title');
  const sEl=document.getElementById('hud-sub');
  if(tEl) tEl.textContent=title||'';
  if(sEl) sEl.textContent=sub||'';
  clearTimeout(hudTimer); clearTimeout(hudHideTimer);
  hud.classList.remove('show','fading','hud-shop','hud-cook','hud-used');
  if(kind==='shop'||kind==='cook'||kind==='used') hud.classList.add('hud-'+kind);
  void hud.offsetWidth;
  hud.classList.add('show');
  hudTimer=setTimeout(()=>{
    hud.classList.add('fading');
    hud.classList.remove('show');
    hudHideTimer=setTimeout(()=>{ hud.classList.remove('fading','hud-shop','hud-cook','hud-used'); },260);
  },1200);
}
function showToast(msg){
  hideInfo();
  document.getElementById('toast-undo').style.display='none';
  document.getElementById('toast-text').textContent=msg;
  const t=document.getElementById('toast'); t.style.display='flex';
  clearTimeout(undoTimer);
  undoTimer=setTimeout(()=>{t.style.display='none';},3000);
}
async function animateLeave(id){
  if(matchMedia('(prefers-reduced-motion: reduce)').matches) return;
  const row=document.querySelector(`[data-item-id="${id}"]`);
  if(!row) return;
  row.classList.add('item-leave');
  await new Promise(r=>setTimeout(r,170));
}
async function bump(id,delta){
  const i=items.find(x=>x.id===id);
  if(i&&delta<0&&i.qty+delta<=0){
    if(confirm(i.name+' is down to 0. Delete it from the list?')){
      haptic(10);
      await animateLeave(id);
      await fetch('/api/items/'+id+'?reason=zero',{method:'DELETE'});
      await load();
      showUndo(i);
    }
    return;
  }
  await fetch('/api/items/'+id,{method:'PATCH',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({delta})});
  if(selectedShelfId===id) detailAnim={id,lift:false,sweep:true};
  load();
}
let undoItem=null, undoTimer=null;
function showUndo(item){
  hideInfo();
  undoItem=item;
  document.getElementById('toast-text').textContent=item.name+' removed.';
  document.getElementById('toast-undo').style.display='';
  const t=document.getElementById('toast'); t.style.display='flex';
  clearTimeout(undoTimer);
  undoTimer=setTimeout(()=>{t.style.display='none';undoItem=null;},7000);
}
async function doUndo(){
  if(!undoItem) return;
  const i=undoItem; undoItem=null;
  document.getElementById('toast').style.display='none';
  await fetch('/api/items',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({name:i.name,qty:i.qty,unit:i.unit,location:i.location,
      expiry:i.expiry,kind:i.kind||'raw'})});
  load();
}
async function tossExpired(id){
  const i=items.find(x=>x.id===id); if(!i) return;
  if(!confirm('Delete '+i.name+' as expired? It will be saved in consumption history as wasted for later analysis.')) return;
  haptic(10);
  await animateLeave(id);
  await fetch('/api/items/'+id+'?reason=expired',{method:'DELETE'});
  await load();
  showToast('☠️ '+i.name+' recorded as expired/wasted.');
}
async function genIcon(id,btn){
  const old=btn.textContent; btn.disabled=true; btn.textContent='🎨 …';
  try{
    const r=await fetch('/api/items/'+id+'/icon',{method:'POST'});
    if(r.ok){ showToast('🎨 Icon applied'); await loadAll(); }
    else{ const d=await r.json().catch(()=>({})); showToast('⚠️ '+(d.error||'Icon failed')); btn.disabled=false; btn.textContent=old; }
  }catch(e){ showToast('⚠️ Icon failed'); btn.disabled=false; btn.textContent=old; }
}
async function used(id){
  const i=items.find(x=>x.id===id);
  haptic(10);
  await animateLeave(id);
  await fetch('/api/items/'+id,{method:'DELETE'});
  await load();
  if(i){
    showUndo(i);
    showActionHud('Used Up', i.name+(i.location?' · '+i.location:''), 'used', {keepToast:true});
  }
}
document.getElementById('name').addEventListener('keydown',e=>{if(e.key==='Enter')add();});
async function enablePush(){
  const st=document.getElementById('push-status');
  if(!('serviceWorker' in navigator) || !('PushManager' in window)){
    st.textContent='Push is not available here. On iPhone: Share → Add to Home Screen, open from that icon, then try again.';
    return;
  }
  try{
    const perm=await Notification.requestPermission();
    if(perm!=='granted'){st.textContent='Notification permission was not granted.';return;}
    const reg=await navigator.serviceWorker.ready;
    const r=await fetch('/api/push/key'); const d=await r.json();
    if(!d.key){st.textContent=d.error||'Push not configured on the Pi yet.';return;}
    const sub=await reg.pushManager.subscribe({userVisibleOnly:true,
      applicationServerKey:urlB64ToUint8(d.key)});
    await fetch('/api/push/subscribe',{method:'POST',
      headers:{'Content-Type':'application/json'},body:JSON.stringify(sub)});
    st.textContent='Notifications enabled on this device.';
  }catch(e){st.textContent='Could not enable: '+e.message;}
}
function urlB64ToUint8(s){
  const pad='='.repeat((4-s.length%4)%4);
  const raw=atob((s+pad).replace(/-/g,'+').replace(/_/g,'/'));
  return Uint8Array.from([...raw].map(c=>c.charCodeAt(0)));
}
async function testPush(){
  const r=await fetch('/api/notify/test',{method:'POST'});
  const d=await r.json().catch(()=>({}));
  alert(r.ok ? ('Test sent to '+d.sent+' device(s).') : (d.error||'Test failed.'));
}
if('serviceWorker' in navigator){
  let _swReloaded=false;
  navigator.serviceWorker.addEventListener('controllerchange',()=>{
    if(_swReloaded) return; _swReloaded=true; location.reload();
  });
  navigator.serviceWorker.register('/sw.js').then(r=>r.update()).catch(()=>{});
}

const NUM_WORDS={a:1,an:1,one:1,two:2,three:3,four:4,five:5,six:6,seven:7,
  eight:8,nine:9,ten:10,eleven:11,twelve:12,half:0.5};
const UNIT_WORDS={pcs:'Pcs',pc:'Pcs',piece:'Pcs',pieces:'Pcs',pack:'pack',packs:'pack',
  bag:'bag',bags:'bag',box:'box',boxes:'box',bottle:'bottle',bottles:'bottle',
  can:'can',cans:'can',jar:'jar',jars:'jar',carton:'carton',cartons:'carton',
  tray:'tray',trays:'tray',tub:'tub',tubs:'tub',loaf:'loaf',loaves:'loaf',
  bunch:'bunch',bunches:'bunch',dozen:'dozen',lb:'lb',lbs:'lb',pound:'lb',
  pounds:'lb',oz:'oz',ounce:'oz',ounces:'oz',kg:'kg',kilo:'kg',kilos:'kg',
  g:'g',gram:'g',grams:'g',ml:'ml',l:'L',liter:'L',liters:'L',litre:'L',
  gallon:'gallon',gallons:'gallon'};
function parseDescription(text){
  let t=' '+text.normalize('NFC').trim().toLowerCase()+' ';
  let qty=null, unit='', expiryDays=null;
  let m=t.match(/\\b(?:expires?|good for|use within|within)\\s+(?:in\\s+)?(\\d+|one|two|three|four|five|six|seven|a)\\s+(day|days|week|weeks|month|months)\\b/);
  if(m){
    const n=NUM_WORDS[m[1]]??parseFloat(m[1]);
    expiryDays=n*(m[2].startsWith('week')?7:m[2].startsWith('month')?30:1);
    t=t.replace(m[0],' ');
  }
  const unitAlt=Object.keys(UNIT_WORDS).sort((a,b)=>b.length-a.length).join('|');
  const numAlt='\\\\d+(?:\\\\.\\\\d+)?|'+Object.keys(NUM_WORDS).join('|');
  m=t.match(new RegExp('(^|[^\\\\p{L}\\\\p{M}\\\\d])('+numAlt+')\\\\s*(?:x\\\\s*)?('+unitAlt+')(?![\\\\p{L}\\\\p{M}\\\\d])','u'));
  if(m){
    qty=NUM_WORDS[m[2]]??parseFloat(m[2]);
    unit=UNIT_WORDS[m[3]];
    t=t.replace(m[0],m[1]+' ');
  }else{
    m=t.match(new RegExp('(^|[^\\\\p{L}\\\\p{M}\\\\d])('+numAlt+')\\\\s*x(?![\\\\p{L}\\\\p{M}\\\\d])','u'));
    if(m){qty=NUM_WORDS[m[2]]??parseFloat(m[2]);t=t.replace(m[0],m[1]+' ');}
  }
  let name=t.replace(/\\s+/g,' ').trim()
    .replace(/^(of|the)\\s+/,'').replace(/\\s+(of|the)$/,'');
  name=name.replace(/(^|\\s)(\\p{L})/gu,(m,a,c)=>a+c.toUpperCase());
  return {name,qty,unit,expiryDays,
          changed: qty!==null||unit!==''||expiryDays!==null};
}
function autoParseName(){
  const el=document.getElementById('name');
  const r=parseDescription(el.value);
  if(!r.changed||!r.name) return;
  el.value=r.name;
  if(r.qty!==null) document.getElementById('qty').value=r.qty;
  if(r.unit) setUnit(r.unit);
  if(r.expiryDays!==null) setExpiry(r.expiryDays);
}
let _voiceRec=null, _voiceMedia=null, _voiceStream=null, _voiceBtn=null, _voiceMaxTimer=null, _voiceFlashTimer=null;
function syncSearchClear(){
  const s=document.getElementById('search'), c=document.getElementById('search-clear');
  if(s&&c) c.classList.toggle('on', Boolean(s.value));
}
function clearSearch(){
  const s=document.getElementById('search');
  if(!s) return;
  s.value='';
  syncSearchClear();
  render();
  s.focus();
}
function setVoiceStatus(msg){
  const el=document.getElementById('voice-status'); if(!el) return;
  el.textContent=msg||'';
  el.style.display=msg?'block':'none';
}
function _resetVoiceBtn(btn){
  if(!btn) return;
  btn.classList.remove('listening');
  if(btn.dataset.origLabel){ btn.setAttribute('aria-label',btn.dataset.origLabel); }
}
function stopVoiceRec(){
  clearTimeout(_voiceMaxTimer); _voiceMaxTimer=null;
  _resetVoiceBtn(_voiceBtn); _voiceBtn=null;
  if(_voiceRec){
    try{ _voiceRec.onresult=null; _voiceRec.onerror=null; _voiceRec.onend=null; _voiceRec.stop(); }catch(e){}
    _voiceRec=null;
  }
  if(_voiceMedia){
    try{ _voiceMedia.ondataavailable=null; _voiceMedia.onstop=null; _voiceMedia.onerror=null; if(_voiceMedia.state!=='inactive') _voiceMedia.stop(); }catch(e){}
    _voiceMedia=null;
  }
  if(_voiceStream){
    try{ _voiceStream.getTracks().forEach(t=>t.stop()); }catch(e){}
    _voiceStream=null;
  }
}
function encodeWav16k(audioBuf){
  const targetRate=16000;
  const chs=audioBuf.numberOfChannels||1;
  const srcLen=audioBuf.length;
  const mono=new Float32Array(srcLen);
  for(let c=0;c<chs;c++){
    const d=audioBuf.getChannelData(c);
    for(let i=0;i<srcLen;i++) mono[i]+=d[i]/chs;
  }
  const ratio=audioBuf.sampleRate/targetRate;
  const outLen=Math.max(1,Math.round(srcLen/ratio));
  const buf=new ArrayBuffer(44+outLen*2);
  const v=new DataView(buf);
  const ws=(o,s)=>{for(let i=0;i<s.length;i++)v.setUint8(o+i,s.charCodeAt(i));};
  ws(0,'RIFF'); v.setUint32(4,36+outLen*2,true); ws(8,'WAVE');
  ws(12,'fmt '); v.setUint32(16,16,true); v.setUint16(20,1,true);
  v.setUint16(22,1,true); v.setUint32(24,targetRate,true);
  v.setUint32(28,targetRate*2,true); v.setUint16(32,2,true); v.setUint16(34,16,true);
  ws(36,'data'); v.setUint32(40,outLen*2,true);
  for(let i=0;i<outLen;i++){
    const pos=i*ratio, idx=Math.floor(pos), frac=pos-idx;
    const s0=mono[Math.min(idx,srcLen-1)], s1=mono[Math.min(idx+1,srcLen-1)];
    const val=Math.max(-1,Math.min(1,s0+(s1-s0)*frac));
    v.setInt16(44+i*2,val<0?val*0x8000:val*0x7fff,true);
  }
  return new Blob([buf],{type:'audio/wav'});
}
function _startBrowserSpeech(opts){
  const SR=window.SpeechRecognition||window.webkitSpeechRecognition;
  if(!SR || !window.isSecureContext){
    if(opts.input) opts.input.focus();
    opts.onStatus(opts.fallbackTip);
    return;
  }
  try{
    const rec=new SR();
    rec.lang=navigator.language||'en-US';
    rec.interimResults=true;
    rec.continuous=false;
    rec.maxAlternatives=1;
    let finalText='';
    _voiceRec=rec;
    _voiceBtn=opts.btn;
    if(opts.btn){
      opts.btn.dataset.origLabel=opts.btn.getAttribute('aria-label')||'';
      opts.btn.classList.add('listening');
      opts.btn.setAttribute('aria-label','Stop recording');
    }
    opts.onStatus('Listening… tap mic to stop');
    rec.onresult=e=>{
      let interim='';
      for(let i=e.resultIndex;i<e.results.length;i++){
        const tr=e.results[i][0].transcript;
        if(e.results[i].isFinal) finalText+=tr;
        else interim+=tr;
      }
      if(opts.onInterim) opts.onInterim((finalText||interim).trim());
    };
    rec.onerror=()=>{
      stopVoiceRec();
      opts.onFail("Couldn't hear that — try again");
    };
    rec.onend=()=>{
      stopVoiceRec();
      const txt=(finalText||'').trim();
      if(txt) opts.onResult({text:txt,draft:null});
      else opts.onFail("Couldn't hear that — try again");
    };
    rec.start();
  }catch(e){
    stopVoiceRec();
    if(opts.input) opts.input.focus();
    opts.onStatus(opts.fallbackTip);
  }
}
async function recordVoice(opts){
  if(_voiceMedia && _voiceBtn===opts.btn){
    try{ if(_voiceMedia.state!=='inactive') _voiceMedia.stop(); }catch(e){ stopVoiceRec(); }
    return;
  }
  if(_voiceRec && _voiceBtn===opts.btn){ stopVoiceRec(); opts.onStatus(''); return; }
  stopVoiceRec();
  if(!window.isSecureContext || !navigator.mediaDevices || !navigator.mediaDevices.getUserMedia || typeof MediaRecorder==='undefined'){
    _startBrowserSpeech(opts);
    return;
  }
  let stream=null;
  try{
    stream=await navigator.mediaDevices.getUserMedia({audio:{channelCount:1,echoCancellation:true,noiseSuppression:true}});
  }catch(e){
    _startBrowserSpeech(opts);
    return;
  }
  const chunks=[];
  let mr=null;
  try{
    mr=new MediaRecorder(stream);
  }catch(e){
    stream.getTracks().forEach(t=>t.stop());
    _startBrowserSpeech(opts);
    return;
  }
  _voiceStream=stream;
  _voiceMedia=mr;
  _voiceBtn=opts.btn;
  if(opts.btn){
    opts.btn.dataset.origLabel=opts.btn.getAttribute('aria-label')||'';
    opts.btn.classList.add('listening');
    opts.btn.setAttribute('aria-label','Stop recording');
  }
  opts.onStatus('🎙️ Recording… tap mic to stop');
  mr.ondataavailable=e=>{ if(e.data&&e.data.size) chunks.push(e.data); };
  mr.onerror=()=>{ stopVoiceRec(); opts.onFail("Couldn't hear that — try again"); };
  mr.onstop=async ()=>{
    clearTimeout(_voiceMaxTimer); _voiceMaxTimer=null;
    const activeStream=_voiceStream;
    _voiceStream=null; _voiceMedia=null;
    _resetVoiceBtn(_voiceBtn); _voiceBtn=null;
    if(activeStream) activeStream.getTracks().forEach(t=>t.stop());
    if(!chunks.length){ opts.onFail("Couldn't hear that — try again"); return; }
    opts.onStatus('Transcribing…');
    try{
      const blob=new Blob(chunks,{type:mr.mimeType||'audio/webm'});
      const AC=window.AudioContext||window.webkitAudioContext;
      const ctx=new AC();
      let wavBlob=null;
      try{
        const decoded=await ctx.decodeAudioData(await blob.arrayBuffer());
        wavBlob=encodeWav16k(decoded);
      }finally{
        if(ctx.close) ctx.close().catch(()=>{});
      }
      const q=opts.mode==='draft'
        ? 'mode=draft&today='+encodeURIComponent(localDateStr(new Date()))
        : 'mode=search';
      const r=await fetch('/api/voice?'+q,{method:'POST',
        headers:{'Content-Type':'audio/wav'},body:wavBlob});
      if(r.status===401){ location.reload(); return; }
      const d=await r.json().catch(()=>({}));
      if(r.status===501 && d.code==='vosk_unavailable'){
        _startBrowserSpeech(opts);
        return;
      }
      if(!r.ok){ opts.onFail(d.error||"Couldn't hear that — try again"); return; }
      const txt=String(d.text||'').trim();
      if(!txt){ opts.onFail("Couldn't hear that — try again"); return; }
      opts.onResult(d);
    }catch(e){
      opts.onFail("Couldn't hear that — try again");
    }
  };
  mr.start();
  _voiceMaxTimer=setTimeout(()=>{ try{ if(mr.state!=='inactive') mr.stop(); }catch(e){} },12000);
}
function startVoiceSearch(){
  const inp=document.getElementById('search');
  const btn=document.getElementById('search-voice-btn');
  recordVoice({
    btn, input:inp, mode:'search',
    fallbackTip:"Tap your keyboard's mic key to search by voice",
    onStatus:msg=>{ if(msg) showToast(msg); },
    onInterim:txt=>{ if(inp&&txt){ inp.value=txt; syncSearchClear(); debouncedRender(); } },
    onFail:msg=>showToast(msg),
    onResult:d=>{
      const q=String(d.text||'').replace(/^[\\s.,!?;:]+|[\\s.,!?;:]+$/g,'').trim();
      if(!q){ showToast("Couldn't hear that — try again"); return; }
      if(inp){ inp.value=q; syncSearchClear(); render(); }
      showToast('🔍 Searching: '+q);
      haptic(10);
    }
  });
}
function applyDraftFields(d){
  setAddMode('manual');
  const filled=[];
  const nameEl=document.getElementById('name');
  const qtyEl=document.getElementById('qty');
  const unitEl=document.getElementById('unit');
  const locEl=document.getElementById('location');
  const expEl=document.getElementById('expiry');
  if(d.name){ nameEl.value=d.name; filled.push(nameEl); }
  if(d.qty!==undefined&&d.qty!==null){ qtyEl.value=d.qty; filled.push(qtyEl); }
  if(d.unit){ setUnit(d.unit); filled.push(unitEl); }
  else setUnit('');
  if(d.location&&FRIDGE_LOCS.includes(d.location)){
    locEl.value=d.location; filled.push(locEl);
  }
  expEl.value=d.expiry||'';
  syncExpiryState();
  if(d.expiry) filled.push(expEl);
  flashFields(filled);
  setVoiceStatus('Draft filled — review & tap Add to Fridge ✓');
  showToast('Draft filled — review & tap Add to Fridge ✓');
  haptic(10);
}
function startVoiceDraft(){
  const inp=document.getElementById('voice-draft');
  const btn=document.getElementById('voice-mic-btn');
  if(!inp) return;
  recordVoice({
    btn, input:inp, mode:'draft',
    fallbackTip:"Tap your keyboard's mic key to dictate, then tap Fill",
    onStatus:msg=>setVoiceStatus(msg),
    onInterim:txt=>{ inp.value=txt; },
    onFail:msg=>setVoiceStatus(msg),
    onResult:d=>{
      const txt=String(d.text||'').trim();
      if(!txt){ setVoiceStatus("Couldn't hear that — try again"); return; }
      inp.value=txt;
      if(d.draft) applyDraftFields(d.draft);
      else fillFromVoice();
    }
  });
}
async function fillFromVoice(){
  const inp=document.getElementById('voice-draft');
  const btn=document.getElementById('voice-fill-btn');
  if(!inp) return;
  const text=inp.value.trim();
  if(!text){ inp.focus(); setVoiceStatus('Type or dictate an item first'); return; }
  if(btn) btn.disabled=true;
  setVoiceStatus('Parsing draft…');
  try{
    const r=await fetch('/api/parse-item',{method:'POST',
      headers:{'Content-Type':'application/json'},
      body:JSON.stringify({text,today:localDateStr(new Date())})});
    if(r.status===401){ location.reload(); return; }
    const d=await r.json().catch(()=>({}));
    if(!r.ok){ setVoiceStatus(d.error||'Could not parse draft'); return; }
    applyDraftFields(d);
  }catch(e){
    setVoiceStatus('Parse failed: '+e.message);
  }finally{
    if(btn) btn.disabled=false;
  }
}
let receiptItems=[];
function renderCookPick(){
  const mode=document.getElementById('cook-mode').value;
  const el=document.getElementById('cook-pick');
  el.style.display=mode==='select'?'':'none';
  if(mode!=='select') return;
  el.innerHTML=items.length?items.map(i=>`<label style="display:flex;gap:10px;
    align-items:center;padding:8px 4px;border-bottom:1px solid #e2e8f0">
    <input type="checkbox" class="cook-check" value="${i.id}" checked
      style="width:20px;height:20px">
    <span>${esc(i.name)} <span style="color:var(--muted)">${i.qty}${i.unit?' '+esc(i.unit):''}</span></span>
    </label>`).join(''):'<div class="empty">No items yet.</div>';
}
function clearCook(){
  lastRecipes=[];
  const el=document.getElementById('cook-result');
  if(el) el.innerHTML='';
  const cb=document.getElementById('cook-clear-btn');
  if(cb) cb.style.display='none';
}
const STYLE_NAMES={quick:'⚡ Quick', 'high-protein':'💪 High-Protein', 'one-pan':'🍳 One-Pan',
  healthy:'🥗 Healthy', comfort:'🍲 Comfort', soup:'🍜 Soup/Stew', 'meal-prep':'🍱 Meal Prep'};
const DIET_NAMES={'low-carb':'🥑 Low-Carb', vegetarian:'🥬 Vegetarian', pescatarian:'🐟 Pescatarian',
  'gluten-free':'🌾 Gluten-Free', 'dairy-free':'🥛 Dairy-Free', 'low-sodium':'🧂 Low-Sodium'};
const CP_PREP_WORDS=new Set([
  'fresh','organic','raw','frozen','cooked','baby','chopped','diced','sliced','minced',
  'grated','shredded','crushed','peeled','whole','large','medium','small','extra',
  'boneless','skinless','lean','plain','unsalted','salted','fillet','fillets','clove',
  'cloves','leaf','leaves','stalk','stalks','head','heads','sprig','sprigs','ripe',
  'unsweetened','natural','free','range','cage','wild','caught','some','more','little',
  'bit','of','the','a','an'
]);
const CP_LEAD_RE=/^(?:a\\s+|an\\s+|some\\s+|pinch\\s+of\\s+|dash\\s+of\\s+|splash\\s+of\\s+|\\d+(?:[./]\\d+)?\\s*(?:tsp|tbsp|teaspoons?|tablespoons?|cups?|oz|g|kg|lb|lbs|ml|l|pcs?|pieces?|packs?|bags?|boxes?|cans?|jars?|tubs?|bottles?|cartons?|bunches?|slices?|cloves?)?\\s*(?:of\\s+)?)+/i;
function cpSingular(w){
  if(w.length>4&&w.endsWith('ies')) return w.slice(0,-3)+'y';
  if(w.length>4&&(w.endsWith('oes')||w.endsWith('ches')||w.endsWith('shes')||w.endsWith('xes'))) return w.slice(0,-2);
  if(w.length>3&&w.endsWith('s')&&!w.endsWith('ss')&&!w.endsWith('us')&&!w.endsWith('is')) return w.slice(0,-1);
  return w;
}
function cpIngTokens(txt){
  let s=String(txt||'').normalize('NFC').trim().toLowerCase().replace(/\\([^)]*\\)/g,'');
  s=s.replace(CP_LEAD_RE,'');
  const raw=(s.match(/[\\p{L}\\p{N}]{2,}/gu)||[]).map(cpSingular);
  const core=raw.filter(w=>!CP_PREP_WORDS.has(w));
  return new Set(core.length?core:raw);
}
function cpIsSubset(a,b){
  if(!a.size||a.size>b.size) return false;
  for(const x of a) if(!b.has(x)) return false;
  return true;
}
function matchFridgeItemClient(ingText){
  const ingToks=cpIngTokens(ingText);
  if(!ingToks.size) return null;
  let best=null, bestScore=-1, bestIdx=999999;
  items.forEach((it,idx)=>{
    const itemToks=cpIngTokens(it.name);
    if(!itemToks.size) return;
    let score=-1;
    if(ingToks.size===itemToks.size && cpIsSubset(ingToks,itemToks)) score=100;
    else if(cpIsSubset(ingToks,itemToks)) score=75-Math.min(15,itemToks.size-ingToks.size);
    else if(itemToks.size>=2 && cpIsSubset(itemToks,ingToks)) score=62-Math.min(10,ingToks.size-itemToks.size);
    if(score<0) return;
    if(it.kind!=='cooked') score+=4;
    if(score>bestScore || (score===bestScore && idx<bestIdx)){ best=it; bestScore=score; bestIdx=idx; }
  });
  return best;
}
function syncCookSections(){
  for(const [k,hid,bid] of [['plan','cook-plan-head','cook-plan-body'],['ideas','cook-ideas-head','cook-ideas-body']]){
    const h=document.getElementById(hid), b=document.getElementById(bid);
    if(!h||!b) continue;
    let open=true;
    try{ const v=localStorage.getItem('cook-sec-'+k); if(v==='0') open=false; }catch(e){}
    h.setAttribute('aria-expanded',String(open));
    b.style.display=open?'':'none';
  }
}
function toggleCookSection(which,forceOpen){
  const hid=which==='plan'?'cook-plan-head':'cook-ideas-head';
  const bid=which==='plan'?'cook-plan-body':'cook-ideas-body';
  const h=document.getElementById(hid), b=document.getElementById(bid);
  if(!h||!b) return;
  const open=(forceOpen!==undefined)?Boolean(forceOpen):(b.style.display==='none');
  h.setAttribute('aria-expanded',String(open));
  b.style.display=open?'':'none';
  try{ localStorage.setItem('cook-sec-'+which, open?'1':'0'); }catch(e){}
  playDoorSound('tap');
}
let cpModalEditId=null, cpModalFridgeIds=[], cpModalMissing=[], cpAiPrevSnapshot=null, openQuickAddDishId=null, cookedPromptId=null;
async function loadCookPlan(){
  const r=await fetch('/api/cook-plan');
  if(r.status===401){ location.reload(); return; }
  cookPlan=await r.json().catch(()=>[]);
  renderCookPlan();
  render();
}
function renderCookPlan(){
  const cc=document.getElementById('cookcount'); if(cc) cc.textContent=cookPlan.length;
  const badge=document.getElementById('cook-plan-badge');
  if(badge) badge.textContent=cookPlan.length===1?'1 plan':(cookPlan.length+' plans');
  const meta=document.getElementById('cook-plan-meta');
  if(meta){
    const pr=cookPlan.filter(x=>x.priority).length;
    meta.textContent=pr?('👍 '+pr+' priority'):'';
  }
  const el=document.getElementById('cook-plan-list'); if(!el) return;
  if(!cookPlan.length){
    el.innerHTML='<div class="cp-empty"><div>No meal plans yet. Create a plan from your fridge or tap <strong>✦ Ask AI</strong> to draft one.</div>'+
      '<button type="button" onclick="openCookPlanModal()">+ New Plan</button></div>';
    return;
  }
  const itemById=new Map(items.map(it=>[it.id,it]));
  el.innerHTML=cookPlan.map(x=>{
    const tags=[];
    if(x.cuisine&&x.cuisine!=='any') tags.push(x.cuisine);
    if(x.meal_style&&STYLE_NAMES[x.meal_style]) tags.push(STYLE_NAMES[x.meal_style]);
    if(x.diet&&DIET_NAMES[x.diet]) tags.push(DIET_NAMES[x.diet]);
    const linkedIds=Array.isArray(x.fridge_item_ids)?[...x.fridge_item_ids]:[];
    if(x.item_id && !linkedIds.includes(x.item_id)) linkedIds.unshift(x.item_id);
    const chips=[];
    const shownLow=new Set();
    for(const fid of linkedIds){
      const it=itemById.get(fid);
      if(it){
        const mapQty=(x.item_qtys&&Number(x.item_qtys[String(fid)]))||0;
        const rq=mapQty>0?mapQty:((x.item_id===fid && x.planned_qty>0)?x.planned_qty:0);
        const qtySuffix=rq>0?(' ('+fmtNum(rq)+(it.unit?' '+it.unit:'')+')'):'';
        chips.push(`<span class="cp-chip cp-chip-in">✓ ${esc(it.name+qtySuffix)}</span>`);
        shownLow.add(it.name.toLowerCase());
      }
    }
    for(const u of (x.uses||[])){
      const low=String(u||'').toLowerCase();
      if(!low || shownLow.has(low)) continue;
      const hit=matchFridgeItemClient(u);
      if(hit && shownLow.has(hit.name.toLowerCase())) continue;
      if(hit){
        chips.push(`<span class="cp-chip cp-chip-in">✓ ${esc(hit.name)}</span>`);
        shownLow.add(hit.name.toLowerCase());
      } else {
        chips.push(`<span class="cp-chip cp-chip-extra">${esc(u)}</span>`);
        shownLow.add(low);
      }
    }
    for(const m of (x.missing||[])){
      chips.push(`<span class="cp-chip cp-chip-miss">${esc(m)}</span>`);
    }
    const qOpen=openQuickAddDishId===x.id;
    const availFridge=qOpen?items.filter(it=>!linkedIds.includes(it.id)):[];
    const qTray=qOpen?`<div class="cp-qadd-tray" id="cp-qadd-${x.id}">
      ${availFridge.length?`<div class="cp-qadd-chips">${availFridge.slice(0,12).map(it=>
        `<button type="button" class="cp-qadd-chip" onclick="quickAddFridgeToDish(${x.id},${it.id})">+ ${esc(it.name)}</button>`
      ).join('')}</div>`:''}
      <div class="cp-qadd-row">
        <input id="cp-qadd-in-${x.id}" type="text" maxlength="60" placeholder="Add fridge or missing ingredient…" autocomplete="off"
          onkeydown="if(event.key==='Enter'){event.preventDefault();quickAddTextToDish(${x.id});}">
        <button type="button" onclick="quickAddTextToDish(${x.id})">Add</button>
      </div>
    </div>`:'';
    const cOpen=(cookedPromptId===x.id);
    const cookedBox=cOpen?`<div class="cp-cooked-prompt" id="cp-cooked-prompt-${x.id}">
      <div class="cp-cooked-msg">🍳 Marked cooked! Remove this plan or save it for future meals?</div>
      <div class="cp-cooked-btns">
        <button type="button" class="danger" onclick="finishCookPlan(${x.id},'remove')">Remove plan</button>
        <button type="button" onclick="finishCookPlan(${x.id},'save')">Save for future</button>
        <button type="button" class="ghost" onclick="cancelCookedPrompt()">Cancel</button>
      </div>
    </div>`:'';
    return `<div class="cp-card${x.priority?' prio':''}" data-plan-id="${x.id}">
      <div class="cp-head">
        <div class="cp-title">${x.priority?'👉 ':''}${esc(x.title)}</div>
        <div class="cp-badges">
          ${x.target_date?`<span class="cp-date-badge">📅 ${esc(formatExactDate(x.target_date))}</span>`:''}
          ${x.priority?'<span class="cp-prio-badge">👍 Priority</span>':''}
        </div>
      </div>
      ${tags.length?`<div class="cp-tags">${tags.map(t=>`<span class="cp-tag">${esc(t)}</span>`).join('')}</div>`:''}
      ${chips.length?`<div class="cp-ing-row">${chips.join('')}</div>`:''}
      ${x.steps?`<div style="font-size:14px;line-height:1.4">${esc(x.steps)}</div>`:''}
      ${qTray}${cookedBox}
      <div class="cp-acts">
        <button type="button" class="ghost" onclick="openCookPlanModal(${x.id})">✏️ Edit</button>
        <button type="button" class="ghost" onclick="toggleQuickAddToDish(${x.id})">${qOpen?'Done':'+ Add to dish'}</button>
        ${(x.missing||[]).length?`<button type="button" class="ghost" onclick="addMissingToShop(${x.id})">🛒 Add missing</button>`:''}
        <button type="button" class="ghost" onclick="promptCookedPlan(${x.id})">✓ Cooked</button>
        <button type="button" class="ghost cp-prio-btn${x.priority?' on':''}" onclick="toggleCookPlanPriority(${x.id})">${x.priority?'👍 Prioritized':'👍 Prioritize'}</button>
        <button type="button" class="danger" onclick="delCookPlan(${x.id},false)" aria-label="Remove dish">✕</button>
      </div>
    </div>`;
  }).join('');
}
function toggleQuickAddToDish(id){
  openQuickAddDishId=(openQuickAddDishId===id)?null:id;
  renderCookPlan();
  if(openQuickAddDishId===id){
    const inp=document.getElementById('cp-qadd-in-'+id);
    if(inp) setTimeout(()=>inp.focus(),20);
  }
}
async function quickAddFridgeToDish(cpId,itemId){
  const r=await fetch('/api/cook-plan/'+cpId,{method:'PATCH',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({add_fridge_item_id:itemId})});
  if(r.status===401){ location.reload(); return; }
  if(r.ok){
    haptic(8);
    await loadCookPlan();
    showToast('✓ Added fridge item to dish');
  }
}
async function quickAddTextToDish(cpId){
  const inp=document.getElementById('cp-qadd-in-'+cpId);
  const val=(inp?inp.value:'').trim();
  if(!val){ if(inp) inp.focus(); return; }
  const r=await fetch('/api/cook-plan/'+cpId,{method:'PATCH',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({add_ingredient:val})});
  if(r.status===401){ location.reload(); return; }
  const d=await r.json().catch(()=>({}));
  if(r.ok){
    if(inp) inp.value='';
    haptic(8);
    await loadCookPlan();
    showToast(d.matched_fridge?('✓ Matched '+d.matched_fridge+' in your fridge'):('Added '+val));
  } else {
    showToast('⚠️ '+(d.error||'Could not add ingredient'));
  }
}
function openCookPlanModal(editId,openAi){
  const modal=document.getElementById('cp-modal'); if(!modal) return;
  cpAiPrevSnapshot=null;
  const undoEl=document.getElementById('cp-ai-undo');
  if(undoEl) undoEl.style.display='none';
  const statusEl=document.getElementById('cp-ai-status');
  if(statusEl) statusEl.textContent='';
  const promptEl=document.getElementById('cp-ai-prompt');
  if(promptEl) promptEl.value='';
  const missIn=document.getElementById('cp-miss-input');
  if(missIn) missIn.value='';
  const plan=editId?cookPlan.find(p=>p.id===editId):null;
  cpModalEditId=plan?plan.id:null;
  document.getElementById('cp-modal-title').textContent=plan?'Edit Cook Plan':'New Cook Plan';
  document.getElementById('cp-title').value=plan?(plan.title||''):'';
  document.getElementById('cp-date').value=plan?(plan.target_date||''):'';
  syncDateWrap(document.getElementById('cp-date'));
  document.getElementById('cp-steps').value=plan?(plan.steps||''):'';
  const liveIds=new Set(items.map(it=>it.id));
  cpModalFridgeIds=[];
  if(plan){
    for(const fid of (plan.fridge_item_ids||[])){
      if(liveIds.has(fid) && !cpModalFridgeIds.includes(fid)) cpModalFridgeIds.push(fid);
    }
    if(plan.item_id && liveIds.has(plan.item_id) && !cpModalFridgeIds.includes(plan.item_id)){
      cpModalFridgeIds.unshift(plan.item_id);
    }
    for(const u of (plan.uses||[])){
      const hit=matchFridgeItemClient(u);
      if(hit && !cpModalFridgeIds.includes(hit.id)) cpModalFridgeIds.push(hit.id);
    }
  }
  cpModalMissing=plan?[...(plan.missing||[])]:[];
  renderCookPlanModalChips();
  toggleCookPlanAiBox(Boolean(openAi));
  modal.style.display='flex';
  setTimeout(()=>{
    const target=openAi?document.getElementById('cp-ai-prompt'):document.getElementById('cp-title');
    if(target) target.focus();
  },40);
}
function closeCookPlanModal(){
  const modal=document.getElementById('cp-modal');
  if(modal) modal.style.display='none';
  cpModalEditId=null;
  cpAiPrevSnapshot=null;
}
function renderCookPlanModalChips(){
  const fEl=document.getElementById('cp-fridge-chips');
  if(fEl){
    if(!items.length){
      fEl.innerHTML='<span style="font-size:13px;color:var(--muted)">Your fridge is currently empty.</span>';
    } else {
      const selSet=new Set(cpModalFridgeIds);
      fEl.innerHTML=items.map(it=>{
        const on=selSet.has(it.id);
        return `<button type="button" class="cp-fchip${on?' on':''}" data-fridge-id="${it.id}" aria-pressed="${on}" onclick="toggleCpFridgeChip(${it.id})">${on?'✓ ':'+ '}${esc(it.name)}</button>`;
      }).join('');
    }
  }
  const mEl=document.getElementById('cp-miss-chips');
  if(mEl){
    mEl.innerHTML=cpModalMissing.map((m,idx)=>
      `<span class="cp-mchip">${esc(m)}<button type="button" onclick="removeCpMissing(${idx})" aria-label="Remove ${escAttr(m)}">×</button></span>`
    ).join('');
  }
}
function toggleCpFridgeChip(itemId){
  const idx=cpModalFridgeIds.indexOf(itemId);
  if(idx>=0) cpModalFridgeIds.splice(idx,1);
  else cpModalFridgeIds.push(itemId);
  playDoorSound('tap');
  renderCookPlanModalChips();
}
function addCookPlanManualIng(){
  const inp=document.getElementById('cp-miss-input'); if(!inp) return;
  const raw=(inp.value||'').trim();
  if(!raw){ inp.focus(); return; }
  const parts=raw.split(',').map(s=>s.trim()).filter(Boolean);
  const matchedNames=[];
  for(const part of parts){
    const hit=matchFridgeItemClient(part);
    if(hit){
      if(!cpModalFridgeIds.includes(hit.id)) cpModalFridgeIds.push(hit.id);
      matchedNames.push(hit.name);
      cpModalMissing=cpModalMissing.filter(m=>{
        const mh=matchFridgeItemClient(m);
        return !(mh && mh.id===hit.id);
      });
    } else {
      const low=part.toLowerCase();
      if(!cpModalMissing.some(x=>x.toLowerCase()===low)) cpModalMissing.push(part.slice(0,60));
    }
  }
  inp.value='';
  renderCookPlanModalChips();
  if(matchedNames.length) showToast('✓ Matched '+matchedNames.join(', ')+' in your fridge');
}
function removeCpMissing(idx){
  cpModalMissing.splice(idx,1);
  renderCookPlanModalChips();
}
function toggleCookPlanAiBox(force){
  const box=document.getElementById('cp-ai-box');
  const btn=document.getElementById('cp-ai-toggle');
  if(!box||!btn) return;
  const open=(force!==undefined)?Boolean(force):(box.style.display==='none');
  box.style.display=open?'flex':'none';
  btn.classList.toggle('on',open);
  btn.setAttribute('aria-expanded',String(open));
  if(open){
    const p=document.getElementById('cp-ai-prompt');
    if(p){ box.scrollIntoView({block:'nearest'}); setTimeout(()=>p.focus(),30); }
  }
}
async function runCookPlanAiAssist(){
  const pEl=document.getElementById('cp-ai-prompt');
  const goBtn=document.getElementById('cp-ai-go');
  const stEl=document.getElementById('cp-ai-status');
  const prompt=(pEl?pEl.value:'').trim();
  if(!prompt){ if(pEl) pEl.focus(); return; }
  if(goBtn) goBtn.disabled=true;
  if(stEl) stEl.textContent='Thinking…';
  try{
    const cur={
      title:document.getElementById('cp-title').value.trim(),
      target_date:document.getElementById('cp-date').value.trim(),
      fridge_item_ids:[...cpModalFridgeIds],
      missing:[...cpModalMissing],
      steps:document.getElementById('cp-steps').value.trim(),
    };
    const r=await fetch('/api/cook-plan/ai-assist',{method:'POST',
      headers:{'Content-Type':'application/json'},
      body:JSON.stringify({prompt,current:cur})});
    if(r.status===401){ location.reload(); return; }
    const d=await r.json().catch(()=>({}));
    if(!r.ok){
      if(stEl) stEl.textContent='⚠️ '+(d.error||'AI assist failed');
      return;
    }
    cpAiPrevSnapshot=cur;
    if(d.dish_name) document.getElementById('cp-title').value=d.dish_name;
    cpModalFridgeIds=Array.isArray(d.fridge_item_ids)?d.fridge_item_ids.map(Number).filter(Number.isFinite):[];
    cpModalMissing=Array.isArray(d.missing_ingredients)?d.missing_ingredients.slice():[];
    if(typeof d.notes==='string') document.getElementById('cp-steps').value=d.notes;
    renderCookPlanModalChips();
    const undoEl=document.getElementById('cp-ai-undo');
    const undoMsg=document.getElementById('cp-ai-undo-msg');
    if(undoMsg) undoMsg.textContent=`✦ Filled by ${d.source==='ai'?'AI':'smart match'} (${cpModalFridgeIds.length} in fridge · ${cpModalMissing.length} missing) — review before saving`;
    if(undoEl) undoEl.style.display='flex';
    if(stEl) stEl.textContent=`Matched ${cpModalFridgeIds.length} fridge item(s) · ${cpModalMissing.length} missing`;
    haptic(10);
  }catch(e){
    if(stEl) stEl.textContent='⚠️ '+e.message;
  }finally{
    if(goBtn) goBtn.disabled=false;
  }
}
function undoCookPlanAiFill(){
  if(!cpAiPrevSnapshot) return;
  document.getElementById('cp-title').value=cpAiPrevSnapshot.title||'';
  document.getElementById('cp-date').value=cpAiPrevSnapshot.target_date||'';
  syncDateWrap(document.getElementById('cp-date'));
  document.getElementById('cp-steps').value=cpAiPrevSnapshot.steps||'';
  cpModalFridgeIds=[...(cpAiPrevSnapshot.fridge_item_ids||[])];
  cpModalMissing=[...(cpAiPrevSnapshot.missing||[])];
  cpAiPrevSnapshot=null;
  renderCookPlanModalChips();
  const undoEl=document.getElementById('cp-ai-undo');
  if(undoEl) undoEl.style.display='none';
  const stEl=document.getElementById('cp-ai-status');
  if(stEl) stEl.textContent='Reverted AI fill.';
  haptic(6);
}
async function saveCookPlanModal(){
  // Also commit any typed-but-unclicked ingredient in #cp-miss-input
  const missIn=document.getElementById('cp-miss-input');
  if(missIn && missIn.value.trim()) addCookPlanManualIng();
  const titleEl=document.getElementById('cp-title');
  const title=(titleEl?titleEl.value:'').trim();
  if(!title){
    showToast('⚠️ Dish name is required');
    if(titleEl) titleEl.focus();
    return;
  }
  const saveBtn=document.getElementById('cp-save-btn');
  if(saveBtn) saveBtn.disabled=true;
  const payload={
    title,
    target_date:(document.getElementById('cp-date')?.value||'').trim(),
    fridge_item_ids:cpModalFridgeIds,
    missing:cpModalMissing,
    steps:(document.getElementById('cp-steps')?.value||'').trim(),
    keep_basics:true,
  };
  try{
    const url=cpModalEditId?('/api/cook-plan/'+cpModalEditId):'/api/cook-plan';
    const method=cpModalEditId?'PATCH':'POST';
    const r=await fetch(url,{method,headers:{'Content-Type':'application/json'},body:JSON.stringify(payload)});
    if(r.status===401){ location.reload(); return; }
    const d=await r.json().catch(()=>({}));
    if(!r.ok){ showToast('⚠️ '+(d.error||'Could not save plan')); return; }
    const wasEdit=Boolean(cpModalEditId);
    closeCookPlanModal();
    toggleCookSection('plan',true);
    haptic(10);
    await loadCookPlan();
    showToast(wasEdit?('✓ Updated: '+title):('📋 Saved to Cook Plan: '+title));
  }finally{
    if(saveBtn) saveBtn.disabled=false;
  }
}
async function saveToCookPlan(idx,btn,prio){
  const rec=lastRecipes[idx]; if(!rec) return;
  if(btn) btn.disabled=true;
  const matchedIds=[];
  for(const u of (rec.uses||[])){
    const hit=matchFridgeItemClient(u);
    if(hit && !matchedIds.includes(hit.id)) matchedIds.push(hit.id);
  }
  const r=await fetch('/api/cook-plan',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({...rec,fridge_item_ids:matchedIds,target_date:'',priority:prio?1:0})});
  if(r.status===401){ location.reload(); return; }
  if(r.ok){
    if(btn){ btn.textContent=prio?'👍 Added (Priority)':'✓ Added to Cook Plan'; }
    toggleCookSection('plan',true);
    haptic(10);
    await loadCookPlan();
    showToast((prio?'👍 Added as Priority: ':'📋 Added to Cook Plan: ')+rec.title);
  } else {
    if(btn) btn.disabled=false;
    showToast('⚠️ Could not save dish');
  }
}
async function toggleCookPlanPriority(id){
  const r=await fetch('/api/cook-plan/'+id,{method:'PATCH',headers:{'Content-Type':'application/json'},body:'{}'});
  if(r.status===401){ location.reload(); return; }
  if(r.ok){
    haptic(8);
    await loadCookPlan();
  }
}
function promptCookedPlan(id){
  cookedPromptId=(cookedPromptId===id)?null:id;
  if(cookedPromptId===id) openQuickAddDishId=null;
  playDoorSound('tap');
  renderCookPlan();
}
function cancelCookedPrompt(){
  cookedPromptId=null;
  renderCookPlan();
}
async function finishCookPlan(id,mode){
  const plan=cookPlan.find(p=>p.id===id);
  const title=plan?plan.title:'Cook Plan';
  const keep=(mode==='save');
  const r=await fetch('/api/cook-plan/'+id+'/cooked',{method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({keep})});
  if(r.status===401){ location.reload(); return; }
  if(r.ok){
    if(cookedPromptId===id) cookedPromptId=null;
    if(openQuickAddDishId===id) openQuickAddDishId=null;
    haptic(10);
    await Promise.all([loadCookPlan(), load()]);
    if(keep) showActionHud('Saved for Future', title, 'ok');
    else showActionHud('Meal Cooked', title+' · Removed', 'cook');
  } else {
    showToast('⚠️ Could not update Cook Plan');
  }
}
async function delCookPlan(id,cooked){
  const r=await fetch('/api/cook-plan/'+id+(cooked?'?cooked=1':''),{method:'DELETE'});
  if(r.ok){
    if(openQuickAddDishId===id) openQuickAddDishId=null;
    if(cookedPromptId===id) cookedPromptId=null;
    await Promise.all([loadCookPlan(), load()]);
    showToast(cooked?'✓ Marked cooked and updated inventory':'Removed from Cook Plan');
  }
}
async function addMissingToShop(id){
  const x=cookPlan.find(p=>p.id===id); if(!x||!(x.missing||[]).length) return;
  for(const item of x.missing){
    await fetch('/api/shopping',{method:'POST',headers:{'Content-Type':'application/json'},
      body:JSON.stringify({name:item,qty:1})});
  }
  await loadShop();
  showToast('🛒 Added '+x.missing.length+' missing item(s) to Shopping');
}
async function cookIdeas(btn){
  const el=document.getElementById('cook-result');
  const cb=document.getElementById('cook-clear-btn');
  el.innerHTML='<p style="color:var(--muted)">Thinking…</p>'; btn.disabled=true;
  if(cb) cb.style.display='none';
  try{
    const r=await fetch('/api/cook',{method:'POST',
      headers:{'Content-Type':'application/json'},
      body:JSON.stringify({
        cuisine:document.getElementById('cuisine').value,
        meal_style:document.getElementById('cook-style')?.value||'any',
        diet:document.getElementById('cook-diet')?.value||'none',
        ids:document.getElementById('cook-mode').value==='select'
          ?[...document.querySelectorAll('.cook-check:checked')].map(c=>parseInt(c.value))
          :null})});
    const d=await r.json();
    if(!r.ok){
      el.innerHTML='<p>'+esc(d.error||'Failed.')+'</p>';
      if(cb) cb.style.display='';
      return;
    }
    lastRecipes=d.recipes||[];
    el.innerHTML=lastRecipes.map((x,idx)=>{
      const chips=[];
      const seenF=new Set();
      for(const u of (x.uses||[])){
        const hit=matchFridgeItemClient(u);
        const lbl=hit?hit.name:u;
        if(seenF.has(lbl.toLowerCase())) continue;
        seenF.add(lbl.toLowerCase());
        chips.push(`<span class="cp-chip cp-chip-in">✓ ${esc(lbl)}</span>`);
      }
      for(const m of (x.missing||[])){
        const hit=matchFridgeItemClient(m);
        if(hit){
          if(!seenF.has(hit.name.toLowerCase())){
            seenF.add(hit.name.toLowerCase());
            chips.push(`<span class="cp-chip cp-chip-in">✓ ${esc(hit.name)}</span>`);
          }
        } else {
          chips.push(`<span class="cp-chip cp-chip-miss">${esc(m)}</span>`);
        }
      }
      return `<div class="cp-card">
      <div class="cp-title">${esc(x.title)}</div>
      ${chips.length?`<div class="cp-ing-row">${chips.join('')}</div>`:''}
      <div style="font-size:14px;line-height:1.4">${esc(x.steps)}</div>
      <div class="cp-acts">
        <button type="button" onclick="saveToCookPlan(${idx},this,false)">+ Add to Cook Plan</button>
        <button type="button" class="ghost" onclick="saveToCookPlan(${idx},this,true)">👍 Add as Priority</button>
      </div></div>`;
    }).join('')+
      '<div class="row" style="margin-top:8px"><button type="button" class="ghost" onclick="clearCook()">Clear suggestions</button></div>';
    if(cb) cb.style.display='';
  }catch(e){
    el.innerHTML='<p>Failed: '+esc(e.message)+'</p>';
    if(cb) cb.style.display='';
  }finally{
    btn.disabled=false;
  }
}
function toggleDevTools(){
  const b=document.getElementById('dev-tools-box');
  const h=document.getElementById('dev-tools-head');
  if(!b||!h) return;
  const open=b.style.display==='none';
  b.style.display=open?'':'none';
  h.setAttribute('aria-expanded',String(open));
}
async function toggleNotes(){
  const b=document.getElementById('notes-box');
  const h=document.getElementById('notes-head');
  if(!b||!h) return;
  const open=b.style.display==='none';
  b.style.display=open?'':'none';
  h.setAttribute('aria-expanded',String(open));
  if(open) loadNotes();
}
async function loadNotes(){
  const el=document.getElementById('notes-list'); if(!el) return;
  const r=await fetch('/api/notes'); if(r.status===401){ location.reload(); return; }
  const list=await r.json().catch(()=>[]);
  el.innerHTML=list.length?list.map(n=>`<div class="note-item"><div class="grow">`+
    `<div class="note-text">${esc(n.text)}</div>`+
    `<div class="note-meta">${n.author?esc(n.author)+' · ':''}${esc(n.created)}</div></div>`+
    `<button type="button" class="danger" style="padding:5px 9px;font-size:13px" aria-label="Delete note" onclick="delNote(${n.id})">✕</button></div>`
  ).join(''):'<div class="empty" style="padding:10px 0">No notes yet.</div>';
}
async function addNote(){
  const tEl=document.getElementById('note-text');
  const aEl=document.getElementById('note-author');
  const text=(tEl?tEl.value:'').trim();
  if(!text){ if(tEl) tEl.focus(); return; }
  const r=await fetch('/api/notes',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({text,author:(aEl?aEl.value:'').trim()})});
  if(r.status===401){ location.reload(); return; }
  if(r.ok){
    tEl.value='';
    await loadNotes();
    showToast('📝 Note saved');
  }
}
async function delNote(id){
  await fetch('/api/notes/'+id,{method:'DELETE'});
  loadNotes();
}
async function toggleApiLogs(){
  const b=document.getElementById('logs-box');
  const h=document.getElementById('logs-head');
  if(!b||!h) return;
  const open=b.style.display==='none';
  b.style.display=open?'':'none';
  h.setAttribute('aria-expanded',String(open));
  if(open) loadApiLogs();
}
async function loadApiLogs(){
  const el=document.getElementById('logs-list');
  const sum=document.getElementById('logs-summary');
  if(!el) return;
  const q=new URLSearchParams();
  const a=document.getElementById('log-actor')?.value||'';
  const s=document.getElementById('log-status')?.value||'';
  if(a) q.set('actor',a);
  if(s) q.set('status',s);
  const r=await fetch('/api/logs'+(q.toString()?'?'+q.toString():''));
  if(r.status===401){ location.reload(); return; }
  const d=await r.json().catch(()=>({logs:[],total:0}));
  if(sum) sum.textContent=`Showing ${d.logs.length} of ${d.total} logged API call(s) (keeps latest 200; secrets are never logged).`;
  el.innerHTML=d.logs.length?d.logs.map(l=>{
    const cls=l.status>=500?'err':l.status>=400?'warn':'ok';
    return `<div class="log-row"><div class="log-top">`+
      `<span class="log-st ${cls}">${l.status}</span>`+
      `<span class="log-path">${esc(l.method)} ${esc(l.path)}</span></div>`+
      `<div class="log-meta">${esc(l.ts)} · ${esc(l.actor)} (${esc(l.client)}) · ${esc(l.ip)} · ${l.ms}ms</div></div>`;
  }).join(''):'<div class="empty" style="padding:12px 0">No API calls logged yet.</div>';
}
function exportApiLogs(){
  const q=new URLSearchParams();
  const a=document.getElementById('log-actor')?.value||'';
  const s=document.getElementById('log-status')?.value||'';
  if(a) q.set('actor',a);
  if(s) q.set('status',s);
  downloadFile('/api/logs.csv'+(q.toString()?'?'+q.toString():''),'fridge-api-logs.csv');
}
async function clearApiLogs(){
  if(!confirm('Clear all saved API call logs?')) return;
  const r=await fetch('/api/logs',{method:'DELETE'});
  if(r.ok){ loadApiLogs(); showToast('API logs cleared'); }
}
function renderStaples(){
  const el=document.getElementById('staple-list'); if(!el) return;
  el.innerHTML=staples.length?staples.map(st=>`<div class="item">
    <div class="grow"><div class="name" style="font-size:15px">⭐ ${esc(st.name)}</div>
    <div class="meta">auto-add at ≤ ${st.min_qty}${st.unit?' '+esc(st.unit):''}</div></div>
    <button class="danger" onclick="delStaple(${st.id})">✕</button></div>`).join('')
    :'<div class="empty">No staples yet.</div>';
}
async function addStaple(){
  const name=document.getElementById('staple-name').value.trim(); if(!name) return;
  await fetch('/api/staples',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({name,min_qty:parseFloat(document.getElementById('staple-min').value)||0})});
  document.getElementById('staple-name').value='';
  loadAll();
}
async function delStaple(id){
  await fetch('/api/staples/'+id,{method:'DELETE'}); loadAll();
}
async function toggleHist(){
  const b=document.getElementById('hist-box');
  const open=b.style.display==='none';
  b.style.display=open?'':'none';
  document.getElementById('hist-head').setAttribute('aria-expanded',open);
  if(!open) return;
  const r=await fetch('/api/history'); const d=await r.json();
  document.getElementById('hist-summary').textContent=
    d.total+' item(s) finished · '+d.wasted+' wasted (expired before use)'+
    (d.top.length?' · most used: '+d.top.map(t=>t.name+' ×'+t.n).join(', '):'');
  document.getElementById('hist-list').innerHTML=d.history.slice(0,30).map(h=>
    `<div class="item"><div class="grow"><div class="name" style="font-size:15px">${esc(h.name)}</div>
     <div class="meta">${h.qty} ${esc(h.unit)} · ${esc(h.added)} → ${esc(h.removed)}${h.wasted?' · <span class="expired">wasted</span>':''}</div></div></div>`
  ).join('')||'<div class="empty">Nothing finished yet.</div>';
}
function histParams(){
  const q=new URLSearchParams();
  const f=document.getElementById('hist-from').value;
  const t=document.getElementById('hist-to').value;
  const r=document.getElementById('hist-reason').value;
  const w=document.getElementById('hist-wasted').value;
  const so=document.getElementById('hist-sort').value;
  if(f)q.set('from',f); if(t)q.set('to',t);
  if(r)q.set('reason',r); if(w)q.set('wasted',w);
  if(so)q.set('sort',so);
  return q.toString();
}
async function previewHist(){
  const r=await fetch('/api/history?'+histParams());
  const d=await r.json();
  document.getElementById('hist-preview-note').textContent=
    'Preview: '+d.history.length+' row(s) match — export uses exactly these filters.';
  document.getElementById('hist-list').innerHTML=d.history.slice(0,50).map(h=>
    `<div class="item"><div class="grow"><div class="name" style="font-size:15px">${esc(h.name)}</div>
     <div class="meta">${h.qty} ${esc(h.unit)} · ${esc(h.location)} · ${esc(h.added)} → ${esc(h.removed)} · ${esc(h.reason)}${h.wasted?' · <span class="expired">wasted</span>':''}</div></div></div>`
  ).join('')||'<div class="empty">No rows match these filters.</div>';
}
async function downloadFile(url,name){
  try{
    const r=await fetch(url);
    if(!r.ok) throw new Error('download failed');
    const blob=await r.blob();
    const file=new File([blob],name,{type:blob.type||'application/octet-stream'});
    if(navigator.canShare&&navigator.canShare({files:[file]})){
      try{
        await navigator.share({files:[file],title:name});
        return;
      }catch(se){
        if(se&&se.name==='AbortError') return;
      }
    }
    const a=document.createElement('a');
    a.href=URL.createObjectURL(blob); a.download=name;
    document.body.appendChild(a); a.click(); a.remove();
    setTimeout(()=>URL.revokeObjectURL(a.href),4000);
  }catch(e){ if(!e||e.name!=='AbortError') showToast('⚠️ Download failed'); }
}
function exportHist(){ downloadFile('/api/history.xlsx?'+histParams(),'fridge-history.xlsx'); }
function toggleQuick(){
  const b=document.getElementById('quick-box');
  const open=b.style.display==='none';
  b.style.display=open?'':'none';
  document.getElementById('quick-head').setAttribute('aria-expanded',open);
  try{localStorage.setItem('quickOpen',open?'1':'0');}catch(e){}
}
function toggleOcr(){
  const b=document.getElementById('ocr-box');
  const open=b.style.display==='none';
  b.style.display=open?'':'none';
  document.getElementById('ocr-head').setAttribute('aria-expanded',open);
}
function toggleReceipt(){
  const b=document.getElementById('receipt-box');
  const h=document.getElementById('receipt-head');
  if(!b||!h) return;
  const open=b.style.display==='none';
  b.style.display=open?'':'none';
  h.setAttribute('aria-expanded',String(open));
  h.classList.toggle('on',open);
}
async function scanReceipt(input){
  const file=input.files[0]; if(!file) return;
  const st=document.getElementById('receipt-status');
  if(file.type==='text/plain'||file.name.toLowerCase().endsWith('.txt')){
    document.getElementById('receipt-text').value=await file.text();
    input.value='';
    parseReceipt();
    return;
  }
  st.textContent='Reading receipt… (a few seconds on the Pi)';
  try{
    const img=await createImageBitmap(file);
    const scale=Math.min(1.5,2400/Math.max(img.width,img.height));
    const c=document.createElement('canvas');
    c.width=Math.round(img.width*scale); c.height=Math.round(img.height*scale);
    const ctx=c.getContext('2d');ctx.filter='grayscale(1)';ctx.drawImage(img,0,0,c.width,c.height);
    const dataUrl=c.toDataURL('image/jpeg',0.92);
    const r=await fetch('/api/receipt/photo',{method:'POST',
      headers:{'Content-Type':'application/json'},
      body:JSON.stringify({image:dataUrl.split(',')[1]})});
    const d=await r.json();
    if(!r.ok){st.textContent=d.error||'Scan failed.';return;}
    document.getElementById('receipt-text').value=d.text||'';
    receiptItems=d.items||[];
    renderReceiptReview();
    st.textContent=receiptItems.length
      ? 'Found '+receiptItems.length+' item(s). Check names, quantities, then add.'
      : 'No items recognized. Try again closer/flatter, or fix the text below and Parse.';
  }catch(e){st.textContent='Scan failed: '+e.message;}
  input.value='';
}
async function parseReceipt(){
  const text=document.getElementById('receipt-text').value;
  const r=await fetch('/api/receipt/parse',{method:'POST',
    headers:{'Content-Type':'application/json'},body:JSON.stringify({text})});
  const d=await r.json();
  receiptItems=d.items||[];
  renderReceiptReview();
}
function renderReceiptReview(){
  const el=document.getElementById('receipt-review');
  if(!receiptItems.length){el.innerHTML='<div class="empty">No items found in that text.</div>';return;}
  el.innerHTML=receiptItems.map((it,i)=>{
    const isFridge=it.fridge!==false;
    return `
    <div class="item" style="${isFridge?'':'opacity:.62'}">
      <input type="checkbox" id="rc-on-${i}" ${isFridge?'checked':''} style="width:22px;height:22px;flex:0 0 22px">
      <div class="grow">
        <input id="rc-name-${i}" value="${escAttr(it.name)}" style="width:100%;box-sizing:border-box">
        <div class="meta">${isFridge?esc(it.location):'Non-fridge · unchecked'} · expiry +${it.expiry_days}d · $${it.price.toFixed(2)}</div>
      </div>
      <input id="rc-qty-${i}" type="number" step="any" min="0" value="${it.qty}" style="width:70px;flex:0 0 70px">
    </div>`;
  }).join('')+
    `<div class="row" style="margin-top:10px">
       <button onclick="confirmReceipt()">Add selected to inventory</button>
     </div>`;
}
async function confirmReceipt(){
  const chosen=[];
  receiptItems.forEach((it,i)=>{
    if(!document.getElementById('rc-on-'+i).checked) return;
    const d=new Date(); d.setDate(d.getDate()+(it.expiry_days||0));
    const exp=it.expiry_days?localDateStr(d):'';
    const loc=FRIDGE_LOCS.includes(it.location)?it.location:'Fridge';
    chosen.push({name:document.getElementById('rc-name-'+i).value.trim(),
      qty:parseFloat(document.getElementById('rc-qty-'+i).value)||1,
      unit:it.unit,location:loc,expiry:exp,
      original:it.original||it.name});
  });
  if(!chosen.length){alert('Nothing selected.');return;}
  const r=await fetch('/api/receipt/confirm',{method:'POST',
    headers:{'Content-Type':'application/json'},body:JSON.stringify({items:chosen})});
  const d=await r.json();
  alert('Added '+d.count+' item(s)'+(d.skipped?', skipped '+d.skipped:'')+'.');
  document.getElementById('receipt-review').innerHTML='';
  document.getElementById('receipt-text').value='';
  showSub('items');
  load();
}
loadAll();
</script></body></html>"""


LOGIN_PAGE = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>Fridge Tracker — Login</title>
<style>
  :root{--accent:#0b7285}
  body{font-family:-apple-system,system-ui,sans-serif;margin:0;background:#f4f6f8;color:#17212b}
  header{background:var(--accent);color:#fff;padding:16px} header h1{margin:0;font-size:22px}
  main{max-width:420px;margin:40px auto;padding:14px}
  .card{background:#fff;border-radius:14px;padding:18px;box-shadow:0 1px 4px rgba(0,0,0,.08)}
  input,button{font-size:17px;padding:11px;border-radius:10px;border:1px solid #cbd5e1;width:100%;box-sizing:border-box}
  button{background:var(--accent);color:#fff;border:0;font-weight:600;margin-top:10px;cursor:pointer}
  .err{color:#c92a2a;font-weight:600}
</style></head><body>
<header><h1>🧊 Fridge Tracker</h1></header>
<main><div class="card">
__ERROR__
<form method="POST" action="/login">
  <input type="password" name="password" placeholder="Password" autocomplete="current-password" autofocus>
  <button type="submit">Log in</button>
</form>
</div></main></body></html>"""


BG_EXTS = (".jpg", ".png", ".webp")


def _bg_path():
    for ext in BG_EXTS:
        path = os.path.join(HERE, "background" + ext)
        if os.path.exists(path):
            return path
    return None



# ---------- Web Push (VAPID + aes128gcm), needs python3-cryptography ----------
def _b64u(data):
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode()


def _magnet_path(slot):
    for ext in BG_EXTS:
        path = os.path.join(HERE, f"magnet-{slot}{ext}")
        if os.path.exists(path):
            return path
    return None


def _magnet_list():
    out = []
    for i in range(6):
        path = _magnet_path(i)
        if path is not None:
            out.append({"slot": i, "v": int(os.path.getmtime(path))})
    return out


def _door_path():
    for ext in BG_EXTS:
        path = os.path.join(HERE, "door" + ext)
        if os.path.exists(path):
            return path
    return None


def _thumb_path(item_id):
    return os.path.join(HERE, "thumbs", f"item-{item_id}.jpg")


def _remove_thumb(item_id):
    try:
        os.remove(_thumb_path(item_id))
    except OSError:
        pass


def _make_item_thumb(fpath, item_id):
    """Return path to a cached 128px JPEG thumbnail for large item photos, or fpath."""
    thumb = _thumb_path(item_id)
    try:
        src_stat = os.stat(fpath)
    except OSError:
        return fpath
    try:
        if os.stat(thumb).st_mtime_ns >= src_stat.st_mtime_ns:
            return thumb
    except OSError:
        pass
    if src_stat.st_size <= 60000:
        return fpath
    with _thumb_sem:
        try:
            if os.stat(thumb).st_mtime_ns >= src_stat.st_mtime_ns:
                return thumb
        except OSError:
            pass
        tmp = thumb + f".tmp{os.getpid()}-{threading.get_ident()}"
        try:
            from PIL import Image as _Image, ImageOps as _ImageOps
            os.makedirs(os.path.dirname(thumb), exist_ok=True)
            with _Image.open(fpath) as _orig:
                _im = _ImageOps.exif_transpose(_orig)
                if _im.mode in ("RGBA", "LA") or (
                    _im.mode == "P" and "transparency" in _im.info
                ):
                    _rgba = _im.convert("RGBA")
                    _bg = _Image.new("RGB", _rgba.size, (255, 255, 255))
                    _bg.paste(_rgba, mask=_rgba.split()[3])
                    _im = _bg
                elif _im.mode != "RGB":
                    _im = _im.convert("RGB")
                _im.thumbnail((128, 128))
                _im.save(tmp, "JPEG", quality=82)
            os.replace(tmp, thumb)
            return thumb
        except Exception:
            try:
                os.remove(tmp)
            except OSError:
                pass
            return fpath

def _b64u_dec(text):
    return base64.urlsafe_b64decode(text + "=" * (-len(text) % 4))


_vapid_cache = None


def _vapid_keys():
    """Load or create the VAPID keypair. Returns (private_key, public_b64u)."""
    global _vapid_cache
    if _vapid_cache:
        return _vapid_cache
    from cryptography.hazmat.primitives import serialization
    from cryptography.hazmat.primitives.asymmetric import ec
    path = os.path.join(HERE, "vapid_private.pem")
    if os.path.exists(path):
        with open(path, "rb") as f:
            key = serialization.load_pem_private_key(f.read(), password=None)
    else:
        key = ec.generate_private_key(ec.SECP256R1())
        pem = key.private_bytes(serialization.Encoding.PEM,
                                serialization.PrivateFormat.PKCS8,
                                serialization.NoEncryption())
        tmp = path + ".tmp"
        with open(tmp, "wb") as f:
            f.write(pem)
        os.chmod(tmp, 0o600)
        os.replace(tmp, path)
    pub = key.public_key().public_numbers()
    raw = b"\x04" + pub.x.to_bytes(32, "big") + pub.y.to_bytes(32, "big")
    _vapid_cache = (key, _b64u(raw))
    return _vapid_cache


def _send_push(sub, payload):
    """Send one encrypted push. Returns HTTP status; raises on crypto errors."""
    from cryptography.hazmat.primitives import hashes, serialization
    from cryptography.hazmat.primitives.asymmetric import ec
    from cryptography.hazmat.primitives.asymmetric.utils import decode_dss_signature
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    from cryptography.hazmat.primitives.kdf.hkdf import HKDF
    from urllib.parse import urlparse as _up

    endpoint = sub["endpoint"]
    ua_public = _b64u_dec(sub["p256dh"])
    auth_secret = _b64u_dec(sub["auth"])

    eph = ec.generate_private_key(ec.SECP256R1())
    ua_key = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256R1(), ua_public)
    shared = eph.exchange(ec.ECDH(), ua_key)
    eph_pub = eph.public_key().public_numbers()
    eph_raw = b"\x04" + eph_pub.x.to_bytes(32, "big") + eph_pub.y.to_bytes(32, "big")

    key_info = b"WebPush: info\x00" + ua_public + eph_raw
    ikm = HKDF(hashes.SHA256(), 32, auth_secret, key_info).derive(shared)
    salt = os.urandom(16)
    cek = HKDF(hashes.SHA256(), 16, salt, b"Content-Encoding: aes128gcm\x00").derive(ikm)
    nonce = HKDF(hashes.SHA256(), 12, salt, b"Content-Encoding: nonce\x00").derive(ikm)
    ciphertext = AESGCM(cek).encrypt(nonce, payload + b"\x02", None)
    body = salt + struct.pack("!I", 4096) + bytes([len(eph_raw)]) + eph_raw + ciphertext

    vapid_key, vapid_pub = _vapid_keys()
    origin = "{0.scheme}://{0.netloc}".format(_up(endpoint))
    header = _b64u(json.dumps({"typ": "JWT", "alg": "ES256"}).encode())
    claims = _b64u(json.dumps({"aud": origin, "exp": int(time.time()) + 12 * 3600,
                                "sub": "mailto:fridge@example.com"}).encode())
    signing_input = f"{header}.{claims}".encode()
    der = vapid_key.sign(signing_input, ec.ECDSA(hashes.SHA256()))
    r, s_ = decode_dss_signature(der)
    jwt = signing_input.decode() + "." + _b64u(r.to_bytes(32, "big") + s_.to_bytes(32, "big"))

    req = urllib.request.Request(endpoint, data=body, method="POST", headers={
        "Content-Encoding": "aes128gcm",
        "Content-Type": "application/octet-stream",
        "TTL": "86400",
        "Authorization": f"vapid t={jwt}, k={vapid_pub}",
    })
    host = (urlparse(endpoint).hostname or "").lower()
    if not (host.endswith((".push.apple.com", ".googleapis.com",
                            ".push.services.mozilla.com", ".notify.windows.com"))
            or host in ("web.push.apple.com", "fcm.googleapis.com")):
        raise ValueError("unapproved push endpoint")
    import ipaddress, socket
    for info in socket.getaddrinfo(host, 443, type=socket.SOCK_STREAM):
        if not ipaddress.ip_address(info[4][0].split("%")[0]).is_global:
            raise ValueError("push endpoint resolves to non-public address")
    class _NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, headers, newurl):
            return None
    try:
        with urllib.request.build_opener(_NoRedirect).open(req, timeout=15) as resp:
            return resp.status
    except urllib.error.HTTPError as e:
        return e.code


def _notify_expiring(force=False):
    """Push a summary of items expiring within 2 days. Returns count sent."""
    today = _today()
    with db() as conn:
        rows = conn.execute(
            "SELECT name, qty, unit, expiry FROM items WHERE expiry != '' "
            "AND expiry <= ? ORDER BY expiry",
            ((_today() + timedelta(days=2)).isoformat(),)).fetchall()
        subs = [dict(r) for r in conn.execute("SELECT * FROM push_subs")]
        last = conn.execute(
            "SELECT value FROM settings WHERE key='last_notify_date'").fetchone()
    if not subs:
        return 0
    if not force and last and last[0] == today.isoformat():
        return 0
    if rows:
        lines = []
        for r in rows[:5]:
            when = "expired" if r["expiry"] < today.isoformat() else \
                "today" if r["expiry"] == today.isoformat() else r["expiry"][5:]
            lines.append(f"{r['name']} ({when})")
        body_text = ", ".join(lines)
        if len(rows) > 5:
            body_text += f" +{len(rows) - 5} more"
        title = f"🧊 {len(rows)} item(s) expiring soon"
    elif force:
        title, body_text = "🧊 Fridge Tracker", "Test notification — push works!"
    else:
        return 0
    payload = json.dumps({"title": title, "body": body_text, "url": "/"}).encode()
    sent = 0
    for sub in subs:
        try:
            status = _send_push(sub, payload)
        except Exception:
            continue
        if status in (200, 201, 202):
            sent += 1
        elif status in (404, 410):
            with db() as conn:
                conn.execute("DELETE FROM push_subs WHERE endpoint=?", (sub["endpoint"],))
                conn.commit()
    if sent and not force:
        with db() as conn:
            conn.execute("INSERT INTO settings (key, value) VALUES ('last_notify_date', ?) "
                         "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
                         (today.isoformat(),))
            conn.commit()
    return sent


BACKUP_DIR = os.path.join(HERE, "backups")
BACKUP_KEEP = 14


def _last_backup_date():
    """Return latest YYYY-MM-DD backup filename date in BACKUP_DIR, or ''."""
    try:
        dates = [f[7:-3] for f in os.listdir(BACKUP_DIR)
                 if f.startswith("fridge-") and f.endswith(".db")
                 and _valid_date(f[7:-3])]
        return max(dates) if dates else ""
    except OSError:
        return ""


def _auto_backup():
    """Daily snapshot of fridge.db into backups/, keep last 14."""
    today = _today().isoformat()
    os.makedirs(BACKUP_DIR, mode=0o700, exist_ok=True)
    dest = os.path.join(BACKUP_DIR, f"fridge-{today}.db")
    if os.path.exists(dest):
        return
    tmp = dest + f".tmp{os.getpid()}"
    src = sqlite3.connect(DB)
    try:
        dst = sqlite3.connect(tmp)
        try:
            src.backup(dst)
            ok = dst.execute("PRAGMA integrity_check").fetchone()[0]
        finally:
            dst.close()
    finally:
        src.close()
    if ok != "ok":
        os.remove(tmp)
        raise RuntimeError(f"backup integrity check failed: {ok}")
    os.chmod(tmp, 0o600)
    os.replace(tmp, dest)
    files = sorted(f for f in os.listdir(BACKUP_DIR)
                   if f.startswith("fridge-") and f.endswith(".db"))
    for old in files[:-BACKUP_KEEP]:
        try:
            os.remove(os.path.join(BACKUP_DIR, old))
        except OSError:
            pass
    with db() as conn:
        conn.execute("INSERT INTO settings (key, value) VALUES ('last_backup', ?) "
                     "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (today,))
        conn.commit()


def _notify_loop():
    while True:
        try:
            if _now().hour >= 8:
                _notify_expiring()
            _auto_backup()
        except Exception as e:
            print(f"background loop error: {type(e).__name__}: {e}", flush=True)
        time.sleep(3600)


_icon_cache = {}


def _icon_png(size):
    if size in _icon_cache:
        return _icon_cache[size]
    data = _icon_png_uncached(size)
    _icon_cache[size] = data
    return data


def _icon_png_uncached(size):
    """Simple generated app icon: teal rounded square, white fridge."""
    def px(x, y):
        m = size * 0.06
        if x < m or y < m or x > size - m or y > size - m:
            return (11, 114, 133)
        fx0, fx1 = size * 0.30, size * 0.70
        fy0, fy1 = size * 0.16, size * 0.84
        if fx0 <= x <= fx1 and fy0 <= y <= fy1:
            if abs(y - size * 0.42) < size * 0.012:
                return (11, 114, 133)
            if size * 0.60 <= x <= size * 0.64 and \
                    (size * 0.24 <= y <= size * 0.36 or size * 0.48 <= y <= size * 0.60):
                return (11, 114, 133)
            return (255, 255, 255)
        return (11, 114, 133)
    raw = b""
    for y in range(size):
        raw += b"\x00" + b"".join(bytes(px(x, y)) for x in range(size))
    def chunk(tag, data):
        c = struct.pack("!I", len(data)) + tag + data
        return c + struct.pack("!I", zlib.crc32(tag + data) & 0xffffffff)
    ihdr = struct.pack("!IIBBBBB", size, size, 8, 2, 0, 0, 0)
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", ihdr)
            + chunk(b"IDAT", zlib.compress(raw, 6)) + chunk(b"IEND", b""))



MANIFEST = json.dumps({
    "name": "Fridge Tracker", "short_name": "Fridge",
    "start_url": "/", "scope": "/", "display": "standalone",
    "background_color": "#1e293b", "theme_color": "#0b7285",
    "icons": [{"src": "/icon-192.png", "sizes": "192x192", "type": "image/png"},
              {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png"}],
}).encode()

_PAGE_HASH = None
def _page_hash():
    global _PAGE_HASH
    if _PAGE_HASH is None:
        import hashlib
        _PAGE_HASH = hashlib.sha256(PAGE.encode()).hexdigest()[:12]
    return _PAGE_HASH


SERVICE_WORKER = b"""
self.addEventListener('install', e => self.skipWaiting());
self.addEventListener('activate', e => e.waitUntil(caches.keys().then(ks=>Promise.all(ks.filter(k=>k!=='fridge-__VERSION__').map(k=>caches.delete(k)))).then(()=>clients.claim())));
self.addEventListener('fetch', e => {
  if (e.request.method !== 'GET') return;
  const path = new URL(e.request.url).pathname;
  const isMedia = path.startsWith('/item-photo/') || path.startsWith('/magnet/') || path === '/background' || path.startsWith('/icon-');
  if (isMedia) {
    e.respondWith(caches.open('fridge-__VERSION__').then(c => c.match(e.request).then(hit => {
      if (hit) return hit;
      return fetch(e.request).then(r => {
        if (r.ok) c.put(e.request, r.clone());
        return r;
      });
    })));
    return;
  }
  e.respondWith(fetch(e.request,{cache:'no-store'}).then(r => {
    if (r.ok && (path === '/' || path === '/api/bootstrap')) {
      const copy = r.clone();
      caches.open('fridge-__VERSION__').then(c => c.put(e.request, copy));
    }
    return r;
  }).catch(() => caches.match(e.request)));
});
self.addEventListener('push', e => {
  let d = {title: 'Fridge Tracker', body: 'Items expiring soon', url: '/'};
  try { d = Object.assign(d, e.data.json()); } catch (_) {}
  e.waitUntil(self.registration.showNotification(d.title, {
    body: d.body, icon: '/icon-192.png', badge: '/icon-192.png',
    data: {url: d.url || '/'}
  }));
});
self.addEventListener('notificationclick', e => {
  e.notification.close();
  e.waitUntil(clients.openWindow(e.notification.data.url || '/'));
});
"""



# ---------- Receipt text parser ----------
_DEPARTMENTS = {
    "BAKERY": ("Fridge", 4, False), "HOT DELI": ("Fridge", 2, True), "DELI": ("Fridge", 3, True),
    "PRODUCE": ("Crisper", 7, True), "MEAT": ("Fridge", 3, True), "SEAFOOD": ("Fridge", 2, True),
    "DAIRY": ("Fridge", 10, True), "FROZEN": ("Freezer", 90, True), "GROCERY": ("Fridge", 30, False),
    "GROCERY TAXABLE": ("Fridge", 30, False), "BEVERAGE": ("Door", 14, True),
    "SNACKS": ("Fridge", 30, False), "HOUSEHOLD": ("Fridge", 0, False),
}
_SKIP_WORDS = ("COUPON", "SUBTOTAL", "TOTAL", "TAX", "CHANGE", "CASH", "VISA",
               "MASTERCARD", "AMEX", "DEBIT", "CREDIT", "BALANCE", "SAVINGS",
               "DISCOUNT", "PAPER SHOPPING BAG", "SHOPPING BAG", "ITEM COUNT",
               "THANK YOU", "RECEIPT", "STORE #", "CASHIER")



_KNOWN_FOODS = ["cashews", "cashew", 
    "chicken breast", "ground beef", "ground pork", "coconut", "tofu",
    "eggs", "egg", "milk", "cheese", "yogurt", "butter", "rice", "bread",
    "dumplings", "noodles", "salmon", "shrimp", "pork", "beef", "chicken",
    "spinach", "lettuce", "tomato", "potato", "onion", "garlic", "carrot",
    "avocado", "banana", "apple", "orange", "lemon", "mushroom", "soy milk",
    "salted soy bean milk", "bean milk", "jalapeno hot dog bread",
    "hot dog bread", "cheese bar",
]
_FILLER = {"fresh", "organic", "premium", "select", "value", "pack", "family",
           "size", "ez", "easy", "peel", "skinless", "boneless", "frozen"}


def _clean_receipt_name(name):
    """Trim OCR receipt names toward the food itself, no AI needed."""
    name = re.sub(r"\[.*$", "", name)
    name = re.split(r"\bw/o\b|\bwithout\b", name, flags=re.IGNORECASE)[0]
    name = re.sub(r"[^\w /&'-]", " ", name, flags=re.UNICODE)
    words = [w for w in name.split() if len(w) > 1 or w.isdigit()]
    lowered = " ".join(words).lower()
    for food in sorted(_KNOWN_FOODS, key=len, reverse=True):
        if food in lowered:
            prefix = "Fresh " if lowered.startswith("fresh") and \
                not food.startswith("fresh") else ""
            return prefix + food.title()
    kept = [w for w in words if w.lower() not in _FILLER]
    cleaned = " ".join(kept or words).title()
    return cleaned.replace("Bf ", "BF ")


def parse_receipt(text):
    """Parse receipt text (pasted or OCR) into candidate items.

    Tolerant of OCR noise: junk prefixes, trailing symbols after prices,
    department lines with stray words, quantity lines with leading noise.
    """
    lines = [ln.strip() for ln in (text or "").splitlines() if ln.strip()]
    items = []
    location, expiry_days, is_fridge = "Fridge", 7, True
    i = 0
    while i < len(lines):
        line = re.sub(r"^[^A-Za-z0-9]+", "", lines[i]).strip()
        upper = line.upper()
        dept = next((d for d in _DEPARTMENTS
                     if upper.startswith(d) and not re.search(r"\d+\.\d{2}", line)), None)
        if dept:
            location, expiry_days, is_fridge = _DEPARTMENTS[dept]
            i += 1
            continue
        if any(w in upper for w in _SKIP_WORDS):
            i += 1
            continue
        m = re.search(r"^(.+?)\s+\$?(-?\d+[.,]\d{2})", line)
        if not m:
            i += 1
            continue
        name, price = m.group(1).strip(" -—–_"), float(m.group(2).replace(",", "."))
        if price <= 0 or len(name) < 2 or not re.search(r"[A-Za-z]{2}", name):
            i += 1
            continue
        qty, unit = 1.0, ""
        if i + 1 < len(lines):
            qm = re.search(r"(\d+(?:\.\d+)?)\s*@\s*\$?\d+\.\d{2}\s*(each|ea|lb|oz)?",
                           lines[i + 1], re.IGNORECASE)
            wm = re.search(r"(\d+(?:\.\d+)?)\s*(lb|oz|kg|g)\s*@",
                           lines[i + 1], re.IGNORECASE)
            if qm and not re.search(r"[A-Za-z]{3,}.*\d+\.\d{2}", lines[i + 1]):
                qty = float(qm.group(1))
                unit = (qm.group(2) or "").lower()
                if unit in ("each", "ea"):
                    unit = "Pcs"
                i += 1
            elif wm:
                qty, unit = float(wm.group(1)), wm.group(2).lower()
                i += 1
        name = _clean_receipt_name(name)
        items.append({"name": name, "qty": qty, "unit": unit,
                      "location": location, "expiry_days": expiry_days,
                      "expiry": (_today() + timedelta(days=expiry_days)).isoformat()
                      if expiry_days else "",
                      "price": price, "fridge": is_fridge})
        i += 1
    return items[:100]

def parse_item_label(text):
    """Guess name/qty/unit/expiry from OCR of a product label."""
    lines = [ln.strip() for ln in (text or "").splitlines() if ln.strip()]
    qty, unit, expiry = None, "", ""
    m = re.search(r"(\d+(?:\.\d+)?)\s*(ct|count|pack|pcs|pieces)\b", text, re.I)
    if m:
        qty, unit = float(m.group(1)), "Pcs"
    else:
        m = re.search(r"(\d+(?:\.\d+)?)\s*(lb|oz|kg|g|ml|l|gallon)\b", text, re.I)
        if m:
            qty = float(m.group(1))
            unit = {"l": "L"}.get(m.group(2).lower(), m.group(2).lower())
    m = re.search(r"(?:best by|use by|exp(?:ires)?|sell by)[:\s]*"
                  r"(\d{1,2})[/-](\d{1,2})[/-](\d{2,4})", text, re.I)
    if m:
        mo, dy, yr = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if yr < 100:
            yr += 2000
        try:
            expiry = date(yr, mo, dy).isoformat()
        except ValueError:
            expiry = ""
    candidates = []
    for ln in lines:
        clean = re.sub(r"[^A-Za-z0-9 /&'-]", " ", ln).strip()
        letters = sum(c.isalpha() for c in clean)
        if letters >= 4 and not re.search(
                r"nutrition|ingredients|keep refrigerated|net wt|best by|use by|"
                r"distributed|www\.|barcode|calories", clean, re.I):
            candidates.append(clean)
    name = ""
    for cand in candidates:
        cleaned = _clean_receipt_name(cand)
        if cleaned and cleaned.lower() in " ".join(_KNOWN_FOODS):
            name = cleaned
            break
    if not name and candidates:
        name = _clean_receipt_name(max(candidates, key=len))
    return {"name": name, "qty": qty, "unit": unit, "expiry": expiry,
            "text": text}



TIMEZONES = ("America/Los_Angeles", "America/Denver", "America/Chicago",
             "America/New_York", "Asia/Ho_Chi_Minh", "UTC")


_tz_cache = None


def _tz_name():
    global _tz_cache
    if _tz_cache:
        return _tz_cache
    try:
        with db() as conn:
            row = conn.execute(
                "SELECT value FROM settings WHERE key='timezone'").fetchone()
        if row and row[0] in TIMEZONES:
            _tz_cache = row[0]
            return _tz_cache
    except Exception:
        pass
    return "America/Los_Angeles"


def _now():
    try:
        return datetime.now(ZoneInfo(_tz_name()))
    except Exception:
        return datetime.now()


def _today():
    return _now().date()


GEMINI_KEY_FILE = os.path.join(HERE, "gemini_key.txt")
GEMINI_MODEL = os.environ.get("GEMINI_MODEL", "gemini-3.5-flash-lite")


def _gemini_key():
    key = os.environ.get("GEMINI_API_KEY", "").strip()
    if key:
        return key
    try:
        with open(GEMINI_KEY_FILE) as f:
            return f.read().strip()
    except OSError:
        return ""


def _gemini_json(img, prompt):
    """Send image+prompt to Gemini, return parsed JSON dict or None.
    Any failure returns None so callers fall back to local OCR."""
    key = _gemini_key()
    if not key:
        return None
    mime = "image/png" if img.startswith(b"\x89PNG") else "image/jpeg"
    payload = json.dumps({
        "contents": [{"parts": [
            {"text": prompt},
            {"inline_data": {"mime_type": mime,
                             "data": base64.b64encode(img).decode()}},
        ]}],
        "generationConfig": {"responseMimeType": "application/json",
                             "temperature": 0},
    }).encode()
    req = urllib.request.Request(
        "https://generativelanguage.googleapis.com/v1beta/models/"
        f"{GEMINI_MODEL}:generateContent",
        data=payload,
        headers={"Content-Type": "application/json", "x-goog-api-key": key})
    try:
        with _ai_sem, urllib.request.urlopen(req, timeout=30) as resp:
            data = json.loads(resp.read(1_000_000))
        text = data["candidates"][0]["content"]["parts"][0]["text"]
        out = json.loads(text)
        return out if isinstance(out, dict) else None
    except Exception:
        return None


GEMINI_IMAGE_MODEL = os.environ.get("GEMINI_IMAGE_MODEL", "gemini-2.5-flash-image")
ICON_DIR = os.path.join(HERE, "icons")
_icon_lock = threading.Lock()
_icon_generating = set()


def _icon_cache_path(name):
    key = hashlib.sha1(" ".join(str(name).lower().split()).encode()).hexdigest()
    return os.path.join(ICON_DIR, key + ".jpg")


def _norm_name(name):
    return " ".join(str(name).lower().split())


def _canonical_for(name):
    """Canonical item identity: cached map first, then one AI call per
    unique name, normalized name as fallback. Never raises."""
    norm = _norm_name(name)
    try:
        with db() as conn:
            row = conn.execute(
                "SELECT canonical FROM canonical_map WHERE name_norm=?",
                (norm,)).fetchone()
        if row:
            return row[0]
    except Exception:
        return norm
    canonical = None
    key = _gemini_key()
    if key:
        prompt = (
            "Map this grocery/household item name to a short canonical "
            "identity: lowercase English, singular, no brand, no size, "
            "no packaging, no percentages. Examples: 'Thit bo xay 80/20' "
            "-> 'ground beef'; 'Kirkland Egg Whites 16oz' -> 'egg whites'; "
            "'Fresh Coconut w/o Skin' -> 'coconut'; 'Sua tuoi TH true milk' "
            "-> 'milk'. Reply JSON {\"canonical\": \"...\"} only. Name: "
            + str(name)[:100])
        payload = json.dumps({
            "contents": [{"parts": [{"text": prompt}]}],
            "generationConfig": {"responseMimeType": "application/json",
                                 "temperature": 0},
        }).encode()
        req = urllib.request.Request(
            "https://generativelanguage.googleapis.com/v1beta/models/"
            f"{GEMINI_MODEL}:generateContent",
            data=payload,
            headers={"Content-Type": "application/json",
                     "x-goog-api-key": key})
        try:
            with _ai_sem, urllib.request.urlopen(req, timeout=20) as resp:
                data = json.loads(resp.read(200_000))
            text = data["candidates"][0]["content"]["parts"][0]["text"]
            got = str(json.loads(text).get("canonical", "")).strip().lower()
            got = " ".join(got.split())[:60]
            if got and all(c.isalnum() or c in " -&" for c in got):
                canonical = got
        except Exception:
            pass
    if canonical:
        try:
            with db() as conn:
                conn.execute(
                    "INSERT OR REPLACE INTO canonical_map (name_norm, canonical) "
                    "VALUES (?,?)", (norm, canonical))
                conn.commit()
        except Exception:
            pass
        return canonical
    return norm  # failure: do not cache, retry next time


def _generate_icon(name):
    """Generate one icon image for a name via Gemini; cache forever.
    Returns cache path or None. Called at most once per unique name."""
    path = _icon_cache_path(name)
    if os.path.exists(path):
        return path
    key = _gemini_key()
    if not key:
        return None
    prompt = ("A single flat emoji-style icon of " + str(name)[:80] +
              ", centered, plain white background, no text, no words, "
              "simple bold shapes, grocery item illustration")
    payload = json.dumps({
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"responseModalities": ["IMAGE"]},
    }).encode()
    req = urllib.request.Request(
        "https://generativelanguage.googleapis.com/v1beta/models/"
        f"{GEMINI_IMAGE_MODEL}:generateContent",
        data=payload,
        headers={"Content-Type": "application/json", "x-goog-api-key": key})
    try:
        with _ai_sem, urllib.request.urlopen(req, timeout=60) as resp:
            data = json.loads(resp.read(4_000_000))
        for part in data["candidates"][0]["content"]["parts"]:
            inline = part.get("inlineData") or part.get("inline_data")
            if inline and inline.get("data"):
                img = base64.b64decode(inline["data"])
                if len(img) > 2_000_000 or not _image_ok(img):
                    return None
                try:
                    from PIL import Image as _PILImage
                    _im = _PILImage.open(io.BytesIO(img)).convert("RGB")
                    _im.thumbnail((128, 128))
                    _buf = io.BytesIO()
                    _im.save(_buf, "JPEG", quality=82)
                    img = _buf.getvalue()
                except Exception:
                    pass  # no PIL: keep original bytes
                os.makedirs(ICON_DIR, exist_ok=True)
                tmp = path + f".tmp{os.getpid()}-{threading.get_ident()}"
                with open(tmp, "wb") as f:
                    f.write(img)
                os.replace(tmp, path)
                return path
    except Exception:
        return None
    return None


import queue as _queue
_icon_queue = _queue.Queue(maxsize=200)
_icon_worker_started = False
_icon_daily = {"day": "", "count": 0}
ICON_DAILY_CAP = int(os.environ.get("FRIDGE_ICON_DAILY_CAP", "30"))


def _icon_work(item_id, name, force=False):
    try:
        canonical = _canonical_for(name)
        with db() as conn:
            exists = conn.execute("SELECT photo FROM items WHERE id=?",
                                  (item_id,)).fetchone()
            if not exists:
                return False
            conn.execute("UPDATE items SET canonical=? WHERE id=?",
                         (canonical, item_id))
            conn.commit()
            has_photo = exists[0]
        if has_photo and not force:
            return False
        # daily cap on paid generations (cache hits are free)
        if not os.path.exists(_icon_cache_path(canonical)):
            today = _today().isoformat()
            with _icon_lock:
                if _icon_daily["day"] != today:
                    _icon_daily.update(day=today, count=0)
                if _icon_daily["count"] >= ICON_DAILY_CAP:
                    return False
                _icon_daily["count"] += 1
        cached = _generate_icon(canonical)
        if not cached:
            return False
        dest = os.path.join(HERE, f"item-{item_id}.jpg")
        if os.path.exists(dest) and not force:
            return False
        tmp = dest + f".tmp{threading.get_ident()}"
        with open(cached, "rb") as fsrc, open(tmp, "wb") as fdst:
            fdst.write(fsrc.read())
        with db() as conn:
            row = conn.execute("SELECT photo FROM items WHERE id=?",
                               (item_id,)).fetchone()
            if not row or (row[0] and not force):
                os.remove(tmp)
                return False
            os.replace(tmp, dest)
            _remove_thumb(item_id)
            conn.execute("UPDATE items SET photo=? WHERE id=?",
                         (int(time.time()), item_id))
            conn.commit()
        return True
    except Exception:
        return False


def _icon_worker():
    while True:
        item_id, name = _icon_queue.get()
        try:
            # automatic path: canonical grouping only, no paid icon generation
            canonical = _canonical_for(name)
            with db() as conn:
                conn.execute("UPDATE items SET canonical=? WHERE id=?",
                             (canonical, item_id))
                conn.commit()
        except Exception:
            pass
        finally:
            _icon_queue.task_done()


def _maybe_ai_icon(item_id, name):
    global _icon_worker_started
    with _icon_lock:
        if not _icon_worker_started:
            _icon_worker_started = True
            threading.Thread(target=_icon_worker, daemon=True).start()
    try:
        _icon_queue.put_nowait((item_id, name))
    except _queue.Full:
        pass


RECEIPT_AI_PROMPT = (
    "This is a grocery receipt photo. Extract only refrigerated or frozen food items "
    "(skip dry pantry goods, household/non-food items, bags, coupons, subtotal, tax, total, payment lines). Reply with "
    'JSON only: {"items":[{"name":"clean short name","qty":1,"unit":"Pcs",'
    '"location":"Freezer, Fridge, Crisper, or Door","expiry_days":7,"price":0.0}]}. '
    "unit one of Pcs,lb,oz,kg,g,ml,L,gallon,pack,bag,box,bottle,can,jar,"
    "carton,tray,tub,loaf,bunch,dozen. expiry_days is your estimate of "
    "typical shelf life. If no items, return {\"items\":[]}.")

ITEM_AI_PROMPT = (
    "This is a grocery product photo or label. Identify the product. Reply "
    'with JSON only: {"name":"clean short name","qty":1,"unit":"Pcs",'
    '"expiry":"YYYY-MM-DD or empty if no best-by date visible; if the year is ambiguous or would be in the past, use the next future year"}. unit one '
    "of Pcs,lb,oz,kg,g,ml,L,gallon,pack,bag,box,bottle,can,jar,carton,"
    "tray,tub,loaf,bunch,dozen.")


def _ai_receipt_candidates(img):
    out = _gemini_json(img, RECEIPT_AI_PROMPT)
    if not out or not isinstance(out.get("items"), list):
        return None
    cands = []
    for it in out["items"][:100]:
        if not isinstance(it, dict) or not str(it.get("name") or "").strip():
            continue
        try:
            qty = float(it.get("qty") or 1)
        except (TypeError, ValueError):
            qty = 1.0
        if not math.isfinite(qty) or qty <= 0 or qty > 100000:
            qty = 1.0
        try:
            days = int(it.get("expiry_days") or 0)
        except (TypeError, ValueError):
            days = 0
        days = max(0, min(days, 3650))
        loc = it.get("location") if it.get("location") in LOCATIONS else "Fridge"
        try:
            price = float(it.get("price") or 0)
        except (TypeError, ValueError):
            price = 0.0
        cands.append({
            "name": str(it["name"]).strip()[:100], "qty": qty,
            "unit": str(it.get("unit") or "")[:20], "location": loc,
            "expiry": (_today() + timedelta(days=days)).isoformat() if days else "",
            "expiry_days": days,
            "price": price if math.isfinite(price) else 0.0,
            "fridge": True,
        })
    return cands or None



SECTION_KEYWORDS = [
    ("Produce", "spinach lettuce tomato potato onion garlic carrot avocado banana apple orange lemon mushroom coconut cucumber pepper herb cilantro pineapple eggplant"),
    ("Meat", "chicken beef pork bacon sausage ham turkey lamb ground steak hamburger meatball"),
    ("Seafood", "fish salmon shrimp crab squid tuna catfish"),
    ("Frozen", "frozen dumpling ice"),
    ("Dairy & Eggs", "milk cheese yogurt butter buttermilk egg eggs cream tofu"),
    ("Bakery", "bread loaf bun cake cornbread bagel muffin graham cracker"),
    ("Pantry", "rice noodle pasta flour sugar salt sauce oil can jar cereal coffee tea cashew almond peanut walnut"),
]


def _section(name):
    low = name.lower()
    for section, words in SECTION_KEYWORDS:
        if re.search(r"\b(?:" + "|".join(words.split()) + r")(?:es|s)?\b", low):
            return section
    return "Other"


def _check_staples():
    """Auto-add staples at/below minimum to shopping list."""
    with db() as conn:
        conn.execute("BEGIN IMMEDIATE")
        by_name, by_canon = {}, {}
        for r in conn.execute(
                "SELECT name, canonical, COALESCE(SUM(qty),0) FROM items "
                "GROUP BY name COLLATE NOCASE, canonical"):
            by_name[r[0].lower()] = by_name.get(r[0].lower(), 0) + r[2]
            if r[1]:
                by_canon[r[1]] = by_canon.get(r[1], 0) + r[2]
        in_list = {r[0].lower() for r in conn.execute("SELECT name FROM shopping")}
        for st in conn.execute("SELECT * FROM staples").fetchall():
            _canon = conn.execute(
                "SELECT canonical FROM canonical_map WHERE name_norm=?",
                (_norm_name(st["name"]),)).fetchone()
            _total = by_canon.get(_canon[0], 0) if _canon else by_name.get(st["name"].lower(), 0)
            if _total <= st["min_qty"]:
                if st["name"].lower() not in in_list:
                    conn.execute(
                        "INSERT INTO shopping (name, qty, unit, added) VALUES (?,?,?,?)",
                        (st["name"], 1, st["unit"], _today().isoformat()))
        conn.commit()


def _gemini_text(prompt):
    key = _gemini_key()
    if not key:
        return None
    payload = json.dumps({
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"responseMimeType": "application/json", "temperature": 0.7},
    }).encode()
    req = urllib.request.Request(
        "https://generativelanguage.googleapis.com/v1beta/models/"
        f"{GEMINI_MODEL}:generateContent", data=payload,
        headers={"Content-Type": "application/json", "x-goog-api-key": key})
    try:
        with _ai_sem, urllib.request.urlopen(req, timeout=30) as resp:
            data = json.loads(resp.read(1_000_000))
        out = json.loads(data["candidates"][0]["content"]["parts"][0]["text"])
        return out if isinstance(out, dict) else None
    except Exception:
        return None


_gzip_cache = {}


def _gzip_cached(body):
    key = hash(body)
    hit = _gzip_cache.get(key)
    if hit is None:
        if len(_gzip_cache) > 8:
            _gzip_cache.clear()
        hit = gzip.compress(body, 6)
        _gzip_cache[key] = hit
    return hit


def _run_ocr(cmd, data, timeout):
    with _ocr_sem:
        return subprocess.run(cmd, input=data, capture_output=True, timeout=timeout)


def _image_ok(data, max_pixels=25_000_000):
    """Reject decompression bombs: parse JPEG/PNG/WebP dimensions."""
    try:
        if data[:8] == b"\x89PNG\r\n\x1a\n" and len(data) >= 24:
            w = int.from_bytes(data[16:20], "big")
            h = int.from_bytes(data[20:24], "big")
            return 0 < w <= 8000 and 0 < h <= 8000 and w * h <= max_pixels
        if data[:3] == b"\xff\xd8\xff":
            i = 2
            while i + 9 < len(data):
                if data[i] != 0xFF:
                    return False
                marker = data[i + 1]
                if marker in (0xC0, 0xC1, 0xC2):
                    h = int.from_bytes(data[i + 5:i + 7], "big")
                    w = int.from_bytes(data[i + 7:i + 9], "big")
                    return 0 < w <= 8000 and 0 < h <= 8000 and w * h <= max_pixels
                seg = int.from_bytes(data[i + 2:i + 4], "big")
                if seg < 2:
                    return False
                i += 2 + seg
            return False
        if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
            if data[12:16] == b"VP8X" and len(data) >= 30:
                w = int.from_bytes(data[24:27], "little") + 1
                h = int.from_bytes(data[27:30], "little") + 1
                return 0 < w <= 8000 and 0 < h <= 8000 and w * h <= max_pixels
            return len(data) <= 4 * 1024 * 1024
    except Exception:
        return False
    return False


class BoundedHTTPServer(ThreadingHTTPServer):
    daemon_threads = True
    _sem = threading.BoundedSemaphore(16)

    def process_request(self, request, client_address):
        if not self._sem.acquire(timeout=5):
            try:
                request.close()
            except OSError:
                pass
            return
        super().process_request(request, client_address)

    def process_request_thread(self, request, client_address):
        try:
            super().process_request_thread(request, client_address)
        finally:
            self._sem.release()


def _valid_date(s):
    if not isinstance(s, str) or len(s) != 10:
        return False
    try:
        datetime.strptime(s, "%Y-%m-%d")
        return True
    except ValueError:
        return False


def _history_rows(qs):
    """Filtered/sorted history rows from query params (validated)."""
    def one(k):
        v = qs.get(k, [""])[0]
        return v if isinstance(v, str) else ""
    frm, to = one("from"), one("to")
    reason, wasted = one("reason"), one("wasted")
    sort = one("sort")
    where, args = [], []
    if _valid_date(frm):
        where.append("removed>=?"); args.append(frm)
    if _valid_date(to):
        where.append("removed<=?"); args.append(to)
    if reason in ("used_up", "zero", "manual", "expired"):
        where.append("reason=?"); args.append(reason)
    if wasted in ("0", "1"):
        where.append("wasted=?"); args.append(int(wasted))
    order = {"removed_desc": "removed DESC, id DESC",
             "removed_asc": "removed ASC, id ASC",
             "name": "name COLLATE NOCASE ASC, removed DESC",
             "canonical": "canonical ASC, removed DESC",
             "qty_desc": "qty DESC, removed DESC"}.get(sort, "removed DESC, id DESC")
    sql = "SELECT * FROM history"
    if where:
        sql += " WHERE " + " AND ".join(where)
    sql += " ORDER BY " + order + " LIMIT 5000"
    with db() as conn:
        return [dict(r) for r in conn.execute(sql, args)]


_EXCEL_EPOCH = date(1899, 12, 30)
_EXCEL_MIN_DATE = date(1900, 3, 1)


def _excel_date_serial(val):
    """Convert YYYY-MM-DD string to Excel 1900-system serial number, or None."""
    if not isinstance(val, str):
        return None
    s = val.strip()
    if len(s) != 10:
        return None
    try:
        d = date.fromisoformat(s)
    except ValueError:
        return None
    if d < _EXCEL_MIN_DATE:
        return None
    return (d - _EXCEL_EPOCH).days


def _canonical_map_readonly():
    """Read-only snapshot of canonical_map for export fallback. Never mutates DB."""
    try:
        with db() as conn:
            return {r["name_norm"]: r["canonical"] for r in conn.execute(
                "SELECT name_norm, canonical FROM canonical_map")}
    except Exception:
        return {}


def _xlsx_bytes(rows):
    """Minimal real .xlsx (zip of XML), stdlib only."""
    import zipfile
    from xml.sax.saxutils import escape as xesc
    cols = ["name", "canonical", "qty", "unit", "location", "expiry",
            "added", "removed", "reason", "wasted"]
    date_cols = {"expiry", "added", "removed"}
    cmap = None
    if any(not str(r.get("canonical") or "").strip() for r in rows):
        cmap = _canonical_map_readonly()

    def colname(i):
        n = ""
        i += 1
        while i:
            i, r = divmod(i - 1, 26)
            n = chr(65 + r) + n
        return n

    def str_cell(ref, val, style=0):
        text = re.sub(r"[\x00-\x08\x0B\x0C\x0E-\x1F]", "", str(val))
        if style == 0 and text.lstrip(" \t\r\n").startswith(("=", "+", "-", "@")):
            text = "'" + text
        s_attr = f' s="{style}"' if style else ""
        return (f'<c r="{ref}"{s_attr} t="inlineStr"><is>'
                f'<t xml:space="preserve">{xesc(text)}</t></is></c>')

    def num_cell(ref, val, style=0):
        s_attr = f' s="{style}"' if style else ""
        return f'<c r="{ref}"{s_attr}><v>{val}</v></c>'

    max_lens = [len(c) for c in cols]
    sheet_rows = []
    sheet_rows.append('<row r="1">' + "".join(
        str_cell(colname(i) + "1", c, style=1) for i, c in enumerate(cols)) + "</row>")
    for ri, row in enumerate(rows, start=2):
        cells = []
        for i, c in enumerate(cols):
            ref = colname(i) + str(ri)
            val = row.get(c, "")
            if c == "canonical":
                canon = str(val or "").strip()
                if not canon:
                    norm = _norm_name(row.get("name") or "")
                    canon = (cmap.get(norm) if cmap else None) or norm
                val = canon
            if c in date_cols:
                s = "" if val is None else str(val).strip()
                if not s:
                    continue
                serial = _excel_date_serial(s)
                if serial is not None:
                    cells.append(num_cell(ref, serial, style=2))
                else:
                    cells.append(str_cell(ref, s))
                continue
            if val is None:
                val = ""
            if isinstance(val, (int, float)) and not isinstance(val, bool):
                if isinstance(val, float) and not math.isfinite(val):
                    val = ""
                else:
                    cells.append(num_cell(ref, val))
                    max_lens[i] = max(max_lens[i], len(str(val)))
                    continue
            text = str(val)
            cells.append(str_cell(ref, text))
            if len(text) > max_lens[i]:
                max_lens[i] = len(text)
        sheet_rows.append(f'<row r="{ri}">' + "".join(cells) + "</row>")

    col_defs = []
    for i, c in enumerate(cols):
        width = 12 if c in date_cols else max(10, min(45, max_lens[i] + 3))
        col_defs.append(
            f'<col min="{i + 1}" max="{i + 1}" width="{width}" customWidth="1"/>')
    max_row = 1 + len(rows)
    auto_filter = (
        f'<autoFilter ref="A1:{colname(len(cols) - 1)}{max_row}"/>'
        if max_row >= 1 else ""
    )

    sheet = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
             '<worksheet xmlns="http://schemas.openxmlformats.org/'
             'spreadsheetml/2006/main">'
             '<sheetViews><sheetView workbookViewId="0">'
             '<pane ySplit="1" topLeftCell="A2" activePane="bottomLeft" state="frozen"/>'
             '</sheetView></sheetViews>'
             '<cols>' + "".join(col_defs) + '</cols>'
             '<sheetData>' + "".join(sheet_rows) + '</sheetData>'
             + auto_filter + '</worksheet>')
    styles = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
              '<styleSheet xmlns="http://schemas.openxmlformats.org/'
              'spreadsheetml/2006/main">'
              '<numFmts count="1">'
              '<numFmt numFmtId="164" formatCode="yyyy-mm-dd"/>'
              '</numFmts>'
              '<fonts count="2">'
              '<font><sz val="11"/><name val="Calibri"/></font>'
              '<font><b/><sz val="11"/><name val="Calibri"/></font>'
              '</fonts>'
              '<fills count="3">'
              '<fill><patternFill patternType="none"/></fill>'
              '<fill><patternFill patternType="gray125"/></fill>'
              '<fill><patternFill patternType="solid">'
              '<fgColor rgb="FFE7F5F7"/><bgColor indexed="64"/>'
              '</patternFill></fill>'
              '</fills>'
              '<borders count="1">'
              '<border><left/><right/><top/><bottom/><diagonal/></border>'
              '</borders>'
              '<cellStyleXfs count="1">'
              '<xf numFmtId="0" fontId="0" fillId="0" borderId="0"/>'
              '</cellStyleXfs>'
              '<cellXfs count="3">'
              '<xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/>'
              '<xf numFmtId="0" fontId="1" fillId="2" borderId="0" xfId="0" '
              'applyFont="1" applyFill="1"/>'
              '<xf numFmtId="164" fontId="0" fillId="0" borderId="0" xfId="0" '
              'applyNumberFormat="1"/>'
              '</cellXfs>'
              '<cellStyles count="1">'
              '<cellStyle name="Normal" xfId="0" builtinId="0"/>'
              '</cellStyles>'
              '</styleSheet>')
    workbook = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                '<workbook xmlns="http://schemas.openxmlformats.org/'
                'spreadsheetml/2006/main" xmlns:r="http://schemas.'
                'openxmlformats.org/officeDocument/2006/relationships">'
                '<sheets><sheet name="History" sheetId="1" r:id="rId1"/>'
                '</sheets></workbook>')
    rels = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<Relationships xmlns="http://schemas.openxmlformats.org/'
            'package/2006/relationships"><Relationship Id="rId1" '
            'Type="http://schemas.openxmlformats.org/officeDocument/2006/'
            'relationships/officeDocument" Target="xl/workbook.xml"/>'
            '</Relationships>')
    wb_rels = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
               '<Relationships xmlns="http://schemas.openxmlformats.org/'
               'package/2006/relationships"><Relationship Id="rId1" '
               'Type="http://schemas.openxmlformats.org/officeDocument/2006/'
               'relationships/worksheet" Target="worksheets/sheet1.xml"/>'
               '<Relationship Id="rId2" '
               'Type="http://schemas.openxmlformats.org/officeDocument/2006/'
               'relationships/styles" Target="styles.xml"/>'
               '</Relationships>')
    types = ('<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
             '<Types xmlns="http://schemas.openxmlformats.org/package/2006/'
             'content-types"><Default Extension="rels" ContentType='
             '"application/vnd.openxmlformats-package.relationships+xml"/>'
             '<Default Extension="xml" ContentType="application/xml"/>'
             '<Override PartName="/xl/workbook.xml" ContentType="application/'
             'vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
             '<Override PartName="/xl/worksheets/sheet1.xml" ContentType='
             '"application/vnd.openxmlformats-officedocument.spreadsheetml.'
             'worksheet+xml"/>'
             '<Override PartName="/xl/styles.xml" ContentType="application/'
             'vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>'
             '</Types>')
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("[Content_Types].xml", types)
        z.writestr("_rels/.rels", rels)
        z.writestr("xl/workbook.xml", workbook)
        z.writestr("xl/_rels/workbook.xml.rels", wb_rels)
        z.writestr("xl/styles.xml", styles)
        z.writestr("xl/worksheets/sheet1.xml", sheet)
    return buf.getvalue()


_api_log_lock = threading.Lock()
_api_log_writes = 0


def _client_label(ua):
    s = str(ua or "")
    low = s.lower()
    if not low:
        return "Unknown"
    if "shortcuts" in low or "backgroundshortcutrunner" in low or "cfnetwork" in low:
        return "Shortcuts"
    if "iphone" in low:
        return "iPhone"
    if "ipad" in low:
        return "iPad"
    if "android" in low:
        return "Android"
    if "curl" in low:
        return "curl"
    if "python" in low:
        return "Python"
    if "macintosh" in low or "windows" in low or "linux" in low:
        return "Desktop"
    return s[:20]


def _log_api_call(actor, client, ip, method, path, status, ms):
    """Record API call metadata to SQLite (never logs secrets/bodies), capped at 200 rows."""
    global _api_log_writes
    try:
        ts = _now().strftime("%Y-%m-%d %H:%M:%S")
        with _api_log_lock:
            _api_log_writes += 1
            should_prune = (_api_log_writes % 20 == 0)
        with db() as conn:
            conn.execute(
                "INSERT INTO api_logs (ts, actor, client, ip, method, path, status, ms) "
                "VALUES (?,?,?,?,?,?,?,?)",
                (ts, str(actor)[:32], str(client)[:24], str(ip)[:45],
                 str(method)[:10], str(path)[:120], int(status), max(0, int(ms))),
            )
            if should_prune:
                conn.execute(
                    "DELETE FROM api_logs WHERE id NOT IN "
                    "(SELECT id FROM api_logs ORDER BY id DESC LIMIT 200)"
                )
            conn.commit()
    except Exception:
        pass


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    timeout = 30  # drop idle keep-alive threads (iOS)

    def parse_request(self):
        self._body_read = 0
        self._body_expected = 0
        self._body_invalid = False
        self._req_start = time.monotonic()
        self._req_actor = ""
        self._api_logged = False
        ok = super().parse_request()
        if ok:
            te = self.headers.get_all("Transfer-Encoding", []) or []
            cl = self.headers.get_all("Content-Length", []) or []
            self._body_invalid = bool(te) or len(cl) > 1
            if cl and not self._body_invalid:
                try:
                    self._body_expected = int(cl[0])
                    if self._body_expected < 0:
                        self._body_invalid = True
                except (TypeError, ValueError):
                    self._body_invalid = True
        return ok

    def _read(self, n):
        data = self.rfile.read(n)
        self._body_read += len(data)
        return data

    def _send(self, code, ctype, body, extra=None):
        extra = dict(extra or {})
        if (len(body) > 512 and "gzip" in (self.headers.get("Accept-Encoding") or "")
                and ctype.startswith(("text/", "application/json"))):
            body = _gzip_cached(body)
            extra["Content-Encoding"] = "gzip"
        unread = getattr(self, "_body_invalid", False) or \
            getattr(self, "_body_read", 0) < getattr(self, "_body_expected", 0)
        if unread and not getattr(self, "_body_invalid", False):
            rem = self._body_expected - self._body_read
            if 0 < rem <= 8192:  # drain tiny unread body: no TCP RST race
                try:
                    self._read(rem)
                    unread = self._body_read < self._body_expected
                except OSError:
                    pass
        if unread:
            self.close_connection = True
            extra["Connection"] = "close"
        self._headers(code, ctype, len(body), extra)
        if body:
            self.wfile.write(body)

    def _headers(self, code, ctype, length, extra=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(length))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Content-Security-Policy",
                         "default-src 'self'; script-src 'self' 'unsafe-inline'; "
                         "style-src 'self' 'unsafe-inline'; img-src 'self' data: blob:; "
                         "connect-src 'self'; worker-src 'self'; manifest-src 'self'; "
                         "base-uri 'none'; form-action 'self'; frame-ancestors 'none'")
        self.send_header("Permissions-Policy",
                         "camera=(self), microphone=(self), geolocation=(), payment=()")
        if not (extra and "Cache-Control" in extra):
            self.send_header("Cache-Control", "no-store")
        self.send_header("Vary", "Accept-Encoding")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self._maybe_log_api(code)

    def _maybe_log_api(self, code):
        if getattr(self, "_api_logged", False):
            return
        self._api_logged = True
        try:
            raw_path = getattr(self, "path", "") or ""
            path = urlparse(raw_path).path
            if not (path.startswith("/api/") or path == "/login"):
                return
            if self.command == "GET" and path in ("/api/logs", "/api/logs.csv"):
                return
            actor = getattr(self, "_req_actor", "")
            if not actor:
                if _valid_cookie(self.headers.get("Cookie")):
                    actor = "Browser"
                elif _valid_bearer(self.headers.get("Authorization")):
                    actor = "API Token"
                else:
                    actor = "Unauthenticated"
            ip = str(self.client_address[0]) if getattr(self, "client_address", None) else ""
            if ip in ("127.0.0.1", "::1"):
                xff = (self.headers.get("X-Forwarded-For") or "").split(",")[0].strip()
                if xff:
                    ip = xff
            client = _client_label(self.headers.get("User-Agent"))
            ms = int((time.monotonic() - getattr(self, "_req_start", time.monotonic())) * 1000)
            _log_api_call(actor, client, ip, self.command or "", path, code, ms)
        except Exception:
            pass

    def _rate_limited(self):
        ip = self.client_address[0]
        now = time.time()
        with _login_lock:
            if len(_login_attempts) > 1000:
                for k in [k for k, v in _login_attempts.items()
                          if not v or now - v[-1] >= 300]:
                    del _login_attempts[k]
            attempts = [t for t in _login_attempts.get(ip, []) if now - t < 300]
            _login_attempts[ip] = attempts
            return len(attempts) >= 10

    def _take_attempt(self):
        ip, now = self.client_address[0], time.time()
        with _login_lock:
            attempts = [t for t in _login_attempts.get(ip, []) if now - t < 300]
            if len(attempts) >= 10:
                _login_attempts[ip] = attempts
                return None
            attempts.append(now)
            _login_attempts[ip] = attempts
            return now

    def _release_attempt(self, stamp):
        if stamp is None:
            return
        with _login_lock:
            attempts = _login_attempts.get(self.client_address[0], [])
            if stamp in attempts:
                attempts.remove(stamp)

    def _record_fail(self):
        ip = self.client_address[0]
        now = time.time()
        with _login_lock:
            attempts = [t for t in _login_attempts.get(ip, []) if now - t < 300]
            attempts.append(now)
            _login_attempts[ip] = attempts
        time.sleep(1)

    def _scan_allowed(self):
        ip, now = self.client_address[0], time.time()
        with _scan_lock:
            hits = [t for t in _scan_attempts.get(ip, []) if now - t < 300]
            if len(hits) >= 20:
                _scan_attempts[ip] = hits
                return False
            hits.append(now)
            _scan_attempts[ip] = hits
            return True

    def _ai_allowed(self):
        ip, now = self.client_address[0], time.time()
        with _ai_lock:
            if len(_ai_attempts) > 1000:
                for k in [k for k, v in _ai_attempts.items()
                          if not v or now - v[-1] >= 300]:
                    del _ai_attempts[k]
            hits = [t for t in _ai_attempts.get(ip, []) if now - t < 300]
            if len(hits) >= 15:
                _ai_attempts[ip] = hits
                return False
            hits.append(now)
            _ai_attempts[ip] = hits
            return True

    def _cookie_authed(self):
        return _valid_cookie(self.headers.get("Cookie"))

    def _origin_ok(self):
        origin = self.headers.get("Origin")
        if not origin:
            return True  # non-browser clients (Shortcuts) send no Origin
        return urlparse(origin).netloc == (self.headers.get("Host") or "")

    def _authed(self):
        if not PASSWORD and not API_TOKEN:
            self._req_actor = "Unconfigured"
            return False  # fail closed: no credentials configured
        if self.command in ("POST", "PATCH", "DELETE") and not self._origin_ok():
            self._origin_blocked = True
            self._req_actor = "Blocked (CSRF)"
            return False
        if _valid_cookie(self.headers.get("Cookie")):
            self._req_actor = "Browser"
            return True
        auth = self.headers.get("Authorization")
        if auth:
            if self._rate_limited():
                self._req_actor = "Rate-limited"
                return False
            if _valid_bearer(auth):
                self._req_actor = "API Token"
                return True
            self._record_fail()
            self._req_actor = "Invalid Token"
            return False
        self._req_actor = "Unauthenticated"
        return False

    def _login(self, error=""):
        body = LOGIN_PAGE.replace(
            "__ERROR__",
            f'<p class="err">{error}</p>' if error else "").encode()
        self._send(200, "text/html; charset=utf-8", body)

    def _json(self, obj, code=200):
        if code == 401 and getattr(self, "_origin_blocked", False):
            code = 403
        self._send(code, "application/json", json.dumps(obj).encode())

    def _body(self, allow_list=False):
        try:
            n = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            return None
        if n < 0 or n > MAX_BODY:
            return None
        try:
            parsed = json.loads(self._read(n) or b"{}")
        except json.JSONDecodeError:
            return {}
        if isinstance(parsed, dict):
            return parsed
        if allow_list and isinstance(parsed, list):
            return parsed
        return {}

    def _body_big(self, cap=6_000_000):
        try:
            n = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            return None
        if n < 0 or n > cap:
            return None
        try:
            parsed = json.loads(self._read(n) or b"{}")
        except json.JSONDecodeError:
            return {}
        return parsed if isinstance(parsed, dict) else {}

    def do_GET(self):
        if urlparse(self.path).path == "/healthz":
            try:
                with db() as conn:
                    conn.execute("SELECT 1 FROM items LIMIT 1")
                return self._json({"ok": True, "version": APP_VERSION, "updated": APP_UPDATED})
            except Exception as e:
                return self._json({"ok": False, "error": type(e).__name__}, 500)
        path = urlparse(self.path).path
        qs = parse_qs(urlparse(self.path).query)
        if path == "/manifest.webmanifest":
            return self._send(200, "application/manifest+json", MANIFEST)
        if path == "/sw.js":
            return self._send(200, "text/javascript", SERVICE_WORKER.replace(b"__VERSION__", _page_hash().encode()),
                              {"Service-Worker-Allowed": "/"})
        if path in ("/icon-192.png", "/icon-512.png"):
            size = 192 if "192" in path else 512
            return self._send(200, "image/png", _icon_png(size),
                              {"Cache-Control": "public, max-age=604800"})
        if not self._authed():
            if path.startswith("/api/"):
                return self._json({"error": "login required"}, 401)
            return self._login()
        if path == "/":
            self._send(200, "text/html; charset=utf-8", PAGE.replace("__VERSION__", APP_VERSION).replace("__UPDATED__", APP_UPDATED).encode())
        elif path == "/api/push/key":
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            try:
                _, pub = _vapid_keys()
                self._json({"key": pub})
            except ImportError:
                self._json({"error": "Install python3-cryptography on the Pi first."}, 501)
        elif path.startswith("/item-photo/"):
            try:
                item_id = int(path.rsplit("/", 1)[1])
            except ValueError:
                return self._json({"error": "not found"}, 404)
            with db() as conn:
                row = conn.execute("SELECT photo FROM items WHERE id=?",
                                   (item_id,)).fetchone()
            if not row or not row[0]:
                return self._json({"error": "not found"}, 404)
            orig_fpath = os.path.join(HERE, f"item-{item_id}.jpg")
            if not os.path.exists(orig_fpath):
                return self._json({"error": "not found"}, 404)
            fpath = _make_item_thumb(orig_fpath, item_id)
            try:
                st = os.stat(fpath)
            except FileNotFoundError:
                if fpath == orig_fpath:
                    return self._json({"error": "not found"}, 404)
                fpath = orig_fpath
                try:
                    st = os.stat(fpath)
                except FileNotFoundError:
                    return self._json({"error": "not found"}, 404)
            etag = '"%x-%x"' % (st.st_size, st.st_mtime_ns)
            if self.headers.get("If-None-Match") == etag:
                return self._send(304, "image/jpeg", b"",
                                  {"ETag": etag, "Cache-Control": "private, max-age=86400"})
            try:
                with open(fpath, "rb") as f:
                    data = f.read()
            except FileNotFoundError:
                return self._json({"error": "not found"}, 404)
            return self._send(200, "image/jpeg", data,
                              {"ETag": etag, "Cache-Control": "private, max-age=86400"})
        elif path == "/api/bootstrap":
            with db() as conn:
                items = [dict(r) for r in conn.execute(
                    "SELECT * FROM items ORDER BY (expiry=''), expiry, name COLLATE NOCASE")]
                presets = [dict(r) for r in conn.execute(
                    "SELECT * FROM presets ORDER BY name COLLATE NOCASE")]
                shopping = [dict(r) for r in conn.execute(
                    "SELECT * FROM shopping ORDER BY name COLLATE NOCASE")]
                for sh in shopping:
                    sh["section"] = _section(sh["name"])
                    sh["default_location"] = _default_bought_location(conn, sh["name"])[0]
                cook_plan = [_serialize_cook_plan(r) for r in conn.execute(
                    "SELECT * FROM cook_plan ORDER BY priority DESC, id DESC LIMIT 100")]
                settings = {r["key"]: r["value"] for r in conn.execute(
                    "SELECT key, value FROM settings")}
            bg = _bg_path()
            settings["has_background"] = bg is not None
            settings["bg_version"] = int(os.path.getmtime(bg)) if bg else 0
            door = _door_path()
            settings["has_door"] = door is not None
            settings["door_version"] = int(os.path.getmtime(door)) if door else 0
            settings["magnets"] = _magnet_list()
            with db() as conn:
                staples = [dict(r) for r in conn.execute(
                    "SELECT * FROM staples ORDER BY name COLLATE NOCASE")]
                pinned_names = {str(p.get("name") or "").strip().lower() for p in presets}
                frequent = _frequent_items(conn, pinned_names, limit=8)
            settings.setdefault("timezone", "America/Los_Angeles")
            settings["server_time"] = _now().strftime("%a %b %d, %I:%M %p %Z")
            disk_bak = _last_backup_date()
            if disk_bak and disk_bak > (settings.get("last_backup") or ""):
                settings["last_backup"] = disk_bak
            self._json({"items": items, "presets": presets, "frequent": frequent,
                        "staples": staples, "shopping": shopping,
                        "cook_plan": cook_plan, "settings": settings})
        elif path == "/api/settings":
            with db() as conn:
                rows = conn.execute("SELECT key, value FROM settings").fetchall()
            out = {r["key"]: r["value"] for r in rows}
            bg = _bg_path()
            out["has_background"] = bg is not None
            out["bg_version"] = int(os.path.getmtime(bg)) if bg else 0
            door = _door_path()
            out["has_door"] = door is not None
            out["door_version"] = int(os.path.getmtime(door)) if door else 0
            out["magnets"] = _magnet_list()
            disk_bak = _last_backup_date()
            if disk_bak and disk_bak > (out.get("last_backup") or ""):
                out["last_backup"] = disk_bak
            self._json(out)
        elif path == "/background":
            bg = _bg_path()
            if bg is None:
                return self._json({"error": "no background"}, 404)
            st = os.stat(bg)
            etag = f'"{int(st.st_mtime)}-{st.st_size}"'
            if self.headers.get("If-None-Match") == etag:
                self._headers(304, "image/jpeg", 0,
                              {"ETag": etag,
                               "Cache-Control": "private, max-age=86400"})
                return
            with open(bg, "rb") as f:
                body = f.read()
            ctype = {".jpg": "image/jpeg", ".png": "image/png",
                     ".webp": "image/webp"}[os.path.splitext(bg)[1]]
            self._headers(200, ctype, len(body),
                          {"ETag": etag,
                           "Cache-Control": "private, max-age=86400"})
            self.wfile.write(body)
        elif path == "/door-photo":
            door = _door_path()
            if door is None:
                return self._json({"error": "no door photo"}, 404)
            with open(door, "rb") as f:
                body = f.read()
            ctype = {".jpg": "image/jpeg", ".png": "image/png",
                     ".webp": "image/webp"}[os.path.splitext(door)[1]]
            self._headers(200, ctype, len(body),
                          {"Cache-Control": "private, max-age=86400"})
            self.wfile.write(body)
        elif path.startswith("/magnet/"):
            try:
                slot = int(path.rsplit("/", 1)[1])
            except ValueError:
                return self._json({"error": "not found"}, 404)
            fpath = _magnet_path(slot) if 0 <= slot <= 5 else None
            if fpath is None:
                return self._json({"error": "not found"}, 404)
            st = os.stat(fpath)
            etag = '"%x-%x"' % (st.st_size, st.st_mtime_ns)
            ctype = {".jpg": "image/jpeg", ".png": "image/png",
                     ".webp": "image/webp"}[os.path.splitext(fpath)[1]]
            if self.headers.get("If-None-Match") == etag:
                self._headers(304, ctype, 0,
                              {"ETag": etag,
                               "Cache-Control": "private, max-age=86400"})
                return
            with open(fpath, "rb") as f:
                body = f.read()
            self._headers(200, ctype, len(body),
                          {"ETag": etag,
                           "Cache-Control": "private, max-age=86400"})
            self.wfile.write(body)
        elif path == "/api/history.xlsx":
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            body = _xlsx_bytes(_history_rows(qs))
            self._send(200,
                       "application/vnd.openxmlformats-officedocument."
                       "spreadsheetml.sheet", body,
                       {"Content-Disposition":
                        'attachment; filename="consumption-history.xlsx"'})
        elif path == "/api/history":
            with db() as conn:
                rows = _history_rows(qs)[:500]
                total = conn.execute("SELECT COUNT(*) FROM history").fetchone()[0]
                wasted = conn.execute(
                    "SELECT COUNT(*) FROM history WHERE wasted=1").fetchone()[0]
                top = [dict(r) for r in conn.execute(
                    "SELECT COALESCE(NULLIF(canonical, ''), LOWER(name)) AS name, COUNT(*) AS n FROM history GROUP BY COALESCE(NULLIF(canonical, ''), LOWER(name))"
                    " ORDER BY n DESC LIMIT 5")]
            return self._json({"history": rows, "total": total,
                               "wasted": wasted, "top": top})
        elif path == "/api/export.csv":
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            with db() as conn:
                rows = conn.execute(
                    "SELECT name, qty, unit, location, expiry, added FROM items ORDER BY name COLLATE NOCASE").fetchall()
            def q(v):
                v = str(v)
                if v[:1] in ("=", "+", "-", "@", "\t", "\r"):
                    v = "'" + v
                return '"' + v.replace('"', '""') + '"'
            lines = ["name,qty,unit,location,expiry,added"] + [
                ",".join(q(r[k]) for k in ("name", "qty", "unit", "location", "expiry", "added"))
                for r in rows]
            body = ("\n".join(lines) + "\n").encode("utf-8-sig")
            self._headers(200, "text/csv; charset=utf-8", len(body),
                          {"Content-Disposition": "attachment; filename=fridge-inventory.csv"})
            self.wfile.write(body)
        elif path == "/api/backup.db":
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            tmp = os.path.join(HERE, f".backup-tmp{os.getpid()}-{threading.get_ident()}.db")
            src = sqlite3.connect(DB)
            try:
                dst = sqlite3.connect(tmp)
                try:
                    src.backup(dst)
                finally:
                    dst.close()
            finally:
                src.close()
            size = os.path.getsize(tmp)
            self._headers(200, "application/octet-stream", size,
                          {"Content-Disposition": "attachment; filename=fridge-backup.db"})
            try:
                with open(tmp, "rb") as f:
                    while True:
                        chunk = f.read(64 * 1024)
                        if not chunk:
                            break
                        self.wfile.write(chunk)
            finally:
                os.remove(tmp)
        elif path == "/api/presets":
            with db() as conn:
                rows = conn.execute("SELECT * FROM presets ORDER BY name COLLATE NOCASE").fetchall()
            self._json([dict(r) for r in rows])
        elif path == "/api/quick":
            with db() as conn:
                pinned = [dict(r) for r in conn.execute(
                    "SELECT * FROM presets ORDER BY name COLLATE NOCASE")]
                pinned_names = {str(p.get("name") or "").strip().lower() for p in pinned}
                frequent = _frequent_items(conn, pinned_names, limit=8)
            self._json({"pinned": pinned, "frequent": frequent})
        elif path == "/api/notes":
            with db() as conn:
                rows = conn.execute(
                    "SELECT id, text, author, created FROM notes ORDER BY id DESC LIMIT 100"
                ).fetchall()
            self._json([dict(r) for r in rows])
        elif path in ("/api/logs", "/api/logs.csv"):
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            actor_f = (qs.get("actor") or [""])[0].strip()
            status_f = (qs.get("status") or [""])[0].strip()
            where, args = [], []
            if actor_f in ("Browser", "API Token", "Login", "Unauthenticated"):
                if actor_f == "Login":
                    where.append("actor LIKE ?")
                    args.append("Login%")
                else:
                    where.append("actor=?")
                    args.append(actor_f)
            if status_f == "err":
                where.append("status >= 400")
            sql = "SELECT id, ts, actor, client, ip, method, path, status, ms FROM api_logs"
            if where:
                sql += " WHERE " + " AND ".join(where)
            sql += " ORDER BY id DESC LIMIT 200"
            with db() as conn:
                rows = [dict(r) for r in conn.execute(sql, args).fetchall()]
                total = conn.execute("SELECT COUNT(*) FROM api_logs").fetchone()[0]
            if path == "/api/logs.csv":
                def q(v):
                    v = str(v if v is not None else "")
                    if v[:1] in ("=", "+", "-", "@", "\t", "\r"):
                        v = "'" + v
                    return '"' + v.replace('"', '""') + '"'
                cols = ("id", "ts", "actor", "client", "ip", "method", "path", "status", "ms")
                lines = [",".join(cols)] + [",".join(q(r[k]) for k in cols) for r in rows]
                body = ("\n".join(lines) + "\n").encode("utf-8-sig")
                self._headers(200, "text/csv; charset=utf-8", len(body),
                              {"Content-Disposition": "attachment; filename=fridge-api-logs.csv"})
                self.wfile.write(body)
                return
            self._json({"logs": rows, "total": total})
        elif path == "/api/cook-plan":
            with db() as conn:
                rows = conn.execute(
                    "SELECT * FROM cook_plan ORDER BY priority DESC, id DESC LIMIT 100"
                ).fetchall()
            self._json([_serialize_cook_plan(r) for r in rows])
        elif path == "/api/shopping":
            with db() as conn:
                rows = conn.execute("SELECT * FROM shopping ORDER BY name COLLATE NOCASE").fetchall()
                out = []
                for r in rows:
                    item = dict(r)
                    item["section"] = _section(r["name"])
                    item["default_location"] = _default_bought_location(conn, r["name"])[0]
                    out.append(item)
            self._json(out)
        elif path == "/api/items":
            with db() as conn:
                rows = conn.execute(
                    "SELECT * FROM items ORDER BY (expiry=''), expiry, name COLLATE NOCASE"
                ).fetchall()
            self._json([dict(r) for r in rows])
        else:
            self._json({"error": "not found"}, 404)

    def do_POST(self):
        path = urlparse(self.path).path
        if path == "/login":
            return self._do_login()
        if not self._authed():
            return self._json({"error": "login required"}, 401)
        if path.startswith("/api/items/") and path.endswith("/icon"):
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            if not self._scan_allowed():
                return self._json({"error": "Too many requests. Wait a few minutes."}, 429)
            try:
                item_id = int(path.split("/")[3])
            except (ValueError, IndexError):
                return self._json({"error": "not found"}, 404)
            with db() as conn:
                row = conn.execute("SELECT name FROM items WHERE id=?",
                                   (item_id,)).fetchone()
            if not row:
                return self._json({"error": "not found"}, 404)
            if _icon_work(item_id, row[0], force=True):
                return self._json({"ok": True})
            return self._json({"error": "icon generation failed (check Gemini key/billing or daily cap)"}, 502)
        if path.startswith("/api/items/") and path.endswith("/photo"):
            try:
                item_id = int(path.split("/")[3])
            except (ValueError, IndexError):
                return self._json({"error": "not found"}, 404)
            d = self._body_big(cap=2_000_000)
            if d is None:
                return self._json({"error": "image too large"}, 413)
            try:
                img = base64.b64decode(str(d.get("image") or ""), validate=True)
            except Exception:
                return self._json({"error": "invalid image"}, 400)
            if not img.startswith(b"\xff\xd8") or not _image_ok(img):
                return self._json({"error": "JPEG only, reasonable size"}, 400)
            with db() as conn:
                row = conn.execute("SELECT id FROM items WHERE id=?", (item_id,)).fetchone()
                if not row:
                    return self._json({"error": "not found"}, 404)
                fpath = os.path.join(HERE, f"item-{item_id}.jpg")
                tmp = fpath + f".tmp{os.getpid()}-{threading.get_ident()}"
                with open(tmp, "wb") as f:
                    f.write(img)
                os.replace(tmp, fpath)
                _remove_thumb(item_id)
                conn.execute("UPDATE items SET photo=? WHERE id=?",
                             (int(time.time()), item_id))
                conn.commit()
            return self._json({"ok": True})
        if path == "/api/voice":
            if not self._scan_allowed():
                return self._json({"error": "Too many requests. Wait a few minutes."}, 429)
            try:
                n = int(self.headers.get("Content-Length") or 0)
            except ValueError:
                return self._json({"error": "invalid content length"}, 400)
            if n <= 0 or n > MAX_VOICE_BYTES:
                return self._json({"error": "audio too large" if n > MAX_VOICE_BYTES else "empty audio"},
                                  413 if n > MAX_VOICE_BYTES else 400)
            raw_audio = self._read(n)
            qs = parse_qs(urlparse(self.path).query)
            mode = (qs.get("mode") or ["search"])[0].strip().lower()
            if mode not in ("search", "draft"):
                mode = "search"
            try:
                transcript = _transcribe_wav(raw_audio)
            except ValueError as e:
                return self._json({"error": str(e)}, 400)
            except RuntimeError:
                return self._json({"error": "Offline voice model not installed on Pi",
                                   "code": "vosk_unavailable"}, 501)
            if mode == "search":
                return self._json({"text": transcript})
            today_obj = None
            raw_today = ((qs.get("today") or [""])[0]).strip()[:10]
            if raw_today:
                try:
                    today_obj = date.fromisoformat(raw_today)
                except ValueError:
                    today_obj = None
            draft = parse_spoken_item(transcript[:300], today=today_obj) if transcript else None
            return self._json({"text": transcript, "draft": draft})
        if path == "/api/parse-item":
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            raw_text = d.get("text")
            if not isinstance(raw_text, str):
                return self._json({"error": "text required"}, 400)
            if len(raw_text) > 300:
                return self._json({"error": "text must be 300 characters or fewer"}, 400)
            if not raw_text.strip():
                return self._json({"error": "text required"}, 400)
            today_obj = None
            raw_today = str(d.get("today") or "").strip()[:10]
            if raw_today:
                try:
                    today_obj = date.fromisoformat(raw_today)
                except ValueError:
                    today_obj = None
            return self._json(parse_spoken_item(raw_text, today=today_obj))
        if path == "/api/item-scan":
            if not self._scan_allowed():
                return self._json({"error": "Too many scans. Wait a few minutes."}, 429)
            d0 = self._body_big()
            if d0 is None:
                return self._json({"error": "image too large"}, 413)
            try:
                img0 = base64.b64decode(str(d0.get("image") or ""), validate=True)
            except Exception:
                return self._json({"error": "invalid image"}, 400)
            if not _image_ok(img0):
                return self._json({"error": "JPEG or PNG only, reasonable size"}, 400)
            ai_out = _gemini_json(img0, ITEM_AI_PROMPT)
            if ai_out and str(ai_out.get("name") or "").strip():
                expiry = str(ai_out.get("expiry") or "")
                try:
                    if date.fromisoformat(expiry) < _today():
                        expiry = ""
                except ValueError:
                    expiry = ""
                try:
                    qty = float(ai_out.get("qty") or 1)
                except (TypeError, ValueError):
                    qty = 1.0
                return self._json({
                    "name": str(ai_out["name"]).strip()[:100],
                    "qty": qty if math.isfinite(qty) and 0 < qty <= 100000 else 1,
                    "unit": str(ai_out.get("unit") or "")[:20],
                    "expiry": expiry, "source": "ai"})
            if not shutil.which("tesseract"):
                return self._json(
                    {"error": "OCR not installed on the Pi: sudo apt install -y tesseract-ocr"}, 501)
            try:
                proc = _run_ocr(
                    ["tesseract", "stdin", "stdout", "--oem", "1", "--psm", "6",
                     "-c", "preserve_interword_spaces=1"], img0, 60)
            except subprocess.TimeoutExpired:
                return self._json({"error": "OCR timed out"}, 504)
            return self._json(parse_item_label(proc.stdout.decode("utf-8", "replace")))
        if path == "/api/barcode":
            if not self._scan_allowed():
                return self._json({"error": "Too many scans. Wait a few minutes."}, 429)
            d = self._body_big()
            if d is None:
                return self._json({"error": "image too large"}, 413)
            code = re.sub(r"\D", "", str(d.get("code") or ""))
            if not code:
                try:
                    img = base64.b64decode(str(d.get("image") or ""), validate=True)
                except Exception:
                    return self._json({"error": "invalid image"}, 400)
                if not _image_ok(img):
                    return self._json({"error": "JPEG or PNG only"}, 400)
                if not shutil.which("zbarimg"):
                    return self._json({"error": "Barcode decoder not installed on the Pi: "
                                       "sudo apt install -y zbar-tools"}, 501)
                try:
                    proc = _run_ocr(["zbarimg", "--raw", "-q", "-"], img, 30)
                except subprocess.TimeoutExpired:
                    return self._json({"error": "barcode decode timed out"}, 504)
                found = re.findall(r"\d{8,14}", proc.stdout.decode("utf-8", "replace"))
                if not found:
                    return self._json({"error": "No barcode found. Fill the frame "
                                       "with the barcode, flat and well lit."}, 404)
                code = found[0]
            if not (8 <= len(code) <= 14):
                return self._json({"error": "Barcode must be 8-14 digits."}, 400)
            req = urllib.request.Request(
                "https://world.openfoodfacts.org/api/v2/product/" + code +
                ".json?fields=product_name,brands,quantity,nutriments,allergens_tags",
                headers={"User-Agent": "FridgeTracker/1.0 (home use)"})
            try:
                with urllib.request.urlopen(req, timeout=15) as resp:
                    data = json.loads(resp.read(500_000))
            except Exception:
                return self._json({"error": "Open Food Facts unreachable.", "code": code}, 502)
            prod = data.get("product") or {}
            name = str(prod.get("product_name") or "").strip()
            if data.get("status") != 1 or not name:
                return self._json({"error": "Barcode " + code + " not in Open Food Facts. "
                                   "Use Scan item instead.", "code": code}, 404)
            brand = str(prod.get("brands") or "").split(",")[0].strip()
            if brand and brand.lower() not in name.lower():
                name = brand + " " + name
            qty, unit = None, ""
            m = re.search(r"(\d+(?:\.\d+)?)\s*(kg|g|ml|l|oz|lb)\b",
                          str(prod.get("quantity") or ""), re.I)
            if m:
                qty = float(m.group(1))
                unit = {"l": "L"}.get(m.group(2).lower(), m.group(2).lower())
            allergens = [a.split(":")[-1] for a in (prod.get("allergens_tags") or [])][:8]
            return self._json({"name": name[:100], "qty": qty, "unit": unit,
                               "code": code, "allergens": allergens,
                               "source": "openfoodfacts"})
        if path == "/api/cook":
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            if not self._ai_allowed():
                return self._json({"error": "Too many AI requests. Wait a few minutes."}, 429)
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            cuisine = str(d.get("cuisine") or "any").strip()[:30] or "any"
            meal_style = str(d.get("meal_style") or "any").strip().lower()
            if meal_style not in COOK_STYLE_LABELS:
                meal_style = "any"
            diet = str(d.get("diet") or "none").strip().lower()
            if diet not in COOK_DIET_LABELS:
                diet = "none"
            ids = d.get("ids")
            with db() as conn:
                rows = conn.execute(
                    "SELECT id, name, qty, unit, expiry, kind FROM items "
                    "ORDER BY (expiry=''), expiry").fetchall()
            if isinstance(ids, list):
                wanted = {int(x) for x in ids if str(x).isdigit()}
                rows = [r for r in rows if r["id"] in wanted]
                if not rows:
                    return self._json({"error": "Select at least one ingredient."}, 400)
            if not rows:
                return self._json({"error": "Inventory is empty."}, 400)
            inv = "; ".join(
                f"{r['name']} {r['qty']}{r['unit']}"
                + (f" (expires {r['expiry']})" if r["expiry"] else "")
                + (" [cooked leftover]" if r["kind"] == "cooked" else "")
                for r in rows[:80])
            prefs = []
            if COOK_STYLE_LABELS[meal_style]:
                prefs.append(f"Meal style: {COOK_STYLE_LABELS[meal_style]}.")
            if COOK_DIET_LABELS[diet]:
                prefs.append(f"Diet requirement: {COOK_DIET_LABELS[diet]}.")
            pref_txt = (" " + " ".join(prefs)) if prefs else ""
            prompt = (
                f"Home fridge inventory: {inv}. Today is {_today().isoformat()}. "
                f"Suggest 3 {cuisine} home-cooking dishes that use up the "
                f"soonest-expiring items first, mostly from this inventory.{pref_txt} "
                "Do NOT include basic household pantry staples or seasonings "
                "(such as salt, pepper, water, cooking/olive oil, soy sauce, sugar, "
                "butter, vinegar, garlic/onion powder, or basic spices) in missing. "
                'Reply JSON only: {"recipes":[{"title":"","uses":["item"],'
                '"missing":["item"],"steps":"2-3 short sentences"}]}')
            out = _gemini_text(prompt)
            if not out or not isinstance(out.get("recipes"), list):
                return self._json(
                    {"error": "AI unavailable (no Gemini key or offline)."}, 501)
            recipes = []
            for r in out["recipes"][:5]:
                if isinstance(r, dict) and str(r.get("title") or "").strip():
                    recipes.append({
                        "title": str(r["title"])[:120],
                        "uses": [str(x)[:60] for x in (r.get("uses") or [])[:10]],
                        "missing": _filter_pantry_basics(r.get("missing") or []),
                        "steps": str(r.get("steps") or "")[:600],
                        "cuisine": cuisine,
                        "meal_style": meal_style,
                        "diet": diet,
                    })
            return self._json({"recipes": recipes})
        if path == "/api/ai-sort":
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            if not self._ai_allowed():
                return self._json({"error": "Too many AI requests. Wait a few minutes."}, 429)
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            prompt_text = str(d.get("prompt") or "").strip()
            if not prompt_text:
                return self._json({"error": "prompt required"}, 400)
            if len(prompt_text) > 200:
                return self._json({"error": "prompt too long (max 200 chars)"}, 400)
            with db() as conn:
                rows = conn.execute(
                    "SELECT id, name, qty, unit, location, expiry, kind, added "
                    "FROM items ORDER BY (expiry=''), expiry, name COLLATE NOCASE"
                ).fetchall()
            if not rows:
                return self._json({"ids": [], "source": "local",
                                   "reason": "Inventory is empty", "prompt": prompt_text})
            valid_ids = [r["id"] for r in rows]
            valid_set = set(valid_ids)
            inv_lines = "; ".join(
                f"{r['id']}:{r['name']} ({r['location']}"
                + (f", exp {r['expiry']}" if r["expiry"] else "")
                + (", leftover" if r["kind"] == "cooked" else "")
                + ")"
                for r in rows[:100])
            ai_prompt = (
                f"Today is {_today().isoformat()}. User wants to sort their fridge items by: "
                f'"{prompt_text}". Items (id:name): {inv_lines}. '
                "Return all item IDs ordered from best match first to least relevant last. "
                'Reply JSON only: {"ids":[1,2],"reason":"short 6-10 word summary"}')
            out = _gemini_text(ai_prompt)
            if isinstance(out, dict) and isinstance(out.get("ids"), list):
                ranked = []
                seen = set()
                for x in out["ids"]:
                    try:
                        xi = int(x)
                    except (TypeError, ValueError):
                        continue
                    if xi in valid_set and xi not in seen:
                        seen.add(xi)
                        ranked.append(xi)
                if ranked:
                    for xi in valid_ids:
                        if xi not in seen:
                            ranked.append(xi)
                    reason = str(out.get("reason") or f'AI sorted for "{prompt_text}"').strip()[:120]
                    return self._json({"ids": ranked, "source": "ai",
                                       "reason": reason, "prompt": prompt_text})
            ranked, reason = _local_ai_sort(rows, prompt_text)
            return self._json({"ids": ranked, "source": "local",
                               "reason": reason, "prompt": prompt_text})
        if path == "/api/cook-plan/ai-assist":
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            if not self._ai_allowed():
                return self._json({"error": "Too many AI requests. Wait a few minutes."}, 429)
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            prompt_text = str(d.get("prompt") or "").strip()
            if not prompt_text:
                return self._json({"error": "prompt required"}, 400)
            if len(prompt_text) > 400:
                return self._json({"error": "prompt too long (max 400 chars)"}, 400)
            cur = d.get("current") if isinstance(d.get("current"), dict) else {}
            with db() as conn:
                inv_rows = conn.execute(
                    "SELECT id, name, qty, unit, location, expiry, kind, added "
                    "FROM items ORDER BY (expiry=''), expiry, name COLLATE NOCASE"
                ).fetchall()
            inv_lines = "; ".join(
                f"{r['id']}:{r['name']} ({r['qty']:g}{(' ' + r['unit']) if r['unit'] else ''}"
                + (f", exp {r['expiry']}" if r["expiry"] else "")
                + (", leftover" if r["kind"] == "cooked" else "")
                + ")"
                for r in inv_rows[:100]) or "(fridge is empty)"
            cur_summary = json.dumps({
                "dish_name": str(cur.get("title") or cur.get("dish_name") or "")[:120],
                "fridge_item_ids": (cur.get("fridge_item_ids") or [])[:24],
                "missing_ingredients": (cur.get("missing") or cur.get("missing_ingredients") or [])[:20],
                "notes": str(cur.get("steps") or cur.get("notes") or "")[:400],
            })
            ai_prompt = (
                f"Today is {_today().isoformat()}. Live home fridge inventory (id:name): {inv_lines}. "
                f"Current Cook Plan form draft: {cur_summary}. "
                f'User request: "{prompt_text}". '
                "Create or revise this single home-cooking dish plan based on the user request and current draft. "
                "CRITICAL: Match every ingredient available in the live fridge inventory by its exact integer id in fridge_item_ids. "
                "Never duplicate a fridge item inside missing_ingredients. Only put ingredients NOT in the fridge into missing_ingredients. "
                "Omit trivial salt/water unless the user explicitly requested them. "
                'Reply JSON only: {"dish_name":"","fridge_item_ids":[1,2],'
                '"ingredients":["name"],"missing_ingredients":["name"],"notes":"2-4 short sentences"}')
            out = _gemini_text(ai_prompt)
            if isinstance(out, dict) and (
                str(out.get("dish_name") or out.get("title") or "").strip()
                or isinstance(out.get("fridge_item_ids"), list)
                or isinstance(out.get("missing_ingredients"), list)
            ):
                matched_ids, uses, missing = _reconcile_plan_ingredients(
                    inv_rows,
                    raw_ids=out.get("fridge_item_ids"),
                    raw_uses=out.get("ingredients") or out.get("uses"),
                    raw_missing=out.get("missing_ingredients") or out.get("missing"),
                    prompt_text=prompt_text,
                    keep_basics=False,
                    preserve_prompt_basics=True,
                )
                dish_name = str(out.get("dish_name") or out.get("title") or cur.get("title") or "Planned Dish").strip()[:120]
                notes = str(out.get("notes") or out.get("steps") or "").strip()[:800]
                return self._json({
                    "dish_name": dish_name,
                    "fridge_item_ids": matched_ids,
                    "uses": uses,
                    "missing_ingredients": missing,
                    "notes": notes,
                    "source": "ai",
                })
            return self._json(_local_cook_plan_assist(inv_rows, prompt_text, cur))
        if path == "/api/cook-plan":
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            title = str(d.get("title") or "").strip()[:120]
            if not title:
                return self._json({"error": "title required"}, 400)
            target_date = _valid_target_date(d.get("target_date"))
            if target_date is None:
                return self._json({"error": "invalid target_date (use YYYY-MM-DD)"}, 400)
            raw_ids = d.get("fridge_item_ids") if isinstance(d.get("fridge_item_ids"), list) else []
            raw_uses = d.get("uses") if isinstance(d.get("uses"), list) else []
            raw_missing = d.get("missing") if isinstance(d.get("missing"), list) else (
                d.get("missing_ingredients") if isinstance(d.get("missing_ingredients"), list) else [])
            keep_basics = bool(d.get("keep_basics"))
            steps = str(d.get("steps") if d.get("steps") is not None else (d.get("notes") or "")).strip()[:800]
            cuisine = str(d.get("cuisine") or "any").strip()[:30] or "any"
            meal_style = str(d.get("meal_style") or "any").strip().lower()
            if meal_style not in COOK_STYLE_LABELS:
                meal_style = "any"
            diet = str(d.get("diet") or "none").strip().lower()
            if diet not in COOK_DIET_LABELS:
                diet = "none"
            priority = 1 if d.get("priority") else 0
            created = _now().strftime("%Y-%m-%d %H:%M")
            with db() as conn:
                inv_rows = conn.execute(
                    "SELECT id, name, qty, unit, location, expiry, kind FROM items "
                    "ORDER BY (expiry=''), expiry, name COLLATE NOCASE"
                ).fetchall()
                matched_ids, uses, missing = _reconcile_plan_ingredients(
                    inv_rows, raw_ids=raw_ids, raw_uses=raw_uses, raw_missing=raw_missing,
                    keep_basics=keep_basics,
                )
                cur = conn.execute(
                    "INSERT INTO cook_plan (title, uses_json, missing_json, steps, "
                    "cuisine, meal_style, diet, priority, created, target_date, item_ids_json) "
                    "VALUES (?,?,?,?,?,?,?,?,?,?,?)",
                    (title, json.dumps(uses), json.dumps(missing), steps,
                     cuisine, meal_style, diet, priority, created,
                     target_date, json.dumps(matched_ids)))
                conn.commit()
                row = conn.execute("SELECT * FROM cook_plan WHERE id=?", (cur.lastrowid,)).fetchone()
            return self._json(_serialize_cook_plan(row), 201)
        if path == "/api/staples":
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            name = str(d.get("name") or "").strip()[:100]
            if not name:
                return self._json({"error": "name required"}, 400)
            try:
                min_qty = float(d.get("min_qty") if d.get("min_qty") is not None else 1)
            except (TypeError, ValueError):
                min_qty = 1.0
            if not math.isfinite(min_qty) or min_qty < 0 or min_qty > 100000:
                min_qty = 1.0
            with db() as conn:
                conn.execute(
                    "INSERT INTO staples (name, min_qty, unit) VALUES (?,?,?) "
                    "ON CONFLICT(name) DO UPDATE SET min_qty=excluded.min_qty, unit=excluded.unit",
                    (name, min_qty, str(d.get("unit") or "")[:20]))
                conn.commit()
            _check_staples()
            return self._json({"ok": True})
        if path == "/api/receipt/photo":
            if not self._scan_allowed():
                return self._json({"error": "Too many scans. Wait a few minutes."}, 429)
            d = self._body_big()
            if d is None:
                return self._json({"error": "image too large"}, 413)
            try:
                img = base64.b64decode(str(d.get("image") or ""), validate=True)
            except Exception:
                return self._json({"error": "invalid image"}, 400)
            if not _image_ok(img):
                return self._json({"error": "JPEG or PNG only"}, 400)
            ai_cands = _ai_receipt_candidates(img)
            if ai_cands:
                with db() as conn:
                    learned = {r["original"].lower(): r["display"] for r in
                               conn.execute("SELECT * FROM learned_names")}
                for it in ai_cands:
                    it["name"] = learned.get(it["name"].lower(), it["name"])
                return self._json({"items": ai_cands, "text": "", "source": "ai"})
            if not shutil.which("tesseract"):
                return self._json(
                    {"error": "No AI key and OCR not installed: sudo apt install -y tesseract-ocr"}, 501)
            try:
                proc = _run_ocr(
                    ["tesseract", "stdin", "stdout", "--oem", "1", "--psm", "6",
                     "-c", "preserve_interword_spaces=1"], img, 60)
            except subprocess.TimeoutExpired:
                return self._json({"error": "OCR timed out, try a clearer photo"}, 504)
            text = proc.stdout.decode("utf-8", "replace")
            found = parse_receipt(text)
            with db() as conn:
                learned = {r["original"].lower(): r["display"] for r in
                           conn.execute("SELECT * FROM learned_names")}
            for it in found:
                it["original"] = it["name"]
                if it["name"].lower() in learned:
                    it["name"] = learned[it["name"].lower()]
            return self._json({"items": found, "text": text})
        if path == "/api/receipt/parse":
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            found = parse_receipt(str(d.get("text") or "")[:20000])
            with db() as conn:
                learned = {r["original"].lower(): r["display"] for r in
                           conn.execute("SELECT * FROM learned_names")}
            for it in found:
                it["original"] = it["name"]
                if it["name"].lower() in learned:
                    it["name"] = learned[it["name"].lower()]
            return self._json({"items": found})
        if path == "/api/receipt/confirm":
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            raw = d.get("items") if isinstance(d, dict) else None
            if not isinstance(raw, list) or len(raw) > MAX_BATCH:
                return self._json({"error": "items list required"}, 400)
            rows, skipped = [], 0
            for entry in raw:
                row = _parse_item(entry)
                if row is None:
                    skipped += 1
                else:
                    rows.append((row, entry))
            ids = []
            with db() as conn:
                for row, entry in rows:
                    cur = conn.execute(
                        "INSERT INTO items (name, qty, unit, location, expiry, added, kind) VALUES (?,?,?,?,?,?,?)",
                        row)
                    ids.append(cur.lastrowid)
                    original = str(entry.get("original") or "").strip()
                    if original and original.lower() != row[0].lower():
                        conn.execute(
                            "INSERT INTO learned_names (original, display) VALUES (?,?) "
                            "ON CONFLICT(original) DO UPDATE SET display=excluded.display",
                            (original[:100], row[0]))
                conn.commit()
            for _iid, (_row, _e) in zip(ids, rows):
                _maybe_ai_icon(_iid, _row[0])
            return self._json({"ids": ids, "count": len(ids), "skipped": skipped}, 201)
        if path == "/api/push/subscribe":
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            keys = d.get("keys") or {}
            endpoint = str(d.get("endpoint") or "")
            p256dh = str(keys.get("p256dh") or "")
            auth = str(keys.get("auth") or "")
            host = (urlparse(endpoint).hostname or "").lower()
            allowed = host.endswith((".push.apple.com",
                                      ".push.services.mozilla.com",
                                      ".notify.windows.com")) or host in (
                "web.push.apple.com", "fcm.googleapis.com")
            try:
                keys_ok = len(_b64u_dec(p256dh)) == 65 and len(_b64u_dec(auth)) == 16
            except Exception:
                keys_ok = False
            if not endpoint.startswith("https://") or not allowed or not keys_ok:
                return self._json({"error": "invalid subscription"}, 400)
            with db() as conn:
                if conn.execute("SELECT COUNT(*) FROM push_subs").fetchone()[0] >= 20:
                    conn.execute("DELETE FROM push_subs WHERE endpoint IN "
                                 "(SELECT endpoint FROM push_subs ORDER BY created LIMIT 1)")
                conn.execute(
                    "INSERT INTO push_subs (endpoint, p256dh, auth, created) VALUES (?,?,?,?) "
                    "ON CONFLICT(endpoint) DO UPDATE SET p256dh=excluded.p256dh, auth=excluded.auth",
                    (endpoint[:1000], p256dh[:200], auth[:100], _today().isoformat()))
                conn.commit()
            return self._json({"ok": True}, 201)
        if path == "/api/notify/test":
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            try:
                sent = _notify_expiring(force=True)
            except ImportError:
                return self._json({"error": "Install python3-cryptography on the Pi first."}, 501)
            return self._json({"ok": True, "sent": sent})
        if path == "/api/settings":
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            allowed = {}
            if isinstance(d.get("accent"), str) and len(d["accent"]) == 7 and d["accent"].startswith("#"):
                try:
                    int(d["accent"][1:], 16); allowed["accent"] = d["accent"]
                except ValueError:
                    pass
            if d.get("timezone") in TIMEZONES:
                allowed["timezone"] = d["timezone"]
            if "dim" in d:
                try:
                    allowed["dim"] = str(max(0, min(90, int(float(d["dim"])))))
                except (TypeError, ValueError):
                    pass
            if "door_note" in d and isinstance(d["door_note"], str):
                allowed["door_note"] = re.sub(r"\s+", " ", d["door_note"]).strip()[:120]
            global _tz_cache
            if "timezone" in allowed:
                _tz_cache = allowed["timezone"]
            with db() as conn:
                for k, v in allowed.items():
                    conn.execute("INSERT INTO settings (key, value) VALUES (?,?) "
                                 "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (k, v))
                conn.commit()
            return self._json({"ok": True, "saved": allowed})
        if path in ("/api/background", "/api/door-photo") or path.startswith("/api/magnet/"):
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            try:
                n = int(self.headers.get("Content-Length") or 0)
            except ValueError:
                n = -1
            if n <= 0 or n > 4 * 1024 * 1024:
                return self._json({"error": "image must be under 4 MB"}, 413)
            data = self._read(n)
            if data[:3] == b"\xff\xd8\xff":
                ext = ".jpg"
            elif data[:8] == b"\x89PNG\r\n\x1a\n":
                ext = ".png"
            elif data[:4] == b"RIFF" and data[8:12] == b"WEBP":
                ext = ".webp"
            else:
                return self._json({"error": "not a JPEG, PNG, or WebP image"}, 400)
            if not _image_ok(data):
                return self._json({"error": "image dimensions unreasonable"}, 400)
            if path.startswith("/api/magnet/"):
                try:
                    slot = int(path.rsplit("/", 1)[1])
                except ValueError:
                    return self._json({"error": "bad slot"}, 400)
                if slot < 0 or slot > 5:
                    return self._json({"error": "bad slot"}, 400)
                stem = f"magnet-{slot}"
            else:
                stem = "door" if path == "/api/door-photo" else "background"
            for old_ext in BG_EXTS:
                old = os.path.join(HERE, stem + old_ext)
                if os.path.exists(old):
                    os.remove(old)
            tmp = os.path.join(HERE, f"{stem}.tmp{os.getpid()}-{threading.get_ident()}")
            with open(tmp, "wb") as f:
                f.write(data)
            os.replace(tmp, os.path.join(HERE, stem + ext))
            return self._json({"ok": True, "bytes": len(data)}, 201)
        if path == "/api/password":
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            global PASSWORD
            if os.environ.get("FRIDGE_PASSWORD"):
                return self._json({"error": "password is set by environment variable"}, 400)
            stamp = self._take_attempt()
            if stamp is None:
                return self._json({"error": "Too many tries. Wait 5 minutes."}, 429)
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            current = str(d.get("current") or "")
            new = str(d.get("new") or "").strip()
            if not PASSWORD or not hmac.compare_digest(current.encode(), PASSWORD.encode()):
                time.sleep(1)
                return self._json({"error": "Current password is wrong."}, 401)
            self._release_attempt(stamp)
            if len(new) < 8 or len(new) > 200:
                return self._json({"error": "New password must be 8-200 characters."}, 400)
            tmp = os.path.join(HERE, "password.txt.tmp")
            fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
            with os.fdopen(fd, "w") as f:
                f.write(new)
                f.flush()
                os.fsync(f.fileno())
            os.replace(tmp, os.path.join(HERE, "password.txt"))
            PASSWORD = new
            return self._json({"ok": True})
        if path == "/api/notes":
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            text = re.sub(r"\s+", " ", str(d.get("text") or "")).strip()[:1000]
            if not text:
                return self._json({"error": "note text required"}, 400)
            author = re.sub(r"\s+", " ", str(d.get("author") or "")).strip()[:40]
            created = _now().strftime("%Y-%m-%d %H:%M")
            with db() as conn:
                cur = conn.execute(
                    "INSERT INTO notes (text, author, created) VALUES (?,?,?)",
                    (text, author, created),
                )
                conn.execute(
                    "DELETE FROM notes WHERE id NOT IN "
                    "(SELECT id FROM notes ORDER BY id DESC LIMIT 200)"
                )
                conn.commit()
            return self._json({"id": cur.lastrowid, "text": text,
                               "author": author, "created": created}, 201)
        if path == "/api/presets":
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            row = _parse_preset(d)
            if row is None:
                return self._json({"error": "name required"}, 400)
            with db() as conn:
                conn.execute(
                    """INSERT INTO presets (name, qty, unit, location, expiry_days, kind)
                       VALUES (?,?,?,?,?,?)
                       ON CONFLICT(name) DO UPDATE SET qty=excluded.qty,
                         unit=excluded.unit, location=excluded.location,
                         expiry_days=excluded.expiry_days, kind=excluded.kind""", row)
                conn.commit()
            return self._json({"ok": True}, 201)
        if path == "/api/shopping":
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            row = _parse_preset(d)
            if row is None:
                return self._json({"error": "name required"}, 400)
            with db() as conn:
                cur = conn.execute(
                    "INSERT INTO shopping (name, qty, unit, added) VALUES (?,?,?,?)",
                    (row[0], row[1], row[2], _today().isoformat()))
                conn.commit()
            return self._json({"id": cur.lastrowid}, 201)
        parts = path.strip("/").split("/")
        if len(parts) == 4 and parts[:2] == ["api", "cook-plan"] and parts[2].isdigit() and parts[3] == "cooked":
            d = self._body() if int(self.headers.get("Content-Length") or "0") > 0 else {}
            if d is None:
                return self._json({"error": "request too large"}, 413)
            cp_id = int(parts[2])
            keep = bool(d.get("keep")) if isinstance(d, dict) else False
            with db() as conn:
                conn.execute("BEGIN IMMEDIATE")
                cp = conn.execute("SELECT * FROM cook_plan WHERE id=?", (cp_id,)).fetchone()
                if cp is None:
                    conn.rollback()
                    return self._json({"error": "not found"}, 404)
                _deduct_or_release_cp_items(conn, cp, cooked=True)
                if keep:
                    conn.execute(
                        "UPDATE cook_plan SET item_id=NULL, planned_qty=0, item_ids_json='[]', "
                        "item_qtys_json='{}', target_date='', priority=0 WHERE id=?",
                        (cp_id,))
                    updated = conn.execute("SELECT * FROM cook_plan WHERE id=?", (cp_id,)).fetchone()
                else:
                    conn.execute("DELETE FROM cook_plan WHERE id=?", (cp_id,))
                    updated = None
                conn.commit()
            _check_staples()
            res = {"ok": True, "kept": keep}
            if updated is not None:
                res["plan"] = _serialize_cook_plan(updated)
            return self._json(res)
        if len(parts) == 4 and parts[:2] == ["api", "items"] and parts[2].isdigit() and parts[3] == "plan":
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            item_id = int(parts[2])
            clear_flag = bool(d.get("clear"))
            try:
                add_qty = 0.0 if clear_flag else float(d.get("qty", 0))
            except (TypeError, ValueError):
                return self._json({"error": "invalid quantity"}, 400)
            if not math.isfinite(add_qty) or add_qty < 0 or add_qty > MAX_QTY:
                return self._json({"error": "invalid quantity"}, 400)
            target_cp_id = None
            if d.get("cook_plan_id") is not None and str(d.get("cook_plan_id")).strip():
                try:
                    target_cp_id = int(d["cook_plan_id"])
                except (TypeError, ValueError):
                    return self._json({"error": "invalid cook_plan_id"}, 400)
            create_new = bool(d.get("create_new"))
            new_title = str(d.get("new_title") or "").strip()[:120]
            if new_title:
                create_new = True
            with db() as conn:
                conn.execute("BEGIN IMMEDIATE")
                row = conn.execute("SELECT * FROM items WHERE id=?", (item_id,)).fetchone()
                if row is None:
                    conn.rollback()
                    return self._json({"error": "not found"}, 404)
                total = max(0.0, float(row["qty"] or 0))
                cur_p = min(total, max(0.0, float(row["planned_qty"] or 0)))
                if clear_flag or add_qty == 0:
                    conn.execute("UPDATE items SET planned_qty=0 WHERE id=?", (item_id,))
                    for cp_r in conn.execute("SELECT * FROM cook_plan").fetchall():
                        qmap = _cp_item_qtys(cp_r)
                        ser_r = _serialize_cook_plan(cp_r)
                        ids_r = list(ser_r["fridge_item_ids"])
                        if item_id in qmap or cp_r["item_id"] == item_id or item_id in ids_r:
                            qmap.pop(item_id, None)
                            ids_r = [x for x in ids_r if x != item_id]
                            if cp_r["item_id"] == item_id and not qmap and not ids_r and cp_r["title"] == row["name"]:
                                conn.execute("DELETE FROM cook_plan WHERE id=?", (cp_r["id"],))
                            else:
                                if qmap:
                                    new_legacy_id, new_legacy_pq = next(iter(qmap.items()))
                                else:
                                    new_legacy_id, new_legacy_pq = (None, 0.0)
                                conn.execute(
                                    "UPDATE cook_plan SET item_id=?, planned_qty=?, item_ids_json=?, "
                                    "item_qtys_json=? WHERE id=?",
                                    (new_legacy_id, new_legacy_pq, json.dumps(ids_r),
                                     json.dumps({str(k): v for k, v in qmap.items()}), cp_r["id"]))
                    conn.commit()
                    return self._json({"ok": True, "item_id": item_id, "qty": total,
                                       "planned_qty": 0.0, "free_qty": total, "unit": row["unit"]})
                rem = round(max(0.0, total - cur_p), 6)
                if add_qty > rem + 1e-6:
                    conn.rollback()
                    return self._json({"error": f"Only {rem:g} available to add"}, 400)
                new_p = round(min(total, cur_p + add_qty), 6)
                conn.execute("UPDATE items SET planned_qty=? WHERE id=?", (new_p, item_id))
                unit = row["unit"] or ""
                add_qty_label = f"{add_qty:g}" + (f" {unit}" if unit else "")
                if target_cp_id is not None:
                    existing_cp = conn.execute("SELECT * FROM cook_plan WHERE id=?", (target_cp_id,)).fetchone()
                    if existing_cp is None:
                        conn.rollback()
                        return self._json({"error": "cook plan not found"}, 404)
                    ser = _serialize_cook_plan(existing_cp)
                    ids_list = list(ser["fridge_item_ids"])
                    if item_id not in ids_list:
                        ids_list.append(item_id)
                    qmap = _cp_item_qtys(existing_cp)
                    plan_item_qty = round(qmap.get(item_id, 0.0) + add_qty, 6)
                    qmap[item_id] = plan_item_qty
                    plan_qty_label = f"{plan_item_qty:g}" + (f" {unit}" if unit else "")
                    uses_list = [u for u in ser["uses"]
                                 if not str(u or "").strip().lower().startswith(row["name"].lower() + " (")
                                 and str(u or "").strip().lower() != row["name"].lower()]
                    uses_list.append(f"{row['name']} ({plan_qty_label})")
                    leg_id = existing_cp["item_id"] if existing_cp["item_id"] is not None else item_id
                    leg_pq = plan_item_qty if leg_id == item_id else float(existing_cp["planned_qty"] or 0)
                    conn.execute(
                        "UPDATE cook_plan SET uses_json=?, item_ids_json=?, item_qtys_json=?, "
                        "item_id=?, planned_qty=? WHERE id=?",
                        (json.dumps(uses_list), json.dumps(ids_list),
                         json.dumps({str(k): v for k, v in qmap.items()}),
                         leg_id, leg_pq, target_cp_id))
                    cp_id = target_cp_id
                    plan_title = existing_cp["title"]
                elif create_new:
                    plan_title = new_title or row["name"]
                    uses_json = json.dumps([f"{row['name']} ({add_qty_label})"])
                    cur = conn.execute(
                        "INSERT INTO cook_plan (title, uses_json, missing_json, steps, "
                        "cuisine, meal_style, diet, priority, created, item_id, planned_qty, item_ids_json, item_qtys_json) "
                        "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
                        (plan_title, uses_json, "[]",
                         f"Planned {add_qty_label} of {row['name']} from {row['location']}.",
                         "any", "any", "none", 0, _now().strftime("%Y-%m-%d %H:%M"),
                         item_id, add_qty, json.dumps([item_id]), json.dumps({str(item_id): add_qty})))
                    cp_id = cur.lastrowid
                else:
                    qty_label = f"{new_p:g}" + (f" {unit}" if unit else "")
                    uses_json = json.dumps([f"{row['name']} ({qty_label})"])
                    existing = conn.execute(
                        "SELECT id, title FROM cook_plan WHERE item_id=? ORDER BY id DESC LIMIT 1",
                        (item_id,)).fetchone()
                    if existing:
                        conn.execute(
                            "UPDATE cook_plan SET uses_json=?, planned_qty=?, item_ids_json=?, item_qtys_json=? WHERE id=?",
                            (uses_json, new_p, json.dumps([item_id]), json.dumps({str(item_id): new_p}), existing["id"]))
                        cp_id = existing["id"]
                        plan_title = existing["title"]
                    else:
                        plan_title = row["name"]
                        cur = conn.execute(
                            "INSERT INTO cook_plan (title, uses_json, missing_json, steps, "
                            "cuisine, meal_style, diet, priority, created, item_id, planned_qty, item_ids_json, item_qtys_json) "
                            "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
                            (plan_title, uses_json, "[]",
                             f"Planned {qty_label} from {row['location']}.",
                             "any", "any", "none", 0, _now().strftime("%Y-%m-%d %H:%M"),
                             item_id, new_p, json.dumps([item_id]), json.dumps({str(item_id): new_p})))
                        cp_id = cur.lastrowid
                conn.commit()
            return self._json({
                "ok": True, "item_id": item_id, "qty": total,
                "planned_qty": new_p, "free_qty": round(max(0.0, total - new_p), 6),
                "unit": unit, "cook_plan_id": cp_id, "plan_title": plan_title,
            })
        if len(parts) == 4 and parts[:2] == ["api", "shopping"] and parts[2].isdigit() and parts[3] == "bought":
            body = self._body() if int(self.headers.get("Content-Length") or "0") > 0 else {}
            if body is None:
                return self._json({"error": "request too large"}, 413)
            chosen_loc = str(body.get("location") or "").strip() if isinstance(body, dict) else ""
            if chosen_loc and chosen_loc not in LOCATIONS:
                return self._json({"error": "invalid fridge compartment"}, 400)
            with db() as conn:
                conn.execute("BEGIN IMMEDIATE")
                row = conn.execute("SELECT * FROM shopping WHERE id=?", (int(parts[2]),)).fetchone()
                if row is None:
                    conn.rollback()
                    return self._json({"error": "not found"}, 404)
                location, expiry_days, def_unit, kind = _default_bought_location(conn, row["name"])
                if chosen_loc:
                    location = chosen_loc
                unit = row["unit"] or def_unit
                expiry = (_today() + timedelta(days=expiry_days)).isoformat() \
                    if expiry_days else ""
                cur = conn.execute(
                    "INSERT INTO items (name, qty, unit, location, expiry, added, kind) VALUES (?,?,?,?,?,?,?)",
                    (row["name"], row["qty"], unit, location, expiry,
                     _today().isoformat(), kind))
                conn.execute("DELETE FROM shopping WHERE id=?", (int(parts[2]),))
                conn.commit()
            _maybe_ai_icon(cur.lastrowid, row["name"])
            return self._json({"id": cur.lastrowid, "name": row["name"],
                               "qty": row["qty"], "unit": unit,
                               "location": location, "expiry": expiry,
                               "kind": kind}, 201)
        if path != "/api/items":
            return self._json({"error": "not found"}, 404)
        d = self._body(allow_list=True)
        if d is None:
            return self._json({"error": "request too large"}, 413)
        if isinstance(d, list):
            if len(d) > MAX_BATCH:
                return self._json({"error": f"max {MAX_BATCH} items per batch"}, 400)
            rows = [r for r in (_parse_item(i) for i in d) if r is not None]
            skipped = len(d) - len(rows)
            if not rows:
                return self._json({"error": "at least one valid item required",
                                   "skipped": skipped}, 400)
            ids = []
            with db() as conn:
                for row in rows:
                    cur = conn.execute(
                        "INSERT INTO items (name, qty, unit, location, expiry, added, kind) VALUES (?,?,?,?,?,?,?)",
                        row)
                    ids.append((cur.lastrowid, row[0]))
                conn.commit()
            for _iid, _nm in ids:
                _maybe_ai_icon(_iid, _nm)
            ids = [i for i, _ in ids]
            return self._json({"ids": ids, "count": len(ids),
                               "skipped": skipped}, 201)
        row = _parse_item(d)
        if row is None:
            return self._json({"error": "name required"}, 400)
        with db() as conn:
            cur = conn.execute(
                "INSERT INTO items (name, qty, unit, location, expiry, added, kind) VALUES (?,?,?,?,?,?,?)",
                row)
            conn.commit()
        _maybe_ai_icon(cur.lastrowid, row[0])
        self._json({"id": cur.lastrowid}, 201)

    def _do_login(self):
        self._req_actor = "Login"
        stamp = self._take_attempt()
        if stamp is None:
            self._req_actor = "Login (rate-limited)"
            return self._login("Too many tries. Wait 5 minutes.")
        try:
            n = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            n = -1
        if n < 0 or n > MAX_BODY:
            self._req_actor = "Login (too large)"
            return self._login("Request too large.")
        form = parse_qs(self._read(n).decode(errors="replace"))
        given = (form.get("password") or [""])[0]
        if PASSWORD and hmac.compare_digest(given.encode(), PASSWORD.encode()):
            self._release_attempt(stamp)
            self._req_actor = "Login OK"
            exp = int(time.time()) + COOKIE_DAYS * 86400
            cookie = (f"fridge_auth={exp}.{_token(exp)}; Path=/; "
                      f"Max-Age={COOKIE_DAYS * 86400}; HttpOnly; SameSite=Lax"
                      + ("; Secure" if (self.headers.get("X-Forwarded-Proto") == "https"
                                         or (self.headers.get("Host") or "").endswith(".ts.net")) else ""))
            self._headers(303, "text/plain", 0,
                          {"Location": "/", "Set-Cookie": cookie})
            return
        self._req_actor = "Login Failed"
        time.sleep(1)
        return self._login("Wrong password.")

    def do_PATCH(self):
        if not self._authed():
            return self._json({"error": "login required"}, 401)
        parts = urlparse(self.path).path.strip("/").split("/")
        if len(parts) == 3 and parts[:2] == ["api", "cook-plan"] and parts[2].isdigit():
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            cp_id = int(parts[2])
            with db() as conn:
                conn.execute("BEGIN IMMEDIATE")
                row = conn.execute("SELECT * FROM cook_plan WHERE id=?", (cp_id,)).fetchone()
                if row is None:
                    conn.rollback()
                    return self._json({"error": "not found"}, 404)
                cur_cp = _serialize_cook_plan(row)
                edit_keys = {"title", "target_date", "fridge_item_ids", "uses", "missing",
                             "missing_ingredients", "steps", "notes", "cuisine", "meal_style",
                             "diet", "add_ingredient", "add_fridge_item_id"}
                if not any(k in d for k in edit_keys):
                    prio = (1 if d["priority"] else 0) if "priority" in d else (0 if cur_cp["priority"] else 1)
                    conn.execute("UPDATE cook_plan SET priority=? WHERE id=?", (prio, cp_id))
                    conn.commit()
                    return self._json({"ok": True, "priority": prio})
                title = str(d.get("title") if "title" in d else cur_cp["title"]).strip()[:120]
                if not title:
                    conn.rollback()
                    return self._json({"error": "title required"}, 400)
                if "target_date" in d:
                    target_date = _valid_target_date(d.get("target_date"))
                    if target_date is None:
                        conn.rollback()
                        return self._json({"error": "invalid target_date (use YYYY-MM-DD)"}, 400)
                else:
                    target_date = cur_cp["target_date"]
                inv_rows = conn.execute(
                    "SELECT id, name, qty, unit, location, expiry, kind FROM items "
                    "ORDER BY (expiry=''), expiry, name COLLATE NOCASE"
                ).fetchall()
                raw_ids = list(d["fridge_item_ids"]) if isinstance(d.get("fridge_item_ids"), list) else list(cur_cp["fridge_item_ids"])
                raw_uses = list(d["uses"]) if isinstance(d.get("uses"), list) else ([] if "fridge_item_ids" in d else list(cur_cp["uses"]))
                if isinstance(d.get("missing"), list):
                    raw_missing = list(d["missing"])
                elif isinstance(d.get("missing_ingredients"), list):
                    raw_missing = list(d["missing_ingredients"])
                else:
                    raw_missing = list(cur_cp["missing"])
                matched_fridge_name = ""
                if "add_fridge_item_id" in d:
                    try:
                        aid = int(d["add_fridge_item_id"])
                        if aid not in raw_ids:
                            raw_ids.append(aid)
                    except (TypeError, ValueError):
                        pass
                if "add_ingredient" in d:
                    add_txt = str(d.get("add_ingredient") or "").strip()[:60]
                    if add_txt:
                        hit = _match_fridge_item(add_txt, inv_rows)
                        if hit is not None:
                            if int(hit["id"]) not in raw_ids:
                                raw_ids.append(int(hit["id"]))
                            matched_fridge_name = hit["name"]
                        else:
                            raw_missing.append(add_txt)
                keep_basics = bool(d.get("keep_basics", True))
                matched_ids, uses, missing = _reconcile_plan_ingredients(
                    inv_rows, raw_ids=raw_ids, raw_uses=raw_uses, raw_missing=raw_missing,
                    keep_basics=keep_basics,
                )
                matched_set = set(matched_ids)
                qmap = _cp_item_qtys(row)
                for iid, pq in list(qmap.items()):
                    if iid not in matched_set:
                        qmap.pop(iid, None)
                        conn.execute(
                            "UPDATE items SET planned_qty = MAX(0, planned_qty - ?) WHERE id=?",
                            (pq, iid))
                if qmap:
                    new_leg_id, new_leg_pq = next(iter(qmap.items()))
                else:
                    new_leg_id, new_leg_pq = (None, 0.0)
                new_qmap_json = json.dumps({str(k): v for k, v in qmap.items()})
                steps = str(
                    d["steps"] if "steps" in d else (d["notes"] if "notes" in d else cur_cp["steps"])
                ).strip()[:800]
                cuisine = str(d.get("cuisine") if "cuisine" in d else cur_cp["cuisine"]).strip()[:30] or "any"
                meal_style = str(d.get("meal_style") if "meal_style" in d else cur_cp["meal_style"]).strip().lower()
                if meal_style not in COOK_STYLE_LABELS:
                    meal_style = cur_cp["meal_style"]
                diet = str(d.get("diet") if "diet" in d else cur_cp["diet"]).strip().lower()
                if diet not in COOK_DIET_LABELS:
                    diet = cur_cp["diet"]
                prio = (1 if d["priority"] else 0) if "priority" in d else cur_cp["priority"]
                conn.execute(
                    "UPDATE cook_plan SET title=?, target_date=?, item_ids_json=?, uses_json=?, "
                    "missing_json=?, steps=?, cuisine=?, meal_style=?, diet=?, priority=?, "
                    "item_id=?, planned_qty=?, item_qtys_json=? WHERE id=?",
                    (title, target_date, json.dumps(matched_ids), json.dumps(uses),
                     json.dumps(missing), steps, cuisine, meal_style, diet, prio,
                     new_leg_id, new_leg_pq, new_qmap_json, cp_id))
                conn.commit()
                updated = conn.execute("SELECT * FROM cook_plan WHERE id=?", (cp_id,)).fetchone()
            res = _serialize_cook_plan(updated)
            res["ok"] = True
            if matched_fridge_name:
                res["matched_fridge"] = matched_fridge_name
            return self._json(res)
        if len(parts) == 3 and parts[:2] == ["api", "shopping"] and parts[2].isdigit():
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            shop_id = int(parts[2])
            with db() as conn:
                row = conn.execute("SELECT * FROM shopping WHERE id=?", (shop_id,)).fetchone()
                if row is None:
                    return self._json({"error": "not found"}, 404)
                if "name" in d:
                    if not isinstance(d["name"], str):
                        return self._json({"error": "name must be a string"}, 400)
                    name = d["name"].strip()[:100]
                    if not name:
                        return self._json({"error": "name required"}, 400)
                else:
                    name = row["name"]
                if "unit" in d:
                    if not isinstance(d["unit"], str):
                        return self._json({"error": "unit must be a string"}, 400)
                    unit = d["unit"].strip()[:20]
                else:
                    unit = row["unit"]
                if "qty" in d:
                    if isinstance(d["qty"], bool):
                        return self._json({"error": "invalid quantity"}, 400)
                    try:
                        qty = float(d["qty"])
                    except (TypeError, ValueError):
                        return self._json({"error": "invalid quantity"}, 400)
                    if not math.isfinite(qty) or qty <= 0 or qty > MAX_QTY:
                        return self._json({"error": "invalid quantity"}, 400)
                elif "delta" in d:
                    if isinstance(d["delta"], bool):
                        return self._json({"error": "invalid delta"}, 400)
                    try:
                        delta = float(d["delta"])
                    except (TypeError, ValueError):
                        return self._json({"error": "invalid delta"}, 400)
                    if not math.isfinite(delta) or abs(delta) > MAX_QTY:
                        return self._json({"error": "invalid delta"}, 400)
                    qty = round(max(0.1, min(MAX_QTY, float(row["qty"] or 1) + delta)), 6)
                else:
                    qty = float(row["qty"] or 1)
                conn.execute("UPDATE shopping SET name=?, qty=?, unit=? WHERE id=?",
                             (name, qty, unit, shop_id))
                conn.commit()
                def_loc = _default_bought_location(conn, name)[0]
            return self._json({
                "ok": True, "id": shop_id, "name": name, "qty": qty, "unit": unit,
                "section": _section(name), "default_location": def_loc,
            })
        if len(parts) != 3 or parts[:2] != ["api", "items"] or not parts[2].isdigit():
            return self._json({"error": "not found"}, 404)
        d = self._body()
        if d is None:
            return self._json({"error": "request too large"}, 413)
        if "name" in d:
            row = _parse_item(d)
            if row is None:
                return self._json({"error": "name required"}, 400)
            with db() as conn:
                cur = conn.execute(
                    "UPDATE items SET name=?, qty=?, unit=?, location=?, expiry=?, kind=?, "
                    "planned_qty=MIN(planned_qty, ?) WHERE id=?",
                    row[:5] + (row[6], row[1], int(parts[2])))
                conn.commit()
            if cur.rowcount == 0:
                return self._json({"error": "not found"}, 404)
            return self._json({"ok": True})
        if "location" in d and "delta" not in d:
            loc = str(d.get("location") or "").strip()
            if loc not in LOCATIONS:
                return self._json({"error": "invalid fridge compartment"}, 400)
            with db() as conn:
                cur = conn.execute("UPDATE items SET location=? WHERE id=?",
                                   (loc, int(parts[2])))
                conn.commit()
            if cur.rowcount == 0:
                return self._json({"error": "not found"}, 404)
            return self._json({"ok": True, "location": loc})
        try:
            delta = float(d.get("delta", 0))
            if not math.isfinite(delta) or abs(delta) > MAX_QTY:
                delta = 0.0
        except (TypeError, ValueError):
            delta = 0.0
        with db() as conn:
            conn.execute(
                "UPDATE items SET qty = MIN(MAX(qty + ?, 0), ?), "
                "planned_qty = MIN(planned_qty, MIN(MAX(qty + ?, 0), ?)) WHERE id = ?",
                (delta, MAX_QTY, delta, MAX_QTY, int(parts[2])))
            conn.commit()
        _check_staples()
        self._json({"ok": True})

    def do_DELETE(self):
        if not self._authed():
            return self._json({"error": "login required"}, 401)
        parts = urlparse(self.path).path.strip("/").split("/")
        if parts == ["api", "background"]:
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            bg = _bg_path()
            if bg is not None:
                os.remove(bg)
            return self._json({"ok": True})
        if parts == ["api", "door-photo"]:
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            door = _door_path()
            if door is not None:
                os.remove(door)
            return self._json({"ok": True})
        if len(parts) == 3 and parts[:2] == ["api", "magnet"] and parts[2].isdigit():
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            slot = int(parts[2])
            if slot < 0 or slot > 5:
                return self._json({"error": "bad slot"}, 400)
            for ext in BG_EXTS:
                p = os.path.join(HERE, f"magnet-{slot}{ext}")
                if os.path.exists(p):
                    os.remove(p)
            return self._json({"ok": True})
        if parts == ["api", "logs"]:
            if not self._cookie_authed():
                return self._json({"error": "login required"}, 403)
            with db() as conn:
                conn.execute("DELETE FROM api_logs")
                conn.commit()
            return self._json({"ok": True})
        if len(parts) == 3 and parts[:2] == ["api", "cook-plan"] and parts[2].isdigit():
            cooked = (parse_qs(urlparse(self.path).query).get("cooked") or ["0"])[0] == "1"
            with db() as conn:
                conn.execute("BEGIN IMMEDIATE")
                cp = conn.execute("SELECT * FROM cook_plan WHERE id=?", (int(parts[2]),)).fetchone()
                if cp:
                    _deduct_or_release_cp_items(conn, cp, cooked=cooked)
                conn.execute("DELETE FROM cook_plan WHERE id=?", (int(parts[2]),))
                conn.commit()
            if cooked:
                _check_staples()
            return self._json({"ok": True})
        if len(parts) == 3 and parts[:2] in (["api", "presets"], ["api", "shopping"], ["api", "staples"], ["api", "notes"]) and parts[2].isdigit():
            table = {"presets": "presets", "shopping": "shopping", "staples": "staples", "notes": "notes"}[parts[1]]
            with db() as conn:
                conn.execute(f"DELETE FROM {table} WHERE id = ?", (int(parts[2]),))
                conn.commit()
            return self._json({"ok": True})
        if len(parts) != 3 or parts[:2] != ["api", "items"] or not parts[2].isdigit():
            return self._json({"error": "not found"}, 404)
        reason = (parse_qs(urlparse(self.path).query).get("reason") or ["used_up"])[0]
        if reason not in ("used_up", "zero", "manual", "expired"):
            reason = "used_up"
        with db() as conn:
            row = conn.execute("SELECT * FROM items WHERE id = ?",
                               (int(parts[2]),)).fetchone()
            if row:
                today = _today().isoformat()
                wasted = 1 if reason == "expired" or (row["expiry"] and row["expiry"] < today) else 0
                conn.execute(
                    "INSERT INTO history (name, qty, unit, location, expiry, added,"
                    " removed, reason, wasted, canonical, kind) VALUES (?,?,?,?,?,?,?,?,?,?,?)",
                    (row["name"], row["qty"], row["unit"], row["location"],
                     row["expiry"], row["added"], today, reason, wasted,
                     row["canonical"] if "canonical" in row.keys() else "",
                     row["kind"] if "kind" in row.keys() and row["kind"] == "cooked" else "raw"))
                conn.execute("DELETE FROM items WHERE id = ?", (int(parts[2]),))
                conn.commit()
            try:
                os.remove(os.path.join(HERE, f"item-{int(parts[2])}.jpg"))
            except OSError:
                pass
            _remove_thumb(int(parts[2]))
        _check_staples()
        self._json({"ok": True})

    def log_message(self, *args):
        pass

    def handle_error(self, request, client_address):
        import sys, traceback
        exc = sys.exc_info()[1]
        if isinstance(exc, (ConnectionResetError, BrokenPipeError, TimeoutError)):
            return  # phones closing pages mid-load is normal
        traceback.print_exc()


if __name__ == "__main__":
    os.umask(0o077)
    for _secret in ("password.txt", "api_token.txt", "gemini_key.txt",
                    "vapid_private.pem", "fridge.db"):
        _sp = os.path.join(HERE, _secret)
        if os.path.exists(_sp):
            try:
                os.chmod(_sp, 0o600)
            except OSError:
                pass
    db().close()
    if not PASSWORD:
        print("WARNING: no password set (FRIDGE_PASSWORD or password.txt) -- "
              "anyone on your LAN can use this app.")
    print(f"Fridge Tracker on http://{BIND}:{PORT}")
    threading.Thread(target=_notify_loop, daemon=True).start()
    def _backfill_canonical():
        try:
            with db() as conn:
                rows = conn.execute(
                    "SELECT id, name FROM items WHERE canonical=''").fetchall()
            for r in rows:
                _maybe_ai_icon(r[0], r[1])
        except Exception:
            pass
    threading.Thread(target=_backfill_canonical, daemon=True).start()
    # If BIND is the Tailscale 100.x address, tailscaled may not have
    # created it yet at boot -- retry for up to a minute instead of dying.
    for attempt in range(30):
        try:
            BoundedHTTPServer((BIND, PORT), Handler).serve_forever()
            break
        except OSError:
            if attempt == 29:
                raise
            time.sleep(2)
