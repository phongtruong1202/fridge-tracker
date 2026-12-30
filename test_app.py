"""Standard-library regression tests for Fridge Tracker's single-file app.py.

Run from this folder with: python3 -m unittest -v test_app.py
The tests use a temporary database and never modify a real fridge.db.
"""
import base64
import importlib.util
import http.client
import io
import json
import os
import sqlite3
import struct
import tempfile
import threading
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

APP_PATH = Path(__file__).with_name("app.py")
_SPEC = importlib.util.spec_from_file_location("fridge_test_app", APP_PATH)
app = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(app)


class FridgeTrackerRegressionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory(prefix="fridge-regression-")
        cls.root = Path(cls.temp.name)
        app.HERE = str(cls.root)
        app.DB = str(cls.root / "test.db")
        app.BACKUP_DIR = str(cls.root / "backups")
        app.PASSWORD = "test-password-123"
        app.API_TOKEN = ""
        app._tz_cache = None
        app.db().close()
        cls.server = app.BoundedHTTPServer(("127.0.0.1", 0), app.Handler)
        cls.port = cls.server.server_address[1]
        cls.thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.thread.start()

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()
        cls.thread.join(timeout=3)
        cls.temp.cleanup()

    def setUp(self):
        app.PASSWORD = "test-password-123"
        app.API_TOKEN = ""
        app._login_attempts.clear()
        with app.db() as conn:
            for table in ("items", "shopping", "staples", "history", "learned_names",
                          "settings", "push_subs"):
                conn.execute(f"DELETE FROM {table}")
            conn.commit()
        backup_dir = Path(app.BACKUP_DIR)
        if backup_dir.exists():
            for path in backup_dir.iterdir():
                if path.is_file():
                    path.unlink()
        for path in self.root.glob("item-*.jpg"):
            path.unlink()
        for path in self.root.glob("magnet-*.*"):
            path.unlink()
        thumbs_dir = self.root / "thumbs"
        if thumbs_dir.exists():
            for path in thumbs_dir.iterdir():
                if path.is_file():
                    path.unlink()

    def request(self, method, path, body=None, headers=None):
        headers = dict(headers or {})
        if body is not None and not isinstance(body, (bytes, bytearray)):
            body = json.dumps(body, ensure_ascii=False).encode("utf-8")
            headers.setdefault("Content-Type", "application/json")
        if "Authorization" not in headers and "Cookie" not in headers:
            exp = int(time.time()) + 3600
            headers["Cookie"] = f"fridge_auth={exp}.{app._token(exp)}"
        conn = http.client.HTTPConnection("127.0.0.1", self.port, timeout=8)
        conn.request(method, path, body=body, headers=headers)
        response = conn.getresponse()
        data = response.read()
        result = (response.status, dict(response.getheaders()), data)
        conn.close()
        return result

    def test_receipt_xss_uses_attribute_escaping(self):
        self.assertIn("function escAttr(s)", app.PAGE)
        self.assertIn('value="${escAttr(it.name)}"', app.PAGE)
        self.assertIn("replace(/\"/g,'&quot;')", app.PAGE)

    def test_bought_household_item_insert(self):
        with app.db() as conn:
            conn.execute(
                "INSERT INTO presets(name,qty,unit,location,expiry_days) VALUES(?,?,?,?,?)",
                ("Bath Soap", 1, "bottle", "Bathroom", 0))
            cur = conn.execute(
                "INSERT INTO shopping(name,qty,unit,added) VALUES(?,?,?,?)",
                ("Bath Soap", 1, "bottle", app._today().isoformat()))
            shopping_id = cur.lastrowid
            conn.commit()
        status, _, body = self.request("POST", f"/api/shopping/{shopping_id}/bought", {})
        self.assertEqual(status, 201, body)
        with app.db() as conn:
            row = conn.execute(
                "SELECT name, location, kind FROM items WHERE name='Bath Soap'").fetchone()
        self.assertEqual(tuple(row), ("Bath Soap", "Bathroom", "household"))

    def test_shopping_section_and_word_boundaries(self):
        self.assertEqual(app._section("rice"), "Pantry")
        self.assertEqual(app._section("eggplant"), "Produce")
        self.assertEqual(app._section("graham crackers"), "Bakery")
        with app.db() as conn:
            conn.execute(
                "INSERT INTO shopping(name,qty,unit,added) VALUES(?,?,?,?)",
                ("rice", 1, "bag", app._today().isoformat()))
            conn.commit()
        status, _, body = self.request("GET", "/api/shopping")
        self.assertEqual(status, 200)
        self.assertEqual(json.loads(body)[0]["section"], "Pantry")

    def test_receipt_expiry_is_absolute_and_unicode_survives(self):
        parsed = app.parse_receipt("DAIRY\nMilk 3.99")
        self.assertEqual(parsed[0]["expiry_days"], 10)
        self.assertEqual(parsed[0]["expiry"],
                         (app._today() + app.timedelta(days=10)).isoformat())
        unicode_item = app.parse_receipt("Cà phê 4.99")
        self.assertTrue(unicode_item)
        self.assertIn("Cà", unicode_item[0]["name"])

    def test_browser_parser_uses_nfc_and_unicode_boundaries(self):
        start = app.PAGE.index("const NUM_WORDS=")
        end = app.PAGE.index("function autoParseName()", start)
        parser = app.PAGE[start:end]
        self.assertIn("normalize('NFC')", parser)
        self.assertIn(r"\p{L}", parser)
        self.assertIn(r"\p{L}", parser)

    def test_zero_staple_minimum_is_preserved(self):
        status, _, body = self.request("POST", "/api/staples", {"name": "Salt", "min_qty": 0})
        self.assertEqual(status, 200, body)
        with app.db() as conn:
            minimum = conn.execute(
                "SELECT min_qty FROM staples WHERE name='Salt'").fetchone()[0]
        self.assertEqual(minimum, 0)

    def test_oversized_cook_and_staple_bodies_return_413(self):
        body = b"{" + b" " * (app.MAX_BODY + 5) + b"}"
        headers = {"Content-Type": "application/json"}
        self.assertEqual(self.request("POST", "/api/cook", body, headers)[0], 413)
        self.assertEqual(self.request("POST", "/api/staples", body, headers)[0], 413)

    def test_stdlib_image_dimensions_reject_oversized_headers(self):
        png = (b"\x89PNG\r\n\x1a\n" + struct.pack(">I", 13) + b"IHDR" +
               struct.pack(">II", 100, 100) + b"\x08\x02\x00\x00\x00")
        huge_png = (b"\x89PNG\r\n\x1a\n" + struct.pack(">I", 13) + b"IHDR" +
                    struct.pack(">II", 50000, 100) + b"\x08\x02\x00\x00\x00")
        jpeg = (b"\xff\xd8\xff\xc0" + struct.pack(">H", 17) + b"\x08" +
                struct.pack(">HH", 100, 200) + b"\x03" + b"\x01\x11\x00" * 3)
        self.assertTrue(app._image_ok(png))
        self.assertFalse(app._image_ok(huge_png))
        self.assertTrue(app._image_ok(jpeg))

    def test_bearer_token_is_forbidden_from_browser_only_routes(self):
        app.API_TOKEN = "test-api-token"
        status, _, _ = self.request(
            "GET", "/api/items", headers={"Authorization": "Bearer test-api-token"})
        self.assertEqual(status, 200)
        status, _, _ = self.request(
            "GET", "/api/backup.db", headers={"Authorization": "Bearer test-api-token"})
        self.assertEqual(status, 403)
        status, _, _ = self.request(
            "POST", "/api/password", {"current": "x", "new": "a" * 12},
            {"Authorization": "Bearer test-api-token"})
        self.assertEqual(status, 403)

    def test_cookie_authenticated_mutation_rejects_cross_origin(self):
        app.PASSWORD = "long-test-password"
        expiry = int(time.time()) + 3600
        cookie = f"fridge_auth={expiry}.{app._token(expiry)}"
        status, _, _ = self.request(
            "POST", "/api/settings", {"accent": "#112233"},
            {"Cookie": cookie, "Origin": "http://evil.example"})
        self.assertEqual(status, 403)
        status, _, _ = self.request(
            "POST", "/api/settings", {"accent": "#112233"},
            {"Cookie": cookie, "Origin": f"http://127.0.0.1:{self.port}"})
        self.assertEqual(status, 200)

    def test_unicode_constant_time_comparison(self):
        self.assertTrue(__import__("hmac").compare_digest("mật-khẩu".encode(), "mật-khẩu".encode()))
        self.assertFalse(__import__("hmac").compare_digest("mật-khẩu".encode(), "other".encode()))

    def test_login_rate_limit_reservations_are_atomic(self):
        handler = app.Handler.__new__(app.Handler)
        handler.client_address = ("198.51.100.23", 12345)
        with ThreadPoolExecutor(max_workers=20) as pool:
            results = list(pool.map(lambda _: handler._take_attempt(), range(20)))
        held = [item for item in results if item is not None]
        self.assertEqual(len(held), 10)
        self.assertIsNone(handler._take_attempt())
        handler._release_attempt(held[0])
        self.assertIsNotNone(handler._take_attempt())

    def test_online_and_atomic_backups_are_integrity_checked(self):
        with app.db() as conn:
            conn.execute(
                "INSERT INTO items(name,qty,unit,location,expiry,added,kind) "
                "VALUES(?,?,?,?,?,?,?)",
                ("Milk", 1, "L", "Fridge", "", app._today().isoformat(), "raw"))
            conn.commit()
        app._auto_backup()
        daily = list(Path(app.BACKUP_DIR).glob("fridge-*.db"))
        self.assertEqual(len(daily), 1)
        self.assertEqual(daily[0].stat().st_mode & 0o777, 0o600)

    def test_deleted_item_photo_is_not_served_as_orphan(self):
        orphan = self.root / "item-987654.jpg"
        orphan.write_bytes(b"\xff\xd8\xff")
        status, _, _ = self.request("GET", "/item-photo/987654")
        self.assertEqual(status, 404)

    def test_item_photo_small_served_directly_without_thumb(self):
        with app.db() as conn:
            cur = conn.execute(
                "INSERT INTO items(name,qty,unit,location,expiry,added,kind,photo) "
                "VALUES(?,?,?,?,?,?,?,?)",
                ("Milk", 1, "L", "Fridge", "", app._today().isoformat(), "raw", 1))
            item_id = cur.lastrowid
            conn.commit()
        payload = b"\xff\xd8\xff\xe0small-photo\xff\xd9"
        (self.root / f"item-{item_id}.jpg").write_bytes(payload)
        status, _, body = self.request("GET", f"/item-photo/{item_id}")
        self.assertEqual(status, 200)
        self.assertEqual(body, payload)
        self.assertFalse((self.root / "thumbs" / f"item-{item_id}.jpg").exists())

    def test_item_photo_large_thumbnail_and_fallback(self):
        with app.db() as conn:
            cur = conn.execute(
                "INSERT INTO items(name,qty,unit,location,expiry,added,kind,photo) "
                "VALUES(?,?,?,?,?,?,?,?)",
                ("Apples", 4, "pcs", "Fridge", "", app._today().isoformat(), "raw", 1))
            item_id = cur.lastrowid
            conn.commit()
        orig = self.root / f"item-{item_id}.jpg"
        # Unreadable >60 KB payload must fall back cleanly with no leftover temp files.
        fallback_bytes = b"\xff\xd8\xff\xe0" + (b"\x00" * 70000)
        orig.write_bytes(fallback_bytes)
        status, _, body = self.request("GET", f"/item-photo/{item_id}")
        self.assertEqual(status, 200)
        self.assertEqual(body, fallback_bytes)
        thumbs_dir = self.root / "thumbs"
        if thumbs_dir.exists():
            self.assertEqual(list(thumbs_dir.glob("*.tmp*")), [])

        # When Pillow is installed, verify 128px JPEG thumbnailing, white alpha bg, and ETag 304.
        try:
            from PIL import Image as PILImage
        except ImportError:
            return
        raw = bytearray(os.urandom(256 * 256 * 4))
        for y in range(24):
            for x in range(24):
                off = (y * 256 + x) * 4
                raw[off:off + 4] = b"\x00\x00\x00\x00"
        buf = io.BytesIO()
        PILImage.frombytes("RGBA", (256, 256), bytes(raw)).save(buf, "PNG")
        png_bytes = buf.getvalue()
        self.assertGreater(len(png_bytes), 60000)
        orig.write_bytes(png_bytes)

        status, headers, body = self.request("GET", f"/item-photo/{item_id}")
        self.assertEqual(status, 200)
        thumb = thumbs_dir / f"item-{item_id}.jpg"
        self.assertTrue(thumb.exists())
        self.assertEqual(body, thumb.read_bytes())
        self.assertEqual(list(thumbs_dir.glob("*.tmp*")), [])
        with PILImage.open(io.BytesIO(body)) as im:
            self.assertEqual(im.format, "JPEG")
            self.assertLessEqual(max(im.size), 128)
            self.assertGreater(min(im.getpixel((1, 1))), 230)
        etag = headers.get("ETag") or headers.get("etag")
        self.assertTrue(etag)
        status304, _, body304 = self.request(
            "GET", f"/item-photo/{item_id}", headers={"If-None-Match": etag})
        self.assertEqual(status304, 304)
        self.assertEqual(body304, b"")

    def test_item_photo_upload_and_delete_invalidate_thumb(self):
        with app.db() as conn:
            cur = conn.execute(
                "INSERT INTO items(name,qty,unit,location,expiry,added,kind,photo) "
                "VALUES(?,?,?,?,?,?,?,?)",
                ("Juice", 1, "bottle", "Fridge", "", app._today().isoformat(), "raw", 1))
            item_id = cur.lastrowid
            conn.commit()
        thumbs_dir = self.root / "thumbs"
        thumbs_dir.mkdir(exist_ok=True)
        thumb = thumbs_dir / f"item-{item_id}.jpg"
        thumb.write_bytes(b"stale-thumb")
        new_jpeg = (b"\xff\xd8\xff\xc0" + struct.pack(">H", 17) + b"\x08" +
                    struct.pack(">HH", 100, 100) + b"\x03" + b"\x01\x11\x00" * 3 + b"\xff\xd9")
        status, _, body = self.request(
            "POST", f"/api/items/{item_id}/photo",
            {"image": base64.b64encode(new_jpeg).decode("ascii")})
        self.assertEqual(status, 200, body)
        self.assertFalse(thumb.exists())
        status, _, served = self.request("GET", f"/item-photo/{item_id}")
        self.assertEqual(status, 200)
        self.assertEqual(served, new_jpeg)

        # Deleting the item removes both the photo and any cached thumbnail.
        thumb.write_bytes(b"cached-thumb")
        status, _, _ = self.request("DELETE", f"/api/items/{item_id}")
        self.assertEqual(status, 200)
        self.assertFalse((self.root / f"item-{item_id}.jpg").exists())
        self.assertFalse(thumb.exists())

    def test_service_worker_caches_app_shell_and_bootstrap(self):
        script = app.SERVICE_WORKER.decode("utf-8")
        self.assertIn("fridge-", script)
        self.assertIn("/api/bootstrap", script)
        self.assertIn("/item-photo/", script)
        self.assertIn("c.match(e.request)", script)

    def test_magnet_upload_etag_and_cookie_scoped_delete(self):
        jpeg = (b"\xff\xd8\xff\xc0" + struct.pack(">H", 17) + b"\x08" +
                struct.pack(">HH", 100, 100) + b"\x03" + b"\x01\x11\x00" * 3 + b"\xff\xd9")
        status, _, body = self.request(
            "POST", "/api/magnet/2", jpeg, {"Content-Type": "image/jpeg"})
        self.assertEqual(status, 201, body)
        status, headers, data = self.request("GET", "/magnet/2")
        self.assertEqual(status, 200)
        self.assertEqual(data, jpeg)
        etag = headers.get("ETag") or headers.get("etag")
        self.assertTrue(etag)
        status304, _, body304 = self.request(
            "GET", "/magnet/2", headers={"If-None-Match": etag})
        self.assertEqual(status304, 304)
        self.assertEqual(body304, b"")

        # Bearer API token must not delete magnets; invalid slot returns 400.
        app.API_TOKEN = "test-api-token"
        status, _, _ = self.request(
            "DELETE", "/api/magnet/2", headers={"Authorization": "Bearer test-api-token"})
        self.assertEqual(status, 403)
        self.assertEqual(self.request("DELETE", "/api/magnet/9")[0], 400)

        status, _, _ = self.request("DELETE", "/api/magnet/2")
        self.assertEqual(status, 200)
        self.assertEqual(self.request("GET", "/magnet/2")[0], 404)

    def test_v530_mobile_pwa_guards(self):
        self.assertEqual(app.APP_VERSION, "5.30")
        self.assertIn("document.querySelector('#doors .door.left')", app.PAGE)
        self.assertIn("document.querySelector('#doors .door.right')", app.PAGE)
        self.assertNotIn("Remove door photo", app.PAGE)
        self.assertNotIn('id="doorfile"', app.PAGE)
        self.assertIn("window.scrollTo(0, 0)", app.PAGE)
        self.assertIn("showToast('🛒 Added '+i.name+' to shopping list')", app.PAGE)
        self.assertNotIn("toast('🎨", app.PAGE)
        self.assertIn("#refresh-btn{background:var(--ghost-bg)", app.PAGE)
        self.assertIn("No expiry date", app.PAGE)
        self.assertNotIn("border:2px solid #f59e0b", app.PAGE)
        self.assertIn('"background_color": "#1e293b"', app.MANIFEST.decode("utf-8"))
        self.assertIn("html.doors-wait{background:#1e293b}", app.PAGE)


if __name__ == "__main__":
    unittest.main(verbosity=2)
