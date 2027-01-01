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
import re
import sqlite3
import struct
import sys
import tempfile
import threading
import time
import types
import unittest
import wave
import xml.etree.ElementTree as ET
import zipfile
from concurrent.futures import ThreadPoolExecutor
from datetime import date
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
        app._scan_attempts.clear()
        app._ai_attempts.clear()
        with app.db() as conn:
            for table in ("items", "shopping", "staples", "history", "learned_names",
                          "canonical_map", "settings", "push_subs", "notes", "api_logs", "cook_plan"):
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

    def test_bought_item_normalizes_to_fridge_zones(self):
        # Legacy/non-fridge preset locations normalize safely into fridge-only zones & raw kind.
        with app.db() as conn:
            conn.execute(
                "INSERT INTO presets(name,qty,unit,location,expiry_days) VALUES(?,?,?,?,?)",
                ("Bath Soap", 1, "bottle", "Bathroom", 0))
            cur = conn.execute(
                "INSERT INTO shopping(name,qty,unit,added) VALUES(?,?,?,?)",
                ("Bath Soap", 1, "bottle", app._today().isoformat()))
            soap_id = cur.lastrowid
            cur2 = conn.execute(
                "INSERT INTO shopping(name,qty,unit,added) VALUES(?,?,?,?)",
                ("Fresh Spinach", 1, "bag", app._today().isoformat()))
            spinach_id = cur2.lastrowid
            conn.commit()
        status, _, body = self.request("POST", f"/api/shopping/{soap_id}/bought", {})
        self.assertEqual(status, 201, body)
        status2, _, body2 = self.request("POST", f"/api/shopping/{spinach_id}/bought", {})
        self.assertEqual(status2, 201, body2)
        with app.db() as conn:
            row = conn.execute(
                "SELECT name, location, kind FROM items WHERE name='Bath Soap'").fetchone()
            row2 = conn.execute(
                "SELECT name, location, kind FROM items WHERE name='Fresh Spinach'").fetchone()
        self.assertEqual(tuple(row), ("Bath Soap", "Fridge", "raw"))
        self.assertEqual(tuple(row2), ("Fresh Spinach", "Crisper", "raw"))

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
        self.assertEqual(app.APP_VERSION, "5.39")
        self.assertIn("document.querySelector('#doors .door.left')", app.PAGE)
        self.assertIn("document.querySelector('#doors .door.right')", app.PAGE)
        self.assertNotIn("Remove door photo", app.PAGE)
        self.assertNotIn('id="doorfile"', app.PAGE)
        self.assertIn("window.scrollTo(0, 0)", app.PAGE)
        self.assertIn("showActionHud('Added to Shopping', i.name, 'shop')", app.PAGE)
        self.assertNotIn("toast('", app.PAGE)
        self.assertNotIn("#7dd3fc", app.PAGE)
        self.assertIn("if(se&&se.name==='AbortError') return;", app.PAGE)
        self.assertIn("#refresh-btn{background:var(--ghost-bg)", app.PAGE)
        self.assertIn("No expiry date", app.PAGE)
        self.assertNotIn("border:2px solid #f59e0b", app.PAGE)
        self.assertIn('"background_color": "#1e293b"', app.MANIFEST.decode("utf-8"))
        self.assertIn("html.doors-wait{background:#1e293b}", app.PAGE)

    def test_history_xlsx_styles_dates_layout_and_canonical_fallback(self):
        with app.db() as conn:
            conn.execute(
                "INSERT INTO canonical_map(name_norm, canonical) VALUES(?, ?)",
                ("thit bo xay 80/20", "ground beef"))
            conn.execute(
                "INSERT INTO history(name,qty,unit,location,expiry,added,removed,reason,wasted,canonical) "
                "VALUES(?,?,?,?,?,?,?,?,?,?)",
                ("Thit Bo Xay 80/20", 1, "lb", "Fridge", "2027-01-05", "2026-12-20",
                 "2026-12-30", "used_up", 0, ""))
            conn.execute(
                "INSERT INTO history(name,qty,unit,location,expiry,added,removed,reason,wasted,canonical) "
                "VALUES(?,?,?,?,?,?,?,?,?,?)",
                ("  Fresh   Coconut  ", 2, "Pcs", "Fridge", "", "2026-12-15",
                 "2026-12-29", "used_up", 0, ""))
            conn.execute(
                "INSERT INTO history(name,qty,unit,location,expiry,added,removed,reason,wasted,canonical) "
                "VALUES(?,?,?,?,?,?,?,?,?,?)",
                ("=SUM(A1:A2) Very Long Product Name Exceeding Forty Five Characters Easily",
                 2.5, "bag", "Pantry", "2026-12-27", "2026-12-10",
                 "2026-12-28", "expired", 1, "custom canon"))
            conn.commit()

        status, _, body = self.request("GET", "/api/history.xlsx?sort=removed_desc")
        self.assertEqual(status, 200)

        ns_main = "http://schemas.openxmlformats.org/spreadsheetml/2006/main"
        ns_ct = "http://schemas.openxmlformats.org/package/2006/content-types"
        ns_rel = "http://schemas.openxmlformats.org/package/2006/relationships"

        with zipfile.ZipFile(io.BytesIO(body), "r") as z:
            names = set(z.namelist())
            self.assertIn("xl/styles.xml", names)
            parsed = {name: ET.fromstring(z.read(name)) for name in names}

        # Verify styles.xml registration in [Content_Types].xml and workbook.xml.rels.
        ct_parts = {el.attrib.get("PartName"): el.attrib.get("ContentType")
                    for el in parsed["[Content_Types].xml"].findall(f"{{{ns_ct}}}Override")}
        self.assertEqual(
            ct_parts.get("/xl/styles.xml"),
            "application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml")
        wb_rel_targets = {el.attrib.get("Target")
                          for el in parsed["xl/_rels/workbook.xml.rels"].findall(f"{{{ns_rel}}}Relationship")}
        self.assertIn("styles.xml", wb_rel_targets)

        # Verify styles.xml numFmt and 3 cellXfs.
        styles_root = parsed["xl/styles.xml"]
        num_fmts = styles_root.findall(f"{{{ns_main}}}numFmts/{{{ns_main}}}numFmt")
        self.assertEqual(len(num_fmts), 1)
        self.assertEqual(num_fmts[0].attrib.get("numFmtId"), "164")
        self.assertEqual(num_fmts[0].attrib.get("formatCode"), "yyyy-mm-dd")
        xfs = styles_root.findall(f"{{{ns_main}}}cellXfs/{{{ns_main}}}xf")
        self.assertEqual(len(xfs), 3)
        self.assertEqual(xfs[1].attrib.get("fontId"), "1")
        self.assertEqual(xfs[2].attrib.get("numFmtId"), "164")

        # Verify strict OOXML element order in sheet1.xml.
        sheet_root = parsed["xl/worksheets/sheet1.xml"]
        child_tags = [el.tag.rsplit("}", 1)[-1] for el in list(sheet_root)]
        self.assertEqual(child_tags, ["sheetViews", "cols", "sheetData", "autoFilter"])

        pane = sheet_root.find(f"{{{ns_main}}}sheetViews/{{{ns_main}}}sheetView/{{{ns_main}}}pane")
        self.assertIsNotNone(pane)
        self.assertEqual(pane.attrib.get("ySplit"), "1")
        self.assertEqual(pane.attrib.get("topLeftCell"), "A2")
        self.assertEqual(pane.attrib.get("state"), "frozen")

        col_els = sheet_root.findall(f"{{{ns_main}}}cols/{{{ns_main}}}col")
        self.assertEqual(len(col_els), 10)
        widths = [int(el.attrib["width"]) for el in col_els]
        self.assertEqual(widths[0], 45)  # long name clamped to 45
        for idx in (5, 6, 7):  # expiry, added, removed
            self.assertEqual(widths[idx], 12)
        for w in widths:
            self.assertGreaterEqual(w, 10)
            self.assertLessEqual(w, 45)

        auto_filter = sheet_root.find(f"{{{ns_main}}}autoFilter")
        self.assertEqual(auto_filter.attrib.get("ref"), "A1:J4")

        # Collect cells by ref.
        cells = {}
        for c in sheet_root.findall(f".//{{{ns_main}}}sheetData/{{{ns_main}}}row/{{{ns_main}}}c"):
            cells[c.attrib["r"]] = c

        def cell_text(ref):
            t = cells[ref].find(f"{{{ns_main}}}is/{{{ns_main}}}t")
            return t.text if t is not None else None

        def cell_val(ref):
            v = cells[ref].find(f"{{{ns_main}}}v")
            return v.text if v is not None else None

        # Row 1 headers styled with s="1".
        for col_letter in "ABCDEFGHIJ":
            self.assertEqual(cells[f"{col_letter}1"].attrib.get("s"), "1")
            self.assertEqual(cells[f"{col_letter}1"].attrib.get("t"), "inlineStr")

        # Canonical fallbacks & formula neutralization.
        self.assertEqual(cell_text("B2"), "ground beef")
        self.assertEqual(cell_text("B3"), "fresh coconut")
        self.assertEqual(cell_text("B4"), "custom canon")
        self.assertTrue(cell_text("A4").startswith("'=SUM("))

        # Numeric qty & wasted.
        self.assertNotIn("t", cells["C4"].attrib)
        self.assertEqual(cell_val("C4"), "2.5")
        self.assertNotIn("t", cells["J4"].attrib)
        self.assertEqual(cell_val("J4"), "1")

        # Real Excel date serials with s="2", blank expiry omitted.
        epoch = date(1899, 12, 30)
        for ref, iso in [("F2", "2027-01-05"), ("G2", "2026-12-20"), ("H2", "2026-12-30"),
                         ("G3", "2026-12-15"), ("H3", "2026-12-29"),
                         ("F4", "2026-12-27"), ("G4", "2026-12-10"), ("H4", "2026-12-28")]:
            self.assertNotIn("t", cells[ref].attrib)
            self.assertEqual(cells[ref].attrib.get("s"), "2")
            self.assertEqual(int(cell_val(ref)), (date.fromisoformat(iso) - epoch).days)
        self.assertNotIn("F3", cells)

        # Database must not be mutated during export.
        with app.db() as conn:
            canon_vals = [r[0] for r in conn.execute(
                "SELECT canonical FROM history ORDER BY removed DESC")]
        self.assertEqual(canon_vals, ["", "", "custom canon"])

        # Direct call handles NULL canonical/expiry and empty row sets cleanly.
        null_xlsx = app._xlsx_bytes([{
            "name": "  Organic Milk ", "canonical": None, "qty": 1, "unit": "L",
            "location": "Fridge", "expiry": None, "added": "2026-12-01",
            "removed": "2026-12-10", "reason": "used_up", "wasted": 0,
        }])
        with zipfile.ZipFile(io.BytesIO(null_xlsx), "r") as z:
            s_root = ET.fromstring(z.read("xl/worksheets/sheet1.xml"))
            c_map = {c.attrib["r"]: c for c in s_root.findall(f".//{{{ns_main}}}c")}
            self.assertEqual(c_map["B2"].find(f"{{{ns_main}}}is/{{{ns_main}}}t").text, "organic milk")
            self.assertNotIn("F2", c_map)

        empty_xlsx = app._xlsx_bytes([])
        with zipfile.ZipFile(io.BytesIO(empty_xlsx), "r") as z:
            s_root = ET.fromstring(z.read("xl/worksheets/sheet1.xml"))
            self.assertEqual(s_root.find(f"{{{ns_main}}}autoFilter").attrib.get("ref"), "A1:J1")

    def test_bought_concurrent_requests_create_single_item(self):
        with app.db() as conn:
            cur = conn.execute(
                "INSERT INTO shopping(name,qty,unit,added) VALUES(?,?,?,?)",
                ("Butter", 1, "pack", app._today().isoformat()))
            shopping_id = cur.lastrowid
            conn.commit()
        with ThreadPoolExecutor(max_workers=2) as pool:
            statuses = list(pool.map(
                lambda _: self.request("POST", f"/api/shopping/{shopping_id}/bought", {})[0],
                range(2)))
        self.assertEqual(sorted(statuses), [201, 404])
        with app.db() as conn:
            count = conn.execute(
                "SELECT COUNT(*) FROM items WHERE name='Butter'").fetchone()[0]
        self.assertEqual(count, 1)

    def test_icon_endpoint_reports_failure_even_with_existing_photo_and_rate_limits(self):
        with app.db() as conn:
            cur = conn.execute(
                "INSERT INTO items(name,qty,unit,location,expiry,added,kind,photo) "
                "VALUES(?,?,?,?,?,?,?,?)",
                ("Milk", 1, "L", "Fridge", "", app._today().isoformat(), "raw", 12345))
            item_id = cur.lastrowid
            conn.commit()
        # No Gemini key -> _icon_work returns False -> 502 even though photo was already non-zero.
        status, _, _ = self.request("POST", f"/api/items/{item_id}/icon", {})
        self.assertEqual(status, 502)

        # Fill scan rate limit bucket for loopback -> 429.
        app._scan_attempts["127.0.0.1"] = [time.time()] * 30
        status429, _, _ = self.request("POST", f"/api/items/{item_id}/icon", {})
        self.assertEqual(status429, 429)

    def test_last_backup_falls_back_to_backup_dir(self):
        backup_dir = Path(app.BACKUP_DIR)
        backup_dir.mkdir(exist_ok=True)
        (backup_dir / "fridge-2026-12-25.db").write_bytes(b"")
        (backup_dir / "fridge-2026-12-28.db").write_bytes(b"")
        status, _, body = self.request("GET", "/api/settings")
        self.assertEqual(status, 200)
        self.assertEqual(json.loads(body).get("last_backup"), "2026-12-28")
        status, _, body = self.request("GET", "/api/bootstrap")
        self.assertEqual(status, 200)
        self.assertEqual(json.loads(body)["settings"].get("last_backup"), "2026-12-28")

    def test_v532_info_buttons_and_lightweight_css(self):
        self.assertIn('<div id="info-tip" role="tooltip" aria-live="polite">', app.PAGE)
        expected_tips = [
            "scan", "photo", "barcode", "iconPhoto", "savePreset",
            "quickAdd", "receipt", "cook", "genIcon", "bought",
        ]
        for key in expected_tips:
            self.assertIn(f"{key}:[", app.PAGE)
            self.assertIn(f'data-tip="{key}"', app.PAGE)
        # Ensure expand-head buttons do not nest <button> inside <button>.
        for hid, tip in [("quick-head", "quickAdd"), ("receipt-head", "receipt")]:
            idx = app.PAGE.index(f'id="{hid}"')
            end_btn = app.PAGE.index("</button>", idx)
            tip_idx = app.PAGE.index(f'data-tip="{tip}"', idx)
            self.assertGreater(tip_idx, end_btn)
        # Keep heavy CSS properties bounded (no new blur/shadow/will-change/filter bloat).
        style = app.PAGE.split("<style>", 1)[1].split("</style>", 1)[0]
        added_css = style.split(".tip-wrap{", 1)[1]
        for tok in ("backdrop-filter", "box-shadow", "@keyframes", "will-change", "filter:"):
            self.assertNotIn(tok, added_css)
        heavy_non_kf = len(re.findall(r"(?<!-)(?:backdrop-filter|box-shadow|will-change|filter:)", style))
        self.assertLessEqual(heavy_non_kf, 15)

    def test_v533_fridge_doors_effects_audio_and_guards(self):
        style = app.PAGE.split("<style>", 1)[1].split("</style>", 1)[0]
        # Close Fridge, Sound Mute & Theme header pill + My Fridge header + Inventory fridge SVG.
        self.assertIn(">My Fridge</h1>", app.PAGE)
        self.assertIn('class="hdr-logo"', app.PAGE)
        self.assertIn('id="theme-btn"', app.PAGE)
        self.assertIn('id="tab-inv" class="on" onclick="show(\'inv\')"><span class="t-ico"><svg ', app.PAGE)
        self.assertIn('id="close-door-btn"', app.PAGE)
        self.assertIn("onclick=\"closeDoors()\"", app.PAGE)
        self.assertIn('id="sound-btn"', app.PAGE)
        self.assertIn("onclick=\"toggleSound()\"", app.PAGE)
        self.assertIn("localStorage.getItem('fridge-sound')", app.PAGE)
        self.assertIn("localStorage.setItem('fridge-sound'", app.PAGE)
        # Reversible doors must stay mounted in the DOM (no d.remove() in openDoors/maybeOpenDoors).
        self.assertIn("d.classList.add('open','gone')", app.PAGE)
        self.assertNotIn("if(d.parentNode) d.remove()", app.PAGE)
        # Pure-CSS GPU micro-effects & Safari iOS 3D prefixes.
        for tok in (
            'id="fridge-light"', 'id="vapor"', "freezer-head", "frost-sheen",
            "magnetWobble", "vaporDrift", "itemIn", "item-enter", "item-leave",
            "-webkit-perspective:1200px", "-webkit-transform-style:preserve-3d",
            "-webkit-backface-visibility:hidden", "#doors.animating .door{will-change:transform}",
        ):
            self.assertIn(tok, app.PAGE)
        # Procedural Web Audio + safe optional haptics.
        self.assertIn("window.AudioContext||window.webkitAudioContext", app.PAGE)
        self.assertIn("if(navigator.vibrate) navigator.vibrate(", app.PAGE)
        # Reduced-motion guard + zero infinite CSS animations + zero external CDN/media links.
        self.assertIn("#vapor,.freezer-head::after{display:none!important}", style)
        self.assertIn(".magnet.wobble{animation:none}", style)
        self.assertNotIn("infinite", style)
        for forbidden in ("http://", "https://", "<audio", ".mp3", ".wav", "cdn."):
            self.assertNotIn(forbidden, app.PAGE)

    def test_parse_item_natural_language_and_security(self):
        # Security: unauthenticated request rejected (401); cross-origin cookie rejected (403).
        status, _, _ = self.request(
            "POST", "/api/parse-item", {"text": "bananas"}, headers={"Cookie": ""})
        self.assertEqual(status, 401)
        status, _, _ = self.request(
            "POST", "/api/parse-item", {"text": "bananas"},
            headers={"Origin": "https://evil.example"})
        self.assertEqual(status, 403)

        # Validation: empty and >300-char text rejected with 400.
        self.assertEqual(self.request("POST", "/api/parse-item", {"text": "   "})[0], 400)
        self.assertEqual(self.request("POST", "/api/parse-item", {"text": "a" * 301})[0], 400)

        with app.db() as conn:
            before_count = conn.execute("SELECT COUNT(*) FROM items").fetchone()[0]

        cases = [
            (
                {"text": "two packs of chicken thighs in the freezer expires in 10 days",
                 "today": "2026-12-30"},
                {"name": "chicken thighs", "qty": 2, "unit": "pack",
                 "location": "Freezer", "expiry": "2027-01-09"},
            ),
            (
                {"text": "1 carton cage-free egg whites best by Jan 15",
                 "today": "2026-12-30"},
                {"name": "cage-free egg whites", "qty": 1, "unit": "carton",
                 "location": "", "expiry": "2027-01-15"},
            ),
            (
                {"text": "cheese expires next friday", "today": "2026-12-30"},
                {"name": "cheese", "qty": 1, "unit": "",
                 "location": "", "expiry": "2027-01-08"},
            ),
            (
                {"text": "bananas", "today": "2026-12-30"},
                {"name": "bananas", "qty": 1, "unit": "",
                 "location": "", "expiry": ""},
            ),
            (
                {"text": "2 packs thịt ba chỉ in freezer expires in 5 days",
                 "today": "2026-12-30"},
                {"name": "thịt ba chỉ", "qty": 2, "unit": "pack",
                 "location": "Freezer", "expiry": "2027-01-04"},
            ),
            (
                {"text": "half a gallon of 2% milk in fridge door expires tomorrow",
                 "today": "2026-12-30"},
                {"name": "2% milk", "qty": 0.5, "unit": "gallon",
                 "location": "Door", "expiry": "2026-12-31"},
            ),
            (
                {"text": "80/20 ground beef best by 1/15", "today": "2026-12-30"},
                {"name": "80/20 ground beef", "qty": 1, "unit": "",
                 "location": "", "expiry": "2027-01-15"},
            ),
            (
                {"text": "3x frozen dumplings good until 2027-03-01",
                 "today": "2026-12-30"},
                {"name": "frozen dumplings", "qty": 3, "unit": "",
                 "location": "Freezer", "expiry": "2027-03-01"},
            ),
        ]
        for payload, expected in cases:
            status, _, body = self.request("POST", "/api/parse-item", payload)
            self.assertEqual(status, 200, (payload, body))
            got = json.loads(body)
            for k, v in expected.items():
                self.assertEqual(got[k], v, (payload, k, got))
            self.assertEqual(got["raw_text"], payload["text"])

        # Read-only guarantee: calling /api/parse-item must add 0 rows to SQLite.
        with app.db() as conn:
            after_count = conn.execute("SELECT COUNT(*) FROM items").fetchone()[0]
        self.assertEqual(after_count, before_count)

    def test_v533_voice_draft_ui_guards(self):
        for tok in (
            'id="voice-draft"', 'id="voice-mic-btn"', 'id="voice-fill-btn"',
            'id="search-voice-btn"', 'data-tip="voiceDraft"', "voiceDraft:[",
            "window.SpeechRecognition||window.webkitSpeechRecognition",
            "window.isSecureContext", "/api/parse-item", "fillFromVoice()",
        ):
            self.assertIn(tok, app.PAGE)

    def _sample_wav(self, samples=1600, rate=16000):
        buf = io.BytesIO()
        with wave.open(buf, "wb") as wf:
            wf.setnchannels(1)
            wf.setsampwidth(2)
            wf.setframerate(rate)
            wf.writeframes(b"\x00\x00" * samples)
        return buf.getvalue()

    def test_voice_endpoint_auth_singleton_and_search_mode(self):
        wav_bytes = self._sample_wav()
        wav_hdr = {"Content-Type": "audio/wav"}

        # Auth & CSRF enforcement: unauthenticated -> 401, cross-origin -> 403.
        status, _, _ = self.request(
            "POST", "/api/voice?mode=search", wav_bytes,
            headers={"Cookie": "", "Content-Type": "audio/wav"})
        self.assertEqual(status, 401)
        status, _, _ = self.request(
            "POST", "/api/voice?mode=search", wav_bytes,
            headers={"Origin": "https://evil.example", "Content-Type": "audio/wav"})
        self.assertEqual(status, 403)

        # Size cap (413) & empty/invalid WAV rejection (400).
        status, _, _ = self.request(
            "POST", "/api/voice?mode=search", b"",
            headers={"Content-Length": str(app.MAX_VOICE_BYTES + 1), "Content-Type": "audio/wav"})
        self.assertEqual(status, 413)
        status, _, _ = self.request("POST", "/api/voice?mode=search", b"", headers=wav_hdr)
        self.assertEqual(status, 400)
        status, _, _ = self.request("POST", "/api/voice?mode=search", b"not-a-wav", headers=wav_hdr)
        self.assertEqual(status, 400)

        # Without Vosk/model installed, returns 501 with vosk_unavailable code.
        prev_model = app._vosk_model_obj
        prev_vosk = sys.modules.get("vosk")
        prev_env = os.environ.get("FRIDGE_VOSK_MODEL")
        try:
            app._vosk_model_obj = None
            os.environ.pop("FRIDGE_VOSK_MODEL", None)
            sys.modules["vosk"] = None
            status, _, body = self.request(
                "POST", "/api/voice?mode=search", wav_bytes, headers=wav_hdr)
            self.assertEqual(status, 501)
            self.assertEqual(json.loads(body).get("code"), "vosk_unavailable")

            # Mock Vosk with call counter to prove single lazy Model instance is reused.
            created_models = []
            transcripts = [
                "  chicken thighs  ",
                "two packs of chicken thighs in the freezer expires in 10 days",
            ]
            fake_vosk = types.ModuleType("vosk")
            fake_vosk.SetLogLevel = lambda level: None

            class FakeModel:
                def __init__(self, path):
                    self.path = path
                    created_models.append(path)

            class FakeRecognizer:
                def __init__(self, model, rate):
                    self.model = model
                    self.rate = rate
                    self._text = transcripts.pop(0) if transcripts else ""

                def AcceptWaveform(self, chunk):
                    return False

                def FinalResult(self):
                    return json.dumps({"text": self._text})

            fake_vosk.Model = FakeModel
            fake_vosk.KaldiRecognizer = FakeRecognizer
            sys.modules["vosk"] = fake_vosk

            model_dir = self.root / "vosk-model"
            model_dir.mkdir(exist_ok=True)
            os.environ["FRIDGE_VOSK_MODEL"] = str(model_dir)

            with app.db() as conn:
                before_count = conn.execute("SELECT COUNT(*) FROM items").fetchone()[0]

            # 1) Search mode: transcribe-only, skips item parsing, 0 SQLite writes.
            status, _, body = self.request(
                "POST", "/api/voice?mode=search", wav_bytes, headers=wav_hdr)
            self.assertEqual(status, 200, body)
            got_search = json.loads(body)
            self.assertEqual(got_search, {"text": "chicken thighs"})
            self.assertNotIn("draft", got_search)

            # 2) Draft mode: reuses SAME Vosk Model instance, parses draft, 0 SQLite writes.
            status, _, body = self.request(
                "POST", "/api/voice?mode=draft&today=2026-12-30", wav_bytes, headers=wav_hdr)
            self.assertEqual(status, 200, body)
            got_draft = json.loads(body)
            self.assertEqual(
                got_draft["text"],
                "two packs of chicken thighs in the freezer expires in 10 days")
            self.assertEqual(got_draft["draft"]["name"], "chicken thighs")
            self.assertEqual(got_draft["draft"]["qty"], 2)
            self.assertEqual(got_draft["draft"]["unit"], "pack")
            self.assertEqual(got_draft["draft"]["location"], "Freezer")
            self.assertEqual(got_draft["draft"]["expiry"], "2027-01-09")

            # Verify singleton Vosk model (loaded once across both calls) & 0 DB writes.
            self.assertEqual(len(created_models), 1)
            with app.db() as conn:
                after_count = conn.execute("SELECT COUNT(*) FROM items").fetchone()[0]
            self.assertEqual(after_count, before_count)
        finally:
            app._vosk_model_obj = prev_model
            if prev_vosk is None:
                sys.modules.pop("vosk", None)
            else:
                sys.modules["vosk"] = prev_vosk
            if prev_env is None:
                os.environ.pop("FRIDGE_VOSK_MODEL", None)
            else:
                os.environ["FRIDGE_VOSK_MODEL"] = prev_env

    def test_v534_inventory_voice_search_ui_guards(self):
        self.assertEqual(app.APP_VERSION, "5.39")
        # Inventory mic button must run Voice Search in place, NOT switch to +Add.
        self.assertIn(
            'id="search-voice-btn" class="voice-btn" onclick="startVoiceSearch()" '
            'aria-label="Voice search" title="Voice search"',
            app.PAGE)
        self.assertNotIn("openVoiceAdd", app.PAGE)
        # Clear button, pure-JS 16kHz WAV encoder, shared /api/voice hook, and friendly error toast.
        for tok in (
            'id="search-clear"', "clearSearch()", "syncSearchClear()",
            "function encodeWav16k(", "function recordVoice(",
            "function startVoiceSearch()", "function startVoiceDraft()",
            "/api/voice?", "Couldn't hear that — try again",
        ):
            self.assertIn(tok, app.PAGE)
        # Permissions-Policy must allow same-origin microphone for Voice Search & Voice Draft.
        status, headers, _ = self.request("GET", "/")
        self.assertEqual(status, 200)
        pp = headers.get("Permissions-Policy") or headers.get("permissions-policy") or ""
        self.assertIn("microphone=(self)", pp)

    def test_v534_fridge_only_zones_immersive_view_and_door_note(self):
        self.assertEqual(app.LOCATIONS, ("Freezer", "Fridge", "Crisper", "Door"))
        # Add/filter selectors must only offer fridge compartments (with icons) and raw/cooked kinds.
        loc_sel = app.PAGE.split('id="location"', 1)[1].split("</select>", 1)[0]
        flt_zone = app.PAGE.split('id="sp-zone-pills"', 1)[1].split("</div>", 1)[0]
        kind_sel = app.PAGE.split('id="kind"', 1)[1].split("</select>", 1)[0]
        for zone, ico in (("Freezer", "❄️"), ("Fridge", "🧊"), ("Crisper", "🥬"), ("Door", "🚪")):
            self.assertIn(f'<option value="{zone}">{ico} {zone}</option>', loc_sel)
            self.assertIn(f'data-zone="{zone}"', flt_zone)
            self.assertIn(f"{ico} {zone}", flt_zone)
        for non_fridge in ("Pantry", "Counter", "Cabinet", "Bathroom", "Household"):
            self.assertNotIn(non_fridge, loc_sel)
            self.assertNotIn(non_fridge, flt_zone)
        self.assertNotIn("household", kind_sel)
        self.assertIn('<option value="raw">🥕 Fresh</option>', kind_sel)
        self.assertIn('<option value="cooked">🍱 Cooked / Leftover</option>', kind_sel)
        self.assertNotIn("🥬 Raw", kind_sel)
        # 4-mode +Add switcher (Manual | Voice | Scan | Quick) + collapsed More options.
        sub_add = app.PAGE.split('id="sub-add"', 1)[1].split('id="sub-items"', 1)[0]
        for tok in (
            'id="add-mode-manual"', 'id="add-mode-voice"',
            'id="add-mode-scan"', 'id="add-mode-quick"',
            'id="add-panel-manual"', 'id="add-panel-voice"',
            'id="add-panel-scan"', 'id="add-panel-quick"',
            'id="more-opt-head"', 'id="more-opt-box"',
            'id="frequent-list"', "📌 Pinned", "🔁 Frequent",
        ):
            self.assertIn(tok, sub_add)
        i_form = sub_add.index('class="add-form"')
        i_exp = sub_add.index('add-exp-chips')
        i_more = sub_add.index('id="more-opt-head"')
        i_cta = sub_add.index('id="addbtn"')
        self.assertTrue(i_form < i_exp < i_more < i_cta)
        # Scan tab: 2x2 button grid including Import receipt revealing Scan receipt + Upload from Photo/File.
        scan_panel = sub_add.split('id="add-panel-scan"', 1)[1].split('id="add-panel-quick"', 1)[0]
        scan_grid = scan_panel.split('class="scan-grid"', 1)[1].split('id="scan-status"', 1)[0]
        self.assertIn('id="receipt-head"', scan_grid)
        self.assertIn('class="photo-btn" id="receipt-head"', scan_grid)
        self.assertIn("📷 Scan receipt", scan_panel)
        self.assertIn("🖼️ Upload from Photo/File", scan_panel)
        # Unified single full-width item detail panel across Fridge View and List View, unified expiry pill, Date added popover, Move dropdown, and compartment hint.
        for tok in (
            ".detail-full{position:relative;z-index:12;width:100%}",
            "detail-block",
            'class="st-ico-btn"',
            'class="st-close"',
            'class="st-added-wrap"',
            'class="st-move-trigger"',
            'class="st-shop-btn',
            "Tap item for details",
            "function formatExactDate(",
            "function detailExpiryHtml(",
            "No expiry date",
        ):
            self.assertIn(tok, app.PAGE)
        # Immersive Fridge View, closed-door HUD + sticky note, compact view toggle, and 1-tap zone move hooks.
        for tok in (
            'id="door-hud"', 'id="door-note"', 'id="view-toggle-btn"', 'id="sort-menu-btn"',
            "fridge-cab", "fridge-led", "shelf-ledge", "door-rail", "drawer-grip",
            "function setInvView(", "function toggleInvView(", "function moveZone(", "function editDoorNote(",
            "function toggleTempUnit(", "function quickAddZone(", "function resetFilters(",
            ":focus-visible", "Non-fridge (cleanup)",
        ):
            self.assertIn(tok, app.PAGE)
        # Uniform SVG icons across all 5 bottom nav tabs & no one-sided cooked stripe border.
        tabs_html = app.PAGE.split('<div class="tabs">', 1)[1].split("</div>", 1)[0]
        self.assertEqual(tabs_html.count("<svg "), 5)
        self.assertNotIn("border-left:5px solid #f97316", app.PAGE)

        # Spoken parser understands Crisper drawer.
        status, _, body = self.request(
            "POST", "/api/parse-item",
            {"text": "2 bags of spinach in the crisper drawer expires in 5 days",
             "today": "2026-12-30"})
        self.assertEqual(status, 200)
        got = json.loads(body)
        self.assertEqual(got["location"], "Crisper")
        self.assertEqual(got["name"], "spinach")

        # 1-tap zone move via PATCH /api/items/<id> accepts valid zones and rejects non-fridge zones.
        status, _, body = self.request(
            "POST", "/api/items",
            {"name": "Chicken Thighs", "qty": 2, "unit": "pack", "location": "Freezer"})
        self.assertEqual(status, 201)
        item_id = json.loads(body)["id"]
        status, _, _ = self.request("PATCH", f"/api/items/{item_id}", {"location": "Pantry"})
        self.assertEqual(status, 400)
        status, _, _ = self.request("PATCH", f"/api/items/{item_id}", {"location": "Crisper"})
        self.assertEqual(status, 200)
        with app.db() as conn:
            loc = conn.execute("SELECT location FROM items WHERE id=?", (item_id,)).fetchone()[0]
        self.assertEqual(loc, "Crisper")

        # Door sticky note persists via /api/settings (cookie-only) and returns in /api/bootstrap.
        status, _, _ = self.request(
            "POST", "/api/settings", {"door_note": "  Defrost chicken   tonight  "})
        self.assertEqual(status, 200)
        status, _, body = self.request("GET", "/api/bootstrap")
        self.assertEqual(status, 200)
        self.assertEqual(json.loads(body)["settings"].get("door_note"), "Defrost chicken tonight")

        # Receipt parser flags produce -> Crisper (fridge=True) and household/grocery -> fridge=False.
        parsed = app.parse_receipt("PRODUCE\nSPINACH 2.99\nHOUSEHOLD\nPAPER TOWELS 8.99\n")
        by_name = {p["name"]: p for p in parsed}
        self.assertEqual(by_name["Spinach"]["location"], "Crisper")
        self.assertTrue(by_name["Spinach"]["fridge"])
        self.assertFalse(by_name["Paper Towels"]["fridge"])

        # Bearer API token must not delete background or door photo (cookie-only admin routes).
        app.API_TOKEN = "test-api-token"
        for route in ("/api/background", "/api/door-photo"):
            st, _, _ = self.request(
                "DELETE", route, headers={"Authorization": "Bearer test-api-token"})
            self.assertEqual(st, 403, route)

    def test_v535_hybrid_quick_pinned_and_frequent(self):
        # Auth check on /api/quick.
        st_unauth, _, _ = self.request("GET", "/api/quick", headers={"Cookie": ""})
        self.assertEqual(st_unauth, 401)

        with app.db() as conn:
            conn.execute("DELETE FROM presets")
            conn.commit()

        # Pin one cooked leftover preset (verifies kind persistence too).
        st, _, _ = self.request("POST", "/api/presets", {
            "name": "Braised Pork", "qty": 1, "unit": "tub",
            "location": "Fridge", "expiry_days": 4, "kind": "cooked",
        })
        self.assertEqual(st, 201)

        # Seed history:
        # - Braised Pork x3 (should be EXCLUDED from frequent because it is pinned)
        # - Oat Milk x3 (highest count, shelf life 10d & 14d -> median 12d, Door)
        # - Salmon x2 (newer recency 2026-12-29, Freezer, cooked)
        # - Blueberries x2 (older recency 2026-12-20, Crisper)
        # - Rare Truffle x1 (count < 2 -> EXCLUDED)
        # - Plus 8 extra 2x items to prove hard cap at 8.
        rows = [
            ("Braised Pork", 1, "tub", "Fridge", "2026-12-24", "2026-12-20", "2026-12-23", "cooked"),
            ("Braised Pork", 1, "tub", "Fridge", "2026-12-14", "2026-12-10", "2026-12-13", "cooked"),
            ("Braised Pork", 1, "tub", "Fridge", "2026-12-04", "2026-12-01", "2026-12-03", "cooked"),
            ("Oat Milk", 1, "carton", "Door", "2026-12-30", "2026-12-16", "2026-12-28", "raw"),
            ("Oat Milk", 1, "carton", "Door", "2026-12-12", "2026-12-02", "2026-12-10", "raw"),
            ("Oat Milk", 1, "carton", "Door", "", "2026-11-20", "2026-11-25", "raw"),
            ("Salmon", 2, "lb", "Freezer", "2027-01-29", "2026-12-29", "2026-12-29", "cooked"),
            ("Salmon", 1, "lb", "Freezer", "2027-01-05", "2026-12-06", "2026-12-15", "raw"),
            ("Blueberries", 1, "pack", "Crisper", "2026-12-25", "2026-12-18", "2026-12-20", "raw"),
            ("Blueberries", 1, "pack", "Crisper", "2026-12-12", "2026-12-05", "2026-12-09", "raw"),
            ("Rare Truffle", 1, "Pcs", "Fridge", "2026-12-30", "2026-12-28", "2026-12-29", "raw"),
        ]
        for idx in range(8):
            rows.append((f"Extra Item {idx}", 1, "pack", "Fridge", "2026-12-10", "2026-12-05", f"2026-12-0{idx+1}", "raw"))
            rows.append((f"Extra Item {idx}", 1, "pack", "Fridge", "2026-11-10", "2026-11-05", "2026-11-08", "raw"))

        with app.db() as conn:
            conn.executemany(
                "INSERT INTO history(name,qty,unit,location,expiry,added,removed,reason,wasted,kind) "
                "VALUES(?,?,?,?,?,?,?,'used_up',0,?)", rows)
            conn.commit()

        st, _, body = self.request("GET", "/api/quick")
        self.assertEqual(st, 200, body)
        data = json.loads(body)
        pinned = data["pinned"]
        freq = data["frequent"]

        self.assertEqual(len(pinned), 1)
        self.assertEqual(pinned[0]["name"], "Braised Pork")
        self.assertEqual(pinned[0]["kind"], "cooked")

        # Hard cap at 8, excludes pinned ("Braised Pork") and count<2 ("Rare Truffle").
        self.assertEqual(len(freq), 8)
        names = [f["name"] for f in freq]
        self.assertNotIn("Braised Pork", names)
        self.assertNotIn("Rare Truffle", names)

        # Ranked by count DESC (Oat Milk x3 first), then recency DESC (Salmon 12-29 before Blueberries 12-20).
        self.assertEqual(names[0], "Oat Milk")
        self.assertEqual(names[1], "Salmon")
        self.assertEqual(names[2], "Blueberries")

        # Typical shelf-life days computed dynamically (never a stale static expiry date).
        oat = freq[0]
        self.assertEqual(oat["count"], 3)
        self.assertEqual(oat["location"], "Door")
        self.assertEqual(oat["expiry_days"], 12)
        self.assertNotIn("expiry", oat)

        sal = freq[1]
        self.assertEqual(sal["qty"], 2)
        self.assertEqual(sal["unit"], "lb")
        self.assertEqual(sal["location"], "Freezer")
        self.assertEqual(sal["kind"], "cooked")
        self.assertEqual(sal["expiry_days"], 30)

    def test_v537_cook_clear_notes_api_logs_and_settings_layout(self):
        # Cook clear button + finally guard.
        self.assertIn('id="cook-clear-btn"', app.PAGE)
        self.assertIn("function clearCook()", app.PAGE)
        self.assertIn("Clear suggestions", app.PAGE)

        # Settings layout: everyday items outside #dev-tools-box; admin/dev tools grouped inside.
        view_set = app.PAGE.split('id="view-set"', 1)[1].split("</main>", 1)[0]
        before_dev, dev_box = view_set.split('id="dev-tools-box"', 1)
        for everyday in ("Appearance", "Photos &amp; Door Magnets", "Expiry notifications", "Staples", 'id="notes-head"'):
            self.assertIn(everyday, before_dev)
        for dev_item in ('id="logs-head"', 'id="hist-head"', "Data &amp; backups", "Time zone", "Change password"):
            self.assertIn(dev_item, dev_box)

        # Feedback / Notes CRUD + auth + validation.
        self.assertEqual(self.request("GET", "/api/notes", headers={"Cookie": ""})[0], 401)
        self.assertEqual(self.request("POST", "/api/notes", {"text": "   "})[0], 400)
        st, _, body = self.request("POST", "/api/notes", {"text": "Add dark mode contrast check", "author": "Phong"})
        self.assertEqual(st, 201, body)
        note = json.loads(body)
        self.assertEqual(note["text"], "Add dark mode contrast check")
        self.assertEqual(note["author"], "Phong")
        st, _, body = self.request("GET", "/api/notes")
        self.assertEqual(st, 200)
        self.assertEqual(len(json.loads(body)), 1)
        self.assertEqual(self.request("DELETE", f"/api/notes/{note['id']}")[0], 200)
        self.assertEqual(json.loads(self.request("GET", "/api/notes")[2]), [])

        # API Call Logs: cookie-only admin route, logs Browser / API Token / Unauthenticated without secrets.
        app.API_TOKEN = "super-secret-token-xyz"
        self.assertEqual(self.request("GET", "/api/logs", headers={"Cookie": ""})[0], 401)
        self.assertEqual(
            self.request("GET", "/api/logs", headers={"Authorization": "Bearer super-secret-token-xyz"})[0], 403)
        self.assertEqual(
            self.request("DELETE", "/api/logs", headers={"Authorization": "Bearer super-secret-token-xyz"})[0], 403)

        # Trigger calls from Browser, Shortcuts API Token, and Unauthenticated client.
        self.request("GET", "/api/items", headers={"User-Agent": "Mozilla/5.0 (iPhone)"})
        self.request("GET", "/api/items", headers={
            "Authorization": "Bearer super-secret-token-xyz",
            "User-Agent": "BackgroundShortcutRunner/1.0 CFNetwork",
        })
        self.request("GET", "/api/items", headers={"Cookie": "", "User-Agent": "curl/8.0"})

        st, _, body = self.request("GET", "/api/logs")
        self.assertEqual(st, 200)
        # Ensure secrets are NEVER persisted or returned in logs.
        self.assertNotIn("super-secret-token-xyz", body.decode("utf-8"))
        self.assertNotIn("test-password-123", body.decode("utf-8"))
        logs = json.loads(body)["logs"]
        # GET /api/logs must not spam itself.
        self.assertFalse(any(l["method"] == "GET" and l["path"] == "/api/logs" for l in logs))
        actors_clients = {(l["actor"], l["client"], l["status"]) for l in logs if l["path"] == "/api/items"}
        self.assertIn(("Browser", "iPhone", 200), actors_clients)
        self.assertIn(("API Token", "Shortcuts", 200), actors_clients)
        self.assertIn(("Unauthenticated", "curl", 401), actors_clients)

        # Filter by actor & errors.
        tok_logs = json.loads(self.request("GET", "/api/logs?actor=API%20Token")[2])["logs"]
        self.assertTrue(len(tok_logs) >= 1 and all(l["actor"] == "API Token" for l in tok_logs))
        err_logs = json.loads(self.request("GET", "/api/logs?status=err")[2])["logs"]
        self.assertTrue(len(err_logs) >= 1 and all(l["status"] >= 400 for l in err_logs))

        # Clear logs via cookie auth.
        self.assertEqual(self.request("DELETE", "/api/logs")[0], 200)
        after_clear = json.loads(self.request("GET", "/api/logs")[2])["logs"]
        # Only the DELETE /api/logs itself (or empty) remains — prior /api/items calls are gone.
        self.assertFalse(any(l["path"] == "/api/items" for l in after_clear))

    def test_v537_ai_sort_cook_plan_bought_zone_and_ui_upgrade(self):
        # 1. UI guards: +Add uniform field geometry, Settings chevron single-rotation, Spotlight Icon relocated, Search/Sort/Cook Plan markup.
        self.assertIn(".add-form input,.add-form select{height:46px;font-size:16px", app.PAGE)
        self.assertNotIn("btn.querySelector('.chevron').textContent=open?'▼':'▶'", app.PAGE)
        self.assertIn(".setting-body{padding:10px 0 14px}", app.PAGE)
        self.assertIn('id="edit-genicon-wrap"', app.PAGE)
        tray_src = app.PAGE.split("const renderItemDetail=i=>{", 1)[1].split("const tileHtml=i=>", 1)[0]
        self.assertNotIn("genIcon(", tray_src)
        self.assertNotIn("🎨 Icon", tray_src)
        self.assertIn("const listRowHtml=i=>{", app.PAGE)
        self.assertIn('class="detail-full">${renderItemDetail(i)}', app.PAGE)
        self.assertIn('class="detail-full">${renderItemDetail(selItem)}', app.PAGE)
        self.assertIn("fzone-ico", app.PAGE)
        for tok in (
            'id="search-suggest"', 'id="sort-popover"', 'id="ai-sort-input"',
            'id="ai-sort-banner"', 'id="tab-cook"', 'id="view-cook"',
            'id="cook-style"', 'id="cook-diet"', 'id="cook-plan-list"',
            "SEARCH_HINTS", "toggleThemeQuick()", "confirmBought(", "saveToCookPlan(",
        ):
            self.assertIn(tok, app.PAGE)

        # 2. Shopping Bought custom compartment override + default_location metadata.
        st, _, body = self.request("POST", "/api/shopping", {"name": "Ice Cream", "qty": 1})
        self.assertEqual(st, 201)
        shop_id = json.loads(body)["id"]
        shop_rows = json.loads(self.request("GET", "/api/shopping")[2])
        self.assertEqual(shop_rows[0]["default_location"], "Freezer")
        # Invalid location rejected with 400.
        self.assertEqual(
            self.request("POST", f"/api/shopping/{shop_id}/bought", {"location": "Pantry"})[0], 400)
        # Valid explicit location override respected.
        st, _, body = self.request("POST", f"/api/shopping/{shop_id}/bought", {"location": "Door"})
        self.assertEqual(st, 201, body)
        self.assertEqual(json.loads(body)["location"], "Door")

        # 3. AI Custom Sort (/api/ai-sort): auth, CSRF, validation, 0 DB writes, local fallback & Gemini path.
        self.assertEqual(
            self.request("POST", "/api/ai-sort", {"prompt": "high protein"}, headers={"Cookie": ""})[0], 401)
        self.assertEqual(
            self.request("POST", "/api/ai-sort", {"prompt": "high protein"},
                         headers={"Origin": "https://evil.example"})[0], 403)
        self.assertEqual(self.request("POST", "/api/ai-sort", {"prompt": "   "})[0], 400)
        self.assertEqual(self.request("POST", "/api/ai-sort", {"prompt": "x" * 201})[0], 400)

        id_lettuce = json.loads(self.request(
            "POST", "/api/items", {"name": "Romaine Lettuce", "qty": 1, "location": "Crisper", "expiry": "2027-01-20"})[2])["id"]
        id_chicken = json.loads(self.request(
            "POST", "/api/items", {"name": "Chicken Breast", "qty": 2, "location": "Fridge", "expiry": "2027-01-15"})[2])["id"]
        with app.db() as conn:
            before_cnt = conn.execute("SELECT COUNT(*) FROM items").fetchone()[0]

        prev_gemini = app._gemini_text
        try:
            # Offline / no-Gemini fallback
            app._gemini_text = lambda prompt: None
            st, _, body = self.request("POST", "/api/ai-sort", {"prompt": "High protein dinner"})
            self.assertEqual(st, 200, body)
            got = json.loads(body)
            self.assertEqual(got["source"], "local")
            self.assertLess(got["ids"].index(id_chicken), got["ids"].index(id_lettuce))

            # Gemini-powered ranking path
            app._gemini_text = lambda prompt: {"ids": [id_lettuce, id_chicken], "reason": "Salad first"}
            st, _, body = self.request("POST", "/api/ai-sort", {"prompt": "Light salad"})
            self.assertEqual(st, 200, body)
            got_ai = json.loads(body)
            self.assertEqual(got_ai["source"], "ai")
            self.assertEqual(got_ai["ids"][:2], [id_lettuce, id_chicken])
            self.assertEqual(got_ai["reason"], "Salad first")
        finally:
            app._gemini_text = prev_gemini

        with app.db() as conn:
            self.assertEqual(conn.execute("SELECT COUNT(*) FROM items").fetchone()[0], before_cnt)

        # 4. Cook endpoint: pantry basics stripped from missing + meal_style & diet forwarded in prompt.
        seen_prompts = []
        prev_gemini = app._gemini_text
        try:
            def fake_cook_gemini(prompt):
                seen_prompts.append(prompt)
                return {"recipes": [{
                    "title": "Lemongrass Chicken Bowl",
                    "uses": ["Chicken Breast", "Romaine Lettuce"],
                    "missing": [
                        "salt", "black pepper", "1 tsp salt", "olive oil",
                        "salt & pepper", "water", "soy sauce", "muối",
                        "lemongrass", "coconut milk",
                    ],
                    "steps": "Sear chicken with lemongrass and serve over greens.",
                }]}
            app._gemini_text = fake_cook_gemini
            st, _, body = self.request("POST", "/api/cook", {
                "cuisine": "Vietnamese",
                "meal_style": "high-protein",
                "diet": "low-carb",
            })
            self.assertEqual(st, 200, body)
            rec = json.loads(body)["recipes"][0]
            self.assertEqual(rec["missing"], ["lemongrass", "coconut milk"])
            self.assertIn("high-protein", seen_prompts[0])
            self.assertIn("low-carb / keto", seen_prompts[0])
            self.assertIn("Do NOT include basic household pantry staples", seen_prompts[0])
        finally:
            app._gemini_text = prev_gemini

        # 5. Cook Plan CRUD + priority sort order + bootstrap inclusion.
        self.assertEqual(self.request("GET", "/api/cook-plan", headers={"Cookie": ""})[0], 401)
        self.assertEqual(self.request("POST", "/api/cook-plan", {"title": "   "})[0], 400)
        st, _, b1 = self.request("POST", "/api/cook-plan", {
            "title": "Regular Stir Fry",
            "uses": ["Chicken Breast"],
            "missing": ["salt", "ginger"],
            "steps": "Cook fast.",
            "cuisine": "Vietnamese",
            "meal_style": "quick",
            "diet": "gluten-free",
            "priority": 0,
        })
        self.assertEqual(st, 201, b1)
        p1 = json.loads(b1)
        self.assertEqual(p1["missing"], ["ginger"])
        self.assertEqual(p1["priority"], 0)

        st, _, b2 = self.request("POST", "/api/cook-plan", {
            "title": "Priority Salmon",
            "uses": ["Salmon"],
            "missing": ["dill"],
            "steps": "Pan sear.",
            "priority": 1,
        })
        self.assertEqual(st, 201, b2)
        p2 = json.loads(b2)
        # Priority item must appear first in GET /api/cook-plan and /api/bootstrap.
        plan = json.loads(self.request("GET", "/api/cook-plan")[2])
        self.assertEqual([x["id"] for x in plan[:2]], [p2["id"], p1["id"]])
        boot = json.loads(self.request("GET", "/api/bootstrap")[2])
        self.assertEqual([x["id"] for x in boot["cook_plan"][:2]], [p2["id"], p1["id"]])

        # Toggle priority on p1 -> now p1 is priority=1.
        st, _, pt = self.request("PATCH", f"/api/cook-plan/{p1['id']}", {})
        self.assertEqual(st, 200, pt)
        self.assertEqual(json.loads(pt)["priority"], 1)

        # Delete both.
        self.assertEqual(self.request("DELETE", f"/api/cook-plan/{p1['id']}")[0], 200)
        self.assertEqual(self.request("DELETE", f"/api/cook-plan/{p2['id']}")[0], 200)
        self.assertEqual(json.loads(self.request("GET", "/api/cook-plan")[2]), [])

        # 6. Reserve inventory item quantity into Cook Plan (2 -> "1 + 1" right-side yellow, note format, inline Edit, Type label).
        for tok in ("st-plan-btn", "st-plan-pop", "qty-plan-num", "plan-note-btn", "plan-note-pop",
                    "confirmAddToPlan(", "reserved for cooking.", "startInlineEdit(", "saveInlineEdit(",
                    '<label for="kind">Type</label>'):
            self.assertIn(tok, app.PAGE)
        self.assertNotIn('<label for="kind">Prep</label>', app.PAGE)
        self.assertEqual(
            self.request("POST", f"/api/items/{id_chicken}/plan", {"qty": 1}, headers={"Cookie": ""})[0], 401)
        # Reject exceeding available qty (chicken has qty=2).
        self.assertEqual(self.request("POST", f"/api/items/{id_chicken}/plan", {"qty": 5})[0], 400)
        st, _, pb = self.request("POST", f"/api/items/{id_chicken}/plan", {"qty": 1})
        self.assertEqual(st, 200, pb)
        res = json.loads(pb)
        self.assertEqual(res["qty"], 2.0)
        self.assertEqual(res["planned_qty"], 1.0)
        self.assertEqual(res["free_qty"], 1.0)
        # Item reflects planned_qty=1 and Cook Plan contains the linked entry.
        inv_chicken = [x for x in json.loads(self.request("GET", "/api/items")[2]) if x["id"] == id_chicken][0]
        self.assertEqual(inv_chicken["planned_qty"], 1.0)
        cp_rows = json.loads(self.request("GET", "/api/cook-plan")[2])
        self.assertEqual(len(cp_rows), 1)
        self.assertEqual(cp_rows[0]["item_id"], id_chicken)
        self.assertEqual(cp_rows[0]["planned_qty"], 1.0)
        # Removing from Cook Plan without cooked=1 releases planned_qty back to 0.
        self.assertEqual(self.request("DELETE", f"/api/cook-plan/{cp_rows[0]['id']}")[0], 200)
        inv_after_unplan = [x for x in json.loads(self.request("GET", "/api/items")[2]) if x["id"] == id_chicken][0]
        self.assertEqual(inv_after_unplan["planned_qty"], 0.0)
        self.assertEqual(inv_after_unplan["qty"], 2.0)
        # Adding 1 again and deleting with cooked=1 deducts 1 from total qty (2 -> 1) and resets planned_qty to 0.
        cp_id2 = json.loads(self.request("POST", f"/api/items/{id_chicken}/plan", {"qty": 1})[2])["cook_plan_id"]
        self.assertEqual(self.request("DELETE", f"/api/cook-plan/{cp_id2}?cooked=1")[0], 200)
        inv_after_cook = [x for x in json.loads(self.request("GET", "/api/items")[2]) if x["id"] == id_chicken][0]
        self.assertEqual(inv_after_cook["qty"], 1.0)
        self.assertEqual(inv_after_cook["planned_qty"], 0.0)

    def test_v538_unified_detail_cook_plan_sort_filter_and_dev_guards(self):
        # 1. Production app.py must stay 100% free of dev preview watcher/reload hooks.
        app_src = Path(app.__file__).read_text(encoding="utf-8")
        self.assertNotIn("__preview_mtime", app_src)
        self.assertNotIn("PREVIEW_RELOADING", app_src)
        # 2. _scratch/ sandbox folder must be gitignored.
        gitignore = (Path(app.__file__).parent / ".gitignore").read_text(encoding="utf-8")
        self.assertIn("_scratch/", gitignore.splitlines())
        # 3. Single unified full-width detail card (no 2-card Spotlight split), amber->green shopping toggle, no-wrap expiry pill, and Search bar above urgent pills.
        self.assertNotIn("shelf-spotlight", app.PAGE)
        self.assertNotIn("tileHtml(selItem)", app.PAGE)
        self.assertLess(app.PAGE.index('id="inv-toolbar"'), app.PAGE.index('id="urgent-strip"'))
        for tok in (
            "const renderItemDetail=i=>{",
            'class="detail-full">${renderItemDetail(i)}',
            'class="detail-full">${renderItemDetail(selItem)}',
            'class="st-top"',
            'class="st-hero-ico"',
            "width:68px;height:68px;flex:0 0 68px;border-radius:16px",
            ".shelf-grid.cols-2{grid-template-columns:repeat(2,minmax(0,1fr))}",
            ".detail-bay{position:relative;z-index:12;margin:10px 0 12px",
            "function isInShopping(i)",
            ".st-shop-btn.added{",
            "✓ In shopping list",
            "white-space:nowrap;max-width:100%;overflow:hidden;text-overflow:ellipsis",
            "@media (max-width:520px){",
        ):
            self.assertIn(tok, app.PAGE)
        # 4. Cook Plan first sort, composable In Cook Plan & Fresh filters, collapsed .in-plan indicator, active indicator & reset.
        sort_pills = app.PAGE.split('id="sp-sort-pills"', 1)[1].split("</div>", 1)[0]
        self.assertIn('data-sort="cook_plan"', sort_pills)
        self.assertIn("🍳 Cook Plan first", sort_pills)
        flt_pills = app.PAGE.split('id="sp-filter-pills"', 1)[1].split("</div>", 1)[0]
        self.assertIn('id="sp-plan-filter"', flt_pills)
        self.assertIn("🍳 In Cook Plan", flt_pills)
        self.assertIn('data-flt="raw"', flt_pills)
        self.assertIn("🥕 Fresh", flt_pills)
        for tok in (
            "let sortBy='expiry', quickFilter='all', planFilter=false",
            "function isInCookPlan(i)",
            "function sortInventoryItems(list)",
            "if(sortBy==='cook_plan'){",
            "function togglePlanFilter()",
            "if(planFilter) shown=shown.filter(isInCookPlan);",
            "if(v==='all') planFilter=false;",
            "Boolean(aiSortIds||sortBy!=='expiry'||effFlt!=='all'||planFilter||zoneFilter)",
            ".shelf-item.in-plan{",
            ".list-row.in-plan{",
            "No items are in your Cook Plan yet.",
            "Clear filter",
        ):
            self.assertIn(tok, app.PAGE)
        # 5. Verify hand-grip route is removed & Cook Plan reservation / shopping toggle data flow.
        st_hg, _, _ = self.request("GET", "/hand-grip.png")
        self.assertEqual(st_hg, 404)
        st, _, b_a = self.request("POST", "/api/items", {
            "name": "Zebra Squash", "qty": 2, "unit": "Pcs", "location": "Fridge", "expiry": "2027-01-10"})
        self.assertEqual(st, 201)
        id_a = json.loads(b_a)["id"]
        st, _, b_b = self.request("POST", "/api/items", {
            "name": "Apple Slices", "qty": 2, "unit": "pack", "location": "Fridge", "expiry": "2027-01-03"})
        self.assertEqual(st, 201)
        id_b = json.loads(b_b)["id"]
        # Reserve Zebra Squash (later expiry) in Cook Plan; bootstrap must reflect planned_qty > 0 and item_id in cook_plan.
        self.assertEqual(self.request("POST", f"/api/items/{id_a}/plan", {"qty": 1})[0], 200)
        boot = json.loads(self.request("GET", "/api/bootstrap")[2])
        by_id = {x["id"]: x for x in boot["items"]}
        self.assertEqual(by_id[id_a]["planned_qty"], 1.0)
        self.assertEqual(by_id[id_b]["planned_qty"], 0.0)
        # Verify exact sort priority (Cook Plan first -> expiry soonest -> name A-Z) on bootstrap items.
        fridge_items = [x for x in boot["items"] if x["location"] == "Fridge"]
        cp_item_ids = {cp["item_id"] for cp in boot["cook_plan"] if cp.get("item_id")}
        ordered = sorted(
            fridge_items,
            key=lambda x: (0 if (x["planned_qty"] > 0 or x["id"] in cp_item_ids) else 1,
                           x["expiry"] or "9999", x["name"].lower()),
        )
        self.assertEqual(ordered[0]["id"], id_a)
        # Composable filter: In Cook Plan AND Fresh keeps Zebra Squash only.
        filtered = [x for x in fridge_items
                    if (x["planned_qty"] > 0 or x["id"] in cp_item_ids) and x["kind"] != "cooked"]
        self.assertEqual([x["id"] for x in filtered], [id_a])

    def test_v538_cook_plan_manager_ai_assist_smart_matching_and_sync(self):
        # 1. UI guards: collapsible sections, empty state, modal, inline AI assistant, undo banner, and promote flow.
        for tok in (
            'id="cook-plan-head"', 'id="cook-plan-body"', 'id="cook-plan-badge"',
            'id="cook-ideas-head"', 'id="cook-ideas-body"', "toggleCookSection('plan')",
            "toggleCookSection('ideas')", "+ New Plan", "✦ Ask AI",
            'id="cp-modal"', 'id="cp-title"', 'id="cp-date"', 'id="cp-fridge-chips"',
            'id="cp-miss-input"', 'id="cp-miss-chips"', 'id="cp-steps"',
            "Green = in fridge", "Yellow = not in fridge",
            'id="cp-ai-toggle"', 'id="cp-ai-box"', 'id="cp-ai-prompt"',
            'id="cp-ai-undo"', "Undo AI fill", "Save Plan",
            "+ Add to dish", "✏️ Edit", "+ Add to Cook Plan", "✓ Added to Cook Plan",
            "cp.fridge_item_ids.includes(i.id)",
        ):
            self.assertIn(tok, app.PAGE)
        # Ensure Section 2 info button is NOT nested inside cook-ideas-head <button>.
        idx_h = app.PAGE.index('id="cook-ideas-head"')
        end_h = app.PAGE.index("</button>", idx_h)
        idx_tip = app.PAGE.index('data-tip="cook"', idx_h)
        self.assertGreater(idx_tip, end_h)
        # Cook Plan must start empty (never auto-generated / pre-populated).
        self.assertEqual(json.loads(self.request("GET", "/api/cook-plan")[2]), [])

        # 2. Seed fridge items to test smart green vs. yellow matching & false-positive guards.
        def add_item(name, expiry="2027-01-15", loc="Fridge", kind="raw"):
            st, _, b = self.request("POST", "/api/items", {
                "name": name, "qty": 2, "unit": "pack", "location": loc, "expiry": expiry, "kind": kind
            })
            self.assertEqual(st, 201, b)
            return json.loads(b)["id"]

        id_salmon = add_item("Salmon Steak", "2027-01-20")
        id_spinach = add_item("Spinach", "2027-01-05")
        id_yogurt = add_item("Greek Yogurt", "2027-01-12")
        id_eggs = add_item("Eggs", "2027-01-18")
        id_coconut = add_item("Fresh Coconut", "2027-01-08")
        id_milk = add_item("Organic Milk", "2027-01-04", loc="Door")

        # 3. Manual Cook Plan CRUD + optional target_date validation + smart green/yellow reconciliation.
        self.assertEqual(
            self.request("POST", "/api/cook-plan", {"title": "Bad Date", "target_date": "13/99/2027"})[0], 400
        )
        st, _, b_create = self.request("POST", "/api/cook-plan", {
            "title": "Garlic Butter Salmon",
            "target_date": "",
            "fridge_item_ids": [id_salmon],
            # "fresh baby spinach" & "2 large eggs" match live fridge items -> must move to GREEN, NOT duplicate in missing!
            # "soy sauce" kept because manual keep_basics=True; "eggplant" & "coconut milk" must NOT false-match Eggs/Coconut/Milk.
            "missing": ["fresh baby spinach", "2 large eggs", "garlic", "soy sauce", "eggplant", "coconut milk"],
            "steps": "Sear salmon and wilt spinach.",
            "keep_basics": True,
        })
        self.assertEqual(st, 201, b_create)
        cp = json.loads(b_create)
        self.assertEqual(cp["title"], "Garlic Butter Salmon")
        self.assertEqual(cp["target_date"], "")
        self.assertEqual(set(cp["fridge_item_ids"]), {id_salmon, id_spinach, id_eggs})
        self.assertEqual(cp["missing"], ["garlic", "soy sauce", "eggplant", "coconut milk"])

        # Edit existing plan (set target_date, update title/notes, link Greek Yogurt).
        st, _, b_edit = self.request("PATCH", f"/api/cook-plan/{cp['id']}", {
            "title": "Herbed Garlic Salmon",
            "target_date": "2027-01-09",
            "fridge_item_ids": [id_salmon, id_spinach],
            "missing": ["lemon", "yogurt"],
            "steps": "Pan sear 4 min per side.",
            "keep_basics": True,
        })
        self.assertEqual(st, 200, b_edit)
        cp_ed = json.loads(b_edit)
        self.assertEqual(cp_ed["title"], "Herbed Garlic Salmon")
        self.assertEqual(cp_ed["target_date"], "2027-01-09")
        # "yogurt" in missing must auto-match Greek Yogurt (green) and not stay in yellow missing!
        self.assertEqual(set(cp_ed["fridge_item_ids"]), {id_salmon, id_spinach, id_yogurt})
        self.assertEqual(cp_ed["missing"], ["lemon"])

        # Quick "+ Add to dish" via PATCH: fridge match -> green, non-fridge -> yellow.
        st, _, b_qa1 = self.request("PATCH", f"/api/cook-plan/{cp['id']}", {"add_ingredient": "milk"})
        self.assertEqual(st, 200, b_qa1)
        qa1 = json.loads(b_qa1)
        self.assertEqual(qa1.get("matched_fridge"), "Organic Milk")
        self.assertIn(id_milk, qa1["fridge_item_ids"])
        self.assertEqual(qa1["missing"], ["lemon"])

        st, _, b_qa2 = self.request("PATCH", f"/api/cook-plan/{cp['id']}", {"add_ingredient": "fresh dill"})
        self.assertEqual(st, 200, b_qa2)
        qa2 = json.loads(b_qa2)
        self.assertEqual(qa2["missing"], ["lemon", "fresh dill"])

        # 4. Inline AI Dish Assistant endpoint (/api/cook-plan/ai-assist): auth, CSRF, validation, smart matching, 0 DB writes.
        self.assertEqual(
            self.request("POST", "/api/cook-plan/ai-assist", {"prompt": "salmon bowl"}, headers={"Cookie": ""})[0], 401
        )
        self.assertEqual(
            self.request("POST", "/api/cook-plan/ai-assist", {"prompt": "salmon bowl"},
                         headers={"Origin": "https://evil.example"})[0], 403
        )
        self.assertEqual(self.request("POST", "/api/cook-plan/ai-assist", {"prompt": "   "})[0], 400)
        self.assertEqual(self.request("POST", "/api/cook-plan/ai-assist", {"prompt": "x" * 401})[0], 400)

        with app.db() as conn:
            cp_count_before = conn.execute("SELECT COUNT(*) FROM cook_plan").fetchone()[0]

        prev_gemini = app._gemini_text
        try:
            # Gemini path: AI mistakenly puts "spinach" into missing_ingredients -> server must move it to green fridge_item_ids!
            app._gemini_text = lambda p: {
                "dish_name": "Creamy Spinach Salmon",
                "fridge_item_ids": [id_salmon],
                "ingredients": ["Salmon Steak", "Greek Yogurt"],
                "missing_ingredients": ["spinach", "lemon", "capers", "salt"],
                "notes": "Sear salmon, wilt spinach, finish with yogurt and lemon.",
            }
            st, _, b_ai = self.request("POST", "/api/cook-plan/ai-assist", {
                "prompt": "Make a creamy salmon dinner",
                "current": {"title": "", "fridge_item_ids": [], "missing": [], "steps": ""},
            })
            self.assertEqual(st, 200, b_ai)
            ai_res = json.loads(b_ai)
            self.assertEqual(ai_res["source"], "ai")
            self.assertEqual(ai_res["dish_name"], "Creamy Spinach Salmon")
            self.assertEqual(set(ai_res["fridge_item_ids"]), {id_salmon, id_yogurt, id_spinach})
            self.assertEqual(ai_res["missing_ingredients"], ["lemon", "capers"])

            # Local fallback path (offline / no Gemini key) still separates green fridge matches from yellow missing.
            app._gemini_text = lambda p: None
            st, _, b_loc = self.request("POST", "/api/cook-plan/ai-assist", {
                "prompt": "Salmon skillet with spinach, garlic and shallots",
                "current": {"title": "", "fridge_item_ids": [], "missing": [], "steps": ""},
            })
            self.assertEqual(st, 200, b_loc)
            loc_res = json.loads(b_loc)
            self.assertEqual(loc_res["source"], "local")
            self.assertIn(id_salmon, loc_res["fridge_item_ids"])
            self.assertIn(id_spinach, loc_res["fridge_item_ids"])
            self.assertIn("garlic", [x.lower() for x in loc_res["missing_ingredients"]])
            self.assertIn("shallots", [x.lower() for x in loc_res["missing_ingredients"]])
            self.assertNotIn("spinach", [x.lower() for x in loc_res["missing_ingredients"]])
        finally:
            app._gemini_text = prev_gemini

        # Confirm AI Dish Assistant is strictly non-destructive (0 rows added to cook_plan).
        with app.db() as conn:
            self.assertEqual(conn.execute("SELECT COUNT(*) FROM cook_plan").fetchone()[0], cp_count_before)

        # 5. Promote a "Cook from what we have" dish into Cook Plan + Inventory sort/filter sync via fridge_item_ids.
        prev_gemini = app._gemini_text
        try:
            app._gemini_text = lambda p: {"recipes": [{
                "title": "Coconut Egg Curry",
                "uses": ["Fresh Coconut", "Eggs"],
                "missing": ["curry paste", "salt", "spinach"],
                "steps": "Simmer coconut with curry paste and poached eggs.",
            }]}
            st, _, b_cook = self.request("POST", "/api/cook", {"cuisine": "Thai"})
            self.assertEqual(st, 200, b_cook)
            rec = json.loads(b_cook)["recipes"][0]
        finally:
            app._gemini_text = prev_gemini

        st, _, b_prom = self.request("POST", "/api/cook-plan", {**rec, "target_date": "", "priority": 0})
        self.assertEqual(st, 201, b_prom)
        prom = json.loads(b_prom)
        self.assertEqual(prom["title"], "Coconut Egg Curry")
        self.assertEqual(prom["target_date"], "")
        self.assertEqual(set(prom["fridge_item_ids"]), {id_coconut, id_eggs, id_spinach})
        self.assertEqual(prom["missing"], ["curry paste"])

        # Inventory sort/filter sync: delete first plan so only Coconut Egg Curry remains; Eggs (later expiry) must sort before unplanned Salmon Steak!
        self.assertEqual(self.request("DELETE", f"/api/cook-plan/{cp['id']}")[0], 200)
        boot = json.loads(self.request("GET", "/api/bootstrap")[2])
        linked_ids = {
            fid for row in boot["cook_plan"]
            for fid in (row.get("fridge_item_ids") or [])
        }
        self.assertEqual(linked_ids, {id_coconut, id_eggs, id_spinach})
        fridge_only = [x for x in boot["items"] if x["location"] == "Fridge"]
        ordered = sorted(
            fridge_only,
            key=lambda x: (0 if (x["planned_qty"] > 0 or x["id"] in linked_ids) else 1,
                           x["expiry"] or "9999", x["name"].lower()),
        )
        # All 3 planned Fridge items (Spinach, Coconut, Eggs) float ahead of unplanned Yogurt (exp 2027-01-12) & Salmon!
        self.assertEqual([x["id"] for x in ordered[:3]], [id_spinach, id_coconut, id_eggs])
        in_plan_only = [x["id"] for x in fridge_only if (x["planned_qty"] > 0 or x["id"] in linked_ids)]
        self.assertEqual(set(in_plan_only), {id_spinach, id_coconut, id_eggs})

    def test_v539_safari_date_wrap_action_hud_and_active_detail_card(self):
        app_src = Path(app.__file__).read_text(encoding="utf-8")
        style = app.PAGE.split("<style>", 1)[1].split("</style>", 1)[0]

        # 1. Zero gripping hand markup/CSS/PNG asset or route remains anywhere in app.py.
        for removed in ("hand-grip", "hand_grip", "HAND_GRIP", "hand-hold", "hand-card-box", "handJustSelected"):
            self.assertNotIn(removed, app_src)

        # 2. iOS Safari date-input containment across Add, Inline Edit, Cook Plan, and History.
        for tok in (
            ".date-input-wrap{position:relative;width:100%;max-width:100%;height:46px;box-sizing:border-box;",
            "overflow:hidden;border-radius:10px",
            ".date-input-wrap input[type=\"date\"]{-webkit-appearance:none;appearance:none;display:block;",
            "width:100%;max-width:100%;min-width:0;height:100%;min-height:0;margin:0;padding:0 14px;",
            "border:none;background:transparent;font-size:16px;line-height:46px;",
            "input[type=\"date\"]::-webkit-date-and-time-value{text-align:left;margin:0}",
            ".date-input-wrap .date-ph{position:absolute;inset:0;display:flex;align-items:center;",
            ".add-exp-chips{margin-top:10px;position:relative;z-index:1}",
            ".ie-chips{display:flex;gap:5px;flex-wrap:wrap;margin-top:10px;position:relative;z-index:1}",
            'class="date-input-wrap" id="expiry-wrap"',
            'class="date-input-wrap" id="cp-date-wrap"',
            'id="ie-exp-wrap-${i.id}"',
            '<div class="date-input-wrap no-ph"><input type="date" id="hist-from"',
            '<div class="date-input-wrap no-ph"><input type="date" id="hist-to"',
            "function syncDateWrap(el)",
        ):
            self.assertIn(tok, app.PAGE)

        # 3. Animated green circle checkmark HUD ("Item Added" & "Changes Saved").
        for tok in (
            'id="action-hud" class="action-hud"',
            'class="hud-svg"',
            'class="hud-ring"',
            'class="hud-check"',
            "@keyframes hudPop",
            "@keyframes chkRing",
            "@keyframes chkMark",
            "pointer-events:none",
            "function showActionHud(title,sub,kind,opts)",
            "showActionHud(wasEdit?'Changes Saved':'Item Added'",
            "showActionHud('Changes Saved', name+' · '+payload.location)",
            "showActionHud('Changes Saved', dup.name+' · '+dup.location)",
            "#action-hud.show .hud-ring,#action-hud.show .hud-check,#action-hud.show .hud-ico-path{stroke-dashoffset:0}",
        ):
            self.assertIn(tok, app.PAGE)
        self.assertNotIn("showToast('✅ Added '", app.PAGE)
        self.assertNotIn("showToast('✅ Saved '", app.PAGE)

        # 4. Active detail card: recessed bay, physical lift, specular rim, dynamic backlight, 3px left pill, one-shot border sweep.
        for tok in (
            ".detail-bay{position:relative;z-index:12;margin:10px 0 12px;padding:10px 10px 12px;border-radius:20px;",
            "--dc-rim:inset 0 1px 0 rgba(255,255,255,.14)",
            "--dc-rim:inset 0 1px 0 rgba(255,255,255,.85)",
            "0 0 26px -6px rgba(var(--item-accent-rgb,56,189,248),var(--dc-glow-a))",
            ".detail-bay>.shelf-tray::before{content:'';position:absolute;left:4px;top:14px;bottom:14px;width:3px;",
            "@keyframes cardLift",
            "@keyframes borderSweep",
            ".dc-sweep{position:absolute;inset:0;border-radius:inherit;overflow:hidden;pointer-events:none;z-index:2}",
            ".shelf-tray.dc-sweep-on .dc-sweep::after{animation:borderSweep .55s ease-out both}",
            "function itemAccentFor(i)",
            "function sampleItemIconAccent(item,cardEl)",
            "if(selectedShelfId===id) detailAnim={id,lift:false,sweep:true};",
            ".detail-bay>.shelf-tray.dc-lift,.shelf-tray.dc-sweep-on .dc-sweep::after{animation:none}",
        ):
            self.assertIn(tok, app.PAGE)
        self.assertNotIn("infinite", style)

    def test_v539_hud_variants_plan_target_cooked_prompt_and_shop_edit(self):
        # 1. Relevant animated HUD variants for Shopping, Cook Plan, and Used Up (keeping Undo toast for Used Up).
        for tok in (
            'class="hud-ico hud-ico-shop"',
            'class="hud-ico hud-ico-cook"',
            'class="hud-ico hud-ico-used"',
            "#action-hud.hud-shop",
            "#action-hud.hud-cook",
            "#action-hud.hud-used",
            "showActionHud('Added to Shopping', i.name, 'shop')",
            "showActionHud('Added to Cook Plan', sub, 'cook')",
            "showActionHud('Used Up', i.name+(i.location?' · '+i.location:''), 'used', {keepToast:true})",
            "showActionHud('Saved for Future', title, 'ok')",
            "showActionHud('Meal Cooked', title+' · Removed', 'cook')",
        ):
            self.assertIn(tok, app.PAGE)

        # 2. Fridge Cook Plan popover supports adding to an existing Cook Plan OR creating a new one.
        for tok in (
            'id="plan-target-${i.id}"',
            'id="plan-new-title-${i.id}"',
            "Create new Cook Plan",
            "function syncPlanTarget(id)",
            "function promptCookedPlan(id)",
            "function finishCookPlan(id,mode)",
            "Save for future",
            "Remove plan",
            "function startShopEdit(id)",
            "function saveShopEdit(id)",
            "function bumpShop(id,delta)",
        ):
            self.assertIn(tok, app.PAGE)

        # Seed two fridge items to test existing-plan & create-new-plan reservation + Cooked Remove vs Save for future.
        st, _, b1 = self.request("POST", "/api/items", {
            "name": "Chicken Breast", "qty": 4, "unit": "lb", "location": "Fridge"})
        self.assertEqual(st, 201, b1)
        id_chk = json.loads(b1)["id"]
        st, _, b2 = self.request("POST", "/api/items", {
            "name": "Broccoli", "qty": 3, "unit": "bag", "location": "Crisper"})
        self.assertEqual(st, 201, b2)
        id_broc = json.loads(b2)["id"]

        # Create a new Cook Plan directly from the Fridge item popover.
        st, _, bp1 = self.request("POST", f"/api/items/{id_chk}/plan", {
            "qty": 1.5, "create_new": True, "new_title": "Garlic Chicken Stir-Fry"})
        self.assertEqual(st, 200, bp1)
        p1 = json.loads(bp1)
        self.assertEqual(p1["plan_title"], "Garlic Chicken Stir-Fry")
        self.assertEqual(p1["planned_qty"], 1.5)
        cp_id = p1["cook_plan_id"]

        # Verify the newly created plan appears in GET /api/cook-plan.
        plans = json.loads(self.request("GET", "/api/cook-plan")[2])
        self.assertEqual(len(plans), 1)
        self.assertEqual(plans[0]["id"], cp_id)
        self.assertEqual(plans[0]["title"], "Garlic Chicken Stir-Fry")

        # Add a second fridge item (Broccoli) into the SAME existing Cook Plan.
        st, _, bp2 = self.request("POST", f"/api/items/{id_broc}/plan", {
            "qty": 1, "cook_plan_id": cp_id})
        self.assertEqual(st, 200, bp2)
        p2 = json.loads(bp2)
        self.assertEqual(p2["cook_plan_id"], cp_id)
        self.assertEqual(p2["plan_title"], "Garlic Chicken Stir-Fry")
        plans_after = json.loads(self.request("GET", "/api/cook-plan")[2])
        self.assertEqual(len(plans_after), 1)
        self.assertEqual(set(plans_after[0]["fridge_item_ids"]), {id_chk, id_broc})
        self.assertEqual(plans_after[0]["item_qtys"], {str(id_chk): 1.5, str(id_broc): 1.0})

        # 3. Cooked -> "Save for future" (keep=True): deducts BOTH items' reserved qty & keeps plan reusable.
        st, _, bc_keep = self.request("POST", f"/api/cook-plan/{cp_id}/cooked", {"keep": True})
        self.assertEqual(st, 200, bc_keep)
        keep_res = json.loads(bc_keep)
        self.assertTrue(keep_res["kept"])
        self.assertEqual(keep_res["plan"]["title"], "Garlic Chicken Stir-Fry")
        self.assertEqual(keep_res["plan"]["item_qtys"], {})
        self.assertEqual(keep_res["plan"]["planned_qty"], 0.0)
        inv = {x["id"]: x for x in json.loads(self.request("GET", "/api/items")[2])}
        self.assertEqual(inv[id_chk]["qty"], 2.5)
        self.assertEqual(inv[id_chk]["planned_qty"], 0.0)
        self.assertEqual(inv[id_broc]["qty"], 2.0)
        self.assertEqual(inv[id_broc]["planned_qty"], 0.0)

        # Plan is still present in Cook tab; reserve 0.5 lb Chicken into it again, then Cooked -> "Remove" (keep=False).
        self.assertEqual(self.request("POST", f"/api/items/{id_chk}/plan", {
            "qty": 0.5, "cook_plan_id": cp_id})[0], 200)
        st, _, bc_rem = self.request("POST", f"/api/cook-plan/{cp_id}/cooked", {"keep": False})
        self.assertEqual(st, 200, bc_rem)
        self.assertFalse(json.loads(bc_rem)["kept"])
        self.assertEqual(json.loads(self.request("GET", "/api/cook-plan")[2]), [])
        inv2 = {x["id"]: x for x in json.loads(self.request("GET", "/api/items")[2])}
        self.assertEqual(inv2[id_chk]["qty"], 2.0)
        self.assertEqual(inv2[id_chk]["planned_qty"], 0.0)

        # 4. Shopping tab PATCH /api/shopping/<id> (edit name, qty, unit + validation + auth).
        st, _, bs = self.request("POST", "/api/shopping", {"name": "Oat Milk", "qty": 1})
        self.assertEqual(st, 201, bs)
        shop_id = json.loads(bs)["id"]
        self.assertEqual(
            self.request("PATCH", f"/api/shopping/{shop_id}", {"qty": 2}, headers={"Cookie": ""})[0], 401)
        self.assertEqual(self.request("PATCH", f"/api/shopping/{shop_id}", {"qty": 0})[0], 400)
        self.assertEqual(self.request("PATCH", f"/api/shopping/{shop_id}", {"name": "   "})[0], 400)
        st, _, b_ed = self.request("PATCH", f"/api/shopping/{shop_id}", {
            "name": "Organic Oat Milk", "qty": 3, "unit": "carton"})
        self.assertEqual(st, 200, b_ed)
        ed = json.loads(b_ed)
        self.assertEqual(ed["name"], "Organic Oat Milk")
        self.assertEqual(ed["qty"], 3.0)
        self.assertEqual(ed["unit"], "carton")
        rows = json.loads(self.request("GET", "/api/shopping")[2])
        self.assertEqual(rows[0]["name"], "Organic Oat Milk")
        self.assertEqual(rows[0]["qty"], 3.0)
        self.assertEqual(rows[0]["unit"], "carton")

    def test_v539_security_ai_limits_reservation_sync_and_shop_validation(self):
        # 1. Used Up HUD uses crisp single checkmark geometry (no overlapping double stroke).
        self.assertIn(
            '<g class="hud-ico hud-ico-used"><path class="hud-check" d="M17.5 27.8 L24.2 34.4 L37 20.6"',
            app.PAGE)

        # 2. AI endpoints require browser cookie auth (Bearer rejected with 403) and enforce dedicated 429 limit.
        app.API_TOKEN = "test-api-token"
        bearer = {"Authorization": "Bearer test-api-token"}
        prev_gemini = app._gemini_text
        try:
            app._gemini_text = lambda prompt: {"recipes": [], "ids": [], "dish_name": "Test"}
            for path, body in (
                ("/api/cook", {"cuisine": "any"}),
                ("/api/ai-sort", {"prompt": "quick dinner"}),
                ("/api/cook-plan/ai-assist", {"prompt": "salmon bowl"}),
            ):
                self.assertEqual(self.request("POST", path, body, headers=bearer)[0], 403, path)
                app._ai_attempts.clear()
                app._ai_attempts["127.0.0.1"] = [time.time()] * 15
                self.assertEqual(self.request("POST", path, body)[0], 429, path)
                app._ai_attempts.clear()
        finally:
            app._gemini_text = prev_gemini

        # 3. Removing a reserved ingredient via PATCH /api/cook-plan/<id> releases planned_qty and never deducts on Cooked.
        id_a = json.loads(self.request("POST", "/api/items", {
            "name": "Pork Belly", "qty": 4, "unit": "lb", "location": "Fridge"})[2])["id"]
        id_b = json.loads(self.request("POST", "/api/items", {
            "name": "Green Beans", "qty": 3, "unit": "bag", "location": "Crisper"})[2])["id"]
        cp_id = json.loads(self.request("POST", f"/api/items/{id_a}/plan", {
            "qty": 2, "create_new": True, "new_title": "Braised Pork"})[2])["cook_plan_id"]
        self.assertEqual(self.request("POST", f"/api/items/{id_b}/plan", {
            "qty": 1, "cook_plan_id": cp_id})[0], 200)

        # Edit plan to remove Pork Belly (keep only Green Beans).
        st, _, b_patch = self.request("PATCH", f"/api/cook-plan/{cp_id}", {
            "fridge_item_ids": [id_b], "uses": ["Green Beans"], "missing": []})
        self.assertEqual(st, 200, b_patch)
        patched = json.loads(b_patch)
        self.assertEqual(patched["fridge_item_ids"], [id_b])
        self.assertEqual(patched["item_id"], id_b)
        self.assertEqual(patched["planned_qty"], 1.0)
        self.assertEqual(patched["item_qtys"], {str(id_b): 1.0})

        # Verify Pork Belly planned_qty is released and does not reappear on GET /api/cook-plan.
        inv = {x["id"]: x for x in json.loads(self.request("GET", "/api/items")[2])}
        self.assertEqual(inv[id_a]["planned_qty"], 0.0)
        self.assertEqual(inv[id_a]["qty"], 4.0)
        self.assertEqual(inv[id_b]["planned_qty"], 1.0)
        plans = json.loads(self.request("GET", "/api/cook-plan")[2])
        self.assertEqual(plans[0]["fridge_item_ids"], [id_b])

        # Mark Cooked (keep=True -> Save for future): only Green Beans deducts (3->2), Pork Belly stays 4,
        # and saved plan clears fridge_item_ids, item_qtys, item_id, planned_qty while preserving uses.
        st, _, b_keep = self.request("POST", f"/api/cook-plan/{cp_id}/cooked", {"keep": True})
        self.assertEqual(st, 200, b_keep)
        kept_plan = json.loads(b_keep)["plan"]
        self.assertEqual(kept_plan["fridge_item_ids"], [])
        self.assertEqual(kept_plan["uses"], ["Green Beans"])
        self.assertEqual(kept_plan["item_qtys"], {})
        self.assertIsNone(kept_plan["item_id"])
        self.assertEqual(kept_plan["planned_qty"], 0.0)
        inv2 = {x["id"]: x for x in json.loads(self.request("GET", "/api/items")[2])}
        self.assertEqual(inv2[id_a]["qty"], 4.0)
        self.assertEqual(inv2[id_b]["qty"], 2.0)
        self.assertEqual(inv2[id_b]["planned_qty"], 0.0)

        # Clearing an item's reservation from a multi-item retained plan removes it from item_ids_json too.
        self.assertEqual(self.request("POST", f"/api/items/{id_a}/plan", {
            "qty": 1, "cook_plan_id": cp_id})[0], 200)
        self.assertEqual(self.request("POST", f"/api/items/{id_b}/plan", {
            "qty": 1, "cook_plan_id": cp_id})[0], 200)
        self.assertEqual(self.request("POST", f"/api/items/{id_a}/plan", {"clear": True})[0], 200)
        plans_after_clear = json.loads(self.request("GET", "/api/cook-plan")[2])
        self.assertEqual(plans_after_clear[0]["fridge_item_ids"], [id_b])
        self.assertEqual(plans_after_clear[0]["item_id"], id_b)
        self.assertEqual(plans_after_clear[0]["planned_qty"], 1.0)
        self.assertEqual(plans_after_clear[0]["item_qtys"], {str(id_b): 1.0})

        # 4. Strict validation in PATCH /api/shopping/<id> rejects null name/unit and boolean qty/delta.
        shop_id = json.loads(self.request("POST", "/api/shopping", {"name": "Butter", "qty": 1})[2])["id"]
        for bad in ({"name": None}, {"unit": None}, {"qty": True}, {"delta": True}):
            self.assertEqual(self.request("PATCH", f"/api/shopping/{shop_id}", bad)[0], 400, bad)

        # 5. Bought/Put Away uses animated HUD & API Call Logs supports cookie-only CSV export with filter support.
        self.assertIn("showActionHud('Put Away', d.name+' ('+qtyLbl+') · '+d.location, 'ok')", app.PAGE)
        self.assertIn("onclick=\"exportApiLogs()\"", app.PAGE)
        self.assertIn("function exportApiLogs()", app.PAGE)
        self.assertIn("/api/logs.csv", app.PAGE)
        self.assertEqual(self.request("GET", "/api/logs.csv", headers={"Cookie": ""})[0], 401)
        self.assertEqual(self.request("GET", "/api/logs.csv", headers=bearer)[0], 403)
        self.request("GET", "/api/items", headers={"User-Agent": "Mozilla/5.0 (iPhone)"})
        st_csv, hdr_csv, body_csv = self.request("GET", "/api/logs.csv?actor=Browser")
        self.assertEqual(st_csv, 200)
        self.assertIn("text/csv", hdr_csv.get("Content-Type", ""))
        self.assertIn("fridge-api-logs.csv", hdr_csv.get("Content-Disposition", ""))
        csv_text = body_csv.decode("utf-8-sig")
        self.assertTrue(csv_text.startswith("id,ts,actor,client,ip,method,path,status,ms\n"))
        self.assertIn('"/api/items"', csv_text)
        self.assertNotIn('"/api/logs.csv"', csv_text)


if __name__ == "__main__":
    unittest.main(verbosity=2)
