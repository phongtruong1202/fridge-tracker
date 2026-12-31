# 🧊 Fridge Tracker

A household inventory app running on a Raspberry Pi Zero 2 W. The Pi sits
outside the fridge; your phone is the screen. No accounts, no subscription,
no cloud database — everything lives on the Pi in `fridge.db`.

Built for two people sharing one fridge: check what's home from the store,
avoid waste with expiry tracking, and know what to cook with.

## Features

**Inventory**
- Immersive **🧊 Fridge View** (lit interior, glass shelves, icy Freezer, Crisper produce drawer, and Door bins) with a 1-tap toggle to **📋 List View**, plus 1-tap compartment transfer (`Move: Freezer / Fridge / Crisper / Door`)
- Focused strictly on fridge compartments — **Freezer, Fridge, Crisper, Door** — each collapsible, with receipt import auto-unchecking non-fridge items
- Item kinds with color coding: 🥬 raw and 🍲 cooked leftover (orange)
- Expiry pills (📅 normal, ⏰ ≤3 days, ☠️ expired with pulsing red alert),
  an urgent strip (☠️ expired / ⏰ expiring soon, tap to filter),
  text & **🎙️ Voice Search** (with one-tap `✕` clear), compartment/kind filters, sort by expiry/name/recent
- AI-generated icons (generated once per canonical item, cached and
  reused across brands/languages), emoji fallback, optional per-item photo, +/− quantity, edit, undo,
  duplicate-merge with confirmation, quantity-to-zero delete prompt

**Adding items**
- Manual form with unit dropdown and natural description parsing
  ("2 lb ground beef", "milk 1 gallon expires in 5 days")
- ⚡ Quick-add presets (tap to fill name/qty/unit/location/expiry)
- 🔍 Scan item label or 🖼️ photo — AI reads name/qty/unit/best-by,
  you confirm before saving
- 🏷️ Barcode scan with [Open Food Facts](https://world.openfoodfacts.org)
  lookup (free, open data)
- 🧾 Receipt import: camera, photo library, file, or pasted text,
  with an editable review screen and learned renames

**Shopping & cooking**
- Shopping list grouped by store section; tap **Need** on an item,
  **Bought ✓** confirms, then moves it into inventory inheriting
  location/unit/kind from past items or presets, with a sensible
  expiry estimate by store section
- ⭐ Staples: auto-add to the shopping list when stock runs low
- 🍳 Cook from what we have — pick a cuisine, use all ingredients or
  select specific ones, get dish ideas that use soon-to-expire items first

**App experience**
- Installable PWA (Home Screen icon, full screen) with **push
  notifications** for items expiring within 2 days
- Interactive 3D fridge doors with photo magnets, digital temperature & item status HUD, editable family **Door Sticky Note**, cold vapor & interior light effects, and procedural Web Audio door sounds (muteable)
- 🌗 Dark mode (follows your phone, or force Light/Dark per device),
  glass cards over your photo, iOS-style bottom tab bar
- Settings: appearance, background photo + dim, accent color, time zone,
  CSV export, database backup, change password
- 📊 Consumption history: every removed item is logged
  (used up / zero / ☠️ expired-wasted); filter by date range, reason,
  and wasted status, sort, preview, then export a real Excel (.xlsx)
- **Daily auto-backup** to `backups/fridge-YYYY-MM-DD.db`, last 14 kept

## How it works

- Single Python file (`app.py`), standard library only — no `pip install`
- SQLite database beside the app; photos and settings stored on the Pi
- Password login (30-day cookie, rate-limited), CSP/security headers,
  CSRF origin checks, request-size caps, input validation throughout;
  the API token is scoped away from admin routes (password, backup,
  settings, push)
- AI scanning uses Gemini with on-Pi Tesseract OCR as fallback;
  without an API key everything still works via OCR/manual.
  Item names are canonicalized by AI (cached) so 'Thit bo xay' and
  'Ground Beef 80/20' are the same item for icons, staples, and stats

## Setup

Requirements on the Pi:

```bash
sudo apt install -y python3-cryptography python3-pil tesseract-ocr zbar-tools
```

(`python3-pil` is optional — enables 128px cached item thumbnails and resized AI icons.)

Optional offline voice transcription (Vosk, lazy-loaded on first mic tap, ~150–200 MB RAM):

```bash
pip3 install --break-system-packages vosk
cd ~/fridge-tracker
wget https://alphacephei.com/vosk/models/vosk-model-small-en-us-0.15.zip
unzip vosk-model-small-en-us-0.15.zip && mv vosk-model-small-en-us-0.15 vosk-model
rm vosk-model-small-en-us-0.15.zip
```

Without Vosk installed, the app still runs normally and falls back to browser speech recognition (HTTPS) or keyboard dictation.

1. Copy `app.py` and `fridge-tracker.service` to `~/fridge-tracker/`
   (edit the user/paths in the service file if yours differ).
2. Set a password (never commit it):
   ```bash
   cd ~/fridge-tracker
   read -rsp "Password: " P; echo; printf %s "$P" > password.txt
   chmod 600 password.txt; unset P
   ```
3. Optional: API token for Shortcuts, and a Gemini key for AI scanning:
   ```bash
   openssl rand -hex 24 > api_token.txt; chmod 600 api_token.txt
   read -rsp "Gemini key: " K; echo; printf %s "$K" > gemini_key.txt
   chmod 600 gemini_key.txt; unset K
   ```
4. Start on boot:
   ```bash
   sudo cp fridge-tracker.service /etc/systemd/system/
   sudo systemctl enable --now fridge-tracker
   ```
5. Open `http://<pi-hostname>.local:8080` on your phone.

## Remote access & security

- **Never port-forward port 8080.** Use [Tailscale](https://tailscale.com)
  (free for personal use) for access away from home, and
  `tailscale serve` for an HTTPS address inside your tailnet —
  HTTPS is required for the PWA and push notifications.
- Disable Tailscale key expiry for the Pi so it doesn't drop off
  the tailnet after 180 days.
- LAN logins travel over HTTP inside your WPA Wi-Fi; over Tailscale
  traffic is WireGuard-encrypted. For zero LAN exposure, set
  `FRIDGE_BIND` to the Pi's Tailscale `100.x` address.
- Secrets (`password.txt`, `api_token.txt`, `gemini_key.txt`,
  `vapid_private.pem`), the database, photos, and backups are
  git-ignored and never leave the Pi.

## Updating

The Pi pulls the latest `app.py` from this repo:

```bash
fridge-update   # downloads over HTTPS, syntax-checks, atomically
                # replaces, restarts, health-checks /healthz,
                # rolls back on failure
```

Updates replace code only — inventory, photos, settings, and secrets
are untouched. Database migrations are additive.

## Data & backups

- `fridge.db` — items, shopping, presets, staples, history, settings
- `backups/` — daily snapshots, 14 kept (same SD card: protects against
  mistakes, not card failure — download a backup from Settings monthly)
- CSV export available in Settings (UTF-8 BOM, so Excel reads
  Vietnamese item names correctly)

## Tests

```bash
python3 -m unittest -v test_app.py
```

Regression suite covering auth scoping, CSRF, XSS escaping, image
dimension caps, backup integrity, rate limiting, and Vietnamese parsing.
Uses a temporary database; never touches a real `fridge.db`.

## License / attribution

Personal project. Barcode data from
[Open Food Facts](https://world.openfoodfacts.org) under the
Open Database License (ODbL).
