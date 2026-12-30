# Fridge Tracker — Raspberry Pi Zero 2 W

A tiny local web app: the Pi sits outside the fridge, your phone is the screen.
No extra cost, no accounts, no cloud. Data stays on the Pi in `fridge.db`.

## What it does
- Add items with quantity, unit, location (Fridge / Freezer / Door / Pantry) and expiry date
- Tap **+ / −** to adjust quantity, **Used up** to remove
- Items expiring within 3 days are highlighted orange; expired ones red
- Search box; list sorts soonest-expiring first
- Python standard library only — nothing to `pip install`

## Install (after the Pi is on Wi-Fi)
1. Copy this whole `fridge-tracker` folder onto the Pi (USB stick, or `scp -r fridge-tracker pi@<pi-ip>:~/` from your computer).
2. On the Pi, test it first:
   ```
   cd ~/fridge-tracker
   python3 app.py
   ```
3. On your phone (same Wi-Fi), open `http://<pi-ip>:8080`.
   Find the Pi's IP on the Pi with `hostname -I`.
4. If it works, make it start automatically on boot:
   ```
   sudo cp fridge-tracker.service /etc/systemd/system/
   sudo systemctl enable --now fridge-tracker
   ```
   (The service file assumes the folder is at `/home/pi/fridge-tracker` and the
   user is `pi` — edit those two lines if yours differ.)

## Make it feel like an app
- **iPhone:** open the page in Safari → Share → *Add to Home Screen*.
- **Fixed address:** in the Deco app, reserve the Pi's IP (DHCP reservation)
  so the address never changes. Then a QR-code magnet on the fridge door
  pointing to `http://<pi-ip>:8080` works forever.

## Safety
- Local Wi-Fi only. Do **not** port-forward port 8080 to the internet —
  there is no login, by design, for tap-and-go use at home.
- Back up your data by copying `fridge.db` off the Pi now and then.

## Security (v2: password login)
The app binds 0.0.0.0 so both LAN and Tailscale can reach it, which means
anyone on the home Wi-Fi could open it. Mitigation: a password login.
Set it before enabling remote access:
```
cd ~/fridge-tracker
printf '%s' 'YOUR-CHOSEN-PASSWORD' > password.txt
chmod 600 password.txt
sudo systemctl restart fridge-tracker
```
Phones log in once; the cookie lasts 30 days. Changing password.txt and
restarting invalidates all existing logins. Failed logins are rate-limited
(10 tries / 5 min per device). Still never port-forward 8080: remote access
goes through Tailscale only. Optional stricter mode: set FRIDGE_BIND to the
Pi's Tailscale 100.x address in the service file so the LAN cannot reach
the app at all (everyone then needs Tailscale, even at home).

v2.1 hardening: request bodies capped at 16 KB (413 beyond that, login
included), expiry validated server-side as a real YYYY-MM-DD date and
escaped in the page, service starts after tailscaled, and binding to a
Tailscale 100.x address retries for up to a minute at boot.
Plaintext note: LAN logins travel over HTTP inside your WPA Wi-Fi; over
Tailscale they are WireGuard-encrypted. For zero LAN exposure, bind to the
Tailscale address only (FRIDGE_BIND) and use Tailscale everywhere.

Deploy notes: the service file in this zip is already set to
User=your-user and /home/your-user/fridge-tracker for this Pi.
After joining Tailscale, disable key expiry for the Pi in the admin
console (Machines -> ... -> Disable Key Expiry) so it does not drop off
the tailnet after the default 180 days.

v2.3 (merged review changes): expiry quick chips (+3d/+1w/+2w/+1m),
batch POST for receipt import (max 100, response reports skipped count),
32 KB body cap, quantity/delta caps, and Bearer API auth using a SEPARATE
token (FRIDGE_API_TOKEN env or api_token.txt, chmod 600) -- not the login
password, so Shortcuts can be revoked without changing the password.
Generate one on the Pi:  openssl rand -hex 24 > api_token.txt

v2.4: quick-add presets (10 seeded, tap to fill form incl. expiry date;
save your own from the form, x to remove), Shopping tab (add manually or
tap Need on an inventory item; Bought moves it into inventory using the
matching preset's location/expiry if one exists), and Edit on any item
(fills the form, Save changes / Cancel edit). New tables presets/shopping
are created automatically; existing items are preserved.

v2.5: Settings tab -- background photo upload (resized on phone to max
1600px JPEG before upload; server verifies JPEG/PNG/WebP magic bytes,
4 MB cap, stored as background.<ext>, served auth-only, CSS cover/center),
background dim slider, accent color swatches, CSV export, database
backup download, and change password (verifies current, rate-limited,
logs out all devices). Settings are shared by both phones.

v2.6 performance: gzip for page/JSON (page ~18 KB -> ~5 KB), single
/api/bootstrap call instead of four on load, HTTP/1.1 keep-alive.
Helps most on slow Tailscale relay/cellular paths.

v2.7 layout: item action buttons (Edit/Need/Used up) moved to their own
row so item names no longer squeeze vertically on phones.

v2.8: background photo is cacheable (ETag + private 1-day cache,
versioned URL) instead of re-downloading on every page load; client
disconnect tracebacks suppressed.

v2.9 PWA + Web Push: installable Home Screen app (manifest, icons,
service worker) and expiry push notifications (VAPID + aes128gcm,
daily check after 8am for items expiring within 2 days, test button in
Settings). Requires HTTPS (use Tailscale Serve) and
python3-cryptography on the Pi: sudo apt install -y python3-cryptography
VAPID private key is generated on the Pi as vapid_private.pem (600).

v3.0 receipt import: paste receipt text (iPhone Live Text), server
parses departments/prices/quantities, review screen with editable
names/quantities and checkboxes, confirm batch-adds. Renames are
learned (learned_names table) and applied to future receipts.

v3.1 unit dropdown (common units; quick-add/edit still auto-fill, unknown
units added dynamically) and description auto-parse on name blur:
"2 lb ground beef", "two pounds of ground beef" (dictation), "eggs 12 pcs",
"3x tofu", "milk 1 gallon expires in 5 days" fill name/qty/unit/expiry.

v3.2 receipt photo scan: camera capture in-app, Pi OCR via tesseract
(sudo apt install -y tesseract-ocr), parsed review; paste-text remains
as fallback. Expandable sections get a rotating chevron + aria-expanded.

v3.3 Inventory sub-tabs: Items (search + list, default) and Add
(quick-add, manual form, receipt import). Edit jumps to Add; saving an
edit or confirming a receipt returns to Items; normal adds stay on Add
for unloading groceries.

v3.4 OCR-tolerant receipt parser: junk prefixes, trailing symbols after
prices, fuzzy department lines, noisy quantity lines; client-side
grayscale+contrast preprocessing before OCR.

v3.5 comma-decimal OCR prices ($11,965), gentler grayscale preprocessing
at higher resolution, tesseract OEM1 config, raw OCR text collapsed
behind its own expandable so header noise stays out of sight.

v3.6 item icons: auto emoji by name keywords, optional per-item photo
(256px thumbnail, cached, auth-only) via Photo button in add/edit form.

v3.7 receipt import from photo library/files in addition to camera;
.txt receipt files parse directly.

v3.8 item row layout (qty controls nowrap group, actions row below),
qty-to-zero delete prompt, receipt name cleanup toward the food itself
(Fresh Coconut w/o Skincez C -> Fresh Coconut) via known-food matching.

v3.9 consumption history: deleted items logged (name/qty/unit/location/
expiry/added/removed/reason/wasted flag), Settings > Consumption history
with totals, waste count, most-used, recent list.

v4.0 scan item label (camera or photo library): OCR guesses name/qty/
unit/best-by expiry, prefills the add form for user confirmation.

v4.1 Gemini free-tier AI scanning (receipt + item label), Tesseract
fallback. Key in gemini_key.txt beside app.py (chmod 600) or
GEMINI_API_KEY env; model override GEMINI_MODEL. Key never in repo.

v4.2 refresh button in header; app time zone setting (default
America/Los_Angeles) drives dates + 8am expiry reminder, server time
shown in Settings.

v4.3 cook-from-inventory (cuisine picker, Gemini), staples auto
shopping, undo toast, duplicate merge with confirmation, cooked
leftover kind (orange highlight/badge, +3d default), filter/sort,
shopping grouped by store section.

v4.4 barcode scan (zbar-tools on Pi) + Open Food Facts lookup
(free, no key; attribution in Settings), prefills add form.

v4.5 refresh icon redrawn (SVG) with spin + "Updated HH:MM:SS" toast;
locations add Counter/Cabinet/Bathroom/Household; kind adds household
(non-food, grey highlight/badge, filter).

v4.6 inventory grouped by location category with icon + count headers.

v4.7 tap/press feedback + fade-slide entrances (transform/opacity
only, respects prefers-reduced-motion).

v4.8 small last-updated time under refresh button.

v4.9 splash screen: background + logo first (~1.6s or tap), UI fades in.

v5.0 category groups expandable/collapsible, state remembered per phone.
Splash stays until Open inventory tapped.

v5.1 prominent Scan/From photo/Barcode buttons; expiry pills +
highlighted date field; cook mode all vs selected ingredients.

v5.2 confirmation toast after adding an item.

v5.3 past-expiry guard: scan drops past dates, add asks confirmation;
item count updates on every render.

v5.4 expired items: skull badge, red border, pulsing glow.

v5.5 Toss expired button on expired items: confirm, delete, history
reason=expired wasted=1.

v5.6 daily auto-backup to backups/fridge-YYYY-MM-DD.db, keep 14,
last-backup date in Settings.
