#!/usr/bin/env bash
# fridge-update: pull latest app.py from GitHub, verify, deploy, restart.
set -euo pipefail
DIR="$HOME/fridge-tracker"
URL_FILE="$HOME/.fridge-update-url"
if [ ! -f "$URL_FILE" ]; then
  echo "Missing $URL_FILE (should contain the raw GitHub URL of app.py)"; exit 1
fi
URL="$(cat "$URL_FILE")"
TMP="$(mktemp)"
trap 'rm -f "$TMP"' EXIT
echo "Downloading latest app.py..."
curl -fsSL "$URL" -o "$TMP"
python3 -m py_compile "$TMP"
cp "$DIR/app.py" "$DIR/app.py.bak"
cp "$TMP" "$DIR/app.py"
sudo systemctl restart fridge-tracker
sleep 2
if curl -fsS -o /dev/null http://127.0.0.1:8080/; then
  echo "Updated and running."
else
  echo "Health check failed, rolling back..."
  cp "$DIR/app.py.bak" "$DIR/app.py"
  sudo systemctl restart fridge-tracker
  echo "Rolled back to previous version."
  exit 1
fi
