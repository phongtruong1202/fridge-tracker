#!/usr/bin/env bash
# Safely stage, deploy, health-check, and atomically roll back Fridge Tracker.
set -Eeuo pipefail

DIR="${FRIDGE_DIR:-$HOME/fridge-tracker}"
URL_FILE="${FRIDGE_UPDATE_URL_FILE:-$HOME/.fridge-update-url}"
PORT="${FRIDGE_PORT:-8080}"
TMP=""
STAGE=""
DEPLOYED=0

if [[ ! -d "$DIR" || ! -f "$DIR/app.py" ]]; then
  echo "Application directory or app.py not found: $DIR" >&2
  exit 1
fi
if [[ ! -f "$URL_FILE" ]]; then
  echo "Missing $URL_FILE (it must contain an https:// raw source URL)." >&2
  exit 1
fi

URL="$(tr -d '\r\n' < "$URL_FILE")"
if [[ "$URL" != https://* ]]; then
  echo "Refusing non-HTTPS update URL." >&2
  exit 1
fi

# A Tailscale-only bind will not answer on loopback. Probe both by default;
# use FRIDGE_HEALTH_URL for a custom bind address or port.
HEALTH_URLS=()
if [[ -n "${FRIDGE_HEALTH_URL:-}" ]]; then
  HEALTH_URLS+=("$FRIDGE_HEALTH_URL")
else
  HEALTH_URLS+=("http://127.0.0.1:${PORT}/healthz")
  if command -v tailscale >/dev/null 2>&1; then
    TS_IP="$(tailscale ip -4 2>/dev/null | head -n 1 || true)"
    if [[ "$TS_IP" =~ ^100\.[0-9]+\.[0-9]+\.[0-9]+$ ]]; then
      HEALTH_URLS+=("http://${TS_IP}:${PORT}/healthz")
    fi
  fi
fi

HEALTH_BODY_FILE="$(mktemp)"
health_check() {
  local url body
  for url in "${HEALTH_URLS[@]}"; do
    body="$(curl -fsS --max-time 3 "$url" 2>/dev/null || true)"
    if printf '%s' "$body" | grep -q '"ok"[[:space:]]*:[[:space:]]*true'; then
      printf '%s' "$body" > "$HEALTH_BODY_FILE"
      echo "$url"
      return 0
    fi
  done
  return 1
}

TMP="$(mktemp)"
cleanup_or_rollback() {
  local rc=$?
  [[ -z "$TMP" ]] || rm -f "$TMP"
  [[ -z "$STAGE" ]] || rm -f "$STAGE"

  if [[ "$rc" -ne 0 && "$DEPLOYED" -eq 1 && -f "$DIR/app.py.bak" ]]; then
    echo "Update failed (exit $rc); restoring previous app.py..." >&2
    local rb_tmp=""
    if rb_tmp="$(mktemp "$DIR/.app.py.rollback.XXXXXX")" \
      && cp "$DIR/app.py.bak" "$rb_tmp" \
      && chmod --reference="$DIR/app.py.bak" "$rb_tmp" 2>/dev/null \
      && mv -f "$rb_tmp" "$DIR/app.py"; then
      if sudo systemctl restart fridge-tracker && health_check >/dev/null; then
        echo "Rollback completed and health check passed." >&2
      else
        echo "Rollback file restored, but service health check failed. Inspect: sudo journalctl -u fridge-tracker -n 100" >&2
      fi
    else
      [[ -z "$rb_tmp" ]] || rm -f "$rb_tmp"
      echo "CRITICAL: automatic rollback could not replace app.py. Restore $DIR/app.py.bak manually." >&2
    fi
  fi
  return 0
}
trap cleanup_or_rollback EXIT

echo "Downloading update over HTTPS..."
# cache-bust: raw.githubusercontent CDN caches branch URLs for minutes
case "$URL" in *\?*) FETCH_URL="$URL&cb=$(date +%s)";; *) FETCH_URL="$URL?cb=$(date +%s)";; esac
curl -fsSL --proto '=https' --proto-redir '=https' --tlsv1.2 --max-time 60 "$FETCH_URL" -o "$TMP"
python3 -m py_compile "$TMP"

# Preserve the previous version, then atomically replace app.py from the same filesystem.
BACKUP_TMP="$(mktemp "$DIR/.app.py.backup.XXXXXX")"
cp "$DIR/app.py" "$BACKUP_TMP"
chmod --reference="$DIR/app.py" "$BACKUP_TMP" 2>/dev/null || chmod 600 "$BACKUP_TMP"
mv -f "$BACKUP_TMP" "$DIR/app.py.bak"
STAGE="$(mktemp "$DIR/.app.py.stage.XXXXXX")"
cp "$TMP" "$STAGE"
chmod --reference="$DIR/app.py" "$STAGE" 2>/dev/null || chmod 600 "$STAGE"
mv -f "$STAGE" "$DIR/app.py"
STAGE=""
DEPLOYED=1

sudo systemctl restart fridge-tracker
for _ in 1 2 3 4 5 6 7 8 9 10; do
  if HEALTHY_URL="$(health_check)"; then
    DEPLOYED=0
    VERSION="$(cat "$HEALTH_BODY_FILE" | sed -n 's/.*"version"[[:space:]]*:[[:space:]]*"\([^"]*\)".*/\1/p')"
    UPDATED="$(cat "$HEALTH_BODY_FILE" | sed -n 's/.*"updated"[[:space:]]*:[[:space:]]*"\([^"]*\)".*/\1/p')"
    if [[ -n "$VERSION" ]]; then
      echo "Updated to Fridge Tracker v$VERSION (built $UPDATED) and healthy."
    else
      echo "Updated and healthy at $HEALTHY_URL."
    fi
    exit 0
  fi
  sleep 1
done

echo "Health check failed; rollback will be attempted." >&2
exit 1
