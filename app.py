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
import gzip
import hashlib
import hmac
import json
import math
import os
import time
import sqlite3
from datetime import date, datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

HERE = os.path.dirname(os.path.abspath(__file__))
DB = os.path.join(HERE, "fridge.db")
PORT = int(os.environ.get("FRIDGE_PORT", "8080"))
BIND = os.environ.get("FRIDGE_BIND", "0.0.0.0")
COOKIE_DAYS = 30
MAX_BODY = 32768  # 32 KB; plenty for batch receipt uploads, safe for Pi RAM
MAX_BATCH = 100
MAX_QTY = 100000
_login_attempts = {}  # ip -> [timestamps of failed logins]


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
        hmac.compare_digest(token.strip(), API_TOKEN)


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
    location = str(d.get("location") or "Fridge").strip()[:20] or "Fridge"
    expiry = str(d.get("expiry") or "").strip()[:10]
    try:
        datetime.strptime(expiry, "%Y-%m-%d")
    except ValueError:
        expiry = ""
    return (name[:100], qty, unit, location, expiry, date.today().isoformat())


def _token(exp):
    return hmac.new(PASSWORD.encode(), str(exp).encode(), hashlib.sha256).hexdigest()


def _valid_cookie(header):
    if not PASSWORD:
        return True
    for part in (header or "").split(";"):
        name, _, value = part.strip().partition("=")
        if name == "fridge_auth":
            exp, _, tok = value.partition(".")
            if exp.isdigit() and int(exp) > time.time():
                return hmac.compare_digest(tok, _token(int(exp)))
    return False


def db():
    conn = sqlite3.connect(DB)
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
        """CREATE TABLE IF NOT EXISTS settings (
            key TEXT PRIMARY KEY,
            value TEXT NOT NULL DEFAULT ''
        )"""
    )
    if conn.execute("SELECT COUNT(*) FROM presets").fetchone()[0] == 0:
        conn.executemany(
            "INSERT OR IGNORE INTO presets (name, qty, unit, location, expiry_days) VALUES (?,?,?,?,?)",
            [("Eggs", 12, "Pcs", "Fridge", 21), ("Milk", 1, "gal", "Fridge", 10),
             ("Bread", 1, "loaf", "Pantry", 5), ("Tofu", 1, "pack", "Fridge", 7),
             ("Chicken Breast", 1, "lb", "Fridge", 3), ("Ground Beef", 1, "lb", "Fridge", 3),
             ("Cheese", 1, "pack", "Fridge", 30), ("Yogurt", 1, "tub", "Fridge", 14),
             ("Frozen Dumplings", 1, "bag", "Freezer", 90), ("Rice", 1, "bag", "Pantry", 180)])
        conn.commit()
    return conn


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
    return (name[:100], qty, str(d.get("unit") or "").strip()[:20],
            str(d.get("location") or "Fridge").strip()[:20] or "Fridge", days)


PAGE = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Fridge Tracker</title>
<style>
  :root{--accent:#0b7285;--dim:0.55}
  body{font-family:-apple-system,system-ui,sans-serif;margin:0;background:#f4f6f8;color:#17212b;
    background-size:cover;background-position:center;background-attachment:fixed;min-height:100vh}
  #dimmer{position:fixed;inset:0;background:rgba(244,246,248,var(--dim));z-index:-1;pointer-events:none}
  .swatches{display:flex;gap:8px;flex-wrap:wrap}
  .swatch{width:44px;height:44px;border-radius:50%;flex:0 0 44px;padding:0;border:2px solid #fff;box-shadow:0 1px 4px rgba(0,0,0,.25)}
  input[type=range]{flex:1}
  .setting{padding:10px 0;border-bottom:1px solid #edf1f4}
  .setting:last-child{border-bottom:0}
  .setting h3{margin:0 0 6px;font-size:16px}
  .setting p{margin:0 0 8px;color:#64748b;font-size:14px}
  header{background:var(--accent);color:#fff;padding:16px}
  header h1{margin:0;font-size:22px}
  main{max-width:640px;margin:0 auto;padding:14px}
  .card{background:#fff;border-radius:14px;padding:14px;margin-bottom:12px;box-shadow:0 1px 4px rgba(0,0,0,.08)}
  input,select,button{font-size:17px;padding:11px;border-radius:10px;border:1px solid #cbd5e1}
  .row{display:flex;gap:8px;flex-wrap:wrap}
  .row>*{flex:1;min-width:90px}
  .row .wide{flex:2.2}
  button{background:var(--accent);color:#fff;border:0;font-weight:600;cursor:pointer}
  button.ghost{background:#e7f5f7;color:var(--accent)}
  button.danger{background:#e03131}
  .item{display:flex;align-items:center;gap:8px;padding:12px 0;border-bottom:1px solid #edf1f4;flex-wrap:wrap}
  .actions{display:flex;gap:8px;width:100%;justify-content:flex-end}
  .actions button{font-size:15px;padding:8px 14px}
  .item:last-child{border-bottom:0}
  .grow{flex:1 1 150px;min-width:150px}
  .name{font-weight:650;font-size:18px;overflow-wrap:anywhere}
  .meta{color:#64748b;font-size:14px;margin-top:2px}
  .soon{color:#d9480f;font-weight:700}
  .expired{color:#c92a2a;font-weight:700}
  .qtybtn{width:44px;height:44px;flex:0 0 44px;font-size:22px;padding:0}
  .qty{min-width:52px;text-align:center;font-weight:700}
  .empty{color:#64748b;text-align:center;padding:18px 0}
  .chips{display:flex;gap:6px;flex-wrap:wrap;margin-top:8px;align-items:center}
  .chips span{font-size:13px;color:#64748b;margin-right:2px}
  .chip{flex:0 0 auto;font-size:14px;padding:6px 12px;border-radius:999px;background:#e7f5f7;color:var(--accent);font-weight:600}
  .chip.clear{background:#f1f5f9;color:#475569}
  #search{width:100%;box-sizing:border-box;margin-bottom:12px}
  .tabs{display:flex;gap:8px;margin-bottom:12px}
  .tabs button{flex:1;background:#e7f5f7;color:var(--accent)}
  .tabs button.on{background:var(--accent);color:#fff}
  .preset{flex:0 0 auto;font-size:15px;padding:8px 12px;border-radius:999px;background:#fff7e6;color:#8a5a00;border:1px solid #f2d492;font-weight:600}
  .preset .x{color:#c92a2a;margin-left:6px}
  .need{background:#fff7e6;color:#8a5a00}
</style></head><body>
<div id="dimmer"></div>
<header><h1>🧊 Fridge Tracker</h1></header>
<main>
  <div class="tabs">
    <button id="tab-inv" class="on" onclick="show('inv')">Inventory</button>
    <button id="tab-shop" onclick="show('shop')">Shopping (<span id="shopcount">0</span>)</button>
    <button id="tab-set" onclick="show('set')">Settings</button>
  </div>
  <div id="view-inv">
  <div class="card">
    <div class="chips" id="presets" style="margin-top:0"><span>Quick-add:</span></div>
  </div>
  <div class="card">
    <div class="row">
      <input id="name" class="wide" placeholder="Item name (e.g. Eggs)" autocomplete="off">
      <input id="qty" type="number" min="0" step="any" value="1" aria-label="Quantity">
      <input id="unit" placeholder="Unit (pcs, L…)" autocomplete="off">
    </div>
    <div class="row" style="margin-top:8px">
      <select id="location"><option>Fridge</option><option>Freezer</option><option>Door</option><option>Pantry</option></select>
      <input id="expiry" type="date" aria-label="Expiry date">
      <button id="addbtn" onclick="add()">Add</button>
    </div>
    <div class="chips">
      <span>Expiry:</span>
      <button type="button" class="chip" onclick="setExpiry(3)">+3d</button>
      <button type="button" class="chip" onclick="setExpiry(7)">+1w</button>
      <button type="button" class="chip" onclick="setExpiry(14)">+2w</button>
      <button type="button" class="chip" onclick="setExpiry(30)">+1m</button>
      <button type="button" class="chip clear" onclick="setExpiry(0)">Clear</button>
      <button type="button" class="chip" onclick="savePreset()">★ Save as quick-add</button>
      <button type="button" class="chip clear" id="canceledit" style="display:none" onclick="cancelEdit()">Cancel edit</button>
    </div>
  </div>
  <input id="search" placeholder="Search items…" oninput="render()">
  <div class="card" id="list"></div>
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
        <h3>Background photo</h3>
        <p>Pick a photo; it is resized on your phone before upload and scaled to cover the screen.</p>
        <div class="row">
          <button onclick="document.getElementById('bgfile').click()">Upload photo</button>
          <button class="ghost" onclick="removeBg()">Remove</button>
        </div>
        <input id="bgfile" type="file" accept="image/*" style="display:none" onchange="uploadBg(this)">
      </div>
      <div class="setting">
        <h3>Background dim</h3>
        <p>Higher keeps text easier to read over busy photos.</p>
        <div class="row"><input id="dim" type="range" min="0" max="90" value="55" oninput="setDim(this.value,true)"></div>
      </div>
      <div class="setting">
        <h3>Accent color</h3>
        <div class="swatches" id="swatches"></div>
      </div>
      <div class="setting">
        <h3>Your data</h3>
        <p>Export the inventory as a spreadsheet file, or download a full backup.</p>
        <div class="row">
          <button class="ghost" onclick="location.href='/api/export.csv'">Export CSV</button>
          <button class="ghost" onclick="location.href='/api/backup.db'">Backup database</button>
        </div>
      </div>
      <div class="setting">
        <h3>Change password</h3>
        <p>Changing it logs out all devices; everyone signs in again with the new one.</p>
        <div class="row">
          <input id="pw-cur" type="password" placeholder="Current password" autocomplete="current-password">
          <input id="pw-new" type="password" placeholder="New password" autocomplete="new-password">
          <button onclick="changePw()">Change</button>
        </div>
      </div>
    </div>
  </div>
</main>
<script>
let items=[], presets=[], shopping=[], editingId=null;
function show(v){
  for(const k of ['inv','shop','set']){
    document.getElementById('view-'+k).style.display=v===k?'':'none';
    document.getElementById('tab-'+k).className=v===k?'on':'';
  }
}
const ACCENTS=['#0b7285','#1971c2','#2b8a3e','#e8590c','#c2255c','#6741d9','#343a40'];
function renderSwatches(){
  document.getElementById('swatches').innerHTML=ACCENTS.map(c=>
    `<button type="button" class="swatch" style="background:${c}" onclick="setAccent('${c}')" aria-label="Accent ${c}"></button>`).join('');
}
async function saveSetting(key,value){
  await fetch('/api/settings',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({[key]:String(value)})});
}
function setAccent(c){document.documentElement.style.setProperty('--accent',c);saveSetting('accent',c);}
let dimTimer=null;
function setDim(v,save){
  document.documentElement.style.setProperty('--dim',v/100);
  if(save){clearTimeout(dimTimer);dimTimer=setTimeout(()=>saveSetting('dim',v),400);}
}
async function loadSettings(){
  renderSwatches();
  const r=await fetch('/api/settings'); if(r.status===401){location.reload();return;}
  const st=await r.json();
  if(st.accent) document.documentElement.style.setProperty('--accent',st.accent);
  if(st.dim!==undefined){document.getElementById('dim').value=st.dim;setDim(st.dim,false);}
  if(st.has_background) document.body.style.backgroundImage=`url(/background?v=${st.bg_version||0})`;
}
async function uploadBg(input){
  const file=input.files[0]; if(!file) return;
  const img=new Image();
  img.onload=async()=>{
    const max=1600, scale=Math.min(1,max/Math.max(img.width,img.height));
    const canvas=document.createElement('canvas');
    canvas.width=Math.round(img.width*scale); canvas.height=Math.round(img.height*scale);
    canvas.getContext('2d').drawImage(img,0,0,canvas.width,canvas.height);
    canvas.toBlob(async blob=>{
      const r=await fetch('/api/background',{method:'POST',
        headers:{'Content-Type':'image/jpeg'},body:blob});
      if(r.ok){document.body.style.backgroundImage=`url(/background?t=${Date.now()})`;alert('Background updated.');}
      else alert('Upload failed.');
    },'image/jpeg',0.82);
  };
  img.src=URL.createObjectURL(file);
  input.value='';
}
async function removeBg(){
  await fetch('/api/background',{method:'DELETE'});
  document.body.style.backgroundImage='';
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
  const r=await fetch('/api/presets'); if(r.status===401){location.reload();return;}
  presets=await r.json(); renderPresets();
}
function renderPresets(){
  document.getElementById('presets').innerHTML='<span>Quick-add:</span>'+presets.map(p=>
    `<button type="button" class="preset" onclick="fillPreset(${p.id})">${esc(p.name)}<span class="x" onclick="event.stopPropagation();delPreset(${p.id})">×</span></button>`).join('');
}
function fillPreset(id){
  const p=presets.find(x=>x.id===id); if(!p) return;
  document.getElementById('name').value=p.name;
  document.getElementById('qty').value=p.qty;
  document.getElementById('unit').value=p.unit;
  document.getElementById('location').value=['Fridge','Freezer','Door','Pantry'].includes(p.location)?p.location:'Fridge';
  setExpiry(p.expiry_days||0);
  document.getElementById('name').focus();
}
async function savePreset(){
  const name=document.getElementById('name').value.trim(); if(!name){alert('Type an item name first.');return;}
  const exp=document.getElementById('expiry').value;
  const days=exp?Math.max(0,daysLeft(exp)||0):0;
  await fetch('/api/presets',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({name,qty:parseFloat(document.getElementById('qty').value)||1,
      unit:document.getElementById('unit').value.trim(),
      location:document.getElementById('location').value,expiry_days:days})});
  loadPresets();
}
async function delPreset(id){
  if(!confirm('Remove this quick-add?')) return;
  await fetch('/api/presets/'+id,{method:'DELETE'}); loadPresets();
}
async function loadShop(){
  const r=await fetch('/api/shopping'); if(r.status===401){location.reload();return;}
  shopping=await r.json(); renderShop();
}
function renderShop(){
  document.getElementById('shopcount').textContent=shopping.length;
  const el=document.getElementById('shoplist');
  if(!shopping.length){el.innerHTML='<div class="empty">Shopping list is empty.</div>';return;}
  el.innerHTML=shopping.map(i=>`
    <div class="item"><div class="grow"><div class="name">${esc(i.name)}</div>
    <div class="meta">need ${i.qty}${i.unit?' '+esc(i.unit):''}</div></div>
    <div class="actions"><button class="ghost" onclick="bought(${i.id})">Bought ✓</button>
    <button class="danger" onclick="delShop(${i.id})">✕</button></div></div>`).join('');
}
async function addShop(){
  const name=document.getElementById('shop-name').value.trim(); if(!name) return;
  await fetch('/api/shopping',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({name,qty:parseFloat(document.getElementById('shop-qty').value)||1})});
  document.getElementById('shop-name').value=''; document.getElementById('shop-qty').value='1';
  loadShop();
}
async function need(id){
  const i=items.find(x=>x.id===id); if(!i) return;
  await fetch('/api/shopping',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({name:i.name,qty:1,unit:i.unit})});
  loadShop(); alert(i.name+' added to shopping list.');
}
async function bought(id){
  await fetch('/api/shopping/'+id+'/bought',{method:'POST'});
  loadShop(); load();
}
async function delShop(id){
  await fetch('/api/shopping/'+id,{method:'DELETE'}); loadShop();
}
function setExpiry(days){
  const el=document.getElementById('expiry');
  if(!days){ el.value=''; return; }
  const d=new Date();
  d.setDate(d.getDate()+days);
  const y=d.getFullYear(), m=String(d.getMonth()+1).padStart(2,'0'), day=String(d.getDate()).padStart(2,'0');
  el.value=`${y}-${m}-${day}`;
}
async function load(){ const r=await fetch('/api/items'); if(r.status===401){location.reload();return;} items=await r.json(); render(); }
async function loadAll(){
  const r=await fetch('/api/bootstrap');
  if(r.status===401){location.reload();return;}
  const d=await r.json();
  items=d.items; presets=d.presets; shopping=d.shopping;
  render(); renderPresets(); renderShop(); applySettings(d.settings);
}
function applySettings(st){
  renderSwatches();
  if(st.accent) document.documentElement.style.setProperty('--accent',st.accent);
  if(st.dim!==undefined){document.getElementById('dim').value=st.dim;setDim(st.dim,false);}
  if(st.has_background) document.body.style.backgroundImage=`url(/background?v=${st.bg_version||0})`;
}
function daysLeft(d){ if(!d) return null;
  return Math.round((new Date(d+'T00:00')-new Date(new Date().toDateString()))/864e5); }
function expiryHtml(d){ const n=daysLeft(d); if(n===null) return '';
  if(n<0) return ' · <span class="expired">expired '+(-n)+'d ago</span>';
  if(n===0) return ' · <span class="expired">expires today</span>';
  if(n<=3) return ' · <span class="soon">expires in '+n+'d</span>';
  return ' · expires '+esc(d); }
function esc(s){ const e=document.createElement('div'); e.textContent=s; return e.innerHTML; }
function render(){
  const q=document.getElementById('search').value.toLowerCase();
  const shown=items.filter(i=>i.name.toLowerCase().includes(q));
  const el=document.getElementById('list');
  if(!shown.length){ el.innerHTML='<div class="empty">Nothing here yet. Add your first item above.</div>'; return; }
  el.innerHTML=shown.map(i=>`
    <div class="item">
      <div class="grow"><div class="name">${esc(i.name)}</div>
      <div class="meta">${esc(i.location)}${expiryHtml(i.expiry)}</div></div>
      <button class="qtybtn ghost" onclick="bump(${i.id},-1)">−</button>
      <div class="qty">${i.qty}${i.unit?' '+esc(i.unit):''}</div>
      <button class="qtybtn ghost" onclick="bump(${i.id},1)">+</button>
      <div class="actions">
        <button class="ghost" onclick="edit(${i.id})">Edit</button>
        <button class="need" onclick="need(${i.id})">Need</button>
        <button class="danger" onclick="used(${i.id})">Used up</button>
      </div>
    </div>`).join('');
}
function edit(id){
  const i=items.find(x=>x.id===id); if(!i) return;
  editingId=id;
  document.getElementById('name').value=i.name;
  document.getElementById('qty').value=i.qty;
  document.getElementById('unit').value=i.unit;
  document.getElementById('location').value=['Fridge','Freezer','Door','Pantry'].includes(i.location)?i.location:'Fridge';
  document.getElementById('expiry').value=i.expiry||'';
  document.getElementById('addbtn').textContent='Save changes';
  document.getElementById('canceledit').style.display='';
  window.scrollTo({top:0,behavior:'smooth'});
  document.getElementById('name').focus();
}
function cancelEdit(){
  editingId=null;
  document.getElementById('name').value='';
  document.getElementById('qty').value='1';
  document.getElementById('unit').value='';
  document.getElementById('expiry').value='';
  document.getElementById('addbtn').textContent='Add';
  document.getElementById('canceledit').style.display='none';
}
async function add(){
  const name=document.getElementById('name').value.trim();
  if(!name) return;
  const payload={name,
      qty:parseFloat(document.getElementById('qty').value)||1,
      unit:document.getElementById('unit').value.trim(),
      location:document.getElementById('location').value,
      expiry:document.getElementById('expiry').value};
  if(editingId){
    await fetch('/api/items/'+editingId,{method:'PATCH',headers:{'Content-Type':'application/json'},
      body:JSON.stringify(payload)});
    cancelEdit();
  } else {
    await fetch('/api/items',{method:'POST',headers:{'Content-Type':'application/json'},
      body:JSON.stringify(payload)});
  }
  document.getElementById('name').value='';
  document.getElementById('qty').value='1';
  document.getElementById('unit').value='';
  document.getElementById('expiry').value='';
  load();
}
async function bump(id,delta){
  await fetch('/api/items/'+id,{method:'PATCH',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({delta})});
  load();
}
async function used(id){
  await fetch('/api/items/'+id,{method:'DELETE'});
  load();
}
document.getElementById('name').addEventListener('keydown',e=>{if(e.key==='Enter')add();});
loadAll();
</script></body></html>"""


LOGIN_PAGE = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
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


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def _send(self, code, ctype, body, extra=None):
        extra = dict(extra or {})
        if (len(body) > 512 and "gzip" in (self.headers.get("Accept-Encoding") or "")
                and ctype.startswith(("text/", "application/json"))):
            body = gzip.compress(body, 6)
            extra["Content-Encoding"] = "gzip"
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
        if not (extra and "Cache-Control" in extra):
            self.send_header("Cache-Control", "no-store")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()

    def _rate_limited(self):
        ip = self.client_address[0]
        now = time.time()
        attempts = [t for t in _login_attempts.get(ip, []) if now - t < 300]
        _login_attempts[ip] = attempts
        return len(attempts) >= 10

    def _record_fail(self):
        ip = self.client_address[0]
        now = time.time()
        attempts = [t for t in _login_attempts.get(ip, []) if now - t < 300]
        attempts.append(now)
        _login_attempts[ip] = attempts
        time.sleep(1)

    def _authed(self):
        if _valid_cookie(self.headers.get("Cookie")):
            return True
        auth = self.headers.get("Authorization")
        if auth:
            if self._rate_limited():
                return False
            if _valid_bearer(auth):
                return True
            self._record_fail()
        return False

    def _login(self, error=""):
        body = LOGIN_PAGE.replace(
            "__ERROR__",
            f'<p class="err">{error}</p>' if error else "").encode()
        self._send(200, "text/html; charset=utf-8", body)

    def _json(self, obj, code=200):
        self._send(code, "application/json", json.dumps(obj).encode())

    def _body(self, allow_list=False):
        try:
            n = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            return None
        if n < 0 or n > MAX_BODY:
            return None
        try:
            parsed = json.loads(self.rfile.read(n) or b"{}")
        except json.JSONDecodeError:
            return {}
        if isinstance(parsed, dict):
            return parsed
        if allow_list and isinstance(parsed, list):
            return parsed
        return {}

    def do_GET(self):
        path = urlparse(self.path).path
        if not self._authed():
            if path.startswith("/api/"):
                return self._json({"error": "login required"}, 401)
            return self._login()
        if path == "/":
            self._send(200, "text/html; charset=utf-8", PAGE.encode())
        elif path == "/api/bootstrap":
            with db() as conn:
                items = [dict(r) for r in conn.execute(
                    "SELECT * FROM items ORDER BY (expiry=''), expiry, name COLLATE NOCASE")]
                presets = [dict(r) for r in conn.execute(
                    "SELECT * FROM presets ORDER BY name COLLATE NOCASE")]
                shopping = [dict(r) for r in conn.execute(
                    "SELECT * FROM shopping ORDER BY name COLLATE NOCASE")]
                settings = {r["key"]: r["value"] for r in conn.execute(
                    "SELECT key, value FROM settings")}
            bg = _bg_path()
            settings["has_background"] = bg is not None
            settings["bg_version"] = int(os.path.getmtime(bg)) if bg else 0
            self._json({"items": items, "presets": presets,
                        "shopping": shopping, "settings": settings})
        elif path == "/api/settings":
            with db() as conn:
                rows = conn.execute("SELECT key, value FROM settings").fetchall()
            out = {r["key"]: r["value"] for r in rows}
            bg = _bg_path()
            out["has_background"] = bg is not None
            out["bg_version"] = int(os.path.getmtime(bg)) if bg else 0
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
        elif path == "/api/export.csv":
            with db() as conn:
                rows = conn.execute(
                    "SELECT name, qty, unit, location, expiry, added FROM items ORDER BY name COLLATE NOCASE").fetchall()
            def q(v):
                return '"' + str(v).replace('"', '""') + '"'
            lines = ["name,qty,unit,location,expiry,added"] + [
                ",".join(q(r[k]) for k in ("name", "qty", "unit", "location", "expiry", "added"))
                for r in rows]
            body = ("\n".join(lines) + "\n").encode()
            self._headers(200, "text/csv; charset=utf-8", len(body),
                          {"Content-Disposition": "attachment; filename=fridge-inventory.csv"})
            self.wfile.write(body)
        elif path == "/api/backup.db":
            with open(DB, "rb") as f:
                body = f.read()
            self._headers(200, "application/octet-stream", len(body),
                          {"Content-Disposition": "attachment; filename=fridge-backup.db"})
            self.wfile.write(body)
        elif path == "/api/presets":
            with db() as conn:
                rows = conn.execute("SELECT * FROM presets ORDER BY name COLLATE NOCASE").fetchall()
            self._json([dict(r) for r in rows])
        elif path == "/api/shopping":
            with db() as conn:
                rows = conn.execute("SELECT * FROM shopping ORDER BY name COLLATE NOCASE").fetchall()
            self._json([dict(r) for r in rows])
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
        if path == "/api/settings":
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            allowed = {}
            if isinstance(d.get("accent"), str) and len(d["accent"]) == 7 and d["accent"].startswith("#"):
                try:
                    int(d["accent"][1:], 16); allowed["accent"] = d["accent"]
                except ValueError:
                    pass
            if "dim" in d:
                try:
                    allowed["dim"] = str(max(0, min(90, int(float(d["dim"])))))
                except (TypeError, ValueError):
                    pass
            with db() as conn:
                for k, v in allowed.items():
                    conn.execute("INSERT INTO settings (key, value) VALUES (?,?) "
                                 "ON CONFLICT(key) DO UPDATE SET value=excluded.value", (k, v))
                conn.commit()
            return self._json({"ok": True, "saved": allowed})
        if path == "/api/background":
            try:
                n = int(self.headers.get("Content-Length") or 0)
            except ValueError:
                n = -1
            if n <= 0 or n > 4 * 1024 * 1024:
                return self._json({"error": "image must be under 4 MB"}, 413)
            data = self.rfile.read(n)
            if data[:3] == b"\xff\xd8\xff":
                ext = ".jpg"
            elif data[:8] == b"\x89PNG\r\n\x1a\n":
                ext = ".png"
            elif data[:4] == b"RIFF" and data[8:12] == b"WEBP":
                ext = ".webp"
            else:
                return self._json({"error": "not a JPEG, PNG, or WebP image"}, 400)
            for old_ext in BG_EXTS:
                old = os.path.join(HERE, "background" + old_ext)
                if os.path.exists(old):
                    os.remove(old)
            tmp = os.path.join(HERE, "background.tmp")
            with open(tmp, "wb") as f:
                f.write(data)
            os.replace(tmp, os.path.join(HERE, "background" + ext))
            return self._json({"ok": True, "bytes": len(data)}, 201)
        if path == "/api/password":
            global PASSWORD
            if os.environ.get("FRIDGE_PASSWORD"):
                return self._json({"error": "password is set by environment variable"}, 400)
            if self._rate_limited():
                return self._json({"error": "Too many tries. Wait 5 minutes."}, 429)
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            current = str(d.get("current") or "")
            new = str(d.get("new") or "")
            if not PASSWORD or not hmac.compare_digest(current, PASSWORD):
                self._record_fail()
                return self._json({"error": "Current password is wrong."}, 401)
            if len(new) < 8 or len(new) > 200:
                return self._json({"error": "New password must be 8-200 characters."}, 400)
            tmp = os.path.join(HERE, "password.txt.tmp")
            with open(tmp, "w") as f:
                f.write(new)
            os.chmod(tmp, 0o600)
            os.replace(tmp, os.path.join(HERE, "password.txt"))
            PASSWORD = new
            return self._json({"ok": True})
        if path == "/api/presets":
            d = self._body()
            if d is None:
                return self._json({"error": "request too large"}, 413)
            row = _parse_preset(d)
            if row is None:
                return self._json({"error": "name required"}, 400)
            with db() as conn:
                conn.execute(
                    """INSERT INTO presets (name, qty, unit, location, expiry_days)
                       VALUES (?,?,?,?,?)
                       ON CONFLICT(name) DO UPDATE SET qty=excluded.qty,
                         unit=excluded.unit, location=excluded.location,
                         expiry_days=excluded.expiry_days""", row)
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
                    (row[0], row[1], row[2], date.today().isoformat()))
                conn.commit()
            return self._json({"id": cur.lastrowid}, 201)
        parts = path.strip("/").split("/")
        if len(parts) == 4 and parts[:2] == ["api", "shopping"] and parts[2].isdigit() and parts[3] == "bought":
            with db() as conn:
                row = conn.execute("SELECT * FROM shopping WHERE id=?", (int(parts[2]),)).fetchone()
                if row is None:
                    return self._json({"error": "not found"}, 404)
                preset = conn.execute(
                    "SELECT * FROM presets WHERE name=? COLLATE NOCASE", (row["name"],)).fetchone()
                expiry = ""
                location = "Fridge"
                if preset is not None:
                    location = preset["location"]
                    if preset["expiry_days"]:
                        from datetime import timedelta
                        expiry = (date.today() + timedelta(days=preset["expiry_days"])).isoformat()
                cur = conn.execute(
                    "INSERT INTO items (name, qty, unit, location, expiry, added) VALUES (?,?,?,?,?,?)",
                    (row["name"], row["qty"], row["unit"], location, expiry,
                     date.today().isoformat()))
                conn.execute("DELETE FROM shopping WHERE id=?", (int(parts[2]),))
                conn.commit()
            return self._json({"id": cur.lastrowid}, 201)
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
                        "INSERT INTO items (name, qty, unit, location, expiry, added) VALUES (?,?,?,?,?,?)",
                        row)
                    ids.append(cur.lastrowid)
                conn.commit()
            return self._json({"ids": ids, "count": len(ids),
                               "skipped": skipped}, 201)
        row = _parse_item(d)
        if row is None:
            return self._json({"error": "name required"}, 400)
        with db() as conn:
            cur = conn.execute(
                "INSERT INTO items (name, qty, unit, location, expiry, added) VALUES (?,?,?,?,?,?)",
                row)
            conn.commit()
        self._json({"id": cur.lastrowid}, 201)

    def _do_login(self):
        if self._rate_limited():
            return self._login("Too many tries. Wait 5 minutes.")
        try:
            n = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            n = -1
        if n < 0 or n > MAX_BODY:
            return self._login("Request too large.")
        form = parse_qs(self.rfile.read(n).decode(errors="replace"))
        given = (form.get("password") or [""])[0]
        if PASSWORD and hmac.compare_digest(given, PASSWORD):
            exp = int(time.time()) + COOKIE_DAYS * 86400
            cookie = (f"fridge_auth={exp}.{_token(exp)}; Path=/; "
                      f"Max-Age={COOKIE_DAYS * 86400}; HttpOnly; SameSite=Lax")
            self._headers(303, "text/plain", 0,
                          {"Location": "/", "Set-Cookie": cookie})
            return
        self._record_fail()
        return self._login("Wrong password.")

    def do_PATCH(self):
        if not self._authed():
            return self._json({"error": "login required"}, 401)
        parts = urlparse(self.path).path.strip("/").split("/")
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
                    "UPDATE items SET name=?, qty=?, unit=?, location=?, expiry=? WHERE id=?",
                    row[:5] + (int(parts[2]),))
                conn.commit()
            if cur.rowcount == 0:
                return self._json({"error": "not found"}, 404)
            return self._json({"ok": True})
        try:
            delta = float(d.get("delta", 0))
            if not math.isfinite(delta) or abs(delta) > MAX_QTY:
                delta = 0.0
        except (TypeError, ValueError):
            delta = 0.0
        with db() as conn:
            conn.execute("UPDATE items SET qty = MAX(qty + ?, 0) WHERE id = ?",
                         (delta, int(parts[2])))
            conn.commit()
        self._json({"ok": True})

    def do_DELETE(self):
        if not self._authed():
            return self._json({"error": "login required"}, 401)
        parts = urlparse(self.path).path.strip("/").split("/")
        if parts == ["api", "background"]:
            bg = _bg_path()
            if bg is not None:
                os.remove(bg)
            return self._json({"ok": True})
        if len(parts) == 3 and parts[:2] in (["api", "presets"], ["api", "shopping"]) and parts[2].isdigit():
            table = "presets" if parts[1] == "presets" else "shopping"
            with db() as conn:
                conn.execute(f"DELETE FROM {table} WHERE id = ?", (int(parts[2]),))
                conn.commit()
            return self._json({"ok": True})
        if len(parts) != 3 or parts[:2] != ["api", "items"] or not parts[2].isdigit():
            return self._json({"error": "not found"}, 404)
        with db() as conn:
            conn.execute("DELETE FROM items WHERE id = ?", (int(parts[2]),))
            conn.commit()
        self._json({"ok": True})

    def log_message(self, *args):
        pass

    def handle_error(self, request, client_address):
        pass  # phones closing pages mid-load is normal, not an error


if __name__ == "__main__":
    db().close()
    if not PASSWORD:
        print("WARNING: no password set (FRIDGE_PASSWORD or password.txt) -- "
              "anyone on your LAN can use this app.")
    print(f"Fridge Tracker on http://{BIND}:{PORT}")
    # If BIND is the Tailscale 100.x address, tailscaled may not have
    # created it yet at boot -- retry for up to a minute instead of dying.
    for attempt in range(30):
        try:
            ThreadingHTTPServer((BIND, PORT), Handler).serve_forever()
            break
        except OSError:
            if attempt == 29:
                raise
            time.sleep(2)
