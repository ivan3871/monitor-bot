#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
monitor.py — мониторинг Bazoš.cz, Sbazar.cz и Aukro.cz + оценка через Gemini + уведомления в Telegram.
Зависимости: requests, beautifulsoup4, seleniumbase (опционально для Aukro).
Запуск (a-Shell):  pip install requests beautifulsoup4   затем   python monitor.py
"""

import argparse
import hashlib
import json
import os
import random
import re
import sqlite3
import statistics
import sys
import time
import unicodedata
from datetime import datetime, timezone
from urllib.parse import urljoin, urlparse, quote_plus

import requests
from bs4 import BeautifulSoup

try:
    from seleniumbase import SB
except ImportError:
    SB = None

# ============================ НАСТРОЙКИ ============================
MAX_RUNTIME_SECONDS = 300
DRY_RUN = False
REQUEST_TIMEOUT = 9
GEMINI_TIMEOUT = 12
GEMINI_COOLDOWN_SEC = 18

SEARCH_KEYWORDS = [
    "Ray-Ban Meta", "DJI", "Avata", "Mini 4", "PlayStation 5", "PS5", "Meta Quest",
    "Oculus", "Apple Watch", "AirPods", "Garmin", "GoPro", "Insta360", "projektor",
    "Steam Deck", "Nintendo Switch", "Dyson", "MacBook", "iPad",
]

CATEGORY_URLS = [
    "https://mobil.bazos.cz/",
    "https://pc.bazos.cz/",
]
BAZOS_SEARCH_URL = ("https://www.bazos.cz/search.php?hledat={query}"
                    "&rubriky=www&hlokalita=&humkreis=25&cenaod=&cenado=&order=")

# --- Sbazar.cz (JSON REST API, без браузера) ---
SBAZAR_ENABLED = True
SBAZAR_API_URL = "https://www.sbazar.cz/api/v1/items/search"
SBAZAR_BASE = "https://www.sbazar.cz/"
SBAZAR_CATEGORY_IDS = [
    94,   # Mobil bazar
    30,   # Elektro a počítače
]
SBAZAR_CATEGORY_LIMIT = 20
SBAZAR_SEARCH_LIMIT = 10
SBAZAR_DELAY = (0.5, 1.0)
SBAZAR_MAX_CONSECUTIVE_ERRORS = 2
SBAZAR_ERR = [0]

MIN_PRICE_CZK = 1500

# Стоп-слова, проверяются и в заголовке, и в описании
HARD_STOP_WORDS = [
    "poptávám", "poptavka", "koupím", "koupim", "sháním", "shanim",
    "pronájem", "pronajem", "půjčím", "pujcim",
    "na díly", "na dily", "náhradní díly", "nahradni díly",
    "nefunkční", "nefunkcni", "rozbitý", "rozbity",
    "prasklý", "praskly", "poškozený", "poskozeny",
    "blokovaný", "blokovany", "mdm",
]

# Стоп-слова, проверяются ТОЛЬКО в заголовке (в описании это могут быть комплектующие)
TITLE_ONLY_STOP_WORDS = [
    "kryt", "pouzdro", "obal", "řemínek", "reminek",
    "krabice", "nabíječka", "nabijecka", "kabel", "kablik",
    "dokovací stanice", "dock",
    "ps vr", "psvr", "playstation vr",
    "ovladač", "ovladac", "dualsense", "dualshock", "kinect", "volant",
    "stabilizátor", "stabilizator", "gimbal", "stativ", "selfie",
]

ACCESSORY_BUNDLE_PHRASES = [
    "s nabíjecím pouzdrem", "s nabijecim pouzdrem",
    "s pouzdrem", "s krytem", "s obalem",
    "včetně pouzdra", "vcetne pouzdra",
    "včetně krabice", "vcetne krabice",
    "s krabicí", "s krabici",
]

BATTERY_ONLY_RE = re.compile(r"(?<!\w)(?:baterie|baterií|baterii|akumulátor|akumulator)(?!\w)", re.I)
BATTERY_BUNDLE_RE = re.compile(
    r"(?:\bs\s+bateri|\bse\s+\d+\s*bateri|\bvčetně\s+bateri|\bvcetne\s+bateri"
    r"|\bs\s+akumulátor|\bs\s+akumulator|\+\s*\d*\s*bateri|\+\s*\d*\s*akumulátor)",
    re.I,
)
SHOWCASE_BAIT_RE = re.compile(r"odpočet\s*dph|odpocet\s*dph", re.I)
IMMEDIATE_PICKUP_RE = re.compile(r"okamžitě\s*k\s*odběru|okamzite\s*k\s*odberu", re.I)

SCAM_CONTACT_PHRASES = [
    "nevolat", "nevolat!", "nevolat.",
    "nereaguji na hovory", "na hovory nereaguji", "nezvedam", "nezvedám",
    "jen sms", "pouze sms",
    "pište na sms", "piste na sms", "pište sms", "piste sms",
    "jen email", "jen e-mail", "jen na mail", "jen mail",
    "pouze email", "pouze e-mail", "pouze na email", "pouze na e-mail", "pouze na mail",
    "pište na mail", "pisete na mail", "piste na mail",
    "pište na email", "pisete na email", "piste na email",
    "pište na e-mail", "piste na e-mail",
    "napište na mail", "napiste na mail",
    "napište na email", "napiste na email",
    "napište na e-mail", "napiste na e-mail",
    "ozvěte se na email", "ozvete se na email",
    "ozvěte se na e-mail", "ozvete se na e-mail",
    "ozvěte se na mail", "ozvete se na mail",
    "kontaktujte e-mailem", "kontaktujte emailem",
    "kontaktujte mě e-mailem", "kontaktujte me e-mailem",
    "kontaktujte mě emailem", "kontaktujte me emailem",
    "kontaktovat emailem", "kontaktovat e-mailem",
    "whatsapp", "viber", "telegram",
]
SCAM_COPY_WORDS = ["replika", "1:1", "klon", "aaa", "fake", "napodobenina", "kopie"]
SCAM_PREPAY_PHRASES = [
    "platba předem", "platba predem", "předplatba", "predplatba",
    "zálohu předem", "zalohu predem", "zašlete peníze", "zaslete penize",
    "pouze zásilkovna", "pouze zasilkovna", "pouze poštou", "pouze postou",
    "osobní předání není možné", "osobni predani neni mozne",
    "osobní odběr není možný", "osobni odber neni mozny",
    "jsem v zahraničí", "jsem v zahranici", "pošlu kurýrem", "poslu kuryrem",
]

GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()

ALLOWED_GEMINI_MODELS = [
    "gemini-3.5-flash-lite",
    "gemini-3.1-flash-lite",
    "gemini-3.1-flash-lite-preview",
    "gemini-3-flash-preview",
    "gemini-flash-latest",
]
GEMINI_MODELS = list(ALLOWED_GEMINI_MODELS)
GEMINI_MODEL_BLACKLIST = set()
_MODEL_COOLDOWN = {}
GEMINI_MIN_INTERVAL_SEC = 4.2
LAST_GEMINI_CALL_TS = 0.0
GEMINI_DAILY_QUOTA_COOLDOWN_SEC = 6 * 3600
GEMINI_MAX_CONSECUTIVE_429 = 3
GEMINI_GLOBAL_COOLDOWN_SEC = 30
_GEMINI_GLOBAL_COOLDOWN_UNTIL = [0.0]

GEMINI_LIST_URL = "https://generativelanguage.googleapis.com/v1beta/models"
GEMINI_URL = ("https://generativelanguage.googleapis.com/v1beta/models/"
              "{model}:generateContent")

TELEGRAM_MIN_DEAL_SCORE = 9
TELEGRAM_MIN_DISCOUNT_RATIO = 0.30
TELEGRAM_MIN_PROFIT_CZK = 1500
MEDIAN_MAX_ABOVE_RATIO = 0.10
MEDIAN_MAX_PRICE_RATIO = 0.72

LOW_STATS_RADAR_ENABLED = True
LOW_STATS_MIN_PRICE_CZK = 2000
LOW_STATS_MAX_PRICE_RATIO = 0.65
LOW_STATS_MIN_DEAL_SCORE = 8
LOW_STATS_MIN_PROFIT_CZK = 1500
LOW_STATS_BROAD_SEARCH_ENABLED = True

LIVE_STATS_ENABLED = True
LIVE_STATS_MIN_PRICE_CZK = 2000
LIVE_MAX_QUERIES_PER_RUN = 25
LIVE_SBAZAR_LIMIT = 20
LIVE_CLUSTER_MIN_RATIO = 0.35
LIVE_CLUSTER_MAX_RATIO = 2.50
MAX_GADGET_PRICE_CZK = 120000
LIVE_QUERIED = set()
LIVE_QUERY_COUNT = [0]
TELEGRAM_MAX_PHONE_ITEMS_PER_RUN = 8

AUKRO_MIN_AUCTION_BID_CZK = 300
AUKRO_MAX_CONSECUTIVE_CF_ERRORS = 3

TELEGRAM_BOT_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "").strip()

AUKRO_ENABLED = False
AUKRO_CATEGORY_URLS = [
    "https://aukro.cz/mobilni-telefony",
    "https://aukro.cz/pocitace-a-hry",
    "https://aukro.cz/foto",
    "https://aukro.cz/elektronika",
]
AUKRO_SEARCH_URL = "https://aukro.cz/vysledky-vyhledavani?text={query}"
AUKRO_STREAMS = [
    ("kupte", "?sort=startingTime:desc&buyNow=true"),
    ("auction", "?sort=endingTime:asc&auction=true"),
]
AUKRO_AUCTION_MAX_MINUTES = 120

USE_LIQUID_PREFILTER = False
LIQUID_KEYWORDS = [
    "playstation", "ps5", "ps4", "ps 5", "ps 4", "xbox", "nintendo", "switch", "steam deck",
    "dji", "mavic", "avata", "fpv", "dron", "drone",
    "iphone", "macbook", "ipad", "apple", "airpods", "watch", "mac mini", "imac",
    "sony", "canon", "nikon", "fuji", "gopro", "insta360", "lumix", "objektiv",
    "fotoaparát", "fotoaparat", "kamera", "rtx", "gtx", "radeon", "geforce",
    "nvidia", "grafick", "herní", "gaming", "notebook", "laptop",
    "ray-ban", "rayban", "meta", "quest", "oculus", "garmin", "projektor", "dyson",
]

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
PRICES_PATH = os.path.join(BASE_DIR, "bazos_prices.json")
PRICES_MAX_PER_KEY = 40
PRICES_MAX_KEYS = 5000
PRICES_STATS_MIN_SAMPLES = 3

DB_PATH = os.path.join(BASE_DIR, "bazos_seen.db")
LAST_RUN_LOG_PATH = os.path.join(BASE_DIR, "last_run.log")
LAST_RUN_LOG_MAX_LINES = 600
_RUN_LOG_LINES = []

FIRST_RUN_TEST_COUNT = 2
FINGERPRINT_WINDOW_DAYS = 14

HEADERS = {
    "User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "cs-CZ,cs;q=0.9",
    "Referer": "https://www.bazos.cz/",
}

session = requests.Session()
session.headers.update(HEADERS)

AD_HREF_RE = re.compile(r"/inzerat/(\d+)")
PRICE_RE = re.compile(r"(\d{1,3}(?:[\s\u00a0.]\d{3})+|\d+)(?:[.,]\d{1,2})?\s*(?:Kč|CZK)", re.I)
_NON_TEXT_RE = re.compile(
    "[" "\U0001F300-\U0001FAFF" "\U00002600-\U000027BF" "\U0001F000-\U0001F0FF" "\uFE0F\u200B-\u200F\u2060" "]+",
    flags=re.UNICODE,
)

RUN_START_TS = time.time()
CHECKED_THIS_RUN = set()


class RateLimited(Exception):
    """Сервер ответил 429."""


class TimeBudgetExceeded(Exception):
    """Общий таймер прогона исчерпан."""


def log(msg):
    elapsed = int(time.time() - RUN_START_TS)
    line = "[%s +%ds] %s" % (datetime.now().strftime("%H:%M:%S"), elapsed, msg)
    print(line, flush=True)
    _RUN_LOG_LINES.append(line)
    if len(_RUN_LOG_LINES) > LAST_RUN_LOG_MAX_LINES:
        del _RUN_LOG_LINES[:len(_RUN_LOG_LINES) - LAST_RUN_LOG_MAX_LINES]


def flush_run_log():
    if DRY_RUN:
        return
    try:
        tmp = LAST_RUN_LOG_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            f.write("\n".join(_RUN_LOG_LINES) + ("\n" if _RUN_LOG_LINES else ""))
        os.replace(tmp, LAST_RUN_LOG_PATH)
    except Exception as e:
        print("⚠ не удалось записать %s: %s" % (LAST_RUN_LOG_PATH, e), flush=True)


def check_time_budget(stage=""):
    if time.time() - RUN_START_TS > MAX_RUNTIME_SECONDS:
        raise TimeBudgetExceeded("время прогона исчерпано%s" % ((" (" + stage + ")") if stage else ""))


def pause_short():
    time.sleep(random.uniform(0.3, 0.9))


def pause_medium():
    time.sleep(random.uniform(1.5, 2.5))


# ------------------------------ БАЗА ------------------------------
def db_connect():
    if DRY_RUN:
        conn = sqlite3.connect(":memory:")
    else:
        conn = sqlite3.connect(DB_PATH)
    conn.execute("""
        CREATE TABLE IF NOT EXISTS seen (
            id TEXT PRIMARY KEY,
            ts INTEGER,
            fingerprint TEXT,
            fp_ts INTEGER
        )
    """)
    cols = {r[1] for r in conn.execute("PRAGMA table_info(seen)")}
    if "fingerprint" not in cols:
        conn.execute("ALTER TABLE seen ADD COLUMN fingerprint TEXT")
    if "fp_ts" not in cols:
        conn.execute("ALTER TABLE seen ADD COLUMN fp_ts INTEGER")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_seen_fp ON seen(fingerprint)")
    conn.execute("""
        CREATE TABLE IF NOT EXISTS city_distances (
            city_norm TEXT PRIMARY KEY,
            km INTEGER,
            ts INTEGER
        )
    """)
    conn.commit()
    return conn


def db_count(conn):
    return conn.execute("SELECT COUNT(*) FROM seen").fetchone()[0]


def db_has_prefix(conn, prefix):
    return conn.execute("SELECT 1 FROM seen WHERE id LIKE ? LIMIT 1", (prefix + "%",)).fetchone() is not None


def db_is_seen(conn, ad_id):
    return conn.execute("SELECT 1 FROM seen WHERE id=?", (ad_id,)).fetchone() is not None


def db_fingerprint_seen(conn, fp):
    if not fp:
        return False
    cutoff = int(time.time()) - FINGERPRINT_WINDOW_DAYS * 86400
    row = conn.execute(
        "SELECT 1 FROM seen WHERE fingerprint=? AND fp_ts>=? LIMIT 1", (fp, cutoff)
    ).fetchone()
    return row is not None


def db_mark(conn, ad_id, fingerprint=None):
    if DRY_RUN:
        return
    now = int(time.time())
    try:
        conn.execute(
            "INSERT OR IGNORE INTO seen (id, ts, fingerprint, fp_ts) VALUES (?, ?, ?, ?)",
            (ad_id, now, fingerprint, now if fingerprint else None),
        )
        if fingerprint:
            conn.execute(
                "UPDATE seen SET fingerprint=?, fp_ts=? WHERE id=? AND (fingerprint IS NULL OR fingerprint='')",
                (fingerprint, now, ad_id),
            )
        conn.commit()
    except Exception as e:
        log("  ⚠ ошибка записи в базу (id=%s): %s" % (ad_id, e))


# ------------------ РАССТОЯНИЕ ПО ТРАССЕ (КЭШ В БД) ---------------
HOME_CITY_NAME = "Mladá Boleslav"
HOME_LAT = 50.4113
HOME_LON = 14.9032
NOMINATIM_URL = "https://nominatim.openstreetmap.org/search"
OSRM_ROUTE_URL = "https://router.project-osrm.org/route/v1/driving/{lon1},{lat1};{lon2},{lat2}"
GEO_TIMEOUT = 4


def _clean_city_query(city_raw):
    if not city_raw:
        return ""
    c = city_raw.split("·")[0].strip()
    c = re.sub(r"\b\d{3}\s?\d{2}\b", "", c)
    c = re.sub(r"\b(?:okres|kraj|město|mesto)\b.*", "", c, flags=re.I)
    c = re.split(r"[,\(\)/]", c)[0]
    c = re.sub(r"\s+-\s+.*$", "", c)
    c = re.sub(r"\s+", " ", c).strip(" -.,")
    return c


def _city_norm_key(city_clean):
    s = unicodedata.normalize("NFKD", (city_clean or "").lower())
    s = "".join(ch for ch in s if not unicodedata.combining(ch))
    return re.sub(r"\s+", " ", s).strip()


def _db_get_city_km(conn, city_norm):
    if conn is None or not city_norm:
        return False, None
    try:
        row = conn.execute("SELECT km FROM city_distances WHERE city_norm=?", (city_norm,)).fetchone()
        if row is not None:
            return True, row[0]
    except Exception:
        pass
    return False, None


def _db_set_city_km(conn, city_norm, km):
    if DRY_RUN or conn is None or not city_norm:
        return
    try:
        conn.execute(
            "INSERT OR REPLACE INTO city_distances (city_norm, km, ts) VALUES (?, ?, ?)",
            (city_norm, km, int(time.time())),
        )
        conn.commit()
    except Exception:
        pass


def get_road_distance_km(city_raw, conn=None):
    clean = _clean_city_query(city_raw)
    if not clean:
        return None
    norm = _city_norm_key(clean)
    if not norm:
        return None
    if norm in ("mlada boleslav", "kosmonosy"):
        return 0

    found, cached_km = _db_get_city_km(conn, norm)
    if found:
        return cached_km

    if DRY_RUN:
        return None

    try:
        check_time_budget("geo_distance")
        r = requests.get(
            NOMINATIM_URL,
            params={"q": "%s, Czechia" % clean, "format": "json", "limit": 1, "countrycodes": "cz"},
            headers={"User-Agent": "monitor-bot-cz/1.0 (personal-use)"},
            timeout=GEO_TIMEOUT,
        )
        if r.status_code != 200:
            return None
        places = r.json()
        if not places:
            _db_set_city_km(conn, norm, None)
            return None
        lat = float(places[0]["lat"])
        lon = float(places[0]["lon"])

        route_url = OSRM_ROUTE_URL.format(lon1=HOME_LON, lat1=HOME_LAT, lon2=lon, lat2=lat)
        rr = requests.get(
            route_url,
            params={"overview": "false"},
            headers={"User-Agent": "monitor-bot-cz/1.0 (personal-use)"},
            timeout=GEO_TIMEOUT,
        )
        if rr.status_code != 200:
            return None
        rdata = rr.json()
        routes = rdata.get("routes") or []
        if not routes or "distance" not in routes[0]:
            _db_set_city_km(conn, norm, None)
            return None
        km = int(round(float(routes[0]["distance"]) / 1000.0))
        _db_set_city_km(conn, norm, km)
        log("  🛣 дистанция по трассе до %s: ~%d км (сохранено в БД)" % (clean, km))
        return km
    except TimeBudgetExceeded:
        raise
    except Exception as e:
        log("  🛣 не удалось посчитать дистанцию для «%s»: %s" % (clean, type(e).__name__))
        return None


def format_location_line(city_raw, conn=None):
    city = (city_raw or "").strip()
    if not city:
        return "—"
    km = get_road_distance_km(city, conn=conn)
    if km is None:
        return city
    if km == 0:
        return "%s (рядом, ~0 км от %s)" % (city, HOME_CITY_NAME)
    return "%s (~%d км по трассе от %s)" % (city, km, HOME_CITY_NAME)


# ---------------------------- ОТПЕЧАТОК ---------------------------
def _normalize_text(s):
    if not s:
        return ""
    s = _NON_TEXT_RE.sub(" ", s)
    s = s.lower()
    s = re.sub(r"[^\w\s]+", " ", s, flags=re.UNICODE)
    s = re.sub(r"\s+", " ", s).strip()
    return s


def make_fingerprint(ad, desc=""):
    title_norm = _normalize_text(ad.get("title") or "")
    price = ad.get("price")
    desc_src = desc or ad.get("snippet") or ""
    desc_norm = _normalize_text(desc_src)[:120]
    raw = "%s|%s|%s" % (title_norm, price if price is not None else "", desc_norm)
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


# ---------------- ИДЕНТИФИКАЦИЯ МОДЕЛИ (для статистики) ------------
DEVICE_PATTERNS = [
    (r"\biphone\s*(se)?\b", "iphone"),
    (r"\bipad\s*(pro|air|mini)?\b", "ipad"),
    (r"\bmacbook\s*(pro|air)?\b", "macbook"),
    (r"\bmac\s*mini\b", "mac mini"),
    (r"\bimac\b", "imac"),
    (r"\bairpods\s*(pro|max)?\b", "airpods"),
    (r"\bgalaxy\s*watch\b", "galaxy watch"),
    (r"\bgarmin\b", "garmin"),
    (r"\b(?:apple\s*|i)watch\s*(se|ultra|series)?\b", "apple watch"),
    (r"(?<!\bpro\s)(?<!\bna\s)\bplaystation\s*(5|4|3|2)?\b|(?<!\bpro\s)(?<!\bna\s)\bps\s*([5432])\b", "playstation"),
    (r"\bxbox\s*(series\s*[xs]|one|360)?\b", "xbox"),
    (r"\bnintendo\s*switch\b|\bswitch\b", "nintendo switch"),
    (r"\bsteam\s*deck\b", "steam deck"),
    (r"\bdji\b", "dji"),
    (r"\bmavic\b", "dji"),
    (r"\bavata\b", "dji"),
    (r"\bmini\s*\d\b", "dji"),
    (r"\brtx\s*\d{4}\b", "rtx"),
    (r"\bgtx\s*\d{3,4}\b", "gtx"),
    (r"\bradeon\s*(rx)?\s*\d{3,4}\b", "radeon"),
    (r"\bgo\s*pro\b", "gopro"),
    (r"\binsta\s*360\b|\binsta360\b", "insta360"),
    (r"\bsony\b", "sony"),
    (r"\bcanon\b", "canon"),
    (r"\bnikon\b", "nikon"),
    (r"\bmeta\s*quest\b", "meta quest"),
    (r"\boculus\b", "oculus"),
    (r"\bray-?\s*ban\b", "ray-ban"),
    (r"\bprojektor\b", "projektor"),
    (r"\bdyson\b", "dyson"),
]

MOD_WORDS = {
    "pro", "max", "plus", "mini", "ultra", "slim", "digital", "oled", "lcd", "se", "air", "lite",
    "gt", "ti", "super", "xt", "xr", "xs", "solar", "sapphire", "amoled",
}

STORAGE_RE = re.compile(r"\b(\d{2,4})\s*(gb|g|tb|t)\b", re.I)
RAM_SSD_PAIR_RE = re.compile(r"\b(\d{1,2})\s*/\s*(128|256|512|1000|1024|2000|2048)\b")
APPLE_CHIP_RE = re.compile(r"\b(m[1-5])(?:\s*(pro|max|ultra))?\b", re.I)


def extract_model_signature(title):
    if not title:
        return None
    t = title.lower()
    t = re.sub(r"\b\d{1,3}(?:[\s\u00a0.]\d{3})+\s*(?:kč|kc|czk)?\b", " ", t, flags=re.I)
    t = re.sub(r"\b\d{1,2}\s*/\s*2[0-9]\b", " ", t)
    ram_ssd = RAM_SSD_PAIR_RE.search(t)
    t = RAM_SSD_PAIR_RE.sub(lambda m: " %sgb " % m.group(2), t)

    t = re.sub(r"[^\w\s]+", " ", t, flags=re.UNICODE)
    t = re.sub(r"\b(\d{1,2})pm\b", r"\1 pro max", t)
    t = re.sub(r"\b(\d{1,2})(pro|max|plus|mini|ultra|air|s)\b", r"\1 \2", t)

    device = None
    for pat, name in DEVICE_PATTERNS:
        if re.search(pat, t):
            device = name
            break
    if not device:
        return None

    storage = None
    storage_candidates = []
    for m in STORAGE_RE.finditer(t):
        num, unit = int(m.group(1)), m.group(2).lower()
        val_gb = num * 1024 if unit.startswith("t") else num
        label = ("%stb" % num) if unit.startswith("t") else ("%sgb" % num)
        storage_candidates.append((val_gb, label))
    if storage_candidates:
        storage_candidates.sort(key=lambda x: x[0], reverse=True)
        storage = storage_candidates[0][1]
    elif ram_ssd:
        storage = "%sgb" % ram_ssd.group(2)

    words = t.split()
    mods = set()
    numbers = []
    for i, w in enumerate(words):
        if w == "pro" and i > 0 and words[i - 1] in ("vhodne", "vhodné", "urceno", "určeno", "ideální", "idealni", "baterie", "kryt", "obal"):
            continue
        if w == "pro" and i + 1 < len(words) and words[i + 1] in ("gta", "deti", "děti", "zacatecniky", "začátečníky", "dji", "iphone", "ipad", "macbook", "ps5", "xbox", "switch"):
            continue
        if w == "se" and device not in ("iphone", "apple watch"):
            continue
        if w in MOD_WORDS:
            mods.add(w)
        if re.fullmatch(r"\d{1,4}", w):
            numbers.append((i, int(w)))
        if w in ("mini", "avata", "mavic", "series", "rtx", "gtx", "rx") and i + 1 < len(words) and re.fullmatch(r"\d{1,4}|[xs]", words[i + 1]):
            mods.add("%s %s" % (w, words[i + 1]))

    if re.search(r"\bquest\s*3\b", t) and re.search(r"\bquest\s*2\b", t):
        return None
    if re.search(r"\b(?:ps5|playstation\s*5)\b", t) and re.search(r"\bxbox\b", t):
        return None
    if re.search(r"\b(?:rtx|gtx|rx)\s*\d{3,4}\b", t) and "podobn" in t:
        return None

    if device in ("macbook", "ipad", "mac mini", "imac"):
        cm = APPLE_CHIP_RE.search(t)
        if cm:
            chip = cm.group(1).lower()
            if cm.group(2):
                chip = "%s %s" % (chip, cm.group(2).lower())
            mods.add(chip)

    model = None
    if device == "macbook":
        cm = APPLE_CHIP_RE.search(t)
        if cm:
            model = cm.group(1).lower()
            if cm.group(2):
                model = "%s %s" % (model, cm.group(2).lower())
        else:
            ym = re.search(r"\
