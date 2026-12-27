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
    "Ray-Ban Meta", "Rokid", "Rokid Max", "DJI", "Avata", "Mini 4", "PlayStation 5", "PS5", "Xbox", "Meta Quest",
    "Oculus", "Apple Watch", "Huawei Watch", "Huawei D2", "Huawei D3", "AirPods", "Garmin", "GoPro", "Insta360", "projektor",
    "Steam Deck", "Nintendo Switch", "Dyson", "MacBook", "iPad",
    "ROG Ally", "Legion Go", "RTX", "Radeon RX", "WH-1000XM", "Roborock", "Dreame",
]

# Эти запросы выполняются первыми на Bazoš и Sbazar, до категорий и ротации (иначе не хватает времени)
PRIORITY_KEYWORDS = ["PlayStation 5", "PS5"]
PRIORITY_SEARCH_LIMIT = 20
SBAZAR_PHRASES_DONE = []             # какие запросы реально выполнились (для сводки)
BAZOS_QUERIES_DONE = []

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
    # аксессуары и периферия к консолям/камерам
    "ps vr", "psvr", "playstation vr",
    "ovladač", "ovladac", "dualsense", "dualshock", "kinect", "volant",
    "stabilizátor", "stabilizator", "gimbal", "stativ", "selfie",
]

# Фразы-исключения: если в заголовке это встречается, значит продаётся комплект, а не аксессуар
ACCESSORY_BUNDLE_PHRASES = [
    "s nabíjecím pouzdrem", "s nabijecim pouzdrem",
    "s pouzdrem", "s krytem", "s obalem",
    "včetně pouzdra", "vcetne pouzdra",
    "včetně krabice", "vcetne krabice",
    "s krabicí", "s krabici",
    "s ovladačem", "s ovladacem",
    "se 2 ovladači", "se 2 ovladaci", "se dvěma ovladači", "se dvema ovladaci",
    "2 ovladače", "2 ovladace", "2x ovladač", "2x ovladac",
    "včetně ovladače", "vcetne ovladace",
    "fly more", "combo",
]

BATTERY_ONLY_RE = re.compile(r"(?<!\w)(?:baterie|baterií|baterii|akumulátor|akumulator)(?!\w)", re.I)
BATTERY_BUNDLE_RE = re.compile(
    r"(?:\bs\s+bateri|\bse\s+\d+\s*bateri|\bvčetně\s+bateri|\bvcetne\s+bateri"
    r"|\bs\s+akumulátor|\bs\s+akumulator|\+\s*\d*\s*bateri|\+\s*\d*\s*akumulátor)",
    re.I,
)
SHOWCASE_BAIT_RE = re.compile(r"odpočet\s*dph|odpocet\s*dph", re.I)
IMMEDIATE_PICKUP_RE = re.compile(r"okamžitě\s*k\s*odběru|okamzite\s*k\s*odberu", re.I)

# Маркеры комплектации дронов (тушка vs комплект)
DRONE_ONLY_RE = re.compile(
    r"\b(?:drone\s*only|pouze\s*dron|jen\s*dron|samotný\s*dron|samotny\s*dron"
    r"|bez\s*ovladače|bez\s*ovladace|bez\s*brýlí|bez\s*bryli|bez\s*příslušenství|bez\s*prislusenstvi"
    r"|care\s*refresh|výměně\s*v\s*rámci|vymene\s*v\s*ramci|po\s*výměně|po\s*vymene"
    r"|náhradní\s*kus|nahradni\s*kus|servisní\s*kus|servisni\s*kus)\b",
    re.I,
)
DRONE_COMBO_RE = re.compile(
    r"\b(?:fly\s*more|combo|goggles|brýle|bryle|motion\s*\d*|rc\s*\d*|fpv\s*controller"
    r"|ovladač|ovladac|nabíjecí\s*hub|nabijeci\s*hub|3\s*bateri|2\s*bateri|s\s*bateriemi)\b",
    re.I,
)


# Железные маркеры мошенничества в тексте (применяются вместе с «аномально низкой ценой»)
SCAM_CONTACT_PHRASES = [
    # запрет звонков / только SMS
    "nevolat", "nevolat!", "nevolat.",
    "nereaguji na hovory", "na hovory nereaguji", "nezvedam", "nezvedám",
    "jen sms", "pouze sms",
    "pište na sms", "piste na sms", "pište sms", "piste sms",
    # «только email» и «пишите на почту» (включая вежливые формулировки)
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
    # мессенджеры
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

# ЖЁСТКИЙ белый список лёгких flash-моделей (порядок = приоритет). Других моделей скрипт не использует.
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
MEDIAN_MAX_ABOVE_RATIO = 0.10   # при n >= 3 оценка рынка не выше медианы + 10%
MEDIAN_MAX_PRICE_RATIO = 0.72   # при n >= 3: цена лота выше 72% скорректированного рынка -> should_notify=False

# --- Радар редких / дешёвых лотов при малой статистике (n = 1..2) ---
LOW_STATS_RADAR_ENABLED = True
LOW_STATS_MIN_PRICE_CZK = 2000
LOW_STATS_MAX_PRICE_RATIO = 0.65      # цена лота <= 65% от медианы найденных 1-2 аналогов
LOW_STATS_MIN_DEAL_SCORE = 8
LOW_STATS_MIN_PROFIT_CZK = 1500
LOW_STATS_BROAD_SEARCH_ENABLED = True

# --- Живая статистика цен по модели (если в bazos_prices.json n < 3) ---
LIVE_STATS_ENABLED = True
LIVE_STATS_MIN_PRICE_CZK = 2000      # дешевле — скорее аксессуар, живой поиск не запускаем
LIVE_MAX_QUERIES_PER_RUN = 25        # потолок живых поисков за прогон (бережём лимит 300 с)
LIVE_SBAZAR_LIMIT = 20               # сколько объявлений брать со Sbazar API (phrase=...)
LIVE_CLUSTER_MIN_RATIO = 0.35        # цены ниже 35% медианы кластера — мусор/чехлы/скам
LIVE_CLUSTER_MAX_RATIO = 2.50        # цены выше 250% медианы кластера — выбросы/ошибки
MAX_GADGET_PRICE_CZK = 120000        # потолок адекватной цены б/у гаджета в выборке
# Подстроки в названии, для которых потолок не действует (например "rtx 6000"). Пусто — исключений нет.
HIGH_PRICE_EXCEPTIONS = []
LIVE_QUERIED = set()                 # модели, по которым живой поиск уже был в этом прогоне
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
    "iphone", "macbook", "ipad", "apple", "airpods", "watch", "huawei", "mac mini", "imac",
    "sony", "canon", "nikon", "fuji", "gopro", "insta360", "lumix", "objektiv",
    "fotoaparát", "fotoaparat", "kamera", "rtx", "gtx", "radeon", "geforce",
    "nvidia", "grafick", "herní", "gaming", "notebook", "laptop",
    "ray-ban", "rayban", "rokid", "galaxy tab", "meta", "quest", "oculus", "garmin", "projektor", "dyson",
    "rog ally", "legion go", "1000xm", "roborock", "dreame", "rx ",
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
    """Возвращает расстояние по трассе в км от Mladá Boleslav до city_raw или None.
    Результат (включая неудачи) кэшируется в таблице city_distances в SQLite."""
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
CONSOLE_ACCESSORY_RE = re.compile(
    r"\b(?:logitech|thrustmaster|fanatec|volant\w*|ped[aá]l\w*|[rř]adic[ií]|p[aá]ka)\b"
)
CONSOLE_COMPAT_RE = re.compile(
    r"\(\s*(?:ps\s?[1-5]|playstation(?:\s*[1-5])?|xbox(?:\s*(?:series\s*[xs]|one|360))?|switch|pc|wii)"
    r"\s*[,/+&]\s*(?:ps\s?[1-5]|playstation|xbox|switch|pc|wii)\b"
)
GPU_SYSTEM_RE = re.compile(
    r"\b(?:herní\s*pc|herni\s*pc|gaming\s*pc|sestav\w*|počítač\w*|pocitac\w*|ryzen|core\s*i[3579]|i[3579]|notebook\w*|laptop\w*"
    r"|desktop|legion\s*(?:[3579]|pro|slim|tower)|zephyrus|victus|helios|katana|nitro\s*(?:5|v)|omen\s*1[567])\b"
    r"|(?<!\bdo )(?<!\bpro )\bpc\b"
)
GPU_ACCESSORY_RE = re.compile(
    r"^\W*(?:(?:náhradní|nahradni|originální|originalni)\s+)?"
    r"(?:waterblock|vodní\s*blok|vodni\s*blok|chladič|chladic|ventilátor\w*|ventilator\w*|backplate|riser|držák|drzak)"
)

# --- Портативные консоли, наушники, роботы-пылесосы ---
EXTRA_CONSUMABLE_RE = re.compile(
    r"(?<!\w)(?:mop(?:y|ů|u|em)?|kartáč\w*|kartac\w*|filtr\w*|sáčk\w*|sack[yů]|váleč?c?\w*|valec\w*|"
    r"náušník\w*|nausnik\w*|polštářk\w*|polstark\w*|ochrann\w*|sklo|grip|skin|příslušenství|prislusenstvi|"
    r"sada\s+(?:dílů|dilu|náhrad\w*|nahrad\w*))(?!\w)"
)
_CONNECTOR_RE = re.compile(r"(?:\+|,|&|(?<!\w)(?:a|i|s|se|vč|vc|včetně|vcetne|plus))\W*(?:\w+(?:ými|ymi|ní|ni|ím|im|ou|ém|em|é)\s+)?$")
_EXTRA_HOST_RE = re.compile(r"roborock|dreame|rog|legion|sony|xm[3-6]|vysava|sluchát|sluchat|konzol")


def _is_consumable_lot(title_l):
    """True, если основной товар лота — расходник/аксессуар, а не само устройство."""
    m = EXTRA_CONSUMABLE_RE.search(title_l)
    if not m:
        return False
    before = title_l[:m.start()]
    return not (_EXTRA_HOST_RE.search(before) and _CONNECTOR_RE.search(before))


def _extra_device(t):
    """(device, model, mods) для новых категорий; None, если это не они. t — нормализованный заголовок."""
    m = re.search(r"\brog\s*(xbox\s*)?ally(\s*x)?\b", t)
    if m:
        model = "rog %sally%s" % ("xbox " if m.group(1) else "", " x" if m.group(2) else "")
        chip = re.search(r"\bz([12])(\s*extreme)?\b", t)
        mods = {"z%s%s" % (chip.group(1), " extreme" if chip.group(2) else "")} if chip else set()
        return "asus", model, mods
    m = re.search(r"\blegion\s*go(?:\s*(2|s))?\b", t)
    if m:
        chip = re.search(r"\bz([12])(\s*(?:extreme|go))?\b", t)
        mods = {("z%s%s" % (chip.group(1), chip.group(2) or "")).strip()} if chip else set()
        return "lenovo", ("legion go %s" % (m.group(1) or "")).strip(), mods
    m = re.search(r"\b(wh|wf)?\s*1000\s*x\s*m\s*([3-6])\b", t)
    if not m and "sony" in t:
        m = re.search(r"\b(wh|wf)?\s*xm([3-6])\b", t)
    if m:
        kind = m.group(1) or ("wf" if re.search(r"\bwf\b", t) else "wh")
        return "sony", "%s-1000xm%s" % (kind, m.group(2)), set()
    m = re.search(r"\b(roborock|dreame)\b", t)
    if m:
        brand = m.group(1)
        mm = re.search(
            r"\b(qrevo|q\s*revo|saros|dyad|flexi|[sqxlhdrvzfep]\s?\d{1,3}[a-z]?)\b"
            r"((?:\s*(?:maxv|max|pro|ultra|plus|slim|prime|master|curv\w*|edge|heat|complete|gen\s*\d|[srvc]\b(?!\s+\w+(?:em|ou|ím|í|ami|emi|ce|ech|u)\b)|\d{1,2}[a-z]?\b))*)",
            t[m.end():],
        )
        if not mm:
            return brand, None, set()
        head = re.sub(r"\s+", "", mm.group(1))
        model = re.sub(r"\s+", " ", ("%s %s" % (head, mm.group(2))).replace("qrevo", "qrevo ")).strip()
        return brand, model, set()
    return None

# --- Смарт-очки и AR/VR: Ray-Ban Meta, Rokid ---
RAY_BAN_RE = re.compile(r"(?<!\w)ray[\s\-]*ban", re.I)
# «bez kamery», «není Meta» и т.п. не считаются признаком смарт-очков
SMART_NEGATION_RE = re.compile(
    r"(?<!\w)(?:bez|není|neni|nejsou|nejedná se o|nejedna se o|ne)\s+(?:(?:to|model|verze|žádné|zadne|žádná|zadna)\s+)?(?:ray[\s\-]*ban\s+)?"
    r"(?:meta|ai|kamer\w*|audi[oa]\w*|smart\w*|chytr\w*)",
    re.I,
)
SMART_GLASSES_RE = re.compile(
    r"(?<!\w)(?:meta(?!\w)|ai(?!\w)|kamer\w*|camera|audio|smart\s*glass\w*|smart\s*br[ýy]l\w*|chytr\w+\s+br[ýy]l\w*)",
    re.I,
)
RAY_BAN_GEN2_RE = re.compile(
    r"\bgen(?:erace|eration|erácie)?\W{0,3}2\b|\b2\W{0,2}gen(?:erace|erace|eration|\b)|\bdruh\w+\s+generac",
    re.I,
)
SMART_ACCESSORY_RE = re.compile(
    r"^\W*(?:(?:náhradní|nahradni|originální|originalni)\s+)?"
    r"(?:adapt[ée]r\w*|redukce|hub|čočky|cocky|vložky|vlozky|skla|sklo|držák|drzak|nabíjecí|nabijeci)(?!\w)",
    re.I,
)
# Консоль/телефон ПЕРЕД словом Rokid (не «pro PS5») — это смешанный комплект, в статистику не берём
ROKID_MIXED_RE = re.compile(
    r"(?<!\bpro )(?<!\bk )(?<!\bna )\b(?:ps5|playstation|steam deck|nintendo|switch|iphone|macbook)\b.*\brokid\b"
)
SMART_DEVICES = ("rokid", "ray-ban")


def _is_smart_ray_ban(text):
    """True, если в тексте есть признаки смарт-очков (Meta / AI / камера / audio / smart glasses)."""
    return bool(SMART_GLASSES_RE.search(SMART_NEGATION_RE.sub(" ", text or "")))


def _smart_glasses(t, title, desc):
    """(device, model, mods) для Rokid / Ray-Ban; None, если это не они.
    model=None — бренд найден, но это не целевая позиция. t — нормализованный заголовок."""
    if re.search(r"\brokid\b", t):
        if SMART_ACCESSORY_RE.search(title) or ROKID_MIXED_RE.search(t):
            return "rokid", None, set()
        station = re.search(r"\bstation(?:\s*(2|pro(?!\s+(?:ps|playstation|steam|switch|nintendo|iphone|android|xbox|pc|mac|rokid))))?\b", t)
        station_name = ("station %s" % (station.group(1) or "")).strip() if station else None
        m = re.search(r"\bmax(?:\s*(2|pro(?!\s+(?:ps|playstation|steam|switch|nintendo|iphone|android|xbox|pc|mac|rokid))))?\b", t)
        if m:
            model = ("max %s" % (m.group(1) or "")).strip()
            # комплект очки + Station считаем отдельно от одних очков
            return "rokid", model, ({station_name} if station_name else set())
        if station_name:
            return "rokid", station_name, set()
        m = re.search(r"\b(air|ar\s*lite|ar\s*spatial)\b", t)
        if m:
            return "rokid", m.group(1), set()
        # AI-очки: порядок важен — «AI Glasses Style» это модель Style
        if re.search(r"\bstyle\b", t):
            return "rokid", "style", set()
        if re.search(r"\bai\s+(?:glasses|br[ýy]le)\b", t):
            return "rokid", "ai glasses", set()
        if re.search(r"\bglasses\b|\bchytr\w+\s+br[ýy]le\b", t):
            return "rokid", "glasses", set()
        return "rokid", None, set()

    if RAY_BAN_RE.search(title):
        text = "%s %s" % (title, desc or "")
        if SMART_ACCESSORY_RE.search(title) or not _is_smart_ray_ban(text):
            return "ray-ban", None, set()
        if re.search(r"\bdisplay\b", t):
            return "ray-ban", "meta display", set()
        # поколение: сначала по заголовку, затем по описанию
        is_gen2 = RAY_BAN_GEN2_RE.search(t) or RAY_BAN_GEN2_RE.search(desc or "") or re.search(r"\bmeta\s*2\b", t)
        return "ray-ban", ("meta gen 2" if is_gen2 else "meta"), set()
    return None


# --- Планшеты Samsung Galaxy Tab ---
GALAXY_TAB_RE = re.compile(
    r"\btab\s*([as])\s*(\d{1,2})(?!\d|[.,]\d)(?:\s*(fe)\b)?"
    r"(\+(?!\s*s[\s\-]?pen)|\s*(?:plus|ultra|lite)\b)?(?:\s*(fe)\b)?"
)
TAB_ACCESSORY_RE = re.compile(
    r"^\W*(?:kl[áa]vesnice|book\s*cover|keyboard|pero|stylus|s[\s\-]?pen|sklo|f[óo]lie)(?!\w)"
    r"|(?<!\w)(?:pro|na|k)\s+(?:samsung\s+)?(?:galaxy\s+)?tab(?!\w)"
)


def _galaxy_tab(title_l):
    """(matched, model) для Galaxy Tab. model=None — это аксессуар к планшету."""
    if "samsung" not in title_l and "galaxy" not in title_l:
        return False, None
    m = GALAXY_TAB_RE.search(title_l)
    if not m:
        return False, None
    if TAB_ACCESSORY_RE.search(title_l):
        return True, None
    model = "%s%s" % (m.group(1), m.group(2))
    suffix = (m.group(4) or "").strip()
    if suffix in ("+", "plus"):
        suffix = "+"
    if m.group(3) or m.group(5):
        model += " fe"
    if suffix:
        model += suffix if suffix == "+" else " " + suffix
    return True, model


DEVICE_PATTERNS = [
    (r"\brx\s?[5-9]\d{3}\b", "radeon"),
    (r"\biphone\s*(se)?\b", "iphone"),
    (r"\bapple\s*1[0-9]\s*(?:pro|max|plus|mini)\b", "iphone"),
    (r"\bipad\s*(pro|air|mini)?\b", "ipad"),
    (r"\bmacbook\s*(pro|air)?\b", "macbook"),
    (r"\bmac\s*mini\b", "mac mini"),
    (r"\bimac\b", "imac"),
    (r"\bairpods\s*(pro|max)?\b", "airpods"),
    (r"\bgalaxy\s*watch\b", "galaxy watch"),
    (r"\bhuawei\s*(?:watch|d\s*[23])\b|\bwatch\s*d[23]?\b", "huawei watch"),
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
    (r"\bgalaxy\s*(?:z\s*)?(?:fold|flip|[sam]\s*\d)|\bs\s?\d{2}\s*(?:ultra|plus|fe)\b", "samsung"),
]

MOD_WORDS = {
    "pro", "max", "plus", "mini", "ultra", "slim", "digital", "oled", "lcd", "se", "air", "lite",
    "gt", "ti", "super", "xt", "xtx", "gre", "xr", "xs", "solar", "sapphire", "amoled",
}

STORAGE_RE = re.compile(r"\b(\d{2,4})\s*(gb|g|tb|t)\b", re.I)
RAM_SSD_PAIR_RE = re.compile(r"\b(\d{1,2})\s*/\s*(128|256|512|1000|1024|2000|2048)\b")
APPLE_CHIP_RE = re.compile(r"\b(m[1-5])(?:\s*(pro|max|ultra))?\b", re.I)
STORAGE_NUMBERS = {"64", "128", "256", "512", "1000", "1024", "2000", "2048"}


def _detect_drone_kit(text):
    """Определяет комплектацию дрона DJI по заголовку/описанию: 'drone_only', 'combo' или None."""
    if not text:
        return None
    if DRONE_ONLY_RE.search(text):
        return "drone_only"
    if DRONE_COMBO_RE.search(text):
        return "combo"
    return None


def extract_model_signature(title, desc=""):
    if not title:
        return None
    full_for_kit = "%s %s" % (title, desc or "")
    t = title.lower()
    # годы гарантии не должны становиться годом модели
    t = re.sub(r"(?:záruk\w*|zaruk\w*|(?<!\w)do)\s*(?:do\s*)?(?:\d{1,2}\s*[./-]\s*){0,2}20[2-9]\d\b", " ", t)
    def _strip_price(m):
        if not m.group(2) and m.group(1)[-3:] in ("128", "256", "512"):
            return m.group(0)
        return " "
    t = re.sub(r"\b(\d{1,3}(?:[\s\u00a0.]\d{3})+)\s*(kč|kc|czk)?\b", _strip_price, t, flags=re.I)
    t = re.sub(r"\b\d{1,2}\s*/\s*2[0-9]\b", " ", t)
    ram_ssd = RAM_SSD_PAIR_RE.search(t)
    t = RAM_SSD_PAIR_RE.sub(lambda m: " %sgb " % m.group(2), t)

    t = re.sub(r"[^\w\s]+", " ", t, flags=re.UNICODE)
    t = re.sub(r"\b(\d{1,2})pm\b", r"\1 pro max", t)
    t = re.sub(r"\b(\d{1,2})(pro|max|plus|mini|ultra|air|s)\b", r"\1 \2", t)

    t = re.sub(r"\b((?:rtx|gtx|rx)\s*\d{3,4})\s*(ti|super|xtx|xt|gre)\b", r"\1 \2", t)

    glasses = _smart_glasses(t, title, desc)
    if glasses:
        device, model, mods = glasses
        if not model:
            return None
        return {"device": device, "model": model, "mods": frozenset(mods), "storage": None, "kit": None}

    is_tab, tab_model = _galaxy_tab(title.lower())
    if is_tab:
        if not tab_model:
            return None
        gbs = [int(n) for n, u in STORAGE_RE.findall(t) if u.startswith("g")]
        storage = ("%sgb" % max(gbs)) if gbs else None
        return {"device": "samsung tab", "model": tab_model, "mods": frozenset(), "storage": storage, "kit": None}

    extra = _extra_device(t)
    if extra:
        device, model, mods = extra
        if not model or _is_consumable_lot(title.lower()):
            return None
        sizes = [(int(n) * (1024 if u.startswith("t") else 1), "%s%s" % (n, "tb" if u.startswith("t") else "gb"))
                 for n, u in STORAGE_RE.findall(t)]
        storage = max(sizes)[1] if (sizes and device in ("asus", "lenovo")) else None
        return {"device": device, "model": model, "mods": frozenset(mods), "storage": storage, "kit": None}

    device = None
    for pat, name in DEVICE_PATTERNS:
        if re.search(pat, t):
            device = name
            break
    if not device:
        return None

    if device in ("playstation", "xbox", "nintendo switch"):
        if CONSOLE_ACCESSORY_RE.search(t) or CONSOLE_COMPAT_RE.search(title.lower()):
            return None
    if device in ("rtx", "gtx", "radeon") and (GPU_SYSTEM_RE.search(t) or GPU_ACCESSORY_RE.search(title.lower())):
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

    if device == "playstation" and re.search(r"\b(?:ps|playstation)\s*plus\b", t):
        mods.discard("plus")  # подписка PS Plus, а не модификация консоли

    if device in ("rtx", "gtx", "radeon"):
        mods.discard("sapphire")  # бренд видеокарты, а не модификация (в отличие от Garmin)

    if device in ("macbook", "ipad", "mac mini", "imac"):
        cm = APPLE_CHIP_RE.search(t)
        if cm:
            chip = cm.group(1).lower()
            if cm.group(2):
                chip = "%s %s" % (chip, cm.group(2).lower())
            mods.add(chip)

    model = None
    kit = None
    if device == "macbook":
        cm = APPLE_CHIP_RE.search(t)
        if cm:
            model = cm.group(1).lower()
            if cm.group(2):
                model = "%s %s" % (model, cm.group(2).lower())
        else:
            years = [y for y in re.findall(r"\b(201[5-9]|202[0-9])\b", t) if int(y) <= datetime.now().year]
            if years:
                model = years[0]
    elif device == "iphone":
        if re.search(r"\biphone\s*duo\b", t):
            model = "duo"
        else:
            m_ip = re.search(
                r"\biphone\s*(?:pro\s*max|pro|plus|mini|air|max)?\s*(1[0-9]|[4-8]|se|xr|xs|x)\b",
                t,
            )
            if m_ip:
                model = m_ip.group(1)
            else:
                for i, w in enumerate(words):
                    if w == "iphone":
                        for j in range(i + 1, min(i + 5, len(words))):
                            tok = words[j]
                            if tok in ("pro", "max", "plus", "mini", "air"):
                                continue
                            if tok in ("se", "xr", "xs", "x"):
                                model = tok
                                break
                            if re.fullmatch(r"\d{1,2}", tok) and tok not in STORAGE_NUMBERS:
                                nxt = words[j + 1] if j + 1 < len(words) else ""
                                if nxt not in ("gb", "tb", "g", "t"):
                                    model = tok
                                    break
                        break
        if not model:
            m_ap = re.search(r"\bapple\s*(1[0-9])\s*(?:pro|max|plus|mini)\b", t)
            if m_ap:
                model = m_ap.group(1)
    elif device in ("ipad", "apple watch", "galaxy watch", "imac"):
        for i, w in enumerate(words):
            if w in (device.split()[0], "watch", "iwatch"):
                for j in range(i + 1, min(i + 4, len(words))):
                    if re.fullmatch(r"\d{1,4}", words[j]):
                        nxt = words[j + 1] if j + 1 < len(words) else ""
                        if nxt in ("gb", "tb", "g", "t") or words[j] in STORAGE_NUMBERS:
                            continue
                        model = words[j]
                        break
                break
        if not model and device == "apple watch":
            if "ultra" in mods:
                model = "ultra"
            elif "se" in mods:
                model = "se"
        if not model and device == "ipad":
            years = [y for y in re.findall(r"\b(20[12]\d)\b", t) if int(y) <= datetime.now().year]
            m_a = re.search(r"\b(a1\d)\b", t)
            if years:
                model = years[0]
            elif m_a:
                model = m_a.group(1)
    elif device == "huawei watch":
        m_hw = re.search(r"\b(?:watch|huawei)\s*(d\s*[23]?|gt\s*\d|ultimate|fit\s*\d|\d)(?:\s+(pro))?\b", t)
        if m_hw:
            raw_m = re.sub(r"\s+", "", m_hw.group(1)).lower()
            if raw_m.startswith("gt"):
                model = "gt " + raw_m[2:]
            elif raw_m.startswith("fit"):
                model = "fit " + raw_m[3:]
            else:
                model = raw_m
            model = model.strip()
            if m_hw.group(2):
                mods.add("pro")
    elif device == "steam deck":
        if "oled" in mods:
            model = "oled"
        elif "lcd" in mods or storage in ("64gb", "256gb", "512gb"):
            model = "lcd"
    elif device == "airpods":
        m2 = re.search(r"\bairpods\s*(?:pro|max)?\s*([1-5])\b", t)
        if m2:
            model = m2.group(1)
        elif "max" in mods:
            model = "max"
        elif "pro" in mods:
            model = "pro"
    elif device == "nintendo switch":
        m2 = re.search(r"\bswitch\s*(2|oled|lite)\b", t)
        if m2:
            model = m2.group(1)
        elif "oled" in mods:
            model = "oled"
        elif "lite" in mods:
            model = "lite"
        elif ("nintendo" in t
              and not re.search(r"\b(hry|hra|hru|her|game|games|joy\s*con|dock|sluchátka|sluchatka|pelta)\b", t)):
            model = "1"
    elif device == "gopro":
        m2 = re.search(r"\b(?:hero\s*)?(\d{1,2}|max)\b", t)
        if m2:
            model = m2.group(1)
    elif device == "playstation":
        m2 = re.search(r"(?<!\bpro\s)(?<!\bna\s)\b(?:playstation|ps)\s*([5432])\b", t)
        if m2:
            model = m2.group(1)
    elif device == "xbox":
        m2 = re.search(r"\bseries\s*([xs])\b", t)
        if m2:
            model = "series %s" % m2.group(1)
        elif re.search(r"\bone\s*([xs])\b", t):
            m3 = re.search(r"\bone\s*([xs])\b", t)
            model = "one %s" % m3.group(1)
        elif re.search(r"\bone\b", t):
            model = "one"
    elif device == "dji":
        m2 = re.search(r"\b(mini|avata|mavic|air|flip|neo|osmo|pocket|action)\s*(\d{1,3})?\b", t)
        if m2:
            model = ("%s %s" % (m2.group(1), m2.group(2) or "")).strip()
        else:
            m3 = re.search(r"\b(\d)\b", t)
            if m3:
                model = m3.group(1)
        if model and any(model.startswith(k) for k in ("mini", "avata", "mavic", "air", "flip", "neo")):
            kit = _detect_drone_kit(full_for_kit)
            if kit:
                mods.add(kit)
    elif device in ("meta quest", "oculus"):
        m2 = re.search(r"\bquest\s*(\d+)(?:\s*s\b)?", t)
        if m2:
            device = "meta quest"
            is_s = bool(re.search(r"\bquest\s*" + re.escape(m2.group(1)) + r"\s*s\b", t))
            model = m2.group(1) + ("s" if is_s else "")
            mods.discard("s")
    elif device == "garmin":
        m2 = re.search(
            r"\b(fenix|epix|forerunner|venu|instinct|tactix|approach|vivoactive|marq|quatix)"
            r"(?:\s+(?:pro|solar|sapphire|amoled|music|sq|gen))*\s*(\d{1,3}[xs]?)?\b",
            t,
        )
        if m2:
            series = m2.group(1)
            num = m2.group(2) or ""
            if num in ("42", "47", "51", "41", "45", "46", "50") and not re.search(
                r"\b" + re.escape(series) + r"\s+" + re.escape(num) + r"\b", t
            ):
                num = ""
            model = ("%s %s" % (series, num)).strip()
    elif device == "insta360":
        m2 = re.search(r"\b(x[2-9]|ace\s*(?:pro\s*)?\d|go\s*\d(?:s)?|one\s*(?:rs|r|x\d?)|luna)\b", t)
        if m2:
            model = re.sub(r"\s+", " ", m2.group(1)).strip()
    elif device in ("rtx", "gtx", "radeon"):
        m2 = re.search(r"\b(?:rtx|gtx|radeon(?:\s*rx)?|rx)\s*(\d{3,4})\b", t)
        if m2:
            model = m2.group(1)
    elif device == "samsung":
        if re.search(r"\b(tab|tablet|book|buds|watch|ring)\b", t):
            return None
        m2 = re.search(r"\b(?:z\s*)?(fold|flip)\s*(\d{1,2})\b", t)
        if m2:
            model = "z %s %s" % (m2.group(1), m2.group(2))
        else:
            m2 = (re.search(r"\bgalaxy\s*([sam])\s*(\d{1,2})\b", t)
                  or re.search(r"\b(s)\s?(\d{2})\b", t))
            if m2:
                model = "%s%s" % (m2.group(1), m2.group(2))
        if re.search(r"\bfe\b", t):
            mods.add("fe")
        if re.search(r"\bs\s?\d{2}\s*\+", title.lower()):
            mods.add("plus")
    elif device == "dyson":
        m2 = re.search(r"\bv\s*(\d{1,2})\b", t)
        if m2:
            model = "v%s" % m2.group(1)
        elif "airwrap" in t:
            model = "airwrap"
        elif "supersonic" in t:
            model = "supersonic"
        elif "airstrait" in t:
            model = "airstrait"
    else:
        if numbers:
            model = str(numbers[0][1])

    if not model:
        return None

    return {
        "device": device,
        "model": model,
        "mods": frozenset(mods),
        "storage": storage,
        "kit": kit,
    }


def signature_key(sig):
    if not sig:
        return ""
    mods = ",".join(sorted(sig["mods"]))
    return "%s|%s|%s" % (sig["device"], sig["model"], mods)


# ---------------------- СТАТИСТИКА ЦЕН BAZOŠ ----------------------
def _sanitize_loaded_prices(data):
    if not isinstance(data, dict):
        return {}, 0
    removed = 0
    for k in list(data.keys()):
        parts = k.split("|")
        if len(parts) < 3:
            continue
        dev, mod, mods = parts[0], parts[1], parts[2]
        if dev == "ray-ban" and not mod.startswith("meta"):
            # старые ключи по первому числу в названии: обычные очки вперемешку со смарт
            data.pop(k, None)
            removed += 1
        elif dev == "insta360" and re.fullmatch(r"\d+", mod):
            data.pop(k, None)
            removed += 1
        elif dev == "macbook" and not (re.search(r"\bm[1-5]\b", mod) or re.fullmatch(r"20\d{2}", mod)):
            data.pop(k, None)
            removed += 1
    return data, removed


def load_prices():
    try:
        with open(PRICES_PATH, "r", encoding="utf-8") as f:
            data = json.load(f)
        if not isinstance(data, dict):
            return {}
        data, removed = _sanitize_loaded_prices(data)
        if removed:
            log("🧹 Очищено устаревших смешанных ключей статистики: %d" % removed)
            save_prices(data)
        return data
    except FileNotFoundError:
        return {}
    except Exception as e:
        log("⚠ не удалось прочитать %s: %s" % (PRICES_PATH, e))
        return {}


def save_prices(data):
    if DRY_RUN:
        return
    try:
        tmp = PRICES_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, separators=(",", ":"))
        os.replace(tmp, PRICES_PATH)
    except Exception as e:
        log("⚠ не удалось сохранить %s: %s" % (PRICES_PATH, e))


def remember_bazos_price(ad, data, desc=""):
    if ad.get("source") not in ("bazos", "sbazar"):
        return
    price = ad.get("price")
    if not isinstance(price, int) or price < MIN_PRICE_CZK or _over_price_cap(ad.get("title"), price):
        return
    title_l = (ad.get("title") or "").lower()
    for w in HARD_STOP_WORDS + TITLE_ONLY_STOP_WORDS:
        if w in title_l:
            return
    sig = extract_model_signature(ad.get("title") or "", desc or ad.get("snippet") or "")
    if not sig:
        return
    key = signature_key(sig)
    if sig["device"] == "ray-ban" and ad.get("id"):
        # поколение могло открыться только в полном описании — убираем лот из другой корзины
        for k, b in data.items():
            if k != key and k.startswith("ray-ban|") and isinstance(b, dict):
                b["prices"] = [e for e in b.get("prices", []) if e.get("id") != str(ad["id"])]
    bucket = data.setdefault(key, {"prices": []})
    if not isinstance(bucket, dict):
        bucket = {"prices": []}
        data[key] = bucket
    plist = bucket.setdefault("prices", [])
    ad_id = str(ad.get("id") or "")
    if not ad_id:
        return
    for e in plist:
        if e.get("id") == ad_id:
            return
    plist.append({"id": ad_id, "price": int(price), "ts": int(time.time())})
    if len(plist) > PRICES_MAX_PER_KEY:
        plist.sort(key=lambda e: e.get("ts", 0))
        del plist[:len(plist) - PRICES_MAX_PER_KEY]
    if len(data) > PRICES_MAX_KEYS:
        def last_ts(item):
            b = item[1]
            ps = b.get("prices") if isinstance(b, dict) else None
            if not ps:
                return 0
            return max((p.get("ts", 0) for p in ps), default=0)
        ordered = sorted(data.items(), key=last_ts)
        for k, _ in ordered[:len(data) - PRICES_MAX_KEYS]:
            data.pop(k, None)


def _build_stats_from_prices(prices, key, sig, approximate=False):
    raw_clean = sorted(
        int(p) for p in (prices or [])
        if isinstance(p, int) and MIN_PRICE_CZK <= p <= MAX_GADGET_PRICE_CZK
    )
    if not raw_clean:
        return None
    med0 = statistics.median(raw_clean)
    clean_prices = [
        p for p in raw_clean
        if med0 * LIVE_CLUSTER_MIN_RATIO <= p <= med0 * LIVE_CLUSTER_MAX_RATIO
    ] or raw_clean
    med_val = int(statistics.median(clean_prices))
    if len(clean_prices) >= 6:
        ref_price = med_val
    elif len(clean_prices) >= 4:
        low_cand = clean_prices[int((len(clean_prices) - 1) * 0.35)]
        # Не опускаем ориентир ниже 75% медианы на малых выборках, чтобы цена лота не сравнивалась с единичным минимумом
        ref_price = max(low_cand, int(med_val * 0.75))
    else:
        ref_price = med_val
    return {
        "n": len(clean_prices),
        "median": ref_price,
        "raw_median": int(statistics.median(clean_prices)),
        "min": clean_prices[0],
        "max": clean_prices[-1],
        "p25": clean_prices[int(len(clean_prices) * 0.25)],
        "p75": clean_prices[int(len(clean_prices) * 0.75)],
        "key": key,
        "sig": sig,
        "approximate": bool(approximate),
        "reliable": len(clean_prices) >= PRICES_STATS_MIN_SAMPLES and not approximate,
    }


def lookup_price_stats(title, data, allow_partial=False, desc=""):
    if not isinstance(data, dict) or not data:
        return None, None, []
    sig = extract_model_signature(title, desc)
    if not sig:
        return None, None, []
    key = signature_key(sig)
    bucket = data.get(key)
    if not isinstance(bucket, dict):
        return None, key, []
    plist = bucket.get("prices") or []
    prices = sorted(int(e["price"]) for e in plist
                    if isinstance(e, dict) and isinstance(e.get("price"), int) and e["price"] >= MIN_PRICE_CZK)
    if len(prices) < PRICES_STATS_MIN_SAMPLES:
        if allow_partial and prices:
            return _build_stats_from_prices(prices, key, sig, approximate=True), key, prices
        return None, key, prices
    return _build_stats_from_prices(prices, key, sig, approximate=False), key, prices


_QUERY_SKIP_MODS = {"amoled", "sapphire", "solar", "drone_only"}


def _model_query(sig, broad=False):
    """Поисковый запрос по сигнатуре модели: точный или запасной широкий без памяти/лишних слов."""
    base = "%s %s" % (sig["device"], sig["model"])
    if sig["device"] == "dji" and sig.get("kit") == "combo":
        if broad:
            return re.sub(r"\s+", " ", base + " combo").strip()
    if broad:
        return re.sub(r"\s+", " ", base).strip()
    seen = set(base.lower().split()) | _QUERY_SKIP_MODS
    parts = [base]
    for m in sorted(sig["mods"]):
        if m == "combo":
            parts.append("combo")
            seen.add("combo")
            continue
        tokens = [tok for tok in m.lower().split() if tok not in seen]
        if tokens:
            seen.update(tokens)
            parts.append(" ".join(tokens))
    if sig.get("storage"):
        st = re.sub(r"[a-z]+$", "", sig["storage"])
        if st and st not in seen:
            parts.append(st)
    return re.sub(r"\s+", " ", " ".join(parts)).strip()


def _live_sbazar(query):
    """Поиск на Sbazar JSON API: phrase=<модель>, limit=20. Ошибки -> пустой список."""
    if not SBAZAR_ENABLED or SBAZAR_ERR[0] >= SBAZAR_MAX_CONSECUTIVE_ERRORS:
        return []
    check_time_budget("live_sbazar")
    time.sleep(random.uniform(*SBAZAR_DELAY))
    try:
        r = session.get(SBAZAR_API_URL, params={"phrase": query, "limit": LIVE_SBAZAR_LIMIT},
                        timeout=REQUEST_TIMEOUT,
                        headers={"Accept": "application/json", "Referer": SBAZAR_BASE,
                                 "User-Agent": HEADERS["User-Agent"]})
        if r.status_code != 200:
            log("  🌐 Sbazar live: HTTP %s" % r.status_code)
            return []
        items = _sbazar_extract_items(r.json())
    except TimeBudgetExceeded:
        raise
    except Exception as e:
        log("  🌐 Sbazar live: %s" % type(e).__name__)
        return []
    ads = []
    for it in items or []:
        ad = _sbazar_item_to_ad(it)
        if ad:
            ads.append(ad)
    return ads


def _live_bazos(query):
    """Поиск на Bazoš: hledat=<модель>. Ошибки -> пустой список."""
    try:
        r = fetch(BAZOS_SEARCH_URL.format(query=quote_plus(query)))
        if r.status_code != 200:
            log("  🌐 Bazoš live: HTTP %s" % r.status_code)
            return []
        ads, total, _tops = parse_category(r.text, "https://www.bazos.cz/")
        return ads[:LIVE_SBAZAR_LIMIT]
    except (TimeBudgetExceeded, KeyboardInterrupt):
        raise
    except RateLimited:
        log("  🌐 Bazoš live: HTTP 429")
        return []
    except Exception as e:
        log("  🌐 Bazoš live: %s" % type(e).__name__)
        return []


def _collect_live_prices(model_query, prices_data=None, target_key=None):
    ads = _live_sbazar(model_query) + _live_bazos(model_query)
    groups = {}
    have = set()
    for a in ads:
        if a["id"] in have:
            continue
        have.add(a["id"])
        ok, _reason = hard_prefilter({"title": a["title"], "snippet": a.get("snippet", ""), "price": a["price"]})
        if not ok:
            continue
        sig = extract_model_signature(a["title"], a.get("snippet", ""))
        groups.setdefault(signature_key(sig) if sig else "", []).append(a)

    result = []
    for key, items in groups.items():
        sane_items = [a for a in items if a["price"] <= MAX_GADGET_PRICE_CZK]
        if not sane_items:
            continue
        med = statistics.median(a["price"] for a in sane_items)
        keep = [
            a for a in sane_items
            if med * LIVE_CLUSTER_MIN_RATIO <= a["price"] <= med * LIVE_CLUSTER_MAX_RATIO
        ]
        if prices_data is not None and key:
            for a in keep:
                remember_bazos_price(a, prices_data)
        if target_key is None or key == target_key:
            result += [a["price"] for a in keep]
    return sorted(result)


def fetch_live_market_prices(model_query, prices_data=None, target_key=None):
    """Быстрый живой поиск цен по модели на Sbazar (JSON API, phrase=..., limit=20) и Bazoš (hledat=...)."""
    return _collect_live_prices(model_query, prices_data=prices_data, target_key=target_key)


def get_market_stats(ad, prices_data, desc=""):
    """Статистика Bazoš/Sbazar по модели лота: сначала локальная база, при n < 3 — живой поиск.
    При n = 1..2 в режиме радара возвращает приближённую статистику (approximate=True, reliable=False)."""
    if not isinstance(prices_data, dict):
        return None
    if _over_price_cap(ad.get("title"), ad.get("price")):
        return None
    full_desc = desc or ad.get("snippet") or ""
    stats, key, prices = lookup_price_stats(ad["title"], prices_data, allow_partial=False, desc=full_desc)
    if stats:
        log("  📈 Bazoš/Sbazar: %s (%d лотов, медиана %d Kč)" % (key, stats["n"], stats["median"]))
        return stats

    if not LIVE_STATS_ENABLED or ad.get("price", 0) < LIVE_STATS_MIN_PRICE_CZK:
        partial_stats, _, _ = lookup_price_stats(ad["title"], prices_data, allow_partial=True, desc=full_desc)
        return partial_stats if (LOW_STATS_RADAR_ENABLED and partial_stats) else None

    sig = extract_model_signature(ad["title"], full_desc)
    if not sig:
        return None
    key = signature_key(sig)
    query = _model_query(sig, broad=False)
    broad_query = _model_query(sig, broad=True)

    run_tag = "exact:%s" % key
    if run_tag not in LIVE_QUERIED and LIVE_QUERY_COUNT[0] < LIVE_MAX_QUERIES_PER_RUN:
        LIVE_QUERIED.add(run_tag)
        LIVE_QUERY_COUNT[0] += 1
        log("  🌐 n < 3 — живой поиск цен: «%s»" % query)
        try:
            prices = _collect_live_prices(query, prices_data, target_key=key)
        except TimeBudgetExceeded:
            raise
        except Exception as e:
            log("  🌐 живой поиск не удался: %s" % type(e).__name__)
            prices = []
        save_prices(prices_data)
        stats, _, prices = lookup_price_stats(ad["title"], prices_data, allow_partial=False, desc=full_desc)
        if stats:
            log("  🌐 live-статистика: %d цен, медиана %d Kč" % (stats["n"], stats["median"]))
            return stats

    ambiguous_broad = (
        sig["device"] in ("ipad", "iphone", "macbook")
        and (not sig.get("model") or re.fullmatch(r"20\d{2}|\d{1,2}", str(sig.get("model"))))
    )
    # Для дронов широкий поиск без указания комплектации запрещён, чтобы тушки не мешались с combo
    if sig["device"] == "dji" and sig.get("kit") != "combo":
        ambiguous_broad = True
    # Очки: широкая выборка смешала бы поколения (Meta / Gen 2) и комплекты Rokid
    if sig["device"] in SMART_DEVICES or sig["device"] == "samsung tab":
        ambiguous_broad = True

    if (LOW_STATS_RADAR_ENABLED and LOW_STATS_BROAD_SEARCH_ENABLED
            and not ambiguous_broad and broad_query and broad_query != query):
        broad_tag = "broad:%s:%s:%s" % (sig["device"], sig["model"], sig.get("kit") or "")
        if broad_tag not in LIVE_QUERIED and LIVE_QUERY_COUNT[0] < LIVE_MAX_QUERIES_PER_RUN:
            LIVE_QUERIED.add(broad_tag)
            LIVE_QUERY_COUNT[0] += 1
            log("  🌐 мало совпадений — запасной поиск по ядру: «%s»" % broad_query)
            try:
                broad_prices = _collect_live_prices(broad_query, prices_data, target_key=None)
            except TimeBudgetExceeded:
                raise
            except Exception as e:
                log("  🌐 запасной поиск не удался: %s" % type(e).__name__)
                broad_prices = []
            save_prices(prices_data)
            stats, _, prices = lookup_price_stats(ad["title"], prices_data, allow_partial=False, desc=full_desc)
            if stats:
                log("  🌐 live-статистика: %d цен, медиана %d Kč" % (stats["n"], stats["median"]))
                return stats
            if broad_prices:
                combined = sorted(set(prices + broad_prices)) if prices else broad_prices
                if len(combined) >= PRICES_STATS_MIN_SAMPLES:
                    p_stats = _build_stats_from_prices(combined, key, sig, approximate=True)
                    log("  🌐 радарная выборка по ядру: %d цен, ориентир ~%d Kč" % (
                        p_stats["n"], p_stats["median"]))
                    return p_stats

    partial_stats, _, _ = lookup_price_stats(ad["title"], prices_data, allow_partial=True, desc=full_desc)
    if partial_stats and LOW_STATS_RADAR_ENABLED:
        log("  🌐 живой поиск дал %d подходящих цен — передаю в радар (n < %d)" % (
            partial_stats["n"], PRICES_STATS_MIN_SAMPLES))
        return partial_stats

    log("  🌐 живой поиск дал %d подходящих цен (нужно >= %d)" % (len(prices), PRICES_STATS_MIN_SAMPLES))
    return None


def format_stats_for_prompt(stats):
    if not stats:
        return "нет точного совпадения по модели на Bazoš/Sbazar (n < 3)"
    sig = stats["sig"]
    mods = ", ".join(sorted(sig["mods"])) or "без модификаций"
    n_note = "n=%d < 3, радар редких/дешёвых лотов" % stats["n"] if stats["n"] < PRICES_STATS_MIN_SAMPLES else "n=%d, выборка по ядру модели" % stats["n"]
    prefix = (
        "ПРИБЛИЗИТЕЛЬНАЯ СТАТИСТИКА (%s): %s %s (%s, память: %s). "
        "ОРИЕНТИР — %d Kč (диапазон %d–%d Kč). Учитывай, что выборка широкая: проверяй модификацию и состояние внимательно."
    ) % (n_note, sig["device"].upper(), sig["model"], mods, sig["storage"] or "не указана",
         stats["median"], stats["min"], stats["max"])
    if stats.get("approximate"):
        return prefix
    return (
        "Точное совпадение модели: %s %s (%s, память: %s). "
        "ОРИЕНТИР — МЕДИАНА по этой модели: %d Kč (%d лотов на Bazoš/Sbazar, цены продавцов). "
        "Справочно: 25–75 перцентиль %d–%d Kč. Крайние значения (минимум %d Kč, максимум %d Kč) "
        "НЕ ориентир: минимум часто — дефектные или приманки, максимум — завышенные хотелки."
    ) % (sig["device"].upper(), sig["model"], mods, sig["storage"] or "не указана",
         stats["median"], stats["n"], stats["p25"], stats["p75"], stats["min"], stats["max"])


# ----------------------------- СЕТЬ -------------------------------
def fetch(url, delay=None, referer=None, accept=None):
    check_time_budget("fetch")
    if delay:
        time.sleep(random.uniform(*delay))
    else:
        pause_short()
    headers = {}
    if referer:
        headers["Referer"] = referer
    if accept:
        headers["Accept"] = accept
    try:
        r = session.get(url, timeout=REQUEST_TIMEOUT, headers=headers or None)
    except requests.exceptions.Timeout:
        log("  ⏱ таймаут запроса: %s" % url[:80])
        raise
    if r.status_code == 429:
        raise RateLimited(url)
    if r.encoding is None or r.encoding.lower() == "iso-8859-1":
        r.encoding = "utf-8"
    return r


class HtmlPage(object):
    def __init__(self, text, status_code=200):
        self.text = text
        self.status_code = status_code


CF_MARKERS = ("Just a moment", "Enable JavaScript")


def fetch_aukro_html(url, sb=None):
    check_time_budget("fetch_aukro")
    if sb is None:
        return fetch(url, referer="https://aukro.cz/")
    time.sleep(random.uniform(0.3, 0.8))
    try:
        sb.uc_open_with_reconnect(url, reconnect_time=3)
        html = sb.get_page_source()
    except Exception as e:
        log("  ⏱ таймаут/ошибка Aukro: %s" % type(e).__name__)
        return HtmlPage("", 408)
    if any(m in html for m in CF_MARKERS):
        sb.sleep(2)
        html = sb.get_page_source()
    if any(m in html for m in CF_MARKERS) and 'id="ng-state"' not in html and 'id="jsonld-LISTING"' not in html:
        return HtmlPage(html, 403)
    return HtmlPage(html, 200)


def page_text_preview(html, n=300):
    try:
        text = BeautifulSoup(html, "html.parser").get_text(" ", strip=True)
    except Exception:
        text = html
    return re.sub(r"\s+", " ", text)[:n]


def parse_price(text):
    if not text:
        return None
    m = PRICE_RE.search(text)
    if m:
        return int(re.sub(r"[^\d]", "", m.group(1)))
    return None


# ------------------------------ BAZOŠ -----------------------------
def parse_category(html, base_url):
    soup = BeautifulSoup(html, "html.parser")
    ads = []
    total = 0
    tops = 0
    for card in soup.select("div.inzeraty"):
        link = card.select_one("h2.nadpis a")
        if link is None or not link.get("href"):
            continue
        m = AD_HREF_RE.search(link["href"])
        if not m:
            continue
        total += 1

        is_top = card.select_one("span.ztop") is not None
        if is_top:
            tops += 1

        price_el = card.select_one("div.inzeratycena")
        price = parse_price(price_el.get_text(" ", strip=True)) if price_el else None
        if price is None:
            continue
        if price < MIN_PRICE_CZK:
            continue

        desc_el = card.select_one("div.popis")
        loc_el = card.select_one("div.inzeratylok")
        ads.append({
            "id": m.group(1),
            "url": urljoin(base_url, link["href"]),
            "title": link.get_text(" ", strip=True),
            "price": price,
            "city": loc_el.get_text(" ", strip=True) if loc_el else "",
            "snippet": desc_el.get_text(" ", strip=True)[:400] if desc_el else "",
            "top": is_top,
            "source": "bazos",
        })
    return ads, total, tops


def parse_detail(html):
    soup = BeautifulSoup(html, "html.parser")
    desc_el = soup.select_one("div.popisdetail") or soup.select_one("div.popis")
    description = desc_el.get_text(" ", strip=True) if desc_el else ""
    photo = None
    og = soup.find("meta", attrs={"property": "og:image"})
    if og and og.get("content"):
        photo = og["content"]
    if not photo:
        img = soup.select_one("img.carousel-cell-image") or soup.select_one("img.obrazek")
        if img:
            photo = img.get("data-flickity-lazyload") or img.get("src")
    return description[:3000], photo


# ------------------------------ AUKRO -----------------------------
AUKRO_PATH_RE = re.compile(r"^/[a-z0-9-]+-(\d{8,12})$", re.I)
KUPTE_PRICE_KEYS = ("buyNowPrice", "price", "currentPrice", "priceWithVat", "startingPrice", "priceCzk")
AUCTION_PRICE_KEYS = ("currentPrice", "bidPrice", "actualPrice", "currentBidPrice", "highestBid", "price",
                      "startingPrice", "priceCzk")
BAD_PRICE_PARTS = ("ship", "deliver", "postage", "commission", "fee")
TITLE_KEYS = ("itemName", "title", "name", "offerName", "headline")
END_KEYS = ("endingDate", "endDate", "auctionEnd", "endingTime", "endTime", "validTo", "endsAt", "timeEnd")
IMAGE_KEYS = ("titleImage", "mainImage", "image", "imageUrl", "thumbnailUrl", "thumbnail", "photo",
              "previewImage", "images", "photos", "gallery")
LOC_KEYS = ("location", "city", "sellerCity", "sellerLocation", "town", "region")
SHIP_KEYS = ("shippingPrice", "deliveryPrice", "postageFrom", "shippingFrom")

UNIT_STRICT = r"(?:den|dn[ýyíů]?|hod(?:in[ay]?)?|min(?:ut[ay]?)?|sek(?:und[ay]?)?)\.?"
UNIT_ANY = r"(?:den|dn[ýyíů]?|hod(?:in[ay]?)?|min(?:ut[ay]?)?|sek(?:und[ay]?)?|d|h|m|s)\.?"
TIME_LEFT_RE = re.compile(
    r"(?:zb[ýy]v[áa]?|kon[čc][íi]\s+za|do\s+konce)\s*:?\s*"
    r"((?:\d+\s*" + UNIT_ANY + r"(?!\w)[\s,]*){1,4})", re.I)
RELAXED_TIME_RE = re.compile(r"((?:\d+\s*" + UNIT_STRICT + r"(?!\w)[\s,]*){1,4})", re.I)
UNIT_RE = re.compile(r"(\d+)\s*(" + UNIT_ANY + r")(?!\w)", re.I)
DAYS_MARK_RE = re.compile(r"\b(?:dní|dnů|dny|den)\b", re.I)
END_KEY_RE = re.compile(r"[a-z]*(?:end(?:s|ing)?|expir(?:es|ation|y)?)(?:date|time|at)?", re.I)
AUKRO_FALLBACK_TOP_N = 12


def aukro_id_from_url(href):
    if not href or "/lp/" in href:
        return None
    u = urlparse(href)
    if u.netloc and not u.netloc.lower().endswith("aukro.cz"):
        return None
    m = AUKRO_PATH_RE.match(u.path.rstrip("/"))
    return m.group(1) if m else None


def _sum_units(text):
    total = 0.0
    for num, unit in UNIT_RE.findall(text):
        n = int(num)
        u = unit.lower()
        if u.startswith("d"):
            total += n * 1440
        elif u.startswith("h"):
            total += n * 60
        elif u.startswith("m"):
            total += n
        elif u.startswith("s"):
            total += n / 60.0
    return int(total)


def minutes_from_text(text):
    m = TIME_LEFT_RE.search(text or "")
    return _sum_units(m.group(1)) if m else None


def minutes_from_timer(text):
    v = minutes_from_text(text)
    if v is not None:
        return v
    m = RELAXED_TIME_RE.search(text or "")
    return _sum_units(m.group(1)) if m else None


def parse_dt(v):
    try:
        if isinstance(v, bool):
            return None
        if isinstance(v, (int, float)):
            if v > 1e12:
                v = v / 1000.0
            if v > 1e9:
                return datetime.fromtimestamp(v, tz=timezone.utc)
            return None
        if isinstance(v, str):
            s = v.strip()
            if not s:
                return None
            s = re.sub(r"\.\d+", "", s)
            s = s.replace("Z", "+00:00")
            s = re.sub(r"([+-]\d{2})(\d{2})$", r"\1:\2", s)
            dt = datetime.fromisoformat(s)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            return dt
    except Exception:
        return None
    return None


def to_price(v):
    if v is None or isinstance(v, bool):
        return None
    if isinstance(v, (int, float)):
        return int(round(v)) if v > 0 else None
    if isinstance(v, dict):
        for k in ("amount", "value", "price", "czk", "gross"):
            if k in v:
                p = to_price(v[k])
                if p:
                    return p
        return None
    if isinstance(v, str):
        p = parse_price(v)
        if p:
            return p
        if re.fullmatch(r"\s*\d+(?:[.,]\d+)?\s*", v):
            try:
                n = int(round(float(v.replace(",", "."))))
                return n if n > 0 else None
            except ValueError:
                return None
    return None


def norm_img(u):
    if not isinstance(u, str) or not u.strip() or u.startswith("data:"):
        return None
    u = u.strip()
    if u.lower().split("?")[0].endswith(".svg"):
        return None
    if u.startswith("//"):
        return "https:" + u
    if u.startswith("http"):
        return u
    if u.startswith("/"):
        return urljoin("https://aukro.cz/", u)
    return None


def _img_from(v, depth=0):
    if depth > 3 or v is None:
        return None
    if isinstance(v, str):
        return norm_img(v)
    if isinstance(v, dict):
        for k in ("url", "contentUrl", "src", "imageUrl", "large", "medium", "small", "path", "href"):
            if k in v:
                r = _img_from(v[k], depth + 1)
                if r:
                    return r
        return None
    if isinstance(v, list):
        for x in v[:3]:
            r = _img_from(x, depth + 1)
            if r:
                return r
    return None


def _loc_from(d):
    for k in LOC_KEYS:
        v = d.get(k)
        if isinstance(v, str) and v.strip():
            return v.strip()
        if isinstance(v, dict):
            for kk in ("name", "city", "title"):
                if isinstance(v.get(kk), str) and v[kk].strip():
                    return v[kk].strip()
    return ""


def load_state_json(soup, tag_ids=("ng-state", "serverApp-state")):
    for tid in tag_ids:
        tag = soup.find("script", id=tid)
        if tag is None:
            continue
        raw = (tag.string if tag.string else tag.get_text()) or ""
        raw = raw.strip()
        if not raw:
            continue
        try:
            return json.loads(raw)
        except Exception:
            pass
        fixed = (raw.replace("&q;", '"').replace("&s;", "'").replace("&l;", "<")
                 .replace("&g;", ">").replace("&a;", "&"))
        try:
            return json.loads(fixed)
        except Exception as e:
            log("  Aukro: не удалось разобрать %s (%s)" % (tid, e))
    return None


def walk_json(root, limit=300000):
    stack = [root]
    n = 0
    while stack and n < limit:
        x = stack.pop()
        n += 1
        if isinstance(x, dict):
            yield x
            children = []
            for v in x.values():
                if isinstance(v, (dict, list)):
                    children.append(v)
                elif isinstance(v, str) and len(v) > 50 and v[:1] in "{[":
                    try:
                        children.append(json.loads(v))
                    except Exception:
                        pass
            stack.extend(reversed(children))
        elif isinstance(x, list):
            stack.extend(reversed([i for i in x if isinstance(i, (dict, list))]))


def _find_price(d, stream):
    for k in (AUCTION_PRICE_KEYS if stream == "auction" else KUPTE_PRICE_KEYS):
        p = to_price(d.get(k))
        if p:
            return p
    for k, v in d.items():
        kl = k.lower()
        if "price" in kl and not any(b in kl for b in BAD_PRICE_PARTS):
            p = to_price(v)
            if p:
                return p
    for k, v in d.items():
        if isinstance(v, dict) and re.search(r"auction|bid|offer|buy|sale", k, re.I):
            for kk in ("price", "currentPrice", "buyNowPrice", "amount", "value"):
                p = to_price(v.get(kk))
                if p:
                    return p
    return None


REMAIN_KEY_RE = re.compile(r"remain|time_?left|timetoend|secondsleft|toend", re.I)


def _remaining_minutes(key, v):
    if v is None or isinstance(v, bool):
        return None
    k = key.lower()
    if isinstance(v, (int, float)):
        if v < 0:
            return None
        if "milli" in k or k.endswith("ms"):
            return int(v // 60000)
        if "min" in k:
            return int(v)
        if "sec" in k:
            return int(v // 60)
        return None
    if isinstance(v, str):
        m = re.fullmatch(r"P(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?(?:(\d+(?:\.\d+)?)S)?)?", v.strip(), re.I)
        if m and any(m.groups()):
            dd, hh, mi, sec = m.groups()
            return int(int(dd or 0) * 1440 + int(hh or 0) * 60 + int(mi or 0) + float(sec or 0) / 60)
        return minutes_from_timer(v)
    return None


def _find_end_minutes(d, now):
    for src in [d] + [v for v in d.values() if isinstance(v, dict)]:
        keys = [k for k in END_KEYS if k in src]
        keys += [k for k in src if k not in keys and isinstance(k, str) and END_KEY_RE.fullmatch(k)]
        for k in keys:
            dt = parse_dt(src[k])
            if dt:
                return int((dt - now).total_seconds() // 60)
    for src in [d] + [v for v in d.values() if isinstance(v, dict)]:
        for k, v in src.items():
            if isinstance(k, str) and REMAIN_KEY_RE.search(k):
                r = _remaining_minutes(k, v)
                if r is not None:
                    return r
    return None


def offer_from_json(d, stream, now):
    raw_id = None
    for k in ("itemId", "offerId", "id"):
        v = d.get(k)
        if isinstance(v, (int, str)) and not isinstance(v, bool) and re.fullmatch(r"\d{8,12}", str(v)):
            raw_id = str(v)
            break
    if not raw_id:
        return None
    title = None
    for k in TITLE_KEYS:
        v = d.get(k)
        if isinstance(v, str) and len(v.strip()) >= 3:
            title = v.strip()
            break
    if not title:
        return None
    price = _find_price(d, stream)
    if price is None:
        return None

    loc = _loc_from(d)
    ship = None
    for k in SHIP_KEYS:
        ship = to_price(d.get(k))
        if ship:
            break
    city = " · ".join(x for x in (loc, ("доставка от %s Kč" % ship) if ship else "") if x)

    desc = d.get("description") or d.get("shortDescription") or ""
    snippet = re.sub(r"<[^>]+>", " ", desc) if isinstance(desc, str) else ""

    url = None
    seo = d.get("seoUrl") or d.get("url") or d.get("itemUrl") or d.get("link")
    if isinstance(seo, str) and seo.strip():
        seo = seo.strip()
        if seo.startswith("http"):
            url = seo
        else:
            path = "/" + seo.strip("/")
            if aukro_id_from_url(path) == raw_id:
                url = urljoin("https://aukro.cz/", path)
            elif re.fullmatch(r"/[a-z0-9-]+", path, re.I):
                url = "https://aukro.cz%s-%s" % (path, raw_id)
    return {
        "raw_id": raw_id, "title": title, "price": price,
        "minutes_left": _find_end_minutes(d, now), "city": city,
        "snippet": re.sub(r"\s+", " ", snippet).strip()[:400], "url": url,
        "photo": next((i for i in (_img_from(d.get(k)) for k in IMAGE_KEYS) if i), None),
    }


def parse_jsonld_listing(soup):
    tag = soup.find("script", id="jsonld-LISTING")
    if tag is None:
        return None
    raw = ((tag.string if tag.string else tag.get_text()) or "").strip()
    data = None
    try:
        data = json.loads(raw)
    except Exception:
        try:
            from html import unescape
            data = json.loads(unescape(raw))
        except Exception as e:
            log("  Aukro: не удалось разобрать jsonld-LISTING (%s)" % e)
            return None
    items = []
    seen = set()
    for d in walk_json(data):
        name = d.get("name")
        url = d.get("url") or d.get("@id")
        if not isinstance(name, str) or not isinstance(url, str):
            continue
        rid = aukro_id_from_url(url)
        if not rid or rid in seen:
            continue
        seen.add(rid)
        offers = d.get("offers")
        if isinstance(offers, list):
            offers = offers[0] if offers else None
        price = None
        if isinstance(offers, dict):
            price = to_price(offers.get("price")) or to_price(offers.get("lowPrice"))
        if price is None:
            price = to_price(d.get("price"))
        items.append({
            "raw_id": rid, "title": name.strip(), "price": price,
            "url": urljoin("https://aukro.cz/", url), "photo": _img_from(d.get("image")),
            "minutes_left": None, "city": "", "snippet": "",
        })
    return items


def aukro_html_cards(soup):
    out = []
    done = set()
    for a in soup.find_all("a", href=True):
        aid = aukro_id_from_url(a["href"])
        if not aid or aid in done:
            continue
        done.add(aid)

        card = a
        node = a
        for _ in range(5):
            parent = node.parent
            if parent is None or parent.name in ("body", "html", "[document]"):
                break
            ids = set(aukro_id_from_url(x["href"]) for x in parent.find_all("a", href=True))
            ids.discard(None)
            if len(ids) > 1:
                break
            card = parent
            node = parent

        title = ""
        for link in card.find_all("a", href=True):
            if aukro_id_from_url(link["href"]) == aid:
                t = link.get_text(" ", strip=True) or link.get("title") or link.get("aria-label") or ""
                if len(t) > len(title):
                    title = t.strip()
        if not title:
            h = card.find(["h2", "h3", "h4"])
            if h:
                title = h.get_text(" ", strip=True)
        if not title:
            img = card.find("img", alt=True)
            title = img["alt"].strip() if img else ""

        text = card.get_text(" ", strip=True)
        rest = text.replace(title, " ", 1) if title else text

        price = None
        for el in card.find_all(class_=re.compile(r"price|cena", re.I)):
            price = parse_price(el.get_text(" ", strip=True))
            if price:
                break
        if price is None:
            price = parse_price(rest)

        timer_text = ""
        for el in card.find_all(class_=re.compile(r"time|timer|countdown|ending|remain|zbyv", re.I)):
            timer_text += " " + el.get_text(" ", strip=True)
        minutes = minutes_from_timer(timer_text) if timer_text.strip() else None
        if minutes is None:
            minutes = minutes_from_timer(rest)

        photo = None
        for img in card.find_all("img"):
            src = img.get("src") or img.get("data-src") or (img.get("srcset") or "").split(" ")[0]
            photo = norm_img(src)
            if photo:
                break
        out.append({
            "raw_id": aid, "title": title, "price": price, "minutes_left": minutes,
            "url": urljoin("https://aukro.cz/", a["href"]), "photo": photo, "city": "",
            "snippet": "", "card_text": rest,
        })
    return out


def parse_aukro(html, stream):
    soup = BeautifulSoup(html, "html.parser")
    now = datetime.now(timezone.utc)
    found = {}
    order = []
    stats = {"ld": 0, "html": 0, "ng": 0, "json": 0, "total": 0}

    def put(o):
        rid = o["raw_id"]
        cur = found.get(rid)
        if cur is None:
            found[rid] = o
            order.append(rid)
            return
        for k in ("title", "price", "minutes_left", "photo", "city", "snippet", "url", "card_text"):
            if cur.get(k) in (None, "") and o.get(k) not in (None, ""):
                cur[k] = o[k]

    ld_items = parse_jsonld_listing(soup)
    for o in ld_items or []:
        put(o)
    stats["ld"] = len(ld_items or [])

    cards = aukro_html_cards(soup)
    for h in cards:
        put(h)
    stats["html"] = len(cards)

    state = load_state_json(soup)
    if state is not None:
        for d in walk_json(state):
            o = offer_from_json(d, stream, now)
            if o:
                put(o)
                stats["ng"] += 1
    stats["json"] = stats["ld"] + stats["ng"]
    stats["total"] = len(found)

    ads = []
    for idx, rid in enumerate(order):
        o = found[rid]
        if not o.get("title") or o.get("price") is None or o["price"] < MIN_PRICE_CZK:
            continue
        if not o.get("url"):
            continue
        mins = o.get("minutes_left")
        if stream == "auction":
            if o["price"] < AUKRO_MIN_AUCTION_BID_CZK:
                continue
            if mins is not None:
                if mins < 0 or mins > AUKRO_AUCTION_MAX_MINUTES:
                    continue
            else:
                if idx >= AUKRO_FALLBACK_TOP_N or DAYS_MARK_RE.search(o.get("card_text") or ""):
                    continue
        ads.append({
            "id": "aukro_" + rid,
            "url": o["url"],
            "title": o["title"],
            "price": o["price"],
            "city": o.get("city") or "",
            "snippet": o.get("snippet") or "",
            "top": False,
            "source": "aukro",
            "sale_type": "auction" if stream == "auction" else "kupte",
            "minutes_left": mins if stream == "auction" else None,
            "photo": o.get("photo"),
        })
    return ads, stats


def parse_detail_aukro(html, item_id):
    soup = BeautifulSoup(html, "html.parser")
    parts = []
    state = load_state_json(soup)
    if state is not None:
        for d in walk_json(state, limit=100000):
            if str(d.get("itemId") or d.get("id") or "") != item_id:
                continue
            for k in ("description", "itemDescription", "descriptionHtml", "longDescription"):
                v = d.get(k)
                if isinstance(v, str) and len(v) > 20:
                    parts.append(BeautifulSoup(v, "html.parser").get_text(" ", strip=True))
                    break
            if parts:
                break
    for attrs in ({"property": "og:description"}, {"name": "description"}):
        m = soup.find("meta", attrs=attrs)
        if m and m.get("content"):
            parts.append(m["content"].strip())
            break
    photo = None
    og = soup.find("meta", attrs={"property": "og:image"})
    if og and og.get("content"):
        photo = norm_img(og["content"])
    return re.sub(r"\s+", " ", " ".join(parts))[:3000], photo


def aukro_diag(r):
    soup = BeautifulSoup(r.text, "html.parser")
    n_links = len(set(aukro_id_from_url(a["href"]) for a in soup.find_all("a", href=True)) - {None})
    log("  ⚠ Aukro: HTTP %s, размер HTML: %d байт, ссылок на лоты: %d" % (
        r.status_code, len(r.text), n_links))


# ------------------------------ SBAZAR (JSON API) -----------------
def _sbazar_img(src):
    if not isinstance(src, str) or not src.strip():
        return None
    src = src.strip()
    if src.startswith("//"):
        return "https:" + src
    if src.startswith("http"):
        return src
    if src.startswith("/"):
        return urljoin(SBAZAR_BASE, src)
    return None


def _sbazar_extract_items(data):
    if isinstance(data, dict):
        for key in ("results", "items", "data", "offers", "ads"):
            v = data.get(key)
            if isinstance(v, list):
                return v
            if isinstance(v, dict):
                for inner in ("results", "items", "data"):
                    vv = v.get(inner)
                    if isinstance(vv, list):
                        return vv
    if isinstance(data, list):
        return data
    return None


def _sbazar_price_from_item(item):
    if not isinstance(item, dict):
        return None
    for k in ("price", "price_czk", "priceCzk", "priceAmount", "price_value"):
        v = item.get(k)
        if isinstance(v, (int, float)) and v > 0:
            return int(v)
        if isinstance(v, str):
            p = parse_price(v)
            if p:
                return p
    p = to_price(item.get("price"))
    return p


def _sbazar_is_reserved(item):
    if not isinstance(item, dict):
        return False
    for k in ("is_reserved", "reserved", "isReserved", "state", "status"):
        v = item.get(k)
        if isinstance(v, bool) and v:
            return True
        if isinstance(v, str) and re.search(r"rezervov", v, re.I):
            return True
    text = " ".join(str(item.get(k) or "") for k in ("title", "name", "state", "status"))
    return bool(re.search(r"rezervov", text, re.I))


def _sbazar_item_to_ad(item):
    if not isinstance(item, dict):
        return None
    raw_id = item.get("id") or item.get("item_id") or item.get("itemId")
    if raw_id is None:
        return None
    raw_id = str(raw_id)
    title = (item.get("name") or item.get("title") or "").strip()
    if not title:
        return None
    price = _sbazar_price_from_item(item)
    if price is None or price <= 0 or price < MIN_PRICE_CZK:
        return None
    if _sbazar_is_reserved(item):
        return None

    seo = item.get("seo_name") or item.get("seoName") or item.get("slug") or ""
    if seo:
        url = "https://www.sbazar.cz/inzerat/%s-%s" % (raw_id, seo)
    else:
        url = "https://www.sbazar.cz/inzerat/%s" % raw_id

    def _pick_loc_str(val, depth=0):
        if depth > 3 or val is None:
            return ""
        if isinstance(val, str):
            s = val.strip()
            return s if len(s) >= 2 else ""
        if isinstance(val, dict):
            for kk in ("municipality", "city", "town", "name", "district", "region", "title", "address"):
                res = _pick_loc_str(val.get(kk), depth + 1)
                if res:
                    return res
        if isinstance(val, list):
            for el in val[:3]:
                res = _pick_loc_str(el, depth + 1)
                if res:
                    return res
        return ""

    city = ""
    for k in ("locality", "city", "location", "region", "district", "municipality", "address", "premise", "seller"):
        city = _pick_loc_str(item.get(k))
        if city:
            break

    desc_parts = []
    for k in ("description", "premise"):
        v = item.get(k)
        if isinstance(v, str) and v.strip():
            desc_parts.append(v.strip())
    description = " ".join(desc_parts)

    photo = None
    images = item.get("images")
    if isinstance(images, list) and images:
        first = images[0]
        if isinstance(first, str):
            photo = _sbazar_img(first)
        elif isinstance(first, dict):
            photo = _sbazar_img(first.get("url") or first.get("src") or first.get("href"))
    if not photo:
        photo = _sbazar_img(item.get("image_url") or item.get("imageUrl") or item.get("image"))

    return {
        "id": "sbazar_" + raw_id,
        "url": url,
        "title": title,
        "price": int(price),
        "city": city,
        "snippet": re.sub(r"\s+", " ", description).strip()[:400],
        "top": False,
        "source": "sbazar",
        "photo": photo,
    }


def parse_sbazar_api(data):
    items = _sbazar_extract_items(data)
    if items is None:
        return None, 0
    ads = []
    for it in items:
        ad = _sbazar_item_to_ad(it)
        if ad:
            ads.append(ad)
    return ads, len(items)


def parse_detail_sbazar(html):
    """Добирает город и полное описание со страницы объявления Sbazar (JSON-LD / meta / HTML)."""
    soup = BeautifulSoup(html, "html.parser")
    city = ""
    desc = ""

    for sc in soup.find_all("script", type="application/ld+json"):
        raw = (sc.string if sc.string else sc.get_text()) or ""
        raw = raw.strip()
        if not raw:
            continue
        try:
            data = json.loads(raw)
        except Exception:
            continue
        for d in walk_json(data, limit=5000):
            if not desc and isinstance(d.get("description"), str) and len(d["description"].strip()) > 10:
                desc = d["description"].strip()
            if not city:
                area = d.get("areaServed") or d.get("availableAtOrFrom") or d.get("address") or d.get("location")
                if isinstance(area, str) and area.strip():
                    city = area.strip()
                elif isinstance(area, dict):
                    addr = area.get("address") if isinstance(area.get("address"), dict) else area
                    for kk in ("addressLocality", "name", "addressRegion"):
                        if isinstance(addr.get(kk), str) and addr[kk].strip():
                            city = addr[kk].strip()
                            break

    og_title = soup.find("meta", attrs={"property": "og:title"})
    if not city and og_title and og_title.get("content"):
        parts = [p.strip() for p in og_title["content"].split(" - ") if p.strip()]
        if len(parts) >= 3 and parts[-1].lower() in ("bazar", "sbazar", "sbazar.cz"):
            city = parts[-2]

    og_desc = soup.find("meta", attrs={"property": "og:description"}) or soup.find("meta", attrs={"name": "description"})
    if og_desc and og_desc.get("content"):
        od = og_desc["content"].strip()
        if not city:
            m_okres = re.search(r"\bv\s+okrese\s+([^,\.]+)", od, re.I)
            if m_okres:
                city = m_okres.group(1).strip()
        if not desc:
            m_popis = re.search(r"Popis:\s*(.+)$", od, re.I)
            desc = m_popis.group(1).strip() if m_popis else od

    return re.sub(r"\s+", " ", desc).strip()[:3000], city.strip()


def _rotated_keywords():
    """Случайная стартовая позиция, чтобы при лимите времени конец списка не голодал."""
    i = random.randrange(len(SEARCH_KEYWORDS))
    return SEARCH_KEYWORDS[i:] + SEARCH_KEYWORDS[:i]


def run_cycle_sbazar(conn, prices_data, phone_state, keywords=None, categories=True, first=None):
    """Sbazar через внутренний JSON REST API. 2 ошибки подряд — обход Sbazar прекращается."""
    SBAZAR_ERR[0] = 0
    sbazar_first = (not db_has_prefix(conn, "sbazar_")) if first is None else first
    counter = [FIRST_RUN_TEST_COUNT if sbazar_first else 0]
    if sbazar_first:
        log("Sbazar: первый запуск (2 тестовые проверки, остальное — в «просмотренные»)")

    targets = []
    for cid in (SBAZAR_CATEGORY_IDS if categories else []):
        targets.append(("category_id=%s" % cid, {
            "category_id": cid,
            "limit": SBAZAR_CATEGORY_LIMIT,
        }))
    for kw in (keywords or [k for k in _rotated_keywords() if k not in PRIORITY_KEYWORDS]):
        targets.append(("phrase=%s" % kw, {
            "phrase": kw,
            "limit": PRIORITY_SEARCH_LIMIT if kw in PRIORITY_KEYWORDS else SBAZAR_SEARCH_LIMIT,
        }))

    for label, params in targets:
        try:
            check_time_budget("sbazar")
        except TimeBudgetExceeded as e:
            log("⏱ %s — Sbazar прекращён" % e)
            return
        if SBAZAR_ERR[0] >= SBAZAR_MAX_CONSECUTIVE_ERRORS:
            log("⛔ Sbazar: %d ошибок подряд — прекращаю обход Sbazar в этом запуске" % SBAZAR_ERR[0])
            return

        log("Sbazar API: %s" % label)
        try:
            r = session.get(
                SBAZAR_API_URL,
                params=params,
                timeout=REQUEST_TIMEOUT,
                headers={
                    "Accept": "application/json",
                    "Referer": SBAZAR_BASE,
                    "User-Agent": HEADERS["User-Agent"],
                },
            )
        except TimeBudgetExceeded:
            raise
        except Exception as e:
            log("  ✗ Sbazar API (%s): сетевая ошибка %s" % (label, type(e).__name__))
            SBAZAR_ERR[0] += 1
            continue

        if r.status_code != 200:
            log("  ✗ Sbazar API (%s): HTTP %s, начало ответа: %s" % (
                label, r.status_code, re.sub(r"\s+", " ", r.text)[:250]))
            SBAZAR_ERR[0] += 1
            continue

        try:
            data = r.json()
        except Exception:
            log("  ✗ Sbazar API (%s): ответ не JSON. HTTP %s, начало ответа: %s" % (
                label, r.status_code, re.sub(r"\s+", " ", r.text)[:250]))
            SBAZAR_ERR[0] += 1
            continue

        ads, total = parse_sbazar_api(data)
        if ads is None:
            log("  ✗ Sbazar API (%s): в JSON нет списка объявлений. Начало ответа: %s" % (
                label, re.sub(r"\s+", " ", r.text)[:250]))
            SBAZAR_ERR[0] += 1
            continue
        SBAZAR_ERR[0] = 0

        if label.startswith("phrase="):
            SBAZAR_PHRASES_DONE.append(params["phrase"])
            ads = ads[:params["limit"]]

        for a in ads:
            remember_bazos_price(a, prices_data)
        if ads:
            save_prices(prices_data)

        new_ads = [a for a in ads if not db_is_seen(conn, a["id"])]
        log("  Sbazar API (%s): %d лотов в ответе, с ценой: %d, новых: %d" % (
            label, total, len(ads), len(new_ads)))
        handle_new_ads(conn, new_ads, sbazar_first, counter, prices_data=prices_data,
                       phone_state=phone_state)


# -------------------------- ЖЁСТКИЙ ПРЕДФИЛЬТР ---------------------
_NON_DEVICE_KEYWORDS = [
    "auto", "autodíl", "autodil", "pneu", "guma", "kolo", "kola",
    "oblečení", "obleceni", "tričko", "tricko", "bunda", "kalhoty", "boty",
    "hračka", "hracka", "hračky", "hracky", "panenka", "lego",
    "byt", "dům", "dum", "pozemek", "nemovitost", "pronájem bytu",
    "hyundai", "škoda", "skoda", "volkswagen", "bmw", "audi", "mercedes",
    "ford", "toyota", "peugeot", "renault", "citroen", "fiat", "opel",
    "kia", "mazda", "honda", "suzuki", "volvo", "mini cooper", "mini paceman",
    "čtyřkolka", "ctyrkolka", "ccm", "t-gdi", "tdi",
    "technogym", "běžecký pás", "bezecky pas", "treadmill", "konvektomat",
]

_NON_DEVICE_RE = re.compile(
    r"(?<!\w)(?:" + "|".join(re.escape(w) for w in sorted(_NON_DEVICE_KEYWORDS, key=len, reverse=True)) + r")(?!\w)",
    re.I,
)


def _title_is_bundle(title_l):
    for p in ACCESSORY_BUNDLE_PHRASES:
        if p in title_l:
            return True
    return False


def _compile_stop_re(words):
    return re.compile(r"(?<!\w)(?:" + "|".join(re.escape(w) for w in sorted(words, key=len, reverse=True)) + ")")


_HARD_STOP_RE = _compile_stop_re(HARD_STOP_WORDS)
_TITLE_STOP_RE = _compile_stop_re(TITLE_ONLY_STOP_WORDS)


CONSOLE_FIRST_RE = re.compile(
    r"^\W*(?:(?:prod[aá]m|nab[ií]z[ií]m|sony|hern[ií]|konzole|konzoli|nov[aáéý]|zánovn\w*)\W+)*"
    r"(?:ps\s?[45]|playstation(?:\s*[45])?)(?!\w)"
)
CONSOLE_JOIN_RE = re.compile(r"(?:\+|,|&|/|(?<!\w)(?:a|i|s|se|plus|včetně|vcetne|vč)(?!\w))[^+,&/]*$")
CONSOLE_BUNDLE_MIN_PRICE_CZK = 4000   # дешевле — это аксессуар, а не консоль с комплектом


def _is_console_bundle(title_l, price):
    """True для «PS5 + 2x DualSense», «PlayStation 5 Slim s ovladačem»: консоль впереди, аксессуар довеском."""
    head = CONSOLE_FIRST_RE.search(title_l)
    if not head or (price or 0) < CONSOLE_BUNDLE_MIN_PRICE_CZK:
        return False
    stop = _TITLE_STOP_RE.search(title_l, head.end())
    if not stop:
        return True
    return bool(CONSOLE_JOIN_RE.search(title_l[head.end():stop.start()]))


def _over_price_cap(title, price):
    """True, если лот дороже MAX_GADGET_PRICE_CZK и не входит в исключения."""
    if not price or price <= MAX_GADGET_PRICE_CZK:
        return False
    title_l = (title or "").lower()
    return not any(x.lower() in title_l for x in HIGH_PRICE_EXCEPTIONS)


def hard_prefilter(ad, keyword=None):
    title = (ad.get("title") or "")
    snippet = (ad.get("snippet") or "")
    title_l = title.lower()
    text_l = (title + " " + snippet).lower()

    price = ad.get("price")
    if price is None:
        return False, "нет цены"
    if price <= 1:
        return False, "цена 0/1 Kč (мусор)"
    if price < MIN_PRICE_CZK:
        return False, "цена %s < %s Kč" % (price, MIN_PRICE_CZK)

    if _over_price_cap(title, price):
        return False, "цена %s > потолка %s Kč" % (price, MAX_GADGET_PRICE_CZK)

    m = _HARD_STOP_RE.search(text_l)
    if m:
        return False, "стоп-слово «%s»" % m.group(0)

    contact_hit = find_contact_scam(text_l)
    if contact_hit:
        return False, "увод на email/мессенджер «%s»" % contact_hit

    console_bundle = _is_console_bundle(title_l, price)
    is_bundle = _title_is_bundle(title_l) or console_bundle
    if not is_bundle:
        m = _TITLE_STOP_RE.search(title_l)
        if m:
            return False, "аксессуар в заголовке «%s»" % m.group(0)

    if BATTERY_ONLY_RE.search(title_l) and not BATTERY_BUNDLE_RE.search(title_l):
        return False, "отдельная батарея/аккумулятор в заголовке"

    if _extra_device(re.sub(r"[^\w\s]+", " ", title_l)) and _is_consumable_lot(title_l):
        return False, "расходник/аксессуар вместо устройства"

    # Ray-Ban: только смарт-очки. Фильтр не касается Rokid («brýle» там — нормально)
    if RAY_BAN_RE.search(title_l) and "rokid" not in title_l and not _is_smart_ray_ban(text_l):
        return False, "обычные очки/оправа Ray-Ban (нет признаков смарт-очков)"

    m = _NON_DEVICE_RE.search(title_l)
    # «PS5 + Lego Star Wars» — это игра в комплекте, а не конструктор
    if m and not (console_bundle and m.group(0) == "lego"):
        return False, "нерелевантный товар «%s»" % m.group(0)

    sig = extract_model_signature(title, snippet)
    if sig:
        if sig["device"] == "dji" and sig.get("kit") == "drone_only":
            return False, "голый дрон без комплекта (Drone Only)"
        if sig["device"] == "huawei watch":
            if re.search(r"\b(?:fit|band|kids|talkband|watch\s*se|gt\s*[123e]|gt\s*runner|watch\s*[123])\b", title_l):
                return False, "бюджетная/старая модель Huawei (%s)" % title
            if not sig["model"] and price < 3500:
                return False, "недорогие Huawei Watch без точной модели (%s Kč)" % price
        if sig["device"] == "iphone" and sig["model"] == "duo" and price < 15000:
            return False, "слишком низкая цена (%s Kč) для iPhone Duo (фейк/аксессуар)" % price
        if (sig["device"] in ("iphone", "macbook", "ipad", "playstation", "meta quest", "dji")
                and price < 5000 and SHOWCASE_BAIT_RE.search(text_l) and IMMEDIATE_PICKUP_RE.search(text_l)):
            return False, "витринная приманка (odpočet DPH + okamžitě k odběru при низкой цене)"
    else:
        if (any(k in title_l for k in ("iphone", "macbook", "ipad", "playstation", "ps5", "meta quest", "dji"))
                and price < 5000):
            return False, "нет точной модели при цене < 5 000 Kč"

    if USE_LIQUID_PREFILTER and not any(k in title_l for k in LIQUID_KEYWORDS):
        return False, "нет ликвидных ключевых слов в названии"

    return True, ""


# ---------------- АНТИ-СКАМ (по тексту объявления) -----------------
def _norm_contact(s):
    s = unicodedata.normalize("NFKD", (s or "").lower())
    s = "".join(ch for ch in s if not unicodedata.combining(ch))
    s = s.replace("e-mail", "email")
    return re.sub(r"\s+", " ", s)


_SCAM_CONTACT_NORM = []
for _w in SCAM_CONTACT_PHRASES:
    _n = _norm_contact(_w).strip(" !.")
    if _n and _n not in [x for x, _ in _SCAM_CONTACT_NORM]:
        _SCAM_CONTACT_NORM.append((_n, _w))


def find_contact_scam(text):
    if not text:
        return None
    t = _norm_contact(text)
    for norm, original in _SCAM_CONTACT_NORM:
        if norm in t:
            return original
    return None


def detect_hard_scam(text):
    if not text:
        return None
    t = text.lower()
    for w in SCAM_COPY_WORDS:
        if w in t:
            return "явная копия/реплика «%s»" % w
    hit = find_contact_scam(text)
    if hit:
        return "увод на email/мессенджер или запрет звонков «%s»" % hit
    for w in SCAM_PREPAY_PHRASES:
        if w in t:
            return "требование предоплаты/только пересылка «%s»" % w
    return None


# --------- СВЕРКА БЕЛОГО СПИСКА С ДОСТУПНЫМИ МОДЕЛЯМИ ----------
def _model_is_usable(model):
    return model not in GEMINI_MODEL_BLACKLIST


def discover_gemini_models():
    global GEMINI_MODELS
    GEMINI_MODELS = list(ALLOWED_GEMINI_MODELS)
    if not GEMINI_API_KEY:
        log("⚠ GEMINI_API_KEY пуст — использую белый список моделей без сверки")
        return GEMINI_MODELS
    available = set()
    page_token = None
    try:
        for _ in range(5):
            params = {"pageSize": 1000}
            if page_token:
                params["pageToken"] = page_token
            r = requests.get(GEMINI_LIST_URL, params=params, timeout=REQUEST_TIMEOUT,
                             headers={"x-goog-api-key": GEMINI_API_KEY})
            if r.status_code != 200:
                log("⚠ models.list HTTP %s: %s — белый список без сверки" % (r.status_code, r.text[:150]))
                return GEMINI_MODELS
            data = r.json()
            for m in data.get("models", []):
                name = m.get("name") or ""
                if name.startswith("models/"):
                    name = name[len("models/"):]
                if name and "generateContent" in (m.get("supportedGenerationMethods") or []):
                    available.add(name)
            page_token = data.get("nextPageToken")
            if not page_token:
                break
    except Exception as e:
        log("⚠ models.list: %s — белый список без сверки" % type(e).__name__)
        return GEMINI_MODELS
    chosen = [mn for mn in ALLOWED_GEMINI_MODELS if mn in available]
    if not chosen:
        log("⚠ ни одной модели из белого списка нет в models.list — использую белый список как есть")
        return GEMINI_MODELS
    GEMINI_MODELS = chosen
    log("Модели Gemini (белый список ∩ доступные ключу): %s" % ", ".join(GEMINI_MODELS))
    return GEMINI_MODELS


def _is_model_in_cooldown(model):
    until = _MODEL_COOLDOWN.get(model, 0)
    return until > time.time()


def _set_model_cooldown(model, seconds):
    _MODEL_COOLDOWN[model] = time.time() + seconds


def _blacklist_model(model):
    if model not in GEMINI_MODEL_BLACKLIST:
        GEMINI_MODEL_BLACKLIST.add(model)
        log("  ✗ модель %s в блэклисте (404)" % model)


def _safe_json_load(text):
    if not text:
        raise ValueError("пустой ответ")
    t = text.strip()
    t = re.sub(r"^```(?:json|JSON)?\s*", "", t)
    t = re.sub(r"\s*```$", "", t)
    t = t.strip()
    if not (t.startswith("{") or t.startswith("[")):
        m = re.search(r"[\{\[]", t)
        if m:
            t = t[m.start():]
    try:
        return json.loads(t)
    except Exception:
        pass
    try:
        m = re.search(r"\{.*\}", t, re.S)
        if m:
            return json.loads(m.group(0))
    except Exception:
        pass
    raise ValueError("не удалось разобрать JSON")


def _throttle_gemini():
    global LAST_GEMINI_CALL_TS
    wait = GEMINI_MIN_INTERVAL_SEC - (time.time() - LAST_GEMINI_CALL_TS)
    if wait > 0:
        time.sleep(wait)
    LAST_GEMINI_CALL_TS = time.time()


def _post_gemini(model, prompt):
    if _is_model_in_cooldown(model):
        log("  модель %s в cooldown, пропускаю" % model)
        return None, -1

    url = GEMINI_URL.format(model=model)
    payload = {
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"responseMimeType": "application/json"},
    }
    check_time_budget("gemini")
    _throttle_gemini()
    check_time_budget("gemini")
    try:
        r = requests.post(url, json=payload, timeout=GEMINI_TIMEOUT,
                          headers={"Content-Type": "application/json",
                                   "x-goog-api-key": GEMINI_API_KEY})
    except requests.exceptions.Timeout:
        log("  модель %s: таймаут %dс" % (model, GEMINI_TIMEOUT))
        _set_model_cooldown(model, GEMINI_COOLDOWN_SEC)
        return None, None
    except Exception as e:
        log("  модель %s: ошибка %s" % (model, type(e).__name__))
        _set_model_cooldown(model, GEMINI_COOLDOWN_SEC)
        return None, None

    if r.status_code == 200:
        try:
            cand = r.json()["candidates"][0]
            parts = (cand.get("content") or {}).get("parts") or []
            text = "".join(p.get("text", "") for p in parts if isinstance(p, dict))
            data = _safe_json_load(text)
            if isinstance(data, list) and data:
                data = data[0]
            if not isinstance(data, dict):
                raise ValueError("ответ не JSON-объект")
            return data, 200
        except Exception as e:
            log("  модель %s вернула кривой ответ: %s" % (model, e))
            return None, 200

    if r.status_code == 404:
        log("  модель %s: HTTP 404 — %s" % (model, r.text[:150]))
        _blacklist_model(model)
        return None, 404
    if r.status_code == 429:
        t = r.text.lower()
        daily = "perday" in t and "perminute" not in t
        log("  модель %s: HTTP 429 — %s" % (model, r.text[:150]))
        if daily:
            log("  модель %s: суточный лимит исчерпан — пропускаю её до конца прогона" % model)
            _set_model_cooldown(model, GEMINI_DAILY_QUOTA_COOLDOWN_SEC)
        else:
            _set_model_cooldown(model, GEMINI_COOLDOWN_SEC)
        return None, 429
    if r.status_code in (400, 403, 500, 502, 503, 504):
        log("  модель %s: HTTP %s — %s" % (model, r.status_code, r.text[:150]))
        _set_model_cooldown(model, GEMINI_COOLDOWN_SEC)
        return None, r.status_code
    log("  модель %s: HTTP %s — %s" % (model, r.status_code, r.text[:150]))
    _set_model_cooldown(model, GEMINI_COOLDOWN_SEC)
    return None, r.status_code


def _call_with_fallback(prompt, skip_model=None):
    left = _GEMINI_GLOBAL_COOLDOWN_UNTIL[0] - time.time()
    if left > 0:
        log("  ⏸ Gemini на общем cooldown (ещё %d с) — лот проверю в следующий раз" % int(left))
        return None, None
    consecutive_429 = 0
    for model in GEMINI_MODELS:
        if skip_model and model == skip_model:
            continue
        if not _model_is_usable(model):
            continue
        if _is_model_in_cooldown(model):
            continue
        data, status = _post_gemini(model, prompt)
        if isinstance(data, dict):
            return data, model
        if status == 429:
            consecutive_429 += 1
            if consecutive_429 >= GEMINI_MAX_CONSECUTIVE_429:
                _GEMINI_GLOBAL_COOLDOWN_UNTIL[0] = time.time() + GEMINI_GLOBAL_COOLDOWN_SEC
                log("  ⛔ %d × HTTP 429 подряд — общий cooldown Gemini %d с, лот пропускаю" % (
                    consecutive_429, GEMINI_GLOBAL_COOLDOWN_SEC))
                return None, None
            continue
        consecutive_429 = 0
        if status in (500, 502, 503, 504, None):
            pause_short()
    return None, None


def _normalize_gemini(g):
    if not isinstance(g, dict):
        return g
    try:
        score = int(g.get("deal_score") or 0)
    except (TypeError, ValueError):
        score = 0
    g["deal_score"] = score
    summary = (g.get("summary_ru") or "").strip()
    g["summary_ru"] = summary
    if "should_notify" not in g:
        g["should_notify"] = False
    else:
        g["should_notify"] = bool(g.get("should_notify"))
    return g


# ----------------------------- GEMINI -----------------------------
PROMPT = """Ты — опытный чешский реселлер электроники и гаджетов с многолетним опытом на Bazoš.cz,
Aukro.cz и Sbazar.cz. Сегодня декабрь 2026 года: оценивай актуальные цены и поколения техники именно
на эту дату (актуальны iPhone 17/18, MacBook на M4/M5 и т.д.; старые поколения стоят значительно дешевле,
чем в твоей памяти — данные 2024 года устарели).

Задача: определить, является ли лот СУПЕРВЫГОДНЫМ для перепродажи или для покупки себе
с огромной скидкой. Присылаем только «жир» — обычные хорошие цены НЕ интересны.

Объявление:
Площадка и тип продажи: {sale_info}
Название: {title}
Цена продавца: {price} Kč
Город / доставка: {city}
Описание: {desc}

ФАКТИЧЕСКАЯ СТАТИСТИКА ЦЕН BAZOŠ (по такой же модели):
{bazos_stats}

ВАЖНЕЙШЕЕ ПРАВИЛО ПРО «СКАМ» И НИЗКУЮ ЦЕНУ:
- Низкая цена САМА ПО СЕБЕ — это НЕ скам. Люди часто продают срочно (переезд, нужны деньги,
  подарок, купили новый) и просто ставят цену ниже рынка. Такой лот — выгодная сделка,
  should_notify=true (если товар ликвидный и релевантный), deal_score 8-10.
- В описании может НЕ быть слов «osobní předání», это тоже НЕ признак скама.
- Красивое рекламное описание, сгенерированное через ИИ, — НЕ признак скама.
- Требуем СТРОГО железные маркеры мошенничества, чтобы выставить should_notify=false:
  * Явная копия/реплика: слова «replika», «1:1», «klon», «aaa», «fake», «napodobenina».
  * Увод с площадки / запрет звонков / просьба писать на почту или в мессенджер — в том числе
    ВЕЖЛИВЫЕ формулировки («V případě zájmu mě kontaktujte e-mailem»):
    «kontaktujte e-mailem», «kontaktujte emailem», «kontaktujte mě e-mailem», «kontaktujte mě emailem»,
    «kontaktovat emailem», «kontaktovat e-mailem», «pište na email», «pište na e-mail», «pište na mail»,
    «napište na email», «napište na e-mail», «napište na mail», «ozvěte se na email», «ozvěte se na mail»,
    «jen email», «pouze email», «pouze na mail», «jen mail», «whatsapp», «viber», «telegram»,
    «nevolat», «nereaguji na hovory», «jen sms», «pouze sms», «pište na sms».
  * Явное требование предоплаты / только пересылка при подозрительно низкой цене:
    «platba předem», «předplatba», «pouze zásilkovna», «pouze poštou», «jsem v zahraničí»,
    «pošlu kurýrem», «osobní předání není možné».
- ЖЁСТКОЕ ПРАВИЛО: если цена ниже рынка и в заголовке или описании есть просьба писать на почту
  или в мессенджер (любая фраза из списка выше, даже вежливая) — ВСЕГДА should_notify=false,
  deal_score не выше 3, а summary_ru начинай с «⚠️ Возможен скам: увод на email/мессенджер. ».
- Если НИ ОДНОГО железного маркера нет — ставь should_notify=true (при прочих условиях),
  а в summary_ru добавь пометку «⚠️ Низкая цена — проверить при встрече», чтобы пользователь знал.

ОЦЕНКА РЫНКА (estimated_market_used_czk):
- estimated_market_used_czk — ТОЛЬКО реальная типичная («серединная») цена Б/У в Kč на Bazoš/Aukro/Sbazar
  в Чехии на конец 2026 года, а НЕ цена нового товара в магазине.
- Опирайся в первую очередь на переданную МЕДИАНУ/ОРИЕНТИР Bazoš/Sbazar по этой модели (не на минимум
  и не на максимум). Если передана полная статистика (n >= 3), не завышай оценку более чем на 10%
  от медианы. Если статистика помечена как «ПРИБЛИЗИТЕЛЬНАЯ СТАТИСТИКА (n < 3)», оценивай аккуратно
  по актуальному рынку б/у в Чехии на конец 2026 года с опорой на переданные цены.
- ДРОНЫ DJI (КРИТИЧНО): строго различай голую тушку («Drone Only», «pouze dron», замена по Care Refresh
  без пульта/очков/хаба) и полный комплект («Fly More Combo», с очками Goggles, контроллером RC/Motion,
  зарядным хабом и доп. батареями). Если в описании НЕ указаны пульт/очки/Combo, или речь о замене
  по Care Refresh — это голая тушка! Она стоит в 2–2.5 раза дешевле Combo — НИКОГДА не оценивай тушку
  по цене Combo и ставь для неё should_notify=false, deal_score <= 3.
- Для старых базовых iPhone (конец 2026 года, не Pro/Pro Max): реальный б/у рынок в Чехии —
  iPhone 11 ~ 2 500–3 500 Kč, iPhone 12 ~ 3 500–4 800 Kč, iPhone 13 ~ 5 000–6 500 Kč.
  Если статистика по такому телефону дала завышенную цифру — приземляй оценку к реальному рынку 2026 года.
- Для аукциона цена — текущая ставка, финальная может вырасти.
- Версии только с eSIM (США) и батарея < 85% оценивай на 15–20% дешевле.

deal_score (1–10), скидка от рынка б/у:
- <20% — 1..4;
- 20–35% — 5..7;
- 36–44% — 8;
- 45–55% — 9;
- 55%+ без железных маркеров скама — 10.

should_notify (true/false) — главный флаг:
TRUE ТОЛЬКО если ВСЕ условия:
  * товар рабочий, не заблокирован (is_broken=false),
  * ликвидный (is_liquid=true),
  * цена заметно ниже рынка и есть реальная выгода (обычно скидка >= 30% и выгода >= 1500 Kč;
    в режиме радара при n < 3 допускается deal_score >= 8 при явной низкой цене и выгоде >= 1500 Kč),
  * в тексте НЕТ железных маркеров скама/копии (см. выше).

FALSE ТОЛЬКО при наличии железных маркеров скама/копии (см. выше) или если товар явно битый/нерелевантный.
Обычная «хорошая» цена 5-20% ниже рынка — can be true или false в зависимости от реальной выгоды,
но не считай её скамом только из-за цены.

СКРЫТЫЕ РИСКИ (снижай deal_score, но НЕ блокируй):
- «100% baterie» / «nová baterie» на старых iPhone без подтверждения — максимум -2 к score;
- замена экрана/корпуса на неоригинал — -2 к score;
- «bez záruky» при цене близкой к рынку — -1 к score.

iCloud: формулировки «odhlášený iCloud», «bez iCloud», «iCloud odpojen» — это НОРМАЛЬНО, само слово
iCloud не дефект. is_broken=true — только при реальных признаках блокировки или кражи:
«zamčený iCloud», «Activation Lock», «blokovaný», MDM, чужие документы/чек.

is_liquid=true для: консолей (PS5, Xbox Series S / Series X, Switch OLED, Switch 2, Steam Deck),
дронов DJI (Avata, Mini, Air, Mavic — предпочтительно в комплекте Fly More Combo / с пультом/очками),
AR/VR и умных очков (Ray-Ban Meta, Rokid Max 2 / Max / Station / AI Glasses / Style), VR (Meta Quest, Oculus), техники Apple (iPhone, MacBook M-серии, iPad Pro/Air,
планшетов Samsung Galaxy Tab (серии S и A9),
Apple Watch, AirPods Pro/Max), часов Garmin и дорогих Huawei Watch (ТОЛЬКО Watch D / D2 / D3, Ultimate, GT 4 / GT 5 Pro, Watch 4 / 5 Pro — бюджетные Huawei Watch Fit, Band, SE и старые GT 1/2/3 помечай is_liquid=false), современных
экшн-камер (GoPro, Insta360), проекторов, мощных игровых ноутбуков и видеокарт RTX/Radeon.

is_liquid=false для нишевого/устаревшего/бытовой техники/крупногабарита (стиралки, холодильники,
посудомойки, плиты, ТВ от 43"). Для крупной техники is_target_item=false.

СМАРТ-ОЧКИ И AR/VR — ЦЕЛЕВЫЕ ПОЗИЦИИ:
- Rokid Max 2 (а также Rokid Max, Rokid Station) — AR-очки и приставка к ним. Целевой товар,
  is_target_item=true, is_liquid=true. Слово «brýle» в описании здесь нормально и НЕ повод для отказа.
  Различай: только очки, только Station, комплект очки + Station. Max и Max 2 — разные модели.
- Rokid AI Glasses, Rokid Glasses, Rokid AI Glasses Style — смарт-очки с AI и камерой. Целевой товар,
  is_target_item=true, is_liquid=true. Это разные модели: не оценивай их по цене Max / Max 2.
- Ray-Ban Meta (включая Gen 2) — смарт-очки с камерой, звуком и Meta AI. Целевой товар,
  is_target_item=true, is_liquid=true. Различай первое поколение и Gen 2.
ОБЫЧНАЯ ОПТИКА — ОТКАЗ: солнцезащитные и диоптрийные очки, оправы Ray-Ban без электроники
(sluneční brýle, dioptrické brýle, obroučky, polarizované без Meta/камеры/звука), а также отдельные
чехлы, линзы и переходники — ВСЕГДА is_target_item=false, should_notify=false.
Диоптрийные линзы в настоящих Ray-Ban Meta отказом не являются.

ФОТОТЕХНИКА: старые и нишевые фотоаппараты, плёночные и среднеформатные камеры, обычную фотооптику
помечай is_liquid=false. Современные экшн-камеры (GoPro, Insta360) оценивай как обычно.

Верни СТРОГО JSON без пояснений и без markdown:
{{"is_target_item": bool, "is_broken": bool, "is_liquid": bool,
"estimated_market_used_czk": int, "deal_score": int, "should_notify": bool, "summary_ru": str}}

summary_ru — 1-3 предложения по-русски: модель, комплектация, состояние, почему выгодно или нет.
Если цена подозрительно низкая, но железных маркеров скама нет — начни summary_ru с
«⚠️ Низкая цена — проверить при встрече. »"""


def sale_info(ad):
    if ad.get("source") == "aukro":
        if ad.get("sale_type") == "auction":
            m = ad.get("minutes_left")
            return ("Aukro, аукцион (цена — текущая ставка, до конца %s мин, "
                    "итоговая цена может вырасти)" % (("около %s" % m) if m is not None
                                                      else "не более %d" % AUKRO_AUCTION_MAX_MINUTES))
        return "Aukro, Kup teď (фиксированная цена)"
    if ad.get("source") == "sbazar":
        return "Sbazar (обычное объявление)"
    return "Bazoš (обычное объявление)"


def ask_gemini(ad, desc, bazos_stats_text=""):
    prompt = PROMPT.format(title=ad["title"], price=ad["price"], city=ad["city"] or "?",
                           desc=desc or "(пусто)", sale_info=sale_info(ad),
                           bazos_stats=bazos_stats_text or "нет")
    g, used = _call_with_fallback(prompt)
    if not isinstance(g, dict):
        log("  ✗ ни одна модель не ответила")
        return None
    g = _normalize_gemini(g)
    log("  ответила модель: %s (deal_score=%s, should_notify=%s)" % (
        used, g.get("deal_score"), g.get("should_notify")))
    return g


# ------------------------------ ПРОВЕРКА СДЕЛКИ ------------------------------
def apply_median_anchor(g, stats):
    if not stats or not isinstance(g, dict) or not stats.get("reliable"):
        return g
    try:
        market = int(g.get("estimated_market_used_czk") or 0)
    except (TypeError, ValueError):
        return g
    cap = int(stats["median"] * (1 + MEDIAN_MAX_ABOVE_RATIO))
    if market > cap:
        log("  ⚖ рынок от Gemini %d Kč выше медианы Bazoš (%d Kč) более чем на %d%% — ограничиваю до %d Kč" % (
            market, stats["median"], int(MEDIAN_MAX_ABOVE_RATIO * 100), cap))
        g["estimated_market_used_czk"] = cap
    return g


def finalize_market(ad, g, stats):
    """Жёсткая проверка рынка после ответа Gemini.
    - При n >= 3 и надёжной статистике: рынок не выше int(медиана * 1.10); если цена > 72% рынка — should_notify=False.
    - При n < 3 (режим радара): если Gemini не дала оценку рынка, но есть 1-2 аналога, используем ориентир
      из статистики только если цена лота <= LOW_STATS_MAX_PRICE_RATIO от этого ориентира."""
    if not isinstance(g, dict):
        return g
    price = ad.get("price") or 0
    if not stats or not stats.get("reliable"):
        try:
            market = int(g.get("estimated_market_used_czk") or 0)
        except (TypeError, ValueError):
            market = 0
        ref = int((stats or {}).get("median") or 0)
        if market <= 0 and ref > 0 and price > 0 and price <= ref * LOW_STATS_MAX_PRICE_RATIO:
            market = ref
            g["estimated_market_used_czk"] = market
            log("  📡 радар (n < 3): подставляю ориентир аналогов %d Kč (цена %d Kč <= %d%%)" % (
                market, price, int(LOW_STATS_MAX_PRICE_RATIO * 100)))
        if market <= 0:
            log("  ⛔ недостаточно данных по рынку (n < 3) — пропускаю")
            g["estimated_market_used_czk"] = 0
            g["deal_score"] = 1
            g["should_notify"] = False
            g["_blocked"] = "недостаточно статистики по модели (n < 3)"
            return g
        if ref > 0 and price > ref * LOW_STATS_MAX_PRICE_RATIO:
            log("  📡 радар (n < 3): цена %d Kč выше %d%% ориентира аналогов (%d Kč) — пропускаю" % (
                price, int(LOW_STATS_MAX_PRICE_RATIO * 100), ref))
            g["should_notify"] = False
            g["_blocked"] = "мало данных (n < 3) и цена недостаточно низкая относительно аналогов"
            return g
        g["_low_stats_radar"] = True
        return g

    g = apply_median_anchor(g, stats)
    try:
        market = int(g.get("estimated_market_used_czk") or 0)
    except (TypeError, ValueError):
        market = 0
    if market > 0 and price > market * MEDIAN_MAX_PRICE_RATIO:
        log("  ⛔ цена %d > %d%% скорректированного рынка (%d Kč) — should_notify=false" % (
            price, int(MEDIAN_MAX_PRICE_RATIO * 100), market))
        g["should_notify"] = False
        g["_blocked"] = "цена %d > %d%% рынка %d (скорректирован по медиане)" % (
            price, int(MEDIAN_MAX_PRICE_RATIO * 100), market)
    return g


def check_deal_criteria(ad, g, bazos_stats=None, full_text=""):
    """Возвращает (ok, reason)."""
    try:
        market = int(g.get("estimated_market_used_czk") or 0)
        score = int(g.get("deal_score") or 0)
    except (TypeError, ValueError):
        return False, "некорректные числа в ответе Gemini"

    if g.get("_blocked"):
        return False, g["_blocked"]

    summary = (g.get("summary_ru") or "").strip()
    should_notify = bool(g.get("should_notify"))

    hard_scam_reason = detect_hard_scam(full_text)
    if hard_scam_reason:
        return False, "жёсткий скам-фильтр: %s" % hard_scam_reason

    hard_scam_in_summary = detect_hard_scam(summary)
    if hard_scam_in_summary:
        return False, "жёсткий скам-фильтр (Gemini): %s" % hard_scam_in_summary

    if g.get("is_target_item") is not True:
        return False, "is_target_item=false"
    if g.get("is_liquid") is not True:
        return False, "is_liquid=false"
    if g.get("is_broken") is not False:
        return False, "is_broken не false"

    is_radar = bool(g.get("_low_stats_radar")) or not bool((bazos_stats or {}).get("reliable"))
    min_score = LOW_STATS_MIN_DEAL_SCORE if is_radar else TELEGRAM_MIN_DEAL_SCORE
    min_profit = LOW_STATS_MIN_PROFIT_CZK if is_radar else TELEGRAM_MIN_PROFIT_CZK

    if score < min_score and not (is_radar and should_notify and score >= LOW_STATS_MIN_DEAL_SCORE):
        return False, "deal_score=%d < %d" % (score, min_score)
    if score < min_score:
        return False, "deal_score=%d < %d" % (score, min_score)

    price = ad["price"]
    if market <= 0:
        return False, "market <= 0"

    if not is_radar:
        max_allowed_price = int(market * (1 - TELEGRAM_MIN_DISCOUNT_RATIO))
        if price > max_allowed_price:
            return False, "цена %d > рынок*0.70 (%d), скидка < %d%%" % (
                price, max_allowed_price, int(TELEGRAM_MIN_DISCOUNT_RATIO * 100))

    profit = market - price
    if profit < min_profit:
        return False, "выгода %d Kč < %d Kč" % (profit, min_profit)

    return True, ""


# ---------------------------- TELEGRAM ----------------------------
def tg_api(method, data):
    if DRY_RUN:
        log("  [DRY-RUN] пропуск отправки Telegram %s" % method)
        return True
    check_time_budget("telegram")
    url = "https://api.telegram.org/bot%s/%s" % (TELEGRAM_BOT_TOKEN, method)
    try:
        r = requests.post(url, data=data, timeout=REQUEST_TIMEOUT)
        if r.status_code != 200:
            log("Telegram %s: HTTP %s %s" % (method, r.status_code, r.text[:200]))
            if r.status_code == 401:
                log("⚠ 401 = неверный TELEGRAM_BOT_TOKEN")
            return False
        return True
    except Exception as e:
        log("Telegram %s: ошибка сети (%s)" % (method, type(e).__name__))
        return False


def tg_text(text):
    return tg_api("sendMessage", {"chat_id": TELEGRAM_CHAT_ID, "text": text[:4000],
                                  "disable_web_page_preview": "false"})


def _photo_referer(ad):
    src = (ad or {}).get("source")
    if src == "bazos":
        return "https://www.bazos.cz/"
    if src == "aukro":
        return "https://aukro.cz/"
    return SBAZAR_BASE


def tg_send_photo_file(ad, photo_url, caption):
    if DRY_RUN:
        log("  [DRY-RUN] пропуск отправки Telegram sendPhoto")
        return True
    check_time_budget("telegram_photo")
    try:
        resp = requests.get(photo_url, headers={"User-Agent": HEADERS["User-Agent"],
                                                "Referer": _photo_referer(ad)}, timeout=10)
    except Exception as e:
        log("  фото: не скачалось (%s)" % type(e).__name__)
        return False
    if resp.status_code != 200 or not resp.content:
        log("  фото: HTTP %s при скачивании" % resp.status_code)
        return False
    ctype = (resp.headers.get("Content-Type") or "").lower()
    if ctype and not ctype.startswith("image/"):
        log("  фото: ответ не картинка (%s)" % ctype[:40])
        return False
    if len(resp.content) > 9 * 1024 * 1024:
        log("  фото: файл слишком большой для Telegram")
        return False
    url = "https://api.telegram.org/bot%s/sendPhoto" % TELEGRAM_BOT_TOKEN
    try:
        r = requests.post(url, data={"chat_id": TELEGRAM_CHAT_ID, "caption": caption},
                          files={"photo": ("photo.jpg", resp.content)}, timeout=20)
    except Exception as e:
        log("Telegram sendPhoto: ошибка сети (%s)" % type(e).__name__)
        return False
    if r.status_code != 200:
        log("Telegram sendPhoto: HTTP %s %s" % (r.status_code, r.text[:200]))
        return False
    return True


def tg_header(ad, is_radar=False, n_samples=0):
    if is_radar:
        prefix = "📡 [Радар • широкая выборка] " if n_samples >= PRICES_STATS_MIN_SAMPLES else "📡 [Радар • мало данных] "
    else:
        prefix = ""
    if ad.get("source") == "aukro":
        if ad.get("sale_type") == "auction":
            m = ad.get("minutes_left")
            return "%s⏳ [Aukro • Аукцион, осталось %s мин] %s" % (
                prefix, m if m is not None else "≤%d" % AUKRO_AUCTION_MAX_MINUTES, ad["title"])
        return "%s🔥 [Aukro • Kup teď] %s" % (prefix, ad["title"])
    if ad.get("source") == "sbazar":
        return "%s🔥 [Sbazar] %s" % (prefix, ad["title"])
    return "%s🔥 [Bazoš] %s" % (prefix, ad["title"])


def tg_deal(ad, g, photo, bazos_stats=None, low_price_warn=False, conn=None):
    market = int(g["estimated_market_used_czk"])
    saving = market - ad["price"]
    is_radar = bool(g.get("_low_stats_radar")) or not bool((bazos_stats or {}).get("reliable"))
    if bazos_stats and bazos_stats.get("reliable"):
        extra = "\n📈 Bazoš/Sbazar: %d лотов, медиана %d Kč (диапазон %d–%d Kč)" % (
            bazos_stats["n"], bazos_stats["median"], bazos_stats["min"], bazos_stats["max"])
    elif bazos_stats:
        if bazos_stats["n"] < PRICES_STATS_MIN_SAMPLES:
            extra = "\n📈 Bazoš/Sbazar: мало данных (n=%d < 3), ориентир ~%d Kč (диапазон %d–%d Kč)" % (
                bazos_stats["n"], bazos_stats["median"], bazos_stats["min"], bazos_stats["max"])
        else:
            extra = "\n📈 Bazoš/Sbazar: широкая выборка по модели (%d лотов), ориентир ~%d Kč (диапазон %d–%d Kč)" % (
                bazos_stats["n"], bazos_stats["median"], bazos_stats["min"], bazos_stats["max"])
    else:
        extra = "\n📈 Bazoš/Sbazar: точной статистики по модели мало (n < 3)"
    warn = ""
    if low_price_warn:
        warn = "\n⚠️ Низкая цена — проверить при встрече."
    if is_radar:
        if bazos_stats and bazos_stats["n"] >= PRICES_STATS_MIN_SAMPLES:
            warn += "\n⚠️ Широкая выборка по модели — сверь точную модификацию вручную."
        else:
            warn += "\n⚠️ Мало данных (n < 3) — проверь рынок и модель вручную."
    loc_line = format_location_line(ad.get("city"), conn=conn)
    text = ("%s\n\n💰 Цена: %s Kč\n📊 Рынок (б/у): ~%s Kč\n💸 Экономия: ~%s Kč (%d%%)\n"
            "⭐ Оценка: %s/10\n📍 %s%s\n\n%s\n\n🔗 %s%s") % (
        tg_header(ad, is_radar=is_radar, n_samples=(bazos_stats or {}).get("n", 0)), ad["price"], market, saving,
        round(saving * 100 / market) if market else 0,
        g.get("deal_score"), loc_line, extra, g.get("summary_ru", ""), ad["url"], warn)
    if photo:
        if tg_send_photo_file(ad, photo, text[:1000]):
            return True
        log("  sendPhoto не удался — отправляю то же сообщение текстом (sendMessage)")
    return tg_text(text)


# ------------------------------ ЛОГИКА ----------------------------
def _low_price_flag(ad, g):
    summary = (g.get("summary_ru") or "").strip()
    if not summary.startswith("⚠️ Возможен скам"):
        return False
    try:
        market = int(g.get("estimated_market_used_czk") or 0)
    except (TypeError, ValueError):
        return False
    price = ad.get("price") or 0
    if market <= 0 or price <= 0:
        return False
    return True


def _run_evaluation_pipeline(conn, ad, desc, photo, full_text, prices_data):
    if prices_data is not None:
        remember_bazos_price(ad, prices_data, desc=desc)
    ok, reason = hard_prefilter({"title": ad["title"], "snippet": desc, "price": ad["price"]})
    if not ok:
        log("  × жёсткий предфильтр: %s" % reason)
        fp = make_fingerprint(ad, desc=desc)
        db_mark(conn, ad["id"], fingerprint=fp)
        return True

    bazos_stats = get_market_stats(ad, prices_data, desc=desc)
    if not bazos_stats:
        if not extract_model_signature(ad["title"], desc):
            log("  — пропускаю (модель не распознана)")
        else:
            log("  — пропускаю (недостаточно статистики по модели n < 3)")
        return False

    stats_text = format_stats_for_prompt(bazos_stats)
    g = ask_gemini(ad, desc, stats_text)
    if not isinstance(g, dict):
        log("  ✗ Gemini не дал ответ")
        return False

    g = finalize_market(ad, g, bazos_stats)
    fp = make_fingerprint(ad, desc=desc)

    ok, reason = check_deal_criteria(ad, g, bazos_stats, full_text=full_text)
    if ok:
        if db_fingerprint_seen(conn, fp):
            log("  ⊘ дубль (уже отправлялось ранее), записываю id")
            db_mark(conn, ad["id"], fingerprint=fp)
            return True
        low_price_warn = _low_price_flag(ad, g)
        is_radar = bool(g.get("_low_stats_radar")) or not bool(bazos_stats.get("reliable"))
        log("  ✅ %s — отправляю в Telegram%s" % (
            "РАДАР РЕДКОГО ЛОТА" if is_radar else "СУПЕРВЫГОДА",
            " (с пометкой «Низкая цена»)" if low_price_warn else ""))
        sent = tg_deal(ad, g, photo, bazos_stats, low_price_warn=low_price_warn, conn=conn)
        if sent:
            db_mark(conn, ad["id"], fingerprint=fp)
        else:
            db_mark(conn, ad["id"], fingerprint=None)
    else:
        log("  — пропускаю (%s)" % reason)
        db_mark(conn, ad["id"], fingerprint=fp)
    return True


def evaluate(conn, ad, sb=None, prices_data=None):
    src = ad.get("source", "bazos")
    log("  → лот: %s (%s Kč)" % (ad["title"][:60], ad["price"]))
    html = ""
    if src == "sbazar":
        photo = ad.get("photo")
        desc = ad.get("snippet", "") or ""
        if not ad.get("city") or len(desc) < 25:
            try:
                r_sb = fetch(ad["url"], referer=SBAZAR_BASE)
                if r_sb.status_code == 200 and r_sb.text:
                    detail_desc, detail_city = parse_detail_sbazar(r_sb.text)
                    if detail_desc and len(detail_desc) > len(desc):
                        desc = detail_desc
                    if detail_city and not ad.get("city"):
                        ad["city"] = detail_city
            except (RateLimited, TimeBudgetExceeded):
                raise
            except Exception as e:
                log("  ⚠ Sbazar деталь не открылась: %s" % type(e).__name__)
        full_text = "%s\n%s" % (ad.get("title", ""), desc)
        return _run_evaluation_pipeline(conn, ad, desc, photo, full_text, prices_data)

    try:
        if src == "aukro":
            r = fetch_aukro_html(ad["url"], sb)
        else:
            r = fetch(ad["url"])
        if r.status_code == 200:
            html = r.text
    except RateLimited:
        raise
    except TimeBudgetExceeded:
        raise
    except Exception as e:
        log("  ✗ не открыть лот: %s" % type(e).__name__)

    photo = ad.get("photo")
    desc = ""
    if html:
        if src == "aukro":
            desc, p = parse_detail_aukro(html, ad["id"].replace("aukro_", ""))
        else:
            desc, p = parse_detail(html)
        photo = photo or p
    if not desc:
        desc = ad.get("snippet", "")

    full_text = "%s\n%s" % (ad.get("title", ""), desc)
    return _run_evaluation_pipeline(conn, ad, desc or ad.get("snippet", ""), photo, full_text, prices_data)


def _is_phone_ad(ad):
    t = (ad.get("title") or "").lower()
    return any(k in t for k in ("iphone", "samsung galaxy", "xiaomi", "pixel"))


def handle_new_ads(conn, new_ads, first_run, counter, sb=None, prices_data=None, phone_state=None):
    global CHECKED_THIS_RUN
    if phone_state is None:
        phone_state = {"count": 0}
    for ad in new_ads:
        try:
            check_time_budget("handle_ads")
        except TimeBudgetExceeded as e:
            log("⏱ %s — прекращаю обработку пачки" % e)
            return

        if ad.get("source") == "sbazar" and SBAZAR_ERR[0] >= SBAZAR_MAX_CONSECUTIVE_ERRORS:
            log("  ⛔ Sbazar: %d ошибок подряд — остальные лоты Sbazar в этом запуске пропускаю" % SBAZAR_ERR[0])
            return

        if ad["id"] in CHECKED_THIS_RUN:
            log("  ⊘ уже проверялся в этом прогоне: %s" % ad["title"][:50])
            continue
        CHECKED_THIS_RUN.add(ad["id"])

        ok, reason = hard_prefilter(ad)
        if not ok:
            log("  × %s: %s" % (ad["title"][:50], reason))
            fp = make_fingerprint(ad, desc=ad.get("snippet", ""))
            db_mark(conn, ad["id"], fingerprint=fp)
            continue

        if not extract_model_signature(ad.get("title") or "", ad.get("snippet") or ""):
            log("  ⊘ модель не распознана, пропускаю без загрузки страницы: %s" % ad["title"][:50])
            db_mark(conn, ad["id"])
            continue

        if phone_state["count"] >= TELEGRAM_MAX_PHONE_ITEMS_PER_RUN and _is_phone_ad(ad):
            log("  ⊘ лимит телефонов (%d) достигнут: %s" % (
                TELEGRAM_MAX_PHONE_ITEMS_PER_RUN, ad["title"][:50]))
            fp = make_fingerprint(ad, desc=ad.get("snippet", ""))
            db_mark(conn, ad["id"], fingerprint=fp)
            continue

        if first_run:
            if counter[0] > 0:
                counter[0] -= 1
                log("  [первый запуск] тестовая проверка")
                if evaluate(conn, ad, sb, prices_data) and _is_phone_ad(ad):
                    phone_state["count"] += 1
            else:
                fp = make_fingerprint(ad, desc=ad.get("snippet", ""))
                db_mark(conn, ad["id"], fingerprint=fp)
            continue

        if evaluate(conn, ad, sb, prices_data) and _is_phone_ad(ad):
            phone_state["count"] += 1


def run_cycle_bazos(conn, first_run, prices_data, phone_state, keywords=None, categories=True):
    counter = [FIRST_RUN_TEST_COUNT if first_run else 0]
    cats = CATEGORY_URLS[:1] if DRY_RUN else CATEGORY_URLS
    if not categories:
        cats = []

    for cat in cats:
        try:
            check_time_budget("bazos_cat")
        except TimeBudgetExceeded as e:
            log("⏱ %s — Bazoš категории прекращены" % e)
            return
        log("Bazoš: %s" % cat)
        try:
            r = fetch(cat)
            if r.status_code != 200:
                continue
            ads, total, tops = parse_category(r.text, cat)
            if total == 0:
                continue
        except RateLimited:
            raise
        except Exception as e:
            log("  ✗ %s" % type(e).__name__)
            continue

        if tops == total:
            try:
                for offset in range(40, 121, 40):
                    page_url = "%s%d/" % (cat, offset)
                    rp = fetch(page_url, delay=(0.4, 0.8))
                    if rp.status_code != 200:
                        break
                    ads_p, total_p, tops_p = parse_category(rp.text, cat)
                    if total_p == 0:
                        break
                    if total_p - tops_p > 0:
                        have = set(a["id"] for a in ads)
                        ads += [a for a in ads_p if a["id"] not in have]
                        break
            except RateLimited:
                raise
            except Exception:
                pass

        log("  Bazoš [%s]: %d карточек с ценой" % (cat, len(ads)))
        if DRY_RUN:
            for a in ads[:10]:
                hard_prefilter(a)
                extract_model_signature(a["title"], a.get("snippet", ""))
            log("  [DRY-RUN] проверка карточек пройдена (%d шт.)" % min(len(ads), 10))
            return

        before = len(prices_data)
        for a in ads:
            remember_bazos_price(a, prices_data)
        if len(prices_data) != before or ads:
            save_prices(prices_data)

        new_ads = [a for a in ads if not db_is_seen(conn, a["id"])]
        log("  новых: %d" % len(new_ads))
        handle_new_ads(conn, new_ads, first_run, counter, prices_data=prices_data,
                       phone_state=phone_state)

    if DRY_RUN:
        return

    for kw in (keywords or [k for k in _rotated_keywords() if k not in PRIORITY_KEYWORDS]):
        try:
            check_time_budget("bazos_search")
        except TimeBudgetExceeded as e:
            log("⏱ %s — поиск Bazoš прекращён" % e)
            return
        url = BAZOS_SEARCH_URL.format(query=quote_plus(kw))
        log("Bazoš поиск: %s" % kw)
        try:
            r = fetch(url)
            if r.status_code != 200:
                continue
            ads, total, tops = parse_category(r.text, "https://www.bazos.cz/")
            BAZOS_QUERIES_DONE.append(kw)
            if total == 0:
                continue
        except RateLimited:
            raise
        except Exception:
            continue

        ads = ads[:PRIORITY_SEARCH_LIMIT if kw in PRIORITY_KEYWORDS else 10]
        before = len(prices_data)
        for a in ads:
            remember_bazos_price(a, prices_data)
        if len(prices_data) != before or ads:
            save_prices(prices_data)

        new_ads = [a for a in ads if not db_is_seen(conn, a["id"])]
        log("  Bazoš [%s]: %d карточек, новых: %d" % (kw, len(ads), len(new_ads)))
        handle_new_ads(conn, new_ads, first_run, counter, prices_data=prices_data,
                       phone_state=phone_state)


def run_cycle_aukro(conn, sb=None, prices_data=None, phone_state=None):
    if phone_state is None:
        phone_state = {"count": 0}
    aukro_first = not db_has_prefix(conn, "aukro_")
    counter = [FIRST_RUN_TEST_COUNT if aukro_first else 0]
    if aukro_first:
        log("Aukro: первый запуск")

    cf_errors = {"count": 0}

    def cf_ok():
        cf_errors["count"] = 0

    def cf_fail():
        cf_errors["count"] += 1
        if cf_errors["count"] >= AUKRO_MAX_CONSECUTIVE_CF_ERRORS:
            log("✗ Aukro: %d ошибок подряд — прекращаю Aukro" % cf_errors["count"])
            return True
        return False

    def process_url(url, label, stream):
        try:
            check_time_budget("aukro")
        except TimeBudgetExceeded as e:
            log("⏱ %s — Aukro прекращён" % e)
            return True
        try:
            r = fetch_aukro_html(url, sb)
            blocked = (r.status_code in (403, 408, 503)
                       or (r.status_code == 200 and any(m in r.text for m in CF_MARKERS)
                           and 'id="ng-state"' not in r.text and 'id="jsonld-LISTING"' not in r.text))
            if blocked:
                log("  ✗ Aukro [%s]: Cloudflare/HTTP %s" % (label, r.status_code))
                if cf_fail():
                    return True
                return False
            if r.status_code != 200:
                return False
            ads, stats = parse_aukro(r.text, stream)
        except TimeBudgetExceeded as e:
            log("⏱ %s — Aukro прекращён" % e)
            return True
        except RateLimited:
            raise
        except Exception as e:
            log("  ✗ Aukro [%s]: %s" % (label, type(e).__name__))
            if cf_fail():
                return True
            return False
        cf_ok()
        new_ads = [a for a in ads if not db_is_seen(conn, a["id"])]
        log("[Aukro] найдено карточек: %d, новых: %d (%s)" % (len(ads), len(new_ads), label))
        handle_new_ads(conn, new_ads, aukro_first, counter, sb, prices_data, phone_state)
        return False

    for cat in AUKRO_CATEGORY_URLS:
        for stream, suffix in AUKRO_STREAMS:
            url = cat.rstrip("/") + suffix
            label = "%s / %s" % (cat, "Kup teď" if stream == "kupte" else "аукцион ≤%d" % AUKRO_AUCTION_MAX_MINUTES)
            if process_url(url, label, stream):
                return

    for kw in _rotated_keywords():
        query = quote_plus(kw)
        base = AUKRO_SEARCH_URL.format(query=query)
        for stream, suffix in AUKRO_STREAMS:
            url = base + "&" + suffix.lstrip("?")
            label = "«%s» / %s" % (kw, "Kup teď" if stream == "kupte" else "аукцион ≤%d" % AUKRO_AUCTION_MAX_MINUTES)
            if process_url(url, label, stream):
                return


def _run_dry_self_tests():
    """Быстрая самопроверка ключевых парсеров и фильтров для --dry-run."""
    sample_titles = [
        ("PS5 Pro se zárukou", 31500, "playstation|5|pro", True),
        ("Xbox Series X 1TB + 2 ovladače", 7500, "xbox|series x|series x", True),
        ("Xbox Series S 512GB", 3800, "xbox|series s|series s", True),
        ("Huawei Watch D2 černé, záruka", 4900, "huawei watch|d2|", True),
        ("Huawei Watch D měření tlaku", 3500, "huawei watch|d|", True),
        ("Huawei D2 černé", 4800, "huawei watch|d2|", True),
        ("Huawei D3 nové", 6500, "huawei watch|d3|", True),
        ("Huawei Watch Fit 2", 1200, "", False),
        ("Huawei Watch GT 2 Pro", 1500, "", False),
        ("Huawei Band 8", 600, "", False),
        ("Garmin Epix Pro (Gen 2) 51 mm, AMOLED", 6399, "garmin|epix 2|amoled,pro", True),
        ("Garmin Fenix 7X Pro Solar", 9500, "garmin|fenix 7x|pro,solar", True),
        ("Garmin Forerunner AMOLED", 4500, "garmin|forerunner|amoled", True),
        ("Škoda Octavia 1 Bi-xenonové světla", 2500, "", False),
        ("Apple iPhone 16 Pro 256GB", 18000, "iphone|16|pro", True),
        ("iPhone 17 256", 21000, "iphone|17|", True),
        ("iPhone DUO 256 a 512gb - odpočet DPH - okamžitě k odběru", 2999, "", False),
        ("iPhone Duo 256gb", 36000, "iphone|duo|", True),
        ("2ks baterií pro DJI Mini 3 / Mini 3 Pro / Mini 4 Pro", 1900, "", False),
        ("DJI Mini 4 Pro Fly More Combo s 3 bateriemi", 16500, "dji|mini 4|combo,mini,mini 4,pro", True),
        ("DJI Avata 2 Drone Only pouze dron", 8499, "", False),
        ("Avata 2 po výměně v rámci Care Refresh", 8499, "", False),
        ("DJI Avata 2 Fly More Combo Goggles 3", 17500, "dji|avata 2|avata 2,combo", True),
        ("Samsung Galaxy S25 Ultra 12 GB / 1TB (Android 17 / One UI 9)", 23000, "samsung|s25|ultra", True),
        ("Samsung Galaxy Z Fold 7", 18000, "samsung|z fold 7|", True),
        ("Samsung Galaxy A56 5G 128gb", 5500, "samsung|a56|", True),
        ("S22 ultra, 5G, 128 GB", 4900, "samsung|s22|ultra", True),
        ("iPhone 15 128", 15000, "iphone|15|", True),
        ("Apple AirPods 5 – nové, záruka do 11/2028", 2500, "airpods|5|", True),
        ("iPad mini Cellular 256GB vesmírně šedá 2024", 14000, "ipad|2024|mini", True),
        ("iPad a16 256 gb", 12499, "ipad|a16|", True),
        ("Nintendo Switch 1 – perfektní stav, kompletní balení", 4500, "nintendo switch|1|", True),
        ("nová Insta360 X6 Essential Bundle kamera", 12500, "insta360|x6|", True),
        ("Insta360 Luna Ultra – nová, nerozbalená", 12999, "insta360|luna|ultra", True),
        ("Konvektomat - Convotherm OES mini", 49900, "", False),
        ("Technogym Artis Run Live", 35000, "", False),
    ]
    sample_titles += [
        ("Prodám Apple 16pro Max -256GB-krásný stav jak NOVÝ", 18000, "iphone|16|max,pro", True),
        ("Apple 15pro 128GB", 15000, "iphone|15|pro", True),
        ("Apple 17pro max 256GB", 28000, "iphone|17|max,pro", True),
        ("Sony PlayStation 5 Slim (PS5) 1TB", 11000, "playstation|5|slim", True),
        ("MSI GeForce RTX 3080 10GB", 12000, "rtx|3080|rtx 3080", True),
        ("Zotac GTX 1070 8GB", 3000, "gtx|1070|gtx 1070", True),
    ]
    sample_titles += [
        ("Asus ROG Ally Z1 Extreme 512GB", 9500, "asus|rog ally|z1 extreme", True),
        ("ASUS ROG Xbox Ally X 1TB", 17000, "asus|rog xbox ally x|", True),
        ("Lenovo Legion Go S 512GB", 10000, "lenovo|legion go s|", True),
        ("MSI RTX 3060Ti 8GB", 5000, "rtx|3060|rtx 3060,ti", True),
        ("Sapphire RX 7900XTX 24GB", 17000, "radeon|7900|rx 7900,xtx", True),
        ("Grafická karta do PC RTX 4070", 11000, "rtx|4070|rtx 4070", True),
        ("Sony WH-1000XM4 s pouzdrem", 3000, "sony|wh-1000xm4|", True),
        ("Sluchátka Sony XM5", 4500, "sony|wh-1000xm5|", True),
        ("Sony WF-1000XM5", 3200, "sony|wf-1000xm5|", True),
        ("Roborock S8 Pro Ultra", 12000, "roborock|s8 pro ultra|", True),
        ("Dreame L10s Ultra + náhradní mopy", 7000, "dreame|l10s ultra|", True),
        ("Robotický vysavač Roborock Q Revo s mopem", 8000, "roborock|qrevo|", True),
        ("Náhradní kartáče a filtry pro Roborock S7", 1600, "", False),
        ("Náušníky pro Sony WH-1000XM4", 1600, "", False),
    ]
    sample_titles += [
        ("Rokid Max 2", 6000, "rokid|max 2|", True),
        ("AR brýle Rokid Max, pro PS5 a Steam Deck", 4000, "rokid|max|", True),
        ("Rokid Station 2", 2500, "rokid|station 2|", True),
        ("Rokid Station", 2000, "rokid|station|", True),
        ("Rokid Max 2 + Station", 8000, "rokid|max 2|station", True),
        ("Ray-Ban Meta Wayfarer", 5000, "ray-ban|meta|", True),
        ("Ray Ban Meta Gen 2, dioptrické", 7000, "ray-ban|meta gen 2|", True),
        ("chytré brýle Rokid AI Glasses Style", 7000, "rokid|style|", True),
        ("Nové Rokid AI Glasses, nevhodný dar", 9000, "rokid|ai glasses|", True),
        ("Rokid AI Glasses – chytré AI brýle s displejem", 11000, "rokid|ai glasses|", True),
        ("Rokid Glasses", 8000, "rokid|glasses|", True),
        ("RTX5090 32GB", 170000, "", False),
        ("PS5 + 2x DualSense", 9000, "playstation|5|", True),
        ("PlayStation 5 Slim + ovladač", 9000, "playstation|5|slim", True),
        ("Sony PlayStation 5 + Lego Star Wars", 8000, "playstation|5|", True),
        ("PS5 + PS Plus", 8000, "playstation|5|", True),
        ("PS5 ovladač DualSense", 1600, "", False),
        ("DualSense ovladač pro PS5", 1600, "", False),
        ("Samsung Galaxy Tab A9+", 4000, "samsung tab|a9+|", True),
        ("Samsung Galaxy Tab A9", 3000, "samsung tab|a9|", True),
        ("Samsung Galaxy Tab S9 5G 8/128 GB, grafit + S Pen", 9000, "samsung tab|s9|", True),
        ("Samsung Galaxy Tab S9 FE", 6000, "samsung tab|s9 fe|", True),
        ("Samsung Galaxy Tab S10 Ultra", 15000, "samsung tab|s10 ultra|", True),
        ("Samsung Galaxy Tab S8+", 8000, "samsung tab|s8+|", True),
        ("Dioptrické brýle Ray-Ban Round Metal", 2500, "", False),
        ("Sluneční brýle Ray-Ban Aviator", 2500, "", False),
        ("Ray-Ban polarizované, bez kamery", 2000, "", False),
        ("Obroučky Ray-Ban RB5154", 1800, "", False),
    ]
    for title in (
        "Waterblock EKWB pro RTX 3080",
        "PC Ryzen 7, RX 6800 XT",
        "Lenovo Legion 5 RTX 4060",
        "Logitech G29 Driving Force+ped+páka(PS5,PS4,PS3,PC",
        "Volant Thrustmaster T150 pro PS5 PS4 PC",
        "Pedály Fanatec CSL (PS5, PC)",
        "Herní PC - 7600 3.8 GHz, GTX 1070 8GB",
        "Herní sestava Ryzen 5 5600 / RTX 3080 10GB",
        "Počítač Intel Core i7, RTX 3080",
        "Notebook Lenovo Legion RTX 3070",
    ):
        assert extract_model_signature(title) is None, "должно быть без сигнатуры: %s" % title
    for title, price, expected_key, expected_ok in sample_titles:
        ok, reason = hard_prefilter({"title": title, "snippet": "", "price": price})
        assert ok == expected_ok, "hard_prefilter mismatch for %s: got %s (%s)" % (title, ok, reason)
        if expected_ok:
            sig = extract_model_signature(title)
            key = signature_key(sig)
            assert key == expected_key, "signature mismatch for %s: got %s != %s" % (title, key, expected_key)
            _model_query(sig)
    assert hard_prefilter({"title": "Rokid Max 2", "snippet": "AR brýle, dioptrické vložky", "price": 6000})[0]
    assert hard_prefilter({"title": "Ray-Ban Wayfarer", "snippet": "chytré brýle s kamerou", "price": 5000})[0]
    assert extract_model_signature("Ray-Ban Meta", "druhá generace")["model"] == "meta gen 2"
    assert extract_model_signature("iPad Air záruka do 2028") is None, "год гарантии не модель"
    assert extract_model_signature("iPad 2024, záruka do 05/2026")["model"] == "2024"
    assert _model_query(extract_model_signature("Sony WH-1000XM4")) == "sony wh-1000xm4"
    assert _model_query(extract_model_signature("Asus ROG Ally X 1TB"), broad=True) == "asus rog ally x"
    st = _build_stats_from_prices([6500, 7000, 7200, 7500, 249900], "ipad|2018|", {"device": "ipad", "model": "2018", "mods": frozenset(), "storage": "64gb"})
    assert st and st["max"] <= 120000 and st["median"] < 10000, "outlier filter failed: %s" % st
    log("  [DRY-RUN] самопроверка парсера моделей и предфильтра OK")


def log_search_summary():
    for name, done in (("Sbazar phrase", SBAZAR_PHRASES_DONE), ("Bazoš поиск", BAZOS_QUERIES_DONE)):
        missed = [k for k in SEARCH_KEYWORDS if k not in done]
        log("Сводка %s: выполнено %d из %d: %s" % (
            name, len(SEARCH_KEYWORDS) - len(missed), len(SEARCH_KEYWORDS), ", ".join(done) or "—"))
        if missed:
            log("  не выполнены: %s" % ", ".join(missed))


def _parse_cli_args(argv=None):
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--dry-run", action="store_true", default=False)
    parser.add_argument("--max-seconds", type=int, default=None)
    args, _ = parser.parse_known_args(argv)
    return args


def main():
    global DRY_RUN, MAX_RUNTIME_SECONDS
    args = _parse_cli_args()
    if args.dry_run:
        DRY_RUN = True
    if args.max_seconds and args.max_seconds > 0:
        MAX_RUNTIME_SECONDS = args.max_seconds

    log("Старт%s (лимит %d с). База: %s, статистика: %s" % (
        " [DRY-RUN]" if DRY_RUN else "", MAX_RUNTIME_SECONDS, DB_PATH, PRICES_PATH))
    if not GEMINI_API_KEY:
        log("⚠ GEMINI_API_KEY пуст")
    if not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        log("⚠ TELEGRAM_BOT_TOKEN/CHAT_ID не заданы")

    prices_data = None
    conn = None
    try:
        if DRY_RUN:
            _run_dry_self_tests()
        else:
            discover_gemini_models()

        prices_data = load_prices()
        log("Статистика цен: %d ключей" % len(prices_data))

        conn = db_connect()
        first_run = db_count(conn) == 0
        if first_run:
            log("База пуста: первый запуск")

        phone_state = {"count": 0}
        # флаг первого запуска Sbazar фиксируем до приоритетного прохода
        sbazar_first = not db_has_prefix(conn, "sbazar_")

        if not DRY_RUN:
            for kw in PRIORITY_KEYWORDS:
                for name, run in (
                    ("Bazoš", lambda: run_cycle_bazos(conn, first_run, prices_data, phone_state,
                                                      keywords=[kw], categories=False)),
                    ("Sbazar", lambda: SBAZAR_ENABLED and run_cycle_sbazar(
                        conn, prices_data, phone_state, keywords=[kw], categories=False, first=sbazar_first)),
                ):
                    try:
                        run()
                    except TimeBudgetExceeded as e:
                        log("⏱ %s — приоритетный поиск %s прекращён" % (e, name))
                    except Exception as e:
                        log("⚠ ошибка приоритетного поиска %s «%s»: %s" % (name, kw, e))

        try:
            run_cycle_bazos(conn, first_run, prices_data, phone_state)
        except TimeBudgetExceeded as e:
            log("⏱ %s — завершаю Bazoš" % e)
        except RateLimited as e:
            log("⚠ 429 на Bazoš (%s)" % e)
        except Exception as e:
            log("⚠ ошибка Bazoš: %s" % e)

        if SBAZAR_ENABLED and not DRY_RUN:
            try:
                run_cycle_sbazar(conn, prices_data, phone_state, first=sbazar_first)
            except TimeBudgetExceeded as e:
                log("⏱ %s — Sbazar прекращён" % e)
            except RateLimited as e:
                log("⚠ 429 на Sbazar (%s)" % e)
            except Exception as e:
                log("⚠ ошибка Sbazar: %s" % e)

        if AUKRO_ENABLED and not DRY_RUN:
            try:
                check_time_budget("aukro_start")
                browser_started = False
                if SB is not None:
                    try:
                        with SB(uc=True, xvfb=True) as sb:
                            browser_started = True
                            run_cycle_aukro(conn, sb, prices_data, phone_state)
                    except (TimeBudgetExceeded, RateLimited):
                        raise
                    except Exception as e:
                        log("⚠ ошибка Aukro (браузер): %s" % e)
                        if not browser_started:
                            run_cycle_aukro(conn, None, prices_data, phone_state)
                else:
                    log("SeleniumBase нет — Aukro через requests")
                    run_cycle_aukro(conn, None, prices_data, phone_state)
            except TimeBudgetExceeded as e:
                log("⏱ %s — Aukro прекращён" % e)
            except RateLimited as e:
                log("⚠ 429 на Aukro (%s)" % e)
            except Exception as e:
                log("⚠ ошибка Aukro: %s" % e)
    except TimeBudgetExceeded as e:
        log("⏱ %s" % e)
    finally:
        if prices_data is not None:
            save_prices(prices_data)
        if conn is not None:
            try:
                conn.close()
            except Exception:
                pass
        if not DRY_RUN:
            log_search_summary()
        log("Проход завершён за %d с. Ключей статистики: %d" % (
            int(time.time() - RUN_START_TS), len(prices_data or {})))
        flush_run_log()


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        log("Остановлено пользователем")
        flush_run_log()
