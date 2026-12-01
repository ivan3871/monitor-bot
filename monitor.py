#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
monitor.py — мониторинг Bazoš.cz и Aukro.cz + оценка через Gemini + уведомления в Telegram.
Зависимости: requests, beautifulsoup4 (парсер html.parser). Всё остальное — стандартная библиотека.
Запуск (a-Shell):  pip install requests beautifulsoup4   затем   python monitor.py
"""

import hashlib
import json
import os
import random
import re
import sqlite3
import statistics
import time
from datetime import datetime, timezone
from urllib.parse import urljoin, urlparse

import requests
from bs4 import BeautifulSoup

try:
    from seleniumbase import SB
except ImportError:
    SB = None

# ============================ НАСТРОЙКИ ============================
CATEGORY_URLS = ["https://elektro.bazos.cz/", "https://mobil.bazos.cz/", "https://pc.bazos.cz/", "https://foto.bazos.cz/"]
MIN_PRICE_CZK = 1500
STOP_WORDS = ["koupím", "poptávka", "sháním", "na náhradní díly", "na díly", "nefunkční", "jen obal", "pouze obal", "jen krabice", "prázdná krabice", "kryt"]
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()

GEMINI_MODEL_PREFERRED = "gemini-3.5-flash-lite"
GEMINI_MODEL_PREFIXES = ("gemini-",)
GEMINI_MODEL_EXCLUDE_SUBSTRINGS = ("tts", "transcribe", "live", "embedding", "imagen", "veo")
GEMINI_MODEL_BLACKLIST = set()

ESCALATE_SCORE = 8

TELEGRAM_MIN_DEAL_SCORE = 8
TELEGRAM_MIN_PROFIT_CZK = 1200
TELEGRAM_MIN_DISCOUNT_RATIO = 0.15

_MODEL_LIST_CACHE = None
_MODEL_ORDER = None
_ESCALATION_MODEL = None
_MODEL_COOLDOWN = {}

TELEGRAM_BOT_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
CHECK_INTERVAL_SEC = 120
RUN_ONCE = False

# --- Aukro.cz ---
AUKRO_ENABLED = True
AUKRO_CATEGORY_URLS = [
    "https://aukro.cz/mobilni-telefony",
    "https://aukro.cz/pocitace-a-hry",
    "https://aukro.cz/foto",
    "https://aukro.cz/elektronika",
]
AUKRO_STREAMS = [
    ("kupte", "?sort=startingTime:desc&buyNow=true"),
    ("auction", "?sort=endingTime:asc&auction=true"),
]
AUKRO_AUCTION_MAX_MINUTES = 120

# --- Предфильтр по названию ---
USE_LIQUID_PREFILTER = True
LIQUID_KEYWORDS = [
    "playstation", "ps5", "ps4", "ps 5", "ps 4", "xbox", "nintendo", "switch", "steam deck", "konzol",
    "dji", "mavic", "avata", "fpv", "dron", "drone",
    "iphone", "macbook", "ipad", "apple", "airpods", "watch", "mac mini", "imac",
    "sony", "canon", "nikon", "fuji", "gopro", "insta360", "lumix", "objektiv", "fotoaparát", "fotoaparat", "kamera",
    "rtx", "gtx", "radeon", "geforce", "nvidia", "grafick", "herní", "gaming", "notebook", "laptop",
]
# ===================================================================

# --- Статистика цен Bazoš ---
PRICES_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bazos_prices.json")
PRICES_MAX_PER_KEY = 40
PRICES_MAX_KEYS = 5000
PRICES_STATS_MIN_SAMPLES = 3
# ===================================================================

DB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bazos_seen.db")
GEMINI_URL = ("https://generativelanguage.googleapis.com/v1beta/models/"
              "{model}:generateContent")
GEMINI_LIST_URL = "https://generativelanguage.googleapis.com/v1beta/models"
RATE_LIMIT_PAUSE_SEC = 300
FIRST_RUN_TEST_COUNT = 2

# Отпечаток дублей: сколько дней считаем дубль «свежим» и в пределах какого окна искать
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
# Эмодзи и невидимые символы — вычищаем перед хэшированием отпечатка
_NON_TEXT_RE = re.compile(
    "[" "\U0001F300-\U0001FAFF" "\U00002600-\U000027BF" "\U0001F000-\U0001F0FF" "\uFE0F\u200B-\u200F\u2060" "]+",
    flags=re.UNICODE,
)


class RateLimited(Exception):
    """Сервер ответил 429."""


def log(msg):
    print("[%s] %s" % (datetime.now().strftime("%H:%M:%S"), msg), flush=True)


def pause():
    time.sleep(random.uniform(2.5, 5.0))


# ------------------------------ БАЗА ------------------------------
def db_connect():
    conn = sqlite3.connect(DB_PATH)
    conn.execute("""
        CREATE TABLE IF NOT EXISTS seen (
            id TEXT PRIMARY KEY,
            ts INTEGER,
            fingerprint TEXT,
            fp_ts INTEGER
        )
    """)
    # для старых баз без колонок — добавим
    cols = {r[1] for r in conn.execute("PRAGMA table_info(seen)")}
    if "fingerprint" not in cols:
        conn.execute("ALTER TABLE seen ADD COLUMN fingerprint TEXT")
    if "fp_ts" not in cols:
        conn.execute("ALTER TABLE seen ADD COLUMN fp_ts INTEGER")
    conn.execute("CREATE INDEX IF NOT EXISTS idx_seen_fp ON seen(fingerprint)")
    conn.commit()
    return conn


def db_count(conn):
    return conn.execute("SELECT COUNT(*) FROM seen").fetchone()[0]


def db_has_prefix(conn, prefix):
    return conn.execute("SELECT 1 FROM seen WHERE id LIKE ? LIMIT 1", (prefix + "%",)).fetchone() is not None


def db_is_seen(conn, ad_id):
    return conn.execute("SELECT 1 FROM seen WHERE id=?", (ad_id,)).fetchone() is not None


def db_fingerprint_seen(conn, fp):
    """True, если такой fingerprint встречался за последние FINGERPRINT_WINDOW_DAYS."""
    if not fp:
        return False
    cutoff = int(time.time()) - FINGERPRINT_WINDOW_DAYS * 86400
    row = conn.execute(
        "SELECT 1 FROM seen WHERE fingerprint=? AND fp_ts>=? LIMIT 1", (fp, cutoff)
    ).fetchone()
    return row is not None


def db_mark(conn, ad_id, fingerprint=None):
    """Пишет запись СРАЗУ с commit (чтобы упавший процесс не потерял уже обработанные лоты).
    Если запись с таким id уже есть — обновляем fingerprint/fp_ts, если он новый."""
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


# ---------------------------- ОТПЕЧАТОК ---------------------------
def _normalize_text(s):
    """Нижний регистр, без эмодзи, без лишних пробелов и пунктуации."""
    if not s:
        return ""
    s = _NON_TEXT_RE.sub(" ", s)
    s = s.lower()
    s = re.sub(r"[^\w\s]+", " ", s, flags=re.UNICODE)
    s = re.sub(r"\s+", " ", s).strip()
    return s


def make_fingerprint(ad, desc=""):
    """Хэш отпечатка товара: нормализованный заголовок + цена + первые 120 симв. описания.
    Сделан так, чтобы одно и то же объявление, перевыставленное с новым ID/URL, имело тот же fingerprint."""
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
    (r"\bapple\s*watch\b|\bwatch\s*(se|ultra|series)?\b", "apple watch"),
    (r"\bplaystation\s*(5|4|3|2)?\b|\bps\s*([5432])\b", "playstation"),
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
    (r"\bgopro\b", "gopro"),
    (r"\binsta\s*360\b|\binsta360\b", "insta360"),
    (r"\bsony\b", "sony"),
    (r"\bcanon\b", "canon"),
    (r"\bnikon\b", "nikon"),
]

MOD_WORDS = {
    "pro", "max", "plus", "mini", "ultra", "slim", "digital", "oled", "se", "air", "lite",
    "gt", "ti", "super", "xt", "xr", "xs",
}

STORAGE_RE = re.compile(r"\b(\d{2,4})\s*(gb|g|tb|t)\b", re.I)


def extract_model_signature(title):
    if not title:
        return None
    t = title.lower()
    t = re.sub(r"[^\w\s]+", " ", t, flags=re.UNICODE)

    device = None
    for pat, name in DEVICE_PATTERNS:
        if re.search(pat, t):
            device = name
            break
    if not device:
        return None

    storage = None
    m = STORAGE_RE.search(t)
    if m:
        num, unit = m.group(1), m.group(2).lower()
        storage = ("%stb" % num) if unit.startswith("t") else ("%sgb" % num)

    words = t.split()
    mods = set()
    numbers = []
    for i, w in enumerate(words):
        if w in MOD_WORDS:
            mods.add(w)
        if re.fullmatch(r"\d{1,4}", w):
            numbers.append((i, int(w)))
        if w in ("mini", "avata", "mavic", "series", "rtx", "gtx", "rx") and i + 1 < len(words) and re.fullmatch(r"\d{1,4}|[xs]", words[i + 1]):
            mods.add("%s %s" % (w, words[i + 1]))

    model = None
    if device in ("iphone", "ipad", "apple watch", "macbook", "imac"):
        for i, w in enumerate(words):
            if w == device.split()[0]:
                for j in range(i + 1, min(i + 3, len(words))):
                    if re.fullmatch(r"\d{1,4}", words[j]):
                        model = words[j]
                        break
                break
    elif device == "playstation":
        m2 = re.search(r"\b(?:playstation|ps)\s*([5432])\b", t)
        if m2:
            model = m2.group(1)
    elif device == "xbox":
        m2 = re.search(r"\bseries\s*([xs])\b", t)
        if m2:
            model = m2.group(1)
    elif device == "dji":
        m2 = re.search(r"\b(mini|avata|mavic|air)\s*(\d)\b", t)
        if m2:
            model = "%s %s" % (m2.group(1), m2.group(2))
        else:
            m3 = re.search(r"\b(\d)\b", t)
            if m3:
                model = m3.group(1)
    elif device in ("rtx", "gtx", "radeon"):
        m2 = re.search(r"\b(?:rtx|gtx|radeon\s*rx?)\s*(\d{3,4})\b", t)
        if m2:
            model = m2.group(1)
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
    }


def signature_key(sig):
    if not sig:
        return ""
    mods = ",".join(sorted(sig["mods"]))
    return "%s|%s|%s|%s" % (sig["device"], sig["model"], mods, sig["storage"] or "-")


# ---------------------- СТАТИСТИКА ЦЕН BAZOŠ ----------------------
def load_prices():
    try:
        with open(PRICES_PATH, "r", encoding="utf-8") as f:
            data = json.load(f)
        if not isinstance(data, dict):
            return {}
        return data
    except FileNotFoundError:
        return {}
    except Exception as e:
        log("⚠ не удалось прочитать %s: %s" % (PRICES_PATH, e))
        return {}


def save_prices(data):
    try:
        tmp = PRICES_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, separators=(",", ":"))
        os.replace(tmp, PRICES_PATH)
    except Exception as e:
        log("⚠ не удалось сохранить %s: %s" % (PRICES_PATH, e))


def remember_bazos_price(ad, data):
    if ad.get("source") != "bazos":
        return
    price = ad.get("price")
    if not isinstance(price, int) or price < MIN_PRICE_CZK:
        return
    title_l = (ad.get("title") or "").lower()
    for w in STOP_WORDS:
        if w in title_l:
            return
    sig = extract_model_signature(ad.get("title") or "")
    if not sig:
        return
    key = signature_key(sig)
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


def lookup_price_stats(title, data):
    if not isinstance(data, dict) or not data:
        return None, None, []
    sig = extract_model_signature(title)
    if not sig:
        return None, None, []
    key = signature_key(sig)
    bucket = data.get(key)
    if not isinstance(bucket, dict):
        return None, None, []
    plist = bucket.get("prices") or []
    prices = sorted(int(e["price"]) for e in plist
                    if isinstance(e, dict) and isinstance(e.get("price"), int) and e["price"] >= MIN_PRICE_CZK)
    if len(prices) < PRICES_STATS_MIN_SAMPLES:
        return None, key, prices
    return {
        "n": len(prices),
        "median": int(statistics.median(prices)),
        "min": prices[0],
        "max": prices[-1],
        "p25": prices[int(len(prices) * 0.25)],
        "p75": prices[int(len(prices) * 0.75)],
        "key": key,
        "sig": sig,
    }, key, prices


def format_stats_for_prompt(stats):
    if not stats:
        return "нет точного совпадения по модели на Bazoš (n < 3)"
    sig = stats["sig"]
    mods = ", ".join(sorted(sig["mods"])) or "без модификаций"
    return (
        "Точное совпадение модели: %s %s (%s, память: %s). "
        "%d лотов на Bazoš, медиана %d Kč, минимум %d Kč, максимум %d Kč "
        "(25-й перцентиль %d Kč, 75-й перцентиль %d Kč)."
    ) % (sig["device"].upper(), sig["model"], mods, sig["storage"] or "не указана",
         stats["n"], stats["median"], stats["min"], stats["max"], stats["p25"], stats["p75"])


# ----------------------------- СЕТЬ -------------------------------
def fetch(url, delay=None, referer=None):
    if delay:
        time.sleep(random.uniform(*delay))
    else:
        pause()
    r = session.get(url, timeout=25, headers={"Referer": referer} if referer else None)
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
    if sb is None:
        return fetch(url, referer="https://aukro.cz/")
    pause()
    sb.uc_open_with_reconnect(url, reconnect_time=4)
    html = sb.get_page_source()
    if any(m in html for m in CF_MARKERS):
        log("  Cloudflare: жду завершения проверки браузера...")
        sb.sleep(4)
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
AUKRO_FALLBACK_TOP_N = 15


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
    log("  ⚠ Aukro: HTTP %s, размер HTML: %d байт, ссылок на лоты: %d, jsonld-LISTING: %s, ng-state: %s" % (
        r.status_code, len(r.text), n_links,
        "есть" if soup.find("script", id="jsonld-LISTING") else "нет",
        "есть" if soup.find("script", id="ng-state") else "нет"))
    if r.status_code in (401, 403):
        log("  Aukro отклонил запрос (возможна защита от ботов)")
    log("  Начало страницы: %s" % page_text_preview(r.text))


# ------------------------------ ФИЛЬТР ----------------------------
def passes_prefilter(ad):
    if ad["price"] is None:
        return False, "нет цены"
    if ad["price"] < MIN_PRICE_CZK:
        return False, "цена ниже минимума (%s)" % ad["price"]
    t = ad["title"].lower()
    for w in STOP_WORDS:
        if w in t:
            return False, "стоп-слово «%s»" % w
    if USE_LIQUID_PREFILTER and not any(k in t for k in LIQUID_KEYWORDS):
        return False, "нет ликвидных ключевых слов в названии"
    return True, ""


# ----------------------------- GEMINI -----------------------------
PROMPT = """Ты — опытный чешский реселлер электроники с многолетним опытом на Bazoš.cz и Aukro.cz.
Проанализируй объявление. Определи ТОЧНУЮ модель товара из текста, оцени его ликвидность в Чехии
(легко ли быстро перепродать), проверь на скрытые дефекты и чешский сленг
("nezkoušeno", "poškozený", "bez záruky", "závada", "prasklý" и подобное).

Объявление:
Площадка и тип продажи: {sale_info}
Название: {title}
Цена продавца: {price} Kč
Город / доставка: {city}
Описание: {desc}

ФАКТИЧЕСКАЯ СТАТИСТИКА ЦЕН BAZOŠ (только по ТОЧНО такой же модели):
{bazos_stats}

!!! ГЛАВНОЕ ПРАВИЛО ПО ЦЕНЕ !!!
НИЗКАЯ ЦЕНА — ЭТО НЕ СКАМ, А ВЫГОДНАЯ СДЕЛКА (срочная продажа).
Если товар стоит в 1.5–2 раза дешевле обычного рынка этой модели и в тексте объявления НЕТ явных
признаков мошенничества — это отличная находка: ставь deal_score 8, 9 или 10 и НЕ пиши «скам».
Люди часто продают срочно (переезд, нужны деньги, наигрались, купили новый) — низкая цена сама по себе
не повод блокировать лот.

СКАМ — только при РЕАЛЬНЫХ признаках мошенничества в тексте:
1) Продавец просит писать ТОЛЬКО на e-mail или в WhatsApp/Viber и просит НЕ звонить
   («nevolat, pište na email…», «pouze WhatsApp», «tel. nefunguje, kontaktujte mailem»).
2) Требует предоплату наперёд (перевод на счёт, оплата доставки до получения товара).
3) Отказывается от личной встречи и настаивает только на пересылке
   («pouze zásilkovna / pouze poštou, osobní předání není možné», «jsem v zahraničí, pošlu kurýrem»).
4) Явно несуществующая модель или несоответствие описания и фото.
5) Шаблонный перекупский текст без деталей о состоянии конкретного товара.
При ЛЮБОМ таком признаке — deal_score <= 3 и начинай summary_ru с «⚠️ Возможен скам».

Опечатки в характеристиках (например, «512 kB» вместо «512 GB») — это НЕ признак скама,
просто отметь это в summary_ru и продолжай оценку по реальной модели (если по контексту
(«iPhone», «Samsung», фото) ясно, что это 512 GB — так и считай).

ОЦЕНКА РЫНКА (estimated_market_used_czk):
- Если дана точная статистика Bazoš (n >= 3): ориентируйся В ПЕРВУЮ ОЧЕРЕДЬ на медиану и реальный
  диапазон б/у цен именно этой модели. НЕ подмешивай цены соседних моделей (iPhone 13 ≠ iPhone 13 Pro ≠ iPhone 14).
- Если точной статистики нет (n < 3) — оценивай рынок б/у осторожно и укажи это в summary_ru.
- Бери НИЖНЮЮ границу цены быстрой продажи, не средние хотелки.
- Версии только с eSIM (США) и аккумулятор ниже 85% оценивай на 15–20% дешевле.
- Для аукциона цена — текущая ставка, итог может вырасти, будь осторожен с оценкой.

ОЦЕНКА СДЕЛКИ (deal_score от 1 до 10), считай скидку от б/у рынка:
- скидка меньше 20% — 1..4;
- скидка 20–35% — 5..7 (просто хорошая цена, не спамим);
- скидка 36–44% — 8;
- 9 или 10 — при скидке 45–50%+, особенно если срочно и без признаков скама.
- Скидка 50%+ БЕЗ признаков скама = deal_score 10 (это самый вкусный лот).

СКРЫТЫЕ РИСКИ (снижай deal_score, но НЕ блокируй):
- «100% baterie» / «nová baterie» на старых iPhone без подтверждения — максимум -2 к score;
- замена экрана/корпуса на неоригинал («aftermarket», «replika», «neoriginál») — -2 к score;
- «bez záruky» при цене близкой к рынку — -1 к score.

ЛИКВИДНОСТЬ (is_liquid) — жёсткий фильтр:
- true ТОЛЬКО для: консолей (PS5, PS4 Pro, Xbox Series X|S, Nintendo Switch OLED, Steam Deck),
  дронов DJI (Avata, Mini, Air, Mavic, FPV), техники Apple (iPhone, MacBook M-серии, iPad Pro/Air,
  Apple Watch, AirPods Pro/Max), популярных фото/видео камер и объективов (Sony, Canon, GoPro, Insta360),
  мощных игровых ноутбуков и видеокарт (RTX/GTX/Radeon актуального поколения).
- false для всего нишевого/устаревшего.

КРУПНАЯ ТЕХНИКА: стиральные/сушильные машины, холодильники, посудомойки, плиты, ТВ от 43" —
"is_target_item": false и "is_liquid": false.

Верни СТРОГО JSON без пояснений и без markdown:
{{"is_target_item": bool, "is_broken": bool, "is_liquid": bool,
"estimated_market_used_czk": int, "deal_score": int, "summary_ru": str}}

is_target_item — это сам товар (не аксессуар, не запчасти, не покупка/«sháním»).
is_broken — есть дефект/неисправность/без проверки.
summary_ru — 1-3 предложения по-русски: модель, состояние, почему выгодно или нет."""


def sale_info(ad):
    if ad.get("source") == "aukro":
        if ad.get("sale_type") == "auction":
            m = ad.get("minutes_left")
            return ("Aukro, аукцион (цена — текущая ставка, до конца %s мин, "
                    "итоговая цена может вырасти)" % (("около %s" % m) if m is not None
                                                      else "не более %d" % AUKRO_AUCTION_MAX_MINUTES))
        return "Aukro, Kup teď (фиксированная цена)"
    return "Bazoš (обычное объявление)"


# --------- ДИНАМИЧЕСКОЕ ОПРЕДЕЛЕНИЕ ДОСТУПНЫХ МОДЕЛЕЙ ----------
def _model_is_allowed(name):
    if name in GEMINI_MODEL_BLACKLIST:
        return False
    if not any(name.startswith(p) for p in GEMINI_MODEL_PREFIXES):
        return False
    low = name.lower()
    for bad in GEMINI_MODEL_EXCLUDE_SUBSTRINGS:
        if bad in low:
            return False
    return True


def _fetch_available_models():
    try:
        r = requests.get(GEMINI_LIST_URL, params={"key": GEMINI_API_KEY}, timeout=20)
    except Exception as e:
        log("  ⚠ не удалось получить список моделей (%s)" % type(e).__name__)
        return []
    if r.status_code != 200:
        log("  ⚠ models.list вернул HTTP %s" % r.status_code)
        return []
    try:
        data = r.json()
    except Exception:
        log("  ⚠ models.list вернул не-JSON")
        return []
    names = []
    for m in data.get("models", []):
        name = m.get("name") or ""
        if name.startswith("models/"):
            name = name[len("models/"):]
        if not name:
            continue
        methods = m.get("supportedGenerationMethods") or m.get("supportedActions") or []
        if methods and "generateContent" not in methods:
            continue
        if not _model_is_allowed(name):
            continue
        names.append(name)
    return names


def _rank_models(names):
    order = []
    if GEMINI_MODEL_PREFERRED in names:
        order.append(GEMINI_MODEL_PREFERRED)

    def version_key(n):
        m = re.search(r"(\d+)\.(\d+)", n)
        if not m:
            return (0, 0)
        return (int(m.group(1)), int(m.group(2)))

    rest = sorted([n for n in names if n not in order], key=version_key, reverse=True)
    order.extend(rest)
    return order


def _init_model_order():
    global _MODEL_LIST_CACHE, _MODEL_ORDER
    if _MODEL_ORDER is not None:
        return _MODEL_ORDER
    names = _fetch_available_models()
    _MODEL_LIST_CACHE = names
    if names:
        order = _rank_models(names)
        if order:
            _MODEL_ORDER = order
            log("  доступные модели generateContent: %s" % ", ".join(_MODEL_ORDER[:8]) +
                (" ..." if len(_MODEL_ORDER) > 8 else ""))
            return _MODEL_ORDER
        log("  ⚠ в models.list нет подходящих gemini-* моделей с generateContent")
    _MODEL_ORDER = [GEMINI_MODEL_PREFERRED]
    log("  ⚠ использую только %s (список моделей недоступен)" % GEMINI_MODEL_PREFERRED)
    return _MODEL_ORDER


def _is_model_in_cooldown(model):
    until = _MODEL_COOLDOWN.get(model, 0)
    return until > time.time()


def _set_model_cooldown(model, seconds):
    _MODEL_COOLDOWN[model] = time.time() + seconds


def _blacklist_model(model):
    if model not in GEMINI_MODEL_BLACKLIST:
        GEMINI_MODEL_BLACKLIST.add(model)
        log("  ✗ модель %s добавлена в блэклист (HTTP 404/403)" % model)
    global _MODEL_ORDER
    if _MODEL_ORDER:
        _MODEL_ORDER = [m for m in _MODEL_ORDER if m != model]


def _pick_escalation_model():
    global _ESCALATION_MODEL
    if _ESCALATION_MODEL is not None:
        return _ESCALATION_MODEL
    order = _init_model_order()
    for m in order:
        if m != GEMINI_MODEL_PREFERRED and not _is_model_in_cooldown(m):
            _ESCALATION_MODEL = m
            log("  старшая модель для перепроверки: %s" % m)
            return m
    _ESCALATION_MODEL = GEMINI_MODEL_PREFERRED
    log("  старшая модель для перепроверки: %s (других нет)" % _ESCALATION_MODEL)
    return _ESCALATION_MODEL


def _post_gemini(model, prompt):
    if _is_model_in_cooldown(model):
        log("  модель %s в cooldown, пропускаю" % model)
        return None, 429

    url = GEMINI_URL.format(model=model)
    payload = {
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"responseMimeType": "application/json"},
    }
    try:
        r = requests.post(url, json=payload, timeout=25,
                          headers={"Content-Type": "application/json", "x-goog-api-key": GEMINI_API_KEY})
    except requests.exceptions.Timeout:
        log("  модель %s недоступна (таймаут 25 с), cooldown 60 с" % model)
        _set_model_cooldown(model, 60)
        return None, None
    except Exception as e:
        log("  модель %s недоступна (%s)" % (model, type(e).__name__))
        _set_model_cooldown(model, 30)
        return None, None

    if r.status_code == 200:
        try:
            text = r.json()["candidates"][0]["content"]["parts"][0]["text"]
            text = re.sub(r"^```(?:json)?|```$", "", text.strip(), flags=re.M).strip()
            data = json.loads(text)
            if isinstance(data, list) and data:
                data = data[0]
            if not isinstance(data, dict):
                raise ValueError("ответ не JSON-объект")
            return data, 200
        except Exception as e:
            log("  модель %s вернула неверный ответ (%s)" % (model, e))
            return None, 200

    if r.status_code in (404, 403):
        _blacklist_model(model)
        return None, r.status_code
    if r.status_code in (429, 503, 500, 502, 504):
        log("  модель %s недоступна (HTTP %s), cooldown 60 с" % (model, r.status_code))
        _set_model_cooldown(model, 60)
        return None, r.status_code
    log("  модель %s недоступна (HTTP %s)" % (model, r.status_code))
    _set_model_cooldown(model, 30)
    return None, r.status_code


def _call_with_fallback(prompt, skip_model=None):
    order = _init_model_order()
    for model in order:
        if skip_model and model == skip_model:
            continue
        if _is_model_in_cooldown(model):
            continue
        data, status = _post_gemini(model, prompt)
        if isinstance(data, dict):
            return data, model
        if status in (429, 503, 500, 502, 504, None):
            time.sleep(random.uniform(1.0, 2.0))
    return None, None


def _normalize_gemini(g):
    if not isinstance(g, dict):
        return g
    try:
        score = int(g.get("deal_score") or 0)
    except (TypeError, ValueError):
        score = 0
    summary = (g.get("summary_ru") or "").strip()
    is_scam = summary.startswith("⚠️ Возможен скам")
    if is_scam and score >= 4:
        score = 3
    if score >= 8 and is_scam:
        score = 3
    g["deal_score"] = score
    g["summary_ru"] = summary
    return g


def ask_gemini(ad, desc, bazos_stats_text=""):
    prompt = PROMPT.format(title=ad["title"], price=ad["price"], city=ad["city"] or "?",
                           desc=desc or "(пусто)", sale_info=sale_info(ad),
                           bazos_stats=bazos_stats_text or "нет")

    g, used = _call_with_fallback(prompt)
    if not isinstance(g, dict):
        log("  ✗ ни одна модель не ответила (после перебора всех доступных)")
        return None
    g = _normalize_gemini(g)
    log("  ответила модель: %s (deal_score=%s)" % (used, g.get("deal_score")))

    try:
        score = int(g.get("deal_score") or 0)
    except (TypeError, ValueError):
        score = 0
    if score >= ESCALATE_SCORE:
        smart = _pick_escalation_model()
        if smart == used:
            log("  ⤴ deal_score=%d, но перепроверка той же моделью не нужна" % score)
            return g
        log("  ⤴ deal_score=%d >= %d — контрольная перепроверка моделью %s" % (
            score, ESCALATE_SCORE, smart))
        g2, status = _post_gemini(smart, prompt)
        if isinstance(g2, dict):
            g2 = _normalize_gemini(g2)
            log("  подтверждение %s: deal_score=%s" % (smart, g2.get("deal_score")))
            return g2
        log("  старшая модель не ответила (HTTP %s), ищу следующую" % status)
        g3, alt = _call_with_fallback(prompt, skip_model=used)
        if isinstance(g3, dict):
            g3 = _normalize_gemini(g3)
            log("  подтверждение альтернативой %s: deal_score=%s" % (alt, g3.get("deal_score")))
            return g3
        log("  ни одна модель для перепроверки не ответила — оставляю вердикт %s" % used)
    return g


# ------------------------------ ПРОВЕРКА СДЕЛКИ ------------------------------
def check_deal_criteria(ad, g, bazos_stats=None):
    try:
        market = int(g.get("estimated_market_used_czk") or 0)
        score = int(g.get("deal_score") or 0)
    except (TypeError, ValueError):
        return False, "некорректные числа в ответе Gemini"

    summary = (g.get("summary_ru") or "").strip()
    is_scam = summary.startswith("⚠️ Возможен скам")

    if is_scam:
        return False, "пометка «⚠️ Возможен скам»"
    if g.get("is_target_item") is not True:
        return False, "is_target_item=false"
    if g.get("is_liquid") is not True:
        return False, "is_liquid=false"
    if score < TELEGRAM_MIN_DEAL_SCORE:
        return False, "deal_score=%d < %d" % (score, TELEGRAM_MIN_DEAL_SCORE)

    price = ad["price"]
    if market <= 0:
        return False, "market <= 0"

    profit = market - price
    discount = (profit / market) if market > 0 else 0.0

    if g.get("is_broken") is True:
        repair_words = ("ремонт", "под ремонт", "перекрывает", "repair", "oprava")
        if not any(w in summary.lower() for w in repair_words):
            return False, "is_broken=true без явного указания «под ремонт / перекрывает ремонт»"
        if score < TELEGRAM_MIN_DEAL_SCORE:
            return False, "is_broken=true и deal_score=%d < %d" % (score, TELEGRAM_MIN_DEAL_SCORE)

    if profit < TELEGRAM_MIN_PROFIT_CZK and discount < TELEGRAM_MIN_DISCOUNT_RATIO:
        return False, "выгода %d Kč < %d Kč и скидка %d%% < %d%%" % (
            profit, TELEGRAM_MIN_PROFIT_CZK, round(discount * 100), round(TELEGRAM_MIN_DISCOUNT_RATIO * 100))

    if bazos_stats and market > bazos_stats["max"] * 1.25:
        adjusted_market = int((market + bazos_stats["median"]) / 2)
        if adjusted_market - price < TELEGRAM_MIN_PROFIT_CZK:
            return False, "рынок завышен (market=%d > Bazoš max=%d), скорректированная выгода %d Kč < %d Kč" % (
                market, bazos_stats["max"], adjusted_market - price, TELEGRAM_MIN_PROFIT_CZK)

    return True, ""


# ---------------------------- TELEGRAM ----------------------------
def tg_api(method, data):
    url = "https://api.telegram.org/bot%s/%s" % (TELEGRAM_BOT_TOKEN, method)
    try:
        r = requests.post(url, data=data, timeout=30)
        if r.status_code != 200:
            log("Telegram %s: HTTP %s %s" % (method, r.status_code, r.text[:200]))
            if r.status_code == 401:
                log("⚠ 401 = неверный TELEGRAM_BOT_TOKEN (проверь токен у @BotFather)")
            return False
        return True
    except Exception as e:
        log("Telegram %s: ошибка сети (%s)" % (method, e))
        return False


def tg_text(text):
    return tg_api("sendMessage", {"chat_id": TELEGRAM_CHAT_ID, "text": text[:4000],
                                  "disable_web_page_preview": "false"})


def tg_header(ad):
    if ad.get("source") == "aukro":
        if ad.get("sale_type") == "auction":
            m = ad.get("minutes_left")
            return "⏳ [Aukro • Аукцион, осталось %s мин] %s" % (
                m if m is not None else "≤%d" % AUKRO_AUCTION_MAX_MINUTES, ad["title"])
        return "🔥 [Aukro • Kup teď] %s" % ad["title"]
    return "🔥 [Bazoš] %s" % ad["title"]


def tg_deal(ad, g, photo, bazos_stats=None):
    market = int(g["estimated_market_used_czk"])
    saving = market - ad["price"]
    if bazos_stats:
        extra = "\n📈 Bazoš статистика (точная модель): %d лотов, медиана %d Kč (диапазон %d–%d Kč)" % (
            bazos_stats["n"], bazos_stats["median"], bazos_stats["min"], bazos_stats["max"])
    else:
        extra = "\n📈 Bazoš: точной статистики по этой модели недостаточно (n < 3)"
    text = ("%s\n\n💰 Цена: %s Kč\n📊 Рынок (б/у): ~%s Kč\n💸 Экономия: ~%s Kč (%d%%)\n"
            "⭐ Оценка: %s/10\n📍 %s%s\n\n%s\n\n🔗 %s") % (
        tg_header(ad), ad["price"], market, saving, round(saving * 100 / market) if market else 0,
        g.get("deal_score"), ad["city"] or "—", extra, g.get("summary_ru", ""), ad["url"])
    if photo:
        ok = tg_api("sendPhoto", {"chat_id": TELEGRAM_CHAT_ID, "photo": photo,
                                  "caption": text[:1000]})
        if ok:
            return True
        log("sendPhoto не удался, отправляю текстом")
    return tg_text(text)


# ------------------------------ ЛОГИКА ----------------------------
def evaluate(conn, ad, sb=None, prices_data=None):
    src = ad.get("source", "bazos")
    log("  → открываю лот: %s (%s Kč)" % (ad["title"][:60], ad["price"]))
    html = ""
    try:
        r = fetch_aukro_html(ad["url"], sb) if src == "aukro" else fetch(ad["url"])
        if r.status_code == 200:
            html = r.text
        else:
            log("  ✗ лот вернул HTTP %s" % r.status_code)
    except RateLimited:
        raise
    except Exception as e:
        log("  ✗ не удалось открыть лот: %s" % e)
    if not html and src != "aukro":
        return False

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
    if not desc and src == "aukro":
        desc = "(описание недоступно — оценивай осторожно, при сомнениях снижай deal_score)"

    bazos_stats = None
    if isinstance(prices_data, dict) and prices_data:
        stats, key, _ = lookup_price_stats(ad["title"], prices_data)
        if stats:
            bazos_stats = stats
            log("  📈 точная статистика Bazoš: %s (%d лотов, медиана %d Kč)" % (
                key, stats["n"], stats["median"]))
        else:
            log("  📈 точной статистики Bazoš недостаточно (n < 3) — оцениваем по рынку")

    stats_text = format_stats_for_prompt(bazos_stats) if bazos_stats else ""
    g = ask_gemini(ad, desc, stats_text)
    if not isinstance(g, dict):
        log("  ✗ Gemini не дал ответ, лот будет проверен позже")
        return False
    log("  Gemini: %s" % json.dumps(g, ensure_ascii=False))

    # вычисляем отпечаток от полного описания + заголовка + цены
    fp = make_fingerprint(ad, desc=desc or ad.get("snippet", ""))

    ok, reason = check_deal_criteria(ad, g, bazos_stats)
    if ok:
        # перед отправкой ещё раз проверяем дубль по отпечатку
        if db_fingerprint_seen(conn, fp):
            log("  ⊘ пропускаю дубль (уже отправлялось ранее), записываю новый id в базу")
            db_mark(conn, ad["id"], fingerprint=fp)
            return True
        log("  ✅ ВЫГОДНАЯ НАХОДКА — отправляю в Telegram")
        sent = tg_deal(ad, g, photo, bazos_stats)
        if sent:
            db_mark(conn, ad["id"], fingerprint=fp)
        else:
            # отправка не удалась — записываем id, но fingerprint, чтобы попробовать ещё раз в следующий прогон
            log("  ⚠ Telegram не принял сообщение — помечаю id, fingerprint не пишу")
            db_mark(conn, ad["id"], fingerprint=None)
    else:
        log("  — пропускаю (%s)" % reason)
        db_mark(conn, ad["id"], fingerprint=fp)
    return True


def handle_new_ads(conn, new_ads, first_run, counter, sb=None, prices_data=None):
    for ad in new_ads:
        ok, reason = passes_prefilter(ad)
        if not ok:
            log("  × %s: %s" % (ad["title"][:50], reason))
            fp = make_fingerprint(ad, desc=ad.get("snippet", ""))
            db_mark(conn, ad["id"], fingerprint=fp)
            continue
        if first_run:
            if counter[0] > 0:
                counter[0] -= 1
                log("  [первый запуск] тестовая проверка через Gemini")
                if evaluate(conn, ad, sb, prices_data):
                    db_mark(conn, ad["id"])  # evaluate уже сам пишет fingerprint
            else:
                fp = make_fingerprint(ad, desc=ad.get("snippet", ""))
                db_mark(conn, ad["id"], fingerprint=fp)
            continue
        if evaluate(conn, ad, sb, prices_data):
            pass  # запись уже сделана внутри evaluate()


def run_cycle(conn, first_run, prices_data):
    counter = [FIRST_RUN_TEST_COUNT if first_run else 0]
    for cat in CATEGORY_URLS:
        log("Категория: %s" % cat)
        try:
            r = fetch(cat)
            if r.status_code != 200:
                log("  ⚠ HTTP %s, размер HTML: %d байт" % (r.status_code, len(r.text)))
                log("  Начало страницы: %s" % page_text_preview(r.text))
                continue
            ads, total, tops = parse_category(r.text, cat)
            if total == 0:
                log("  ⚠ лотов: 0. HTTP %s, размер HTML: %d байт" % (r.status_code, len(r.text)))
                log("  Начало страницы: %s" % page_text_preview(r.text))
                continue
        except RateLimited:
            raise
        except Exception as e:
            log("  ✗ ошибка загрузки категории: %s" % e)
            continue

        if tops == total:
            log("  все %d карточек первой страницы с TOP — ищу страницу с обычными объявлениями" % total)
            try:
                for offset in range(40, 401, 40):
                    page_url = "%s%d/" % (cat, offset)
                    log("  проверяю %s" % page_url)
                    rp = fetch(page_url, delay=(0.8, 0.8))
                    if rp.status_code != 200:
                        log("  ⚠ HTTP %s на %s" % (rp.status_code, page_url))
                        break
                    ads_p, total_p, tops_p = parse_category(rp.text, cat)
                    if total_p == 0:
                        log("  ⚠ на %s карточек нет" % page_url)
                        break
                    if total_p - tops_p > 0:
                        have = set(a["id"] for a in ads)
                        ads += [a for a in ads_p if a["id"] not in have]
                        total += total_p
                        log("  ✓ обычные объявления найдены на %s" % page_url)
                        break
                else:
                    log("  обычных объявлений до 400/ не найдено")
            except RateLimited:
                raise
            except Exception as e:
                log("  ✗ ошибка при листании страниц: %s" % e)

        log("  карточек собрано: %d, подходит по цене: %d" % (total, len(ads)))

        before = len(prices_data)
        for a in ads:
            remember_bazos_price(a, prices_data)
        if len(prices_data) != before or ads:
            save_prices(prices_data)

        new_ads = [a for a in ads if not db_is_seen(conn, a["id"])]
        log("  новых: %d" % len(new_ads))
        handle_new_ads(conn, new_ads, first_run, counter, prices_data=prices_data)


def run_cycle_aukro(conn, sb=None, prices_data=None):
    aukro_first = not db_has_prefix(conn, "aukro_")
    counter = [FIRST_RUN_TEST_COUNT if aukro_first else 0]
    if aukro_first:
        log("Aukro: первый запуск (2 тестовые проверки, остальное — в «просмотренные»)")
    for cat in AUKRO_CATEGORY_URLS:
        for stream, suffix in AUKRO_STREAMS:
            url = cat.rstrip("/") + suffix
            label = "Kup teď" if stream == "kupte" else "аукционы ≤%d мин" % AUKRO_AUCTION_MAX_MINUTES
            log("Aukro [%s]: %s" % (label, url))
            try:
                r = fetch_aukro_html(url, sb)
                if r.status_code != 200:
                    aukro_diag(r)
                    continue
                ads, stats = parse_aukro(r.text, stream)
            except RateLimited:
                raise
            except Exception as e:
                log("  ✗ ошибка Aukro: %s" % e)
                continue
            if stats["total"] == 0:
                aukro_diag(r)
                continue
            log("  лотов найдено: %d (JSON: %d, HTML-карточек: %d), подходит по цене%s: %d" % (
                stats["total"], stats["json"], stats["html"],
                " и времени" if stream == "auction" else "", len(ads)))
            new_ads = [a for a in ads if not db_is_seen(conn, a["id"])]
            log("  новых: %d" % len(new_ads))
            handle_new_ads(conn, new_ads, aukro_first, counter, sb, prices_data)


def main():
    log("Старт. База: %s, статистика цен: %s" % (DB_PATH, PRICES_PATH))
    if not GEMINI_API_KEY:
        log("⚠ GEMINI_API_KEY пуст — запросы к Gemini вернут 401/403")
    if not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        log("⚠ TELEGRAM_BOT_TOKEN или TELEGRAM_CHAT_ID не заданы — уведомления не будут отправлены")

    prices_data = load_prices()
    log("Статистика цен загружена: %d ключей" % len(prices_data))

    _init_model_order()

    conn = db_connect()
    first_run = db_count(conn) == 0
    if first_run:
        log("База пуста: первый запуск (2 тестовые проверки, остальное — в «просмотренные»)")

    try:
        run_cycle(conn, first_run, prices_data)
    except RateLimited as e:
        log("⚠ 429 Too Many Requests на Bazoš (%s) — завершаю проход" % e)
    except Exception as e:
        log("⚠ Неожиданная ошибка прохода Bazoš: %s" % e)

    if AUKRO_ENABLED:
        browser_started = False
        try:
            if SB is not None:
                with SB(uc=True, xvfb=True) as sb:
                    browser_started = True
                    run_cycle_aukro(conn, sb, prices_data)
            else:
                log("SeleniumBase не установлен — Aukro через requests (Cloudflare может блокировать)")
                run_cycle_aukro(conn, None, prices_data)
        except RateLimited as e:
            log("⚠ 429 Too Many Requests на Aukro (%s)" % e)
        except Exception as e:
            log("⚠ Ошибка прохода Aukro: %s" % e)
            if SB is not None and not browser_started:
                log("  браузер не запустился — пробую Aukro через requests")
                try:
                    run_cycle_aukro(conn, None, prices_data)
                except Exception as e2:
                    log("⚠ Ошибка прохода Aukro (requests): %s" % e2)

    save_prices(prices_data)
    conn.close()
    log("Проход завершён. Ключей статистики цен: %d" % len(prices_data))


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        log("Остановлено пользователем")
