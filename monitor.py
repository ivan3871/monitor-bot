#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
monitor.py — мониторинг Bazoš.cz и Aukro.cz + оценка через Gemini + уведомления в Telegram.
Зависимости: requests, beautifulsoup4 (парсер html.parser). Всё остальное — стандартная библиотека.
Запуск (a-Shell):  pip install requests beautifulsoup4   затем   python monitor.py
"""

import json
import os
import random
import re
import sqlite3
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
MIN_PRICE_CZK = 1500          # верхнего потолка цены нет
STOP_WORDS = ["koupím", "poptávka", "sháním", "na náhradní díly", "na díly", "nefunkční", "jen obal", "pouze obal", "jen krabice", "prázdná krabice", "kryt"]
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GEMINI_MODELS = ["gemini-2.5-flash-lite", "gemini-2.5-flash"]
TELEGRAM_BOT_TOKEN = os.environ["TELEGRAM_BOT_TOKEN"]
TELEGRAM_CHAT_ID = os.environ["TELEGRAM_CHAT_ID"]
CHECK_INTERVAL_SEC = 120
RUN_ONCE = False

# --- Aukro.cz ---
AUKRO_ENABLED = True
AUKRO_CATEGORY_URLS = [
    "https://aukro.cz/elektronika",
    "https://aukro.cz/mobily-a-gps",
    "https://aukro.cz/pocitace-a-hry",
    "https://aukro.cz/foto",
]
# два потока в каждой категории: свежие «Kup teď» и аукционы, заканчивающиеся скоро
AUKRO_STREAMS = [
    ("kupte", "?sort=startingTime:desc&buyNow=true"),
    ("auction", "?sort=endingTime:asc&auction=true"),
]
AUKRO_AUCTION_MAX_MINUTES = 120

# --- Предфильтр по названию (экономит запросы к Gemini; False — отправлять в Gemini всё) ---
USE_LIQUID_PREFILTER = True
LIQUID_KEYWORDS = [
    "playstation", "ps5", "ps4", "ps 5", "ps 4", "xbox", "nintendo", "switch", "steam deck", "konzol",
    "dji", "mavic", "avata", "fpv", "dron", "drone",
    "iphone", "macbook", "ipad", "apple", "airpods", "watch", "mac mini", "imac",
    "sony", "canon", "nikon", "fuji", "gopro", "insta360", "lumix", "objektiv", "fotoaparát", "fotoaparat", "kamera",
    "rtx", "gtx", "radeon", "geforce", "nvidia", "grafick", "herní", "gaming", "notebook", "laptop",
]
# ===================================================================

DB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bazos_seen.db")
GEMINI_URL = ("https://generativelanguage.googleapis.com/v1beta/models/"
              "{model}:generateContent")
RATE_LIMIT_PAUSE_SEC = 300
FIRST_RUN_TEST_COUNT = 2
MAX_PRICE_RATIO = 0.55   # цена не выше 55% б/у рынка (минимум на 45% ниже)
MIN_SAVING_CZK = 2500    # чистая потенциальная маржа от 2500 Kč
MIN_DEAL_SCORE = 9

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


class RateLimited(Exception):
    """Сервер ответил 429."""


def log(msg):
    print("[%s] %s" % (datetime.now().strftime("%H:%M:%S"), msg), flush=True)


def pause():
    time.sleep(random.uniform(2.5, 5.0))


# ------------------------------ БАЗА ------------------------------
def db_connect():
    conn = sqlite3.connect(DB_PATH)
    conn.execute("CREATE TABLE IF NOT EXISTS seen (id TEXT PRIMARY KEY, ts INTEGER)")
    conn.commit()
    return conn


def db_count(conn):
    return conn.execute("SELECT COUNT(*) FROM seen").fetchone()[0]


def db_has_prefix(conn, prefix):
    return conn.execute("SELECT 1 FROM seen WHERE id LIKE ? LIMIT 1", (prefix + "%",)).fetchone() is not None


def db_is_seen(conn, ad_id):
    return conn.execute("SELECT 1 FROM seen WHERE id=?", (ad_id,)).fetchone() is not None


def db_mark(conn, ad_id):
    conn.execute("INSERT OR IGNORE INTO seen (id, ts) VALUES (?, ?)", (ad_id, int(time.time())))
    conn.commit()


# ----------------------------- СЕТЬ -------------------------------
def fetch(url, delay=None, referer=None):
    """GET с паузой (delay=(min, max) или стандартные 2.5–5 сек).
    Возвращает Response (любой статус, кроме 429 -> RateLimited)."""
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
    """Минимальный аналог requests.Response для HTML, полученного через браузер."""
    def __init__(self, text, status_code=200):
        self.text = text
        self.status_code = status_code


CF_MARKERS = ("Just a moment", "Enable JavaScript")


def fetch_aukro_html(url, sb=None):
    """HTML страницы Aukro (категория или лот). С sb — через антидетект-браузер SeleniumBase
    (обход Cloudflare «Just a moment...»), без sb — прежним запросом через requests."""
    if sb is None:
        return fetch(url, referer="https://aukro.cz/")
    pause()
    sb.uc_open_with_reconnect(url, reconnect_time=12)
    html = sb.get_page_source()
    if any(m in html for m in CF_MARKERS):
        log("  Cloudflare: жду завершения проверки браузера...")
        for _ in range(8):
            if not any(k in sb.get_page_source() for k in ("Just a moment","Performing security","Waiting for aukro")): break
            sb.sleep(2)
        html = sb.get_page_source()
    # проверка не пройдена: маркеры остались, а данных страницы (ng-state / jsonld) нет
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
    """'12 500 Kč' -> 12500; 'Dohodou' / 'Zdarma' -> None."""
    if not text:
        return None
    m = PRICE_RE.search(text)
    if m:
        return int(re.sub(r"[^\d]", "", m.group(1)))
    return None


# ------------------------------ BAZOŠ -----------------------------
def parse_category(html, base_url):
    """Разбор страницы категории Bazoš по реальной разметке (div.inzeraty).
    Возвращает (ads, total_cards, top_cards):
      ads         — ВСЕ лоты (и TOP, и обычные) с ценой не ниже MIN_PRICE_CZK;
      total_cards — сколько карточек со ссылкой найдено на странице;
      top_cards   — сколько из них с пометкой span.ztop (нужно для поиска обычных страниц)."""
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
            continue  # Dohodou / Nabídněte / Zdarma / V textu и т.п.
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
# Ссылки на лоты: /spionazni-mini-fotoaparat-hong-kong-1955-7142458470 (slug + дефис + 8–12 цифр ID)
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
AUKRO_FALLBACK_TOP_N = 15   # запасной вариант для аукционов: первые N карточек выдачи


def aukro_id_from_url(href):
    """ID лота из ссылки вида /slug-7142458470 (или https://aukro.cz/slug-7142458470). Ссылки /lp/ — нет."""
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
    """'Zbývá 1 h 20 min' / 'Končí za 45 min' -> минуты (или None)."""
    m = TIME_LEFT_RE.search(text or "")
    return _sum_units(m.group(1)) if m else None


def minutes_from_timer(text):
    """Таймер карточки: с ключевым словом («zbývá…») или просто '1 hod 20 min' / '45 min' / '2 dny'."""
    v = minutes_from_text(text)
    if v is not None:
        return v
    m = RELAXED_TIME_RE.search(text or "")
    return _sum_units(m.group(1)) if m else None


def parse_dt(v):
    """ISO-строка или epoch (сек/мс) -> aware datetime (UTC) или None."""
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
    """Число/строка/словарь из JSON -> цена в Kč (int) или None."""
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
    """Состояние Angular: <script id="ng-state" type="application/json"> (или старый serverApp-state)."""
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
        # Angular может экранировать спецсимволы: &q; = ", &a; = & и т.д.
        fixed = (raw.replace("&q;", '"').replace("&s;", "'").replace("&l;", "<")
                 .replace("&g;", ">").replace("&a;", "&"))
        try:
            return json.loads(fixed)
        except Exception as e:
            log("  Aukro: не удалось разобрать %s (%s)" % (tid, e))
    return None


def walk_json(root, limit=300000):
    """Обходит все словари JSON (в порядке появления), заглядывает и в вложенные JSON-строки."""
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
    for k, v in d.items():  # любой ключ со словом price (кроме доставки/комиссий)
        kl = k.lower()
        if "price" in kl and not any(b in kl for b in BAD_PRICE_PARTS):
            p = to_price(v)
            if p:
                return p
    for k, v in d.items():  # вложенные блоки auction / bid / offer / buyNow
        if isinstance(v, dict) and re.search(r"auction|bid|offer|buy|sale", k, re.I):
            for kk in ("price", "currentPrice", "buyNowPrice", "amount", "value"):
                p = to_price(v.get(kk))
                if p:
                    return p
    return None


REMAIN_KEY_RE = re.compile(r"remain|time_?left|timetoend|secondsleft|toend", re.I)


def _remaining_minutes(key, v):
    """Поле «оставшееся время» из JSON -> минуты. Число — по имени ключа (milli/sec/min), строка — ISO PT1H20M или текст."""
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
    """Минуты до окончания по дате окончания в словаре лота (или во вложенном словаре)."""
    for src in [d] + [v for v in d.values() if isinstance(v, dict)]:
        keys = [k for k in END_KEYS if k in src]
        keys += [k for k in src if k not in keys and isinstance(k, str) and END_KEY_RE.fullmatch(k)]
        for k in keys:
            dt = parse_dt(src[k])
            if dt:
                return int((dt - now).total_seconds() // 60)
    # нет даты окончания — ищем поле «оставшееся время» (remainingSeconds, timeLeft, "PT1H20M" и т.п.)
    for src in [d] + [v for v in d.values() if isinstance(v, dict)]:
        for k, v in src.items():
            if isinstance(k, str) and REMAIN_KEY_RE.search(k):
                r = _remaining_minutes(k, v)
                if r is not None:
                    return r
    return None


def offer_from_json(d, stream, now):
    """Лот из словаря ng-state: числовой ID (8–12 цифр), название, цена, время окончания."""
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
    """Источник 2: <script id="jsonld-LISTING" type="application/ld+json"> (Schema.org ItemList)."""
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
    """Источник 1: HTML-карточки. Ссылка /slug-ID, цена в Kč, фото, таймер окончания."""
    out = []
    done = set()
    for a in soup.find_all("a", href=True):
        aid = aukro_id_from_url(a["href"])
        if not aid or aid in done:
            continue
        done.add(aid)

        # поднимаемся на 1–5 уровней, пока в контейнере только один лот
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
    """Возвращает (ads, stats). stream: 'kupte' (Kup teď) или 'auction'.
    Три источника на странице, объединяются по ID лота:
      1) HTML-карточки (ссылки /slug-ID), 2) JSON-LD jsonld-LISTING, 3) ng-state (рекурсивный обход)."""
    soup = BeautifulSoup(html, "html.parser")
    now = datetime.now(timezone.utc)
    found = {}
    order = []   # ID в порядке появления в выдаче (JSON-LD -> HTML -> ng-state)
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
                # время не определено: берём первые N карточек выдачи (sort=endingTime:asc),
                # если у них нет пометки «dní / dny / den»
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
    """Описание и фото со страницы лота Aukro (og:-теги + описание из ng-state)."""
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

ОЦЕНКА РЫНКА (estimated_market_used_czk):
- Это ТОЛЬКО реальная цена быстрой продажи Б/У товара на Bazoš/Aukro в конце 2026 года —
  за сколько он реально уйдёт за 1–3 дня. НИКОГДА не сравнивай с ценой нового товара в магазине.
- Бери НИЖНЮЮ границу цены быстрой продажи, а не средние хотелки продавцов и не старые цены прошлых лет.
- Версии только с eSIM (США) и аккумулятор со здоровьем ниже 85% оценивай ещё на 15–20% дешевле.
- Для аукциона цена — это ТЕКУЩАЯ ставка: итоговая цена может вырасти, будь осторожен с оценкой.

ОЦЕНКА СДЕЛКИ (deal_score от 1 до 10), считай скидку от б/у рынка:
- скидка меньше 20% — deal_score от 1 до 4;
- скидка 20–35% (просто хорошая цена) — deal_score от 5 до 7, чтобы не спамить уведомлениями;
- скидка 36–44% — deal_score 8;
- 9 или 10 ставь ТОЛЬКО если цена ниже б/у рынка на 45–50% и более
  и чистая прибыль при перепродаже составит от 2500 Kč и выше.

ЛИКВИДНОСТЬ (is_liquid) — жёсткий фильтр:
- is_liquid = true ТОЛЬКО для товаров, которые легко продать за 1–3 дня: игровые консоли
  (PlayStation 5, PS4 Pro, Xbox Series X, Nintendo Switch OLED, Steam Deck), дроны (DJI Avata, Mini, Air,
  Mavic, FPV), техника Apple (iPhone, MacBook на M-процессорах, iPad Pro/Air, Apple Watch, AirPods Pro/Max),
  популярные фото/видео камеры и объективы (Sony, Canon, GoPro, Insta360), мощные игровые ноутбуки и видеокарты.
- is_liquid = false для всего нишевого, устаревшего или труднопродаваемого: очистители воздуха,
  старые MacBook на Intel, офисные мониторы, проекторы, бытовая техника, обычные Android-смартфоны.

КРУПНАЯ ТЕХНИКА: для крупногабаритной бытовой техники, которую нельзя отправить через Zásilkovna / Balíkovna
(стиральные и сушильные машины, холодильники, посудомойки, плиты, телевизоры от 43 дюймов и больше)
ставь "is_target_item": false и "is_liquid": false.

СКАМ: если цена подозрительно низкая для этой модели, продавец зовёт в WhatsApp/Telegram, просит предоплату
или текст похож на шаблон мошенника — ставь deal_score не выше 3 и начни summary_ru с «⚠️ Возможен скам».

Верни СТРОГО JSON без пояснений и без markdown:
{{"is_target_item": bool, "is_broken": bool, "is_liquid": bool,
"estimated_market_used_czk": int, "deal_score": int, "summary_ru": str}}

is_target_item — это сам товар (не аксессуар, не запчасти, не покупка/«sháním»).
is_broken — есть дефект, неисправность или продаётся без проверки.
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


def ask_gemini(ad, desc):
    """Перебирает модели из GEMINI_MODELS по очереди. Первая, что вернула 200 и
    валидный JSON, — результат. Если не ответила ни одна — None (лот не пишем в базу)."""
    prompt = PROMPT.format(title=ad["title"], price=ad["price"], city=ad["city"] or "?",
                           desc=desc or "(пусто)", sale_info=sale_info(ad))
    payload = {
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"responseMimeType": "application/json"},
    }
    for model in GEMINI_MODELS:
        url = GEMINI_URL.format(model=model)
        try:
            r = requests.post(url, json=payload, timeout=15,
                              headers={"Content-Type": "application/json", "x-goog-api-key": GEMINI_API_KEY})
        except requests.exceptions.Timeout:
            log("  модель %s недоступна (таймаут 15 с), пробую следующую..." % model)
            continue
        except Exception as e:
            log("  модель %s недоступна (%s), пробую следующую..." % (model, type(e).__name__))
            continue

        if r.status_code != 200:
            log("  модель %s недоступна (%s), пробую следующую..." % (model, r.status_code))
            continue

        try:
            text = r.json()["candidates"][0]["content"]["parts"][0]["text"]
            text = re.sub(r"^```(?:json)?|```$", "", text.strip(), flags=re.M).strip()
            data = json.loads(text)
            if isinstance(data, list) and data:
                data = data[0]
            if not isinstance(data, dict):
                raise ValueError("ответ не JSON-объект")
        except Exception as e:
            log("  модель %s вернула неверный ответ (%s), пробую следующую..." % (model, e))
            continue

        log("  ответила модель: %s" % model)
        return data

    log("  ✗ ни одна модель из списка не ответила")
    return None


def is_good_deal(ad, g):
    try:
        market = int(g.get("estimated_market_used_czk") or 0)
        score = int(g.get("deal_score") or 0)
    except (TypeError, ValueError):
        return False
    price = ad["price"]
    return (g.get("is_target_item") is True
            and g.get("is_broken") is False
            and g.get("is_liquid") is True
            and score >= MIN_DEAL_SCORE
            and market > 0
            and price <= market * MAX_PRICE_RATIO
            and (market - price) >= MIN_SAVING_CZK)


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


def tg_deal(ad, g, photo):
    market = int(g["estimated_market_used_czk"])
    saving = market - ad["price"]
    text = ("%s\n\n💰 Цена: %s Kč\n📊 Рынок (б/у): ~%s Kč\n💸 Экономия: ~%s Kč (%d%%)\n"
            "⭐ Оценка: %s/10\n📍 %s\n\n%s\n\n🔗 %s") % (
        tg_header(ad), ad["price"], market, saving, round(saving * 100 / market),
        g.get("deal_score"), ad["city"] or "—", g.get("summary_ru", ""), ad["url"])
    if photo:
        ok = tg_api("sendPhoto", {"chat_id": TELEGRAM_CHAT_ID, "photo": photo,
                                  "caption": text[:1000]})
        if ok:
            return True
        log("sendPhoto не удался, отправляю текстом")
    return tg_text(text)


# ------------------------------ ЛОГИКА ----------------------------
def evaluate(conn, ad, sb=None):
    """Открывает лот, спрашивает Gemini, шлёт в Telegram при успехе. Возвращает True,
    если лот обработан (можно помечать как просмотренный)."""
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

    g = ask_gemini(ad, desc)
    if not isinstance(g, dict):
        log("  ✗ Gemini не дал ответ, лот будет проверен позже")
        return False
    log("  Gemini: %s" % json.dumps(g, ensure_ascii=False))
    if is_good_deal(ad, g):
        log("  ✅ ВЫГОДНАЯ НАХОДКА — отправляю в Telegram")
        tg_deal(ad, g, photo)
    else:
        log("  — не проходит критерии, пропускаю")
    return True


def handle_new_ads(conn, new_ads, first_run, counter, sb=None):
    """Общая обработка новых лотов (Bazoš и Aukro). counter[0] — сколько тестовых проверок осталось."""
    for ad in new_ads:
        ok, reason = passes_prefilter(ad)
        if not ok:
            log("  × %s: %s" % (ad["title"][:50], reason))
            db_mark(conn, ad["id"])
            continue
        if first_run:
            if counter[0] > 0:
                counter[0] -= 1
                log("  [первый запуск] тестовая проверка через Gemini")
                if evaluate(conn, ad, sb):
                    db_mark(conn, ad["id"])
            else:
                db_mark(conn, ad["id"])  # тихо сохраняем как просмотренное
            continue
        if evaluate(conn, ad, sb):
            db_mark(conn, ad["id"])


def run_cycle(conn, first_run):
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

        # Вся первая страница — TOP: листаем с шагом 40 до первой страницы с обычными лотами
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
        new_ads = [a for a in ads if not db_is_seen(conn, a["id"])]
        log("  новых: %d" % len(new_ads))
        handle_new_ads(conn, new_ads, first_run, counter)


def run_cycle_aukro(conn, sb=None):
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
            handle_new_ads(conn, new_ads, aukro_first, counter, sb)


def main():
    log("Старт. База: %s" % DB_PATH)
    if not GEMINI_API_KEY:
        log("⚠ GEMINI_API_KEY пуст — запросы к Gemini вернут 401/403")
    conn = db_connect()
    first_run = db_count(conn) == 0
    if first_run:
        log("База пуста: первый запуск (2 тестовые проверки, остальное — в «просмотренные»)")

    # Один полный проход: Bazoš, затем Aukro. Ошибка/429 на одной площадке не мешает другой.
    try:
        run_cycle(conn, first_run)
    except RateLimited as e:
        log("⚠ 429 Too Many Requests на Bazoš (%s) — завершаю проход, следующий запуск повторит" % e)
    except Exception as e:
        log("⚠ Неожиданная ошибка прохода Bazoš: %s" % e)

    if AUKRO_ENABLED:
        browser_started = False
        try:
            if SB is not None:
                # одна общая сессия браузера на весь проход: cookie cf_clearance сохраняется
                with SB(uc=True, xvfb=True) as sb:
                    browser_started = True
                    fetch_aukro_html("https://aukro.cz", sb)
                    fetch_aukro_html("https://aukro.cz", sb)
                    run_cycle_aukro(conn, sb)
            else:
                log("SeleniumBase не установлен — Aukro через requests (Cloudflare может блокировать)")
                run_cycle_aukro(conn)
        except RateLimited as e:
            log("⚠ 429 Too Many Requests на Aukro (%s) — завершаю проход, следующий запуск повторит" % e)
        except Exception as e:
            log("⚠ Ошибка прохода Aukro: %s" % e)
            if SB is not None and not browser_started:
                log("  браузер не запустился — пробую Aukro через requests")
                try:
                    run_cycle_aukro(conn)
                except Exception as e2:
                    log("⚠ Ошибка прохода Aukro (requests): %s" % e2)

    conn.close()
    tg_text("OK: Bazos + Aukro scan done")
    log("Проход завершён")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        log("Остановлено пользователем")
