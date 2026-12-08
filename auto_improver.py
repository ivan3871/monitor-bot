#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
auto_improver.py — ночной AI-Maintainer для monitor.py.
Читает last_run.log + monitor.py, находит реальные баги/шум парсера через Gemini API,
применяет точечные правки, проверяет py_compile + --dry-run и при успехе сохраняет .ai_fix_summary.txt.
"""

import json
import os
import re
import subprocess
import sys
import time

import requests

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
MONITOR_PATH = os.path.join(BASE_DIR, "monitor.py")
LOG_PATH = os.path.join(BASE_DIR, "last_run.log")
SUMMARY_PATH = os.path.join(BASE_DIR, ".ai_fix_summary.txt")

GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
TELEGRAM_BOT_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "").strip()

MODELS = [
    "gemini-3-flash-preview",
    "gemini-3.5-flash-lite",
    "gemini-flash-latest",
]

GEMINI_URL = "https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"

SYSTEM_PROMPT = """Ты — Senior Python Maintainer проекта monitor.py (парсер чешских досок объявлений Bazoš.cz и Sbazar.cz).
Тебе переданы:
1) Свежий лог последнего прогона бота (`last_run.log`).
2) Исходный код `monitor.py`.

Твоя задача — найти ТОЛЬКО реальные, воспроизводимые проблемы, которые видны в логе и коде:
1. Падения, необработанные исключения, таймауты или синтаксические ошибки.
2. Кривые поисковые запросы в строках `🌐 n < 3 — живой поиск цен: «...»` (например: чешские предлоги вроде `se`/`pro`/`bez`, маркетинговые слова вроде `amoled`/`sapphire`, мусорные цифры от цен, дат или ОЗУ).
3. Ложные срабатывания предфильтра (`hard_prefilter` / `_NON_DEVICE_KEYWORDS`) на нормальную электронику из-за совпадения подстрок или неверного контекста.
4. Неправильная классификация бренда/категории устройства в `DEVICE_PATTERNS` / `extract_model_signature` (например, чужой бренд попал в другую категорию).

ЖЁСТКИЕ ПРАВИЛА:
- Если в логе всё работает чисто, ошибок нет, поисковые запросы чистые и фильтры срабатывают адекватно — ОБЯЗАТЕЛЬНО верни `{"has_issues": false, "summary_ru": "", "edits": []}`. Не выдумывай косметические правки ради правок!
- Не меняй пороги цен, расписание, логику Telegram-уведомлений и структуру баз `bazos_seen.db` / `bazos_prices.json`.
- Каждый элемент в `edits` должен содержать:
  * `search`: ТОЧНЫЙ, посимвольно совпадающий уникальный фрагмент кода из `monitor.py` (с сохранением всех отступов), который встречается в файле ровно 1 раз.
  * `replace`: исправленный фрагмент кода.

Верни СТРОГО валидный JSON без markdown и без пояснений:
{
  "has_issues": bool,
  "summary_ru": "Краткое и понятное описание найденной проблемы и исправления на русском (1-3 предложения)",
  "edits": [
    {"search": "...", "replace": "..."}
  ]
}"""


def send_telegram(text):
    if not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        return
    try:
        requests.post(
            "https://api.telegram.org/bot%s/sendMessage" % TELEGRAM_BOT_TOKEN,
            data={"chat_id": TELEGRAM_CHAT_ID, "text": text[:4000]},
            timeout=10,
        )
    except Exception:
        pass


def _extract_json(raw):
    t = (raw or "").strip()
    t = re.sub(r"^```(?:json|JSON)?\s*", "", t)
    t = re.sub(r"\s*```$", "", t).strip()
    if not t.startswith("{"):
        m = re.search(r"\{.*\}", t, re.S)
        if m:
            t = m.group(0)
    return json.loads(t)


def call_gemini(prompt):
    if not GEMINI_API_KEY:
        print("GEMINI_API_KEY is empty", flush=True)
        return None
    payload = {
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {
            "responseMimeType": "application/json",
            "temperature": 0.1,
        },
    }
    for model in MODELS:
        url = GEMINI_URL.format(model=model)
        try:
            r = requests.post(
                url,
                json=payload,
                timeout=45,
                headers={
                    "Content-Type": "application/json",
                    "x-goog-api-key": GEMINI_API_KEY,
                },
            )
            if r.status_code == 200:
                cand = r.json()["candidates"][0]
                parts = (cand.get("content") or {}).get("parts") or []
                text = "".join(p.get("text", "") for p in parts if isinstance(p, dict))
                return _extract_json(text)
            print("Gemini %s HTTP %s: %s" % (model, r.status_code, r.text[:200]), flush=True)
        except Exception as e:
            print("Gemini %s error: %s" % (model, e), flush=True)
        time.sleep(2)
    return None


def rollback():
    subprocess.run(["git", "checkout", "--", "monitor.py"], cwd=BASE_DIR, check=False)


def run_self_checks():
    c1 = subprocess.run(
        [sys.executable, "-m", "py_compile", MONITOR_PATH],
        cwd=BASE_DIR,
        capture_output=True,
        text=True,
    )
    if c1.returncode != 0:
        return False, "py_compile failed: %s" % (c1.stderr or c1.stdout)[:300]

    c2 = subprocess.run(
        [sys.executable, MONITOR_PATH, "--dry-run", "--max-seconds", "25"],
        cwd=BASE_DIR,
        capture_output=True,
        text=True,
        timeout=40,
    )
    if c2.returncode != 0:
        return False, "--dry-run failed: %s" % (c2.stderr or c2.stdout)[-300:]

    return True, "OK"


def main():
    if os.path.exists(SUMMARY_PATH):
        os.remove(SUMMARY_PATH)

    if not os.path.exists(LOG_PATH):
        print("NO_CHANGES (last_run.log not found yet)", flush=True)
        return 0

    with open(LOG_PATH, "r", encoding="utf-8") as f:
        log_text = f.read().strip()

    if not log_text:
        print("NO_CHANGES (last_run.log is empty)", flush=True)
        return 0

    with open(MONITOR_PATH, "r", encoding="utf-8") as f:
        code_text = f.read()

    prompt = (
        "%s\n\n=== LAST_RUN.LOG ===\n%s\n\n=== MONITOR.PY ===\n%s"
        % (SYSTEM_PROMPT, log_text, code_text)
    )

    result = call_gemini(prompt)
    if not isinstance(result, dict):
        print("NO_CHANGES (Gemini unavailable)", flush=True)
        return 0

    if not result.get("has_issues"):
        print("NO_CHANGES", flush=True)
        return 0

    edits = result.get("edits") or []
    summary_ru = (result.get("summary_ru") or "Автоматическое исправление парсера").strip()
    if not edits:
        print("NO_CHANGES (empty edits)", flush=True)
        return 0

    updated_code = code_text
    for idx, edit in enumerate(edits, 1):
        search = edit.get("search") or ""
        replace = edit.get("replace")
        if not search or replace is None:
            print("Invalid edit #%d — aborting" % idx, flush=True)
            return 0
        count = updated_code.count(search)
        if count != 1:
            print("Edit #%d search match count=%d (expected 1) — aborting" % (idx, count), flush=True)
            return 0
        updated_code = updated_code.replace(search, replace, 1)

    if updated_code == code_text:
        print("NO_CHANGES (no diff after replace)", flush=True)
        return 0

    with open(MONITOR_PATH, "w", encoding="utf-8") as f:
        f.write(updated_code)

    ok, check_msg = run_self_checks()
    if not ok:
        rollback()
        print("Self-check failed, rolled back: %s" % check_msg, flush=True)
        send_telegram(
            "⚠️ AI-Maintainer попытался исправить monitor.py, но автотест не прошёл — правка отменена.\n\n"
            "Причина: %s" % check_msg
        )
        return 0

    with open(SUMMARY_PATH, "w", encoding="utf-8") as f:
        f.write(summary_ru + "\n")

    print("PATCH_APPLIED: %s" % summary_ru, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
