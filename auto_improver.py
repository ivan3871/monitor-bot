#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
auto_improver.py — ночной AI-Maintainer для monitor.py.
Читает last_run.log + monitor.py + недавнюю историю из ai_changelog.md,
находит реальные баги/шум парсера через Gemini API, применяет точечные правки,
проверяет py_compile + --dry-run, ведёт историю в ai_changelog.md и сохраняет
отчёт в .ai_fix_summary.txt.
"""

import json
import os
import re
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone

import requests

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
MONITOR_PATH = os.path.join(BASE_DIR, "monitor.py")
LOG_PATH = os.path.join(BASE_DIR, "last_run.log")
SUMMARY_PATH = os.path.join(BASE_DIR, ".ai_fix_summary.txt")
CHANGELOG_PATH = os.path.join(BASE_DIR, "ai_changelog.md")
BACKUP_PATH = MONITOR_PATH + ".ai_bak"

GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
TELEGRAM_BOT_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "").strip()

MODELS = [
    "gemini-3.5-flash-lite",
    "gemini-3.1-flash-lite",
    "gemini-3-flash-preview",
    "gemini-flash-latest",
]

GEMINI_URL = "https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"

SYSTEM_PROMPT = """Ты — Senior Python Maintainer проекта monitor.py (парсер чешских досок объявлений Bazoš.cz и Sbazar.cz).
Тебе переданы:
1) Свежий лог последнего прогона бота (`last_run.log`).
2) История прошлых исправлений (`ai_changelog.md` — последние записи).
3) Исходный код `monitor.py`.

Твоя задача — найти ТОЛЬКО реальные, воспроизводимые проблемы, которые видны в логе и коде:
1. Падения, необработанные исключения, таймауты или синтаксические ошибки.
2. Кривые поисковые запросы в строках `🌐 n < 3 — живой поиск цен: «...»` (например: чешские предлоги вроде `se`/`pro`/`bez`, маркетинговые слова вроде `amoled`/`sapphire`, мусорные цифры от цен, дат или ОЗУ).
3. Ложные срабатывания предфильтра (`hard_prefilter` / `_NON_DEVICE_KEYWORDS`) на нормальную электронику из-за совпадения подстрок или неверного контекста.
4. Неправильная классификация бренда/категории устройства в `DEVICE_PATTERNS` / `extract_model_signature` (например, чужой бренд попал в другую категорию, или объектив «pro SONY E» попал в бренд `sony`).

ЖЁСТКИЕ ПРАВИЛА:
- Если в логе всё работает чисто, ошибок нет, поисковые запросы чистые и фильтры срабатывают адекватно — ОБЯЗАТЕЛЬНО верни `{"has_issues": false, "summary_ru": "", "edits": []}`. Не выдумывай косметические правки ради правок!
- Учитывай историю прошлых исправлений: НЕ отменяй и НЕ переписывай обратно уже добавленные правила/фильтры/ключевые слова без явной ошибки в свежем `last_run.log`. Не ходи по кругу!
- Не меняй пороги цен, расписание, логику Telegram-уведомлений и структуру баз `bazos_seen.db` / `bazos_prices.json`.
- Делай правки максимально компактными (1–3 небольших блока, не переписывай полфайла).
- Каждый элемент в `edits` должен содержать:
  * `search`: ТОЧНЫЙ, посимвольно совпадающий уникальный фрагмент кода из `monitor.py` (с сохранением всех отступов), который встречается в файле ровно 1 раз. Идеально — 1–3 строки, скопированные из кода БЕЗ изменений, включая ведущие пробелы.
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
    try:
        return json.loads(t)
    except Exception as e:
        print("JSON parse error: %s | raw[:300]=%r" % (e, t[:300]), flush=True)
        return None


def call_gemini(prompt):
    if not GEMINI_API_KEY:
        print("GEMINI_API_KEY is empty", flush=True)
        return None, None
    payload = {
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {
            "responseMimeType": "application/json",
            "temperature": 0.1,
        },
    }
    headers = {
        "Content-Type": "application/json",
        "x-goog-api-key": GEMINI_API_KEY,
    }
    for model in MODELS:
        url = GEMINI_URL.format(model=model)
        for attempt in range(2):
            try:
                r = requests.post(url, json=payload, timeout=120, headers=headers)
                if r.status_code == 200:
                    cand = r.json()["candidates"][0]
                    parts = (cand.get("content") or {}).get("parts") or []
                    text = "".join(p.get("text", "") for p in parts if isinstance(p, dict))
                    parsed = _extract_json(text)
                    if parsed is not None:
                        print("Gemini %s responded OK" % model, flush=True)
                        return parsed, model
                    print("Gemini %s returned unparsable JSON, trying next model" % model, flush=True)
                    break
                print("Gemini %s HTTP %s: %s" % (model, r.status_code, r.text[:200]), flush=True)
                if r.status_code in (429, 503) and attempt == 0:
                    time.sleep(3)
                    continue
                break
            except Exception as e:
                print("Gemini %s error: %s" % (model, e), flush=True)
                if attempt == 0:
                    time.sleep(2)
                    continue
                break
        time.sleep(2)
    return None, None


def _normalize_lines(s):
    return [line.rstrip() for line in s.replace("\r\n", "\n").split("\n")]


def apply_single_edit(code_text, search, replace):
    norm_code = code_text.replace("\r\n", "\n")
    norm_search = search.replace("\r\n", "\n")
    norm_replace = replace.replace("\r\n", "\n")

    cnt = norm_code.count(norm_search)
    if cnt == 1:
        return norm_code.replace(norm_search, norm_replace, 1), None
    if cnt > 1:
        return None, "match count=%d (expected 1, exact)" % cnt

    code_lines = norm_code.split("\n")
    code_lines_stripped = [l.rstrip() for l in code_lines]
    search_lines_stripped = _normalize_lines(norm_search)
    if search_lines_stripped and search_lines_stripped[-1] == "":
        search_lines_stripped.pop()
    n = len(search_lines_stripped)
    if n == 0:
        return None, "empty search"

    matches = []
    for i in range(len(code_lines_stripped) - n + 1):
        if code_lines_stripped[i:i + n] == search_lines_stripped:
            matches.append(i)

    if len(matches) == 1:
        idx = matches[0]
        new_lines = code_lines[:idx] + norm_replace.split("\n") + code_lines[idx + n:]
        return "\n".join(new_lines), None

    return None, "match count=%d (expected 1)" % len(matches)


def try_apply_edits(code_text, edits):
    if not isinstance(edits, list):
        return None, "edits is not a list"
    if not all(isinstance(e, dict) for e in edits):
        return None, "edits contains non-dict items"

    updated_code = code_text
    for idx, edit in enumerate(edits, 1):
        search = edit.get("search") or ""
        replace = edit.get("replace")
        if not search or replace is None:
            return None, "Edit #%d invalid (empty search/replace)" % idx
        updated_code, err = apply_single_edit(updated_code, search, replace)
        if err:
            preview = search.strip().splitlines()[0][:80] if search.strip() else ""
            return None, "Edit #%d search failed (%s): «%s»" % (idx, err, preview)
    return updated_code, None


def make_backup():
    try:
        shutil.copy2(MONITOR_PATH, BACKUP_PATH)
        return True
    except Exception as e:
        print("Backup failed: %s" % e, flush=True)
        return False


def rollback():
    if os.path.exists(BACKUP_PATH):
        try:
            shutil.copy2(BACKUP_PATH, MONITOR_PATH)
            os.remove(BACKUP_PATH)
            return True
        except Exception as e:
            print("File rollback failed: %s" % e, flush=True)
            return False
    print("Rollback skipped: backup file not found", flush=True)
    return False


def cleanup_backup():
    if os.path.exists(BACKUP_PATH):
        try:
            os.remove(BACKUP_PATH)
        except Exception:
            pass


def run_self_checks():
    try:
        c1 = subprocess.run(
            [sys.executable, "-m", "py_compile", MONITOR_PATH],
            cwd=BASE_DIR,
            capture_output=True,
            text=True,
            timeout=30,
        )
    except subprocess.TimeoutExpired:
        return False, "py_compile timeout after 30s"

    if c1.returncode != 0:
        return False, "py_compile failed: %s" % (c1.stderr or c1.stdout)[:300]

    try:
        c2 = subprocess.run(
            [sys.executable, MONITOR_PATH, "--dry-run", "--max-seconds", "25"],
            cwd=BASE_DIR,
            capture_output=True,
            text=True,
            timeout=60,
        )
    except subprocess.TimeoutExpired:
        return False, "--dry-run timeout after 60s"

    if c2.returncode != 0:
        return False, "--dry-run failed: %s" % (c2.stderr or c2.stdout)[-300:]

    return True, "OK"


def _trim_tail(text, max_chars):
    if len(text) <= max_chars:
        return text
    return "...(обрезано начало)...\n" + text[-max_chars:]


def load_recent_changelog(max_entries=15, max_chars=12000):
    if not os.path.exists(CHANGELOG_PATH):
        return "(история пока пуста)"
    try:
        with open(CHANGELOG_PATH, "r", encoding="utf-8") as f:
            content = f.read().strip()
        if not content:
            return "(история пока пуста)"
        entries = re.split(r"(?m)^## ", content)
        headers = []
        blocks = []
        for part in entries:
            part = part.strip()
            if not part:
                continue
            if not part.startswith("20") and not blocks:
                headers.append(part)
            else:
                blocks.append("## " + part)
        recent = blocks[-max_entries:] if blocks else [content]
        joined = "\n\n".join(recent)
        return _trim_tail(joined, max_chars)
    except Exception:
        return "(не удалось прочитать историю)"


def append_changelog(model_name, summary_ru, edits):
    now_str = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
    if not os.path.exists(CHANGELOG_PATH):
        header = "# AI Maintainer Changelog\n\nИстория автоматических исправлений `monitor.py`.\n\n"
    else:
        header = ""

    edit_lines = []
    for idx, e in enumerate(edits, 1):
        s_short = (e.get("search") or "").strip().replace("\n", " / ")[:120]
        r_short = (e.get("replace") or "").strip().replace("\n", " / ")[:120]
        edit_lines.append("- Блок #%d: `%s` → `%s`" % (idx, s_short, r_short))

    entry = (
        "%s## %s | модель: %s\n"
        "- **Что исправлено:** %s\n"
        "%s\n\n"
        % (header, now_str, model_name or "unknown", summary_ru, "\n".join(edit_lines))
    )

    with open(CHANGELOG_PATH, "a", encoding="utf-8") as f:
        f.write(entry)


def build_review_report(model_name, summary_ru, edits):
    lines = [
        "AI Maintainer применил правку в monitor.py",
        "Модель: %s" % (model_name or "unknown"),
        "Суть: %s" % summary_ru,
        "Изменено блоков: %d" % len(edits),
    ]
    for idx, e in enumerate(edits, 1):
        lines.append("")
        lines.append("--- Блок #%d (было) ---" % idx)
        lines.append((e.get("search") or "").strip())
        lines.append("--- Блок #%d (стало) ---" % idx)
        lines.append((e.get("replace") or "").strip())
    return "\n".join(lines)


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

    changelog_text = load_recent_changelog()
    trimmed_log = _trim_tail(log_text, 25000)
    trimmed_code = _trim_tail(code_text, 160000)

    base_prompt = (
        "%s\n\n=== ИСТОРИЯ ПРОШЛЫХ ПРАВОК (AI_CHANGELOG.MD) ===\n%s\n\n"
        "=== LAST_RUN.LOG ===\n%s\n\n=== MONITOR.PY ===\n%s"
        % (SYSTEM_PROMPT, changelog_text, trimmed_log, trimmed_code)
    )

    result, used_model = call_gemini(base_prompt)
    if not isinstance(result, dict):
        print("NO_CHANGES (Gemini unavailable)", flush=True)
        return 0

    if not result.get("has_issues"):
        print("NO_CHANGES", flush=True)
        return 0

    summary_ru = (result.get("summary_ru") or "Автоматическое исправление парсера").strip()
    print("Gemini proposed fix: %s" % summary_ru, flush=True)

    edits = result.get("edits") or []
    if not isinstance(edits, list) or not edits:
        print("NO_CHANGES (empty or malformed edits)", flush=True)
        return 0

    updated_code, err = try_apply_edits(code_text, edits)
    if err:
        print("First attempt failed: %s — retrying with strict context..." % err, flush=True)
        retry_prompt = (
            "%s\n\nПРЕДЫДУЩАЯ ПОПЫТКА ПРИМЕНЕНИЯ ПАТЧА НЕ УДАЛАСЬ:\n%s\n"
            "Исправь `search` так, чтобы каждый блок посимвольно и уникально совпадал "
            "с `MONITOR.PY` выше (включая ведущие пробелы-отступы). Не меняй `replace` без необходимости."
            % (base_prompt, err)
        )
        result2, used_model2 = call_gemini(retry_prompt)
        if isinstance(result2, dict) and result2.get("has_issues"):
            edits2 = result2.get("edits") or []
            if isinstance(edits2, list) and edits2:
                summary_ru = (result2.get("summary_ru") or summary_ru).strip()
                if used_model2:
                    used_model = used_model2
                updated_code, err = try_apply_edits(code_text, edits2)

    if err or not updated_code:
        print("Aborting patch: %s" % (err or "no code"), flush=True)
        return 0

    if updated_code == code_text:
        print("NO_CHANGES (no diff after replace)", flush=True)
        return 0

    if not make_backup():
        print("Aborting patch: backup failed", flush=True)
        return 0

    try:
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

        append_changelog(used_model, summary_ru, edits)
        report_text = build_review_report(used_model, summary_ru, edits)

        with open(SUMMARY_PATH, "w", encoding="utf-8") as f:
            f.write(summary_ru + "\n")

        cleanup_backup()
        print("PATCH_APPLIED: %s" % summary_ru, flush=True)
        send_telegram("✅ %s" % report_text)
        return 0
    except Exception as e:
        rollback()
        print("Unexpected error, rolled back: %s" % e, flush=True)
        return 0


if __name__ == "__main__":
    sys.exit(main())
