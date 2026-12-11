# -*- coding: utf-8 -*-
"""
Çoxistifadəçili Telegram userbot meneceri.

İş prinsipi:
  * Bot (BotFather token) vasitəsilə istənilən istifadəçi öz hesabını bağlayır:
    api_id -> api_hash -> telefon -> kod -> (varsa) 2FA parol.
  * Hər istifadəçi üçün ayrıca Telethon sessiyası açılır və həmin hesab userbota çevrilir.
  * Əmrlər istənilən çatda prefiks (default ".") ilə yazılır, məsələn: .saat, .clone, .help
  * Hər istifadəçinin tənzimləmələri ayrıca saxlanılır (sqlite).

Quraşdırma:
  pip install -r requirements.txt
  python app.py
"""
from __future__ import annotations

import asyncio
import ast
import base64
import copy
import hashlib
import html
import io
import json
import logging
import math
import operator
import os
import random
import re
import secrets
import sqlite3
import string
import sys
import time
from datetime import datetime, timedelta, timezone
from urllib.parse import quote, unquote
from zoneinfo import ZoneInfo

import aiohttp
from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ParseMode
from aiogram.exceptions import TelegramBadRequest
from aiogram.filters import Command, CommandStart
from aiogram.types import BotCommand, CallbackQuery, InlineKeyboardButton, InlineKeyboardMarkup, Message
from telethon import TelegramClient, errors, events, utils
from telethon.sessions import StringSession
from telethon.tl import functions as tlf, types as tlt

__version__ = "1.0"


# --------------------------------------------------------------------------- #
#  Konfiqurasiya
# --------------------------------------------------------------------------- #
def _load_env(path: str = ".env") -> None:
    if not os.path.exists(path):
        return
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            k, v = line.split("=", 1)
            os.environ.setdefault(k.strip(), v.strip().strip('"').strip("'"))


_load_env()

BOT_TOKEN = os.getenv("BOT_TOKEN") or "9110794735:AAGtFdDpMHPkAsPLw6UTRElQq9xTxBcKmhY"  # TÖVSİYƏ: BotFather-də tokeni yenilə və BOT_TOKEN-i .env-ə yaz
DEFAULT_API_ID = 0  # istəsən öz api_id-ni yaz; 0 olsa istifadəçilərdən soruşulur
DEFAULT_API_HASH = ""  # istəsən öz api_hash-ını yaz
ADMIN_IDS = {8803598862}  # admin Telegram ID-ləri
DEFAULT_TZ = os.getenv("TZ_DEFAULT", "Asia/Baku")
DATA_DIR = os.getenv("DATA_DIR", "data")
PORT = int(os.getenv("PORT", "10000"))                          # Render özü verir
PUBLIC_URL = os.getenv("RENDER_EXTERNAL_URL", "").rstrip("/")   # Render özü verir
KEEPALIVE_SEC = 5                                               # neçə saniyədən bir sorğu getsin
os.makedirs(DATA_DIR, exist_ok=True)

logging.basicConfig(level=logging.INFO, format="%(asctime)s | %(levelname)s | %(name)s | %(message)s")
logging.getLogger("telethon").setLevel(logging.WARNING)
log = logging.getLogger("userbot")


# --------------------------------------------------------------------------- #
#  Kiçik köməkçilər
# --------------------------------------------------------------------------- #
def esc(x) -> str:
    return html.escape(str(x), quote=False)


def norm(s: str) -> str:
    return s.lower().translate(str.maketrans("əöüçşğı", "eoucsgi"))


def fullname(u) -> str:
    parts = [getattr(u, "first_name", None), getattr(u, "last_name", None)]
    return " ".join(p for p in parts if p) or getattr(u, "title", None) or "?"


def human(sec: float) -> str:
    sec = int(max(0, sec))
    d, sec = divmod(sec, 86400)
    h, sec = divmod(sec, 3600)
    m, s = divmod(sec, 60)
    out = []
    if d:
        out.append(f"{d} gün")
    if h:
        out.append(f"{h} saat")
    if m:
        out.append(f"{m} dəq")
    if s or not out:
        out.append(f"{s} san")
    return " ".join(out)


def parse_dur(text: str) -> int:
    """'1h30m', '45s', '2d' -> saniyə. Tapılmasa 0."""
    total = 0
    mult = {"s": 1, "m": 60, "h": 3600, "d": 86400, "w": 604800}
    for n, u in re.findall(r"(\d+)\s*([smhdw])", text.lower()):
        total += int(n) * mult[u]
    return total


def get_tz(name: str):
    try:
        return ZoneInfo(name)
    except Exception:
        try:
            return ZoneInfo(DEFAULT_TZ)
        except Exception:
            return timezone(timedelta(hours=4))


def _digit_table(start: int) -> list[str]:
    return [chr(start + i) for i in range(10)]


STYLES: list[list[str]] = [
    list("0123456789"),
    _digit_table(0x1D7CE),                       # qalın
    _digit_table(0x1D7D8),                       # ikiqat xətt
    _digit_table(0x1D7E2),                       # sans
    _digit_table(0x1D7EC),                       # sans qalın
    _digit_table(0x1D7F6),                       # monospace
    ["⓪"] + [chr(0x2460 + i) for i in range(9)],  # dairəli
    list("⁰¹²³⁴⁵⁶⁷⁸⁹"),
    list("₀₁₂₃₄₅₆₇₈₉"),
]


def stylize(text: str, idx: int) -> str:
    table = STYLES[idx % len(STYLES)]
    return "".join(table[int(ch)] if ch in "0123456789" else ch for ch in text)


DAYS_AZ = ["Bazar ertəsi", "Çərşənbə axşamı", "Çərşənbə", "Cümə axşamı", "Cümə", "Şənbə", "Bazar"]

# təhlükəsiz kalkulyator
_OPS = {
    ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul, ast.Div: operator.truediv,
    ast.FloorDiv: operator.floordiv, ast.Mod: operator.mod, ast.Pow: operator.pow,
    ast.USub: operator.neg, ast.UAdd: operator.pos,
}
_FUNCS = {n: getattr(math, n) for n in (
    "sqrt", "sin", "cos", "tan", "log", "log10", "exp", "floor", "ceil", "fabs", "factorial", "radians", "degrees")}
_FUNCS.update({"abs": abs, "round": round})
_CONST = {"pi": math.pi, "e": math.e}


def safe_eval(node):
    if isinstance(node, ast.Expression):
        return safe_eval(node.body)
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
        return node.value
    if isinstance(node, ast.Name) and node.id in _CONST:
        return _CONST[node.id]
    if isinstance(node, ast.BinOp) and type(node.op) in _OPS:
        left, right = safe_eval(node.left), safe_eval(node.right)
        if isinstance(node.op, ast.Pow) and abs(right) > 1000:
            raise ValueError("qüvvət çox böyükdür")
        return _OPS[type(node.op)](left, right)
    if isinstance(node, ast.UnaryOp) and type(node.op) in _OPS:
        return _OPS[type(node.op)](safe_eval(node.operand))
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in _FUNCS:
        args = [safe_eval(a) for a in node.args]
        if node.func.id == "factorial" and args and args[0] > 500:
            raise ValueError("faktorial çox böyükdür")
        return _FUNCS[node.func.id](*args)
    raise ValueError("dəstəklənməyən ifadə")


HTTP_HEADERS = {"User-Agent": "Mozilla/5.0 (compatible; TelegramUserbot/1.0)", "Accept": "application/json, text/plain, */*"}


async def http_json(url: str, **params):
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15), headers=HTTP_HEADERS) as s:
        async with s.get(url, params=params) as r:
            return await r.json(content_type=None)


async def http_text(url: str, **params) -> str:
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15), headers=HTTP_HEADERS) as s:
        async with s.get(url, params=params) as r:
            return await r.text()


# --------------------------------------------------------------------------- #
#  Verilənlər bazası
# --------------------------------------------------------------------------- #
DEFAULTS = {
    "prefix": ".",
    "tz": DEFAULT_TZ,
    "saat": False, "saat_fmt": "{time} {name}", "saat_style": 0, "base_first": None,
    "bsaat": False, "bsaat_fmt": "{bio} | 🕒 {time}", "base_bio": None,
    "cloned": False, "backup": None, "clone_photo": None,
    "afk": False, "afk_reason": "", "afk_since": 0,
    "autoread": False,
    "ttlsave": True,   # 1 dəfəlik (özünü məhv edən) şəkil/video/səsləri avtomatik Saxlanmışlara at
    "disabled": [],
    "city": "Baku",
    "notes": {}, "todos": [], "filters": {}, "reminders": [],
}


class DB:
    def __init__(self, path: str):
        self.conn = sqlite3.connect(path, check_same_thread=False)
        self.conn.execute(
            "CREATE TABLE IF NOT EXISTS users (uid INTEGER PRIMARY KEY, api_id INTEGER, "
            "api_hash TEXT, session TEXT, settings TEXT DEFAULT '{}')")
        self.conn.commit()

    def get(self, uid: int):
        row = self.conn.execute("SELECT uid, api_id, api_hash, session, settings FROM users WHERE uid=?", (uid,)).fetchone()
        return self._row(row)

    def all(self):
        return [self._row(r) for r in self.conn.execute("SELECT uid, api_id, api_hash, session, settings FROM users")]

    @staticmethod
    def _row(row):
        if not row:
            return None
        settings = copy.deepcopy(DEFAULTS)
        try:
            settings.update(json.loads(row[4] or "{}"))
        except Exception:
            pass
        return {"uid": row[0], "api_id": row[1], "api_hash": row[2], "session": row[3], "settings": settings}

    def save(self, uid, api_id, api_hash, session, settings):
        self.conn.execute(
            "INSERT INTO users (uid, api_id, api_hash, session, settings) VALUES (?,?,?,?,?) "
            "ON CONFLICT(uid) DO UPDATE SET api_id=excluded.api_id, api_hash=excluded.api_hash, "
            "session=excluded.session, settings=excluded.settings",
            (uid, api_id, api_hash, session, json.dumps(settings, ensure_ascii=False)))
        self.conn.commit()

    def save_settings(self, uid, settings):
        self.conn.execute("UPDATE users SET settings=? WHERE uid=?", (json.dumps(settings, ensure_ascii=False), uid))
        self.conn.commit()

    def delete(self, uid):
        self.conn.execute("DELETE FROM users WHERE uid=?", (uid,))
        self.conn.commit()


db = DB(os.path.join(DATA_DIR, "userbots.sqlite3"))
RUNNING: dict[int, "UserBot"] = {}


# --------------------------------------------------------------------------- #
#  Əmr reyestri
# --------------------------------------------------------------------------- #
CATS = ["Profil", "Məlumat", "Mesaj", "Qrup", "Avto", "Qeyd", "Alət", "Çat", "Sistem",
        "Çevirmə", "Vahid", "Şrift", "Mətn", "Kod", "Ədəd", "Hesab", "Tarix", "Bürc", "Saatlar", "Hava", "Əyləncə",
        "Fakt", "Üz", "Maliyyə", "Şəbəkə", "Təəccüb"]
CAT_ICONS = {"Profil": "👤", "Məlumat": "ℹ️", "Mesaj": "✉️", "Qrup": "🛡", "Avto": "🤖",
             "Qeyd": "📝", "Alət": "🧰", "Çat": "💬", "Sistem": "⚙️",
             "Çevirmə": "🔁", "Vahid": "💾", "Şrift": "🔠", "Mətn": "✏️", "Kod": "🔐", "Ədəd": "🔢", "Hesab": "🧮", "Tarix": "📅", "Bürc": "🔮", "Saatlar": "🕒", "Hava": "🌤", "Əyləncə": "🎲", "Fakt": "🤯", "Üz": "😎", "Maliyyə": "💱", "Şəbəkə": "🌐", "Təəccüb": "😮"}
PROTECTED = {"on", "off", "help", "cmds", "disabled", "prefix", "logout"}


class Cmd:
    __slots__ = ("name", "fn", "cat", "desc", "usage", "aliases")

    def __init__(self, name, fn, cat, desc, usage, aliases):
        self.name, self.fn, self.cat, self.desc, self.usage, self.aliases = name, fn, cat, desc, usage, aliases


REGISTRY: dict[str, Cmd] = {}
CMDS: list[Cmd] = []


def cmd(name: str, cat: str, desc: str, usage: str = "", aliases: tuple = ()):
    def deco(fn):
        c = Cmd(name, fn, cat, desc, usage, aliases)
        CMDS.append(c)
        REGISTRY[name] = c
        for a in aliases:
            REGISTRY[a] = c
        return fn
    return deco


def help_overview(p: str) -> str:
    lines = [f"<b>📚 Userbot əmrləri</b> — cəmi <b>{len(CMDS)}</b> əmr", ""]
    for cat in CATS:
        n = sum(1 for c in CMDS if c.cat == cat)
        lines.append(f"{CAT_ICONS[cat]} <b>{cat}</b> ({n}) — <code>{p}help {norm(cat)}</code>")
    lines += ["", f"Əmr haqqında: <code>{p}help əmr_adı</code>", f"Söndür/yandır: <code>{p}off əmr</code> / <code>{p}on əmr</code>"]
    return "\n".join(lines)


def help_category(cat: str, p: str) -> str:
    lines = [f"<b>{CAT_ICONS[cat]} {cat}</b>", ""]
    for c in CMDS:
        if c.cat == cat:
            u = f" {c.usage}" if c.usage else ""
            lines.append(f"<code>{esc(p + c.name + u)}</code> — {esc(c.desc)}")
    return "\n".join(lines)


# --------------------------------------------------------------------------- #
#  Kontekst
# --------------------------------------------------------------------------- #
class Ctx:
    def __init__(self, ub: "UserBot", event, name: str, args: str):
        self.ub, self.client, self.e, self.name = ub, ub.client, event, name
        self.args = args.strip()
        self.s = ub.s
        self.parts = self.args.split()
        self.rest = self.parts

    async def edit(self, text: str, **kw):
        return await self.e.edit(text[:4096], **kw)

    async def flash(self, text: str, t: float = 3):
        await self.e.edit(text[:4096])
        await asyncio.sleep(t)
        try:
            await self.e.delete()
        except Exception:
            pass

    async def reply_msg(self):
        return await self.e.get_reply_message()

    async def long(self, text: str):
        """Uzun mətni 4096 limitinə görə hissələrə bölüb göndərir."""
        chunks, cur = [], ""
        for line in text.split("\n"):
            if cur and len(cur) + len(line) + 1 > 3800:
                chunks.append(cur)
                cur = ""
            cur += line + "\n"
        if cur.strip():
            chunks.append(cur)
        await self.e.edit(chunks[0].strip())
        for ch in chunks[1:]:
            await self.e.respond(ch.strip())

    async def target(self):
        """Cavab verilən mesajın sahibi, yaxud arqumentdəki @user / id."""
        self.rest = self.parts
        r = await self.e.get_reply_message()
        if r:
            return await r.get_sender()
        if self.parts:
            a = self.parts[0]
            try:
                ent = await self.client.get_entity(int(a) if re.fullmatch(r"-?\d+", a) else a)
                self.rest = self.parts[1:]
                return ent
            except Exception:
                pass
        if self.e.is_private:
            return await self.e.get_chat()
        return None


async def send_copy(client, dest, msg):
    """Mesajı göndərir. 1 dəfəlik (ttl) media referansla göndərilə bilmir, ona görə endirilib yenidən yüklənir."""
    media = getattr(msg, "media", None)
    if media is not None and getattr(media, "ttl_seconds", None):
        path = await msg.download_media(file=os.path.join(DATA_DIR, f"cp_{msg.id}_{int(time.time())}"))
        if not path:
            raise RuntimeError("media endirilə bilmədi")
        try:
            return await client.send_file(
                dest, path, caption=msg.raw_text or "",
                voice_note=bool(msg.voice), video_note=bool(msg.video_note),
                supports_streaming=bool(msg.video))
        finally:
            try:
                os.remove(path)
            except Exception:
                pass
    return await client.send_message(dest, msg)


async def text_arg(c: Ctx) -> str:
    if c.args:
        return c.args
    r = await c.reply_msg()
    return (r.raw_text or "") if r else ""


# --------------------------------------------------------------------------- #
#  UserBot
# --------------------------------------------------------------------------- #
class UserBot:
    def __init__(self, uid: int, client: TelegramClient, settings: dict, api_id: int, api_hash: str):
        self.uid, self.client, self.s = uid, client, settings
        self.api_id, self.api_hash = api_id, api_hash
        self.me = None
        self.started = time.time()
        self.afk_seen: dict[int, float] = {}
        self.tasks: set[asyncio.Task] = set()
        self._last_name = None
        self._last_bio = None

    # ---- yaşam dövrü
    async def setup(self):
        c = self.client
        c.parse_mode = "html"
        self.me = await c.get_me()
        c.add_event_handler(self.on_out, events.NewMessage(outgoing=True))
        c.add_event_handler(self.on_in, events.NewMessage(incoming=True))
        for r in list(self.s["reminders"]):
            self.schedule(r)

    def shutdown(self):
        for t in list(self.tasks):
            t.cancel()

    def save(self):
        db.save_settings(self.uid, self.s)

    def now(self) -> datetime:
        return datetime.now(get_tz(self.s["tz"]))

    # ---- saat funksiyaları
    async def apply_name_clock(self):
        s = self.s
        t = stylize(self.now().strftime("%H:%M"), s["saat_style"])
        name = s["saat_fmt"].replace("{time}", t).replace("{name}", s["base_first"] or "")[:64].strip()
        if name and name != self._last_name:
            await self.client(tlf.account.UpdateProfileRequest(first_name=name))
            self._last_name = name

    async def apply_bio_clock(self):
        s = self.s
        t = stylize(self.now().strftime("%H:%M"), s["saat_style"])
        lim = 140 if getattr(self.me, "premium", False) else 70
        base = s["base_bio"] or ""

        def build(b):
            return s["bsaat_fmt"].replace("{time}", t).replace("{bio}", b)

        txt = build(base)
        if len(txt) > lim:
            over = len(txt) - lim
            base = base[:max(0, len(base) - over - 1)].rstrip() + ("…" if len(base) > over + 1 else "")
            txt = build(base)[:lim]
        if txt != self._last_bio:
            await self.client(tlf.account.UpdateProfileRequest(about=txt))
            self._last_bio = txt

    async def tick(self):
        s = self.s
        try:
            if s["cloned"]:
                return
            if s["saat"]:
                await self.apply_name_clock()
            if s["bsaat"]:
                await self.apply_bio_clock()
        except errors.FloodWaitError as e:
            log.warning("flood wait %ss (uid=%s)", e.seconds, self.uid)
        except errors.UnauthorizedError:
            log.warning("sessiya ləğv olunub (uid=%s)", self.uid)
            await stop_userbot(self.uid)
            db.delete(self.uid)
        except Exception as e:
            log.warning("saat xətası (uid=%s): %s", self.uid, e)

    async def restore_profile(self):
        """Çıxışdan əvvəl saatı ad/bio-dan təmizləyir."""
        try:
            if self.s["saat"] and self.s["base_first"] and not self.s["cloned"]:
                await self.client(tlf.account.UpdateProfileRequest(first_name=self.s["base_first"]))
            if self.s["bsaat"] and self.s["base_bio"] is not None and not self.s["cloned"]:
                await self.client(tlf.account.UpdateProfileRequest(about=self.s["base_bio"]))
        except Exception:
            pass

    # ---- xatırlatmalar
    def schedule(self, rem: dict):
        t = asyncio.create_task(self._remind(rem))
        self.tasks.add(t)
        t.add_done_callback(self.tasks.discard)

    async def _remind(self, rem: dict):
        await asyncio.sleep(max(0, rem["at"] - time.time()))
        if rem not in self.s["reminders"]:
            return
        try:
            await self.client.send_message("me", f"⏰ <b>Xatırlatma:</b> {esc(rem['text'])}")
        finally:
            if rem in self.s["reminders"]:
                self.s["reminders"].remove(rem)
                self.save()

    # ---- gedən mesajlar (əmrlər)
    async def on_out(self, e):
        text = e.raw_text or ""
        p = self.s["prefix"]
        if not text.startswith(p) or len(text) <= len(p):
            return
        m = re.match(r"^\s*(\S+)\s*(.*)$", text[len(p):], re.S)
        if not m:
            return
        name, args = m.group(1).lower(), m.group(2)
        cm = REGISTRY.get(name)
        if not cm:
            return
        if cm.name in self.s["disabled"] and cm.name not in PROTECTED:
            try:
                await e.edit(f"⛔ <code>{esc(cm.name)}</code> söndürülüb. Yandırmaq üçün: <code>{p}on {esc(cm.name)}</code>")
            except Exception:
                pass
            return
        ctx = Ctx(self, e, name, args)
        try:
            await cm.fn(ctx)
        except errors.FloodWaitError as ex:
            await self._err(e, f"Flood limit: {ex.seconds} san gözlə")
        except errors.MessageNotModifiedError:
            pass
        except Exception as ex:
            log.exception("əmr xətası: %s", name)
            await self._err(e, f"{type(ex).__name__}: {ex}")

    @staticmethod
    async def _err(e, text: str):
        try:
            await e.edit(f"❌ <b>Xəta:</b> <code>{esc(text)[:300]}</code>")
        except Exception:
            pass

    # ---- 1 dəfəlik (view-once / self-destruct) mediaların saxlanması
    @staticmethod
    def _is_ttl(e) -> bool:
        media = getattr(e.message, "media", None)
        return bool(media is not None and getattr(media, "ttl_seconds", None))

    async def save_ttl(self, e):
        """Gələn 1 dəfəlik şəkil/video/səs/dairəvi videonu endirib Saxlanmışlara (Saved Messages) göndərir."""
        path = None
        try:
            sender = await e.get_sender()
            sid = getattr(sender, "id", 0)
            name = fullname(sender) if sender else "?"
            uname = f" (@{sender.username})" if getattr(sender, "username", None) else ""
            if e.voice:
                kind = "🎙 Səs"
            elif e.video_note:
                kind = "⭕ Dairəvi video"
            elif e.video:
                kind = "🎞 Video"
            elif e.photo:
                kind = "🖼 Şəkil"
            else:
                kind = "📎 Fayl"
            caption = (
                f"🔥 <b>1 dəfəlik {kind}</b> saxlanıldı\n"
                f"👤 <a href=\"tg://user?id={sid}\">{esc(name)}</a>{esc(uname)}\n"
                f"🆔 <code>{sid}</code>\n"
                f"🕒 {self.now().strftime('%d.%m.%Y %H:%M:%S')}"
            )
            path = await e.download_media(file=os.path.join(DATA_DIR, f"ttl_{self.uid}_{e.id}"))
            if not path:
                raise RuntimeError("media endirilə bilmədi")
            if e.video_note:  # dairəvi videoda başlıq (caption) olmur
                await self.client.send_file("me", path, video_note=True)
                await self.client.send_message("me", caption, link_preview=False)
            else:
                await self.client.send_file(
                    "me", path, caption=caption,
                    voice_note=bool(e.voice), supports_streaming=bool(e.video))
        except Exception as ex:
            log.warning("ttl saxlanmadı (uid=%s): %s", self.uid, ex)
            try:
                await self.client.send_message("me", f"❌ 1 dəfəlik media saxlanmadı: <code>{esc(ex)}</code>")
            except Exception:
                pass
        finally:
            if path:
                try:
                    os.remove(path)
                except Exception:
                    pass

    # ---- gələn mesajlar (afk, filter, autoread)
    async def on_in(self, e):
        s = self.s
        # 1 dəfəlik media -> ayrıca tapşırıq kimi (digər funksiyaları gecikdirməsin)
        try:
            if s.get("ttlsave", True) and e.is_private and self._is_ttl(e):
                t = asyncio.create_task(self.save_ttl(e))
                self.tasks.add(t)
                t.add_done_callback(self.tasks.discard)
        except Exception as ex:
            log.debug("ttl yoxlama: %s", ex)
        try:
            if s["autoread"] and e.is_private:
                await e.mark_read()
            sender = await e.get_sender()
            if sender is None or getattr(sender, "bot", False) or getattr(sender, "id", 0) in (777000, self.me.id):
                return
            flt = s["filters"].get(str(e.chat_id))
            if flt and e.raw_text:
                low = e.raw_text.lower()
                for word, reply in flt.items():
                    if word in low:
                        await e.reply(reply, parse_mode=None)
                        break
            if s["afk"] and (e.is_private or e.mentioned):
                if time.time() - self.afk_seen.get(e.chat_id, 0) > 600:
                    self.afk_seen[e.chat_id] = time.time()
                    reason = f"\nSəbəb: {esc(s['afk_reason'])}" if s["afk_reason"] else ""
                    await e.reply(f"💤 Hazırda AFK-yam ({human(time.time() - s['afk_since'])} əvvəldən).{reason}")
        except Exception as ex:
            log.debug("on_in: %s", ex)


# =========================================================================== #
#  ƏMRLƏR
# =========================================================================== #

# ------------------------------- PROFİL ------------------------------------ #
@cmd("saat", "Profil", "Adın qabağına canlı saat qoyur (hər dəqiqə yenilənir)", "", ("clock",))
async def c_saat(c: Ctx):
    if c.s["cloned"]:
        return await c.edit("⚠️ Clone aktivdir. Əvvəl <code>.unclone</code> yaz.")
    if not c.s["saat"]:
        me = await c.client.get_me()
        c.s["base_first"] = me.first_name or ""
    c.s["saat"] = True
    c.ub._last_name = None
    c.ub.save()
    await c.ub.apply_name_clock()
    await c.edit(f"🕒 Ad saatı <b>aktivdir</b> ({esc(c.s['tz'])}).\nFormat: <code>{esc(c.s['saat_fmt'])}</code>")


@cmd("saatoff", "Profil", "Ad saatını söndürür və adı bərpa edir")
async def c_saatoff(c: Ctx):
    if not c.s["saat"]:
        return await c.edit("ℹ️ Ad saatı onsuz da söndürülüb.")
    c.s["saat"] = False
    base = c.s["base_first"]
    c.s["base_first"] = None
    c.ub._last_name = None
    c.ub.save()
    if base and not c.s["cloned"]:
        await c.client(tlf.account.UpdateProfileRequest(first_name=base))
    await c.edit("🕒 Ad saatı <b>söndürüldü</b>, ad bərpa olundu.")


@cmd("bsaat", "Profil", "Bio-ya canlı saat qoyur", "", ("bioclock",))
async def c_bsaat(c: Ctx):
    if c.s["cloned"]:
        return await c.edit("⚠️ Clone aktivdir. Əvvəl <code>.unclone</code> yaz.")
    if not c.s["bsaat"]:
        full = await c.client(tlf.users.GetFullUserRequest("me"))
        c.s["base_bio"] = full.full_user.about or ""
    c.s["bsaat"] = True
    c.ub._last_bio = None
    c.ub.save()
    await c.ub.apply_bio_clock()
    await c.edit("🕒 Bio saatı <b>aktivdir</b>.")


@cmd("bsaatoff", "Profil", "Bio saatını söndürür və bio-nu bərpa edir")
async def c_bsaatoff(c: Ctx):
    if not c.s["bsaat"]:
        return await c.edit("ℹ️ Bio saatı onsuz da söndürülüb.")
    c.s["bsaat"] = False
    base = c.s["base_bio"]
    c.s["base_bio"] = None
    c.ub._last_bio = None
    c.ub.save()
    if base is not None and not c.s["cloned"]:
        await c.client(tlf.account.UpdateProfileRequest(about=base))
    await c.edit("🕒 Bio saatı <b>söndürüldü</b>, bio bərpa olundu.")


@cmd("saatfmt", "Profil", "Ad saatının formatı. {time} və {name} yaz; sıfırlamaq: reset",
     "🕒{time} | {name}")
async def c_saatfmt(c: Ctx):
    if not c.args:
        return await c.edit(f"Cari format: <code>{esc(c.s['saat_fmt'])}</code>\nNümunə: <code>.saatfmt 🕒{{time}} | {{name}}</code>")
    if c.args.lower() == "reset":
        c.s["saat_fmt"] = DEFAULTS["saat_fmt"]
    elif "{time}" not in c.args:
        return await c.edit("❌ Formatda <code>{time}</code> olmalıdır.")
    else:
        c.s["saat_fmt"] = c.args
    c.ub._last_name = None
    c.ub.save()
    if c.s["saat"] and not c.s["cloned"]:
        await c.ub.apply_name_clock()
    await c.edit(f"✅ Format: <code>{esc(c.s['saat_fmt'])}</code>")


@cmd("bsaatfmt", "Profil", "Bio saatının formatı. {time} və {bio} yaz; sıfırlamaq: reset", "{bio} | 🕒 {time}")
async def c_bsaatfmt(c: Ctx):
    if not c.args:
        return await c.edit(f"Cari format: <code>{esc(c.s['bsaat_fmt'])}</code>")
    if c.args.lower() == "reset":
        c.s["bsaat_fmt"] = DEFAULTS["bsaat_fmt"]
    elif "{time}" not in c.args:
        return await c.edit("❌ Formatda <code>{time}</code> olmalıdır.")
    else:
        c.s["bsaat_fmt"] = c.args
    c.ub._last_bio = None
    c.ub.save()
    if c.s["bsaat"] and not c.s["cloned"]:
        await c.ub.apply_bio_clock()
    await c.edit(f"✅ Format: <code>{esc(c.s['bsaat_fmt'])}</code>")


@cmd("saatstyle", "Profil", "Saat rəqəmlərinin üslubu (0-8). Nömrəsiz yazsan nümunələr çıxır", "[nömrə]")
async def c_saatstyle(c: Ctx):
    if not c.parts or not c.parts[0].isdigit():
        lines = [f"<code>{i}</code> → {stylize('12:34', i)}" for i in range(len(STYLES))]
        return await c.edit("<b>Üslublar:</b>\n" + "\n".join(lines))
    c.s["saat_style"] = int(c.parts[0]) % len(STYLES)
    c.ub._last_name = c.ub._last_bio = None
    c.ub.save()
    if not c.s["cloned"]:
        if c.s["saat"]:
            await c.ub.apply_name_clock()
        if c.s["bsaat"]:
            await c.ub.apply_bio_clock()
    await c.edit(f"✅ Üslub: {stylize('12:34', c.s['saat_style'])}")


@cmd("tz", "Profil", "Saat qurşağı (məs: Asia/Baku, Europe/Istanbul)", "[zona]")
async def c_tz(c: Ctx):
    if not c.args:
        return await c.edit(f"🌍 Cari zona: <code>{esc(c.s['tz'])}</code> — indi {c.ub.now():%H:%M}")
    try:
        ZoneInfo(c.args)
    except Exception:
        return await c.edit("❌ Belə zona yoxdur. Nümunə: <code>Asia/Baku</code>")
    c.s["tz"] = c.args
    c.ub._last_name = c.ub._last_bio = None
    c.ub.save()
    await c.edit(f"🌍 Zona: <code>{esc(c.args)}</code> — indi {c.ub.now():%H:%M}")


@cmd("setname", "Profil", "Adı dəyişir", "<yeni ad>")
async def c_setname(c: Ctx):
    if not c.args:
        return await c.edit("❌ Ad yaz.")
    if c.s["saat"] and not c.s["cloned"]:
        c.s["base_first"] = c.args[:64]
        c.ub._last_name = None
        c.ub.save()
        await c.ub.apply_name_clock()
    else:
        await c.client(tlf.account.UpdateProfileRequest(first_name=c.args[:64]))
    await c.edit("✅ Ad dəyişdirildi.")


@cmd("setlast", "Profil", "Soyadı dəyişir (boş yazsan silinir)", "[soyad]")
async def c_setlast(c: Ctx):
    await c.client(tlf.account.UpdateProfileRequest(last_name=c.args[:64]))
    await c.edit("✅ Soyad dəyişdirildi.")


@cmd("setbio", "Profil", "Bio-nu dəyişir", "<mətn>")
async def c_setbio(c: Ctx):
    if c.s["bsaat"] and not c.s["cloned"]:
        c.s["base_bio"] = c.args
        c.ub._last_bio = None
        c.ub.save()
        await c.ub.apply_bio_clock()
    else:
        await c.client(tlf.account.UpdateProfileRequest(about=c.args[:140]))
    await c.edit("✅ Bio dəyişdirildi.")


@cmd("setuser", "Profil", "İstifadəçi adını dəyişir (boş yazsan silinir)", "[username]")
async def c_setuser(c: Ctx):
    await c.client(tlf.account.UpdateUsernameRequest(c.args.lstrip("@")))
    await c.edit("✅ Username dəyişdirildi.")


@cmd("setpfp", "Profil", "Cavab verilən şəkli profil şəkli edir", "[cavab]")
async def c_setpfp(c: Ctx):
    r = await c.reply_msg()
    if not r or not r.media:
        return await c.edit("❌ Şəklə cavab ver.")
    data = await r.download_media(bytes)
    f = await c.client.upload_file(data, file_name="pfp.jpg")
    await c.client(tlf.photos.UploadProfilePhotoRequest(file=f))
    await c.edit("✅ Profil şəkli dəyişdirildi.")


@cmd("delpfp", "Profil", "Son profil şəklini silir (all — hamısını)", "[all]")
async def c_delpfp(c: Ctx):
    everything = c.args.lower() == "all"
    photos = await c.client.get_profile_photos("me", limit=None if everything else 1)
    if not photos:
        return await c.edit("ℹ️ Profil şəkli yoxdur.")
    ids = [utils.get_input_photo(p) for p in photos]
    for i in range(0, len(ids), 100):
        await c.client(tlf.photos.DeletePhotosRequest(id=ids[i:i + 100]))
    await c.edit(f"🗑 {len(ids)} şəkil silindi.")


@cmd("getpfp", "Profil", "İstifadəçinin cari profil şəklini göndərir", "[cavab | @user]")
async def c_getpfp(c: Ctx):
    u = await c.target()
    if u is None:
        return await c.edit("❌ İstifadəçi tapılmadı.")
    data = await c.client.download_profile_photo(u, file=bytes)
    if not data:
        return await c.edit("ℹ️ Profil şəkli yoxdur.")
    bio = io.BytesIO(data)
    bio.name = "pfp.jpg"
    await c.client.send_file(c.e.chat_id, bio, caption=esc(fullname(u)))
    await c.e.delete()


@cmd("clone", "Profil", "İstifadəçinin adını, bio-sunu və şəklini kopyalayır", "[cavab | @user]")
async def c_clone(c: Ctx):
    u = await c.target()
    if not isinstance(u, tlt.User):
        return await c.edit("❌ İstifadəçi tapılmadı. Mesaja cavab ver və ya <code>.clone @user</code> yaz.")
    me = await c.client.get_me()
    if u.id == me.id:
        return await c.edit("❌ Özünü clone edə bilməzsən.")
    s = c.s
    await c.edit("🧬 Clone olunur…")
    if not s["backup"]:
        if s["bsaat"] and s["base_bio"] is not None:
            about = s["base_bio"]
        else:
            about = (await c.client(tlf.users.GetFullUserRequest("me"))).full_user.about or ""
        first = s["base_first"] if (s["saat"] and s["base_first"]) else (me.first_name or "")
        s["backup"] = {"first": first, "last": me.last_name or "", "about": about}
    lim = 140 if getattr(me, "premium", False) else 70
    tfull = (await c.client(tlf.users.GetFullUserRequest(u))).full_user
    await c.client(tlf.account.UpdateProfileRequest(
        first_name=(u.first_name or "User")[:64], last_name=(u.last_name or "")[:64],
        about=(tfull.about or "")[:lim]))
    s["cloned"] = True
    try:
        data = await c.client.download_profile_photo(u, file=bytes)
        if data:
            f = await c.client.upload_file(data, file_name="pfp.jpg")
            res = await c.client(tlf.photos.UploadProfilePhotoRequest(file=f))
            s["clone_photo"] = res.photo.id
    except Exception as ex:
        log.warning("clone şəkli: %s", ex)
    c.ub.save()
    await c.edit(f"🧬 <b>{esc(fullname(u))}</b> clone olundu. Geri qaytarmaq üçün: <code>.unclone</code>")


@cmd("unclone", "Profil", "Clone-dan əvvəlki profili (ad, bio, şəkil) qaytarır")
async def c_unclone(c: Ctx):
    s = c.s
    b = s["backup"]
    if not b:
        return await c.edit("ℹ️ Aktiv clone yoxdur.")
    await c.client(tlf.account.UpdateProfileRequest(
        first_name=(b["first"] or "User")[:64], last_name=b["last"][:64], about=b["about"]))
    if s["clone_photo"]:
        for p in await c.client.get_profile_photos("me", limit=5):
            if p.id == s["clone_photo"]:
                await c.client(tlf.photos.DeletePhotosRequest(id=[utils.get_input_photo(p)]))
                break
    s["backup"], s["cloned"], s["clone_photo"] = None, False, None
    c.ub._last_name = c.ub._last_bio = None
    c.ub.save()
    await c.edit("♻️ Profil bərpa olundu.")


# ------------------------------- MƏLUMAT ----------------------------------- #
@cmd("ping", "Məlumat", "Gecikməni ölçür")
async def c_ping(c: Ctx):
    t0 = time.perf_counter()
    await c.edit("🏓 …")
    ms = (time.perf_counter() - t0) * 1000
    await c.edit(f"🏓 <b>Pong!</b> <code>{ms:.0f} ms</code>")


@cmd("alive", "Məlumat", "Userbotun işlədiyini göstərir")
async def c_alive(c: Ctx):
    await c.edit(
        f"🟢 <b>Userbot işləyir</b> v{__version__}\n"
        f"⏱ Uptime: {human(time.time() - c.ub.started)}\n"
        f"⚙️ Prefiks: <code>{esc(c.s['prefix'])}</code>\n"
        f"📚 Əmr sayı: {len(CMDS)}\n"
        f"🕒 {c.ub.now():%H:%M:%S} ({esc(c.s['tz'])})")


@cmd("id", "Məlumat", "İstifadəçi / çat / mesaj ID-lərini göstərir", "[cavab | @user]")
async def c_id(c: Ctx):
    lines = [f"💬 Çat ID: <code>{c.e.chat_id}</code>", f"✉️ Mesaj ID: <code>{c.e.id}</code>"]
    u = await c.target()
    if u is not None:
        lines.insert(0, f"👤 {esc(fullname(u))}: <code>{u.id}</code>")
    r = await c.reply_msg()
    if r:
        lines.append(f"↩️ Cavab mesajı ID: <code>{r.id}</code>")
    await c.edit("\n".join(lines))


@cmd("info", "Məlumat", "İstifadəçi haqqında ətraflı məlumat", "[cavab | @user]", ("whois",))
async def c_info(c: Ctx):
    u = await c.target()
    if u is None:
        u = await c.client.get_me()
    if not isinstance(u, tlt.User):
        return await c.edit("ℹ️ Bu istifadəçi deyil. Çat üçün <code>.chatinfo</code> yaz.")
    fu = (await c.client(tlf.users.GetFullUserRequest(u))).full_user
    flags = [n for n, ok in (("bot", u.bot), ("premium", getattr(u, "premium", False)),
                             ("verified", u.verified), ("scam", u.scam), ("fake", u.fake)) if ok]
    lines = [
        f"👤 <b>{esc(fullname(u))}</b>",
        f"🆔 <code>{u.id}</code>",
        f"🔗 @{u.username}" if u.username else "🔗 username yoxdur",
        f"📝 {esc(fu.about)}" if fu.about else "📝 bio yoxdur",
        f"👥 Ortaq qrup: {getattr(fu, 'common_chats_count', 0)}",
        f"🏷 {', '.join(flags)}" if flags else "🏷 adi hesab",
        f'<a href="tg://user?id={u.id}">Profilə keç</a>',
    ]
    await c.edit("\n".join(lines))


@cmd("me", "Məlumat", "Öz hesabın haqqında məlumat")
async def c_me(c: Ctx):
    me = await c.client.get_me()
    c.ub.me = me
    lines = [
        f"👤 <b>{esc(fullname(me))}</b>", f"🆔 <code>{me.id}</code>",
        f"🔗 @{me.username}" if me.username else "🔗 username yoxdur",
        f"📞 +{me.phone}" if me.phone else "📞 gizli",
        f"⭐ Premium: {'bəli' if getattr(me, 'premium', False) else 'xeyr'}",
    ]
    await c.edit("\n".join(lines))


@cmd("chatinfo", "Məlumat", "Çat / qrup / kanal haqqında məlumat")
async def c_chatinfo(c: Ctx):
    chat = await c.e.get_chat()
    count = None
    try:
        count = (await c.client.get_participants(chat, limit=0)).total
    except Exception:
        pass
    kind = "kanal" if getattr(chat, "broadcast", False) else "qrup" if not isinstance(chat, tlt.User) else "şəxsi çat"
    lines = [f"💬 <b>{esc(fullname(chat))}</b>", f"🆔 <code>{chat.id}</code>", f"📂 Növ: {kind}"]
    if getattr(chat, "username", None):
        lines.append(f"🔗 @{chat.username}")
    if count is not None:
        lines.append(f"👥 İştirakçı: {count}")
    await c.edit("\n".join(lines))


@cmd("time", "Məlumat", "Saatı göstərir (istəsən zona yaz)", "[zona]")
async def c_time(c: Ctx):
    tz = c.args or c.s["tz"]
    try:
        now = datetime.now(ZoneInfo(tz))
    except Exception:
        return await c.edit("❌ Belə zona yoxdur.")
    await c.edit(f"🕒 <b>{now:%H:%M:%S}</b> — <code>{esc(tz)}</code>")


@cmd("date", "Məlumat", "Bu günün tarixi və həftənin günü")
async def c_date(c: Ctx):
    n = c.ub.now()
    await c.edit(f"📅 <b>{n:%d.%m.%Y}</b>, {DAYS_AZ[n.weekday()]}")


@cmd("uptime", "Məlumat", "Userbotun neçə vaxtdır işlədiyi")
async def c_uptime(c: Ctx):
    await c.edit(f"⏱ Uptime: <b>{human(time.time() - c.ub.started)}</b>")


@cmd("stats", "Məlumat", "Çat statistikası (şəxs, qrup, kanal, bot)")
async def c_stats(c: Ctx):
    await c.edit("📊 Hesablanır…")
    users = groups = chans = bots = unread = 0
    async for d in c.client.iter_dialogs():
        unread += d.unread_count or 0
        if d.is_user:
            if getattr(d.entity, "bot", False):
                bots += 1
            else:
                users += 1
        elif d.is_group:
            groups += 1
        elif d.is_channel:
            chans += 1
    await c.edit(f"📊 <b>Statistika</b>\n👤 Şəxsi: {users}\n👥 Qrup: {groups}\n📢 Kanal: {chans}\n🤖 Bot: {bots}\n📬 Oxunmamış: {unread}")


# ------------------------------- MESAJ ------------------------------------- #
@cmd("del", "Mesaj", "Cavab verilən mesajı (və əmri) silir", "[cavab]", ("d",))
async def c_del(c: Ctx):
    r = await c.reply_msg()
    if r:
        try:
            await r.delete()
        except Exception:
            pass
    await c.e.delete()


@cmd("purge", "Mesaj", "Cavab verilən mesajdan bu günə qədər hamısını silir", "<cavab>")
async def c_purge(c: Ctx):
    r = await c.reply_msg()
    if not r:
        return await c.edit("❌ Silməyə başlanacaq mesaja cavab ver.")
    ids = [m.id async for m in c.client.iter_messages(c.e.chat_id, min_id=r.id - 1)]
    for i in range(0, len(ids), 100):
        try:
            await c.client.delete_messages(c.e.chat_id, ids[i:i + 100])
        except Exception as ex:
            log.warning("purge: %s", ex)
    m = await c.client.send_message(c.e.chat_id, f"🧹 {len(ids)} mesaj silindi.")
    await asyncio.sleep(3)
    await m.delete()


@cmd("purgeme", "Mesaj", "Öz son N mesajını silir", "[N]")
async def c_purgeme(c: Ctx):
    n = min(int(c.parts[0]), 1000) if c.parts and c.parts[0].isdigit() else 10
    ids = [m.id async for m in c.client.iter_messages(c.e.chat_id, from_user="me", limit=n + 1)]
    for i in range(0, len(ids), 100):
        await c.client.delete_messages(c.e.chat_id, ids[i:i + 100])
    m = await c.client.send_message(c.e.chat_id, f"🧹 {max(0, len(ids) - 1)} mesajın silindi.")
    await asyncio.sleep(3)
    await m.delete()


@cmd("edit", "Mesaj", "Cavab verilən öz mesajının mətnini dəyişir", "<yeni mətn>")
async def c_edit(c: Ctx):
    r = await c.reply_msg()
    if not r or not r.out:
        return await c.edit("❌ Öz mesajına cavab ver.")
    if not c.args:
        return await c.edit("❌ Yeni mətn yaz.")
    await r.edit(esc(c.args))
    await c.e.delete()


@cmd("save", "Mesaj", "Cavab verilən mesajı Saxlanmışlara (Saved Messages) göndərir", "<cavab>")
async def c_save(c: Ctx):
    r = await c.reply_msg()
    if not r:
        return await c.edit("❌ Mesaja cavab ver.")
    await send_copy(c.client, "me", r)
    await c.flash("✅ Saxlanıldı.", 2)


@cmd("fwd", "Mesaj", "Cavab verilən mesajı başqa çata yönləndirir", "<@çat> <cavab>")
async def c_fwd(c: Ctx):
    r = await c.reply_msg()
    if not r or not c.parts:
        return await c.edit("❌ Mesaja cavab ver və çatı yaz: <code>.fwd @kanal</code>")
    dest = int(c.parts[0]) if re.fullmatch(r"-?\d+", c.parts[0]) else c.parts[0]
    await c.client.forward_messages(dest, r)
    await c.flash("✅ Yönləndirildi.", 2)


@cmd("copy", "Mesaj", "Cavab verilən mesajı 'yönləndirildi' yazısız təkrar göndərir", "<cavab>")
async def c_copy(c: Ctx):
    r = await c.reply_msg()
    if not r:
        return await c.edit("❌ Mesaja cavab ver.")
    await send_copy(c.client, c.e.chat_id, r)
    await c.e.delete()


@cmd("type", "Mesaj", "Mətni yazılma effekti ilə göndərir", "<mətn>")
async def c_type(c: Ctx):
    t = await text_arg(c)
    if not t:
        return await c.edit("❌ Mətn yaz.")
    step = max(1, len(t) // 25)
    for i in range(step, len(t), step):
        await c.e.edit(esc(t[:i]) + "▒")
        await asyncio.sleep(0.15)
    await c.e.edit(esc(t))


def _fmt_cmd(name: str, desc: str, wrap, aliases: tuple = ()):
    @cmd(name, "Mesaj", desc, "<mətn | cavab>", aliases)
    async def _f(c: Ctx):
        t = await text_arg(c)
        if not t:
            return await c.edit("❌ Mətn yoxdur.")
        await c.edit(wrap(t))
    return _f


_fmt_cmd("bold", "Mətni qalın edir", lambda t: f"<b>{esc(t)}</b>", ("b",))
_fmt_cmd("italic", "Mətni əyri edir", lambda t: f"<i>{esc(t)}</i>", ("i",))
_fmt_cmd("mono", "Mətni monospace edir", lambda t: f"<code>{esc(t)}</code>")
_fmt_cmd("strike", "Mətni üstündən xətləyir", lambda t: f"<s>{esc(t)}</s>")
_fmt_cmd("under", "Mətnin altından xətt çəkir", lambda t: f"<u>{esc(t)}</u>")
_fmt_cmd("spoiler", "Mətni gizlədir (spoiler)", lambda t: f"<tg-spoiler>{esc(t)}</tg-spoiler>")
_fmt_cmd("upper", "BÖYÜK hərflərlə", lambda t: esc(t.upper()))
_fmt_cmd("lower", "kiçik hərflərlə", lambda t: esc(t.lower()))
_fmt_cmd("title", "Hər Sözün Baş Hərfi Böyük", lambda t: esc(t.title()))
_fmt_cmd("rev", "Mətni tərsinə çevirir", lambda t: esc(t[::-1]), ("reverse",))
_fmt_cmd("mock", "mOcK mətn (növbəli hərflər)",
         lambda t: esc("".join(ch.upper() if i % 2 else ch.lower() for i, ch in enumerate(t))))


# ------------------------------- QRUP -------------------------------------- #
@cmd("ban", "Qrup", "İstifadəçini qadağan edir", "[cavab | @user]")
async def c_ban(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ Qrupda istifadəçiyə cavab ver.")
    await c.client.edit_permissions(c.e.chat_id, u, view_messages=False)
    await c.edit(f"🔨 <b>{esc(fullname(u))}</b> qadağan olundu.")


@cmd("unban", "Qrup", "Qadağanı qaldırır", "[cavab | @user]")
async def c_unban(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ İstifadəçi göstər.")
    await c.client.edit_permissions(c.e.chat_id, u, view_messages=True)
    await c.edit(f"✅ <b>{esc(fullname(u))}</b> qadağası qaldırıldı.")


@cmd("kick", "Qrup", "İstifadəçini qrupdan çıxarır (geri qayıda bilər)", "[cavab | @user]")
async def c_kick(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ İstifadəçi göstər.")
    await c.client.kick_participant(c.e.chat_id, u)
    await c.edit(f"👢 <b>{esc(fullname(u))}</b> qrupdan çıxarıldı.")


@cmd("mute", "Qrup", "İstifadəçini susdurur (vaxt: 10m, 2h, 1d)", "[cavab | @user] [vaxt]")
async def c_mute(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ İstifadəçi göstər.")
    secs = parse_dur(" ".join(c.rest))
    until = datetime.now(timezone.utc) + timedelta(seconds=secs) if secs else None
    await c.client.edit_permissions(c.e.chat_id, u, until_date=until, send_messages=False)
    await c.edit(f"🔇 <b>{esc(fullname(u))}</b> susduruldu" + (f" ({human(secs)})." if secs else " (müddətsiz)."))


@cmd("unmute", "Qrup", "Susdurmanı qaldırır", "[cavab | @user]")
async def c_unmute(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ İstifadəçi göstər.")
    await c.client.edit_permissions(c.e.chat_id, u, send_messages=True)
    await c.edit(f"🔊 <b>{esc(fullname(u))}</b> artıq yaza bilər.")


@cmd("promote", "Qrup", "Admin edir (istəsən titul yaz)", "[cavab | @user] [titul]")
async def c_promote(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ İstifadəçi göstər.")
    kw = {"is_admin": True, "add_admins": False}
    if c.rest:
        kw["title"] = " ".join(c.rest)[:16]
    await c.client.edit_admin(c.e.chat_id, u, **kw)
    await c.edit(f"⭐ <b>{esc(fullname(u))}</b> admin edildi.")


@cmd("demote", "Qrup", "Adminlikdən çıxarır", "[cavab | @user]")
async def c_demote(c: Ctx):
    u = await c.target()
    if u is None or c.e.is_private:
        return await c.edit("❌ İstifadəçi göstər.")
    await c.client.edit_admin(c.e.chat_id, u, is_admin=False)
    await c.edit(f"⬇️ <b>{esc(fullname(u))}</b> adminlikdən çıxarıldı.")


async def _list_members(c: Ctx, flt, title: str):
    lines = []
    async for u in c.client.iter_participants(c.e.chat_id, filter=flt, limit=200):
        lines.append(f"• {esc(fullname(u))}" + (f" (@{u.username})" if u.username else ""))
    await c.edit(f"<b>{title} ({len(lines)}):</b>\n" + ("\n".join(lines) or "—"))


@cmd("admins", "Qrup", "Qrupun adminlərini göstərir")
async def c_admins(c: Ctx):
    await _list_members(c, tlt.ChannelParticipantsAdmins(), "👮 Adminlər")


@cmd("bots", "Qrup", "Qrupdakı botları göstərir")
async def c_bots(c: Ctx):
    await _list_members(c, tlt.ChannelParticipantsBots(), "🤖 Botlar")


@cmd("members", "Qrup", "İştirakçı sayını göstərir")
async def c_members(c: Ctx):
    total = (await c.client.get_participants(c.e.chat_id, limit=0)).total
    await c.edit(f"👥 İştirakçı sayı: <b>{total}</b>")


@cmd("pin", "Qrup", "Cavab verilən mesajı sancır (loud — bildirişlə)", "[loud] <cavab>")
async def c_pin(c: Ctx):
    r = await c.reply_msg()
    if not r:
        return await c.edit("❌ Mesaja cavab ver.")
    await c.client.pin_message(c.e.chat_id, r.id, notify=c.args.lower() == "loud")
    await c.flash("📌 Sancıldı.", 2)


@cmd("unpin", "Qrup", "Cavab verilən mesajın sancağını qaldırır", "<cavab>")
async def c_unpin(c: Ctx):
    r = await c.reply_msg()
    if not r:
        return await c.edit("❌ Mesaja cavab ver.")
    await c.client.unpin_message(c.e.chat_id, r.id)
    await c.flash("📍 Sancaq qaldırıldı.", 2)


@cmd("unpinall", "Qrup", "Bütün sancaqları qaldırır")
async def c_unpinall(c: Ctx):
    await c.client.unpin_message(c.e.chat_id)
    await c.flash("📍 Bütün sancaqlar qaldırıldı.", 2)


@cmd("link", "Qrup", "Qrupun dəvət linkini göstərir")
async def c_link(c: Ctx):
    chat = await c.e.get_chat()
    if getattr(chat, "username", None):
        link = f"https://t.me/{chat.username}"
    else:
        link = (await c.client(tlf.messages.ExportChatInviteRequest(peer=chat))).link
    await c.edit(f"🔗 {esc(link)}")


@cmd("setchatname", "Qrup", "Qrupun adını dəyişir", "<ad>")
async def c_setchatname(c: Ctx):
    if not c.args:
        return await c.edit("❌ Ad yaz.")
    chat = await c.e.get_chat()
    if isinstance(chat, tlt.Channel):
        await c.client(tlf.channels.EditTitleRequest(channel=chat, title=c.args))
    else:
        await c.client(tlf.messages.EditChatTitleRequest(chat_id=chat.id, title=c.args))
    await c.flash("✅ Ad dəyişdirildi.", 2)


@cmd("setchatdesc", "Qrup", "Qrupun təsvirini dəyişir", "<mətn>")
async def c_setchatdesc(c: Ctx):
    chat = await c.e.get_chat()
    await c.client(tlf.messages.EditChatAboutRequest(peer=chat, about=c.args))
    await c.flash("✅ Təsvir dəyişdirildi.", 2)


@cmd("slow", "Qrup", "Yavaş rejim (0,10,30,60,300,900,3600 san)", "<saniyə>")
async def c_slow(c: Ctx):
    n = int(c.parts[0]) if c.parts and c.parts[0].isdigit() else -1
    if n not in (0, 10, 30, 60, 300, 900, 3600):
        return await c.edit("❌ Dəyərlər: 0, 10, 30, 60, 300, 900, 3600")
    chat = await c.e.get_chat()
    await c.client(tlf.channels.ToggleSlowModeRequest(channel=chat, seconds=n))
    await c.edit(f"🐢 Yavaş rejim: {n} san" if n else "🐇 Yavaş rejim söndürüldü.")


@cmd("leave", "Qrup", "Qrupdan / kanaldan çıxır (təsdiq üçün: .leave yes)", "yes")
async def c_leave(c: Ctx):
    if c.args.lower() != "yes":
        return await c.edit("⚠️ Əminsənsə: <code>.leave yes</code>")
    await c.edit("👋 Çıxıram…")
    await c.client.delete_dialog(c.e.chat_id)


@cmd("join", "Qrup", "Link və ya username ilə qrupa qoşulur", "<link | @username>")
async def c_join(c: Ctx):
    if not c.args:
        return await c.edit("❌ Link yaz.")
    m = re.search(r"(?:joinchat/|\+)([\w-]+)$", c.args.strip())
    if m:
        await c.client(tlf.messages.ImportChatInviteRequest(m.group(1)))
    else:
        await c.client(tlf.channels.JoinChannelRequest(c.args.strip().split("/")[-1].lstrip("@")))
    await c.edit("✅ Qoşuldum.")


# ------------------------------- AVTO -------------------------------------- #
@cmd("afk", "Avto", "AFK rejimi: sənə yazanlara avtomatik cavab verir", "[səbəb]")
async def c_afk(c: Ctx):
    c.s.update(afk=True, afk_reason=c.args, afk_since=time.time())
    c.ub.afk_seen.clear()
    c.ub.save()
    await c.edit("💤 AFK rejimi <b>aktivdir</b>." + (f"\nSəbəb: {esc(c.args)}" if c.args else ""))


@cmd("unafk", "Avto", "AFK rejimini söndürür")
async def c_unafk(c: Ctx):
    if not c.s["afk"]:
        return await c.edit("ℹ️ AFK onsuz da söndürülüb.")
    dur = human(time.time() - c.s["afk_since"])
    c.s["afk"] = False
    c.ub.save()
    await c.edit(f"👋 Geri qayıtdın! AFK müddəti: {dur}")


@cmd("autoread", "Avto", "Şəxsi mesajları avtomatik oxunmuş edir")
async def c_autoread(c: Ctx):
    c.s["autoread"] = True
    c.ub.save()
    await c.edit("👁 Avto-oxu <b>aktivdir</b>.")


@cmd("autoreadoff", "Avto", "Avto-oxunu söndürür")
async def c_autoreadoff(c: Ctx):
    c.s["autoread"] = False
    c.ub.save()
    await c.edit("👁 Avto-oxu <b>söndürüldü</b>.")


@cmd("ttl", "Avto", "1 dəfəlik şəkil/video/səsi avtomatik Saxlanmışlara atır (default: aktiv)", "", ("birdefelik",))
async def c_ttl(c: Ctx):
    c.s["ttlsave"] = True
    c.ub.save()
    await c.edit("🔥 1 dəfəlik medianı avto-saxlama <b>aktivdir</b>. Gələnlər «Saxlanmışlar»a düşəcək.")


@cmd("ttloff", "Avto", "1 dəfəlik medianın avto-saxlanmasını söndürür")
async def c_ttloff(c: Ctx):
    c.s["ttlsave"] = False
    c.ub.save()
    await c.edit("🔥 1 dəfəlik medianı avto-saxlama <b>söndürüldü</b>.")


@cmd("filter", "Avto", "Bu çatda söz üçün avto cavab qoyur", "<söz> | <cavab>")
async def c_filter(c: Ctx):
    if "|" not in c.args:
        return await c.edit("❌ Format: <code>.filter salam | Salam, necəsən?</code>")
    word, reply = (x.strip() for x in c.args.split("|", 1))
    if not word or not reply:
        return await c.edit("❌ Söz və cavab boş ola bilməz.")
    c.s["filters"].setdefault(str(c.e.chat_id), {})[word.lower()] = reply
    c.ub.save()
    await c.edit(f"✅ Filtr əlavə olundu: <code>{esc(word)}</code>")


@cmd("filters", "Avto", "Bu çatdakı filtrlərin siyahısı")
async def c_filters(c: Ctx):
    f = c.s["filters"].get(str(c.e.chat_id), {})
    if not f:
        return await c.edit("ℹ️ Bu çatda filtr yoxdur.")
    await c.edit("<b>🔎 Filtrlər:</b>\n" + "\n".join(f"• <code>{esc(k)}</code> → {esc(v[:50])}" for k, v in f.items()))


@cmd("stop", "Avto", "Filtri silir", "<söz>")
async def c_stop(c: Ctx):
    f = c.s["filters"].get(str(c.e.chat_id), {})
    if c.args.lower() in f:
        del f[c.args.lower()]
        c.ub.save()
        return await c.edit("🗑 Filtr silindi.")
    await c.edit("❌ Belə filtr yoxdur.")


# ------------------------------- QEYD -------------------------------------- #
@cmd("note", "Qeyd", "Qeyd saxlayır (mətn yaz və ya mesaja cavab ver)", "<ad> [mətn | cavab]")
async def c_note(c: Ctx):
    parts = c.args.split(None, 1)
    if not parts:
        return await c.edit("❌ Qeydin adını yaz.")
    name = parts[0].lower()
    r = await c.reply_msg()
    if r:
        saved = await c.client.send_message("me", r)
        c.s["notes"][name] = {"saved": saved.id}
    elif len(parts) > 1:
        c.s["notes"][name] = {"text": parts[1]}
    else:
        return await c.edit("❌ Mətn yaz və ya mesaja cavab ver.")
    c.ub.save()
    await c.edit(f"📝 Qeyd saxlandı: <code>{esc(name)}</code>")


@cmd("get", "Qeyd", "Qeydi göndərir", "<ad>")
async def c_get(c: Ctx):
    n = c.s["notes"].get(c.args.lower())
    if not n:
        return await c.edit("❌ Belə qeyd yoxdur.")
    if "text" in n:
        await c.client.send_message(c.e.chat_id, n["text"], parse_mode=None)
    else:
        m = await c.client.get_messages("me", ids=n["saved"])
        if not m:
            return await c.edit("❌ Qeydin mənbə mesajı silinib.")
        await c.client.send_message(c.e.chat_id, m)
    await c.e.delete()


@cmd("notes", "Qeyd", "Bütün qeydlərin siyahısı")
async def c_notes(c: Ctx):
    if not c.s["notes"]:
        return await c.edit("ℹ️ Qeyd yoxdur.")
    await c.edit("<b>📝 Qeydlər:</b>\n" + "\n".join(f"• <code>{esc(k)}</code>" for k in c.s["notes"]))


@cmd("delnote", "Qeyd", "Qeydi silir", "<ad>")
async def c_delnote(c: Ctx):
    if c.s["notes"].pop(c.args.lower(), None) is None:
        return await c.edit("❌ Belə qeyd yoxdur.")
    c.ub.save()
    await c.edit("🗑 Qeyd silindi.")


@cmd("todo", "Qeyd", "Tapşırıq əlavə edir", "<mətn>")
async def c_todo(c: Ctx):
    if not c.args:
        return await c.edit("❌ Tapşırığı yaz.")
    c.s["todos"].append({"t": c.args, "d": False})
    c.ub.save()
    await c.edit(f"➕ Əlavə olundu (#{len(c.s['todos'])}).")


@cmd("todos", "Qeyd", "Tapşırıqların siyahısı")
async def c_todos(c: Ctx):
    if not c.s["todos"]:
        return await c.edit("ℹ️ Tapşırıq yoxdur.")
    await c.edit("<b>🗒 Tapşırıqlar:</b>\n" + "\n".join(
        f"{i}. {'✅' if t['d'] else '⬜'} {esc(t['t'])}" for i, t in enumerate(c.s["todos"], 1)))


@cmd("done", "Qeyd", "Tapşırığı tamamlandı kimi işarələyir", "<nömrə>")
async def c_done(c: Ctx):
    if not c.parts or not c.parts[0].isdigit() or not 1 <= int(c.parts[0]) <= len(c.s["todos"]):
        return await c.edit("❌ Düzgün nömrə yaz.")
    c.s["todos"][int(c.parts[0]) - 1]["d"] = True
    c.ub.save()
    await c.edit("✅ Tamamlandı.")


@cmd("deltodo", "Qeyd", "Tapşırığı silir (all — hamısını)", "<nömrə | all>")
async def c_deltodo(c: Ctx):
    if c.args.lower() == "all":
        c.s["todos"].clear()
    elif c.parts and c.parts[0].isdigit() and 1 <= int(c.parts[0]) <= len(c.s["todos"]):
        c.s["todos"].pop(int(c.parts[0]) - 1)
    else:
        return await c.edit("❌ Düzgün nömrə yaz.")
    c.ub.save()
    await c.edit("🗑 Silindi.")


@cmd("remind", "Qeyd", "Xatırlatma qurur (Saxlanmışlara yazır)", "<vaxt: 10m, 2h30m> <mətn>")
async def c_remind(c: Ctx):
    parts = c.args.split(None, 1)
    secs = parse_dur(parts[0]) if parts else 0
    if not secs or len(parts) < 2:
        return await c.edit("❌ Format: <code>.remind 30m çayı dəmlə</code>")
    rem = {"at": time.time() + secs, "text": parts[1]}
    c.s["reminders"].append(rem)
    c.ub.save()
    c.ub.schedule(rem)
    await c.edit(f"⏰ {human(secs)} sonra xatırladacağam.")


@cmd("reminders", "Qeyd", "Aktiv xatırlatmaların siyahısı")
async def c_reminders(c: Ctx):
    if not c.s["reminders"]:
        return await c.edit("ℹ️ Xatırlatma yoxdur.")
    await c.edit("<b>⏰ Xatırlatmalar:</b>\n" + "\n".join(
        f"{i}. {human(r['at'] - time.time())} sonra — {esc(r['text'])}" for i, r in enumerate(c.s["reminders"], 1)))


@cmd("delremind", "Qeyd", "Xatırlatmanı ləğv edir", "<nömrə>")
async def c_delremind(c: Ctx):
    if not c.parts or not c.parts[0].isdigit() or not 1 <= int(c.parts[0]) <= len(c.s["reminders"]):
        return await c.edit("❌ Düzgün nömrə yaz.")
    c.s["reminders"].pop(int(c.parts[0]) - 1)
    c.ub.save()
    await c.edit("🗑 Xatırlatma ləğv edildi.")


# ------------------------------- ALƏT -------------------------------------- #
@cmd("calc", "Alət", "Kalkulyator (+ - * / ** % sqrt sin cos log pi …)", "<ifadə>", ("hesabla",))
async def c_calc(c: Ctx):
    expr = (await text_arg(c)).replace("^", "**").replace("×", "*").replace("÷", "/")
    if not expr:
        return await c.edit("❌ İfadə yaz: <code>.calc 2*(3+4)</code>")
    try:
        res = safe_eval(ast.parse(expr, mode="eval"))
    except ZeroDivisionError:
        return await c.edit("❌ Sıfıra bölmək olmaz.")
    except Exception as ex:
        return await c.edit(f"❌ Hesablana bilmədi: {esc(ex)}")
    if isinstance(res, float) and res.is_integer() and abs(res) < 1e15:
        res = int(res)
    await c.edit(f"🧮 <code>{esc(expr)}</code> = <b>{esc(res)}</b>")


@cmd("tr", "Alət", "Tərcümə (default: az). Cavab ver və ya mətn yaz", "[dil] <mətn | cavab>", ("translate",))
async def c_tr(c: Ctx):
    lang, text = "az", c.args
    m = re.match(r"^([a-zA-Z]{2}(?:-[a-zA-Z]{2,4})?)(?:\s+(.*))?$", c.args, re.S)
    r = await c.reply_msg()
    if m and (m.group(2) or r):
        lang, text = m.group(1).lower(), m.group(2) or ""
    if not text and r:
        text = r.raw_text or ""
    if not text:
        return await c.edit("❌ Mətn yoxdur. Nümunə: <code>.tr en Salam</code>")
    data = await http_json("https://translate.googleapis.com/translate_a/single",
                           client="gtx", sl="auto", tl=lang, dt="t", q=text)
    out = "".join(p[0] for p in data[0] if p and p[0])
    await c.edit(f"🌐 <b>{esc(data[2])} → {esc(lang)}</b>\n{esc(out)}")


@cmd("pass", "Alət", "Təsadüfi güclü parol yaradır", "[uzunluq]")
async def c_pass(c: Ctx):
    n = min(max(int(c.parts[0]), 6), 64) if c.parts and c.parts[0].isdigit() else 16
    alphabet = string.ascii_letters + string.digits + "!@#$%^&*-_"
    await c.edit(f"🔑 <code>{esc(''.join(secrets.choice(alphabet) for _ in range(n)))}</code>")


@cmd("rand", "Alət", "Təsadüfi ədəd", "[min] [max]")
async def c_rand(c: Ctx):
    nums = [int(x) for x in c.parts[:2] if re.fullmatch(r"-?\d+", x)]
    a, b = (nums + [1, 100])[:2] if len(nums) < 2 else nums
    if a > b:
        a, b = b, a
    await c.edit(f"🎲 {a}–{b}: <b>{random.randint(a, b)}</b>")


@cmd("b64e", "Alət", "Base64-ə çevirir", "<mətn | cavab>")
async def c_b64e(c: Ctx):
    t = await text_arg(c)
    await c.edit(f"<code>{esc(base64.b64encode(t.encode()).decode())}</code>" if t else "❌ Mətn yoxdur.")


@cmd("b64d", "Alət", "Base64-dən açır", "<mətn | cavab>")
async def c_b64d(c: Ctx):
    t = await text_arg(c)
    try:
        await c.edit(f"<code>{esc(base64.b64decode(t.encode()).decode())}</code>")
    except Exception:
        await c.edit("❌ Düzgün Base64 deyil.")


def _hash_cmd(name: str, algo: str):
    @cmd(name, "Alət", f"{algo.upper()} hash hesablayır", "<mətn | cavab>")
    async def _h(c: Ctx):
        t = await text_arg(c)
        await c.edit(f"<code>{hashlib.new(algo, t.encode()).hexdigest()}</code>" if t else "❌ Mətn yoxdur.")
    return _h


_hash_cmd("md5", "md5")
_hash_cmd("sha1", "sha1")
_hash_cmd("sha256", "sha256")


@cmd("urlenc", "Alət", "URL kodlaşdırır", "<mətn | cavab>")
async def c_urlenc(c: Ctx):
    t = await text_arg(c)
    await c.edit(f"<code>{esc(quote(t, safe=''))}</code>" if t else "❌ Mətn yoxdur.")


@cmd("urldec", "Alət", "URL kodunu açır", "<mətn | cavab>")
async def c_urldec(c: Ctx):
    t = await text_arg(c)
    await c.edit(f"<code>{esc(unquote(t))}</code>" if t else "❌ Mətn yoxdur.")


@cmd("raw", "Alət", "Cavab verilən mesajın xam (TL) məlumatı", "<cavab>")
async def c_raw(c: Ctx):
    r = await c.reply_msg()
    if not r:
        return await c.edit("❌ Mesaja cavab ver.")
    await c.edit(f"<pre>{esc(r.stringify())[:3900]}</pre>")


@cmd("count", "Alət", "Mətndə simvol / söz / sətir sayı", "<mətn | cavab>", ("len",))
async def c_count(c: Ctx):
    t = await text_arg(c)
    if not t:
        return await c.edit("❌ Mətn yoxdur.")
    await c.edit(f"🔢 Simvol: <b>{len(t)}</b>\nSöz: <b>{len(t.split())}</b>\nSətir: <b>{len(t.splitlines())}</b>")


# ------------------------------- ÇAT --------------------------------------- #
@cmd("archive", "Çat", "Bu çatı arxivləyir")
async def c_archive(c: Ctx):
    await c.client.edit_folder(c.e.chat_id, 1)
    await c.flash("🗄 Arxivləndi.", 2)


@cmd("unarchive", "Çat", "Bu çatı arxivdən çıxarır")
async def c_unarchive(c: Ctx):
    await c.client.edit_folder(c.e.chat_id, 0)
    await c.flash("📂 Arxivdən çıxarıldı.", 2)


async def _mute_chat(c: Ctx, until: int):
    peer = await c.client.get_input_entity(c.e.chat_id)
    await c.client(tlf.account.UpdateNotifySettingsRequest(
        peer=tlt.InputNotifyPeer(peer=peer), settings=tlt.InputPeerNotifySettings(mute_until=until)))


@cmd("mutechat", "Çat", "Bu çatın bildirişlərini söndürür")
async def c_mutechat(c: Ctx):
    await _mute_chat(c, 2 ** 31 - 1)
    await c.flash("🔕 Bildirişlər söndürüldü.", 2)


@cmd("unmutechat", "Çat", "Bu çatın bildirişlərini yandırır")
async def c_unmutechat(c: Ctx):
    await _mute_chat(c, 0)
    await c.flash("🔔 Bildirişlər yandırıldı.", 2)


@cmd("block", "Çat", "İstifadəçini bloklayır", "[cavab | @user]")
async def c_block(c: Ctx):
    u = await c.target()
    if not isinstance(u, tlt.User):
        return await c.edit("❌ İstifadəçi tapılmadı.")
    await c.client(tlf.contacts.BlockRequest(id=await c.client.get_input_entity(u)))
    await c.edit(f"⛔ <b>{esc(fullname(u))}</b> bloklandı.")


@cmd("unblock", "Çat", "Blokdan çıxarır", "[cavab | @user]")
async def c_unblock(c: Ctx):
    u = await c.target()
    if not isinstance(u, tlt.User):
        return await c.edit("❌ İstifadəçi tapılmadı.")
    await c.client(tlf.contacts.UnblockRequest(id=await c.client.get_input_entity(u)))
    await c.edit(f"✅ <b>{esc(fullname(u))}</b> blokdan çıxarıldı.")


@cmd("read", "Çat", "Bu çatı oxunmuş edir")
async def c_read(c: Ctx):
    await c.client.send_read_acknowledge(c.e.chat_id)
    await c.flash("👁 Oxundu.", 2)


@cmd("readall", "Çat", "Bütün oxunmamış çatları oxunmuş edir")
async def c_readall(c: Ctx):
    n = 0
    async for d in c.client.iter_dialogs():
        if d.unread_count:
            try:
                await c.client.send_read_acknowledge(d.id)
                n += 1
            except Exception:
                pass
    await c.edit(f"👁 {n} çat oxunmuş edildi.")


@cmd("action", "Çat", "Çatda 'yazır…' kimi status göstərir", "[typing|audio|video|photo|document|location|contact] [san]")
async def c_action(c: Ctx):
    allowed = {"typing", "audio", "video", "photo", "document", "location", "contact", "round"}
    act = c.parts[0].lower() if c.parts else "typing"
    if act not in allowed:
        return await c.edit("❌ Növlər: " + ", ".join(sorted(allowed)))
    n = min(int(c.parts[1]), 60) if len(c.parts) > 1 and c.parts[1].isdigit() else 5
    await c.e.delete()
    async with c.client.action(c.e.chat_id, act):
        await asyncio.sleep(n)


# ------------------------------- SİSTEM ------------------------------------ #
@cmd("help", "Sistem", "Əmrlərin siyahısı və izahı", "[bölmə | əmr]", ("h", "komek", "kömək"))
async def c_help(c: Ctx):
    p = c.s["prefix"]
    q = norm(c.args.strip().lstrip(p))
    if not q:
        return await c.edit(help_overview(p))
    for cat in CATS:
        if norm(cat) == q:
            return await c.long(help_category(cat, p))
    cm = REGISTRY.get(q)
    if not cm:
        return await c.edit("❌ Belə əmr/bölmə yoxdur. <code>.help</code> yaz.")
    al = f"\nƏvəzedicilər: {', '.join(esc(p + a) for a in cm.aliases)}" if cm.aliases else ""
    off = "\n⛔ Hazırda söndürülüb" if cm.name in c.s["disabled"] else ""
    await c.edit(f"<b>{esc(p + cm.name)}</b> — {esc(cm.desc)}\nİstifadə: <code>{esc(p + cm.name + (' ' + cm.usage if cm.usage else ''))}</code>\nBölmə: {cm.cat}{al}{off}")


@cmd("cmds", "Sistem", "Bütün əmr adları (qısa); bölmə adı yazsan yalnız onu göstərir", "[bölmə]")
async def c_cmds(c: Ctx):
    p = c.s["prefix"]
    q = norm(c.args.strip())
    out = []
    for cat in CATS:
        if q and norm(cat) != q:
            continue
        names = " ".join(f"{p}{x.name}" for x in CMDS if x.cat == cat)
        out.append(f"<b>{CAT_ICONS[cat]} {cat}:</b>\n<code>{esc(names)}</code>")
    await c.long("\n\n".join(out) or "❌ Belə bölmə yoxdur. <code>.help</code> yaz.")


@cmd("prefix", "Sistem", "Əmr prefiksini dəyişir (1-3 simvol)", "<yeni>")
async def c_prefix(c: Ctx):
    new = c.args.strip()
    if not new:
        return await c.edit(f"Cari prefiks: <code>{esc(c.s['prefix'])}</code>")
    if len(new) > 3 or re.search(r"[\sA-Za-z0-9]", new):
        return await c.edit("❌ Prefiks 1-3 simvol olmalı (hərf/rəqəm/boşluq olmaz). Nümunə: <code>.</code> <code>!</code> <code>$</code>")
    c.s["prefix"] = new
    c.ub.save()
    await c.edit(f"✅ Yeni prefiks: <code>{esc(new)}</code>")


@cmd("off", "Sistem", "Əmri söndürür", "<əmr>")
async def c_off(c: Ctx):
    cm = REGISTRY.get(c.args.strip().lower().lstrip(c.s["prefix"]))
    if not cm:
        return await c.edit("❌ Belə əmr yoxdur.")
    if cm.name in PROTECTED:
        return await c.edit("❌ Bu əmri söndürmək olmaz.")
    if cm.name not in c.s["disabled"]:
        c.s["disabled"].append(cm.name)
        c.ub.save()
    await c.edit(f"⛔ <code>{esc(cm.name)}</code> söndürüldü.")


@cmd("on", "Sistem", "Söndürülmüş əmri yandırır", "<əmr>")
async def c_on(c: Ctx):
    cm = REGISTRY.get(c.args.strip().lower().lstrip(c.s["prefix"]))
    if not cm:
        return await c.edit("❌ Belə əmr yoxdur.")
    if cm.name in c.s["disabled"]:
        c.s["disabled"].remove(cm.name)
        c.ub.save()
    await c.edit(f"✅ <code>{esc(cm.name)}</code> yandırıldı.")


@cmd("disabled", "Sistem", "Söndürülmüş əmrlərin siyahısı")
async def c_disabled(c: Ctx):
    d = c.s["disabled"]
    await c.edit("⛔ Söndürülmüş: " + ", ".join(f"<code>{esc(x)}</code>" for x in d) if d else "✅ Söndürülmüş əmr yoxdur.")


@cmd("logout", "Sistem", "Hesabı botdan ayırır və sessiyanı silir (təsdiq: .logout yes)", "yes")
async def c_logout(c: Ctx):
    if c.args.lower() != "yes":
        return await c.edit("⚠️ Əminsənsə: <code>.logout yes</code>")
    uid = c.ub.uid
    await c.edit("👋 Hesab ayrılır…")
    await c.ub.restore_profile()
    await stop_userbot(uid, logout=True)
    db.delete(uid)


# =========================================================================== #
#  ƏLAVƏ ƏMRLƏR (hava, çevirmə, şrift, mətn, kod, hesab, tarix, maliyyə, əyləncə …)
# =========================================================================== #
import binascii
import calendar
import statistics
import unicodedata
import uuid
import zlib


def bcmd(name: str, cat: str, desc: str, usage: str = "", aliases: tuple = ()):
    """cmd() kimidir, amma ad artıq mövcuddursa atlayır (toqquşma olmasın)."""
    if name in REGISTRY or any(a in REGISTRY for a in aliases):
        log.warning("bonus əmr atlandı (ad məşğuldur): %s", name)
        return lambda fn: fn
    return cmd(name, cat, desc, usage, aliases)


def fmtnum(x, nd: int = 4) -> str:
    """Ədədi səliqəli göstərir: 12.0 -> 12, 3.14159265 -> 3.1416"""
    if isinstance(x, int):
        return str(x)
    if x != x or x in (float("inf"), float("-inf")):
        return str(x)
    if abs(x) >= 1e15 or (0 < abs(x) < 1e-6):
        return f"{x:.6g}"
    s = f"{x:.{nd}f}".rstrip("0").rstrip(".")
    return s if s not in ("", "-0") else "0"


def nums_in(text: str) -> list[float]:
    return [float(x.replace(",", ".")) for x in re.findall(r"-?\d+(?:[.,]\d+)?", text)]


# --------------------------------------------------------------------------- #
#  HAVA — dəqiq, Selsi ilə (Open-Meteo; yoxdursa wttr.in ehtiyat)
# --------------------------------------------------------------------------- #
WMO_AZ = {
    0: "Aydın səma ☀️", 1: "Əsasən aydın 🌤", 2: "Az buludlu ⛅", 3: "Tam buludlu ☁️",
    45: "Duman 🌫", 48: "Qırovlu duman 🌫", 51: "Zəif çiskin 🌦", 53: "Çiskin 🌦", 55: "Güclü çiskin 🌧",
    56: "Donan çiskin 🌧", 57: "Güclü donan çiskin 🌧", 61: "Zəif yağış 🌦", 63: "Yağış 🌧", 65: "Güclü yağış 🌧",
    66: "Donan yağış 🌧", 67: "Güclü donan yağış 🌧", 71: "Zəif qar 🌨", 73: "Qar 🌨", 75: "Güclü qar ❄️",
    77: "Qar dənələri ❄️", 80: "Zəif leysan 🌦", 81: "Leysan 🌧", 82: "Şiddətli leysan ⛈", 85: "Qar leysanı 🌨",
    86: "Güclü qar leysanı ❄️", 95: "Tufan ⛈", 96: "Dolu ilə tufan ⛈", 99: "Güclü dolu ilə tufan ⛈",
}
_COMPASS = ["Şimal", "Şimal-şimal-şərq", "Şimal-şərq", "Şərq-şimal-şərq", "Şərq", "Şərq-cənub-şərq", "Cənub-şərq",
            "Cənub-cənub-şərq", "Cənub", "Cənub-cənub-qərb", "Cənub-qərb", "Qərb-cənub-qərb", "Qərb",
            "Qərb-şimal-qərb", "Şimal-qərb", "Şimal-şimal-qərb"]


def c_to_f(c: float) -> float:
    return c * 9 / 5 + 32


def f_to_c(f: float) -> float:
    return (f - 32) * 5 / 9


def wind_dir(deg: float) -> str:
    return _COMPASS[int((deg % 360) / 22.5 + 0.5) % 16]


async def geocode(q: str):
    data = await http_json("https://geocoding-api.open-meteo.com/v1/search", name=q, count=1, language="az", format="json")
    res = (data or {}).get("results") or []
    return res[0] if res else None


async def weather_open_meteo(lat: float, lon: float):
    return await http_json(
        "https://api.open-meteo.com/v1/forecast", latitude=lat, longitude=lon, timezone="auto",
        temperature_unit="celsius", wind_speed_unit="kmh", precipitation_unit="mm",
        current="temperature_2m,apparent_temperature,relative_humidity_2m,precipitation,weather_code,cloud_cover,"
                "pressure_msl,wind_speed_10m,wind_direction_10m,wind_gusts_10m,is_day",
        daily="temperature_2m_max,temperature_2m_min,sunrise,sunset,uv_index_max,precipitation_probability_max",
        forecast_days=1)


def format_weather(place: str, d: dict, show_f: bool = False) -> str:
    cur, daily = d["current"], d.get("daily") or {}
    t, fl = cur["temperature_2m"], cur["apparent_temperature"]

    def deg(v: float) -> str:
        return f"{v:.1f} °C" + (f" ({c_to_f(v):.1f} °F)" if show_f else "")

    lines = [f"🌍 <b>{esc(place)}</b>", f"{WMO_AZ.get(cur.get('weather_code'), '—')}", "",
             f"🌡 Temperatur: <b>{deg(t)}</b>", f"🤒 Hiss olunan: <b>{deg(fl)}</b>"]
    if daily.get("temperature_2m_max"):
        lines.append(f"📈 Bu gün: min <b>{deg(daily['temperature_2m_min'][0])}</b> · maks <b>{deg(daily['temperature_2m_max'][0])}</b>")
    lines += [
        f"💧 Rütubət: <b>{cur['relative_humidity_2m']}%</b>",
        f"☁️ Buludluluq: <b>{cur['cloud_cover']}%</b>",
        f"🌬 Külək: <b>{cur['wind_speed_10m']:.1f} km/saat</b> ({wind_dir(cur['wind_direction_10m'])}), "
        f"ani gücü {cur['wind_gusts_10m']:.1f} km/saat",
        f"🧭 Təzyiq: <b>{cur['pressure_msl']:.0f} hPa</b> (~{cur['pressure_msl'] * 0.750062:.0f} mm c.süt.)",
        f"🌧 Yağıntı: <b>{cur['precipitation']} mm</b>",
    ]
    if daily.get("precipitation_probability_max") and daily["precipitation_probability_max"][0] is not None:
        lines.append(f"☔ Yağış ehtimalı (bu gün): <b>{daily['precipitation_probability_max'][0]}%</b>")
    if daily.get("uv_index_max") and daily["uv_index_max"][0] is not None:
        lines.append(f"🕶 UV indeksi (maks): <b>{daily['uv_index_max'][0]:.1f}</b>")
    if daily.get("sunrise"):
        lines.append(f"🌅 Gün çıxır: {daily['sunrise'][0][-5:]}  🌇 Batır: {daily['sunset'][0][-5:]}")
    lines.append(f"\n🕒 Ölçmə vaxtı (yerli): {cur['time'].replace('T', ' ')}")
    return "\n".join(lines)


async def weather_text(query: str, show_f: bool = False) -> str:
    """Əvvəl Open-Meteo (onluq dəqiqlik), alınmasa wttr.in."""
    try:
        g = await geocode(query)
        if g:
            d = await weather_open_meteo(g["latitude"], g["longitude"])
            place = ", ".join(dict.fromkeys(x for x in (g.get("name"), g.get("admin1"), g.get("country")) if x))
            return format_weather(place, d, show_f)
    except Exception as ex:
        log.debug("open-meteo xətası: %s", ex)
    j = await http_json(f"https://wttr.in/{quote(query)}", format="j1", lang="az")
    cc = j["current_condition"][0]
    area = (j.get("nearest_area") or [{}])[0]
    nm = ", ".join(x[0]["value"] for x in (area.get("areaName"), area.get("country")) if x) or query
    t, fl = float(cc["temp_C"]), float(cc["FeelsLikeC"])

    def deg(v: float) -> str:
        return f"{v:.0f} °C" + (f" ({c_to_f(v):.0f} °F)" if show_f else "")

    desc = (cc.get("lang_az") or cc.get("weatherDesc") or [{"value": "—"}])[0]["value"]
    return (f"🌍 <b>{esc(nm)}</b>\n{esc(desc)}\n\n🌡 Temperatur: <b>{deg(t)}</b>\n🤒 Hiss olunan: <b>{deg(fl)}</b>\n"
            f"💧 Rütubət: <b>{cc['humidity']}%</b>\n🌬 Külək: <b>{cc['windspeedKmph']} km/saat</b> ({cc['winddir16Point']})\n"
            f"🧭 Təzyiq: <b>{cc['pressure']} hPa</b>\n👁 Görünmə: <b>{cc['visibility']} km</b>\n"
            f"🕶 UV: <b>{cc['uvIndex']}</b>\n\n🕒 {esc(cc.get('localObsDateTime', ''))}")


@cmd("weather", "Alət", "Dəqiq hava: °C, hiss olunan, külək, təzyiq… (-f əlavə et: °F də göstərilsin)", "[-f] [şəhər]", ("hava",))
async def c_weather(c: Ctx):
    args = c.args
    show_f = bool(re.search(r"(^|\s)-f(\s|$)", args))
    args = re.sub(r"(^|\s)-f(\s|$)", " ", args).strip()
    q = args or c.s.get("city") or "Baku"
    await c.edit("⏳ Hava məlumatı alınır…")
    try:
        await c.edit("🌤 " + (await weather_text(q, show_f)))
    except Exception as ex:
        await c.edit(f"❌ Hava tapılmadı (<code>{esc(q)}</code>): {esc(type(ex).__name__)}")


@cmd("setcity", "Profil", "Defolt şəhəri təyin edir (.weather yazanda istifadə olunur)", "<şəhər>")
async def c_setcity(c: Ctx):
    if not c.args:
        return await c.edit(f"Cari şəhər: <code>{esc(c.s.get('city') or 'Baku')}</code>")
    c.s["city"] = c.args[:60]
    c.ub.save()
    await c.edit(f"✅ Defolt şəhər: <b>{esc(c.s['city'])}</b>")


# --------------------------------------------------------------------------- #
#  HAVA (davam): 7 günlük proqnoz və hava keyfiyyəti — Open-Meteo (açar tələb etmir)
# --------------------------------------------------------------------------- #
def aqi_level(v: float) -> str:
    """ABŞ AQI şkalası."""
    for lim, txt in ((50, "🟢 Yaxşı"), (100, "🟡 Orta"), (150, "🟠 Həssas qruplar üçün zərərli"),
                     (200, "🔴 Zərərli"), (300, "🟣 Çox zərərli")):
        if v <= lim:
            return txt
    return "🟤 Təhlükəli"


async def _place_coords(q: str):
    g = await geocode(q)
    if not g:
        raise ValueError("şəhər tapılmadı")
    place = ", ".join(dict.fromkeys(x for x in (g.get("name"), g.get("admin1"), g.get("country")) if x))
    return g["latitude"], g["longitude"], place


def format_forecast(place: str, d: dict, show_f: bool = False) -> str:
    dl = d["daily"]

    def deg(v: float) -> str:
        return f"{v:.0f}°" + (f" ({c_to_f(v):.0f}°F)" if show_f else "")

    lines = [f"📅 <b>{esc(place)}</b> — 7 günlük proqnoz", ""]
    for i, day in enumerate(dl["time"]):
        dt = datetime.strptime(day, "%Y-%m-%d")
        pp = dl.get("precipitation_probability_max", [None] * 7)[i]
        rain = f" · ☔ {pp}%" if pp is not None else ""
        lines.append(f"<b>{DAYS_AZ[dt.weekday()][:3]} {dt:%d.%m}</b>  {WMO_AZ.get(dl['weather_code'][i], '—')}\n"
                     f"   🌡 {deg(dl['temperature_2m_min'][i])} … {deg(dl['temperature_2m_max'][i])}{rain}"
                     f" · 🌬 {dl['wind_speed_10m_max'][i]:.0f} km/saat")
    return "\n".join(lines)


def format_aqi(place: str, d: dict) -> str:
    cur = d["current"]
    aqi = cur.get("us_aqi")
    lines = [f"🌫 <b>{esc(place)}</b> — hava keyfiyyəti", ""]
    if aqi is not None:
        lines.append(f"AQI (ABŞ): <b>{aqi:.0f}</b> — {aqi_level(aqi)}")
    for key, label in (("pm2_5", "PM2.5"), ("pm10", "PM10"), ("ozone", "Ozon (O₃)"), ("nitrogen_dioxide", "NO₂"),
                       ("sulphur_dioxide", "SO₂"), ("carbon_monoxide", "CO")):
        if cur.get(key) is not None:
            lines.append(f"• {label}: <b>{cur[key]:.1f}</b> µg/m³")
    lines.append(f"\n🕒 {cur['time'].replace('T', ' ')} (yerli)")
    return "\n".join(lines)


@bcmd("forecast", "Hava", "7 günlük hava proqnozu (-f əlavə et: °F də göstərilsin)", "[-f] [şəhər]", ("proqnoz",))
async def c_forecast(c: Ctx):
    show_f = bool(re.search(r"(^|\s)-f(\s|$)", c.args))
    q = re.sub(r"(^|\s)-f(\s|$)", " ", c.args).strip() or c.s.get("city") or "Baku"
    await c.edit("⏳ Proqnoz alınır…")
    try:
        lat, lon, place = await _place_coords(q)
        d = await http_json("https://api.open-meteo.com/v1/forecast", latitude=lat, longitude=lon, timezone="auto",
                            forecast_days=7, wind_speed_unit="kmh",
                            daily="weather_code,temperature_2m_max,temperature_2m_min,precipitation_probability_max,wind_speed_10m_max")
        await c.edit(format_forecast(place, d, show_f))
    except Exception as ex:
        await c.edit(f"❌ Proqnoz alına bilmədi (<code>{esc(q)}</code>): {esc(type(ex).__name__)}")


@bcmd("aqi", "Hava", "Hava keyfiyyəti: AQI, PM2.5, PM10, ozon…", "[şəhər]", ("havakeyfiyyeti",))
async def c_aqi(c: Ctx):
    q = c.args.strip() or c.s.get("city") or "Baku"
    await c.edit("⏳ Hava keyfiyyəti alınır…")
    try:
        lat, lon, place = await _place_coords(q)
        d = await http_json("https://air-quality-api.open-meteo.com/v1/air-quality", latitude=lat, longitude=lon,
                            timezone="auto", current="us_aqi,pm10,pm2_5,carbon_monoxide,nitrogen_dioxide,sulphur_dioxide,ozone")
        await c.edit(format_aqi(place, d))
    except Exception as ex:
        await c.edit(f"❌ Məlumat alına bilmədi (<code>{esc(q)}</code>): {esc(type(ex).__name__)}")


# --------------------------------------------------------------------------- #
#  ÇEVİRMƏLƏR (hamısı «a2b <ədəd>» formasında)
# --------------------------------------------------------------------------- #
def _conv_cmd(name: str, cat: str, label: str, fn, ua: str, ub_: str):
    @bcmd(name, cat, label, "<ədəd>")
    async def _c(c: Ctx):
        src = c.args
        if not src:
            r = await c.reply_msg()
            src = (r.raw_text or "") if r else ""
        ns = nums_in(src)
        if not ns:
            return await c.edit(f"❌ Ədəd yaz: <code>{c.s['prefix']}{name} 10</code>")
        lines = [f"🔁 <b>{fmtnum(x)} {esc(ua)}</b> = <b>{fmtnum(fn(x))} {esc(ub_)}</b>" for x in ns[:20]]
        await c.edit("\n".join(lines))
    return _c


# vahid çevirmələri: (əmr, vurma əmsalı, kateqoriya, a, b)
for _n, _k, _cat, _ua, _ub in [
    ("km2mi", 1 / 1.609344, "Çevirmə", "km", "mil"), ("mi2km", 1.609344, "Çevirmə", "mil", "km"),
    ("kg2lb", 1 / 0.45359237, "Çevirmə", "kq", "funt"), ("lb2kg", 0.45359237, "Çevirmə", "funt", "kq"),
    ("cm2in", 1 / 2.54, "Çevirmə", "sm", "düym"), ("in2cm", 2.54, "Çevirmə", "düym", "sm"),
    ("gb2mb", 1024, "Vahid", "GB", "MB"), ("mb2gb", 1 / 1024, "Vahid", "MB", "GB"),
]:
    _conv_cmd(_n, _cat, f"{_ua} → {_ub}", (lambda x, k=_k: x * k), _ua, _ub)


# uzunluq (baza: metr)

# çəki (baza: kq) və həcm (baza: litr)

# sürət, sahə (digər)

# temperatur
for _n, _f, _a, _b in [
    ("c2f", c_to_f, "°C", "°F"),
    ("f2c", f_to_c, "°F", "°C"),
]:
    _conv_cmd(_n, "Çevirmə", f"{_a} → {_b}", _f, _a, _b)

# data və vaxt


@bcmd("sec2hms", "Vahid", "Saniyəni saat:dəq:san formasına çevirir", "<saniyə>")
async def c_sec2hms(c: Ctx):
    ns = nums_in(c.args)
    if not ns:
        return await c.edit("❌ Saniyə yaz.")
    s = int(ns[0])
    await c.edit(f"⏱ {s} san = <b>{s // 3600:02d}:{s % 3600 // 60:02d}:{s % 60:02d}</b> ({human(s)})")


@bcmd("hms2sec", "Vahid", "SS:DD:SN formasını saniyəyə çevirir", "<01:30:00>")
async def c_hms2sec(c: Ctx):
    p = [int(x) for x in re.findall(r"\d+", c.args)][-3:]
    if not p:
        return await c.edit("❌ Nümunə: <code>1:30:00</code>")
    p = [0] * (3 - len(p)) + p
    await c.edit(f"⏱ {c.args} = <b>{p[0] * 3600 + p[1] * 60 + p[2]}</b> san")


# --------------------------------------------------------------------------- #
#  ŞRİFTLƏR
# --------------------------------------------------------------------------- #
_UP, _LO, _DG = string.ascii_uppercase, string.ascii_lowercase, string.digits


def _alpha_map(up0: int, lo0: int, dg0: int | None = None, exc: dict | None = None) -> dict[str, str]:
    m = {}
    for i, ch in enumerate(_UP):
        m[ch] = chr(up0 + i)
    for i, ch in enumerate(_LO):
        m[ch] = chr(lo0 + i)
    if dg0:
        for i, ch in enumerate(_DG):
            m[ch] = chr(dg0 + i)
    m.update(exc or {})
    return m


_SCRIPT_EXC = {"B": "ℬ", "E": "ℰ", "F": "ℱ", "H": "ℋ", "I": "ℐ", "L": "ℒ", "M": "ℳ", "R": "ℛ", "e": "ℯ", "g": "ℊ", "o": "ℴ"}

FONTS: dict[str, tuple[str, dict[str, str]]] = {
    "bold": ("Qalın", _alpha_map(0x1D400, 0x1D41A, 0x1D7CE)),
    "italic": ("Kursiv", _alpha_map(0x1D434, 0x1D44E, None, {"h": "ℎ"})),
    "script": ("Əl yazısı", _alpha_map(0x1D49C, 0x1D4B6, None, _SCRIPT_EXC)),
    "smallcaps": ("Kiçik baş hərflər", dict(zip(_LO, "ᴀʙᴄᴅᴇꜰɢʜɪᴊᴋʟᴍɴᴏᴘǫʀꜱᴛᴜᴠᴡxʏᴢ"))),
}


def apply_font(text: str, key: str) -> str:
    mp = FONTS[key][1]
    return "".join(mp.get(ch, mp.get(ch.lower(), ch) if key == "smallcaps" else ch) for ch in text)


def _font_cmd(key: str, label: str):
    @bcmd(f"f_{key}", "Şrift", f"{label} şrift", "<mətn | cavab>")
    async def _f(c: Ctx):
        t = await text_arg(c)
        await c.edit(esc(apply_font(t, key)) if t else "❌ Mətn yoxdur.")
    return _f


for _k, (_lab, _) in FONTS.items():
    _font_cmd(_k, _lab)


# --------------------------------------------------------------------------- #
#  MƏTN ƏMRLƏRİ
# --------------------------------------------------------------------------- #


def _words(t: str) -> list[str]:
    return re.findall(r"[^\W_]+", t, re.U)


TEXT_OPS: dict[str, tuple[str, object]] = {
    "tersle": ("Mətni tərsinə yazır", lambda t: t[::-1]),
    "spaced": ("h ə r f l ə r i  a r a l ı", lambda t: " ".join(t)),
    "slug": ("URL üçün slug (az hərflər latınlaşır)", lambda t: "-".join(_words(norm(t)))),
}


def _text_cmd(name: str, desc: str, fn):
    @bcmd(name, "Mətn", desc, "<mətn | cavab>")
    async def _t(c: Ctx):
        t = await text_arg(c)
        if not t:
            return await c.edit("❌ Mətn yoxdur.")
        await c.edit(esc(fn(t)))
    return _t


for _n, (_d, _fn) in TEXT_OPS.items():
    _text_cmd(_n, _d, _fn)


# --------------------------------------------------------------------------- #
#  KOD / HASH / GENERATORLAR
# --------------------------------------------------------------------------- #


_MORSE = {"a": ".-", "b": "-...", "c": "-.-.", "d": "-..", "e": ".", "f": "..-.", "g": "--.", "h": "....", "i": "..",
          "j": ".---", "k": "-.-", "l": ".-..", "m": "--", "n": "-.", "o": "---", "p": ".--.", "q": "--.-", "r": ".-.",
          "s": "...", "t": "-", "u": "..-", "v": "...-", "w": ".--", "x": "-..-", "y": "-.--", "z": "--..",
          "0": "-----", "1": ".----", "2": "..---", "3": "...--", "4": "....-", "5": ".....", "6": "-....", "7": "--...",
          "8": "---..", "9": "----.", ".": ".-.-.-", ",": "--..--", "?": "..--..", "!": "-.-.--"}
_MORSE_REV = {v: k for k, v in _MORSE.items()}
_ASCII_FALLBACK = str.maketrans({"ə": "e", "ö": "o", "ü": "u", "ç": "c", "ş": "s", "ğ": "g", "ı": "i", "İ": "i",
                                 "Ə": "e", "Ö": "o", "Ü": "u", "Ç": "c", "Ş": "s", "Ğ": "g"})

CODE_OPS: dict[str, tuple[str, object]] = {
    "tobin": ("Mətni ikilik kodlara çevirir", lambda t: " ".join(f"{b:08b}" for b in t.encode())),
    "frombin": ("İkilik kodları mətnə çevirir", lambda t: bytes(int(x, 2) for x in t.split()).decode()),
    "tohex": ("Mətni hex-ə çevirir", lambda t: t.encode().hex(" ")),
    "fromhex": ("Hex-i mətnə çevirir", lambda t: bytes.fromhex(t).decode()),
    "morse": ("Mətni Morze əlifbasına çevirir (latın)", lambda t: " / ".join(" ".join(_MORSE.get(ch, "?") for ch in w) for w in t.lower().translate(_ASCII_FALLBACK).split())),
    "unmorse": ("Morze kodunu mətnə çevirir", lambda t: " ".join("".join(_MORSE_REV.get(x, "?") for x in w.split()) for w in t.split("/"))),
}


def _code_cmd(name: str, desc: str, fn):
    @bcmd(name, "Kod", desc, "<mətn | cavab>")
    async def _t(c: Ctx):
        t = await text_arg(c)
        if not t:
            return await c.edit("❌ Mətn yoxdur.")
        try:
            out = fn(t)
        except Exception as ex:
            return await c.edit(f"❌ Çevrilmədi: {esc(type(ex).__name__)}")
        await c.edit(f"<code>{esc(out)}</code>")
    return _t


for _n, (_d, _fn) in CODE_OPS.items():
    _code_cmd(_n, _d, _fn)


@bcmd("uuid4", "Kod", "Təsadüfi UUID v4")
async def c_uuid4(c: Ctx):
    await c.edit(f"<code>{uuid.uuid4()}</code>")


@bcmd("token", "Kod", "Təhlükəsiz URL token", "[bayt]")
async def c_token(c: Ctx):
    n = min(max(int(c.parts[0]), 4), 128) if c.parts and c.parts[0].isdigit() else 24
    await c.edit(f"<code>{secrets.token_urlsafe(n)}</code>")


# --------------------------------------------------------------------------- #
#  ƏDƏDLƏR (ədədlər nəzəriyyəsi, say sistemləri)
# --------------------------------------------------------------------------- #
_SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in _SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in _SMALL_PRIMES:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factorize(n: int) -> dict[int, int]:
    f: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


_ROMAN = [(1000, "M"), (900, "CM"), (500, "D"), (400, "CD"), (100, "C"), (90, "XC"), (50, "L"), (40, "XL"), (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")]


def to_roman(n: int) -> str:
    out = ""
    for v, s in _ROMAN:
        while n >= v:
            out += s
            n -= v
    return out


def _first_int(args: str) -> int:
    m = re.search(r"-?\d+", args.replace("_", "").replace(" ", " "))
    if not m:
        raise ValueError("ədəd yoxdur")
    return int(m.group())


def _int_cmd(name: str, desc: str, fn, usage: str = "<ədəd>", cat: str = "Ədəd"):
    @bcmd(name, cat, desc, usage)
    async def _c(c: Ctx):
        src = c.args
        if not src:
            r = await c.reply_msg()
            src = (r.raw_text or "") if r else ""
        try:
            n = _first_int(src)
            out = fn(n)
        except ValueError as ex:
            return await c.edit(f"❌ {esc(ex)}. Nümunə: <code>{c.s['prefix']}{name} 97</code>")
        except OverflowError:
            return await c.edit("❌ Ədəd çox böyükdür.")
        await c.edit(out)
    return _c


def _limit(n: int, lo: int, hi: int):
    if not lo <= n <= hi:
        raise ValueError(f"ədəd {lo}…{hi} aralığında olmalıdır")


def _r_isprime(n):
    if is_prime(n):
        return f"✅ <b>{n}</b> sadə ədəddir"
    if n < 2:
        return f"❌ <b>{n}</b> sadə deyil (sadə ədədlər 2-dən başlayır)"
    _limit(n, 2, 10 ** 12)
    return f"❌ <b>{n}</b> sadə deyil — ən kiçik bölən: <b>{min(factorize(n))}</b>"


def _r_factor(n):
    _limit(n, 2, 10 ** 12)
    f = factorize(n)
    return f"🧩 {n} = <b>" + " × ".join(f"{p}" + (f"^{e}" if e > 1 else "") for p, e in f.items()) + "</b>"


def _r_fact(n):
    _limit(n, 0, 1000)
    v = str(math.factorial(n))
    return f"❗ {n}! = <b>{v if len(v) < 3500 else v[:30] + '…'}</b> ({len(v)} rəqəm)"


def _r_dec2bin(n):
    return f"🔢 {n} = <code>{bin(n).replace('0b', '')}</code> (2-lik)"


def _r_roman(n):
    _limit(n, 1, 3999)
    return f"🏛 {n} = <b>{to_roman(n)}</b>"


for _n, _d, _f in [
    ("isprime", "Ədəd sadədirmi?", _r_isprime),
    ("factor", "Sadə vuruqlara ayırır", _r_factor),
    ("fact", "Faktorial (N!)", _r_fact),
    ("dec2bin", "10-luq → 2-lik", _r_dec2bin),
    ("roman", "Ədəd → Roma rəqəmi (1-3999)", _r_roman),
]:
    _int_cmd(_n, _d, _f)


def _base_cmd(name: str, desc: str, base: int, label: str):
    @bcmd(name, "Ədəd", desc, "<ədəd>")
    async def _c(c: Ctx):
        t = re.sub(r"^0[xbo]", "", c.args.strip().lower().replace(" ", ""))
        try:
            v = int(t, base)
        except ValueError:
            return await c.edit(f"❌ Düzgün {label} ədəd yaz.")
        await c.edit(f"🔢 <code>{esc(t)}</code> ({label}) = <b>{v}</b> (10-luq)")
    return _c


_base_cmd("bin2dec", "2-lik → 10-luq", 2, "2-lik")


def _multi_int_cmd(name: str, desc: str, fn):
    @bcmd(name, "Ədəd", desc, "<ədəd> <ədəd> …")
    async def _c(c: Ctx):
        ns = [int(x) for x in re.findall(r"-?\d+", c.args)]
        if len(ns) < 2:
            return await c.edit("❌ Ən azı iki ədəd yaz.")
        await c.edit(fn(ns))
    return _c


_multi_int_cmd("gcd", "Ən böyük ortaq bölən (ƏBOB)", lambda ns: f"🔗 ƏBOB({', '.join(map(str, ns))}) = <b>{math.gcd(*ns)}</b>")
_multi_int_cmd("lcm", "Ən kiçik ortaq bölünən (ƏKOB)", lambda ns: f"🔗 ƏKOB({', '.join(map(str, ns))}) = <b>{math.lcm(*ns)}</b>")


# --------------------------------------------------------------------------- #
#  HESAB (düsturlar, statistika, maliyyə hesabları)
# --------------------------------------------------------------------------- #
def _calc_cmd(name: str, desc: str, usage: str, need: int, fn):
    @bcmd(name, "Hesab", desc, usage)
    async def _c(c: Ctx):
        src = c.args
        if not src:
            r = await c.reply_msg()
            src = (r.raw_text or "") if r else ""
        ns = nums_in(src)
        if len(ns) < need:
            return await c.edit(f"❌ Ən azı {need} ədəd lazımdır. Nümunə: <code>{c.s['prefix']}{name} {usage}</code>")
        try:
            out = fn(ns)
        except ZeroDivisionError:
            return await c.edit("❌ Sıfıra bölmə baş verdi.")
        except (ValueError, OverflowError) as ex:
            return await c.edit(f"❌ Hesablana bilmədi: {esc(ex)}")
        await c.edit(out)
    return _c


def _bmi(ns):
    kg, cm = ns[0], ns[1]
    v = kg / (cm / 100) ** 2
    cat = "aşağı çəki" if v < 18.5 else "normal çəki" if v < 25 else "artıq çəki" if v < 30 else "piylənmə"
    return f"⚖️ BMI = <b>{v:.1f}</b> — {cat} (ÜST təsnifatı)"


def _loan(ns):
    p, rate, years = ns[:3]
    n, r = int(years * 12), rate / 1200
    pay = p / n if r == 0 else p * r * (1 + r) ** n / ((1 + r) ** n - 1)
    return (f"🏦 Aylıq ödəniş: <b>{pay:,.2f}</b>\nCəmi ödəniş: <b>{pay * n:,.2f}</b>\n"
            f"Faiz xərci: <b>{pay * n - p:,.2f}</b> ({n} ay)")


for _n, _d, _u, _need, _f in [
    ("avg", "Ədədi ortaq", "4 8 15", 1, lambda ns: f"📊 Ortaq = <b>{fmtnum(sum(ns) / len(ns))}</b>"),
    ("median", "Median", "3 1 9 7", 1, lambda ns: f"📊 Median = <b>{fmtnum(statistics.median(ns))}</b>"),
    ("percent", "X faizi Y-dən nə qədərdir", "<faiz> <ədəd>", 2, lambda ns: f"％ {fmtnum(ns[1])}-in {fmtnum(ns[0])}%-i = <b>{fmtnum(ns[1] * ns[0] / 100)}</b>"),
    ("discount", "Endirimli qiymət", "<qiymət> <endirim%>", 2, lambda ns: f"🏷 Yeni qiymət: <b>{fmtnum(ns[0] * (1 - ns[1] / 100), 2)}</b> (qənaət {fmtnum(ns[0] * ns[1] / 100, 2)})"),
    ("tip", "Çay pulu və bölüşdürmə", "<hesab> <faiz> [nəfər]", 2, lambda ns: (lambda tp, n: f"🍽 Çay pulu: <b>{tp:.2f}</b>\nCəmi: <b>{ns[0] + tp:.2f}</b>\nNəfər başına: <b>{(ns[0] + tp) / n:.2f}</b>")(ns[0] * ns[1] / 100, max(1, int(ns[2])) if len(ns) > 2 else 1)),
    ("vat", "ƏDV (defolt 18%)", "<məbləğ> [faiz]", 1, lambda ns: (lambda r: f"🧾 ƏDV-siz: <b>{ns[0]:.2f}</b>\nƏDV ({fmtnum(r)}%): <b>{ns[0] * r / 100:.2f}</b>\nƏDV ilə: <b>{ns[0] * (1 + r / 100):.2f}</b>\nƏDV daxil məbləğdən ayırsan: <b>{ns[0] - ns[0] / (1 + r / 100):.2f}</b>")(ns[1] if len(ns) > 1 else 18.0)),
    ("bmi", "Bədən kütlə indeksi", "<kq> <sm>", 2, _bmi),
    ("loan", "Kredit aylıq ödənişi", "<məbləğ> <illik%> <il>", 3, _loan),
]:
    _calc_cmd(_n, _d, _u, _need, _f)


# --------------------------------------------------------------------------- #
#  TARİX / VAXT
# --------------------------------------------------------------------------- #
def parse_date(s: str):
    s = s.strip()
    for fmt in ("%Y-%m-%d", "%d.%m.%Y", "%d/%m/%Y", "%Y.%m.%d", "%d-%m-%Y"):
        try:
            return datetime.strptime(s, fmt).date()
        except ValueError:
            pass
    return None


def dates_in(text: str) -> list:
    out = []
    for m in re.findall(r"\d{4}[-./]\d{1,2}[-./]\d{1,2}|\d{1,2}[-./]\d{1,2}[-./]\d{4}", text):
        d = parse_date(m.replace("/", ".") if re.match(r"\d{1,2}/", m) else m)
        if d is None:
            d = parse_date(m)
        if d:
            out.append(d)
    return out


def today_of(c: Ctx):
    return c.ub.now().date()


@bcmd("daysto", "Tarix", "Tarixə neçə gün qalıb / keçib", "<tarix>")
async def c_daysto(c: Ctx):
    ds = dates_in(c.args)
    if not ds:
        return await c.edit("❌ Tarix yaz: <code>.daysto 2027-01-01</code> və ya <code>31.12.2026</code>")
    d, t = ds[0], today_of(c)
    n = (d - t).days
    txt = f"📅 {d:%d.%m.%Y} tarixinə <b>{n}</b> gün qalıb" if n > 0 else f"📅 {d:%d.%m.%Y} tarixindən <b>{-n}</b> gün keçib" if n < 0 else "📅 Bu gündür!"
    await c.edit(txt + (f" (~{n // 7} həftə)" if abs(n) >= 7 else ""))


@bcmd("age", "Tarix", "Doğum tarixindən yaş: il, ay, gün", "<doğum tarixi>")
async def c_age(c: Ctx):
    ds = dates_in(c.args)
    if not ds:
        return await c.edit("❌ Nümunə: <code>.age 15.06.1995</code>")
    b, t = ds[0], today_of(c)
    if b > t:
        return await c.edit("❌ Doğum tarixi gələcəkdədir.")
    y, m, d = t.year - b.year, t.month - b.month, t.day - b.day
    if d < 0:
        m -= 1
        d += calendar.monthrange(t.year if t.month > 1 else t.year - 1, t.month - 1 or 12)[1]
    if m < 0:
        y -= 1
        m += 12
    try:
        nb = b.replace(year=t.year)
    except ValueError:
        nb = b.replace(year=t.year, day=28)
    if nb < t:
        try:
            nb = b.replace(year=t.year + 1)
        except ValueError:
            nb = b.replace(year=t.year + 1, day=28)
    total = (t - b).days
    await c.edit(f"🎂 Yaşın: <b>{y} il, {m} ay, {d} gün</b>\n📆 Cəmi: <b>{total:,}</b> gün ≈ {total * 24:,} saat\n"
                 f"🎈 Növbəti ad günü: <b>{(nb - t).days}</b> gün sonra ({DAYS_AZ[nb.weekday()]})")


@bcmd("weekday", "Tarix", "Tarixin həftənin hansı gününə düşdüyü", "[tarix]")
async def c_weekday(c: Ctx):
    ds = dates_in(c.args) or [today_of(c)]
    await c.edit(f"📅 {ds[0]:%d.%m.%Y} — <b>{DAYS_AZ[ds[0].weekday()]}</b>")


@bcmd("weeknum", "Tarix", "ISO həftə nömrəsi", "[tarix]")
async def c_weeknum(c: Ctx):
    d = (dates_in(c.args) or [today_of(c)])[0]
    await c.edit(f"📅 {d:%d.%m.%Y} ildə <b>{d.isocalendar()[1]}</b>-ci həftədir")


@bcmd("datediff", "Tarix", "İki tarix arasındakı fərq", "<tarix1> <tarix2>")
async def c_datediff(c: Ctx):
    ds = dates_in(c.args)
    if len(ds) < 2:
        return await c.edit("❌ İki tarix yaz: <code>.datediff 01.01.2026 11.12.2026</code>")
    a, b = sorted(ds[:2])
    n = (b - a).days
    await c.edit(f"📆 {a:%d.%m.%Y} ↔ {b:%d.%m.%Y}: <b>{n}</b> gün (~{n // 7} həftə {n % 7} gün; {n / 365.2425:.2f} il)")


@bcmd("unix", "Tarix", "Unix timestamp (indi və ya verilən tarix)", "[tarix]")
async def c_unix(c: Ctx):
    ds = dates_in(c.args)
    if ds:
        ts = int(datetime(ds[0].year, ds[0].month, ds[0].day, tzinfo=timezone.utc).timestamp())
        return await c.edit(f"🕰 {ds[0]:%d.%m.%Y} 00:00 UTC = <code>{ts}</code>")
    await c.edit(f"🕰 İndi: <code>{int(time.time())}</code>")


@bcmd("fromunix", "Tarix", "Unix timestamp → tarix", "<saniyə>")
async def c_fromunix(c: Ctx):
    ns = re.findall(r"\d+", c.args)
    if not ns:
        return await c.edit("❌ Timestamp yaz: <code>.fromunix 1700000000</code>")
    v = int(ns[0])
    if v > 10 ** 11:
        v //= 1000
    dt = datetime.fromtimestamp(v, get_tz(c.s["tz"]))
    await c.edit(f"🕰 {v} → <b>{dt:%d.%m.%Y %H:%M:%S}</b> ({c.s['tz']})")


# --------------------------------------------------------------------------- #
#  BÜRC / FAL
# --------------------------------------------------------------------------- #
ZODIAC = [  # (ad, ascii-əmr, emoji, (başlanğıc ay, gün))
    ("Oğlaq", "oglaq", "♑", (12, 22)), ("Dolça", "dolca", "♒", (1, 20)), ("Balıqlar", "baliqlar", "♓", (2, 19)),
    ("Qoç", "qoc", "♈", (3, 21)), ("Buğa", "buga", "♉", (4, 20)), ("Əkizlər", "ekizler", "♊", (5, 21)),
    ("Xərçəng", "xerceng", "♋", (6, 21)), ("Şir", "sir", "♌", (7, 23)), ("Qız", "qiz", "♍", (8, 23)),
    ("Tərəzi", "terezi", "♎", (9, 23)), ("Əqrəb", "eqreb", "♏", (10, 23)), ("Oxatan", "oxatan", "♐", (11, 22)),
]


def zodiac_of(month: int, day: int):
    cur = ZODIAC[0]
    for z in sorted(ZODIAC, key=lambda z: z[3]):
        if (month, day) >= z[3]:
            cur = z
    return cur if (month, day) >= (1, 1) else ZODIAC[0]


@bcmd("burc", "Bürc", "Doğum tarixindən bürcünü tapır", "<tarix>")
async def c_burc(c: Ctx):
    ds = dates_in(c.args)
    if not ds:
        m = re.search(r"(\d{1,2})[./-](\d{1,2})", c.args)
        if not m:
            return await c.edit("❌ Nümunə: <code>.burc 15.06.1995</code>")
        d, mo = int(m.group(1)), int(m.group(2))
    else:
        d, mo = ds[0].day, ds[0].month
    z = zodiac_of(mo, d)
    await c.edit(f"{z[2]} Bürcün: <b>{z[0]}</b>")


# --------------------------------------------------------------------------- #
#  ŞƏHƏR SAATLARI (40) və ŞƏHƏR HAVASI (40)
# --------------------------------------------------------------------------- #
TIME_CITIES = [
    ("istanbul", "İstanbul", "Europe/Istanbul"),
    ("moskva", "Moskva", "Europe/Moscow"),
    ("london", "London", "Europe/London"),
    ("dubay", "Dubay", "Asia/Dubai"),
]


def _time_cmd(name: str, label: str, tz: str):
    @bcmd(name, "Saatlar", f"{label} vaxtı", "")
    async def _t(c: Ctx):
        z = ZoneInfo(tz)
        now = datetime.now(z)
        mine = c.ub.now()
        diff = (now.utcoffset() - mine.utcoffset()).total_seconds() / 3600
        off = now.utcoffset().total_seconds() / 3600
        rel = "sənin vaxtınla eynidir" if diff == 0 else f"səndən {abs(diff):g} saat {'irəlidədir' if diff > 0 else 'geridədir'}"
        await c.edit(f"🕒 <b>{label}</b>: <b>{now:%H:%M:%S}</b>\n📅 {DAYS_AZ[now.weekday()]}, {now:%d.%m.%Y}\n🌐 UTC{off:+g} · {rel}")
    return _t


for _n, _lab, _tz in TIME_CITIES:
    _time_cmd(_n, _lab, _tz)


# --------------------------------------------------------------------------- #
#  ƏYLƏNCƏ
# --------------------------------------------------------------------------- #


@bcmd("coin", "Əyləncə", "Yazı-şir atmaq")
async def c_coin(c: Ctx):
    await c.edit(f"🪙 <b>{random.choice(['Yazı', 'Şir'])}</b>")


@bcmd("dice", "Əyləncə", "Zər atır (1-6)")
async def c_dice(c: Ctx):
    await c.edit(f"🎲 <b>{random.randint(1, 6)}</b>")


@bcmd("roll", "Əyləncə", "Zər formatı NdM (məs: 3d6+2)", "<3d6>")
async def c_roll(c: Ctx):
    m = re.fullmatch(r"(\d{1,3})d(\d{1,4})([+-]\d+)?", c.args.replace(" ", "").lower())
    if not m:
        return await c.edit("❌ Nümunə: <code>.roll 3d6+2</code>")
    n, s, mod = int(m.group(1)), int(m.group(2)), int(m.group(3) or 0)
    rolls = [random.randint(1, max(1, s)) for _ in range(n)]
    await c.edit(f"🎲 {n}d{s}{mod:+d}: {rolls[:30]} → <b>{sum(rolls) + mod}</b>")


@bcmd("ball", "Əyləncə", "Sehrli şar: bəli/xeyr sualı", "<sual>")
async def c_ball(c: Ctx):
    a = random.choice(["Bəli, əminəm.", "Əlbəttə!", "Bütün əlamətlər «bəli» deyir.", "Ola bilər.", "Sonra yenə soruş.",
                       "İndi deyə bilmərəm.", "Buna güvənmə.", "Xeyr.", "Mənbələrim «xeyr» deyir.", "Çox şübhəlidir."])
    await c.edit(f"🎱 {esc(c.args) + chr(10) if c.args else ''}<b>{a}</b>")


@bcmd("yesno", "Əyləncə", "Bəli və ya Xeyr")
async def c_yesno(c: Ctx):
    await c.edit(f"🔮 <b>{random.choice(['Bəli ✅', 'Xeyr ❌'])}</b>")


@bcmd("choose", "Əyləncə", "Variantlardan birini seçir (| ilə ayır)", "<a | b | c>")
async def c_choose(c: Ctx):
    opts = [x.strip() for x in re.split(r"\||,|\sya\s", c.args) if x.strip()]
    if len(opts) < 2:
        return await c.edit("❌ Nümunə: <code>.choose pizza | plov | dolma</code>")
    await c.edit(f"🎯 Seçimim: <b>{esc(random.choice(opts))}</b>")


@bcmd("rate", "Əyləncə", "Hər şeyə təsadüfi 0-10 qiymət", "<nə>")
async def c_rate(c: Ctx):
    r = random.Random(norm(c.args)).randint(0, 10) if c.args else random.randint(0, 10)
    await c.edit(f"⭐ {esc(c.args or 'Bu')}: <b>{r}/10</b>")


# --------------------------------------------------------------------------- #
#  FAKTLAR (təəccüblü) — mövzular üzrə
# --------------------------------------------------------------------------- #
FACTS: dict[str, tuple[str, list[str]]] = {
    "heyvan": ("🐙 Heyvanlar", [
        "Ahtapotun üç ürəyi var və qanı mavidir (mis tərkibli hemosianin).",
        "Vombatın nəcisi kub formasındadır.",
        "Dənizqunduzları yatarkən axıntı aparmasın deyə bir-birinin əlindən tutur.",
        "Zürafənin də boynunda insanlardakı kimi cəmi 7 fəqərə var.",
        "Qarğalar insan üzlərini tanıyır və uzun müddət yadda saxlayır.",
        "Delfinlər fit səsləri ilə bir-birini «adı» ilə çağırır.",
        "Bir işçi arı ömrü boyu cəmi çay qaşığının təxminən on ikidə biri qədər bal hazırlayır.",
        "Yeni doğulmuş kənquru balası təxminən 2 sm uzunluğunda olur.",
    ]),
    "kosmos": ("🪐 Kosmos", [
        "Venerada bir gün (öz oxu ətrafında dönmə) bir ilindən uzundur.",
        "Kosmosda səs yayılmır — səsin yayılması üçün mühit lazımdır.",
        "Günəş Günəş sistemi kütləsinin təxminən 99,8%-ni təşkil edir.",
        "Saturnun orta sıxlığı sudan azdır — kifayət qədər böyük okean olsaydı, üzərdi.",
        "Ay Yerdən hər il təxminən 3,8 sm uzaqlaşır.",
        "Günəş işığı Yerə təxminən 8 dəqiqə 20 saniyəyə çatır.",
        "Marsda Günəşin batışı mavi rəngdə görünür.",
        "Marsdakı Olimp dağı Günəş sisteminin ən hündür dağıdır — təxminən 22 km.",
        "Kosmosda qalan astronavtlar bir neçə santimetr uzanır (onurğa boşalır).",
    ]),
    "beden": ("🫀 İnsan bədəni", [
        "İnsan bədənində təxminən 37 trilyon hüceyrə var.",
        "Gözün buynuz qişasında qan damarı yoxdur — oksigeni birbaşa havadan alır.",
        "Beyin bədən çəkisinin təxminən 2%-ni təşkil edir, amma enerjinin təxminən 20%-ni sərf edir.",
        "Əsnəməyin dəqiq səbəbi elm üçün hələ də tam aydın deyil.",
        "Yetkin insan skeletində təxminən 206 sümük var, körpələrdə isə daha çox.",
        "Orta qulaqdakı üzəngi sümüyü bədənin ən kiçik sümüyüdür.",
        "Mədənin selikli qişası bir neçə gündən bir yenilənir.",
    ]),
    "az": ("🇦🇿 Azərbaycan", [
        "1846-cı ildə Bakıda (Bibiheybət) dünyada ilk dəfə neft quyusu mexaniki üsulla qazıldı.",
        "Azərbaycan Xalq Cümhuriyyəti (1918) Şərqdə ilk demokratik respublika idi və qadınlara seçki hüququ verdi.",
        "Qobustan qaya rəsmləri 2007-ci ildə YUNESKO-nun Ümumdünya İrs siyahısına daxil edilib.",
        "İçərişəhər 2000-ci ildən YUNESKO-nun Ümumdünya İrs siyahısındadır.",
        "Dünyadakı palçıq vulkanlarının təxminən yarıya yaxını Azərbaycandadır.",
        "Üzeyir Hacıbəylinin «Leyli və Məcnun» operası (1908) müsəlman Şərqində ilk opera sayılır.",
        "Xəzər dənizi dünyanın ən böyük qapalı su hövzəsidir; səviyyəsi okeandan təxminən 28 metr aşağıdır.",
        "Şəki Xan Sarayının şəbəkə pəncərələri mismar və yapışqan işlədilmədən yığılıb.",
        "Azərbaycan əlifbasında 32 hərf var.",
    ]),
    "tarix": ("🏛 Tarix", [
        "Oksfordda tədris Aztek imperiyasının yaranmasından (1428) əvvəl başlamışdı.",
        "Kleopatra Giza ehramının tikilməsindən çox, Aya ilk enişə daha yaxın zamanda yaşayıb.",
        "Mamontlar ehramlar tikilərkən hələ Vrangel adasında yaşayırdı.",
        "Vikinqlər buynuzlu dəbilqə taxmırdılar — bu obraz 19-cu əsr tamaşalarından gəlir.",
        "İlk poçt markası 1840-cı ildə Britaniyada buraxılan «Penny Black» olub.",
        "Tarixin ən qısa müharibəsi — 1896-cı il Britaniya–Zanzibar müharibəsi — təxminən 40 dəqiqə çəkib.",
        "Çin səddinin kosmosdan çılpaq gözlə görünməsi mifdir.",
    ]),
    "elm": ("🔬 Elm", [
        "İldırım kanalının temperaturu Günəş səthindən təxminən 5 dəfə yüksək ola bilər.",
        "Su 4 °C-də ən sıx olur, ona görə buz suyun üzərində üzür.",
        "Şahmatda mümkün oyun variantlarının sayı (~10¹²⁰) kainatdakı atomların sayından (~10⁸⁰) çoxdur.",
        "Almaz və qrafit eyni elementdir — karbon; fərq atomların düzülüşündədir.",
        "Adi vərəqi yarıya 7–8 dəfədən çox qatlamaq çox çətindir.",
        "Banan botaniki baxımdan giləmeyvədir, çiyələk isə deyil.",
        "Hidrogen kainatda ən çox yayılmış elementdir.",
    ]),
    "yemek": ("🍽 Yemək", [
        "Pomidor botanika baxımından meyvədir.",
        "Qəhvə «dənələri» əslində meyvənin toxumlarıdır.",
        "Fıstıq bitki olaraq paxlalılar ailəsindəndir, qoz deyil.",
        "Kartof ilk dəfə And dağlarında əhliləşdirilib.",
        "Quşlar acı bibərdəki kapsaisini hiss etmir.",
        "Zəfəran çəkiyə görə ən bahalı ədviyyatdır — bir kiloqram üçün yüz minlərlə çiçək lazımdır.",
        "Düzgün saxlanılan bal praktiki olaraq xarab olmur.",
    ]),
    "dil": ("🗣 Dil", [
        "Dünyada təxminən 7000 dil danışılır.",
        "Papua-Yeni Qvineya dünyada ən çox dilli ölkədir (800-dən çox dil).",
        "Esperanto dili 1887-ci ildə Zamenhof tərəfindən yaradılıb.",
        "Şumer dili ən qədim yazılı dillərdən biridir (e.ə. III minillik).",
        "Azərbaycan dili Türk dillərinin Oğuz qrupuna aiddir.",
        "Azərbaycan latın qrafikası ilə 1929–1939-cu illərdə də yazılıb, 1991-ci ildə ona qayıdış qərarı verildi.",
    ]),
    "cografiya": ("🗺 Coğrafiya", [
        "Rusiyanın 11 saat qurşağı var.",
        "Vatikan dünyanın ən kiçik ölkəsidir — təxminən 0,44 km².",
        "Kanada dünyanın ən uzun sahil xəttinə malikdir.",
        "Dünyada ən çox ada İsveçdədir (təxminən 267 min).",
        "Ölü dənizin sahili okean səviyyəsindən təxminən 430 m aşağıdadır.",
        "Antarktida texniki olaraq dünyanın ən böyük səhrasıdır (qütb səhrası).",
        "Yer səthinin təxminən 71%-i sudur.",
        "Naxçıvan Azərbaycanın ana ərazisindən ayrı yerləşən muxtar respublikadır.",
    ]),
    "texnika": ("💻 Texnika", [
        "İlk kompüter siçanı 1964-cü ildə Duqlas Engelbart tərəfindən taxtadan hazırlanıb.",
        "İlk e-poçtu 1971-ci ildə Rey Tomlinson göndərib və «@» işarəsini ilk o istifadə edib.",
        "Ümumdünya şəbəkəsini (WWW) Tim Berners-Li 1989-da təklif etdi.",
        "1947-ci ildə Harvard Mark II kompüterində tapılan həqiqi güvə «bug» sözünü məşhurlaşdırdı.",
        "İlk SMS 1992-ci ildə «Merry Christmas» mətni ilə göndərildi.",
        "Python dilinin adı ilandan deyil, «Monty Python» komediya qrupundan gəlir.",
        "«Google» adı 10¹⁰⁰ ədədi olan «googol» sözündən yaranıb.",
    ]),
    "rekord": ("🏆 Rekordlar", [
        "Dünyanın ən hündür binası Dubaydakı Burc Xəlifədir — 828 m.",
        "Ən dərin okean nöqtəsi (Çelenceri dərinliyi) təxminən 11 km-dir.",
        "Gepard qısa məsafədə təxminən 100 km/saat sürətə çatır.",
        "Everestin hündürlüyü təxminən 8849 m-dir.",
        "Qrenlandiya dünyanın ən böyük adasıdır (qitə sayılmayan).",
        "Şanxay maqnit qatarı kommersiya qatarları arasında ən sürətlilərdən biridir — təxminən 430 km/saat.",
    ]),
}
ALL_FACTS = [f for _, lst in FACTS.values() for f in lst]


@bcmd("fakt", "Fakt", "Təsadüfi maraqlı fakt (bütün mövzulardan)")
async def c_fakt(c: Ctx):
    await c.edit(f"🤯 {esc(random.choice(ALL_FACTS))}")


# --------------------------------------------------------------------------- #
#  ÜZLƏR / ASCII
# --------------------------------------------------------------------------- #
FACES = {
    "shrug": "¯\\_(ツ)_/¯",
    "tableflip": "(╯°□°）╯︵ ┻━┻",
    "lenny": "( ͡° ͜ʖ ͡°)",
}


def _face_cmd(name: str, text: str):
    @bcmd(name, "Üz", f"{text}", "")
    async def _f(c: Ctx):
        await c.edit(esc(text))
    return _f


for _n, _t in FACES.items():
    _face_cmd(_n, _t)


# --------------------------------------------------------------------------- #
#  ANİMASİYALAR (mesajı redaktə edərək)
# --------------------------------------------------------------------------- #


# --------------------------------------------------------------------------- #
#  MALİYYƏ: valyuta və kripto
# --------------------------------------------------------------------------- #
async def fx_rate(frm: str, to: str) -> float:
    d = await http_json(f"https://open.er-api.com/v6/latest/{frm.upper()}")
    if d.get("result") != "success" or to.upper() not in d["rates"]:
        raise ValueError("valyuta tapılmadı")
    return d["rates"][to.upper()]


@bcmd("kurs", "Maliyyə", "Valyuta çevirmə (məs: .kurs 100 usd azn)", "[məbləğ] <hansı> [nəyə]")
async def c_kurs(c: Ctx):
    m = re.match(r"^(?:(\d+(?:[.,]\d+)?)\s+)?([A-Za-z]{3})(?:\s+(?:to\s+|→\s*)?([A-Za-z]{3}))?$", c.args.strip())
    if not m:
        return await c.edit("❌ Nümunə: <code>.kurs 100 usd azn</code>")
    amt = float((m.group(1) or "1").replace(",", "."))
    frm, to = m.group(2).upper(), (m.group(3) or "AZN").upper()
    try:
        r = await fx_rate(frm, to)
    except Exception:
        return await c.edit("❌ Kurs alına bilmədi (valyuta kodunu yoxla).")
    await c.edit(f"💱 <b>{fmtnum(amt, 2)} {frm}</b> = <b>{amt * r:,.2f} {to}</b>\n1 {frm} = {r:.4f} {to}")


def _cur_cmd(code: str, name: str):
    @bcmd(code.lower(), "Maliyyə", f"{name} → AZN (məbləğ yazsan çevirir)", "[məbləğ]")
    async def _k(c: Ctx):
        ns = nums_in(c.args)
        amt = ns[0] if ns else 1.0
        try:
            r = await fx_rate(code, "AZN")
        except Exception:
            return await c.edit("❌ Kurs alına bilmədi.")
        await c.edit(f"💱 <b>{fmtnum(amt, 2)} {code}</b> = <b>{amt * r:,.2f} AZN</b>\n1 {code} = {r:.4f} AZN")
    return _k


for _cd, _nm in [
    ("USD", "ABŞ dolları"),
    ("EUR", "Avro"),
    ("GBP", "İngilis funtu"),
    ("TRY", "Türk lirəsi"),
    ("RUB", "Rus rublu"),
]:
    _cur_cmd(_cd, _nm)


def _crypto_cmd(sym: str, cg_id: str, name: str):
    @bcmd(sym.lower(), "Maliyyə", f"{name} qiyməti (USD, EUR, 24 saatlıq dəyişmə)", "")
    async def _x(c: Ctx):
        try:
            d = await http_json("https://api.coingecko.com/api/v3/simple/price", ids=cg_id, vs_currencies="usd,eur",
                                include_24hr_change="true")
            v = d[cg_id]
        except Exception:
            return await c.edit("❌ Qiymət alına bilmədi (limit və ya şəbəkə xətası).")
        ch = v.get("usd_24h_change")
        await c.edit(f"🪙 <b>{name} ({sym})</b>\n💵 {v['usd']:,.4g} USD · 💶 {v['eur']:,.4g} EUR"
                     + (f"\n{'📈' if ch >= 0 else '📉'} 24 saat: {ch:+.2f}%" if ch is not None else ""))
    return _x


for _s, _i, _n in [
    ("BTC", "bitcoin", "Bitcoin"),
    ("ETH", "ethereum", "Ethereum"),
]:
    _crypto_cmd(_s, _i, _n)


# --------------------------------------------------------------------------- #
#  ŞƏBƏKƏ və TƏƏCCÜBLÜ (onlayn)
# --------------------------------------------------------------------------- #
@bcmd("ip", "Şəbəkə", "Serverin ictimai IP ünvanı")
async def c_ip(c: Ctx):
    d = await http_json("https://api.ipify.org", format="json")
    await c.edit(f"🌐 Serverin IP: <code>{esc(d['ip'])}</code>")


@bcmd("ipinfo", "Şəbəkə", "IP ünvan haqqında məlumat", "<ip>")
async def c_ipinfo(c: Ctx):
    ip = c.args.strip()
    if not re.fullmatch(r"[0-9a-fA-F:.]{3,45}", ip):
        return await c.edit("❌ Nümunə: <code>.ipinfo 8.8.8.8</code>")
    d = await http_json(f"https://ipwho.is/{ip}")
    if not d.get("success"):
        return await c.edit(f"❌ {esc(d.get('message', 'Tapılmadı'))}")
    conn = d.get("connection") or {}
    tz = (d.get("timezone") or {}).get("id")
    await c.edit(f"🌐 <code>{esc(ip)}</code>\n📍 {esc(d.get('city'))}, {esc(d.get('country'))}\n"
                 f"🏢 {esc(conn.get('org') or conn.get('isp'))}\n🕒 {esc(tz)}")


@bcmd("dns", "Şəbəkə", "Domenin A qeydləri (DNS)", "<domen>")
async def c_dns(c: Ctx):
    dom = c.args.strip().lower()
    if not re.fullmatch(r"[a-z0-9.-]{3,253}", dom):
        return await c.edit("❌ Nümunə: <code>.dns example.com</code>")
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15), headers=HTTP_HEADERS) as s:
        async with s.get("https://cloudflare-dns.com/dns-query", params={"name": dom, "type": "A"},
                         headers={"accept": "application/dns-json"}) as r:
            d = await r.json(content_type=None)
    ans = [a["data"] for a in d.get("Answer", []) if a.get("type") == 1]
    await c.edit(f"🔎 <b>{esc(dom)}</b>\n" + ("\n".join(f"<code>{esc(a)}</code>" for a in ans) if ans else "A qeydi tapılmadı"))


async def _wiki(c: Ctx, lang: str, title: str):
    d = await http_json(f"https://{lang}.wikipedia.org/api/rest_v1/page/summary/{quote(title.replace(' ', '_'))}")
    if d.get("type") == "https://mediawiki.org/wiki/HyperSwitch/errors/not_found" or "extract" not in d:
        return await c.edit("❌ Məqalə tapılmadı.")
    url = d.get("content_urls", {}).get("desktop", {}).get("page", "")
    await c.edit(f"📖 <b>{esc(d['title'])}</b>\n{esc(d['extract'][:1500])}\n\n{esc(url)}")


def _wiki_cmd(name: str, lang: str, lab: str):
    @bcmd(name, "Təəccüb", f"Vikipediya ({lab}) qısa icmal", "<mövzu>")
    async def _w(c: Ctx):
        if not c.args:
            return await c.edit("❌ Mövzu yaz.")
        await _wiki(c, lang, c.args)
    return _w


for _n, _l, _lb in [
    ("wiki", "az", "az"),
    ("wikitr", "tr", "tr"),
    ("wikiru", "ru", "ru"),
]:
    _wiki_cmd(_n, _l, _lb)


async def _tr_az(text: str) -> str:
    d = await http_json("https://translate.googleapis.com/translate_a/single", client="gtx", sl="auto", tl="az", dt="t", q=text)
    return "".join(p[0] for p in d[0] if p and p[0])


@bcmd("bugun", "Təəccüb", "Tarixdə bu gün baş vermiş hadisə (tərcümə ilə)")
async def c_bugun(c: Ctx):
    n = c.ub.now()
    d = await http_json(f"https://en.wikipedia.org/api/rest_v1/feed/onthisday/events/{n.month:02d}/{n.day:02d}")
    ev = random.choice(d["events"])
    txt = f"{ev['year']}: {ev['text']}"
    try:
        txt = await _tr_az(txt)
    except Exception:
        pass
    await c.edit(f"📅 <b>Tarixdə bu gün ({n:%d.%m})</b>\n{esc(txt)}")


async def _send_url(c: Ctx, url: str, caption: str = ""):
    await c.client.send_file(c.e.chat_id, url, caption=caption, parse_mode="html", reply_to=c.e.reply_to_msg_id)
    await c.e.delete()


@bcmd("qr", "Şəbəkə", "Mətndən QR kod şəkli", "<mətn>")
async def c_qr(c: Ctx):
    t = await text_arg(c)
    if not t:
        return await c.edit("❌ Mətn yoxdur.")
    await _send_url(c, "https://api.qrserver.com/v1/create-qr-code/?size=400x400&data=" + quote(t[:900]))


# --------------------------------------------------------------------------- #
#  ELM: elementlər, sabitlər, planetlər
# --------------------------------------------------------------------------- #


# --------------------------------------------------------------------------- #
#  Userbot idarəsi
# --------------------------------------------------------------------------- #
def new_tg_client(api_id: int, api_hash: str, session: str | None = None) -> TelegramClient:
    return TelegramClient(StringSession(session), api_id, api_hash, device_model="PC 64bit",
                          system_version="Windows 10", app_version="4.16.8", lang_code="az", system_lang_code="az")


async def start_userbot(uid: int, api_id: int, api_hash: str, session: str | None = None,
                        client: TelegramClient | None = None, settings: dict | None = None) -> UserBot:
    await stop_userbot(uid)
    if client is None:
        client = new_tg_client(api_id, api_hash, session)
        await client.connect()
        if not await client.is_user_authorized():
            await client.disconnect()
            raise RuntimeError("sessiya etibarsızdır")
    if settings is None:
        row = db.get(uid)
        settings = row["settings"] if row else copy.deepcopy(DEFAULTS)
    ub = UserBot(uid, client, settings, api_id, api_hash)
    await ub.setup()
    RUNNING[uid] = ub
    return ub


async def stop_userbot(uid: int, logout: bool = False):
    ub = RUNNING.pop(uid, None)
    if not ub:
        return
    ub.shutdown()
    try:
        if logout:
            await ub.client.log_out()
        else:
            await ub.client.disconnect()
    except Exception:
        pass


async def restore_sessions():
    sem = asyncio.Semaphore(5)

    async def one(row):
        async with sem:
            try:
                await start_userbot(row["uid"], row["api_id"], row["api_hash"], session=row["session"], settings=row["settings"])
                log.info("userbot başladı: %s", row["uid"])
            except Exception as ex:
                log.warning("userbot açıla bilmədi (%s): %s", row["uid"], ex)

    await asyncio.gather(*(one(r) for r in db.all()))


async def start_web():
    """Render web servisi port dinləməlidir; həm də ping üçün ünvan verir."""
    from aiohttp import web

    async def ok(_):
        return web.Response(text="OK")

    app = web.Application()
    app.router.add_get("/", ok)
    app.router.add_get("/health", ok)
    runner = web.AppRunner(app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", PORT).start()
    log.info("Veb server %s portunda işləyir", PORT)
    return runner


async def keepalive_loop():
    """Öz ictimai ünvanına dövri sorğu göndərir ki, server yatmasın."""
    if not PUBLIC_URL:
        log.info("RENDER_EXTERNAL_URL yoxdur — keepalive söndürülüb (lokal rejim).")
        return
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=10)) as sess:
        while True:
            try:
                async with sess.get(PUBLIC_URL + "/health") as r:
                    await r.read()
            except Exception as ex:
                log.debug("keepalive: %s", ex)
            await asyncio.sleep(KEEPALIVE_SEC)


async def clock_loop():
    while True:
        await asyncio.sleep(60 - (time.time() % 60) + 1)
        for ub in list(RUNNING.values()):
            t = asyncio.create_task(ub.tick())
            ub.tasks.add(t)
            t.add_done_callback(ub.tasks.discard)


# =========================================================================== #
#  BOT (idarəetmə paneli + giriş axını)
# =========================================================================== #
router = Router()
LOGIN: dict[int, dict] = {}


def btn(text: str, data: str) -> InlineKeyboardButton:
    return InlineKeyboardButton(text=text, callback_data=data)


def kb_main(uid: int) -> InlineKeyboardMarkup:
    if uid in RUNNING:
        rows = [[btn("📊 Hesabım", "me"), btn("📜 Əmrlər", "cmds")],
                [btn("🔁 Başqa hesab bağla", "login"), btn("🚪 Çıxış", "logout")]]
    else:
        rows = [[btn("🔐 Hesabı bağla", "login")], [btn("📜 Əmrlər", "cmds")]]
    return InlineKeyboardMarkup(inline_keyboard=rows)


def kb_cats() -> InlineKeyboardMarkup:
    rows, row = [], []
    for i, cat in enumerate(CATS):
        row.append(btn(f"{CAT_ICONS[cat]} {cat}", f"cat:{i}"))
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append([btn("📖 Hamısını göstər", "all")])
    rows.append([btn("⬅️ Geri", "home")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def kb_cat_cmds(i: int) -> InlineKeyboardMarkup:
    rows, row = [], []
    for c in CMDS:
        if c.cat == CATS[i]:
            row.append(btn(c.name, f"c:{c.name}"))
            if len(row) == 3:
                rows.append(row)
                row = []
    if row:
        rows.append(row)
    rows.append([btn("⬅️ Bölmələr", "cmds")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def cmd_detail(c: Cmd, p: str = ".") -> str:
    example = p + c.name + (f" {c.usage}" if c.usage else "")
    al = f"\n🔁 Qısa yazılışı: {', '.join('<code>' + esc(p + a) + '</code>' for a in c.aliases)}" if c.aliases else ""
    return (f"<b>{CAT_ICONS[c.cat]} {esc(p + c.name)}</b>  <i>({c.cat})</i>\n\n"
            f"📖 <b>Nə işə yarayır:</b> {esc(c.desc)}\n\n"
            f"✍️ <b>İstifadə:</b>\n<code>{esc(example)}</code>{al}\n\n"
            f"💡 Bunu hesabında istənilən çatda yaz. Söndürmək: <code>{p}off {c.name}</code>")


def all_commands_chunks(p: str = ".") -> list[str]:
    chunks, cur = [], ""
    for cat in CATS:
        block = help_category(cat, p) + "\n\n"
        if len(cur) + len(block) > 3800:
            chunks.append(cur)
            cur = ""
        cur += block
    if cur:
        chunks.append(cur)
    return chunks


async def send_all_commands(m: Message):
    chunks = all_commands_chunks()
    for i, ch in enumerate(chunks):
        last = i == len(chunks) - 1
        await m.answer(ch + ("👇 Əmrə basıb ətraflı izahına bax:" if last else ""),
                       reply_markup=kb_cats() if last else None)


WELCOME = (
    "👋 <b>Userbot paneli</b>\n\n"
    "Hesabını bağla — sonra istənilən çatda <code>.help</code> yazaraq <b>{n}</b> əmrdən istifadə edə bilərsən "
    "(saat, clone, afk, admin alətləri, qeydlər və s.).\n\n"
    "🔒 Sessiya yalnız bu serverdə saxlanılır. İstənilən vaxt <code>/logout</code> ilə silə bilərsən."
)


async def safe_edit(cb: CallbackQuery, text: str, kb: InlineKeyboardMarkup):
    try:
        await cb.message.edit_text(text, reply_markup=kb)
    except TelegramBadRequest:
        pass


@router.message(CommandStart(), F.chat.type == "private")
async def bot_start(m: Message):
    LOGIN.pop(m.from_user.id, None)
    await m.answer(WELCOME.format(n=len(CMDS)), reply_markup=kb_main(m.from_user.id))


@router.message(Command("help", "emr", "commands", "cmds"), F.chat.type == "private")
async def bot_help(m: Message):
    await send_all_commands(m)


@router.message(Command("cancel"), F.chat.type == "private")
async def bot_cancel(m: Message):
    st = LOGIN.pop(m.from_user.id, None)
    if st and st.get("client"):
        try:
            await st["client"].disconnect()
        except Exception:
            pass
    await m.answer("❎ Giriş ləğv olundu.", reply_markup=kb_main(m.from_user.id))


@router.message(Command("me"), F.chat.type == "private")
async def bot_me(m: Message):
    await m.answer(status_text(m.from_user.id), reply_markup=kb_main(m.from_user.id))


@router.message(Command("logout"), F.chat.type == "private")
async def bot_logout_cmd(m: Message):
    kb = InlineKeyboardMarkup(inline_keyboard=[[btn("✅ Bəli, çıx", "logout_yes"), btn("❌ Xeyr", "home")]])
    await m.answer("Hesabı botdan ayırıb sessiyanı silmək istəyirsən?", reply_markup=kb)


@router.message(Command("users"), F.from_user.id.in_(ADMIN_IDS) if ADMIN_IDS else F.from_user.id == 0)
async def bot_users(m: Message):
    await m.answer(f"👥 Qeydiyyatlı: <b>{len(db.all())}</b>\n🟢 Aktiv: <b>{len(RUNNING)}</b>")


def status_text(uid: int) -> str:
    ub = RUNNING.get(uid)
    if not ub:
        return "ℹ️ Hesab bağlı deyil. «🔐 Hesabı bağla» düyməsini sıx."
    s = ub.s
    on = lambda v: "🟢" if v else "⚪️"
    return (
        f"📊 <b>{esc(fullname(ub.me))}</b>\n"
        f"⏱ İşləyir: {human(time.time() - ub.started)}\n"
        f"⚙️ Prefiks: <code>{esc(s['prefix'])}</code> | Zona: <code>{esc(s['tz'])}</code>\n"
        f"{on(s['saat'])} Ad saatı   {on(s['bsaat'])} Bio saatı\n"
        f"{on(s['afk'])} AFK   {on(s['autoread'])} Avto-oxu   {on(s['cloned'])} Clone\n"
        f"📝 Qeyd: {len(s['notes'])} | 🗒 Tapşırıq: {len(s['todos'])} | ⛔ Söndürülmüş əmr: {len(s['disabled'])}"
    )


@router.callback_query(F.data == "home")
async def cb_home(cb: CallbackQuery):
    await safe_edit(cb, WELCOME.format(n=len(CMDS)), kb_main(cb.from_user.id))
    await cb.answer()


@router.callback_query(F.data == "cmds")
async def cb_cmds(cb: CallbackQuery):
    await safe_edit(cb, help_overview("."), kb_cats())
    await cb.answer()


@router.callback_query(F.data.startswith("cat:"))
async def cb_cat(cb: CallbackQuery):
    i = int(cb.data.split(":")[1])
    txt = help_category(CATS[i], ".")
    if len(txt) > 3700:
        txt = txt[:3700].rsplit("\n", 1)[0] + "\n…"
    await safe_edit(cb, txt + "\n\n👇 Əmrə bas — nə işə yaradığını ətraflı göstərim:", kb_cat_cmds(i))
    await cb.answer()


@router.callback_query(F.data.startswith("c:"))
async def cb_cmd(cb: CallbackQuery):
    c = REGISTRY.get(cb.data[2:])
    if not c:
        return await cb.answer("Əmr tapılmadı", show_alert=True)
    back = InlineKeyboardMarkup(inline_keyboard=[[btn("⬅️ " + c.cat, f"cat:{CATS.index(c.cat)}"), btn("📚 Bölmələr", "cmds")]])
    await safe_edit(cb, cmd_detail(c), back)
    await cb.answer()


@router.callback_query(F.data == "all")
async def cb_all(cb: CallbackQuery):
    await send_all_commands(cb.message)
    await cb.answer()


@router.callback_query(F.data == "me")
async def cb_me(cb: CallbackQuery):
    await safe_edit(cb, status_text(cb.from_user.id), kb_main(cb.from_user.id))
    await cb.answer()


@router.callback_query(F.data == "logout")
async def cb_logout(cb: CallbackQuery):
    kb = InlineKeyboardMarkup(inline_keyboard=[[btn("✅ Bəli, çıx", "logout_yes"), btn("❌ Xeyr", "home")]])
    await safe_edit(cb, "Hesabı botdan ayırıb sessiyanı silmək istəyirsən?", kb)
    await cb.answer()


@router.callback_query(F.data == "logout_yes")
async def cb_logout_yes(cb: CallbackQuery):
    uid = cb.from_user.id
    ub = RUNNING.get(uid)
    if ub:
        await ub.restore_profile()
    await stop_userbot(uid, logout=True)
    db.delete(uid)
    await safe_edit(cb, "✅ Hesab ayrıldı, sessiya silindi.", kb_main(uid))
    await cb.answer()


@router.callback_query(F.data == "login")
async def cb_login(cb: CallbackQuery):
    uid = cb.from_user.id
    old = LOGIN.pop(uid, None)
    if old and old.get("client"):
        try:
            await old["client"].disconnect()
        except Exception:
            pass
    if DEFAULT_API_ID and DEFAULT_API_HASH:
        LOGIN[uid] = {"step": "phone", "api_id": DEFAULT_API_ID, "api_hash": DEFAULT_API_HASH}
        text = "📞 Telefon nömrəni beynəlxalq formatda göndər (məs: <code>+994501234567</code>).\nLəğv etmək: /cancel"
    else:
        LOGIN[uid] = {"step": "api_id"}
        text = ("🔑 <b>my.telegram.org</b> → «API development tools» bölməsindən götürdüyün <b>api_id</b> rəqəmini göndər.\n"
                "Ləğv etmək: /cancel")
    await cb.message.answer(text)
    await cb.answer()


async def _wipe(m: Message):
    try:
        await m.delete()
    except Exception:
        pass


@router.message(F.text, F.chat.type == "private")
async def bot_text(m: Message):
    uid = m.from_user.id
    st = LOGIN.get(uid)
    if not st:
        return await m.answer("Menyudan istifadə et 👇", reply_markup=kb_main(uid))
    text = (m.text or "").strip()
    step = st["step"]

    if step == "api_id":
        if not text.isdigit():
            return await m.answer("❌ api_id yalnız rəqəmlərdən ibarətdir. Yenidən göndər.")
        st["api_id"], st["step"] = int(text), "api_hash"
        return await m.answer("🔑 İndi <b>api_hash</b> göndər (32 simvollu kod).")

    if step == "api_hash":
        if not re.fullmatch(r"[0-9a-fA-F]{32}", text):
            return await m.answer("❌ api_hash 32 simvollu hex koddur. Yenidən göndər.")
        st["api_hash"], st["step"] = text, "phone"
        await _wipe(m)
        return await m.answer("📞 Telefon nömrəni göndər (məs: <code>+994501234567</code>).")

    if step == "phone":
        phone = "+" + re.sub(r"\D", "", text)
        if len(phone) < 8:
            return await m.answer("❌ Nömrə düzgün deyil. Nümunə: <code>+994501234567</code>")
        if st.get("client"):
            try:
                await st["client"].disconnect()
            except Exception:
                pass
        cl = new_tg_client(st["api_id"], st["api_hash"])
        try:
            await cl.connect()
            sent = await cl.send_code_request(phone)
        except errors.ApiIdInvalidError:
            await cl.disconnect()
            st.update(step="api_id", client=None)
            return await m.answer("❌ api_id / api_hash səhvdir. Yenidən <b>api_id</b> göndər.")
        except errors.PhoneNumberInvalidError:
            await cl.disconnect()
            return await m.answer("❌ Telefon nömrəsi yanlışdır.")
        except errors.PhoneNumberBannedError:
            await cl.disconnect()
            return await m.answer("❌ Bu nömrə Telegram tərəfindən bloklanıb.")
        except errors.FloodWaitError as ex:
            await cl.disconnect()
            return await m.answer(f"⏳ Çox cəhd. {ex.seconds} saniyə sonra yenə yoxla.")
        except Exception as ex:
            await cl.disconnect()
            log.exception("send_code")
            return await m.answer(f"❌ Xəta: <code>{esc(ex)}</code>")
        st.update(client=cl, phone=phone, hash=sent.phone_code_hash, step="code")
        return await m.answer(
            "📩 Telegram-dan gələn kodu göndər.\n\n"
            "⚠️ Kodu <b>boşluqla</b> yaz: <code>1 2 3 4 5</code> — əks halda Telegram kodu avtomatik ləğv edə bilər.")

    if step == "code":
        code = re.sub(r"\D", "", text)
        await _wipe(m)
        if not code:
            return await m.answer("❌ Kod göndər (məs: <code>1 2 3 4 5</code>).")
        cl = st["client"]
        try:
            await cl.sign_in(st["phone"], code, phone_code_hash=st["hash"])
        except errors.SessionPasswordNeededError:
            st["step"] = "password"
            return await m.answer("🔐 Hesabda iki mərhələli doğrulama var. <b>Parolu</b> göndər.")
        except errors.PhoneCodeInvalidError:
            return await m.answer("❌ Kod səhvdir. Yenidən göndər.")
        except errors.PhoneCodeExpiredError:
            try:
                sent = await cl.send_code_request(st["phone"])
                st["hash"] = sent.phone_code_hash
            except Exception:
                pass
            return await m.answer("⌛ Kodun vaxtı bitib. Yeni kod göndərildi, onu <b>boşluqla</b> yaz.")
        except errors.FloodWaitError as ex:
            return await m.answer(f"⏳ {ex.seconds} saniyə gözlə.")
        except Exception as ex:
            log.exception("sign_in")
            return await m.answer(f"❌ Xəta: <code>{esc(ex)}</code>")
        return await finish_login(m, st)

    if step == "password":
        await _wipe(m)
        try:
            await st["client"].sign_in(password=text)
        except errors.PasswordHashInvalidError:
            return await m.answer("❌ Parol səhvdir. Yenidən göndər.")
        except errors.FloodWaitError as ex:
            return await m.answer(f"⏳ {ex.seconds} saniyə gözlə.")
        except Exception as ex:
            log.exception("password")
            return await m.answer(f"❌ Xəta: <code>{esc(ex)}</code>")
        return await finish_login(m, st)


async def finish_login(m: Message, st: dict):
    uid = m.from_user.id
    cl: TelegramClient = st["client"]
    session = cl.session.save()
    row = db.get(uid)
    settings = row["settings"] if row else copy.deepcopy(DEFAULTS)
    db.save(uid, st["api_id"], st["api_hash"], session, settings)
    LOGIN.pop(uid, None)
    ub = await start_userbot(uid, st["api_id"], st["api_hash"], client=cl, settings=settings)
    await m.answer(
        f"✅ <b>{esc(fullname(ub.me))}</b> hesabı bağlandı!\n\n"
        "İndi istənilən çatda (məs. «Saxlanmışlar») yaz:\n"
        "<code>.ping</code> — yoxla\n<code>.help</code> — əmrlər\n<code>.saat</code> — adın qabağına saat",
        reply_markup=kb_main(uid))


# --------------------------------------------------------------------------- #
async def main():
    if not BOT_TOKEN:
        sys.exit("BOT_TOKEN təyin olunmayıb (.env faylına yaz).")
    bot = Bot(token=BOT_TOKEN, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
    dp = Dispatcher()
    dp.include_router(router)
    await restore_sessions()
    try:
        await bot.set_my_commands([
            BotCommand(command="start", description="Əsas menyu"),
            BotCommand(command="emr", description="Bütün əmrlər və nə işə yaradıqları"),
            BotCommand(command="me", description="Hesabımın vəziyyəti"),
            BotCommand(command="logout", description="Hesabdan çıx"),
            BotCommand(command="cancel", description="Girişi ləğv et"),
        ])
    except Exception as ex:
        log.warning("bot menyusu qurulmadı: %s", ex)
    clock_task = asyncio.create_task(clock_loop())
    web_runner = await start_web()
    keepalive_task = asyncio.create_task(keepalive_loop())
    log.info("Hazırdır. %d əmr yükləndi, %d userbot aktivdir.", len(CMDS), len(RUNNING))
    try:
        await dp.start_polling(bot)
    finally:
        clock_task.cancel()
        keepalive_task.cancel()
        await web_runner.cleanup()
        for uid in list(RUNNING):
            await stop_userbot(uid)
        await bot.session.close()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except (KeyboardInterrupt, SystemExit):
        pass
