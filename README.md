from __future__ import annotations

import asyncio
import itertools
import os
import random
import re
import sqlite3
import time
from collections import Counter
from datetime import datetime, timedelta, timezone
from decimal import Decimal
from urllib.parse import quote

from aiogram import BaseMiddleware, Bot, Dispatcher, F, Router
from aiogram.exceptions import TelegramAPIError
from aiogram.filters import Command, CommandObject, CommandStart
from aiogram.types import (
    CallbackQuery,
    FSInputFile,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    KeyboardButton,
    Message,
    ReplyKeyboardMarkup,
)

# ====================== НАСТРОЙКИ (меняй тут) ======================
# Все цены, доходы и награды ниже записаны «в базовых деньгах».
# Реальные суммы в игре = базовые x SCALE. Поменяй SCALE, и вся экономика изменится.
SCALE = 100
TOKEN = os.getenv("BOT_TOKEN", "ВСТАВЬ_СЮДА_ТОКЕН")  # токен от @BotFather
CITIES = ["Moscow City", "Tokyo", "Taiwan"]  # 3 карты
START_CITY = "Moscow City"  # где игрок появляется в начале
CASINO_CITY = "Moscow City"  # казино работает только тут
DAILY_BONUS = 1000  # ежедневный бонус, $
BETS = [100, 500, 1000]  # ставки в казино
WIN_CHANCE = 0.45  # шанс выигрыша в казино (выигрыш = ставка x2)
VCOIN_RATE = 20_000  # 1 V-coin = $20.000 (обмен в разделе «донат»)
# Рефка: награда за каждого нового игрока по ссылке (суммы тут АБСОЛЮТНЫЕ, SCALE на них не действует)
REF_BONUS_MONEY = 50_000  # пригласившему, $
REF_BONUS_VCOIN = 2  # пригласившему, V-coin
REF_NEW_PLAYER_MONEY = 0  # новичку, $ (0 = ничего)
DB_FILE = "game.db"
IMAGES_DIR = "images"  # сюда кладём картинки (см. ниже)
WELCOME_IMAGE = "welcome.jpg"  # запасная картинка

# Работы: кнопка -> (мин. оплата, макс. оплата, пауза в секундах)
# "блок" (драки) и "бизнес" устроены отдельно, см. ниже
JOBS = {
    "федерал": (500, 1500, 300),
    "таксист": (100, 300, 60),
}

# ---- Драки ("блок") ----
START_HP = 1000
BASE_ATTACK = 50  # урон кулаками, если в руке ничего нет
BLOCK_REWARD = (300, 900)  # награда за победу
OPPONENT_NAMES = ["Серёга-Нож", "Боксёр Миша", "Дядя Толя", "Гопник Вася", "Кибер-Лёха"]
QUEUE_SECONDS = 60  # сколько ищем живого соперника, потом выходит бот
ROUND_SECONDS = 60  # сколько секунд даётся на ход
AFK_LIMIT = 2  # сколько раз подряд можно не сходить, потом поражение
WATCH_INTERVAL = 2  # как часто проверяем таймеры (сек)

# ---- Вещи: id -> (название, раздел, слот, сила) ----
# для оружия сила = атака, для одежды сила = защита (макс. 999)
ITEMS = {
    "bat": ("бита", "weapon", "hand", 120),
    "knife": ("нож", "weapon", "hand", 220),
    "nunchaku": ("нунчаки", "weapon", "hand", 330),
    "machete": ("мачете", "weapon", "hand", 380),
    "pistol": ("пистолет", "weapon", "hand", 450),
    "katana": ("катана", "weapon", "hand", 600),
    "cap": ("кепка", "cloth", "head", 80),
    "helmet": ("каска", "cloth", "head", 250),
    "kabuto": ("шлем кабуто", "cloth", "head", 350),
    "glasses": ("очки", "cloth", "face", 100),
    "balaclava": ("балаклава", "cloth", "face", 160),
    "mask": ("маска", "cloth", "face", 220),
    "hoodie": ("худи", "cloth", "body", 120),
    "jacket": ("кожаная куртка", "cloth", "body", 200),
    "vest": ("бронежилет", "cloth", "body", 500),
    "armor": ("доспех", "cloth", "body", 650),
    "sneakers": ("кроссовки", "cloth", "legs", 100),
    "boots": ("ботинки", "cloth", "legs", 180),
    "combat": ("берцы", "cloth", "legs", 260),
}

# ---- Магазины: у каждого города свои товары и цены: (id вещи, цена) ----
SHOPS = {
    "Moscow City": {
        "cloth": [("cap", 800), ("helmet", 6000), ("glasses", 1000), ("mask", 5000),
                  ("jacket", 4000), ("vest", 20000), ("sneakers", 1500), ("combat", 7000)],
        "weapon": [("bat", 1200), ("knife", 2500), ("pistol", 15000)],
    },
    "Tokyo": {
        "cloth": [("cap", 1000), ("kabuto", 9000), ("glasses", 1200), ("balaclava", 3000),
                  ("hoodie", 1800), ("armor", 30000), ("sneakers", 2000), ("boots", 3500)],
        "weapon": [("knife", 2000), ("nunchaku", 4000), ("katana", 18000)],
    },
    "Taiwan": {
        "cloth": [("cap", 500), ("helmet", 4500), ("glasses", 700), ("mask", 3500),
                  ("hoodie", 1100), ("jacket", 3200), ("sneakers", 900), ("boots", 2500)],
        "weapon": [("bat", 900), ("knife", 2200), ("machete", 6000)],
    },
}
CATS = {"cloth": "👕 одежда", "weapon": "🔫 оружие"}

# ---- Дома: в магазине каждого города по 6 домов ----
# Купить можно только ОДИН дом. Он становится фоном персонажа.
# Картинка дома: images/home_<ключ>.jpg  (ключи: msk1..msk6, tyo1..tyo6, twn1..twn6)
HOME_NAMES = {
    "Moscow City": ["комната в общаге", "студия", "квартира в высотке",
                    "двухуровневая квартира", "пентхаус на 80 этаже", "особняк на Рублёвке"],
    "Tokyo": ["капсула", "квартирка в Синдзюку", "квартира в Сибуе",
              "дом с садом", "пентхаус в Роппонги", "особняк в Адзабу"],
    "Taiwan": ["комната в Тайбэе", "студия у рынка", "квартира на Синьи",
               "дом у моря", "вилла в горах", "пентхаус в Тайбэй 101"],
}
HOME_BASE_PRICES = [10000, 25000, 60000, 150000, 400000, 1000000]  # цены 6 домов
HOME_CITY_MULT = {"Moscow City": 1.0, "Tokyo": 1.3, "Taiwan": 0.8}  # во сколько раз дороже/дешевле в городе
HOME_SELL_RATE = 0.6  # за сколько от цены можно продать дом обратно (60%)

# ---- Банды (суммы тут АБСОЛЮТНЫЕ, SCALE на них не действует) ----
GANG_CREATE_COST = 250_000_000  # создание банды: $250 млн
GANG_MAX_MEMBERS = 25  # сколько человек в банде
GANG_ATTACK_BONUS = {1: 5, 2: 10, 3: 15, 4: 20, 5: 25}  # уровень -> % к атаке в боях
GANG_UPGRADE_COST = {2: 25_000_000, 3: 50_000_000, 4: 100_000_000, 5: 200_000_000}  # улучшение банды, из кассы
WAR_COOLDOWN = 3600  # как часто банда может нападать (сек)
WAR_SHIELD = 3600  # сколько банда под защитой после нападения на неё (сек)
WAR_LOOT_RATE = 0.10  # какую часть кассы проигравшего забирает победитель

# ---- Помощь ----
SUPPORT_CONTACT = ""  # например "@твой_ник": тогда в помощи появится кнопка «написать админу»

# ---- Торговля (обмен между игроками, без комиссии) ----
TRADE_REQUEST_SECONDS = 120  # сколько ждём ответа на предложение обмена
TRADE_IDLE_SECONDS = 300  # сколько обмен может стоять без действий

# ---- Бизнес ----
# ключ -> (название, город где продаётся, цена). Картинка: images/business_<ключ>.jpg
BUSINESSES = {
    "casino": ("казино The Four Dragons", "Moscow City", 50000),
    "ramen": ("рамен-бар Sakura", "Tokyo", 50000),
    "tea": ("чайный дом Dragon Tea", "Taiwan", 50000),
}
# уровень -> (доход $/мин, расход сырья/мин, вместимость склада)
BIZ_LEVELS = {
    1: (200, 20, 1000),
    2: (500, 50, 3000),
    3: (1200, 120, 8000),
    4: (3000, 300, 25000),
}
BIZ_MAX_LEVEL = 4
BIZ_UPGRADE_COST = {2: 30000, 3: 120000, 4: 400000}  # цена перехода на уровень
NET_RATE = 0.5  # чистый доход = доход * NET_RATE
RAW_PRICE = 1  # цена единицы сырья, $
DELIVERY_MINUTES = 5  # сколько едет сырьё
# ====================================================================

# ---- применяем масштаб (V-coin и RAW_PRICE не трогаем) ----
DAILY_BONUS *= SCALE
BETS = [b * SCALE for b in BETS]
JOBS = {k: (lo * SCALE, hi * SCALE, pause) for k, (lo, hi, pause) in JOBS.items()}
BLOCK_REWARD = (BLOCK_REWARD[0] * SCALE, BLOCK_REWARD[1] * SCALE)
SHOPS = {
    city: {cat: [(item, price * SCALE) for item, price in items] for cat, items in cats.items()}
    for city, cats in SHOPS.items()
}
BUSINESSES = {k: (name, city, price * SCALE) for k, (name, city, price) in BUSINESSES.items()}
BIZ_LEVELS = {
    lvl: (income * SCALE, use * SCALE, cap * SCALE) for lvl, (income, use, cap) in BIZ_LEVELS.items()
}
BIZ_UPGRADE_COST = {lvl: cost * SCALE for lvl, cost in BIZ_UPGRADE_COST.items()}

HOME_PREFIX = {"Moscow City": "msk", "Tokyo": "tyo", "Taiwan": "twn"}
HOMES = {}  # ключ -> (название, город, цена, файл картинки)
HOMES_BY_CITY = {c: [] for c in CITIES}
for _city, _names in HOME_NAMES.items():
    for _i, _name in enumerate(_names):
        _key = f"{HOME_PREFIX[_city]}{_i + 1}"
        _price = int(HOME_BASE_PRICES[_i] * HOME_CITY_MULT[_city] * SCALE)
        HOMES[_key] = (_name, _city, _price, f"home_{_key}.jpg")
        HOMES_BY_CITY[_city].append(_key)

router = Router()

db = sqlite3.connect(DB_FILE)
db.executescript(
    """
    CREATE TABLE IF NOT EXISTS users (
        user_id INTEGER PRIMARY KEY,
        name TEXT,
        city TEXT,
        balance INTEGER DEFAULT 0,
        last_daily TEXT,
        home TEXT,
        vcoin INTEGER DEFAULT 0,
        wins INTEGER DEFAULT 0,
        username TEXT,
        name_custom INTEGER DEFAULT 0,
        notify INTEGER DEFAULT 1
    );
    CREATE TABLE IF NOT EXISTS referrals (
        invited_id INTEGER PRIMARY KEY,
        inviter_id INTEGER,
        money INTEGER,
        vcoin INTEGER,
        ts INTEGER
    );
    CREATE TABLE IF NOT EXISTS gangs (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        name TEXT,
        name_key TEXT UNIQUE,
        owner_id INTEGER,
        bank INTEGER DEFAULT 0,
        level INTEGER DEFAULT 1,
        war_wins INTEGER DEFAULT 0,
        last_war INTEGER DEFAULT 0,
        shield_until INTEGER DEFAULT 0,
        created_ts INTEGER
    );
    CREATE TABLE IF NOT EXISTS gang_members (
        user_id INTEGER PRIMARY KEY,
        gang_id INTEGER,
        role TEXT,
        joined_ts INTEGER
    );
    CREATE TABLE IF NOT EXISTS items (
        user_id INTEGER,
        item_id TEXT,
        qty INTEGER DEFAULT 0,
        PRIMARY KEY (user_id, item_id)
    );
    CREATE TABLE IF NOT EXISTS equipment (
        user_id INTEGER,
        slot TEXT,
        item_id TEXT,
        PRIMARY KEY (user_id, slot)
    );
    CREATE TABLE IF NOT EXISTS cooldowns (
        user_id INTEGER,
        job TEXT,
        ts INTEGER,
        PRIMARY KEY (user_id, job)
    );
    CREATE TABLE IF NOT EXISTS business (
        user_id INTEGER PRIMARY KEY,
        key TEXT,
        level INTEGER,
        balance REAL,
        raw REAL,
        incoming REAL,
        arrival REAL,
        last_tick REAL
    );
    """
)
try:  # если база осталась от первой версии бота
    db.execute("ALTER TABLE users ADD COLUMN home TEXT")
except sqlite3.OperationalError:
    pass
try:
    db.execute("ALTER TABLE users ADD COLUMN vcoin INTEGER DEFAULT 0")
except sqlite3.OperationalError:
    pass
try:
    db.execute("ALTER TABLE users ADD COLUMN wins INTEGER DEFAULT 0")
except sqlite3.OperationalError:
    pass
try:
    db.execute("ALTER TABLE users ADD COLUMN username TEXT")
except sqlite3.OperationalError:
    pass
try:
    db.execute("ALTER TABLE users ADD COLUMN name_custom INTEGER DEFAULT 0")
except sqlite3.OperationalError:
    pass
try:
    db.execute("ALTER TABLE users ADD COLUMN notify INTEGER DEFAULT 1")
except sqlite3.OperationalError:
    pass
db.commit()

FIGHTS: dict = {}  # id боя -> бой (живут в памяти)
USER_FIGHT: dict = {}  # id игрока -> id боя
QUEUE: dict = {}  # id игрока -> данные поиска соперника
FIGHT_SEQ = itertools.count(1)
USERNAMES: dict = {}  # id игрока -> его @username (маленькими буквами)
BG_TASKS: set = set()  # чтобы фоновые задачи не пропадали
CONTEXT: dict = {}  # где сейчас игрок: "business" или None


# ---------- вспомогательное ----------
def m(x) -> str:
    """1234567 -> 1.234.567"""
    return f"{int(x):,}".replace(",", ".")


def today() -> str:
    return datetime.now(timezone(timedelta(hours=3))).date().isoformat()  # МСК


class UsernameMiddleware(BaseMiddleware):
    """Запоминает @username игроков, чтобы их можно было найти для обмена."""

    async def __call__(self, handler, event, data):
        user = getattr(event, "from_user", None)
        if user is not None:
            USERNAMES[user.id] = user.username.lower() if user.username else None
        return await handler(event, data)


router.message.outer_middleware(UsernameMiddleware())
router.callback_query.outer_middleware(UsernameMiddleware())


def get_user(user_id: int, name: str) -> dict:
    row = db.execute(
        "SELECT city, balance, last_daily, home, vcoin, name_custom, name FROM users WHERE user_id=?",
        (user_id,),
    ).fetchone()
    if row is None:
        db.execute(
            "INSERT INTO users (user_id, name, city, balance, home, username) VALUES (?,?,?,0,NULL,?)",
            (user_id, name, START_CITY, USERNAMES.get(user_id)),
        )
        db.commit()
        return {"name": name, "city": START_CITY, "balance": 0, "last_daily": None, "home": None, "vcoin": 0}
    if row[5]:  # игрок сам выбрал имя, имя из Telegram не подставляем
        name = row[6]
        db.execute(
            "UPDATE users SET username=COALESCE(?, username) WHERE user_id=?",
            (USERNAMES.get(user_id), user_id),
        )
    else:
        db.execute(
            "UPDATE users SET name=?, username=COALESCE(?, username) WHERE user_id=?",
            (name, USERNAMES.get(user_id), user_id),
        )
    db.commit()
    home = row[3] if row[3] in HOMES else None
    return {"name": name, "city": row[0], "balance": row[1], "last_daily": row[2], "home": home, "vcoin": row[4] or 0}


def set_field(user_id: int, field: str, value) -> None:
    assert field in ("city", "balance", "last_daily", "home", "vcoin")
    db.execute(f"UPDATE users SET {field}=? WHERE user_id=?", (value, user_id))
    db.commit()


def add_item(user_id: int, item_id: str) -> None:
    db.execute(
        "INSERT INTO items (user_id, item_id, qty) VALUES (?,?,1) "
        "ON CONFLICT(user_id, item_id) DO UPDATE SET qty = qty + 1",
        (user_id, item_id),
    )
    db.commit()


def get_items(user_id: int) -> dict:
    rows = db.execute("SELECT item_id, qty FROM items WHERE user_id=? AND qty>0", (user_id,)).fetchall()
    return {r[0]: r[1] for r in rows if r[0] in ITEMS}


def get_equipment(user_id: int) -> dict:
    rows = db.execute("SELECT slot, item_id FROM equipment WHERE user_id=?", (user_id,)).fetchall()
    return {r[0]: r[1] for r in rows if r[1] in ITEMS}


# ---------- характеристики ----------
SLOTS = {
    "left": "🫲 левая рука",
    "right": "🫱 правая рука",
    "head": "⛑ верх головы",
    "face": "👓 лицо",
    "body": "🦺 тело",
    "legs": "👟 ноги",
}
PARTS = {"head": "верх головы", "face": "лицо", "body": "тело", "legs": "ноги"}
PARTS_SHORT = {"head": "голова", "face": "лицо", "body": "тело", "legs": "ноги"}


def gang_bonus_percent(user_id: int) -> int:
    row = db.execute(
        "SELECT g.level FROM gang_members m JOIN gangs g ON g.id = m.gang_id WHERE m.user_id=?",
        (user_id,),
    ).fetchone()
    return GANG_ATTACK_BONUS.get(row[0], 0) if row else 0


def get_stats(user_id: int):
    eq = get_equipment(user_id)
    bonus = gang_bonus_percent(user_id)  # бонус банды к атаке
    attack = {}
    for hand in ("left", "right"):
        item = eq.get(hand)
        base = ITEMS[item][3] if item else BASE_ATTACK
        attack[hand] = int(base * (100 + bonus) / 100)
    defense = {}
    for part in PARTS:
        item = eq.get(part)
        defense[part] = ITEMS[item][3] if item else 0
    return attack, defense


# ---------- клавиатуры ----------
def btn(text: str) -> KeyboardButton:
    return KeyboardButton(text=text)


def ib(text: str, data: str) -> InlineKeyboardButton:
    return InlineKeyboardButton(text=text, callback_data=data)


MAIN_KB = ReplyKeyboardMarkup(
    keyboard=[
        [btn("работа"), btn("казино"), btn("магазин")],
        [btn("дом"), btn("рефка"), btn("донат*"), btn("карта")],
        [btn("🔄"), btn("топ"), btn("помощь"), btn("⚙️")],
    ],
    resize_keyboard=True,
)

WORK_KB = ReplyKeyboardMarkup(
    keyboard=[
        [btn("федерал"), btn("таксист")],
        [btn("блок"), btn("бизнес")],
        [btn("банда"), btn("назад")],
    ],
    resize_keyboard=True,
)

BIZ_KB = ReplyKeyboardMarkup(
    keyboard=[
        [btn("снять деньги"), btn("склад")],
        [btn("🔄"), btn("выход"), btn("управление")],
    ],
    resize_keyboard=True,
)

MENU_ROW = [ib("в главное меню", "menu")]
MENU_KB = InlineKeyboardMarkup(inline_keyboard=[MENU_ROW])


def map_kb(current: str) -> InlineKeyboardMarkup:
    rows = []
    for city in CITIES:
        label = f"📍 {city}" if city == current else city
        rows.append([ib(label, f"go:{city}")])
    rows.append(MENU_ROW)
    return InlineKeyboardMarkup(inline_keyboard=rows)


def casino_kb() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[ib(f"${m(b)}", f"bet:{b}") for b in BETS], MENU_ROW])


SHOP_KB = InlineKeyboardMarkup(
    inline_keyboard=[[ib(CATS["cloth"], "shop:cloth"), ib(CATS["weapon"], "shop:weapon")], MENU_ROW]
)

def item_label(item_id: str, price: int | None = None) -> str:
    name, cat, slot, stat = ITEMS[item_id]
    if cat == "weapon":
        text = f"{name} · атака {stat}"
    else:
        text = f"{name} · {PARTS_SHORT[slot]} · защита {stat}"
    if price is not None:
        text += f" — ${m(price)}"
    return text


def items_kb(city: str, cat: str) -> InlineKeyboardMarkup:
    rows = [
        [ib(item_label(item_id, price), f"buy:{cat}:{i}")]
        for i, (item_id, price) in enumerate(SHOPS[city][cat])
    ]
    rows.append([ib("назад", "shopmenu")])
    rows.append(MENU_ROW)
    return InlineKeyboardMarkup(inline_keyboard=rows)


# ---------- главное меню ----------
def find_image(*names):
    for name in names:
        if not name:
            continue
        for path in (os.path.join(IMAGES_DIR, name), name):
            if os.path.exists(path):
                return path
    return None


async def answer_with_image(message: Message, text: str, image, kb) -> None:
    if image:
        await message.answer_photo(FSInputFile(image), caption=text, reply_markup=kb)
    else:
        await message.answer(text, reply_markup=kb)


async def send_main(message: Message, user: dict, uid: int | None = None) -> None:
    CONTEXT[uid if uid is not None else message.chat.id] = None
    text = (
        f'и снова привет, {user["name"]}!\n'
        f'сейчас ты находишься в городе "{user["city"].upper()}". '
        f'на счету у тя ${m(user["balance"])}.'
    )
    image = find_image(HOMES[user["home"]][3] if user["home"] else None, WELCOME_IMAGE)
    await answer_with_image(message, text, image, MAIN_KB)


@router.message(CommandStart(deep_link=True))
async def start_with_link(message: Message, command: CommandObject, bot: Bot):
    """/start ref123 — пришёл по ссылке друга."""
    uid = message.from_user.id
    name = message.from_user.first_name
    args = command.args or ""
    is_new = not user_exists(uid)
    user = get_user(uid, name)
    name = user["name"]
    inviter = int(args[3:]) if args.startswith("ref") and args[3:].isdigit() else None
    if is_new and inviter and inviter != uid and user_exists(inviter):
        cur = db.execute(
            "INSERT OR IGNORE INTO referrals (invited_id, inviter_id, money, vcoin, ts) VALUES (?,?,?,?,?)",
            (uid, inviter, REF_BONUS_MONEY, REF_BONUS_VCOIN, int(time.time())),
        )
        if cur.rowcount:
            db.execute(
                "UPDATE users SET balance = balance + ?, vcoin = vcoin + ? WHERE user_id=?",
                (REF_BONUS_MONEY, REF_BONUS_VCOIN, inviter),
            )
            db.commit()
            if REF_NEW_PLAYER_MONEY:
                user["balance"] += REF_NEW_PLAYER_MONEY
                set_field(uid, "balance", user["balance"])
                await message.answer(
                    f"🎁 ты пришёл по ссылке друга и получил ${m(REF_NEW_PLAYER_MONEY)}!"
                )
            await notify(
                bot,
                [inviter],
                f"🎉 по твоей ссылке пришёл {name}!\n"
                f"ты получил ${m(REF_BONUS_MONEY)} и {REF_BONUS_VCOIN} V-coin.",
            )
    await send_main(message, user, uid)


@router.message(CommandStart())
@router.message(Command("menu"))
@router.message(F.text == "назад")
@router.message(F.text == "выход")
async def cmd_menu(message: Message):
    user = get_user(message.from_user.id, message.from_user.first_name)
    await send_main(message, user, message.from_user.id)


@router.message(F.text == "🔄")
async def refresh(message: Message):
    user = get_user(message.from_user.id, message.from_user.first_name)
    if CONTEXT.get(message.from_user.id) == "business" and get_biz(message.from_user.id):
        await send_business(message, user, message.from_user.id)
    else:
        await send_main(message, user, message.from_user.id)


@router.callback_query(F.data == "menu")
async def cb_menu(call: CallbackQuery):
    user = get_user(call.from_user.id, call.from_user.first_name)
    await call.answer()
    await send_main(call.message, user, call.from_user.id)


# ---------- карта ----------
@router.message(F.text == "карта")
async def open_map(message: Message):
    user = get_user(message.from_user.id, message.from_user.first_name)
    await message.answer(
        f'ты сейчас в городе "{user["city"].upper()}". куда летим?',
        reply_markup=map_kb(user["city"]),
    )


@router.callback_query(F.data.startswith("go:"))
async def go_city(call: CallbackQuery):
    city = call.data.split(":", 1)[1]
    user = get_user(call.from_user.id, call.from_user.first_name)
    if city not in CITIES:
        await call.answer("такого города нет", show_alert=True)
        return
    if city == user["city"]:
        await call.answer("ты уже тут")
        return
    set_field(call.from_user.id, "city", city)
    user["city"] = city
    await call.answer()
    await call.message.edit_text(f'ты прилетел в город "{city.upper()}" ✈️')
    await send_main(call.message, user, call.from_user.id)


# ---------- работа ----------
@router.message(F.text == "работа")
async def open_work(message: Message):
    await message.answer("выбери, где подработать:", reply_markup=WORK_KB)


@router.message(F.text.in_(set(JOBS)))
async def do_job(message: Message):
    user = get_user(message.from_user.id, message.from_user.first_name)
    job = message.text
    low, high, pause = JOBS[job]
    now = int(time.time())
    row = db.execute(
        "SELECT ts FROM cooldowns WHERE user_id=? AND job=?", (message.from_user.id, job)
    ).fetchone()
    if row and now - row[0] < pause:
        left = pause - (now - row[0])
        await message.answer(f"рано ещё. «{job}» снова через {left // 60} мин {left % 60} сек")
        return
    pay = random.randint(low, high)
    balance = user["balance"] + pay
    set_field(message.from_user.id, "balance", balance)
    db.execute(
        "INSERT INTO cooldowns (user_id, job, ts) VALUES (?,?,?) "
        "ON CONFLICT(user_id, job) DO UPDATE SET ts=excluded.ts",
        (message.from_user.id, job, now),
    )
    db.commit()
    await message.answer(f"💼 {job}: ты заработал ${m(pay)}.\nна счету ${m(balance)}.")


# ---------- магазин ----------
def shop_header(user: dict) -> str:
    return f'🛒 магазин города "{user["city"].upper()}"\nна счету ${m(user["balance"])}.'


@router.message(F.text == "магазин")
async def open_shop(message: Message):
    user = get_user(message.from_user.id, message.from_user.first_name)
    await message.answer(shop_header(user) + "\nчто смотрим?", reply_markup=SHOP_KB)


@router.callback_query(F.data == "shopmenu")
async def shop_root(call: CallbackQuery):
    user = get_user(call.from_user.id, call.from_user.first_name)
    await call.answer()
    await call.message.edit_text(shop_header(user) + "\nчто смотрим?", reply_markup=SHOP_KB)


@router.callback_query(F.data.startswith("shop:"))
async def shop_category(call: CallbackQuery):
    cat = call.data.split(":", 1)[1]
    user = get_user(call.from_user.id, call.from_user.first_name)
    if cat not in CATS or cat not in SHOPS[user["city"]]:
        await call.answer()
        return
    await call.answer()
    await call.message.edit_text(
        f'{CATS[cat]} — "{user["city"].upper()}"\nна счету ${m(user["balance"])}.',
        reply_markup=items_kb(user["city"], cat),
    )


@router.callback_query(F.data.startswith("buy:"))
async def buy_item(call: CallbackQuery):
    parts = call.data.split(":")
    if len(parts) != 3 or not parts[2].isdigit():
        await call.answer()
        return
    cat, idx = parts[1], int(parts[2])
    user = get_user(call.from_user.id, call.from_user.first_name)
    items = SHOPS[user["city"]].get(cat)  # покупаем только в том городе, где стоишь
    if items is None or idx >= len(items):
        await call.answer()
        return
    item_id, price = items[idx]
    if user["balance"] < price:
        await call.answer("не хватает денег", show_alert=True)
        return
    balance = user["balance"] - price
    set_field(call.from_user.id, "balance", balance)
    add_item(call.from_user.id, item_id)
    await call.answer(f"куплено: {ITEMS[item_id][0]}")
    await call.message.edit_text(
        f'{CATS[cat]} — "{user["city"].upper()}"\nна счету ${m(balance)}.',
        reply_markup=items_kb(user["city"], cat),
    )


# ---------- дом ----------
def home_text(user: dict) -> str:
    if user["home"]:
        name, city, _, _ = HOMES[user["home"]]
        return f"🏠 твой дом: {name} ({city})"
    return "🏠 у тебя пока нет дома. купи его, и он станет фоном твоего персонажа."


def home_kb(user: dict) -> InlineKeyboardMarkup:
    rows = [
        [ib("📦 хранилище", "storage"), ib("🎽 экипировка", "equip")],
        [ib("🤝 торговля", "trade:start")],
    ]
    if user["home"]:
        rows.append([ib("💸 продать дом", "homesell")])
    else:
        rows.append([ib("🏠 купить дом", "homes")])
    rows.append(MENU_ROW)
    return InlineKeyboardMarkup(inline_keyboard=rows)


@router.message(F.text == "дом")
async def open_home(message: Message):
    user = get_user(message.from_user.id, message.from_user.first_name)
    await message.answer(home_text(user), reply_markup=home_kb(user))


@router.callback_query(F.data == "homemenu")
async def home_root(call: CallbackQuery):
    user = get_user(call.from_user.id, call.from_user.first_name)
    await call.answer()
    await call.message.edit_text(home_text(user), reply_markup=home_kb(user))


@router.callback_query(F.data == "storage")
async def open_storage(call: CallbackQuery):
    items = get_items(call.from_user.id)
    if not items:
        text = "📦 хранилище пусто. загляни в магазин."
    else:
        lines = ["📦 хранилище"]
        for cat, label in CATS.items():
            group = [
                f"• {item_label(i)} ×{q}" for i, q in items.items() if ITEMS[i][1] == cat
            ]
            if group:
                lines.append(f"\n{label}:")
                lines.extend(group)
        text = "\n".join(lines)
    await call.answer()
    await call.message.edit_text(
        text, reply_markup=InlineKeyboardMarkup(inline_keyboard=[[ib("назад", "homemenu")], MENU_ROW])
    )


@router.callback_query(F.data == "homes")
async def open_homes(call: CallbackQuery):
    user = get_user(call.from_user.id, call.from_user.first_name)
    back = [ib("назад", "homemenu")]
    await call.answer()
    if user["home"]:
        name = HOMES[user["home"]][0]
        await call.message.edit_text(
            f"у тебя уже есть дом: {name}. чтобы купить другой, сначала продай этот.",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[back, MENU_ROW]),
        )
        return
    rows = []
    for key in HOMES_BY_CITY[user["city"]]:
        name, _, price, _ = HOMES[key]
        rows.append([ib(f"{name} — ${m(price)}", f"home:{key}")])
    rows += [back, MENU_ROW]
    await call.message.edit_text(
        f'🏠 дома в городе "{user["city"].upper()}"\n'
        f'на счету ${m(user["balance"])}.\n'
        "дом можно иметь только один, он станет фоном персонажа.",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=rows),
    )


@router.callback_query(F.data.startswith("home:"))
async def pick_home(call: CallbackQuery):
    key = call.data.split(":", 1)[1]
    if key not in HOMES:
        await call.answer()
        return
    user = get_user(call.from_user.id, call.from_user.first_name)
    if user["home"]:
        await call.answer("у тебя уже есть дом. чтобы купить другой, сначала продай этот", show_alert=True)
        return
    name, city, price, _ = HOMES[key]
    if city != user["city"]:
        await call.answer(f'этот дом продаётся в городе "{city}"', show_alert=True)
        return
    if user["balance"] < price:
        await call.answer(f"не хватает денег, нужно ${m(price)}", show_alert=True)
        return
    user["balance"] -= price
    set_field(call.from_user.id, "balance", user["balance"])
    set_field(call.from_user.id, "home", key)
    user["home"] = key
    await call.answer()
    await call.message.edit_text(f"🏠 ты купил дом: {name}")
    await send_main(call.message, user, call.from_user.id)


@router.callback_query(F.data == "homesell")
async def sell_home_ask(call: CallbackQuery):
    user = get_user(call.from_user.id, call.from_user.first_name)
    await call.answer()
    if not user["home"]:
        await call.message.edit_text("у тебя нет дома.", reply_markup=home_kb(user))
        return
    name, _, price, _ = HOMES[user["home"]]
    refund = int(price * HOME_SELL_RATE)
    rows = [[ib(f"да, продать за ${m(refund)}", "homesell:yes")], [ib("назад", "homemenu")]]
    await call.message.edit_text(
        f"продать дом «{name}»?\n"
        f"ты получишь ${m(refund)} ({int(HOME_SELL_RATE * 100)}% от цены ${m(price)}).\n"
        "фон персонажа станет обычным.",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=rows),
    )


@router.callback_query(F.data == "homesell:yes")
async def sell_home(call: CallbackQuery):
    user = get_user(call.from_user.id, call.from_user.first_name)
    if not user["home"]:
        await call.answer("дом уже продан", show_alert=True)
        return
    name, _, price, _ = HOMES[user["home"]]
    refund = int(price * HOME_SELL_RATE)
    user["balance"] += refund
    set_field(call.from_user.id, "balance", user["balance"])
    set_field(call.from_user.id, "home", None)
    user["home"] = None
    await call.answer()
    await call.message.edit_text(f"💸 ты продал дом «{name}» за ${m(refund)}.")
    await send_main(call.message, user, call.from_user.id)


# ---------- экипировка ----------
def equip_text(user_id: int) -> str:
    eq = get_equipment(user_id)
    attack, defense = get_stats(user_id)
    lines = ["🎽 экипировка", ""]
    for slot, label in SLOTS.items():
        item = eq.get(slot)
        if slot in ("left", "right"):
            value = f"{ITEMS[item][0]} (атака {attack[slot]})" if item else f"кулак (атака {attack[slot]})"
        else:
            value = f"{ITEMS[item][0]} (защита {defense[slot]})" if item else "—"
        lines.append(f"{label}: {value}")
    return "\n".join(lines)


def equip_kb() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(
        inline_keyboard=[
            [ib(SLOTS["left"], "eqs:left"), ib(SLOTS["right"], "eqs:right")],
            [ib(SLOTS["head"], "eqs:head"), ib(SLOTS["face"], "eqs:face")],
            [ib(SLOTS["body"], "eqs:body"), ib(SLOTS["legs"], "eqs:legs")],
            [ib("назад", "homemenu")],
            MENU_ROW,
        ]
    )


def slot_kind(slot: str) -> str:
    return "hand" if slot in ("left", "right") else slot


@router.callback_query(F.data == "equip")
async def open_equip(call: CallbackQuery):
    await call.answer()
    await call.message.edit_text(equip_text(call.from_user.id), reply_markup=equip_kb())


@router.callback_query(F.data.startswith("eqs:"))
async def equip_slot(call: CallbackQuery):
    slot = call.data.split(":", 1)[1]
    if slot not in SLOTS:
        await call.answer()
        return
    items = get_items(call.from_user.id)
    fitting = [i for i in items if ITEMS[i][2] == slot_kind(slot)]
    rows = [[ib(f"надеть: {item_label(i)}", f"eqi:{slot}:{i}")] for i in fitting]
    rows.append([ib("снять", f"equ:{slot}")])
    rows.append([ib("назад", "equip")])
    text = f"{SLOTS[slot]}: что надеть?"
    if not fitting:
        text += "\nподходящих вещей нет, загляни в магазин."
    await call.answer()
    await call.message.edit_text(text, reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


@router.callback_query(F.data.startswith("eqi:"))
async def equip_item(call: CallbackQuery):
    parts = call.data.split(":")
    if len(parts) != 3 or parts[1] not in SLOTS or parts[2] not in ITEMS:
        await call.answer()
        return
    slot, item_id = parts[1], parts[2]
    uid = call.from_user.id
    if ITEMS[item_id][2] != slot_kind(slot):
        await call.answer("сюда это не надеть", show_alert=True)
        return
    qty = get_items(uid).get(item_id, 0)
    eq = get_equipment(uid)
    used = sum(1 for s, i in eq.items() if i == item_id and s != slot)
    if qty <= used:
        await call.answer("у тебя нет свободной такой вещи", show_alert=True)
        return
    db.execute(
        "INSERT INTO equipment (user_id, slot, item_id) VALUES (?,?,?) "
        "ON CONFLICT(user_id, slot) DO UPDATE SET item_id=excluded.item_id",
        (uid, slot, item_id),
    )
    db.commit()
    await call.answer(f"надето: {ITEMS[item_id][0]}")
    await call.message.edit_text(equip_text(uid), reply_markup=equip_kb())


@router.callback_query(F.data.startswith("equ:"))
async def unequip(call: CallbackQuery):
    slot = call.data.split(":", 1)[1]
    if slot not in SLOTS:
        await call.answer()
        return
    db.execute("DELETE FROM equipment WHERE user_id=? AND slot=?", (call.from_user.id, slot))
    db.commit()
    await call.answer("снято")
    await call.message.edit_text(equip_text(call.from_user.id), reply_markup=equip_kb())


# ---------- блок (драки: живой соперник, через минуту бот) ----------
def hp(x) -> str:
    return m(max(x, 0))


def spawn(coro):
    task = asyncio.create_task(coro)
    BG_TASKS.add(task)
    task.add_done_callback(BG_TASKS.discard)
    return task


def other(f: dict, uid):
    a, b = f["players"]
    return b if uid == a else a


def make_opponent(attack: dict, defense: dict) -> dict:
    """Бот-соперник: силы примерно как у игрока."""
    best = max(attack.values())
    atk_main = max(60, int(best * random.uniform(0.7, 1.1)))
    opp_attack = {
        "left": atk_main,
        "right": max(40, int(atk_main * random.uniform(0.5, 1.0))),
    }
    opp_defense = {
        part: min(900, int(val * random.uniform(0.6, 1.1)) + random.randint(0, 30))
        for part, val in defense.items()
    }
    return {"name": random.choice(OPPONENT_NAMES), "attack": opp_attack, "defense": opp_defense}


def build_fight(a_uid, a_name, b_uid, b_name) -> dict:
    """b_uid может быть строкой "bot"."""
    names = {a_uid: a_name, b_uid: b_name}
    atk, dfn = {}, {}
    for uid in (a_uid, b_uid):
        if uid != "bot":
            atk[uid], dfn[uid] = get_stats(uid)
    if "bot" in (a_uid, b_uid):
        human = a_uid if a_uid != "bot" else b_uid
        opp = make_opponent(atk[human], dfn[human])
        atk["bot"], dfn["bot"] = opp["attack"], opp["defense"]
        names["bot"] = opp["name"]
    players = [a_uid, b_uid]
    random.shuffle(players)  # кто бьёт первым
    return {
        "id": next(FIGHT_SEQ),
        "players": players,
        "name": names,
        "hp": {a_uid: START_HP, b_uid: START_HP},
        "atk": atk,
        "def": dfn,
        "round": 0,
        "attacker": None,
        "hand": None,
        "hit": None,
        "block": None,
        "deadline": 0,
        "log": [],
        "msg": {},
        "afk": {a_uid: 0, b_uid: 0},
    }


def begin_round(f: dict) -> None:
    att = f["players"][f["round"] % 2]
    dfd = other(f, att)
    f["attacker"] = att
    f["hand"] = f["hit"] = f["block"] = None
    f["deadline"] = time.time() + ROUND_SECONDS
    if att == "bot":
        f["hand"] = random.choice(["left", "right"])
        f["hit"] = random.choice(list(PARTS))
    if dfd == "bot":
        f["block"] = random.choice(list(PARTS))


def resolve_round(f: dict):
    """Считает удар. Возвращает победителя, если бой закончен."""
    att = f["attacker"]
    dfd = other(f, att)
    part = f["hit"]
    if part == f["block"]:
        f["log"].append({"t": "block", "att": att, "dfd": dfd, "part": part})
    else:
        dmg = int(f["atk"][att][f["hand"]] * (1 - f["def"][dfd][part] / 1000))
        f["hp"][dfd] -= dmg
        f["log"].append({"t": "hit", "att": att, "dfd": dfd, "part": part, "dmg": dmg})
    f["log"] = f["log"][-6:]
    if f["hp"][dfd] <= 0:
        return att
    f["round"] += 1
    begin_round(f)
    return None


def render_entry(f: dict, e: dict, viewer) -> str:
    names = f["name"]
    if e["t"] == "note":
        if e["who"] == viewer:
            return "⏱ ты не успел, ход сделан случайно."
        return f'⏱ {names[e["who"]]} не успел, ход сделан случайно.'
    part = PARTS[e["part"]]
    if e["t"] == "hit":
        if viewer == e["att"]:
            return f'💥 ты нанёс урон {m(e["dmg"])} HP ударом в {part}.'
        return f'💢 {names[e["att"]]} ударил тебя в {part}: {m(e["dmg"])} HP.'
    if viewer == e["att"]:
        return f'🛡 {names[e["dfd"]]} защитил {part}. урон 0.'
    return f"🛡 ты защитил {part}. урон 0."


RUN_ROW = [ib("сдаться", "f:run")]


def hand_kb(a: dict) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(
        inline_keyboard=[
            [ib(f'левой · {a["left"]}', "f:hand:left"), ib(f'правой · {a["right"]}', "f:hand:right")],
            RUN_ROW,
        ]
    )


def parts_kb(prefix: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(
        inline_keyboard=[
            [ib(PARTS["head"], f"f:{prefix}:head"), ib(PARTS["face"], f"f:{prefix}:face")],
            [ib(PARTS["body"], f"f:{prefix}:body"), ib(PARTS["legs"], f"f:{prefix}:legs")],
            RUN_ROW,
        ]
    )


def fight_view(f: dict, uid):
    opp = other(f, uid)
    oname = f["name"][opp]
    a, d = f["atk"][uid], f["def"][uid]
    lines = [
        f"бой против {oname}",
        "",
        f'❤️ твоё здоровье — {hp(f["hp"][uid])} HP',
        f'🖤 здоровье {oname} — {hp(f["hp"][opp])} HP',
        f'⚔️ атака: левая {a["left"]} · правая {a["right"]}',
        f'🛡 защита: голова {d["head"]} · лицо {d["face"]} · тело {d["body"]} · ноги {d["legs"]}',
    ]
    shown = [render_entry(f, e, uid) for e in f["log"][-3:]]
    if shown:
        lines += [""] + shown
    lines.append("")
    waiting = ("⏳ ждём ход соперника…", InlineKeyboardMarkup(inline_keyboard=[RUN_ROW]))
    if uid == f["attacker"]:
        if f["hand"] is None:
            prompt, kb = "выбери, оружием из какой руки будешь бить 👊", hand_kb(a)
        elif f["hit"] is None:
            prompt, kb = "в какую часть тела ударишь? 🎯", parts_kb("hit")
        else:
            prompt, kb = waiting
    else:
        if f["block"] is None:
            prompt, kb = "выбери, что будешь защищать 🛡", parts_kb("def")
        else:
            prompt, kb = waiting
    lines.append(prompt)
    if kb is not waiting[1]:
        lines.append(f"⏱ на ход {ROUND_SECONDS} сек")
    return "\n".join(lines), kb


async def push(bot: Bot, f: dict, uid, new: bool = False) -> None:
    """Показывает игроку актуальное состояние боя."""
    if uid == "bot":
        return
    text, kb = fight_view(f, uid)
    try:
        if new or uid not in f["msg"]:
            sent = await bot.send_message(uid, text, reply_markup=kb)
            f["msg"][uid] = sent.message_id
        else:
            await bot.edit_message_text(
                text=text, chat_id=uid, message_id=f["msg"][uid], reply_markup=kb
            )
    except TelegramAPIError:
        pass


async def push_all(bot: Bot, f: dict) -> None:
    for uid in f["players"]:
        await push(bot, f, uid)


def result_line(f: dict, uid, winner, reason, reward: int) -> str:
    oname = f["name"][other(f, uid)]
    if winner == uid:
        if reason == "run":
            return f"🏆 соперник сбежал, победа твоя! +${m(reward)}"
        if reason == "afk":
            return f"🏆 соперник пропал, победа засчитана! +${m(reward)}"
        return f"🏆 ты победил {oname}! +${m(reward)}"
    if reason == "run":
        return "🏳️ ты сбежал с боя."
    if reason == "afk":
        return "⏱ ты слишком долго не ходил, поражение."
    return f"☠️ {oname} тебя вырубил. отлежись и возвращайся."


async def finish_fight(bot: Bot, f: dict, winner, reason=None) -> None:
    if FIGHTS.pop(f["id"], None) is None:
        return  # бой уже закончен
    for uid in f["players"]:
        USER_FIGHT.pop(uid, None)
    reward = random.randint(*BLOCK_REWARD)
    for uid in f["players"]:
        if uid == "bot":
            continue
        if winner == uid:
            db.execute("UPDATE users SET balance = balance + ?, wins = wins + 1 WHERE user_id=?", (reward, uid))
            db.commit()
        opp = other(f, uid)
        oname = f["name"][opp]
        lines = [
            f"бой против {oname}",
            "",
            f'❤️ твоё здоровье — {hp(f["hp"][uid])} HP',
            f'🖤 здоровье {oname} — {hp(f["hp"][opp])} HP',
        ]
        shown = [render_entry(f, e, uid) for e in f["log"][-2:]]
        if shown:
            lines += [""] + shown
        lines += ["", result_line(f, uid, winner, reason, reward)]
        text = "\n".join(lines)
        try:
            if uid in f["msg"]:
                await bot.edit_message_text(
                    text=text, chat_id=uid, message_id=f["msg"][uid], reply_markup=MENU_KB
                )
            else:
                await bot.send_message(uid, text, reply_markup=MENU_KB)
        except TelegramAPIError:
            pass


async def after_choice(bot: Bot, f: dict, actor) -> None:
    """Вызывается после хода игрока: если оба выбрали, считаем удар."""
    if f["hit"] is not None and f["block"] is not None:
        winner = resolve_round(f)
        if winner is not None:
            await finish_fight(bot, f, winner)
        else:
            await push_all(bot, f)
    else:
        await push(bot, f, actor)


async def fight_watchdog(bot: Bot, fid: int) -> None:
    """Следит за таймером хода: не успел, ход делается случайно."""
    while True:
        await asyncio.sleep(WATCH_INTERVAL)
        f = FIGHTS.get(fid)
        if f is None:
            return
        if time.time() < f["deadline"]:
            continue
        att = f["attacker"]
        dfd = other(f, att)
        late = []
        if f["hit"] is None and att != "bot":
            late.append(att)
        if f["block"] is None and dfd != "bot":
            late.append(dfd)
        for uid in late:
            f["afk"][uid] += 1
        quitter = next((u for u in late if f["afk"][u] >= AFK_LIMIT), None)
        if quitter is not None:
            await finish_fight(bot, f, other(f, quitter), reason="afk")
            return
        if att in late:
            if f["hand"] is None:
                f["hand"] = random.choice(["left", "right"])
            f["hit"] = random.choice(list(PARTS))
        if dfd in late:
            f["block"] = random.choice(list(PARTS))
        for uid in late:
            f["log"].append({"t": "note", "who": uid})
        winner = resolve_round(f)
        if winner is not None:
            await finish_fight(bot, f, winner)
            return
        await push_all(bot, f)


async def start_match(bot: Bot, a_uid, a_name, b_uid, b_name) -> None:
    f = build_fight(a_uid, a_name, b_uid, b_name)
    FIGHTS[f["id"]] = f
    for uid in f["players"]:
        if uid != "bot":
            USER_FIGHT[uid] = f["id"]
    begin_round(f)
    for uid in f["players"]:
        await push(bot, f, uid, new=True)
    spawn(fight_watchdog(bot, f["id"]))


async def queue_timeout(bot: Bot, uid: int) -> None:
    try:
        await asyncio.sleep(QUEUE_SECONDS)
    except asyncio.CancelledError:
        return
    info = QUEUE.pop(uid, None)
    if info is None:
        return
    try:
        await bot.edit_message_text(
            text="😕 живого соперника не нашлось, выходит бот.", chat_id=uid, message_id=info["msg"]
        )
    except TelegramAPIError:
        pass
    await start_match(bot, uid, info["name"], "bot", None)


def get_fight(uid):
    fid = USER_FIGHT.get(uid)
    return FIGHTS.get(fid) if fid is not None else None


@router.message(F.text == "блок")
async def start_fight(message: Message, bot: Bot):
    uid = message.from_user.id
    name = get_user(uid, message.from_user.first_name)["name"]
    f = get_fight(uid)
    if f is not None:  # уже дерёмся, показываем бой заново
        await push(bot, f, uid, new=True)
        return
    if uid in QUEUE:
        await message.answer("🔎 ещё ищем соперника…")
        return
    for other_uid in list(QUEUE):  # кто-то уже ждёт, играем сразу
        info = QUEUE.pop(other_uid)
        info["task"].cancel()
        try:
            await bot.edit_message_text(
                text="✅ соперник найден!", chat_id=other_uid, message_id=info["msg"]
            )
        except TelegramAPIError:
            pass
        await message.answer("✅ соперник найден!")
        await start_match(bot, other_uid, info["name"], uid, name)
        return
    sent = await message.answer(
        f"🔎 ищем соперника… до {QUEUE_SECONDS} сек. если никого не найдём, выйдет бот.",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=[[ib("отмена", "q:cancel")]]),
    )
    QUEUE[uid] = {"name": name, "msg": sent.message_id, "task": spawn(queue_timeout(bot, uid))}


@router.callback_query(F.data == "q:cancel")
async def queue_cancel(call: CallbackQuery):
    info = QUEUE.pop(call.from_user.id, None)
    if info:
        info["task"].cancel()
    await call.answer()
    await call.message.edit_text(
        "поиск отменён." if info else "ты уже не в поиске.", reply_markup=MENU_KB
    )


@router.callback_query(F.data == "f:run")
async def fight_run(call: CallbackQuery, bot: Bot):
    uid = call.from_user.id
    f = get_fight(uid)
    await call.answer()
    if f is None:
        await call.message.edit_text("бой уже закончен.", reply_markup=MENU_KB)
        return
    await finish_fight(bot, f, other(f, uid), reason="run")


@router.callback_query(F.data.startswith("f:hand:"))
async def fight_hand(call: CallbackQuery, bot: Bot):
    uid = call.from_user.id
    f = get_fight(uid)
    hand = call.data.split(":")[2]
    if f is None or f["attacker"] != uid or f["hand"] is not None or hand not in ("left", "right"):
        await call.answer("сейчас не твой ход", show_alert=True)
        return
    f["hand"] = hand
    await call.answer()
    await push(bot, f, uid)


@router.callback_query(F.data.startswith("f:hit:"))
async def fight_hit(call: CallbackQuery, bot: Bot):
    uid = call.from_user.id
    f = get_fight(uid)
    part = call.data.split(":")[2]
    if f is None or f["attacker"] != uid or f["hand"] is None or f["hit"] is not None or part not in PARTS:
        await call.answer("сейчас не твой ход", show_alert=True)
        return
    f["hit"] = part
    f["afk"][uid] = 0
    await call.answer()
    await after_choice(bot, f, uid)


@router.callback_query(F.data.startswith("f:def:"))
async def fight_def(call: CallbackQuery, bot: Bot):
    uid = call.from_user.id
    f = get_fight(uid)
    part = call.data.split(":")[2]
    if f is None or other(f, f["attacker"]) != uid or f["block"] is not None or part not in PARTS:
        await call.answer("сейчас не твой ход", show_alert=True)
        return
    f["block"] = part
    f["afk"][uid] = 0
    await call.answer()
    await after_choice(bot, f, uid)


# ---------- бизнес ----------
def get_biz(user_id: int):
    row = db.execute(
        "SELECT key, level, balance, raw, incoming, arrival, last_tick FROM business WHERE user_id=?",
        (user_id,),
    ).fetchone()
    if row is None:
        return None
    return {
        "key": row[0], "level": row[1], "balance": row[2], "raw": row[3],
        "incoming": row[4], "arrival": row[5], "last_tick": row[6],
    }


def save_biz(user_id: int, b: dict) -> None:
    db.execute(
        "UPDATE business SET key=?, level=?, balance=?, raw=?, incoming=?, arrival=?, last_tick=? "
        "WHERE user_id=?",
        (b["key"], b["level"], b["balance"], b["raw"], b["incoming"], b["arrival"], b["last_tick"], user_id),
    )
    db.commit()


def tick_biz(user_id: int):
    """Досчитывает, сколько бизнес заработал с прошлого раза."""
    b = get_biz(user_id)
    if b is None:
        return None
    income, use, cap = BIZ_LEVELS[b["level"]]
    net = income * NET_RATE
    now = time.time()
    t = b["last_tick"]
    while t < now - 1e-9:
        end = now
        if b["incoming"] > 0 and t < b["arrival"] <= now:
            end = b["arrival"]
        minutes = (end - t) / 60
        run = min(minutes, b["raw"] / use) if use > 0 else minutes
        b["balance"] += net * run
        b["raw"] = max(0.0, b["raw"] - use * run)
        t = end
        if b["incoming"] > 0 and t >= b["arrival"]:
            b["raw"] = min(cap, b["raw"] + b["incoming"])
            b["incoming"] = 0
    b["last_tick"] = now
    save_biz(user_id, b)
    return b


def biz_text(user: dict, b: dict) -> str:
    income, use, cap = BIZ_LEVELS[b["level"]]
    bname = BUSINESSES[b["key"]][0]
    incoming = f' (доставляется {m(b["incoming"])})' if b["incoming"] > 0 else ""
    lines = [
        f'{user["name"]}, ты попал в меню управления своим бизнесом "{bname}":',
        "",
        f'💰 на счету бизнеса: ${m(b["balance"])} (на руках: ${m(user["balance"])})',
        f"💵 доход: ${m(income)}/мин",
        f"💸 чистый доход: ${m(income * NET_RATE)}/мин",
        f'📦 сырья на складе: {m(b["raw"])}/{m(cap)}{incoming}',
        f'🆙 уровень бизнеса: {b["level"]}/{BIZ_MAX_LEVEL}',
    ]
    if b["raw"] < 1:
        lines += ["", "⚠️ сырьё закончилось, бизнес стоит. закажи сырьё на складе."]
    return "\n".join(lines)


async def send_business(message: Message, user: dict, uid: int) -> None:
    b = tick_biz(uid)
    CONTEXT[uid] = "business"
    image = find_image(f'business_{b["key"]}.jpg')
    await answer_with_image(message, biz_text(user, b), image, BIZ_KB)


@router.message(F.text == "бизнес")
async def open_business(message: Message):
    user = get_user(message.from_user.id, message.from_user.first_name)
    if get_biz(message.from_user.id):
        await send_business(message, user, message.from_user.id)
        return
    rows = [
        [ib(f"{name} — ${m(price)}", f"bizbuy:{key}")]
        for key, (name, city, price) in BUSINESSES.items()
        if city == user["city"]
    ]
    if not rows:
        await message.answer("у тебя нет бизнеса, а в этом городе бизнесов на продажу нет. слетай в другой город.")
        return
    await message.answer(
        f'у тебя пока нет бизнеса. в городе "{user["city"].upper()}" можно купить:',
        reply_markup=InlineKeyboardMarkup(inline_keyboard=rows + [MENU_ROW]),
    )


@router.callback_query(F.data.startswith("bizbuy:"))
async def buy_business(call: CallbackQuery):
    key = call.data.split(":", 1)[1]
    uid = call.from_user.id
    user = get_user(uid, call.from_user.first_name)
    if key not in BUSINESSES or get_biz(uid):
        await call.answer("так не получится", show_alert=True)
        return
    name, city, price = BUSINESSES[key]
    if city != user["city"]:
        await call.answer(f'этот бизнес продаётся в городе "{city}"', show_alert=True)
        return
    if user["balance"] < price:
        await call.answer(f"не хватает денег, нужно ${m(price)}", show_alert=True)
        return
    user["balance"] -= price
    set_field(uid, "balance", user["balance"])
    cap = BIZ_LEVELS[1][2]
    db.execute(
        "INSERT INTO business (user_id, key, level, balance, raw, incoming, arrival, last_tick) "
        "VALUES (?,?,1,0,?,0,0,?)",
        (uid, key, cap, time.time()),
    )
    db.commit()
    await call.answer()
    await call.message.edit_text(f'🎉 ты купил бизнес "{name}"!')
    await send_business(call.message, user, uid)


@router.message(F.text == "снять деньги")
async def withdraw(message: Message):
    uid = message.from_user.id
    user = get_user(uid, message.from_user.first_name)
    b = tick_biz(uid)
    if b is None:
        await message.answer("у тебя нет бизнеса.")
        return
    amount = int(b["balance"])
    if amount <= 0:
        await message.answer("на счету бизнеса пока пусто.")
        return
    b["balance"] -= amount
    save_biz(uid, b)
    set_field(uid, "balance", user["balance"] + amount)
    await message.answer(f'💸 ты снял ${m(amount)}. на руках: ${m(user["balance"] + amount)}.')


def warehouse_view(b: dict):
    income, use, cap = BIZ_LEVELS[b["level"]]
    bname = BUSINESSES[b["key"]][0]
    lines = [
        f'📦 склад бизнеса "{bname}"',
        "",
        f'сырья на складе: {m(b["raw"])}/{m(cap)}',
        f"расход: {m(use)}/мин, цена сырья: ${RAW_PRICE} за единицу",
    ]
    if use > 0:
        lines.append(f'хватит на: {int(b["raw"] / use)} мин')
    if b["incoming"] > 0:
        left = max(0, int(b["arrival"] - time.time()))
        lines.append(f'🚚 доставляется сырья: {m(b["incoming"])}')
        lines.append(f"⏳ доставка через {left // 60} мин {left % 60} сек")
    rows = [[ib("заказать 25%", "raw:25"), ib("50%", "raw:50"), ib("100%", "raw:100")]]
    return "\n".join(lines), InlineKeyboardMarkup(inline_keyboard=rows)


@router.message(F.text == "склад")
async def warehouse(message: Message):
    b = tick_biz(message.from_user.id)
    if b is None:
        await message.answer("у тебя нет бизнеса.")
        return
    text, kb = warehouse_view(b)
    await message.answer(text, reply_markup=kb)


@router.callback_query(F.data.startswith("raw:"))
async def order_raw(call: CallbackQuery):
    uid = call.from_user.id
    user = get_user(uid, call.from_user.first_name)
    b = tick_biz(uid)
    pct = call.data.split(":", 1)[1]
    if b is None or pct not in ("25", "50", "100"):
        await call.answer()
        return
    if b["incoming"] > 0:
        await call.answer("доставка уже в пути, дождись её", show_alert=True)
        return
    cap = BIZ_LEVELS[b["level"]][2]
    units = int((cap - b["raw"]) * int(pct) / 100)
    if units <= 0:
        await call.answer("склад уже заполнен", show_alert=True)
        return
    cost = units * RAW_PRICE
    if user["balance"] < cost:
        await call.answer(f"не хватает денег, нужно ${m(cost)}", show_alert=True)
        return
    set_field(uid, "balance", user["balance"] - cost)
    b["incoming"] = units
    b["arrival"] = time.time() + DELIVERY_MINUTES * 60
    save_biz(uid, b)
    await call.answer(f"заказано {m(units)} за ${m(cost)}")
    text, kb = warehouse_view(b)
    await call.message.edit_text(text, reply_markup=kb)


def manage_view(b: dict):
    level = b["level"]
    income, use, cap = BIZ_LEVELS[level]
    lines = [f"⚙️ управление бизнесом", "", f"🆙 уровень: {level}/{BIZ_MAX_LEVEL}"]
    rows = []
    if level < BIZ_MAX_LEVEL:
        n_income, n_use, n_cap = BIZ_LEVELS[level + 1]
        cost = BIZ_UPGRADE_COST[level + 1]
        lines += [
            "",
            f"на уровне {level + 1}:",
            f"💵 доход ${m(n_income)}/мин",
            f"📦 склад {m(n_cap)}, расход сырья {m(n_use)}/мин",
        ]
        rows.append([ib(f"🆙 улучшить — ${m(cost)}", "biz:up")])
    else:
        lines += ["", "максимальный уровень 🎉"]
    return "\n".join(lines), InlineKeyboardMarkup(inline_keyboard=rows)


@router.message(F.text == "управление")
async def manage(message: Message):
    b = tick_biz(message.from_user.id)
    if b is None:
        await message.answer("у тебя нет бизнеса.")
        return
    text, kb = manage_view(b)
    await message.answer(text, reply_markup=kb)


@router.callback_query(F.data == "biz:up")
async def upgrade_business(call: CallbackQuery):
    uid = call.from_user.id
    user = get_user(uid, call.from_user.first_name)
    b = tick_biz(uid)
    if b is None or b["level"] >= BIZ_MAX_LEVEL:
        await call.answer("улучшать нечего", show_alert=True)
        return
    cost = BIZ_UPGRADE_COST[b["level"] + 1]
    if user["balance"] < cost:
        await call.answer(f"не хватает денег, нужно ${m(cost)}", show_alert=True)
        return
    set_field(uid, "balance", user["balance"] - cost)
    b["level"] += 1
    save_biz(uid, b)
    await call.answer(f'бизнес улучшен до уровня {b["level"]}!')
    text, kb = manage_view(b)
    await call.message.edit_text(text, reply_markup=kb)


# ---------- казино (только в CASINO_CITY) ----------
CASINO_LOCKED = (
    f'🎰 казино есть только в городе "{CASINO_CITY.upper()}".\n'
    "открой карту и лети туда."
)


@router.message(F.text == "казино")
async def open_casino(message: Message):
    user = get_user(message.from_user.id, message.from_user.first_name)
    if user["city"] != CASINO_CITY:
        await message.answer(CASINO_LOCKED)
        return
    await message.answer(
        f'🎰 добро пожаловать в казино!\nна счету ${m(user["balance"])}. выбирай ставку:',
        reply_markup=casino_kb(),
    )


@router.callback_query(F.data.startswith("bet:"))
async def make_bet(call: CallbackQuery):
    user = get_user(call.from_user.id, call.from_user.first_name)
    if user["city"] != CASINO_CITY:  # защита: нельзя играть, если улетел
        await call.answer(CASINO_LOCKED, show_alert=True)
        return
    try:
        bet = int(call.data.split(":", 1)[1])
    except ValueError:
        await call.answer()
        return
    if bet not in BETS:
        await call.answer()
        return
    if user["balance"] < bet:
        await call.answer("не хватает денег на эту ставку", show_alert=True)
        return
    if random.random() < WIN_CHANCE:
        balance = user["balance"] + bet
        result = f"✅ выигрыш! +${m(bet)}"
    else:
        balance = user["balance"] - bet
        result = f"❌ проигрыш. -${m(bet)}"
    set_field(call.from_user.id, "balance", balance)
    await call.answer()
    await call.message.edit_text(
        f"🎰 {result}\nна счету ${m(balance)}. ещё раз?", reply_markup=casino_kb()
    )


# ---------- донат / V-coin / ежедневный бонус ----------
def donat_view(user: dict):
    text = (
        "раздел «донат»\n\n"
        f'💎 твои V-coin: {user["vcoin"]}\n'
        f"💱 1 V-coin = ${m(VCOIN_RATE)}\n"
        f'на счету ${m(user["balance"])}'
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [ib("🎁 ежедневный бонус", "daily")],
            [ib("💱 обменять 1 V-coin", "vc:1"), ib("обменять все", "vc:all")],
            MENU_ROW,
        ]
    )
    return text, kb


@router.message(F.text == "донат*")
async def open_donat(message: Message):
    user = get_user(message.from_user.id, message.from_user.first_name)
    text, kb = donat_view(user)
    await message.answer(text, reply_markup=kb)


@router.callback_query(F.data.startswith("vc:"))
async def exchange_vcoin(call: CallbackQuery):
    mode = call.data.split(":", 1)[1]
    user = get_user(call.from_user.id, call.from_user.first_name)
    if mode not in ("1", "all"):
        await call.answer()
        return
    have = user["vcoin"]
    if have < 1:
        await call.answer("у тебя нет V-coin", show_alert=True)
        return
    count = have if mode == "all" else 1
    gain = count * VCOIN_RATE
    user["vcoin"] = have - count
    user["balance"] += gain
    set_field(call.from_user.id, "vcoin", user["vcoin"])
    set_field(call.from_user.id, "balance", user["balance"])
    await call.answer(f"обменяно {count} V-coin на ${m(gain)}")
    text, kb = donat_view(user)
    await call.message.edit_text(text, reply_markup=kb)


@router.callback_query(F.data == "daily")
async def daily_bonus(call: CallbackQuery):
    user = get_user(call.from_user.id, call.from_user.first_name)
    if user["last_daily"] == today():
        await call.answer("сегодняшний бонус уже получен", show_alert=True)
        return
    balance = user["balance"] + DAILY_BONUS
    set_field(call.from_user.id, "balance", balance)
    set_field(call.from_user.id, "last_daily", today())
    await call.answer()
    await call.message.edit_text(
        f"🎁 ты получил ежедневный бонус ${m(DAILY_BONUS)}!\nна счету ${m(balance)}.",
        reply_markup=MENU_KB,
    )


# ---------- топ ----------
TOP_KINDS = {"money": "💰 деньги", "wins": "🥊 победы", "refs": "👥 друзья", "gangs": "🏴 банды"}


def top_view(kind: str):
    if kind == "wins":
        title = "🥊 топ по победам в блоке"
        rows = db.execute(
            "SELECT name, wins FROM users WHERE wins > 0 ORDER BY wins DESC LIMIT 10"
        ).fetchall()
        lines = [f"{i}. {name} — {m(v)} поб." for i, (name, v) in enumerate(rows, 1)]
    elif kind == "gangs":
        title = "🏴 топ банд (по победам в войнах)"
        rows = db.execute(
            "SELECT g.name, g.war_wins, COUNT(m.user_id) FROM gangs g "
            "LEFT JOIN gang_members m ON m.gang_id = g.id GROUP BY g.id "
            "ORDER BY g.war_wins DESC, g.bank DESC LIMIT 10"
        ).fetchall()
        lines = [f"{i}. {name} — {w} поб. · {c} чел." for i, (name, w, c) in enumerate(rows, 1)]
    elif kind == "refs":
        title = "👥 топ по приглашённым друзьям"
        rows = db.execute(
            "SELECT u.name, COUNT(*) AS c FROM referrals r JOIN users u ON u.user_id = r.inviter_id "
            "GROUP BY r.inviter_id ORDER BY c DESC LIMIT 10"
        ).fetchall()
        lines = [f"{i}. {name} — {m(v)} друз." for i, (name, v) in enumerate(rows, 1)]
    else:
        kind = "money"
        title = "💰 топ богатейших игроков"
        rows = db.execute("SELECT name, balance FROM users ORDER BY balance DESC LIMIT 10").fetchall()
        lines = [f"{i}. {name} — ${m(v)}" for i, (name, v) in enumerate(rows, 1)]
    if not lines:
        lines = ["пока здесь никого нет"]
    tabs = [
        ib(("✅ " if key == kind else "") + label, f"top:{key}") for key, label in TOP_KINDS.items()
    ]
    return f"{title}:\n\n" + "\n".join(lines), InlineKeyboardMarkup(
        inline_keyboard=[tabs[:2], tabs[2:], MENU_ROW]
    )


@router.message(F.text == "топ")
async def top_players(message: Message):
    text, kb = top_view("money")
    await message.answer(text, reply_markup=kb)


@router.callback_query(F.data.startswith("top:"))
async def top_switch(call: CallbackQuery):
    text, kb = top_view(call.data.split(":", 1)[1])
    await call.answer()
    try:
        await call.message.edit_text(text, reply_markup=kb)
    except TelegramAPIError:  # тот же топ нажали ещё раз
        pass


# ---------- рефка (приглашение друзей) ----------
def user_exists(user_id: int) -> bool:
    return db.execute("SELECT 1 FROM users WHERE user_id=?", (user_id,)).fetchone() is not None


@router.message(F.text == "рефка")
async def referral(message: Message, bot: Bot):
    uid = message.from_user.id
    get_user(uid, message.from_user.first_name)
    me = await bot.me()
    link = f"https://t.me/{me.username}?start=ref{uid}"
    count, money, vcoin = db.execute(
        "SELECT COUNT(*), COALESCE(SUM(money), 0), COALESCE(SUM(vcoin), 0) "
        "FROM referrals WHERE inviter_id=?",
        (uid,),
    ).fetchone()
    text = (
        "👥 приглашай друзей и получай награду!\n\n"
        f"за каждого нового игрока по твоей ссылке: ${m(REF_BONUS_MONEY)} и {REF_BONUS_VCOIN} V-coin.\n"
        + (f"друг получит ${m(REF_NEW_PLAYER_MONEY)} на старт.\n" if REF_NEW_PLAYER_MONEY else "")
        + "\n"
        f"🔗 твоя ссылка:\n{link}\n\n"
        f"👤 приглашено друзей: {count}\n"
        f"💰 заработано: ${m(money)} и {vcoin} V-coin"
    )
    share = f"https://t.me/share/url?url={quote(link)}&text={quote('залетай в игру!')}"
    kb = InlineKeyboardMarkup(
        inline_keyboard=[[InlineKeyboardButton(text="📤 отправить другу", url=share)], MENU_ROW]
    )
    await message.answer(text, reply_markup=kb)


# ---------- банда ----------
GANG_NAME_RE = re.compile(r"^[\w ]{3,20}$")
GANG_MAX_LEVEL = max(GANG_ATTACK_BONUS)
WAIT_NAME: dict = {}  # id игрока -> когда начал вводить название банды


def get_gang_by_id(gid: int):
    row = db.execute(
        "SELECT id, name, owner_id, bank, level, war_wins, last_war, shield_until FROM gangs WHERE id=?",
        (gid,),
    ).fetchone()
    if row is None:
        return None
    keys = ["id", "name", "owner_id", "bank", "level", "war_wins", "last_war", "shield_until"]
    return dict(zip(keys, row))


def get_gang(uid: int):
    """Банда игрока (с его ролью) или None."""
    row = db.execute("SELECT gang_id, role FROM gang_members WHERE user_id=?", (uid,)).fetchone()
    if row is None:
        return None
    g = get_gang_by_id(row[0])
    if g is None:
        return None
    g["role"] = row[1]
    return g


def gang_members(gid: int):
    return db.execute(
        "SELECT m.user_id, u.name, m.role FROM gang_members m JOIN users u ON u.user_id = m.user_id "
        "WHERE m.gang_id=? ORDER BY CASE m.role WHEN 'owner' THEN 0 ELSE 1 END, m.joined_ts",
        (gid,),
    ).fetchall()


def gang_power(gid: int) -> int:
    total = 0
    for uid, _, _ in gang_members(gid):
        attack, defense = get_stats(uid)
        total += sum(attack.values()) + sum(defense.values())
    return total


def wants_notify(uid: int) -> bool:
    row = db.execute("SELECT notify FROM users WHERE user_id=?", (uid,)).fetchone()
    return row is None or row[0] != 0


async def notify(bot: Bot, uids, text: str, force: bool = False) -> None:
    """Уведомления банды. Игрок может их выключить в настройках."""
    for uid in uids:
        if not force and not wants_notify(uid):
            continue
        try:
            await bot.send_message(uid, text)
        except TelegramAPIError:
            pass


def gang_text(g: dict) -> str:
    members = gang_members(g["id"])
    owner = next((name for uid, name, role in members if role == "owner"), "?")
    role = "лидер" if g["role"] == "owner" else "участник"
    return "\n".join(
        [
            f'🏴 банда «{g["name"]}»',
            f"твоя роль: {role}",
            "",
            f"👑 лидер: {owner}",
            f"👥 участников: {len(members)}/{GANG_MAX_MEMBERS}",
            f'⭐ уровень: {g["level"]}/{GANG_MAX_LEVEL} (бонус к атаке в боях: +{GANG_ATTACK_BONUS[g["level"]]}%)',
            f'💰 касса: ${m(g["bank"])}',
            f'🏆 побед в войнах: {g["war_wins"]}',
        ]
    )


def gang_kb(g: dict) -> InlineKeyboardMarkup:
    row2 = [ib("🏴 топ банд", "top:gangs")]
    rows = [[ib("💰 касса", "gang:bank"), ib("👥 участники", "gang:members")], row2]
    if g["role"] == "owner":
        row2.append(ib("⚔️ война", "gang:war"))
        if g["level"] < GANG_MAX_LEVEL:
            cost = GANG_UPGRADE_COST[g["level"] + 1]
            rows.append([ib(f"🆙 улучшить банду — ${m(cost)} из кассы", "gang:up")])
        rows.append([ib("🗑 распустить банду", "gang:disband")])
    else:
        rows.append([ib("🚪 выйти из банды", "gang:leave")])
    rows.append(MENU_ROW)
    return InlineKeyboardMarkup(inline_keyboard=rows)


async def show_gang(target: Message, uid: int, edit: bool) -> None:
    g = get_gang(uid)
    user = db.execute("SELECT balance FROM users WHERE user_id=?", (uid,)).fetchone()
    if g is None:
        text = (
            "🏴 у тебя пока нет банды.\n\n"
            f"создать свою банду: ${m(GANG_CREATE_COST)}\n"
            "или вступи в чужую.\n\n"
            f"на счету ${m(user[0] if user else 0)}"
        )
        kb = InlineKeyboardMarkup(
            inline_keyboard=[
                [ib("➕ создать банду", "gang:create")],
                [ib("🚪 вступить в банду", "gang:list")],
                MENU_ROW,
            ]
        )
    else:
        text, kb = gang_text(g), gang_kb(g)
    if edit:
        await target.edit_text(text, reply_markup=kb)
    else:
        await target.answer(text, reply_markup=kb)


@router.message(F.text == "банда")
async def open_gang(message: Message):
    get_user(message.from_user.id, message.from_user.first_name)
    await show_gang(message, message.from_user.id, edit=False)


@router.callback_query(F.data == "gang:menu")
async def gang_menu(call: CallbackQuery):
    await call.answer()
    await show_gang(call.message, call.from_user.id, edit=True)


# --- создание ---
@router.callback_query(F.data == "gang:create")
async def gang_create(call: CallbackQuery):
    uid = call.from_user.id
    user = get_user(uid, call.from_user.first_name)
    if get_gang(uid):
        await call.answer("ты уже в банде", show_alert=True)
        return
    if user["balance"] < GANG_CREATE_COST:
        await call.answer(f"не хватает денег, нужно ${m(GANG_CREATE_COST)}", show_alert=True)
        return
    WAIT_NAME[uid] = time.time()
    await call.answer()
    await call.message.edit_text(
        "✍️ отправь название банды одним сообщением.\n3–20 символов: буквы, цифры, пробелы.",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=[[ib("отмена", "gang:cancel")]]),
    )


@router.callback_query(F.data == "gang:cancel")
async def gang_cancel(call: CallbackQuery):
    WAIT_NAME.pop(call.from_user.id, None)
    await call.answer()
    await show_gang(call.message, call.from_user.id, edit=True)


# --- вступление ---
@router.callback_query(F.data == "gang:list")
async def gang_list(call: CallbackQuery):
    rows = db.execute(
        "SELECT g.id, g.name, g.level, COUNT(m.user_id) AS c FROM gangs g "
        "JOIN gang_members m ON m.gang_id = g.id GROUP BY g.id ORDER BY c DESC, g.id LIMIT 10"
    ).fetchall()
    await call.answer()
    back = [ib("назад", "gang:menu")]
    if not rows:
        await call.message.edit_text(
            "пока нет ни одной банды. создай первую!",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[back]),
        )
        return
    buttons = [
        [ib(f"{name} · {c}/{GANG_MAX_MEMBERS} · +{GANG_ATTACK_BONUS[level]}%", f"gang:join:{gid}")]
        for gid, name, level, c in rows
    ]
    await call.message.edit_text(
        "🏴 в какую банду вступить?", reply_markup=InlineKeyboardMarkup(inline_keyboard=buttons + [back])
    )


@router.callback_query(F.data.startswith("gang:join:"))
async def gang_join(call: CallbackQuery, bot: Bot):
    uid = call.from_user.id
    get_user(uid, call.from_user.first_name)
    gid_text = call.data.split(":")[2]
    if get_gang(uid):
        await call.answer("ты уже в банде", show_alert=True)
        return
    g = get_gang_by_id(int(gid_text)) if gid_text.isdigit() else None
    if g is None:
        await call.answer("такой банды нет", show_alert=True)
        return
    if len(gang_members(g["id"])) >= GANG_MAX_MEMBERS:
        await call.answer("в банде нет мест", show_alert=True)
        return
    db.execute(
        "INSERT INTO gang_members (user_id, gang_id, role, joined_ts) VALUES (?,?,'member',?)",
        (uid, g["id"], int(time.time())),
    )
    db.commit()
    await call.answer(f"ты вступил в «{g['name']}»")
    await show_gang(call.message, uid, edit=True)
    joiner = get_user(uid, call.from_user.first_name)["name"]
    await notify(bot, [g["owner_id"]], f"👋 {joiner} вступил в твою банду «{g['name']}».")


# --- участники ---
@router.callback_query(F.data == "gang:members")
async def gang_members_view(call: CallbackQuery):
    g = get_gang(call.from_user.id)
    if g is None:
        await call.answer("ты не в банде", show_alert=True)
        return
    members = gang_members(g["id"])
    lines = [f'👥 участники «{g["name"]}»', ""]
    rows = []
    for uid, name, role in members:
        lines.append(("👑 " if role == "owner" else "• ") + name)
        if g["role"] == "owner" and role != "owner":
            rows.append([ib(f"выгнать {name}", f"gang:kick:{uid}")])
    rows.append([ib("назад", "gang:menu")])
    await call.answer()
    await call.message.edit_text("\n".join(lines), reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


@router.callback_query(F.data.startswith("gang:kick:"))
async def gang_kick(call: CallbackQuery, bot: Bot):
    g = get_gang(call.from_user.id)
    target = call.data.split(":")[2]
    if g is None or g["role"] != "owner" or not target.isdigit():
        await call.answer("так нельзя", show_alert=True)
        return
    target = int(target)
    row = db.execute(
        "SELECT role FROM gang_members WHERE user_id=? AND gang_id=?", (target, g["id"])
    ).fetchone()
    if row is None or row[0] == "owner":
        await call.answer("так нельзя", show_alert=True)
        return
    db.execute("DELETE FROM gang_members WHERE user_id=?", (target,))
    db.commit()
    await call.answer("выгнан")
    await notify(bot, [target], f"🚪 тебя выгнали из банды «{g['name']}».")
    await gang_members_view(call)


# --- выход и роспуск ---
@router.callback_query(F.data == "gang:leave")
async def gang_leave_ask(call: CallbackQuery):
    g = get_gang(call.from_user.id)
    if g is None or g["role"] == "owner":
        await call.answer("так нельзя", show_alert=True)
        return
    await call.answer()
    await call.message.edit_text(
        f'выйти из банды «{g["name"]}»? бонус к атаке пропадёт.',
        reply_markup=InlineKeyboardMarkup(
            inline_keyboard=[[ib("да, выйти", "gang:leave:yes")], [ib("назад", "gang:menu")]]
        ),
    )


@router.callback_query(F.data == "gang:leave:yes")
async def gang_leave(call: CallbackQuery):
    g = get_gang(call.from_user.id)
    if g is None or g["role"] == "owner":
        await call.answer("так нельзя", show_alert=True)
        return
    db.execute("DELETE FROM gang_members WHERE user_id=?", (call.from_user.id,))
    db.commit()
    await call.answer("ты вышел из банды")
    await show_gang(call.message, call.from_user.id, edit=True)


@router.callback_query(F.data == "gang:disband")
async def gang_disband_ask(call: CallbackQuery):
    g = get_gang(call.from_user.id)
    if g is None or g["role"] != "owner":
        await call.answer("так нельзя", show_alert=True)
        return
    await call.answer()
    await call.message.edit_text(
        f'распустить банду «{g["name"]}»?\nкасса (${m(g["bank"])}) вернётся тебе, участники выйдут из банды.',
        reply_markup=InlineKeyboardMarkup(
            inline_keyboard=[[ib("да, распустить", "gang:disband:yes")], [ib("назад", "gang:menu")]]
        ),
    )


@router.callback_query(F.data == "gang:disband:yes")
async def gang_disband(call: CallbackQuery, bot: Bot):
    uid = call.from_user.id
    g = get_gang(uid)
    if g is None or g["role"] != "owner":
        await call.answer("так нельзя", show_alert=True)
        return
    others = [u for u, _, _ in gang_members(g["id"]) if u != uid]
    db.execute("UPDATE users SET balance = balance + ? WHERE user_id=?", (g["bank"], uid))
    db.execute("DELETE FROM gang_members WHERE gang_id=?", (g["id"],))
    db.execute("DELETE FROM gangs WHERE id=?", (g["id"],))
    db.commit()
    await call.answer()
    await call.message.edit_text(
        f'🗑 банда «{g["name"]}» распущена. касса ${m(g["bank"])} возвращена тебе.', reply_markup=MENU_KB
    )
    await notify(bot, others, f"🗑 лидер распустил банду «{g['name']}».")


# --- касса ---
def bank_view(g: dict, balance: int):
    lines = [
        f'💰 касса банды «{g["name"]}»: ${m(g["bank"])}',
        f"у тебя на руках: ${m(balance)}",
    ]
    rows = [
        [ib("внести 10%", "gang:dep:10"), ib("внести 50%", "gang:dep:50"), ib("внести всё", "gang:dep:100")]
    ]
    if g["role"] == "owner":
        rows.append(
            [ib("снять 10%", "gang:wd:10"), ib("снять 50%", "gang:wd:50"), ib("снять всё", "gang:wd:100")]
        )
    else:
        lines.append("снимать деньги из кассы может только лидер.")
    rows.append([ib("назад", "gang:menu")])
    return "\n".join(lines), InlineKeyboardMarkup(inline_keyboard=rows)


@router.callback_query(F.data == "gang:bank")
async def gang_bank(call: CallbackQuery):
    g = get_gang(call.from_user.id)
    if g is None:
        await call.answer("ты не в банде", show_alert=True)
        return
    user = get_user(call.from_user.id, call.from_user.first_name)
    text, kb = bank_view(g, user["balance"])
    await call.answer()
    await call.message.edit_text(text, reply_markup=kb)


@router.callback_query(F.data.startswith("gang:dep:"))
async def gang_deposit(call: CallbackQuery):
    uid = call.from_user.id
    g = get_gang(uid)
    pct = call.data.split(":")[2]
    if g is None or pct not in ("10", "50", "100"):
        await call.answer("так нельзя", show_alert=True)
        return
    user = get_user(uid, call.from_user.first_name)
    amount = user["balance"] * int(pct) // 100
    if amount <= 0:
        await call.answer("нечего вносить", show_alert=True)
        return
    set_field(uid, "balance", user["balance"] - amount)
    db.execute("UPDATE gangs SET bank = bank + ? WHERE id=?", (amount, g["id"]))
    db.commit()
    g["bank"] += amount
    await call.answer(f"внесено ${m(amount)}")
    text, kb = bank_view(g, user["balance"] - amount)
    await call.message.edit_text(text, reply_markup=kb)


@router.callback_query(F.data.startswith("gang:wd:"))
async def gang_withdraw(call: CallbackQuery):
    uid = call.from_user.id
    g = get_gang(uid)
    pct = call.data.split(":")[2]
    if g is None or g["role"] != "owner" or pct not in ("10", "50", "100"):
        await call.answer("снимать может только лидер", show_alert=True)
        return
    amount = g["bank"] * int(pct) // 100
    if amount <= 0:
        await call.answer("в кассе пусто", show_alert=True)
        return
    user = get_user(uid, call.from_user.first_name)
    db.execute("UPDATE gangs SET bank = bank - ? WHERE id=?", (amount, g["id"]))
    db.commit()
    set_field(uid, "balance", user["balance"] + amount)
    g["bank"] -= amount
    await call.answer(f"снято ${m(amount)}")
    text, kb = bank_view(g, user["balance"] + amount)
    await call.message.edit_text(text, reply_markup=kb)


# --- улучшение (бонус к атаке) ---
@router.callback_query(F.data == "gang:up")
async def gang_upgrade(call: CallbackQuery):
    g = get_gang(call.from_user.id)
    if g is None or g["role"] != "owner" or g["level"] >= GANG_MAX_LEVEL:
        await call.answer("улучшать нечего", show_alert=True)
        return
    cost = GANG_UPGRADE_COST[g["level"] + 1]
    if g["bank"] < cost:
        await call.answer(f"в кассе не хватает денег, нужно ${m(cost)}", show_alert=True)
        return
    db.execute("UPDATE gangs SET bank = bank - ?, level = level + 1 WHERE id=?", (cost, g["id"]))
    db.commit()
    await call.answer(f'банда улучшена до уровня {g["level"] + 1}!')
    await show_gang(call.message, call.from_user.id, edit=True)


# --- войны ---
@router.callback_query(F.data == "gang:war")
async def gang_war_list(call: CallbackQuery):
    g = get_gang(call.from_user.id)
    if g is None or g["role"] != "owner":
        await call.answer("войну объявляет лидер", show_alert=True)
        return
    now = int(time.time())
    left = g["last_war"] + WAR_COOLDOWN - now
    back = [ib("назад", "gang:menu")]
    await call.answer()
    if left > 0:
        await call.message.edit_text(
            f"⏳ банда ещё отдыхает после войны: {left // 60} мин {left % 60} сек.",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[back]),
        )
        return
    rows = db.execute(
        "SELECT g.id, g.name, g.bank, g.shield_until, COUNT(m.user_id) AS c FROM gangs g "
        "JOIN gang_members m ON m.gang_id = g.id WHERE g.id != ? GROUP BY g.id ORDER BY g.bank DESC LIMIT 10",
        (g["id"],),
    ).fetchall()
    if not rows:
        await call.message.edit_text(
            "других банд пока нет, воевать не с кем.",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[back]),
        )
        return
    buttons = []
    for gid, name, bank, shield, c in rows:
        mark = "🛡 " if shield > now else ""
        buttons.append([ib(f"{mark}{name} · {c} чел. · касса ${m(bank)}", f"gang:war:{gid}")])
    await call.message.edit_text(
        f"⚔️ на какую банду нападаем?\nпобедитель забирает {int(WAR_LOOT_RATE * 100)}% кассы проигравшего.\n"
        "🛡 — банда под защитой после недавней войны.",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=buttons + [back]),
    )


@router.callback_query(F.data.startswith("gang:war:"))
async def gang_war(call: CallbackQuery, bot: Bot):
    uid = call.from_user.id
    g = get_gang(uid)
    target_id = call.data.split(":")[2]
    if g is None or g["role"] != "owner" or not target_id.isdigit():
        await call.answer("войну объявляет лидер", show_alert=True)
        return
    target = get_gang_by_id(int(target_id))
    now = int(time.time())
    if target is None or target["id"] == g["id"]:
        await call.answer("так нельзя", show_alert=True)
        return
    if g["last_war"] + WAR_COOLDOWN > now:
        left = g["last_war"] + WAR_COOLDOWN - now
        await call.answer(f"банда отдыхает ещё {left // 60} мин", show_alert=True)
        return
    if target["shield_until"] > now:
        left = target["shield_until"] - now
        await call.answer(f"эта банда под защитой ещё {left // 60} мин", show_alert=True)
        return
    power_a, power_b = gang_power(g["id"]), gang_power(target["id"])
    if power_a + power_b == 0:
        a_wins = random.random() < 0.5
    else:
        a_wins = power_a * random.uniform(0.8, 1.2) >= power_b * random.uniform(0.8, 1.2)
    winner, loser = (g, target) if a_wins else (target, g)
    loot = int(loser["bank"] * WAR_LOOT_RATE)
    db.execute("UPDATE gangs SET bank = bank - ? WHERE id=?", (loot, loser["id"]))
    db.execute("UPDATE gangs SET bank = bank + ?, war_wins = war_wins + 1 WHERE id=?", (loot, winner["id"]))
    db.execute("UPDATE gangs SET last_war=? WHERE id=?", (now, g["id"]))
    db.execute("UPDATE gangs SET shield_until=? WHERE id=?", (now + WAR_SHIELD, target["id"]))
    db.commit()
    await call.answer()
    result = (
        f'⚔️ война «{g["name"]}» против «{target["name"]}»\n\n'
        f"сила банд: {m(power_a)} против {m(power_b)}\n"
        f'🏆 победила «{winner["name"]}» и забрала ${m(loot)} из кассы «{loser["name"]}».'
    )
    await call.message.edit_text(result, reply_markup=InlineKeyboardMarkup(inline_keyboard=[[ib("назад", "gang:menu")]]))
    attackers = [u for u, _, _ in gang_members(g["id"]) if u != uid]
    defenders = [u for u, _, _ in gang_members(target["id"])]
    await notify(bot, attackers, result)
    await notify(bot, defenders, "🚨 на вашу банду напали!\n\n" + result)


# ---------- торговля (прямой обмен между игроками) ----------
TRADES: dict = {}  # id обмена -> обмен
USER_TRADE: dict = {}  # id игрока -> id обмена
WAIT_TRADE: dict = {}  # id игрока -> что бот ждёт от него (ник или сумму)
TRADE_SEQ = itertools.count(1)


def get_trade(uid):
    tid = USER_TRADE.get(uid)
    return TRADES.get(tid) if tid is not None else None


def free_items(uid: int) -> dict:
    """Вещи, которые можно отдать (не надетые сейчас)."""
    used = Counter(get_equipment(uid).values())
    result = {}
    for item_id, qty in get_items(uid).items():
        left = qty - used.get(item_id, 0)
        if left > 0:
            result[item_id] = left
    return result


def parse_amount(text: str):
    """'5000000', '5.000.000', '5кк', '2,5млн', '1ккк' -> число или None."""
    t = text.lower().replace(" ", "").replace("\u00a0", "").replace(",", ".").replace("$", "")
    mult = 1
    for suffix, k in (("ккк", 10**9), ("млрд", 10**9), ("кк", 10**6), ("млн", 10**6), ("тыс", 10**3), ("к", 10**3)):
        if t.endswith(suffix):
            mult, t = k, t[: -len(suffix)]
            break
    if mult == 1 and re.fullmatch(r"\d{1,3}(\.\d{3})+", t):
        t = t.replace(".", "")
    if not re.fullmatch(r"\d+(\.\d+)?", t):
        return None
    return int(Decimal(t) * mult)


def find_user(ref: str):
    ref = ref.strip().lstrip("@").strip()
    if not ref:
        return None
    if ref.isdigit():
        return db.execute("SELECT user_id, name FROM users WHERE user_id=?", (int(ref),)).fetchone()
    return db.execute("SELECT user_id, name FROM users WHERE username=?", (ref.lower(),)).fetchone()


def side_lines(offer: dict) -> list:
    lines = []
    if offer["money"]:
        lines.append(f'  💵 ${m(offer["money"])}')
    for item_id, qty in offer["items"].items():
        lines.append(f"  • {ITEMS[item_id][0]} ×{qty}")
    return lines or ["  ничего"]


def trade_view(t: dict, uid: int):
    other_uid = t["b"] if uid == t["a"] else t["a"]
    oname = t["name"][other_uid]
    if t["state"] == "pending":
        if uid == t["a"]:
            return f"⏳ ждём ответа от {oname}…", InlineKeyboardMarkup(inline_keyboard=[[ib("отмена", "tr:cancel")]])
        return (
            f"🤝 {oname} предлагает тебе обмен. принять?",
            InlineKeyboardMarkup(inline_keyboard=[[ib("✅ принять", "tr:accept"), ib("❌ отклонить", "tr:decline")]]),
        )
    mine, theirs = t["offer"][uid], t["offer"][other_uid]
    lines = (
        [f"🤝 обмен с {oname}", "", "📤 ты отдаёшь:"]
        + side_lines(mine)
        + ["", f"📥 {oname} отдаёт:"]
        + side_lines(theirs)
        + [
            "",
            "ты: " + ("✅ готов" if t["ready"][uid] else "⏳ не готов"),
            f"{oname}: " + ("✅ готов" if t["ready"][other_uid] else "⏳ не готов"),
        ]
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [ib("➕ вещь", "tr:items"), ib("💵 деньги", "tr:money")],
            [ib("🧹 очистить мои дары", "tr:clear")],
            [ib("↩️ я не готов" if t["ready"][uid] else "✅ я готов", "tr:ready")],
            [ib("❌ отменить обмен", "tr:cancel")],
        ]
    )
    return "\n".join(lines), kb


async def push_trade(bot: Bot, t: dict, uid: int, new: bool = False) -> None:
    text, kb = trade_view(t, uid)
    try:
        if new or uid not in t["msg"]:
            sent = await bot.send_message(uid, text, reply_markup=kb)
            t["msg"][uid] = sent.message_id
        else:
            await bot.edit_message_text(text=text, chat_id=uid, message_id=t["msg"][uid], reply_markup=kb)
    except TelegramAPIError:
        pass


async def push_trade_all(bot: Bot, t: dict) -> None:
    for uid in (t["a"], t["b"]):
        await push_trade(bot, t, uid)


def touch_trade(t: dict, reset_ready: bool = False) -> None:
    t["last"] = time.time()
    if reset_ready:
        t["ready"] = {t["a"]: False, t["b"]: False}


async def end_trade(bot: Bot, t: dict, texts: dict) -> None:
    """Закрывает обмен и показывает каждому его итоговый текст."""
    if TRADES.pop(t["id"], None) is None:
        return
    for uid in (t["a"], t["b"]):
        USER_TRADE.pop(uid, None)
        WAIT_TRADE.pop(uid, None)
    for uid in (t["a"], t["b"]):
        text = texts[uid]
        try:
            if uid in t["msg"]:
                await bot.edit_message_text(text=text, chat_id=uid, message_id=t["msg"][uid], reply_markup=MENU_KB)
            else:
                await bot.send_message(uid, text, reply_markup=MENU_KB)
        except TelegramAPIError:
            pass


async def cancel_trade(bot: Bot, t: dict, reason: str) -> None:
    text = f"❌ обмен отменён: {reason}"
    await end_trade(bot, t, {t["a"]: text, t["b"]: text})


async def trade_watchdog(bot: Bot, tid: int) -> None:
    while True:
        await asyncio.sleep(WATCH_INTERVAL)
        t = TRADES.get(tid)
        if t is None:
            return
        limit = TRADE_REQUEST_SECONDS if t["state"] == "pending" else TRADE_IDLE_SECONDS
        if time.time() - t["last"] > limit:
            await cancel_trade(bot, t, "время вышло")
            return


# --- начало обмена: просим ник или ID ---
@router.callback_query(F.data == "trade:start")
async def trade_start(call: CallbackQuery, bot: Bot):
    uid = call.from_user.id
    get_user(uid, call.from_user.first_name)
    t = get_trade(uid)
    await call.answer()
    if t is not None:
        await push_trade(bot, t, uid, new=True)
        return
    WAIT_TRADE[uid] = {"kind": "target", "ts": time.time()}
    await call.message.edit_text(
        "🤝 с кем обмениваемся?\n"
        "напиши @username или ID игрока (он должен был запускать бота).\n\n"
        f"твой ID: {uid}",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=[[ib("отмена", "tr:waitcancel")]]),
    )


@router.callback_query(F.data == "tr:waitcancel")
async def trade_wait_cancel(call: CallbackQuery):
    WAIT_TRADE.pop(call.from_user.id, None)
    user = get_user(call.from_user.id, call.from_user.first_name)
    await call.answer()
    await call.message.edit_text(home_text(user), reply_markup=home_kb(user))


async def handle_trade_input(message: Message, bot: Bot) -> None:
    uid = message.from_user.id
    wait = WAIT_TRADE.get(uid)
    if wait is None:
        return
    if time.time() - wait["ts"] > 180:
        WAIT_TRADE.pop(uid, None)
        return
    text = (message.text or "").strip()
    if text.startswith("/"):
        return
    if wait["kind"] == "target":
        target = find_user(text)
        if target is None:
            await message.answer("игрок не найден. он должен был запускать бота. попробуй ещё раз.")
            return
        tuid, tname = target
        if tuid == uid:
            await message.answer("с самим собой обмениваться нельзя.")
            return
        if tuid in USER_TRADE:
            await message.answer("этот игрок сейчас занят другим обменом.")
            return
        WAIT_TRADE.pop(uid, None)
        tid = next(TRADE_SEQ)
        t = {
            "id": tid,
            "a": uid,
            "b": tuid,
            "name": {uid: get_user(uid, message.from_user.first_name)["name"], tuid: tname},
            "state": "pending",
            "offer": {uid: {"money": 0, "items": {}}, tuid: {"money": 0, "items": {}}},
            "ready": {uid: False, tuid: False},
            "msg": {},
            "last": time.time(),
        }
        TRADES[tid] = t
        USER_TRADE[uid] = USER_TRADE[tuid] = tid
        await push_trade(bot, t, uid, new=True)
        await push_trade(bot, t, tuid, new=True)
        if tuid not in t["msg"]:  # не удалось написать игроку
            await cancel_trade(bot, t, "игрок недоступен")
            return
        spawn(trade_watchdog(bot, tid))
        return
    # kind == "money"
    t = get_trade(uid)
    if t is None or t["id"] != wait.get("tid") or t["state"] != "active":
        WAIT_TRADE.pop(uid, None)
        return
    amount = parse_amount(text)
    if amount is None:
        await message.answer("не понял сумму. напиши, например: 5000000, 5кк или 0.")
        return
    balance = get_user(uid, message.from_user.first_name)["balance"]
    if amount > balance:
        await message.answer(f"у тебя столько нет. на счету ${m(balance)}.")
        return
    t["offer"][uid]["money"] = amount
    touch_trade(t, reset_ready=True)
    WAIT_TRADE.pop(uid, None)
    await message.answer(f"💵 в обмен добавлено ${m(amount)}.")
    await push_trade_all(bot, t)


# --- ответ на предложение ---
@router.callback_query(F.data == "tr:accept")
async def trade_accept(call: CallbackQuery, bot: Bot):
    t = get_trade(call.from_user.id)
    if t is None or t["state"] != "pending" or call.from_user.id != t["b"]:
        await call.answer("предложение уже не действует", show_alert=True)
        return
    t["state"] = "active"
    touch_trade(t, reset_ready=True)
    await call.answer()
    await push_trade_all(bot, t)


@router.callback_query(F.data == "tr:decline")
async def trade_decline(call: CallbackQuery, bot: Bot):
    t = get_trade(call.from_user.id)
    if t is None or t["state"] != "pending" or call.from_user.id != t["b"]:
        await call.answer("предложение уже не действует", show_alert=True)
        return
    await call.answer()
    await cancel_trade(bot, t, f'{t["name"][t["b"]]} отказался')


@router.callback_query(F.data == "tr:cancel")
async def trade_cancel(call: CallbackQuery, bot: Bot):
    t = get_trade(call.from_user.id)
    await call.answer()
    if t is None:
        await call.message.edit_text("обмен уже закончен.", reply_markup=MENU_KB)
        return
    await cancel_trade(bot, t, f'{t["name"][call.from_user.id]} отменил обмен')


# --- окно обмена ---
def active_trade(call: CallbackQuery):
    t = get_trade(call.from_user.id)
    return t if t is not None and t["state"] == "active" else None


async def show_picker(call: CallbackQuery, t: dict) -> None:
    uid = call.from_user.id
    offered = t["offer"][uid]["items"]
    rows = []
    for item_id, qty in free_items(uid).items():
        left = qty - offered.get(item_id, 0)
        if left > 0:
            rows.append([ib(f"{item_label(item_id)} ×{left}", f"tr:add:{item_id}")])
    text = "➕ какую вещь отдаёшь? (надетые вещи тут не показываются)"
    if not rows:
        text = "больше нечего добавить. надетые вещи сначала сними в «дом → экипировка»."
    rows.append([ib("назад к обмену", "tr:win")])
    await call.message.edit_text(text, reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


@router.callback_query(F.data == "tr:items")
async def trade_items(call: CallbackQuery):
    t = active_trade(call)
    if t is None:
        await call.answer("обмен не активен", show_alert=True)
        return
    await call.answer()
    await show_picker(call, t)


@router.callback_query(F.data.startswith("tr:add:"))
async def trade_add(call: CallbackQuery, bot: Bot):
    t = active_trade(call)
    uid = call.from_user.id
    item_id = call.data.split(":", 2)[2]
    if t is None or item_id not in ITEMS:
        await call.answer("обмен не активен", show_alert=True)
        return
    offered = t["offer"][uid]["items"]
    if free_items(uid).get(item_id, 0) - offered.get(item_id, 0) <= 0:
        await call.answer("больше таких вещей нет", show_alert=True)
        return
    offered[item_id] = offered.get(item_id, 0) + 1
    touch_trade(t, reset_ready=True)
    await call.answer(f"добавлено: {ITEMS[item_id][0]}")
    await show_picker(call, t)
    other = t["b"] if uid == t["a"] else t["a"]
    await push_trade(bot, t, other)


@router.callback_query(F.data == "tr:win")
async def trade_window(call: CallbackQuery, bot: Bot):
    t = active_trade(call)
    await call.answer()
    if t is not None:
        await push_trade(bot, t, call.from_user.id)


@router.callback_query(F.data == "tr:money")
async def trade_money(call: CallbackQuery):
    t = active_trade(call)
    if t is None:
        await call.answer("обмен не активен", show_alert=True)
        return
    WAIT_TRADE[call.from_user.id] = {"kind": "money", "tid": t["id"], "ts": time.time()}
    await call.answer()
    await call.message.answer(
        "💵 сколько денег отдаёшь? напиши сумму, например: 5000000 или 5кк. 0 — убрать деньги."
    )


@router.callback_query(F.data == "tr:clear")
async def trade_clear(call: CallbackQuery, bot: Bot):
    t = active_trade(call)
    if t is None:
        await call.answer("обмен не активен", show_alert=True)
        return
    t["offer"][call.from_user.id] = {"money": 0, "items": {}}
    touch_trade(t, reset_ready=True)
    await call.answer("очищено")
    await push_trade_all(bot, t)


@router.callback_query(F.data == "tr:ready")
async def trade_ready(call: CallbackQuery, bot: Bot):
    t = active_trade(call)
    uid = call.from_user.id
    if t is None:
        await call.answer("обмен не активен", show_alert=True)
        return
    t["ready"][uid] = not t["ready"][uid]
    touch_trade(t)
    await call.answer()
    if t["ready"][t["a"]] and t["ready"][t["b"]]:
        await execute_trade(bot, t)
    else:
        await push_trade_all(bot, t)


async def execute_trade(bot: Bot, t: dict) -> None:
    a, b = t["a"], t["b"]
    problems = []
    if all(not t["offer"][u]["money"] and not t["offer"][u]["items"] for u in (a, b)):
        problems.append("обмен пустой, добавьте вещи или деньги")
    for uid in (a, b):
        offer = t["offer"][uid]
        row = db.execute("SELECT balance FROM users WHERE user_id=?", (uid,)).fetchone()
        if offer["money"] > (row[0] if row else 0):
            problems.append(f'у {t["name"][uid]} не хватает денег')
        free = free_items(uid)
        for item_id, qty in offer["items"].items():
            if free.get(item_id, 0) < qty:
                problems.append(f'у {t["name"][uid]} нет {ITEMS[item_id][0]} ×{qty}')
    if not problems:
        try:
            for giver, taker in ((a, b), (b, a)):
                offer = t["offer"][giver]
                if offer["money"]:
                    cur = db.execute(
                        "UPDATE users SET balance = balance - ? WHERE user_id=? AND balance >= ?",
                        (offer["money"], giver, offer["money"]),
                    )
                    if cur.rowcount != 1:
                        raise ValueError("money")
                    db.execute("UPDATE users SET balance = balance + ? WHERE user_id=?", (offer["money"], taker))
                for item_id, qty in offer["items"].items():
                    cur = db.execute(
                        "UPDATE items SET qty = qty - ? WHERE user_id=? AND item_id=? AND qty >= ?",
                        (qty, giver, item_id, qty),
                    )
                    if cur.rowcount != 1:
                        raise ValueError("item")
                    db.execute(
                        "INSERT INTO items (user_id, item_id, qty) VALUES (?,?,?) "
                        "ON CONFLICT(user_id, item_id) DO UPDATE SET qty = qty + ?",
                        (taker, item_id, qty, qty),
                    )
            db.commit()
        except ValueError:
            db.rollback()
            problems.append("что-то изменилось во время обмена")
    if problems:
        touch_trade(t, reset_ready=True)
        await notify(bot, [a, b], "⚠️ обмен не прошёл: " + "; ".join(problems) + ". поправьте предложение.", force=True)
        await push_trade_all(bot, t)
        return
    texts = {}
    for uid, other_uid in ((a, b), (b, a)):
        texts[uid] = "\n".join(
            ["✅ обмен завершён!", "", "ты отдал:"]
            + side_lines(t["offer"][uid])
            + ["", "ты получил:"]
            + side_lines(t["offer"][other_uid])
        )
    await end_trade(bot, t, texts)


# ---------- помощь ----------
def fmt_pause(seconds: int) -> str:
    return f"{seconds // 60} мин" if seconds >= 60 else f"{seconds} сек"


def help_basics() -> str:
    return (
        "🎮 основы\n\n"
        f"ты начинаешь в городе {START_CITY.upper()} с $0.\n"
        "деньги приходят с работы, бизнеса, боёв и ежедневного бонуса "
        f"(${m(DAILY_BONUS)}: донат → ежедневный бонус).\n"
        "тратишь их в магазине, на дом, бизнес, банду и в казино.\n\n"
        f"🗺 в игре {len(CITIES)} города: {', '.join(CITIES)}. летай между ними через «карту». "
        "в каждом свои магазины и цены.\n"
        f"🎰 казино есть только в городе {CASINO_CITY}.\n"
        "🏆 «топ» показывает лучших по деньгам, победам, друзьям и бандам.\n"
        "⚙️ в настройках можно сменить имя, выключить уведомления или сбросить прогресс."
    )


def help_work() -> str:
    jobs = "\n".join(
        f"• {name}: ${m(low)}–${m(high)}, пауза {fmt_pause(pause)}"
        for name, (low, high, pause) in JOBS.items()
    )
    shops = "\n".join(
        f"• {name} ({city}): ${m(price)}" for name, city, price in BUSINESSES.values()
    )
    return (
        "💼 работа и бизнес\n\n"
        "работа: нажимаешь кнопку, получаешь деньги, потом нужна пауза.\n"
        f"{jobs}\n\n"
        "🏢 бизнес покупается в своём городе, у игрока он один:\n"
        f"{shops}\n\n"
        "бизнес приносит деньги, пока на складе есть сырьё. деньги копятся на счету бизнеса, "
        "забираешь их кнопкой «снять деньги». "
        f"сырьё заказывается в «склад», доставка {DELIVERY_MINUTES} мин. "
        f"в «управление» бизнес улучшается до {BIZ_MAX_LEVEL} уровня."
    )


def help_fight() -> str:
    return (
        "🥊 бои («работа» → «блок»)\n\n"
        f"бот ищет живого соперника до {QUEUE_SECONDS} сек. не нашёл — выходит бот.\n"
        f"у каждого {m(START_HP)} HP. ходы по очереди: ты бьёшь, потом защищаешься.\n"
        "• бьющий выбирает руку (левую или правую) и часть тела: верх головы, лицо, тело или ноги\n"
        "• защищающийся выбирает, какую часть тела прикрыть\n"
        "• угадал — урон 0, иначе урон = атака × (1 − защита / 1000)\n\n"
        f"на ход даётся {ROUND_SECONDS} сек. не успел — ход случайный, "
        f"{AFK_LIMIT} пропуска подряд — поражение.\n"
        f"за победу: ${m(BLOCK_REWARD[0])}–${m(BLOCK_REWARD[1])}, победы идут в топ.\n\n"
        f"атаку даёт оружие в руках (кулак: {BASE_ATTACK}), защиту — одежда на голове, лице, теле и ногах. "
        "бонус банды добавляется к атаке."
    )


def help_items() -> str:
    return (
        "👕 вещи и дом\n\n"
        "🛒 магазин: одежда (защита) и оружие (атака). товары и цены зависят от города, "
        "купить можно только там, где стоишь.\n"
        "🎽 «дом» → «экипировка»: надень вещи в слоты: две руки, голова, лицо, тело, ноги.\n"
        "📦 «дом» → «хранилище»: всё, что у тебя есть.\n\n"
        "🏠 в магазине домов каждого города по 6 домов, иметь можно только один. "
        f"дом становится фоном персонажа. продать его можно за {int(HOME_SELL_RATE * 100)}% цены, "
        "потом купить другой."
    )


def help_gang() -> str:
    first, last = GANG_ATTACK_BONUS[1], GANG_ATTACK_BONUS[GANG_MAX_LEVEL]
    return (
        "🏴 банды («работа» → «банда»)\n\n"
        f"создать банду стоит ${m(GANG_CREATE_COST)}, в ней до {GANG_MAX_MEMBERS} человек. "
        "в банде можно быть только одной.\n"
        f"• бонус к атаке в боях: от +{first}% до +{last}%, растёт с уровнем банды\n"
        "• общая касса: вносят все, снимает и улучшает банду лидер\n"
        "• войны: лидер нападает на другую банду, побеждает та, у которой участники сильнее "
        f"(с долей удачи). победитель забирает {int(WAR_LOOT_RATE * 100)}% кассы проигравшего. "
        f"нападать можно раз в {fmt_pause(WAR_COOLDOWN)}\n"
        "• топ банд — во вкладке «🏴 банды» в «топ»"
    )


def help_trade() -> str:
    return (
        "🤝 торговля («дом» → «торговля»)\n\n"
        "обмен вещами и деньгами с конкретным игроком, без комиссии.\n"
        "1. напиши @username или ID игрока (он должен был запускать бота)\n"
        "2. он принимает предложение\n"
        "3. каждый добавляет вещи и деньги (сумму пиши так: 5000000 или 5кк)\n"
        "4. когда оба нажали «я готов», обмен проходит\n\n"
        "надетые вещи отдать нельзя, сними их в экипировке. "
        "деньги можно просто подарить: ничего не клади взамен. V-coin передавать нельзя."
    )


def help_ref() -> str:
    text = (
        "👥 рефка и V-coin\n\n"
        "«рефка» даёт личную ссылку. за каждого нового игрока по ней ты получаешь "
        f"${m(REF_BONUS_MONEY)} и {REF_BONUS_VCOIN} V-coin."
    )
    if REF_NEW_PLAYER_MONEY:
        text += f" друг получает ${m(REF_NEW_PLAYER_MONEY)}."
    text += f"\n\n💎 V-coin меняются на деньги в «донат»: 1 V-coin = ${m(VCOIN_RATE)}."
    return text


HELP_TOPICS = {
    "basics": ("🎮 основы", help_basics),
    "work": ("💼 работа и бизнес", help_work),
    "fight": ("🥊 бои", help_fight),
    "items": ("👕 вещи и дом", help_items),
    "gang": ("🏴 банды", help_gang),
    "trade": ("🤝 торговля", help_trade),
    "ref": ("👥 рефка и V-coin", help_ref),
}


def help_root_view():
    keys = list(HELP_TOPICS)
    rows = []
    for i in range(0, len(keys), 2):
        rows.append([ib(HELP_TOPICS[k][0], f"help:{k}") for k in keys[i : i + 2]])
    if SUPPORT_CONTACT:
        rows.append(
            [InlineKeyboardButton(text="✉️ написать админу", url=f"https://t.me/{SUPPORT_CONTACT.lstrip('@')}")]
        )
    rows.append(MENU_ROW)
    return "ℹ️ помощь\nвыбери, про что рассказать:", InlineKeyboardMarkup(inline_keyboard=rows)


@router.message(F.text == "помощь")
async def open_help(message: Message):
    text, kb = help_root_view()
    await message.answer(text, reply_markup=kb)


@router.callback_query(F.data == "help:root")
async def help_root(call: CallbackQuery):
    text, kb = help_root_view()
    await call.answer()
    await call.message.edit_text(text, reply_markup=kb)


@router.callback_query(F.data.startswith("help:"))
async def help_topic(call: CallbackQuery):
    key = call.data.split(":", 1)[1]
    if key not in HELP_TOPICS:
        await call.answer()
        return
    await call.answer()
    await call.message.edit_text(
        HELP_TOPICS[key][1](),
        reply_markup=InlineKeyboardMarkup(inline_keyboard=[[ib("назад к помощи", "help:root")], MENU_ROW]),
    )


# ---------- настройки ----------
WAIT_RENAME: dict = {}  # id игрока -> когда начал вводить новое имя
NAME_RE = re.compile(r"^[\w ]{2,20}$")


def settings_view(uid: int, user: dict):
    row = db.execute("SELECT notify, name_custom FROM users WHERE user_id=?", (uid,)).fetchone()
    notify_on, custom = (row[0], row[1]) if row else (1, 0)
    text = "\n".join(
        [
            "⚙️ настройки",
            "",
            f'👤 имя: {user["name"]}' + (" (своё)" if custom else " (из Telegram)"),
            f"🆔 твой ID: {uid}",
            "🔔 уведомления: " + ("включены" if notify_on else "выключены"),
        ]
    )
    rows = [[ib("✏️ сменить имя", "set:name")]]
    if custom:
        rows.append([ib("↩️ вернуть имя из Telegram", "set:name:tg")])
    rows.append([ib("🔔 уведомления: " + ("выключить" if notify_on else "включить"), "set:notify")])
    rows.append([ib("🗑 сбросить прогресс", "set:reset")])
    rows.append(MENU_ROW)
    return text, InlineKeyboardMarkup(inline_keyboard=rows)


@router.message(F.text == "⚙️")
async def open_settings(message: Message):
    user = get_user(message.from_user.id, message.from_user.first_name)
    text, kb = settings_view(message.from_user.id, user)
    await message.answer(text, reply_markup=kb)


@router.callback_query(F.data == "set:menu")
async def settings_menu(call: CallbackQuery):
    WAIT_RENAME.pop(call.from_user.id, None)
    user = get_user(call.from_user.id, call.from_user.first_name)
    text, kb = settings_view(call.from_user.id, user)
    await call.answer()
    await call.message.edit_text(text, reply_markup=kb)


@router.callback_query(F.data == "set:notify")
async def settings_notify(call: CallbackQuery):
    uid = call.from_user.id
    user = get_user(uid, call.from_user.first_name)
    db.execute("UPDATE users SET notify = 1 - COALESCE(notify, 1) WHERE user_id=?", (uid,))
    db.commit()
    text, kb = settings_view(uid, user)
    await call.answer()
    await call.message.edit_text(text, reply_markup=kb)


@router.callback_query(F.data == "set:name")
async def settings_name(call: CallbackQuery):
    get_user(call.from_user.id, call.from_user.first_name)
    WAIT_RENAME[call.from_user.id] = time.time()
    await call.answer()
    await call.message.edit_text(
        "✍️ напиши новое имя одним сообщением.\n2–20 символов: буквы, цифры, пробелы.",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=[[ib("отмена", "set:menu")]]),
    )


@router.callback_query(F.data == "set:name:tg")
async def settings_name_tg(call: CallbackQuery):
    uid = call.from_user.id
    get_user(uid, call.from_user.first_name)
    db.execute("UPDATE users SET name=?, name_custom=0 WHERE user_id=?", (call.from_user.first_name, uid))
    db.commit()
    user = get_user(uid, call.from_user.first_name)
    text, kb = settings_view(uid, user)
    await call.answer("имя возвращено")
    await call.message.edit_text(text, reply_markup=kb)


async def handle_rename(message: Message) -> None:
    uid = message.from_user.id
    started = WAIT_RENAME.get(uid)
    if started is None:
        return
    if time.time() - started > 180:
        WAIT_RENAME.pop(uid, None)
        return
    text = (message.text or "").strip()
    if text.startswith("/"):
        return
    if not NAME_RE.match(text):
        await message.answer("имя: 2–20 символов, буквы, цифры и пробелы. попробуй ещё раз.")
        return
    get_user(uid, message.from_user.first_name)
    db.execute("UPDATE users SET name=?, name_custom=1 WHERE user_id=?", (text, uid))
    db.commit()
    WAIT_RENAME.pop(uid, None)
    user = get_user(uid, message.from_user.first_name)
    settings_text, kb = settings_view(uid, user)
    await message.answer(f"✅ теперь тебя зовут {text}.\n\n" + settings_text, reply_markup=kb)


# --- сброс прогресса ---
def reset_blocker(uid: int):
    """Почему нельзя сбросить прогресс прямо сейчас (или None)."""
    if get_fight(uid) is not None or uid in QUEUE:
        return "сначала закончи бой или отмени поиск соперника."
    if get_trade(uid) is not None:
        return "сначала закончи или отмени обмен."
    gang = get_gang(uid)
    if gang is not None and gang["role"] == "owner":
        return f'ты лидер банды «{gang["name"]}». сначала распусти её.'
    return None


@router.callback_query(F.data == "set:reset")
async def settings_reset_ask(call: CallbackQuery):
    uid = call.from_user.id
    get_user(uid, call.from_user.first_name)
    reason = reset_blocker(uid)
    if reason:
        await call.answer(reason, show_alert=True)
        return
    await call.answer()
    await call.message.edit_text(
        "⚠️ сбросить прогресс?\n\n"
        f"пропадёт всё: деньги, V-coin, вещи, дом, бизнес, победы, ты выйдешь из банды "
        f"и вернёшься в {START_CITY.upper()} с $0.\n"
        "это нельзя отменить.",
        reply_markup=InlineKeyboardMarkup(
            inline_keyboard=[[ib("да, удалить всё", "set:reset:yes")], [ib("назад", "set:menu")]]
        ),
    )


@router.callback_query(F.data == "set:reset:yes")
async def settings_reset(call: CallbackQuery):
    uid = call.from_user.id
    user = get_user(uid, call.from_user.first_name)
    reason = reset_blocker(uid)
    if reason:
        await call.answer(reason, show_alert=True)
        return
    for table in ("items", "equipment", "cooldowns", "business", "gang_members"):
        db.execute(f"DELETE FROM {table} WHERE user_id=?", (uid,))
    # дату ежедневного бонуса не трогаем, чтобы его нельзя было брать повторно
    db.execute(
        "UPDATE users SET city=?, balance=0, home=NULL, vcoin=0, wins=0 WHERE user_id=?",
        (START_CITY, uid),
    )
    db.commit()
    user = get_user(uid, call.from_user.first_name)
    await call.answer()
    await call.message.edit_text("🗑 прогресс удалён. начинаем с чистого листа!")
    await send_main(call.message, user, uid)


# ---------- ввод текста: название банды, ник/сумма для обмена (последний обработчик текста) ----------
@router.message(F.text)
async def catch_text(message: Message, bot: Bot):
    uid = message.from_user.id
    if uid in WAIT_TRADE:
        await handle_trade_input(message, bot)
        return
    if uid in WAIT_RENAME:
        await handle_rename(message)
        return
    started = WAIT_NAME.get(uid)
    if started is None:
        return
    if time.time() - started > 180:
        WAIT_NAME.pop(uid, None)
        return
    text = (message.text or "").strip()
    if text.startswith("/"):
        return
    if not GANG_NAME_RE.match(text):
        await message.answer("название: 3–20 символов, буквы, цифры и пробелы. попробуй ещё раз.")
        return
    user = get_user(uid, message.from_user.first_name)
    if get_gang(uid):
        WAIT_NAME.pop(uid, None)
        return
    if user["balance"] < GANG_CREATE_COST:
        WAIT_NAME.pop(uid, None)
        await message.answer(f"не хватает денег, нужно ${m(GANG_CREATE_COST)}.")
        return
    if db.execute("SELECT 1 FROM gangs WHERE name_key=?", (text.lower(),)).fetchone():
        await message.answer("такое название уже занято, придумай другое.")
        return
    now = int(time.time())
    cur = db.execute(
        "INSERT INTO gangs (name, name_key, owner_id, bank, level, war_wins, last_war, shield_until, created_ts) "
        "VALUES (?,?,?,0,1,0,0,0,?)",
        (text, text.lower(), uid, now),
    )
    db.execute(
        "INSERT INTO gang_members (user_id, gang_id, role, joined_ts) VALUES (?,?,'owner',?)",
        (uid, cur.lastrowid, now),
    )
    db.commit()
    set_field(uid, "balance", user["balance"] - GANG_CREATE_COST)
    WAIT_NAME.pop(uid, None)
    await message.answer(f"🏴 банда «{text}» создана!")
    await show_gang(message, uid, edit=False)


async def main():
    if "ВСТАВЬ" in TOKEN:
        print("Сначала вставь токен бота в строку TOKEN в начале файла bot.py")
        return
    bot = Bot(TOKEN)
    dp = Dispatcher()
    dp.include_router(router)
    print("Бот запущен")
    await dp.start_polling(bot)


if __name__ == "__main__":
    asyncio.run(main())
