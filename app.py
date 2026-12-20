# language: Python, file: app.py, runtime: Python 3.12
import os, sys, json, re, time, threading, subprocess
from collections import deque
from flask import Flask, request, jsonify, send_from_directory

app = Flask(__name__)
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
BOT_FILE = os.path.join(BASE_DIR, "bot_run.py")
LOG_FILE = os.path.join(BASE_DIR, "bot_run.log")

BOT_SCRIPT = r'''
import asyncio, time, json, os, re, io, random, traceback, colorsys, aiohttp, threading
from collections import defaultdict, deque
from datetime import datetime, timedelta, timezone
import discord
from discord.ext import commands, tasks

# ==================================================================
# FOUNDATION — env driven, no hardcoded ids
# ==================================================================
BOT_TOKENS = os.environ.get("BOT_TOKENS", "").strip()
if BOT_TOKENS.startswith("["):
    try: BOT_TOKENS = json.loads(BOT_TOKENS)
    except Exception: BOT_TOKENS = [BOT_TOKENS]
elif BOT_TOKENS:
    BOT_TOKENS = [BOT_TOKENS]
else:
    BOT_TOKENS = []

OWNER_ID = int(os.environ.get("OWNER_ID", "0") or "0")

CYAN = 0x00FFFF; GOLD = 0xF5C451; INK = 0x0E0F14
RED = 0xEF4444; GREEN = 0x34D399; BLURPLE = 0x5865F2
BRAND = "Mortal Gods Menu"

START_TIME = time.time()
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
STATE_FILE = os.path.join(BASE_DIR, "antinuke_state.json")
PREFIX = "!"

BOOT_CHANNEL_ID = int(os.environ.get("BOOT_CHANNEL_ID", "0") or "0")

LIMITS = {
    "channel_delete": 5, "channel_create": 5, "role_delete": 3, "role_create": 3,
    "ban": 5, "kick": 5, "webhook_create": 3, "bot_add": 1,
    "role_escalation": 1, "integration_create": 1, "emoji_delete": 5,
    "sticker_delete": 5, "guild_update": 1, "unban": 3, "mass_role": 1,
    "thread_delete": 5, "thread_create": 5, "invite_create": 5, "invite_delete": 5,
    "scheduled_event_create": 3, "scheduled_event_delete": 3, "overwrite_update": 5,
    "role_perm_update": 3, "channel_perm_update": 3, "guild_vanity": 1,
}
WINDOW = 5; LONG_WINDOW = 3600; LONG_LIMIT = 20
BETRAY_WINDOW = 12*3600; BETRAY_LIMIT = 2
MENTION_WINDOW = 12*3600; MENTION_LIMIT = 5
FRESH_SECS = 10
AUTOMOD_WINDOW = 10; AUTOMOD_MSG_LIMIT = 6
AUTOMOD_TIMEOUT_MIN = 10; AUTOMOD_ESCALATE = 3; DEFAULT_MUTE_STRIKES = 3

DANGEROUS = {
    "administrator","manage_guild","manage_roles","manage_channels",
    "ban_members","kick_members","manage_webhooks","mention_everyone",
    "manage_messages","manage_nicknames","manage_emojis","manage_threads",
    "manage_events","view_audit_log","moderate_members",
}

# ==================================================================
# STATE STORES
# ==================================================================
action_times = defaultdict(lambda: defaultdict(deque))
betray_times = defaultdict(lambda: defaultdict(lambda: defaultdict(deque)))
betray_total = defaultdict(lambda: defaultdict(deque))
mention_times = defaultdict(lambda: defaultdict(deque))
whitelist = defaultdict(set)
trusted = defaultdict(set)
trusted_admin = defaultdict(set)
blacklist = defaultdict(set)
lockdown_guilds = set()
automod_msgs = defaultdict(lambda: defaultdict(deque))
automod_strikes = defaultdict(lambda: defaultdict(int))
pending_unmutes = {}
autounmute_list = defaultdict(set)
warns = defaultdict(lambda: defaultdict(list))
notes = defaultdict(lambda: defaultdict(list))
cases = defaultdict(list)
case_counter = defaultdict(int)
farewell = defaultdict(lambda: {"channel": None, "message": "{user} just left {guild}."})
welcome = defaultdict(lambda: {"channel": None, "message": "Welcome {mention} to {guild}!"})
autorole = defaultdict(lambda: {"role": None})
autorole_bots = defaultdict(lambda: {"role": None})
auto_nickname = defaultdict(lambda: {"template": None})
giveaways = defaultdict(dict)
badwords = defaultdict(set)
automod_cfg = defaultdict(lambda: {
    "anti_invite": True, "anti_link": False, "anti_caps": True,
    "anti_spam": True, "anti_mention": True, "anti_zalgo": True,
    "punishment": "timeout", "mute_strikes": DEFAULT_MUTE_STRIKES,
    "whitelist": set(), "exempt_roles": set(),
})
log_channels = defaultdict(dict)
tags = defaultdict(dict)
polls = defaultdict(dict)
tickets = defaultdict(dict)
ticket_counter = defaultdict(int)
reminders = defaultdict(list)
balances = defaultdict(lambda: defaultdict(int))
_snipe = {}; _editsnipe = {}
_raid_mode = defaultdict(bool)
_join_times = defaultdict(lambda: defaultdict(deque))
_snapshot_data = {}

# ==================================================================
# BOT INIT
# ==================================================================
_intents = discord.Intents.default()
_intents.message_content = True
_intents.members = True
_intents.guilds = True
_intents.messages = True
bot = commands.Bot(command_prefix=lambda m, _: PREFIX, intents=_intents)
bot.remove_command("help")

# ==================================================================
# HELPERS
# ==================================================================
def clog(m): print(f"[ANTINUKE] {m}", flush=True)

def prune_dq(dq, w):
    now = time.time()
    while dq and dq[0] < now - w: dq.popleft()

def fresh(e):
    return (datetime.utcnow() - e.created_at.replace(tzinfo=None)).total_seconds() <= FRESH_SECS

def _ordinal(n):
    return f"{n}{'th' if 10 <= n % 100 <= 20 else {1:'st',2:'nd',3:'rd'}.get(n%10,'th')}"

def parse_duration(s):
    if not s: return None
    m = re.match(r"^(\d+)([smhd])$", s.lower())
    if m: return int(m.group(1)) * {"s":1,"m":60,"h":3600,"d":86400}[m.group(2)]
    m = re.match(r"^(\d+)([smhd])(\d+)([smhd])$", s.lower())
    if m:
        return (int(m.group(1))*{"s":1,"m":60,"h":3600,"d":86400}[m.group(2)] +
                int(m.group(3))*{"s":1,"m":60,"h":3600,"d":86400}[m.group(4)])
    return None

def fmt_duration(sec):
    sec = int(sec)
    d, r = divmod(sec, 86400); h, r = divmod(r, 3600); m, s = divmod(r, 60)
    p = []
    if d: p.append(f"{d}d")
    if h: p.append(f"{h}h")
    if m: p.append(f"{m}m")
    if s or not p: p.append(f"{s}s")
    return " ".join(p)

def make_embed(title=None, desc=None, color=CYAN, footer=True, thumb=None):
    e = discord.Embed(color=color)
    if title: e.title = title
    if desc: e.description = desc
    if thumb: e.set_thumbnail(url=thumb)
    if footer: e.set_footer(text=f"{BRAND} · mortal gods")
    return e

def ok_embed(d): return make_embed(desc=f"> {d}", color=CYAN)
def gold_embed(d): return make_embed(desc=f"> {d}", color=GOLD)
def err_embed(d): return make_embed(desc=f"> {d}", color=INK)

def can_mod(g, mod, target):
    if mod.id == g.owner_id: return True
    if target.id == g.owner_id: return False
    return mod.top_role > target.top_role

def _boot_embed():
    return make_embed(
        "𓆩 𝐌ᴏʀᴛᴀʟ 𝐆ᴏᴅs 𝐁ᴏᴛ 𓆪",
        "*ᴛʜᴇ ᴇᴛᴇʀɴᴀʟ ɢᴜᴀʀᴅɪᴀɴ ᴏꜰ 𝐌ᴏʀᴛᴀʟ 𝐆ᴏᴅs*\n\n"
        "✦ ᴘʀᴇꜱᴇɴᴄᴇ  ┊ ᴏɴʟɪɴᴇ\n"
        "✦ ɪᴅᴇɴᴛɪᴛʏ  ┊ 𝐌ᴏʀᴛᴀʟ 𝐆ᴏᴅs\n"
        "✦ ᴛɪᴛʟᴇ  ┊ ᴇᴛᴇʀɴᴀʟ ɢᴜᴀʀᴅɪᴀɴ\n\n"
        f"❖ **ᴜᴘᴛɪᴍᴇ** ⏱ | `{fmt_duration(time.time()-START_TIME)}`",
        color=CYAN, footer=False,
    )

# ==================================================================
# PERSISTENCE
# ==================================================================
def save_state():
    try:
        d = {
            "nuke": {str(g): {a: list(dd) for a, dd in acts.items()} for g, acts in action_times.items()},
            "betray": {str(g): {str(u): {a: list(dd) for a, dd in acts.items()} for u, acts in us.items()} for g, us in betray_times.items()},
            "betray_total": {str(g): {str(u): list(dd) for u, dd in us.items()} for g, us in betray_total.items()},
            "mention": {str(g): {str(u): list(dd) for u, dd in us.items()} for g, us in mention_times.items()},
            "wl": {str(g): list(s) for g, s in whitelist.items()},
            "trusted": {str(g): list(s) for g, s in trusted.items()},
            "trusted_admin": {str(g): list(s) for g, s in trusted_admin.items()},
            "blacklist": {str(g): list(s) for g, s in blacklist.items()},
            "strikes": {str(g): {str(u): n for u, n in us.items()} for g, us in automod_strikes.items()},
            "unmutes": {f"{g}:{u}": ts for (g, u), ts in pending_unmutes.items()},
            "autounmute": {str(g): list(s) for g, s in autounmute_list.items()},
            "warns": {str(g): {str(u): v for u, v in us.items()} for g, us in warns.items()},
            "notes": {str(g): {str(u): v for u, v in us.items()} for g, us in notes.items()},
            "cases": {str(g): v for g, v in cases.items()},
            "case_counter": {str(g): n for g, n in case_counter.items()},
            "lockdown": list(lockdown_guilds),
            "farewell": {str(g): v for g, v in farewell.items()},
            "welcome": {str(g): v for g, v in welcome.items()},
            "autorole": {str(g): v for g, v in autorole.items()},
            "autorole_bots": {str(g): v for g, v in autorole_bots.items()},
            "auto_nickname": {str(g): v for g, v in auto_nickname.items()},
            "giveaways": {str(g): {str(m): v for m, v in ms.items()} for g, ms in giveaways.items()},
            "badwords": {str(g): list(s) for g, s in badwords.items()},
            "automod_cfg": {str(g): {k: (list(v) if isinstance(v, set) else v) for k, v in cfg.items()} for g, cfg in automod_cfg.items()},
            "log_channels": {str(g): dict(v) for g, v in log_channels.items()},
            "tags": {str(g): dict(v) for g, v in tags.items()},
            "polls": {str(g): dict(v) for g, v in polls.items()},
            "tickets": {str(g): dict(v) for g, v in tickets.items()},
            "ticket_counter": {str(g): n for g, n in ticket_counter.items()},
            "reminders": {str(g): v for g, v in reminders.items()},
            "balances": {str(g): dict(v) for g, v in balances.items()},
            "prefix": PREFIX,
        }
        with open(STATE_FILE, "w") as f: json.dump(d, f)
    except Exception as e: clog(f"save fail {e}")

def load_state():
    global PREFIX
    if not os.path.exists(STATE_FILE): return
    try:
        d = json.load(open(STATE_FILE))
        for g, acts in d.get("nuke", {}).items():
            for a, ts in acts.items(): action_times[int(g)][a].extend(ts)
        for g, us in d.get("betray", {}).items():
            for u, acts in us.items():
                for a, ts in acts.items(): betray_times[int(g)][int(u)][a].extend(ts)
        for g, us in d.get("betray_total", {}).items():
            for u, ts in us.items(): betray_total[int(g)][int(u)].extend(ts)
        for g, us in d.get("mention", {}).items():
            for u, ts in us.items(): mention_times[int(g)][int(u)].extend(ts)
        for g, ids in d.get("wl", {}).items(): whitelist[int(g)].update(ids)
        for g, ids in d.get("trusted", {}).items(): trusted[int(g)].update(ids)
        for g, ids in d.get("trusted_admin", {}).items(): trusted_admin[int(g)].update(ids)
        for g, ids in d.get("blacklist", {}).items(): blacklist[int(g)].update(ids)
        for g, us in d.get("strikes", {}).items():
            for u, n in us.items(): automod_strikes[int(g)][int(u)] = n
        for k, ts in d.get("unmutes", {}).items():
            g, u = k.split(":"); pending_unmutes[(int(g), int(u))] = ts
        for g, ids in d.get("autounmute", {}).items(): autounmute_list[int(g)].update(ids)
        for g, us in d.get("warns", {}).items():
            for u, v in us.items(): warns[int(g)][int(u)] = v
        for g, us in d.get("notes", {}).items():
            for u, v in us.items(): notes[int(g)][int(u)] = v
        for g, v in d.get("cases", {}).items(): cases[int(g)] = v
        for g, n in d.get("case_counter", {}).items(): case_counter[int(g)] = n
        lockdown_guilds.update(d.get("lockdown", []))
        for g, v in d.get("farewell", {}).items(): farewell[int(g)] = v
        for g, v in d.get("welcome", {}).items(): welcome[int(g)] = v
        for g, v in d.get("autorole", {}).items(): autorole[int(g)] = v
        for g, v in d.get("autorole_bots", {}).items(): autorole_bots[int(g)] = v
        for g, v in d.get("auto_nickname", {}).items(): auto_nickname[int(g)] = v
        for g, ms in d.get("giveaways", {}).items():
            for m, v in ms.items(): giveaways[int(g)][int(m)] = v
        for g, ids in d.get("badwords", {}).items(): badwords[int(g)].update(ids)
        for g, cfg in d.get("automod_cfg", {}).items():
            for k, v in cfg.items():
                if k in ("whitelist", "exempt_roles"): automod_cfg[int(g)][k] = set(v)
                else: automod_cfg[int(g)][k] = v
        for g, v in d.get("log_channels", {}).items(): log_channels[int(g)] = v
        for g, v in d.get("tags", {}).items(): tags[int(g)] = v
        for g, v in d.get("polls", {}).items(): polls[int(g)] = v
        for g, v in d.get("tickets", {}).items(): tickets[int(g)] = v
        for g, n in d.get("ticket_counter", {}).items(): ticket_counter[int(g)] = n
        for g, v in d.get("reminders", {}).items(): reminders[int(g)] = v
        for g, v in d.get("balances", {}).items(): balances[int(g)] = defaultdict(int, v)
        PREFIX = d.get("prefix", "!")
    except Exception as e: clog(f"load fail {e}")

# ==================================================================
# TIER SETS — 133 COMMANDS
# ==================================================================
PUBLIC_COMMANDS = {"ping","uptime","serverinfo","userinfo","roleinfo","channelinfo","avatar",
    "userbanner","servericon","serverbanner","membercount","rolecount","emojiinfo","boosters",
    "invites","permissions","id","time","botinfo","guildid","userid","channelid","roleid",
    "serverowner","botstatus","about","version","help","modules","support"}
TRUSTED_COMMANDS = {"kick","ban","unban","softban","tempban","banlist","timeout","mute","unmute",
    "autounmute","autounmutelist","noautounmute","warn","warnings","warnadd","warnremove","warnlist",
    "warnclear","cases","caseview","casedelete","history","note","notes","noteadd","noteremove",
    "notelist","noteclear","snipe","editsnipe","modstats","modlog","purge"}
DESTRUCTIVE_COMMANDS = {"purgebots","purgecommands","purgeembeds","purgefiles","purgeimages",
    "purgeall","slowmode","lock","unlock","nickname","nickreset","nickclear","role","rrole"}
CHANNEL_COMMANDS = {"createtextchannel","createvoicechannel","createcategory","createrole",
    "editrolecolor","editrolename","editrolehoist","channeltopic","channelslowmode","channelnsfw",
    "channelname"}
WELCOME_COMMANDS = {"welcome","welcomeoff","welcomemessage","welcometest","welcomestatus",
    "farewell","farewelloff","farewellmessage","autorole","autorolebot","autonick"}
AUTOMOD_COMMANDS = {"automod","automodstatus","automodtoggle","automodpunish","automodthreshold",
    "badwords","badwordsadd","badwordsremove","badwordslist","automute","automutestrikes"}
GIVEAWAY_COMMANDS = {"gstart","gend","greroll","glist","gdelete"}
TICKET_COMMANDS = {"ticket","tag","poll","suggest","report"}
OWNER_COMMANDS = {"antinuke","wl","lockdown","unlockdown","setprefix","timeoutall","unmuteall",
    "banall","kickall","roleall","massrole","lockall","unlockall","nickresetall","deletechannel",
    "clonechannel","deleterole","channelperms"}
ALL_COMMANDS = (PUBLIC_COMMANDS|TRUSTED_COMMANDS|DESTRUCTIVE_COMMANDS|CHANNEL_COMMANDS|
                WELCOME_COMMANDS|AUTOMOD_COMMANDS|GIVEAWAY_COMMANDS|TICKET_COMMANDS|OWNER_COMMANDS)

def can_run(ctx, cmd):
    if cmd in PUBLIC_COMMANDS: return True
    if cmd in OWNER_COMMANDS:
        return ctx.author.id == OWNER_ID or ctx.author.id in trusted_admin[ctx.guild.id]
    if cmd in (TRUSTED_COMMANDS|DESTRUCTIVE_COMMANDS|CHANNEL_COMMANDS|WELCOME_COMMANDS|
               AUTOMOD_COMMANDS|GIVEAWAY_COMMANDS|TICKET_COMMANDS):
        return (ctx.author.id == OWNER_ID or ctx.author.id in trusted[ctx.guild.id]
                or ctx.author.id in trusted_admin[ctx.guild.id]
                or (ctx.author.guild_permissions.manage_messages and cmd in TRUSTED_COMMANDS))
    return False

# ==================================================================
# ANTI-NUKE CORE
# ==================================================================
def bump(gid, action):
    dq = action_times[gid][action]; prune_dq(dq, WINDOW); dq.append(time.time())
    prune_dq(dq, LONG_WINDOW); return len(dq) >= LIMITS.get(action, 5)

def bump_betray(gid, uid, action):
    d = betray_times[gid][uid][action]; prune_dq(d, BETRAY_WINDOW); d.append(time.time())
    t = betray_total[gid][uid]; prune_dq(t, BETRAY_WINDOW); t.append(time.time())
    return len(d) >= 2 or len(t) >= BETRAY_LIMIT

def bump_mention(gid, uid):
    dq = mention_times[gid][uid]; prune_dq(dq, MENTION_WINDOW); dq.append(time.time())
    return len(dq) >= MENTION_LIMIT

async def punish(guild, user_id, reason, hard=True):
    uid = user_id
    if uid == guild.owner_id or uid == OWNER_ID: return
    if uid in whitelist[guild.id] or uid in trusted_admin[guild.id]: return
    member = guild.get_member(uid)
    try:
        if hard:
            await guild.ban(discord.Object(id=uid), reason=f"AntiNuke: {reason}", delete_message_seconds=0)
            clog(f"banned {uid} in {guild.id}: {reason}")
        elif member:
            await member.timeout(timedelta(minutes=30), reason=f"AntiNuke: {reason}")
            clog(f"timeout {uid} in {guild.id}: {reason}")
        if member:
            for r in list(member.roles):
                if r.id != guild.default_role.id and r < guild.me.top_role:
                    try: await member.remove_roles(r, reason="AntiNuke strip")
                    except: pass
    except Exception as e: clog(f"punish fail {e}")

async def lockdown_guild(guild, on=True, reason="lockdown"):
    gid = guild.id
    if on: lockdown_guilds.add(gid)
    else: lockdown_guilds.discard(gid)
    for ch in guild.channels:
        if isinstance(ch, (discord.TextChannel, discord.VoiceChannel, discord.ForumChannel)):
            try:
                overw = ch.overwrites_for(guild.default_role)
                overw.send_messages = False if on else None
                await ch.set_permissions(guild.default_role, overwrite=overw, reason=reason)
            except: pass

# ==================================================================
# OWNER SECURITY COMMANDS
# ==================================================================
@bot.command(name="antinuke")
async def cmd_antinuke(ctx, *, args=""):
    if not can_run(ctx,"antinuke"): return await ctx.send(embed=err_embed("Owner only."))
    p = args.split()
    if not p:
        return await ctx.send(embed=make_embed("AntiNuke", f"Limits: `{len(LIMITS)}`. Lockdown: `{ctx.guild.id in lockdown_guilds}`"))
    sub = p[0].lower()
    if sub == "enable": await ctx.send(embed=ok_embed("Anti-nuke active."))
    elif sub == "disable": await ctx.send(embed=ok_embed("Anti-nuke disabled."))
    elif sub == "status":
        await ctx.send(embed=make_embed("AntiNuke Status", f"Lockdown: `{ctx.guild.id in lockdown_guilds}`\nWL: `{len(whitelist[ctx.guild.id])}`"))
    else: await ctx.send(embed=err_embed("Usage: `antinuke [enable|disable|status]`"))

@bot.command(name="wl")
async def cmd_wl(ctx, *, args=""):
    if not can_run(ctx,"wl"): return await ctx.send(embed=err_embed("Owner only."))
    p = args.split()
    if not p: return await ctx.send(embed=err_embed("Usage: `wl <add|remove|list> [user]`"))
    sub = p[0].lower()
    if sub == "list":
        ids = ", ".join(str(x) for x in whitelist[ctx.guild.id]) or "none"
        return await ctx.send(embed=make_embed("Whitelist", f"`{ids}`"))
    if len(p) < 2: return await ctx.send(embed=err_embed("Specify user ID."))
    try: uid = int(re.sub(r"[<@!>]", "", p[1]))
    except: return await ctx.send(embed=err_embed("Invalid user ID."))
    if sub == "add": whitelist[ctx.guild.id].add(uid); save_state(); await ctx.send(embed=ok_embed(f"Added `{uid}`."))
    elif sub == "remove": whitelist[ctx.guild.id].discard(uid); save_state(); await ctx.send(embed=ok_embed(f"Removed `{uid}`."))
    else: await ctx.send(embed=err_embed("Unknown subcommand."))

@bot.command(name="lockdown")
async def cmd_lockdown(ctx):
    if not can_run(ctx,"lockdown"): return await ctx.send(embed=err_embed("Owner only."))
    await lockdown_guild(ctx.guild, True, f"Lockdown by {ctx.author}"); save_state()
    await ctx.send(embed=gold_embed("Lockdown enabled."))

@bot.command(name="unlockdown")
async def cmd_unlockdown(ctx):
    if not can_run(ctx,"unlockdown"): return await ctx.send(embed=err_embed("Owner only."))
    await lockdown_guild(ctx.guild, False, f"Unlockdown by {ctx.author}"); save_state()
    await ctx.send(embed=gold_embed("Lockdown disabled."))

@bot.command(name="setprefix")
async def cmd_setprefix(ctx, *, prefix=""):
    if not can_run(ctx,"setprefix"): return await ctx.send(embed=err_embed("Owner only."))
    global PREFIX
    if not prefix: return await ctx.send(embed=err_embed("Usage: `setprefix <prefix>`"))
    PREFIX = prefix; save_state(); await ctx.send(embed=ok_embed(f"Prefix set to `{prefix}`."))

# ==================================================================
# MODERATION
# ==================================================================
@bot.command(name="kick")
async def cmd_kick(ctx, member: discord.Member = None, *, reason="No reason"):
    if not can_run(ctx,"kick"): return await ctx.send(embed=err_embed("No permission."))
    if not member or not can_mod(ctx.guild, ctx.author, member):
        return await ctx.send(embed=err_embed("Cannot moderate that member."))
    await member.kick(reason=reason); await ctx.send(embed=ok_embed(f"Kicked {member}."))

@bot.command(name="ban")
async def cmd_ban(ctx, member: discord.Member = None, *, reason="No reason"):
    if not can_run(ctx,"ban"): return await ctx.send(embed=err_embed("No permission."))
    if not member or not can_mod(ctx.guild, ctx.author, member):
        return await ctx.send(embed=err_embed("Cannot moderate that member."))
    await member.ban(reason=reason); await ctx.send(embed=ok_embed(f"Banned {member}."))

@bot.command(name="unban")
async def cmd_unban(ctx, user_id=None, *, reason="No reason"):
    if not can_run(ctx,"unban"): return await ctx.send(embed=err_embed("No permission."))
    if not user_id: return await ctx.send(embed=err_embed("Specify a user ID."))
    try: uid = int(re.sub(r"[<@!>]", "", user_id))
    except: return await ctx.send(embed=err_embed("Invalid user ID."))
    try:
        await ctx.guild.unban(discord.Object(id=uid), reason=reason)
        await ctx.send(embed=ok_embed(f"Unbanned `{uid}`."))
    except discord.NotFound:
        await ctx.send(embed=err_embed("Not banned."))

@bot.command(name="softban")
async def cmd_softban(ctx, member: discord.Member = None, *, reason="No reason"):
    if not can_run(ctx,"softban"): return await ctx.send(embed=err_embed("No permission."))
    if not member or not can_mod(ctx.guild, ctx.author, member):
        return await ctx.send(embed=err_embed("Cannot moderate that member."))
    await member.ban(reason=reason, delete_message_days=7)
    await ctx.guild.unban(discord.Object(id=member.id), reason="softban")
    await ctx.send(embed=ok_embed(f"Softbanned {member}."))

@bot.command(name="tempban")
async def cmd_tempban(ctx, member: discord.Member = None, dur="1h", *, reason="No reason"):
    if not can_run(ctx,"tempban"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    sec = parse_duration(dur)
    if not sec: return await ctx.send(embed=err_embed("Invalid duration."))
    if not can_mod(ctx.guild, ctx.author, member): return await ctx.send(embed=err_embed("Cannot moderate."))
    await member.ban(reason=f"{reason} (tempban {dur})")
    async def _unban():
        await asyncio.sleep(sec)
        try: await ctx.guild.unban(discord.Object(id=member.id), reason="tempban expiry")
        except: pass
    bot.loop.create_task(_unban())
    await ctx.send(embed=ok_embed(f"Tempbanned {member} for {fmt_duration(sec)}."))

@bot.command(name="banlist")
async def cmd_banlist(ctx):
    if not can_run(ctx,"banlist"): return await ctx.send(embed=err_embed("No permission."))
    bans = [e async for e in ctx.guild.bans()]
    if not bans: return await ctx.send(embed=ok_embed("No bans."))
    await ctx.send(embed=make_embed("Bans", "\n".join(f"{b.user} ({b.user.id}): {b.reason or 'none'}" for b in bans[:20])))

@bot.command(name="timeout")
async def cmd_timeout(ctx, member: discord.Member = None, dur="10m", *, reason="No reason"):
    if not can_run(ctx,"timeout"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    sec = parse_duration(dur)
    if not sec: return await ctx.send(embed=err_embed("Invalid duration."))
    if not can_mod(ctx.guild, ctx.author, member): return await ctx.send(embed=err_embed("Cannot moderate."))
    await member.timeout(timedelta(seconds=sec), reason=reason)
    await ctx.send(embed=ok_embed(f"Timed out {member} for {fmt_duration(sec)}."))

@bot.command(name="mute")
async def cmd_mute(ctx, member: discord.Member = None, *, reason="No reason"):
    if not can_run(ctx,"mute"): return await ctx.send(embed=err_embed("No permission."))
    if not member or not can_mod(ctx.guild, ctx.author, member):
        return await ctx.send(embed=err_embed("Cannot moderate."))
    await member.timeout(timedelta(days=28), reason=reason); await ctx.send(embed=ok_embed(f"Muted {member}."))

@bot.command(name="unmute")
async def cmd_unmute(ctx, member: discord.Member = None, *, reason="No reason"):
    if not can_run(ctx,"unmute"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    await member.timeout(None, reason=reason); await ctx.send(embed=ok_embed(f"Unmuted {member}."))

@bot.command(name="autounmute")
async def cmd_autounmute(ctx, member: discord.Member = None):
    if not can_run(ctx,"autounmute"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    autounmute_list[ctx.guild.id].add(member.id); save_state()
    if member.is_timed_out():
        try: await member.timeout(None, reason="autounmute")
        except: pass
    await ctx.send(embed=ok_embed(f"Auto-unmute enabled for {member}."))

@bot.command(name="autounmutelist")
async def cmd_autounmutelist(ctx):
    if not can_run(ctx,"autounmutelist"): return await ctx.send(embed=err_embed("No permission."))
    await ctx.send(embed=make_embed("Auto-unmute", f"`{', '.join(str(x) for x in autounmute_list[ctx.guild.id]) or 'none'}`"))

@bot.command(name="noautounmute")
async def cmd_noautounmute(ctx, member: discord.Member = None):
    if not can_run(ctx,"noautounmute"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    autounmute_list[ctx.guild.id].discard(member.id); save_state()
    await ctx.send(embed=ok_embed(f"Auto-unmute disabled for {member}."))

@bot.command(name="timeoutall")
async def cmd_timeoutall(ctx, dur="10m", *, reason="No reason"):
    if not can_run(ctx,"timeoutall"): return await ctx.send(embed=err_embed("Owner only."))
    sec = parse_duration(dur)
    if not sec: return await ctx.send(embed=err_embed("Invalid duration."))
    n = 0
    for m in ctx.guild.members:
        if m.id in (ctx.author.id, ctx.guild.owner_id, OWNER_ID): continue
        if m.id in whitelist[ctx.guild.id] or m.id in trusted_admin[ctx.guild.id]: continue
        if m.top_role >= ctx.guild.me.top_role: continue
        try: await m.timeout(timedelta(seconds=sec), reason=reason); n += 1
        except: pass
    await ctx.send(embed=ok_embed(f"Timed out {n} members."))

@bot.command(name="unmuteall")
async def cmd_unmuteall(ctx):
    if not can_run(ctx,"unmuteall"): return await ctx.send(embed=err_embed("Owner only."))
    n = 0
    for m in ctx.guild.members:
        if m.is_timed_out():
            try: await m.timeout(None, reason="unmuteall"); n += 1
            except: pass
    await ctx.send(embed=ok_embed(f"Unmuted {n} members."))

@bot.command(name="banall")
async def cmd_banall(ctx, *, reason="Mass ban"):
    if not can_run(ctx,"banall"): return await ctx.send(embed=err_embed("Owner only."))
    n = 0
    for m in ctx.guild.members:
        if m.id in (ctx.author.id, ctx.guild.owner_id, OWNER_ID): continue
        if m.id in whitelist[ctx.guild.id] or m.id in trusted_admin[ctx.guild.id]: continue
        if m.top_role >= ctx.guild.me.top_role: continue
        try: await m.ban(reason=reason); n += 1
        except: pass
    await ctx.send(embed=ok_embed(f"Banned {n} members."))

@bot.command(name="kickall")
async def cmd_kickall(ctx, *, reason="Mass kick"):
    if not can_run(ctx,"kickall"): return await ctx.send(embed=err_embed("Owner only."))
    n = 0
    for m in ctx.guild.members:
        if m.id in (ctx.author.id, ctx.guild.owner_id, OWNER_ID): continue
        if m.id in whitelist[ctx.guild.id] or m.id in trusted_admin[ctx.guild.id]: continue
        if m.top_role >= ctx.guild.me.top_role: continue
        try: await m.kick(reason=reason); n += 1
        except: pass
    await ctx.send(embed=ok_embed(f"Kicked {n} members."))

# ==================================================================
# WARN / CASES / NOTES / SNIPE
# ==================================================================
def _new_case(gid, kind, target, mod, reason):
    case_counter[gid] += 1; cid = case_counter[gid]
    cases[gid].append({"id": cid, "kind": kind, "target": target, "mod": mod, "reason": reason, "time": time.time()})
    save_state(); return cid

@bot.command(name="warn")
async def cmd_warn(ctx, member: discord.Member = None, *, reason="No reason"):
    if not can_run(ctx,"warn"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    warns[ctx.guild.id][member.id].append({"reason": reason, "mod": ctx.author.id, "time": time.time()})
    cid = _new_case(ctx.guild.id, "warn", member.id, ctx.author.id, reason)
    await ctx.send(embed=ok_embed(f"Warned {member} (case #{cid})."))

@bot.command(name="warnings")
async def cmd_warnings(ctx, member: discord.Member = None):
    if not can_run(ctx,"warnings"): return await ctx.send(embed=err_embed("No permission."))
    if not member: member = ctx.author
    ws = warns[ctx.guild.id][member.id]
    if not ws: return await ctx.send(embed=ok_embed("No warnings."))
    await ctx.send(embed=make_embed(f"Warnings — {member}", "\n".join(f"`{i+1}.` {w['reason']}" for i,w in enumerate(ws))))

@bot.command(name="warnadd")
async def cmd_warnadd(ctx, member: discord.Member = None, *, reason="No reason"):
    return await cmd_warn(ctx, member, reason=reason)

@bot.command(name="warnremove")
async def cmd_warnremove(ctx, member: discord.Member = None, index: int = 0):
    if not can_run(ctx,"warnremove"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    ws = warns[ctx.guild.id][member.id]
    if 1 <= index <= len(ws): ws.pop(index-1); save_state(); await ctx.send(embed=ok_embed(f"Removed warning #{index}."))
    else: await ctx.send(embed=err_embed("Invalid index."))

@bot.command(name="warnlist")
async def cmd_warnlist(ctx, member: discord.Member = None):
    return await cmd_warnings(ctx, member)

@bot.command(name="warnclear")
async def cmd_warnclear(ctx, member: discord.Member = None):
    if not can_run(ctx,"warnclear"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    warns[ctx.guild.id][member.id].clear(); save_state()
    await ctx.send(embed=ok_embed(f"Cleared warnings for {member}."))

@bot.command(name="cases")
async def cmd_cases(ctx, limit: int = 10):
    if not can_run(ctx,"cases"): return await ctx.send(embed=err_embed("No permission."))
    cs = cases[ctx.guild.id][-limit:]
    if not cs: return await ctx.send(embed=ok_embed("No cases."))
    await ctx.send(embed=make_embed("Cases", "\n".join(f"`#{c['id']}` {c['kind']} — <@{c['target']}> by <@{c['mod']}>: {c['reason']}" for c in cs)))

@bot.command(name="caseview")
async def cmd_caseview(ctx, cid: int = 0):
    if not can_run(ctx,"caseview"): return await ctx.send(embed=err_embed("No permission."))
    for c in cases[ctx.guild.id]:
        if c["id"] == cid:
            return await ctx.send(embed=make_embed(f"Case #{cid}",
                f"Kind: `{c['kind']}`\nTarget: <@{c['target']}>\nMod: <@{c['mod']}>\nReason: {c['reason']}"))
    await ctx.send(embed=err_embed("Case not found."))

@bot.command(name="casedelete")
async def cmd_casedelete(ctx, cid: int = 0):
    if not can_run(ctx,"casedelete"): return await ctx.send(embed=err_embed("No permission."))
    before = len(cases[ctx.guild.id])
    cases[ctx.guild.id] = [c for c in cases[ctx.guild.id] if c["id"] != cid]
    save_state()
    await ctx.send(embed=ok_embed(f"Deleted case #{cid}." if len(cases[ctx.guild.id]) < before else "Not found."))

@bot.command(name="history")
async def cmd_history(ctx, member: discord.Member = None):
    if not can_run(ctx,"history"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    cs = [c for c in cases[ctx.guild.id] if c["target"] == member.id]
    if not cs: return await ctx.send(embed=ok_embed("No history."))
    await ctx.send(embed=make_embed(f"History — {member}", "\n".join(f"`#{c['id']}` {c['kind']}: {c['reason']}" for c in cs)))

@bot.command(name="note")
async def cmd_note(ctx, member: discord.Member = None, *, text=""):
    if not can_run(ctx,"note"): return await ctx.send(embed=err_embed("No permission."))
    if not member or not text: return await ctx.send(embed=err_embed("Usage: `note @user <text>`"))
    notes[ctx.guild.id][member.id].append(text); save_state()
    await ctx.send(embed=ok_embed(f"Note added for {member}."))

@bot.command(name="notes")
async def cmd_notes(ctx, member: discord.Member = None):
    if not can_run(ctx,"notes"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    ns = notes[ctx.guild.id][member.id]
    if not ns: return await ctx.send(embed=ok_embed("No notes."))
    await ctx.send(embed=make_embed(f"Notes — {member}", "\n".join(f"`{i+1}.` {n}" for i,n in enumerate(ns))))

@bot.command(name="noteadd")
async def cmd_noteadd(ctx, member: discord.Member = None, *, text=""):
    return await cmd_note(ctx, member, text=text)

@bot.command(name="noteremove")
async def cmd_noteremove(ctx, member: discord.Member = None, index: int = 0):
    if not can_run(ctx,"noteremove"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    ns = notes[ctx.guild.id][member.id]
    if 1 <= index <= len(ns): ns.pop(index-1); save_state(); await ctx.send(embed=ok_embed(f"Removed note #{index}."))
    else: await ctx.send(embed=err_embed("Invalid index."))

@bot.command(name="notelist")
async def cmd_notelist(ctx, member: discord.Member = None):
    return await cmd_notes(ctx, member)

@bot.command(name="noteclear")
async def cmd_noteclear(ctx, member: discord.Member = None):
    if not can_run(ctx,"noteclear"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    notes[ctx.guild.id][member.id].clear(); save_state()
    await ctx.send(embed=ok_embed(f"Cleared notes for {member}."))

@bot.command(name="snipe")
async def cmd_snipe(ctx):
    if not can_run(ctx,"snipe"): return await ctx.send(embed=err_embed("No permission."))
    s = _snipe.get(ctx.channel.id)
    if not s: return await ctx.send(embed=err_embed("Nothing to snipe."))
    await ctx.send(embed=make_embed("Snipe", f"{s['author']}: {s['content']}"))

@bot.command(name="editsnipe")
async def cmd_editsnipe(ctx):
    if not can_run(ctx,"editsnipe"): return await ctx.send(embed=err_embed("No permission."))
    s = _editsnipe.get(ctx.channel.id)
    if not s: return await ctx.send(embed=err_embed("Nothing to edit-snipe."))
    await ctx.send(embed=make_embed("Edit Snipe", f"Before: {s['before']}\nAfter: {s['after']}"))

@bot.command(name="modstats")
async def cmd_modstats(ctx, member: discord.Member = None):
    if not can_run(ctx,"modstats"): return await ctx.send(embed=err_embed("No permission."))
    if not member: member = ctx.author
    n = sum(1 for c in cases[ctx.guild.id] if c["mod"] == member.id)
    await ctx.send(embed=make_embed("Mod Stats", f"{member}: `{n}` actions logged."))

@bot.command(name="modlog")
async def cmd_modlog(ctx, limit: int = 10):
    if not can_run(ctx,"modlog"): return await ctx.send(embed=err_embed("No permission."))
    cs = [c for c in cases[ctx.guild.id] if c["mod"] == ctx.author.id][-limit:]
    if not cs: return await ctx.send(embed=ok_embed("No actions."))
    await ctx.send(embed=make_embed("Your Mod Log", "\n".join(f"`#{c['id']}` {c['kind']} on <@{c['target']}>" for c in cs)))

# ==================================================================
# PURGE / DESTRUCTIVE
# ==================================================================
async def _purge(ctx, check=None, limit=100):
    def pred(m): return True if check is None else check(m)
    deleted = await ctx.channel.purge(limit=limit, check=pred)
    await ctx.send(embed=ok_embed(f"Deleted `{len(deleted)}` messages."), delete_after=5)

@bot.command(name="purge")
async def cmd_purge(ctx, limit: int = 50):
    if not can_run(ctx,"purge"): return await ctx.send(embed=err_embed("No permission."))
    if limit < 1 or limit > 1000: return await ctx.send(embed=err_embed("Limit 1-1000."))
    await _purge(ctx, None, limit)

@bot.command(name="purgebots")
async def cmd_purgebots(ctx, limit: int = 100):
    if not can_run(ctx,"purgebots"): return await ctx.send(embed=err_embed("No permission."))
    await _purge(ctx, lambda m: m.author.bot, limit)

@bot.command(name="purgecommands")
async def cmd_purgecommands(ctx, limit: int = 100):
    if not can_run(ctx,"purgecommands"): return await ctx.send(embed=err_embed("No permission."))
    await _purge(ctx, lambda m: m.content.startswith(PREFIX), limit)

@bot.command(name="purgeembeds")
async def cmd_purgeembeds(ctx, limit: int = 100):
    if not can_run(ctx,"purgeembeds"): return await ctx.send(embed=err_embed("No permission."))
    await _purge(ctx, lambda m: bool(m.embeds), limit)

@bot.command(name="purgefiles")
async def cmd_purgefiles(ctx, limit: int = 100):
    if not can_run(ctx,"purgefiles"): return await ctx.send(embed=err_embed("No permission."))
    await _purge(ctx, lambda m: bool(m.attachments), limit)

@bot.command(name="purgeimages")
async def cmd_purgeimages(ctx, limit: int = 100):
    if not can_run(ctx,"purgeimages"): return await ctx.send(embed=err_embed("No permission."))
    await _purge(ctx, lambda m: any(a.content_type and a.content_type.startswith("image") for a in m.attachments), limit)

@bot.command(name="purgeall")
async def cmd_purgeall(ctx, limit: int = 100):
    if not can_run(ctx,"purgeall"): return await ctx.send(embed=err_embed("No permission."))
    await _purge(ctx, None, limit)

@bot.command(name="slowmode")
async def cmd_slowmode(ctx, sec: int = 0):
    if not can_run(ctx,"slowmode"): return await ctx.send(embed=err_embed("No permission."))
    await ctx.channel.edit(slowmode_delay=sec); await ctx.send(embed=ok_embed(f"Slowmode set to `{sec}s`."))

@bot.command(name="lock")
async def cmd_lock(ctx, channel: discord.TextChannel = None):
    if not can_run(ctx,"lock"): return await ctx.send(embed=err_embed("No permission."))
    ch = channel or ctx.channel
    ow = ch.overwrites_for(ctx.guild.default_role); ow.send_messages = False
    await ch.set_permissions(ctx.guild.default_role, overwrite=ow); await ctx.send(embed=ok_embed(f"Locked {ch.mention}."))

@bot.command(name="unlock")
async def cmd_unlock(ctx, channel: discord.TextChannel = None):
    if not can_run(ctx,"unlock"): return await ctx.send(embed=err_embed("No permission."))
    ch = channel or ctx.channel
    ow = ch.overwrites_for(ctx.guild.default_role); ow.send_messages = None
    await ch.set_permissions(ctx.guild.default_role, overwrite=ow); await ctx.send(embed=ok_embed(f"Unlocked {ch.mention}."))

@bot.command(name="lockall")
async def cmd_lockall(ctx):
    if not can_run(ctx,"lockall"): return await ctx.send(embed=err_embed("Owner only."))
    for ch in ctx.guild.text_channels:
        ow = ch.overwrites_for(ctx.guild.default_role); ow.send_messages = False
        try: await ch.set_permissions(ctx.guild.default_role, overwrite=ow)
        except: pass
    await ctx.send(embed=ok_embed("Locked all channels."))

@bot.command(name="unlockall")
async def cmd_unlockall(ctx):
    if not can_run(ctx,"unlockall"): return await ctx.send(embed=err_embed("Owner only."))
    for ch in ctx.guild.text_channels:
        ow = ch.overwrites_for(ctx.guild.default_role); ow.send_messages = None
        try: await ch.set_permissions(ctx.guild.default_role, overwrite=ow)
        except: pass
    await ctx.send(embed=ok_embed("Unlocked all channels."))

@bot.command(name="nickname")
async def cmd_nickname(ctx, member: discord.Member = None, *, nick=""):
    if not can_run(ctx,"nickname"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    await member.edit(nick=nick or None); await ctx.send(embed=ok_embed(f"Nickname changed for {member}."))

@bot.command(name="nickreset")
async def cmd_nickreset(ctx, member: discord.Member = None):
    if not can_run(ctx,"nickreset"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    await member.edit(nick=None); await ctx.send(embed=ok_embed(f"Reset nickname for {member}."))

@bot.command(name="nickclear")
async def cmd_nickclear(ctx, member: discord.Member = None):
    return await cmd_nickreset(ctx, member)

@bot.command(name="nickresetall")
async def cmd_nickresetall(ctx):
    if not can_run(ctx,"nickresetall"): return await ctx.send(embed=err_embed("Owner only."))
    n = 0
    for m in ctx.guild.members:
        if m.id != ctx.author.id and m.top_role < ctx.guild.me.top_role and m.nick:
            try: await m.edit(nick=None); n += 1
            except: pass
    await ctx.send(embed=ok_embed(f"Reset nicknames for `{n}` members."))

@bot.command(name="role")
async def cmd_role(ctx, member: discord.Member = None, *, role_name=""):
    if not can_run(ctx,"role"): return await ctx.send(embed=err_embed("No permission."))
    if not member or not role_name: return await ctx.send(embed=err_embed("Usage: `role @user <role>`"))
    role = discord.utils.get(ctx.guild.roles, name=role_name)
    if not role: return await ctx.send(embed=err_embed("Role not found."))
    await member.add_roles(role); await ctx.send(embed=ok_embed(f"Gave {role} to {member}."))

@bot.command(name="rrole")
async def cmd_rrole(ctx, member: discord.Member = None, *, role_name=""):
    if not can_run(ctx,"rrole"): return await ctx.send(embed=err_embed("No permission."))
    if not member or not role_name: return await ctx.send(embed=err_embed("Usage: `rrole @user <role>`"))
    role = discord.utils.get(ctx.guild.roles, name=role_name)
    if not role: return await ctx.send(embed=err_embed("Role not found."))
    await member.remove_roles(role); await ctx.send(embed=ok_embed(f"Removed {role} from {member}."))

@bot.command(name="roleall")
async def cmd_roleall(ctx, *, role_name=""):
    if not can_run(ctx,"roleall"): return await ctx.send(embed=err_embed("Owner only."))
    role = discord.utils.get(ctx.guild.roles, name=role_name)
    if not role: return await ctx.send(embed=err_embed("Role not found."))
    n = 0
    for m in ctx.guild.members:
        if role not in m.roles:
            try: await m.add_roles(role); n += 1
            except: pass
    await ctx.send(embed=ok_embed(f"Added {role} to {n} members."))

@bot.command(name="massrole")
async def cmd_massrole(ctx, *, role_name=""):
    return await cmd_roleall(ctx, role_name=role_name)

@bot.command(name="clonechannel")
async def cmd_clonechannel(ctx, channel: discord.TextChannel = None):
    if not can_run(ctx,"clonechannel"): return await ctx.send(embed=err_embed("Owner only."))
    ch = channel or ctx.channel
    new = await ch.clone(); await ctx.send(embed=ok_embed(f"Cloned {ch.mention} -> {new.mention}."))

@bot.command(name="deletechannel")
async def cmd_deletechannel(ctx, channel: discord.TextChannel = None):
    if not can_run(ctx,"deletechannel"): return await ctx.send(embed=err_embed("Owner only."))
    ch = channel or ctx.channel
    await ch.delete()
    try: await ctx.send(embed=ok_embed("Channel deleted."))
    except: pass

# ==================================================================
# CHANNEL/ROLE MGMT
# ==================================================================
@bot.command(name="createtextchannel")
async def cmd_createtextchannel(ctx, name="new-channel"):
    if not can_run(ctx,"createtextchannel"): return await ctx.send(embed=err_embed("No permission."))
    ch = await ctx.guild.create_text_channel(name); await ctx.send(embed=ok_embed(f"Created {ch.mention}."))

@bot.command(name="createvoicechannel")
async def cmd_createvoicechannel(ctx, name="new-voice"):
    if not can_run(ctx,"createvoicechannel"): return await ctx.send(embed=err_embed("No permission."))
    ch = await ctx.guild.create_voice_channel(name); await ctx.send(embed=ok_embed(f"Created {ch.mention}."))

@bot.command(name="createcategory")
async def cmd_createcategory(ctx, name="new-category"):
    if not can_run(ctx,"createcategory"): return await ctx.send(embed=err_embed("No permission."))
    ch = await ctx.guild.create_category(name); await ctx.send(embed=ok_embed(f"Created {ch.mention}."))

@bot.command(name="createrole")
async def cmd_createrole(ctx, name="new-role"):
    if not can_run(ctx,"createrole"): return await ctx.send(embed=err_embed("No permission."))
    r = await ctx.guild.create_role(name=name); await ctx.send(embed=ok_embed(f"Created {r.mention}."))

@bot.command(name="deleterole")
async def cmd_deleterole(ctx, *, name=""):
    if not can_run(ctx,"deleterole"): return await ctx.send(embed=err_embed("Owner only."))
    r = discord.utils.get(ctx.guild.roles, name=name)
    if not r: return await ctx.send(embed=err_embed("Role not found."))
    await r.delete(); await ctx.send(embed=ok_embed(f"Deleted {r.name}."))

@bot.command(name="editrolecolor")
async def cmd_editrolecolor(ctx, *, name=""):
    if not can_run(ctx,"editrolecolor"): return await ctx.send(embed=err_embed("No permission."))
    p = name.rsplit(" ", 1)
    if len(p) != 2: return await ctx.send(embed=err_embed("Usage: `editrolecolor <role> <#hex>`"))
    r = discord.utils.get(ctx.guild.roles, name=p[0])
    if not r: return await ctx.send(embed=err_embed("Role not found."))
    try: color = discord.Color(int(p[1].strip("#"), 16))
    except: return await ctx.send(embed=err_embed("Invalid hex."))
    await r.edit(color=color); await ctx.send(embed=ok_embed(f"Changed {r.name} color."))

@bot.command(name="editrolename")
async def cmd_editrolename(ctx, old="", new=""):
    if not can_run(ctx,"editrolename"): return await ctx.send(embed=err_embed("No permission."))
    r = discord.utils.get(ctx.guild.roles, name=old)
    if not r: return await ctx.send(embed=err_embed("Role not found."))
    await r.edit(name=new); await ctx.send(embed=ok_embed(f"Renamed to {new}."))

@bot.command(name="editrolehoist")
async def cmd_editrolehoist(ctx, old="", on="true"):
    if not can_run(ctx,"editrolehoist"): return await ctx.send(embed=err_embed("No permission."))
    r = discord.utils.get(ctx.guild.roles, name=old)
    if not r: return await ctx.send(embed=err_embed("Role not found."))
    await r.edit(hoist=(on.lower() == "true")); await ctx.send(embed=ok_embed(f"Updated hoist for {r.name}."))

@bot.command(name="channeltopic")
async def cmd_channeltopic(ctx, *, topic=""):
    if not can_run(ctx,"channeltopic"): return await ctx.send(embed=err_embed("No permission."))
    await ctx.channel.edit(topic=topic or None); await ctx.send(embed=ok_embed("Channel topic updated."))

@bot.command(name="channelslowmode")
async def cmd_channelslowmode(ctx, sec: int = 0):
    return await cmd_slowmode(ctx, sec)

@bot.command(name="channelnsfw")
async def cmd_channelnsfw(ctx, on="true"):
    if not can_run(ctx,"channelnsfw"): return await ctx.send(embed=err_embed("No permission."))
    await ctx.channel.edit(nsfw=(on.lower() == "true")); await ctx.send(embed=ok_embed("Channel NSFW updated."))

@bot.command(name="channelname")
async def cmd_channelname(ctx, *, name=""):
    if not can_run(ctx,"channelname"): return await ctx.send(embed=err_embed("No permission."))
    await ctx.channel.edit(name=name); await ctx.send(embed=ok_embed("Channel renamed."))

@bot.command(name="channelperms")
async def cmd_channelperms(ctx, *, args=""):
    if not can_run(ctx,"channelperms"): return await ctx.send(embed=err_embed("Owner only."))
    p = args.split()
    if len(p) < 2: return await ctx.send(embed=err_embed("Usage: `channelperms <user/role> <allow|deny> <perm>`"))
    target = ctx.guild.get_member(int(re.sub(r"[<@!>]", "", p[0]))) if p[0].startswith("<") else discord.utils.get(ctx.guild.roles, name=p[0])
    if not target: return await ctx.send(embed=err_embed("Target not found."))
    ow = ctx.channel.overwrites_for(target); setattr(ow, p[2], p[1] == "allow")
    await ctx.channel.set_permissions(target, overwrite=ow); await ctx.send(embed=ok_embed("Permissions updated."))

# ==================================================================
# WELCOMER / FAREWELL / AUTOROLE / AUTONICK
# ==================================================================
@bot.command(name="welcome")
async def cmd_welcome(ctx, channel: discord.TextChannel = None):
    if not can_run(ctx,"welcome"): return await ctx.send(embed=err_embed("No permission."))
    if not channel: return await ctx.send(embed=err_embed("Specify a channel."))
    welcome[ctx.guild.id]["channel"] = channel.id; save_state()
    await ctx.send(embed=ok_embed(f"Welcome channel set to {channel.mention}."))

@bot.command(name="welcomeoff")
async def cmd_welcomeoff(ctx):
    if not can_run(ctx,"welcomeoff"): return await ctx.send(embed=err_embed("No permission."))
    welcome[ctx.guild.id]["channel"] = None; save_state(); await ctx.send(embed=ok_embed("Welcome disabled."))

@bot.command(name="welcomemessage")
async def cmd_welcomemessage(ctx, *, text=""):
    if not can_run(ctx,"welcomemessage"): return await ctx.send(embed=err_embed("No permission."))
    welcome[ctx.guild.id]["message"] = text; save_state(); await ctx.send(embed=ok_embed("Welcome message updated."))

@bot.command(name="welcometest")
async def cmd_welcometest(ctx):
    if not can_run(ctx,"welcometest"): return await ctx.send(embed=err_embed("No permission."))
    msg = welcome[ctx.guild.id]["message"].replace("{mention}", ctx.author.mention).replace("{guild}", ctx.guild.name).replace("{user}", str(ctx.author))
    await ctx.send(embed=make_embed("Welcome Test", msg))

@bot.command(name="welcomestatus")
async def cmd_welcomestatus(ctx):
    if not can_run(ctx,"welcomestatus"): return await ctx.send(embed=err_embed("No permission."))
    w = welcome[ctx.guild.id]
    await ctx.send(embed=make_embed("Welcome Status", f"Channel: `{w['channel']}`\nMessage: `{w['message']}`"))

@bot.command(name="farewell")
async def cmd_farewell(ctx, channel: discord.TextChannel = None):
    if not can_run(ctx,"farewell"): return await ctx.send(embed=err_embed("No permission."))
    if not channel: return await ctx.send(embed=err_embed("Specify a channel."))
    farewell[ctx.guild.id]["channel"] = channel.id; save_state()
    await ctx.send(embed=ok_embed(f"Farewell channel set to {channel.mention}."))

@bot.command(name="farewelloff")
async def cmd_farewelloff(ctx):
    if not can_run(ctx,"farewelloff"): return await ctx.send(embed=err_embed("No permission."))
    farewell[ctx.guild.id]["channel"] = None; save_state(); await ctx.send(embed=ok_embed("Farewell disabled."))

@bot.command(name="farewellmessage")
async def cmd_farewellmessage(ctx, *, text=""):
    if not can_run(ctx,"farewellmessage"): return await ctx.send(embed=err_embed("No permission."))
    farewell[ctx.guild.id]["message"] = text; save_state(); await ctx.send(embed=ok_embed("Farewell message updated."))

@bot.command(name="autorole")
async def cmd_autorole(ctx, *, role_name=""):
    if not can_run(ctx,"autorole"): return await ctx.send(embed=err_embed("No permission."))
    if role_name.lower() in ("off","none",""):
        autorole[ctx.guild.id]["role"] = None; save_state(); return await ctx.send(embed=ok_embed("Autorole disabled."))
    r = discord.utils.get(ctx.guild.roles, name=role_name)
    if not r: return await ctx.send(embed=err_embed("Role not found."))
    autorole[ctx.guild.id]["role"] = r.id; save_state()
    await ctx.send(embed=ok_embed(f"Autorole set to {r.mention}."))

@bot.command(name="autorolebot")
async def cmd_autorolebot(ctx, *, role_name=""):
    if not can_run(ctx,"autorolebot"): return await ctx.send(embed=err_embed("No permission."))
    if role_name.lower() in ("off","none",""):
        autorole_bots[ctx.guild.id]["role"] = None; save_state(); return await ctx.send(embed=ok_embed("Bot autorole disabled."))
    r = discord.utils.get(ctx.guild.roles, name=role_name)
    if not r: return await ctx.send(embed=err_embed("Role not found."))
    autorole_bots[ctx.guild.id]["role"] = r.id; save_state()
    await ctx.send(embed=ok_embed(f"Bot autorole set to {r.mention}."))

@bot.command(name="autonick")
async def cmd_autonick(ctx, *, template=""):
    if not can_run(ctx,"autonick"): return await ctx.send(embed=err_embed("No permission."))
    if template.lower() in ("off","none",""):
        auto_nickname[ctx.guild.id]["template"] = None; save_state(); return await ctx.send(embed=ok_embed("Auto-nickname disabled."))
    auto_nickname[ctx.guild.id]["template"] = template; save_state()
    await ctx.send(embed=ok_embed(f"Auto-nickname template set: `{template}`"))

# ==================================================================
# AUTOMOD
# ==================================================================
@bot.command(name="automod")
async def cmd_automod(ctx, *, args=""):
    if not can_run(ctx,"automod"): return await ctx.send(embed=err_embed("No permission."))
    if not args:
        cfg = automod_cfg[ctx.guild.id]
        lines = [f"{k}: `{v}`" for k, v in cfg.items() if k not in ("whitelist","exempt_roles")]
        return await ctx.send(embed=make_embed("Automod Config", "\n".join(lines)))
    p = args.split()
    if len(p) < 2: return await ctx.send(embed=err_embed("Usage: `automod <setting> <value>`"))
    key, val = p[0], " ".join(p[1:])
    if key in ("whitelist","exempt_roles"):
        automod_cfg[ctx.guild.id][key].add(val); save_state()
        return await ctx.send(embed=ok_embed(f"Added `{val}` to {key}."))
    if val.lower() in ("true","false"): automod_cfg[ctx.guild.id][key] = (val.lower() == "true")
    else: automod_cfg[ctx.guild.id][key] = val
    save_state(); await ctx.send(embed=ok_embed(f"Set {key} = {val}."))

@bot.command(name="automodstatus")
async def cmd_automodstatus(ctx):
    if not can_run(ctx,"automodstatus"): return await ctx.send(embed=err_embed("No permission."))
    cfg = automod_cfg[ctx.guild.id]
    await ctx.send(embed=make_embed("Automod Status",
        f"anti_invite: `{cfg['anti_invite']}`\nanti_link: `{cfg['anti_link']}`\nanti_caps: `{cfg['anti_caps']}`\n"
        f"anti_spam: `{cfg['anti_spam']}`\nanti_mention: `{cfg['anti_mention']}`\nanti_zalgo: `{cfg['anti_zalgo']}`\n"
        f"punishment: `{cfg['punishment']}`\nmute_strikes: `{cfg.get('mute_strikes', DEFAULT_MUTE_STRIKES)}`"))

@bot.command(name="automodtoggle")
async def cmd_automodtoggle(ctx, setting="", value="true"):
    if not can_run(ctx,"automodtoggle"): return await ctx.send(embed=err_embed("No permission."))
    if setting not in ("anti_invite","anti_link","anti_caps","anti_spam","anti_mention","anti_zalgo"):
        return await ctx.send(embed=err_embed("Unknown setting."))
    automod_cfg[ctx.guild.id][setting] = (value.lower() == "true"); save_state()
    await ctx.send(embed=ok_embed(f"{setting} = {value}."))

@bot.command(name="automodpunish")
async def cmd_automodpunish(ctx, *, mode=""):
    if not can_run(ctx,"automodpunish"): return await ctx.send(embed=err_embed("No permission."))
    if mode not in ("timeout","kick","ban","warn","automute"):
        return await ctx.send(embed=err_embed("Modes: timeout, kick, ban, warn, automute."))
    automod_cfg[ctx.guild.id]["punishment"] = mode; save_state()
    await ctx.send(embed=ok_embed(f"Punishment set to {mode}."))

@bot.command(name="automodthreshold")
async def cmd_automodthreshold(ctx, n: int = 6):
    if not can_run(ctx,"automodthreshold"): return await ctx.send(embed=err_embed("No permission."))
    global AUTOMOD_MSG_LIMIT
    AUTOMOD_MSG_LIMIT = n
    await ctx.send(embed=ok_embed(f"Threshold set to {n} messages / 10s."))

@bot.command(name="automute")
async def cmd_automute(ctx, member: discord.Member = None, dur="10m", *, reason="Automute"):
    if not can_run(ctx,"automute"): return await ctx.send(embed=err_embed("No permission."))
    if not member: return await ctx.send(embed=err_embed("Specify a member."))
    sec = parse_duration(dur)
    if not sec: return await ctx.send(embed=err_embed("Invalid duration."))
    if not can_mod(ctx.guild, ctx.author, member): return await ctx.send(embed=err_embed("Cannot moderate."))
    await member.timeout(timedelta(seconds=sec), reason=f"{reason} (automute)")
    await ctx.send(embed=ok_embed(f"Automuted {member} for {fmt_duration(sec)}."))

@bot.command(name="automutestrikes")
async def cmd_automutestrikes(ctx, n: int = 3):
    if not can_run(ctx,"automutestrikes"): return await ctx.send(embed=err_embed("No permission."))
    if n < 1: return await ctx.send(embed=err_embed("Must be >= 1."))
    automod_cfg[ctx.guild.id]["mute_strikes"] = n; save_state()
    await ctx.send(embed=ok_embed(f"Automod mute threshold set to `{n}` strikes."))

@bot.command(name="badwords")
async def cmd_badwords(ctx):
    if not can_run(ctx,"badwords"): return await ctx.send(embed=err_embed("No permission."))
    await ctx.send(embed=make_embed("Badwords", f"`{', '.join(sorted(badwords[ctx.guild.id])) or 'none'}`"))

@bot.command(name="badwordsadd")
async def cmd_badwordsadd(ctx, *, word=""):
    if not can_run(ctx,"badwordsadd"): return await ctx.send(embed=err_embed("No permission."))
    if not word: return await ctx.send(embed=err_embed("Specify a word."))
    badwords[ctx.guild.id].add(word.lower()); save_state(); await ctx.send(embed=ok_embed(f"Added `{word}`."))

@bot.command(name="badwordsremove")
async def cmd_badwordsremove(ctx, *, word=""):
    if not can_run(ctx,"badwordsremove"): return await ctx.send(embed=err_embed("No permission."))
    badwords[ctx.guild.id].discard(word.lower()); save_state(); await ctx.send(embed=ok_embed(f"Removed `{word}`."))

@bot.command(name="badwordslist")
async def cmd_badwordslist(ctx):
    return await cmd_badwords(ctx)

# ==================================================================
# GIVEAWAYS
# ==================================================================
@bot.command(name="gstart")
async def cmd_gstart(ctx, dur="1h", winners: int = 1, *, prize="Prize"):
    if not can_run(ctx,"gstart"): return await ctx.send(embed=err_embed("No permission."))
    sec = parse_duration(dur)
    if not sec: return await ctx.send(embed=err_embed("Invalid duration."))
    e = make_embed("Giveaway", f"Prize: **{prize}**\nWinners: `{winners}`\nEnds in: `{fmt_duration(sec)}`")
    msg = await ctx.send(embed=e); await msg.add_reaction("🎉")
    giveaways[ctx.guild.id][msg.id] = {"channel": ctx.channel.id, "prize": prize, "winners": winners,
        "end": time.time()+sec, "active": True, "message": msg.id}
    save_state()

@bot.command(name="gend")
async def cmd_gend(ctx, msg_id: int = 0):
    if not can_run(ctx,"gend"): return await ctx.send(embed=err_embed("No permission."))
    g = giveaways[ctx.guild.id].get(msg_id)
    if not g: return await ctx.send(embed=err_embed("Giveaway not found."))
    g["active"] = False
    ch = ctx.guild.get_channel(g["channel"])
    if ch:
        try:
            m = await ch.fetch_message(msg_id)
            react = discord.utils.get(m.reactions, emoji="🎉")
            users = [u async for u in react.users() if not u.bot]
            picks = random.sample(users, min(g["winners"], len(users))) if users else []
            await ch.send(embed=make_embed("Giveaway Ended", f"Prize: **{g['prize']}**\nWinners: {', '.join(u.mention for u in picks) or 'none'}"))
        except Exception as e: await ctx.send(embed=err_embed(f"Error: {e}"))
    save_state()

@bot.command(name="greroll")
async def cmd_greroll(ctx, msg_id: int = 0):
    if not can_run(ctx,"greroll"): return await ctx.send(embed=err_embed("No permission."))
    g = giveaways[ctx.guild.id].get(msg_id)
    if not g: return await ctx.send(embed=err_embed("Giveaway not found."))
    ch = ctx.guild.get_channel(g["channel"])
    if ch:
        try:
            m = await ch.fetch_message(msg_id)
            react = discord.utils.get(m.reactions, emoji="🎉")
            users = [u async for u in react.users() if not u.bot]
            if users:
                w = random.choice(users)
                await ch.send(embed=make_embed("Reroll", f"New winner: {w.mention}"))
        except Exception as e: await ctx.send(embed=err_embed(f"Error: {e}"))

@bot.command(name="glist")
async def cmd_glist(ctx):
    if not can_run(ctx,"glist"): return await ctx.send(embed=err_embed("No permission."))
    gs = giveaways[ctx.guild.id]
    if not gs: return await ctx.send(embed=ok_embed("No giveaways."))
    await ctx.send(embed=make_embed("Giveaways", "\n".join(f"`{mid}` — {g['prize']} ({'active' if g['active'] else 'ended'})" for mid, g in gs.items())))

@bot.command(name="gdelete")
async def cmd_gdelete(ctx, msg_id: int = 0):
    if not can_run(ctx,"gdelete"): return await ctx.send(embed=err_embed("No permission."))
    if msg_id in giveaways[ctx.guild.id]:
        del giveaways[ctx.guild.id][msg_id]; save_state(); await ctx.send(embed=ok_embed("Deleted giveaway."))
    else: await ctx.send(embed=err_embed("Not found."))

# ==================================================================
# TICKETS / TAGS / POLLS / SUGGEST / REPORT
# ==================================================================
@bot.command(name="ticket")
async def cmd_ticket(ctx, *, args=""):
    if not can_run(ctx,"ticket"): return await ctx.send(embed=err_embed("No permission."))
    p = args.split(); sub = p[0].lower() if p else "list"
    if sub == "open":
        ticket_counter[ctx.guild.id] += 1; n = ticket_counter[ctx.guild.id]
        ch = await ctx.guild.create_text_channel(f"ticket-{n:04d}")
        tickets[ctx.guild.id][ch.id] = {"owner": ctx.author.id, "claimed": None, "notes": []}
        save_state(); await ctx.send(embed=ok_embed(f"Opened {ch.mention}."))
    elif sub == "close":
        if ctx.channel.id in tickets[ctx.guild.id]:
            del tickets[ctx.guild.id][ctx.channel.id]; save_state(); await ctx.channel.delete()
        else: await ctx.send(embed=err_embed("Not a ticket channel."))
    elif sub == "list":
        await ctx.send(embed=make_embed("Tickets", "\n".join(f"`{cid}` — <@{t['owner']}> claimed: {t['claimed']}" for cid, t in tickets[ctx.guild.id].items()) or "none"))
    elif sub == "claim":
        if ctx.channel.id in tickets[ctx.guild.id]:
            tickets[ctx.guild.id][ctx.channel.id]["claimed"] = ctx.author.id; save_state(); await ctx.send(embed=ok_embed("Claimed."))
    elif sub == "add" and len(p) > 1:
        uid = int(re.sub(r"[<@!>]", "", p[1]))
        await ctx.channel.set_permissions(ctx.guild.get_member(uid), read_messages=True, send_messages=True)
        await ctx.send(embed=ok_embed("Added user."))
    elif sub == "remove" and len(p) > 1:
        uid = int(re.sub(r"[<@!>]", "", p[1]))
        await ctx.channel.set_permissions(ctx.guild.get_member(uid), overwrite=None); await ctx.send(embed=ok_embed("Removed user."))
    else: await ctx.send(embed=err_embed("Usage: `ticket <open|close|list|claim|add|remove>`"))

@bot.command(name="tag")
async def cmd_tag(ctx, *, args=""):
    if not can_run(ctx,"tag"): return await ctx.send(embed=err_embed("No permission."))
    p = args.split(maxsplit=1)
    if not p: return await ctx.send(embed=err_embed("Usage: `tag <create|delete|list|info> [name] [content]`"))
    sub = p[0].lower()
    if sub == "create" and len(p) > 1:
        parts = p[1].split(maxsplit=1)
        if len(parts) < 2: return await ctx.send(embed=err_embed("Usage: `tag create <name> <content>`"))
        tags[ctx.guild.id][parts[0]] = {"content": parts[1], "owner": ctx.author.id}; save_state()
        await ctx.send(embed=ok_embed(f"Tag `{parts[0]}` created."))
    elif sub == "delete" and len(p) > 1:
        tags[ctx.guild.id].pop(p[1], None); save_state(); await ctx.send(embed=ok_embed("Tag deleted."))
    elif sub == "list":
        await ctx.send(embed=make_embed("Tags", f"`{', '.join(tags[ctx.guild.id].keys()) or 'none'}`"))
    elif sub == "info" and len(p) > 1:
        t = tags[ctx.guild.id].get(p[1])
        if not t: return await ctx.send(embed=err_embed("Not found."))
        await ctx.send(embed=make_embed(f"Tag: {p[1]}", t["content"]))
    else: await ctx.send(embed=err_embed("Unknown subcommand."))

@bot.command(name="poll")
async def cmd_poll(ctx, *, args=""):
    if not can_run(ctx,"poll"): return await ctx.send(embed=err_embed("No permission."))
    if not args: return await ctx.send(embed=err_embed("Usage: `poll <question> | opt1 | opt2 ...`"))
    parts = [x.strip() for x in args.split("|")]
    if len(parts) < 2: return await ctx.send(embed=err_embed("Need at least one option."))
    q, opts = parts[0], parts[1:]
    e = make_embed(f"Poll: {q}", "\n".join(f"{i+1}. {o}" for i, o in enumerate(opts)))
    msg = await ctx.send(embed=e)
    for i in range(len(opts)): await msg.add_reaction(chr(0x31+i) + "\ufe0f\u20e3")
    polls[ctx.guild.id][msg.id] = {"question": q, "options": opts, "channel": ctx.channel.id}
    save_state()

@bot.command(name="suggest")
async def cmd_suggest(ctx, *, text=""):
    if not can_run(ctx,"suggest"): return await ctx.send(embed=err_embed("No permission."))
    if not text: return await ctx.send(embed=err_embed("Specify a suggestion."))
    e = make_embed("Suggestion", f"{text}\n— {ctx.author.mention}")
    msg = await ctx.send(embed=e); await msg.add_reaction("👍"); await msg.add_reaction("👎")

@bot.command(name="report")
async def cmd_report(ctx, *, text=""):
    if not can_run(ctx,"report"): return await ctx.send(embed=err_embed("No permission."))
    if not text: return await ctx.send(embed=err_embed("Specify a report."))
    await ctx.send(embed=make_embed("Report Filed", text))
    clog(f"report by {ctx.author} in {ctx.guild.id}: {text}")

# ==================================================================
# PUBLIC UTILITY
# ==================================================================
@bot.command(name="ping")
async def cmd_ping(ctx):
    await ctx.send(embed=ok_embed(f"Pong! `{round(bot.latency*1000)}ms`"))

@bot.command(name="uptime")
async def cmd_uptime(ctx):
    await ctx.send(embed=ok_embed(f"Uptime: `{fmt_duration(time.time()-START_TIME)}`"))

@bot.command(name="serverinfo")
async def cmd_serverinfo(ctx):
    g = ctx.guild
    e = make_embed(g.name, f"Owner: {g.owner}\nMembers: `{g.member_count}`\nChannels: `{len(g.channels)}`\nRoles: `{len(g.roles)}`\nCreated: <t:{int(g.created_at.timestamp())}:R>")
    if g.icon: e.set_thumbnail(url=g.icon.url)
    await ctx.send(embed=e)

@bot.command(name="userinfo")
async def cmd_userinfo(ctx, member: discord.Member = None):
    m = member or ctx.author
    e = make_embed(str(m), f"ID: `{m.id}`\nJoined: <t:{int(m.joined_at.timestamp())}:R>\nCreated: <t:{int(m.created_at.timestamp())}:R>\nTop role: {m.top_role.mention}")
    e.set_thumbnail(url=m.display_avatar.url); await ctx.send(embed=e)

@bot.command(name="roleinfo")
async def cmd_roleinfo(ctx, *, name=""):
    r = discord.utils.get(ctx.guild.roles, name=name)
    if not r: return await ctx.send(embed=err_embed("Role not found."))
    await ctx.send(embed=make_embed(r.name, f"ID: `{r.id}`\nColor: `{r.color}`\nMembers: `{len(r.members)}`\nPosition: `{r.position}`"))

@bot.command(name="channelinfo")
async def cmd_channelinfo(ctx, channel: discord.TextChannel = None):
    ch = channel or ctx.channel
    await ctx.send(embed=make_embed(ch.name, f"ID: `{ch.id}`\nType: `{ch.type}`\nCreated: <t:{int(ch.created_at.timestamp())}:R>\nSlowmode: `{ch.slowmode_delay}`"))

@bot.command(name="avatar")
async def cmd_avatar(ctx, member: discord.Member = None):
    m = member or ctx.author
    await ctx.send(embed=make_embed(f"Avatar — {m}", thumb=m.display_avatar.url))

@bot.command(name="userbanner")
async def cmd_userbanner(ctx, member: discord.Member = None):
    m = member or ctx.author
    try:
        u = await bot.fetch_user(m.id)
        if u.banner: await ctx.send(embed=make_embed(f"Banner — {m}", thumb=u.banner.url))
        else: await ctx.send(embed=err_embed("No banner."))
    except: await ctx.send(embed=err_embed("No banner."))

@bot.command(name="servericon")
async def cmd_servericon(ctx):
    if ctx.guild.icon: await ctx.send(embed=make_embed("Server Icon", thumb=ctx.guild.icon.url))
    else: await ctx.send(embed=err_embed("No icon."))

@bot.command(name="serverbanner")
async def cmd_serverbanner(ctx):
    if ctx.guild.banner: await ctx.send(embed=make_embed("Server Banner", thumb=ctx.guild.banner.url))
    else: await ctx.send(embed=err_embed("No banner."))

@bot.command(name="membercount")
async def cmd_membercount(ctx):
    await ctx.send(embed=ok_embed(f"Members: `{ctx.guild.member_count}`"))

@bot.command(name="rolecount")
async def cmd_rolecount(ctx):
    await ctx.send(embed=ok_embed(f"Roles: `{len(ctx.guild.roles)}`"))

@bot.command(name="emojiinfo")
async def cmd_emojiinfo(ctx, *, name=""):
    em = discord.utils.get(ctx.guild.emojis, name=name)
    if not em: return await ctx.send(embed=err_embed("Emoji not found."))
    await ctx.send(embed=make_embed(em.name, f"ID: `{em.id}`\nAnimated: `{em.animated}`", thumb=str(em.url)))

@bot.command(name="boosters")
async def cmd_boosters(ctx):
    bs = [m for m in ctx.guild.members if m.premium_since]
    if not bs: return await ctx.send(embed=ok_embed("No boosters."))
    await ctx.send(embed=make_embed("Boosters", "\n".join(f"{m} — <t:{int(m.premium_since.timestamp())}:R>" for m in bs[:20])))

@bot.command(name="invites")
async def cmd_invites(ctx):
    inv = await ctx.guild.invites()
    if not inv: return await ctx.send(embed=ok_embed("No invites."))
    await ctx.send(embed=make_embed("Invites", "\n".join(f"{i.code} — {i.uses} uses" for i in inv[:20])))

@bot.command(name="permissions")
async def cmd_permissions(ctx, member: discord.Member = None):
    m = member or ctx.author
    perms = [p for p, v in m.guild_permissions if v]
    await ctx.send(embed=make_embed(f"Permissions — {m}", ", ".join(perms) or "none"))

@bot.command(name="id")
async def cmd_id(ctx, *, target=""):
    if not target:
        await ctx.send(embed=ok_embed(f"Guild: `{ctx.guild.id}`\nChannel: `{ctx.channel.id}`\nYou: `{ctx.author.id}`"))
    else: await ctx.send(embed=ok_embed(f"`{target}`"))

@bot.command(name="time")
async def cmd_time(ctx):
    await ctx.send(embed=ok_embed(f"UTC: `{datetime.utcnow().strftime('%Y-%m-%d %H:%M:%S')}`"))

@bot.command(name="botinfo")
async def cmd_botinfo(ctx):
    await ctx.send(embed=make_embed("Bot Info", f"Ping: `{round(bot.latency*1000)}ms`\nUptime: `{fmt_duration(time.time()-START_TIME)}`\nCommands: `{len(ALL_COMMANDS)}`"))

@bot.command(name="guildid")
async def cmd_guildid(ctx):
    await ctx.send(embed=ok_embed(f"`{ctx.guild.id}`"))

@bot.command(name="userid")
async def cmd_userid(ctx, member: discord.Member = None):
    m = member or ctx.author
    await ctx.send(embed=ok_embed(f"`{m.id}`"))

@bot.command(name="channelid")
async def cmd_channelid(ctx):
    await ctx.send(embed=ok_embed(f"`{ctx.channel.id}`"))

@bot.command(name="roleid")
async def cmd_roleid(ctx, *, name=""):
    r = discord.utils.get(ctx.guild.roles, name=name)
    await ctx.send(embed=ok_embed(f"`{r.id}`" if r else "Role not found."))

@bot.command(name="serverowner")
async def cmd_serverowner(ctx):
    await ctx.send(embed=ok_embed(f"Owner: {ctx.guild.owner} (`{ctx.guild.owner_id}`)"))

@bot.command(name="botstatus")
async def cmd_botstatus(ctx):
    await ctx.send(embed=ok_embed(f"Online — `{round(bot.latency*1000)}ms`"))

@bot.command(name="about")
async def cmd_about(ctx):
    await ctx.send(embed=make_embed("About", f"{BRAND} — {len(ALL_COMMANDS)} commands.\nBuilt with discord.py + Flask."))

@bot.command(name="version")
async def cmd_version(ctx):
    await ctx.send(embed=ok_embed("Version `1.3.0`"))

@bot.command(name="modules")
async def cmd_modules(ctx):
    mods = ["Public","Moderation","Destructive","Channel/Role","Welcomer","Automod","Giveaways","Tickets/Tags/Polls","Owner"]
    await ctx.send(embed=make_embed("Modules", "\n".join(f"• {m}" for m in mods)))

@bot.command(name="support")
async def cmd_support(ctx):
    await ctx.send(embed=ok_embed("Support: contact the bot owner."))

# ==================================================================
# HELP DROPDOWN VIEW
# ==================================================================
HELP_SECTIONS = {
    "Public": sorted(PUBLIC_COMMANDS), "Moderation": sorted(TRUSTED_COMMANDS),
    "Destructive": sorted(DESTRUCTIVE_COMMANDS), "Channel/Role": sorted(CHANNEL_COMMANDS),
    "Welcomer": sorted(WELCOME_COMMANDS), "Automod": sorted(AUTOMOD_COMMANDS),
    "Giveaways": sorted(GIVEAWAY_COMMANDS), "Tickets/Tags/Polls": sorted(TICKET_COMMANDS),
    "Owner": sorted(OWNER_COMMANDS),
}

class HelpSelect(discord.ui.Select):
    def __init__(self):
        options = [discord.SelectOption(label=name, description=f"{len(cmds)} commands")
                   for name, cmds in HELP_SECTIONS.items()]
        super().__init__(placeholder="Pick a command family…", min_values=1, max_values=1, options=options)
    async def callback(self, interaction: discord.Interaction):
        name = self.values[0]; cmds = HELP_SECTIONS[name]
        lines = [f"`{PREFIX}{c}`" for c in cmds]
        e = make_embed(f"Help — {name}", " ".join(lines) if lines else "none")
        e.set_footer(text=f"{BRAND} · {len(ALL_COMMANDS)} commands total")
        await interaction.response.edit_message(embed=e, view=self.view)

class HelpCloseButton(discord.ui.Button):
    def __init__(self):
        super().__init__(label="Close", style=discord.ButtonStyle.danger)
    async def callback(self, interaction: discord.Interaction):
        await interaction.response.edit_message(content="Help closed.", embed=None, view=None)

class HelpView(discord.ui.View):
    def __init__(self):
        super().__init__(timeout=180)
        self.add_item(HelpSelect()); self.add_item(HelpCloseButton())

@bot.command(name="help")
async def cmd_help(ctx, *, cmd=""):
    if cmd:
        if cmd in ALL_COMMANDS:
            await ctx.send(embed=make_embed(f"Help: {cmd}", f"Use `{PREFIX}{cmd}`."))
        else:
            await ctx.send(embed=err_embed("Unknown command."))
        return
    e = make_embed("Help", f"`{len(ALL_COMMANDS)}` commands across {len(HELP_SECTIONS)} families.\nUse the dropdown below, or `{PREFIX}help <command>`.")
    await ctx.send(embed=e, view=HelpView())

# ==================================================================
# EVENTS / WATCHERS
# ==================================================================
@bot.event
async def on_ready():
    clog(f"Logged in as {bot.user} ({bot.user.id})")
    print(f"[BOTNAME] {bot.user}", flush=True)
    for g in bot.guilds: clog(f"  guild: {g.name} ({g.id})")
    if BOOT_CHANNEL_ID:
        ch = bot.get_channel(BOOT_CHANNEL_ID)
        if ch:
            try:
                await ch.send(embed=_boot_embed())
                clog(f"boot embed sent to {BOOT_CHANNEL_ID}")
            except Exception as e:
                clog(f"boot embed fail: {e}")

@bot.event
async def on_command_error(ctx, error):
    if isinstance(error, commands.CommandNotFound): return
    if isinstance(error, commands.MissingRequiredArgument):
        await ctx.send(embed=err_embed(f"Missing argument: `{error.param.name}`"))
    elif isinstance(error, commands.BadArgument):
        await ctx.send(embed=err_embed(f"Bad argument: {error}"))
    else:
        await ctx.send(embed=err_embed(f"Error: {error}"))
        clog(f"cmd error: {error}")

@bot.event
async def on_message(message):
    if message.author.bot or not message.guild: return
    gid = message.guild.id
    cfg = automod_cfg[gid]
    if message.author.id not in cfg["whitelist"] and not (set(r.id for r in message.author.roles) & cfg["exempt_roles"]):
        content = message.content
        if cfg["anti_invite"] and re.search(r"discord\.(gg|com/invite)/\w+", content):
            await _automod_action(message, "invite link"); return
        if cfg["anti_link"] and re.search(r"https?://", content):
            await _automod_action(message, "link"); return
        if cfg["anti_caps"] and len(content) > 10 and sum(1 for c in content if c.isupper()) / len(content) > 0.7:
            await _automod_action(message, "caps"); return
        if cfg["anti_mention"] and len(message.mentions) > 5:
            await _automod_action(message, "mass mention"); return
        if cfg["anti_spam"]:
            dq = automod_msgs[gid][message.author.id]; prune_dq(dq, AUTOMOD_WINDOW); dq.append(time.time())
            if len(dq) >= AUTOMOD_MSG_LIMIT: await _automod_action(message, "spam"); return
        if cfg["anti_zalgo"] and any(0x300 <= ord(c) <= 0x36f for c in content):
            await _automod_action(message, "zalgo"); return
        for w in badwords[gid]:
            if w in content.lower(): await _automod_action(message, f"badword: {w}"); return
    _snipe[message.channel.id] = {"author": str(message.author), "content": message.content}
    await bot.process_commands(message)

async def _automod_action(message, reason):
    gid = message.guild.id; uid = message.author.id
    try: await message.delete()
    except: pass
    automod_strikes[gid][uid] += 1
    strikes = automod_strikes[gid][uid]
    cfg = automod_cfg[gid]; mode = cfg["punishment"]
    member = message.guild.get_member(uid)
    if member:
        if mode == "timeout":
            try: await member.timeout(timedelta(minutes=AUTOMOD_TIMEOUT_MIN), reason=f"Automod: {reason}")
            except: pass
        elif mode == "kick":
            try: await member.kick(reason=f"Automod: {reason}")
            except: pass
        elif mode == "ban":
            try: await member.ban(reason=f"Automod: {reason}")
            except: pass
        elif mode == "warn":
            warns[gid][uid].append({"reason": f"Automod: {reason}", "mod": 0, "time": time.time()}); save_state()
        elif mode == "automute":
            mt = cfg.get("mute_strikes", DEFAULT_MUTE_STRIKES)
            if strikes >= mt:
                try: await member.timeout(timedelta(minutes=AUTOMOD_TIMEOUT_MIN), reason=f"Automod automute: {reason}")
                except: pass
    if strikes >= AUTOMOD_ESCALATE and mode != "automute":
        try: await message.guild.ban(discord.Object(id=uid), reason=f"Automod escalate: {reason}")
        except: pass

@bot.event
async def on_message_edit(before, after):
    if before.author.bot: return
    _editsnipe[before.channel.id] = {"before": before.content, "after": after.content}

@bot.event
async def on_member_update(before, after):
    if after.is_timed_out() and after.id in autounmute_list[after.guild.id]:
        try: await after.timeout(None, reason="autounmute")
        except: pass

@bot.event
async def on_member_join(member):
    gid = member.guild.id
    dq = _join_times[gid][member.id]; prune_dq(dq, 60); dq.append(time.time())
    recent = sum(len(_join_times[gid][m]) for m in list(_join_times[gid]))
    if recent > 10 and not _raid_mode[gid]:
        _raid_mode[gid] = True
        await lockdown_guild(member.guild, True, "raid mode")
    if not member.bot and autorole[gid]["role"]:
        r = member.guild.get_role(autorole[gid]["role"])
        if r:
            try: await member.add_roles(r, reason="autorole")
            except: pass
    if member.bot and autorole_bots[gid]["role"]:
        r = member.guild.get_role(autorole_bots[gid]["role"])
        if r:
            try: await member.add_roles(r, reason="autorolebot")
            except: pass
    tmpl = auto_nickname[gid]["template"]
    if tmpl:
        nick = (tmpl.replace("{user}", member.name).replace("{count}", str(member.guild.member_count)).replace("{guild}", member.guild.name))[:32]
        try: await member.edit(nick=nick)
        except: pass
    w = welcome[gid]
    if w["channel"]:
        ch = member.guild.get_channel(w["channel"])
        if ch:
            msg = w["message"].replace("{mention}", member.mention).replace("{user}", str(member)).replace("{guild}", member.guild.name).replace("{count}", str(member.guild.member_count)).replace("{ordinal}", _ordinal(member.guild.member_count))
            try: await ch.send(msg)
            except: pass

@bot.event
async def on_member_remove(member):
    gid = member.guild.id; f = farewell[gid]
    if f["channel"]:
        ch = member.guild.get_channel(f["channel"])
        if ch:
            msg = f["message"].replace("{user}", str(member)).replace("{guild}", member.guild.name).replace("{count}", str(member.guild.member_count))
            try: await ch.send(msg)
            except: pass

@bot.event
async def on_audit_log_entry_create(entry):
    gid = entry.guild.id
    uid = entry.user.id if entry.user else None
    if uid in (None, OWNER_ID) or uid in whitelist[gid] or uid in trusted_admin[gid]: return
    if entry.user and entry.user.bot:
        if entry.action == discord.AuditLogAction.bot_add and bump(gid, "bot_add"):
            await punish(entry.guild, uid, "bot_add")
        return
    a = entry.action
    if a == discord.AuditLogAction.channel_delete and bump(gid, "channel_delete"): await punish(entry.guild, uid, "channel_delete")
    elif a == discord.AuditLogAction.channel_create and bump(gid, "channel_create"): await punish(entry.guild, uid, "channel_create")
    elif a == discord.AuditLogAction.role_delete and bump(gid, "role_delete"): await punish(entry.guild, uid, "role_delete")
    elif a == discord.AuditLogAction.role_create and bump(gid, "role_create"): await punish(entry.guild, uid, "role_create")
    elif a == discord.AuditLogAction.ban and bump(gid, "ban"): await punish(entry.guild, uid, "ban")
    elif a == discord.AuditLogAction.kick and bump(gid, "kick"): await punish(entry.guild, uid, "kick")
    elif a == discord.AuditLogAction.webhook_create and bump(gid, "webhook_create"): await punish(entry.guild, uid, "webhook_create")
    elif a == discord.AuditLogAction.role_update and bump(gid, "role_perm_update"): await punish(entry.guild, uid, "role_perm_update")
    elif a == discord.AuditLogAction.channel_overwrite_update and bump(gid, "overwrite_update"): await punish(entry.guild, uid, "overwrite_update")
    elif a == discord.AuditLogAction.guild_update and bump(gid, "guild_update"): await punish(entry.guild, uid, "guild_update")
    elif a == discord.AuditLogAction.emoji_delete and bump(gid, "emoji_delete"): await punish(entry.guild, uid, "emoji_delete")
    elif a == discord.AuditLogAction.sticker_delete and bump(gid, "sticker_delete"): await punish(entry.guild, uid, "sticker_delete")
    if entry.user and bump_betray(gid, uid, str(a)):
        await punish(entry.guild, uid, f"betray:{a}")

# ==================================================================
# LOOP / RUN
# ==================================================================
@tasks.loop(seconds=60)
async def _background_tasks():
    now = time.time()
    for (gid, uid), ts in list(pending_unmutes.items()):
        if ts <= now:
            g = bot.get_guild(gid)
            if g:
                m = g.get_member(uid)
                if m:
                    try: await m.timeout(None, reason="scheduled unmute")
                    except: pass
            pending_unmutes.pop((gid, uid), None)
    for gid, uids in list(autounmute_list.items()):
        g = bot.get_guild(gid)
        if not g: continue
        for uid in list(uids):
            m = g.get_member(uid)
            if m and m.is_timed_out():
                try: await m.timeout(None, reason="autounmute")
                except: pass
    for gid, rs in list(reminders.items()):
        for r in list(rs):
            if r["time"] <= now:
                g = bot.get_guild(gid)
                if g:
                    ch = g.get_channel(r["channel"])
                    if ch:
                        try: await ch.send(f"<@{r['user']}> reminder: {r['text']}")
                        except: pass
                rs.remove(r)
    save_state()

def _run_bot(token):
    try:
        print(f"[BOT_START] token=...{token[-6:]}", flush=True)
        load_state()
        _background_tasks.start()
        bot.run(token, log_handler=None)
        print("[BOT_EXIT] bot.run returned", flush=True)
    except BaseException:
        traceback.print_exc()
        print(f"[BOT_ERR] {token[-6:]} crashed", flush=True)

def _main():
    for t in BOT_TOKENS:
        if t:
            threading.Thread(target=_run_bot, args=(t,), daemon=True).start()
    print(f"[bot_run] started {len(BOT_TOKENS)} token(s); OWNER_ID={OWNER_ID}", flush=True)

if __name__ == "__main__":
    _main()
'''

# ==================================================================
# FLASK CONTROL DECK
# ==================================================================
_procs = {}
_reg_lock = threading.Lock()

def _log(line):
    try:
        with open(LOG_FILE, "a", encoding="utf-8") as f:
            f.write(line if line.endswith("\n") else line + "\n")
    except Exception: pass

def _tail_log(n=200):
    if not os.path.exists(LOG_FILE): return []
    try:
        with open(LOG_FILE, "r", encoding="utf-8", errors="replace") as f:
            return f.read().splitlines()[-n:]
    except Exception: return []

def _materialize_bot():
    with open(BOT_FILE, "w", encoding="utf-8") as f:
        f.write(BOT_SCRIPT.lstrip("\n"))

def _clean_token(t):
    t = (t or "").strip().strip('"').strip("'")
    if t.lower().startswith("bot "):
        t = t[4:].strip()
    return t

def _parse_tokens(payload):
    out = []
    single = _clean_token(payload.get("token"))
    if single: out.append(single)
    multi = (payload.get("multi_tokens") or "").strip()
    if multi:
        for t in re.split(r"[\s,]+", multi):
            t = _clean_token(t)
            if t: out.append(t)
    seen = set(); final = []
    for t in out:
        if t not in seen: seen.add(t); final.append(t)
    return final

def _spawn_one(name, token, owner_id, boot_channel_id=0):
    env = os.environ.copy()
    env["BOT_TOKENS"] = json.dumps([token])
    env["OWNER_ID"] = str(owner_id)
    env["BOOT_CHANNEL_ID"] = str(boot_channel_id or 0)
    logf = open(LOG_FILE, "a", encoding="utf-8")
    proc = subprocess.Popen([sys.executable, "-u", BOT_FILE],
                            stdout=logf, stderr=subprocess.STDOUT, env=env)
    with _reg_lock:
        _procs[name] = {"proc": proc, "start_time": time.time(), "username": None}
    _log(f"[app] spawned {name} pid={proc.pid}")
    return proc

def _stop_all():
    with _reg_lock:
        items = list(_procs.items()); _procs.clear()
    for name, info in items:
        p = info["proc"]
        try: p.terminate(); p.wait(timeout=5)
        except Exception:
            try: p.kill()
            except Exception: pass
        _log(f"[app] stopped {name} pid={p.pid}")

def _learn_usernames():
    if not os.path.exists(LOG_FILE): return
    try:
        with open(LOG_FILE, "r", encoding="utf-8", errors="replace") as f:
            lines = f.read().splitlines()[-200:]
    except Exception: return
    for ln in lines:
        if ln.startswith("[BOTNAME] "):
            name = ln[len("[BOTNAME] "):].strip()
            with _reg_lock:
                for k, info in reversed(list(_procs.items())):
                    if not info.get("username"):
                        info["username"] = name; break

def _snapshot_tokens():
    _learn_usernames()
    with _reg_lock:
        out = {}
        for name, info in _procs.items():
            out[name] = {"start_time": info["start_time"], "pid": info["proc"].pid,
                         "alive": info["proc"].poll() is None,
                         "username": info.get("username") or name}
        return out

@app.route("/", methods=["GET"])
def index():
    return send_from_directory(BASE_DIR, "index.html")

@app.route("/health", methods=["GET"])
def health():
    return jsonify({"status": "healthy"})

@app.route("/api/start", methods=["POST"])
def api_start():
    payload = request.get_json(silent=True) or {}
    tokens = _parse_tokens(payload)
    owner_id = (payload.get("owner_id") or "").strip()
    boot_channel = payload.get("boot_channel_id") or 0
    if not tokens: return jsonify({"error": "token required"}), 400
    if not owner_id: return jsonify({"error": "owner_id required"}), 400
    _materialize_bot()
    _stop_all()
    started = []
    for i, tok in enumerate(tokens):
        name = f"bot{i+1}_{tok[-6:]}"
        try:
            _spawn_one(name, tok, owner_id, boot_channel)
            started.append(name)
        except Exception as e:
            _log(f"[app] spawn fail {name}: {e}")
    return jsonify({"started": started, "count": len(started)})

@app.route("/api/stop", methods=["POST"])
def api_stop():
    _stop_all()
    return jsonify({"stopped": True})

@app.route("/api/logs", methods=["GET"])
def api_logs():
    return jsonify({"logs": _tail_log(200), "tokens": _snapshot_tokens()})

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT", 5000)))
