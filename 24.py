"""
24.py - the link opener for the "cl" job: the list in card-data (data/cl/cl.csv), read by the cl-reader extension.
It is the list reader (11.py) with one difference: a read's file is named after the read's own "name"
(<name>_<number>.json), not after a grader and a cert. .github/workflows/23.yml starts it on GitHub's computers,
so it keeps working with your laptop off.

For each link in your links file that isn't done yet, it:
  1. opens the page through your Decodo proxy, in a browser with your extension loaded;
  2. waits for Cloudflare's check to pass and for your extension to read the page;
  3. takes the extension's read and saves it to your inbox repo, in the same file format the
     extension uses, 100 reads per save (one git push), so GitHub's limit of about 500 API
     saves an hour doesn't apply.

The extension gets no key here, so it never sends anything itself (no double saves).
A link only counts as done once its read is safely saved. Progress is kept in opened.csv in the
results repo: one row per link, with its status.

To save proxy data, pages after the first on each proxy address skip pictures, fonts, video and
ad/tracking scripts, while the browser's cache keeps the site's own code from being downloaded
again for every page. If a page then gives no read, it's opened again in full, and after 3 of
those the whole run loads pages in full. Each run's summary shows what the proxy data went on.

The log only ever shows row numbers and counts - never links, page text or what was read.
Settings come from the env: section of 23.yml; the defaults are below.

Ctrl+C (or cancelling the run) finishes the pages in progress and saves before stopping. Pressed twice, it
closes the browsers at once and still saves what's been read.

By hand:  python 11.py plan | open
"""

import asyncio
import base64
import csv
import hashlib
import hmac
import json
import logging
import os
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import zlib
from datetime import datetime, timezone
from urllib.parse import quote, urlparse


def env(name, default):
    v = os.environ.get(name)
    return v.strip() if v and v.strip() else default


def env_bool(name, default):
    return env(name, "true" if default else "false").lower() in ("1", "true", "yes", "on")


def env_num(name, default):
    try:
        return type(default)(float(env(name, str(default))))
    except ValueError:
        return default


# ---------------- settings (set them in 23.yml) ----------------
LINKS_FILE = env("LINKS_FILE", "")  # "" = the CSV in the repo's top folder (links.csv if there are several)
LINK_COLUMN = env("LINK_COLUMN", "0")  # 0 = the first web address in each row; or a column number or heading
LIMIT = env_num("LIMIT", 50)  # most links one run opens (0 = no limit)
RUN_MINUTES = env_num("RUN_MINUTES", 300)  # stop opening links after this long (GitHub stops a job at 6 hours; 0 = no limit)
BROWSERS = env_num("BROWSERS", 2)  # browsers at once, each on its own proxy IP

USE_PROXY = env_bool("USE_PROXY", True)
PROXY_HOST = env("PROXY_HOST", "us.decodo.com")
PROXY_PORTS = env("PROXY_PORTS", "10001-10010")
PROXY_USER = env("PROXY_USER", "user-sp2e2o4qkx-sessionduration-30")
PASSWORD = os.environ.get("DECODO_PASSWORD", "").strip()  # GitHub secret; never printed

EXTENSION_FOLDER = env("EXTENSION_FOLDER", "cl-reader")  # the extension's folder in the results repo
# NAME_KEY: the key of a read whose value names its file: <name>_<number>.json (letters, digits, "-" and "_" are kept).
# A read without it is named after the key the extension keeps it under, so no read is lost over its name.
NAME_KEY = env("NAME_KEY", "name")
INBOX_REPO = env("INBOX_REPO", "driftcodedev/card-inbox")  # where reads are saved
INBOX_FOLDER = env("INBOX_FOLDER", "certs")  # folder in that repo
KEY = os.environ.get("CARD_INBOX_KEY", "").strip()  # GitHub key that can write to INBOX_REPO; never printed
KEY_WHERE = env("KEY_WHERE", "the CARD_INBOX_KEY secret")  # where that key is kept, for messages
# reads per save (the first save of a run is after 5, to check the key early); 25 on the Mac, so a hard stop loses little
BATCH = env_num("BATCH", 100 if os.environ.get("GITHUB_ACTIONS") else 25)

READ_WAIT_SECONDS = env_num("READ_WAIT_SECONDS", 25)  # longest wait for the extension's first read
SETTLE_SECONDS = env_num("SETTLE_SECONDS", 5)  # a read counts as finished after this long without changing
LOAD_WAIT_SECONDS = env_num("LOAD_WAIT_SECONDS", 10)  # longest wait for a page's last pieces once its HTML is in
LIGHT = env_bool("LIGHT", True)  # skip pictures, fonts, video and trackers (after each IP's first page)
HEADLESS = env_bool("HEADLESS", False)  # 23.yml runs a hidden screen, so a "visible" browser works there
MATCH_TIMEZONE = env_bool("MATCH_TIMEZONE", True)  # browser clock = the proxy IP's time zone
PAUSE_SECONDS = tuple(float(x) for x in (env("PAUSE_SECONDS", "1-3").split("-") + ["3"])[:2])
MAX_TRIES = env_num("MAX_TRIES", 3)  # a link that fails this many times is left alone
RETRY_FAILED = env_bool("RETRY_FAILED", False)  # try links that already failed MAX_TRIES times again
IP_CHECK_URL = env("IP_CHECK_URL", "https://ip.decodo.com/json")
# With LINK_KEY set (a secret), the progress file keeps a scrambled code for each link instead of the link itself, so
# it can be stored where others can see it (the scan list's progress is kept in the scrap repo). Without the secret
# the codes can't be turned back into links. The same link always gets the same code, so it's still opened once.
LINK_KEY = os.environ.get("LINK_KEY", "").strip()  # never printed
# For the scan list, where reads should show up fast:
#  - FAST_SAVE: one copy of the inbox (just its folder) stays open, and reads are saved in the background as soon as
#    they come in (with BATCH 1: each read on its own, or together with whatever came in during the last save);
#  - WATCH_MINUTES: once the list is done, the run stays open this long, checking the list every WATCH_EVERY seconds
#    (after REFRESH_LINKS, a command that brings the links file up to date) and opening new links straight away.
FAST_SAVE = env_bool("FAST_SAVE", False)
WATCH_MINUTES = env_num("WATCH_MINUTES", 0.0)
WATCH_EVERY = env_num("WATCH_EVERY", 25.0)
REFRESH_LINKS = env("REFRESH_LINKS", "")
NEWEST_FIRST = env_bool("NEWEST_FIRST", WATCH_MINUTES > 0)  # the scan run: the slab scanned last is read first
# A new show: you clear the list and start it over. Within a show the list only grows at the bottom, so when a link
# with a record is gone from the list, or sits higher up in it than before, the list was started over: the records
# are set aside and every link in it is opened again (a slab from an earlier show gets a fresh read).
RESTART_ON_CLEAR = env_bool("RESTART_ON_CLEAR", WATCH_MINUTES > 0)
# Fixed proxy addresses (the ISP plan) and a long list (the list run: it watches its list but never starts it over):
# when the site turns an address away ("too many lookups", or its security check won't let it through), that address
# rests ADDRESS_REST_MINUTES - twice as long each time it's turned away again, up to ADDRESS_REST_MAX_MINUTES - instead
# of the browser hopping straight to the next address. The link goes back in line without using a try, and when every
# address is resting, the run waits for the first one back instead of stopping. 0 = hop to the next address (scans).
ADDRESS_REST_MINUTES = env_num("ADDRESS_REST_MINUTES",
                               30.0 if USE_PROXY and WATCH_MINUTES > 0 and not RESTART_ON_CLEAR else 0.0)
ADDRESS_REST_MAX_MINUTES = env_num("ADDRESS_REST_MAX_MINUTES", 240.0)
if ADDRESS_REST_MINUTES > 0:  # and at least the pace your Mac ran the big list at: 3-8 seconds between pages
    PAUSE_SECONDS = (max(PAUSE_SECONDS[0], 3.0), max(PAUSE_SECONDS[1], 8.0))
# A second copy of every read, to share: SHARE_REPO gets the same files in SHARE_FOLDER, and its history is kept at one
# entry with no message (each save replaces it), so all it shows is the reads. Only this run may write to that repo.
SHARE_REPO = env("SHARE_REPO", "")
SHARE_FOLDER = env("SHARE_FOLDER", INBOX_FOLDER)
SHARE_KEY = os.environ.get("SHARE_KEY", "").strip()  # GitHub key that can write to SHARE_REPO; never printed
SHARE_KEY_WHERE = env("SHARE_KEY_WHERE", "the SCAN_RESULTS_KEY secret")
SHARE_NAME = env("SHARE_NAME", "scan results")  # the name its one entry shows
# Several machines on one list (the list run): PARTS machines work side by side, and this one opens only the links in
# share PART (1..PARTS). Every link belongs to exactly one share, so nothing is opened twice.
PARTS = max(1, env_num("PARTS", 1))
PART = min(max(1, env_num("PART", 1)), PARTS)
# Their progress goes into one shared file (SHARED_STATUS, in this repo's checkout). Each machine keeps its own in
# STATUS_FILE and merges it into the shared one every SHARE_STATUS_MINUTES and at the end - a finished link wins - so
# the machines never overwrite each other. Only scrambled codes are ever saved there (it needs LINK_KEY).
SHARED_STATUS = env("SHARED_STATUS", "")
SHARE_STATUS_MINUTES = env_num("SHARE_STATUS_MINUTES", 10.0)
# FAST_SAVE with several machines saving to the same repos: each saves at most once every SAVE_EVERY_SECONDS, with
# whatever came in meanwhile in the same save. 0 = save each read straight away (the scan run).
SAVE_EVERY_SECONDS = env_num("SAVE_EVERY_SECONDS", 0.0)
# ---------------------------------------------------------------

FIRST_BATCH = 5
PORT_COOLDOWN_SECONDS = 600
# A proxy address that stops getting through (a residential address whose owner went offline, say) is set aside
# this long; a residential port gets a new address when its 30-minute session ends.
DEAD_PORT_REST_SECONDS = 1800
PROXY_FAILURES = ("ERR_TUNNEL_CONNECTION_FAILED", "ERR_PROXY_CONNECTION_FAILED", "ERR_SOCKS_CONNECTION_FAILED",
                  "CONNECT tunnel failed")
# Decodo turns the login down (407) when the password is wrong or the plan has no data left; then nothing gets through
# on any port, so the run stops at once (and saves what's been read) instead of moving from port to port.
PROXY_LOGIN_REFUSED = ("Decodo turned down the proxy login: either the password is wrong or the plan is out of data. "
                       "Check Decodo's dashboard, the DECODO_PASSWORD secret and PROXY_USER in 23.yml.")
# A page that didn't load (the connection was closed, it took too long...) is the site's or the network's doing,
# not the browser's: the link gets another try later, and the browser isn't restarted (a restart opens a new
# window on your screen, and its first pages load in full). Only a browser that's actually broken is restarted.
PAGE_FAILURES = ("ERR_CONNECTION_CLOSED", "ERR_CONNECTION_RESET", "ERR_CONNECTION_REFUSED", "ERR_CONNECTION_TIMED_OUT",
                 "ERR_TIMED_OUT", "ERR_EMPTY_RESPONSE", "ERR_SSL_PROTOCOL_ERROR", "ERR_HTTP2_PROTOCOL_ERROR",
                 "ERR_QUIC_PROTOCOL_ERROR", "ERR_ABORTED", "Timeout")
BLOCKS_BEFORE_PAUSE = env_num("BLOCKS_BEFORE_PAUSE", 10)
PAUSE_ALL_MINUTES = env_num("PAUSE_ALL_MINUTES", 15.0)
PAUSES_BEFORE_STOP = env_num("PAUSES_BEFORE_STOP", 3)
ERRORS_BEFORE_STOP = 6
# Each failed page still costs proxy data, so a run stops by itself once too many of its recent pages failed
# (blocked, an error, or nothing for the extension to read): FAIL_STOP of the last FAIL_WINDOW. 0 = never.
FAIL_WINDOW = env_num("FAIL_WINDOW", 30)
FAIL_STOP = env_num("FAIL_STOP", 15)
FAILED = ("blocked", "error", "no read")
FULL_LOADS_BEFORE_LIGHT_OFF = 3
# A site whose pages load but have nothing for the extension to read, while the data is there when you look
# yourself, is usually holding its data back because its pages came too fast. So:
#  - a page with nothing to read goes back in the line for a second look at least SECOND_LOOK_AFTER seconds
#    later (with a longer wait for the read), while the browser carries on with other links;
#  - each site's pace follows how many of its last SITE_WINDOW pages came back empty (SITE_GAPS: that many
#    empty -> seconds between its pages), so one odd page barely matters and the pace recovers as reads return.
# Links from other sites carry on at full speed meanwhile.
SECOND_LOOK_AFTER = env_num("SECOND_LOOK_AFTER", 60.0)
# A page that says there have been too many lookups ("Your search activity has exceeded our limits") means the
# site has cut this address off for a while. That site is then left alone completely (SITE_REST_MINUTES, doubling
# each time it's still cut off, up to SITE_REST_MAX_MINUTES); its links wait in line without using up a try.
SITE_REST_MINUTES = env_num("SITE_REST_MINUTES", 15.0)
SITE_REST_MAX_MINUTES = env_num("SITE_REST_MAX_MINUTES", 120.0)
LIMIT_WORDS = ("exceeded our limits", "exceeded the limit", "too many requests", "too many searches",
               "rate limit exceeded", "you are being rate limited")
SITE_WINDOW = 10


def gaps(spec):
    """'5:180,3:60' -> ((5, 180.0), (3, 60.0)): that many of the last SITE_WINDOW pages empty -> seconds between pages."""
    out = []
    for part in str(spec).replace(" ", "").split(","):
        if ":" in part:
            n, g = part.split(":", 1)
            out.append((int(n), float(g)))
    return tuple(sorted(out, reverse=True))


# 5+ of the last 10 empty: one page every 3 min; and so on. The scan run eases off far less: scans include the odd
# misread or made-up barcode whose page simply has nothing on it, and a show's scans shouldn't wait for those.
SITE_GAPS = gaps(env("SITE_GAPS", "6:20" if WATCH_MINUTES > 0 else "5:180,3:60,2:20"))

REPO = os.path.abspath(env("REPO_DIR", "repo"))  # the results repo, checked out
WORK = os.path.abspath(env("WORK_DIR", os.path.join(tempfile.gettempdir(), "link-opener")))
INBOX_URL = env("INBOX_URL", "")  # for testing; normally built from INBOX_REPO and KEY
SHARE_URL = env("SHARE_URL", "")  # for testing; normally built from SHARE_REPO and SHARE_KEY
RUN_ID = env_num("GITHUB_RUN_ID", int(time.time()))
STATUS_FILE = os.path.join(REPO, env("STATUS_FILE", "opened.csv"))  # progress; a full path is used as it is

CHALLENGE_TITLES = ("just a moment", "verify you are human", "attention required", "checking your browser")
BLOCK_KINDS = {"challenge", "firewall", "fingerprint", "ip_ban", "rate_limit"}
BLOCK_NAMES = {"challenge", "firewall", "fingerprint", "ip ban", "rate limit"}  # (as they're written in the progress)

# ---------------- one signed-in account, at a careful pace (ACCOUNT_MODE) ----------------
# The site knows the account, so what counts is how the account behaves: one browser on one address, one page at a
# time, never faster than PAGE_EVERY_SECONDS, only in the night hours, a set number of pages a night, and a full stop
# at the first sign the site minds. Nothing is tried twice in a night and no other address is ever used.
ACCOUNT_MODE = env_bool("ACCOUNT_MODE", False)
SHARE_KEEP_DAYS = env_num("SHARE_KEEP_DAYS", 0.0)  # the "clean" step takes reads older than this out of SHARE_FOLDER
#   (going by the time at the end of each file's own name); 0 = everything is kept
SHARE_KEEP_PAUSE_NIGHTS = int(env_num("SHARE_KEEP_PAUSE_NIGHTS", 3))  # ...but nothing is taken out while the list has
#   been exactly the same this many nights running: then the reads may not have been filed yet
INBOX_SAVE = env_bool("INBOX_SAVE", True)  # False = no copy in INBOX_REPO: each read is saved straight to SHARE_REPO,
#   the only place it is kept (and it counts as saved once it's there)
NIGHT_ZONE = env("NIGHT_ZONE", "America/New_York")



def clock(text):
    """"10:30" or "10" -> minutes after midnight."""
    h, _, m = str(text).strip().partition(":")
    return int(h) * 60 + int(m or 0)


NIGHT_HOURS = tuple(clock(x) for x in env("NIGHT_HOURS", "2:00-10:30").split("-")[:2])  # a run may start between
#   these two times of day...
NIGHT_LATEST = clock(env("NIGHT_LATEST", "") or env("NIGHT_HOURS", "2:00-10:30").split("-")[1])  # ...and one that's
#   going may carry on until this time to finish the night's pages
NIGHT_START_SPREAD_MINUTES = env_num("NIGHT_START_SPREAD_MINUTES", 40.0)  # a night starts up to this long after
#   the hour, at another minute each night
NIGHT_PAGES = tuple(int(x) for x in re.findall(r"[0-9]+", env("NIGHT_PAGES", "925-950"))[:2])  # a night's pages: a
#   number in this range, another one each night (the site's own limit is about 1,000 a day for an account)
PAGE_EVERY_SECONDS = env_num("PAGE_EVERY_SECONDS", 15.0)  # never two pages closer together than this
SLOW_START_PAGES = int(env_num("SLOW_START_PAGES", 10))  # the first pages of a session...
SLOW_START_SECONDS = env_num("SLOW_START_SECONDS", 30.0)  # ...are this far apart
PACE_JITTER_SECONDS = env_num("PACE_JITTER_SECONDS", 6.0)  # up to this much longer, at random (never shorter)
STOP_REASONS = ("limit", "sign-in", "warning")  # a record's "reason": no more pages tonight
DONE_REASONS = ("no-card",)  # a record's "reason": nothing there, and there won't be - the link is done
BAD_IN_A_ROW = int(env_num("BAD_IN_A_ROW", 2))  # this many pages in a row with nothing read: no more pages tonight
ALERT_STOPS = ("limit", "sign-in", "warning", "turned away", "nothing read")  # these end the run as failed, so that
#   it gets noticed
COUNT_FILE = env("COUNT_FILE", "")  # the nights' page counts, kept beside the shared progress (numbers only)
ONLY_ACCOUNT = int(env_num("ONLY_ACCOUNT", 0))  # a run started by hand for one account: the others sit it out
TRY_PAGES = int(env_num("TRY_PAGES", 0))  # a trial started by hand: this many pages now, whatever the hour (they
#   count towards the night's number like any others)
SESSION_FOLDER = env("SESSION_FOLDER", "cl-session")  # in SHARE_REPO: each account's saved sign-in, as <account>.txt,
#   locked with SESSION_KEY - made by signing in by hand once (sign_in, below); nobody's password is kept anywhere
SESSION_KEY = os.environ.get("SESSION_KEY", "").strip()  # the key the saved sign-ins are locked with: the
#   CL_SESSION_KEY secret here, the same text as the key file 27.py made on the Mac. Never printed.
SESSION_KEY_WHERE = env("SESSION_KEY_WHERE", "the CL_SESSION_KEY secret")  # where that key is kept, for messages
SESSION_SAVE_PAGES = int(env_num("SESSION_SAVE_PAGES", 150))  # the sign-in is saved again this often, and at the end
SIGNIN_HELPER = env("SIGNIN_HELPER", "27.py")  # (what messages call the way to sign in)
SIGNIN_REAL_CHROME = env_bool("SIGNIN_REAL_CHROME", False)  # sign in with the Chrome on that computer instead
REREAD_AFTER_HOURS = env_num("REREAD_AFTER_HOURS", 12.0)  # every night starts at the top of the list as it is
#   then; a link is passed over only if it was opened less than this long ago (so: once a night, and a run that takes
#   over later the same night carries on where the last one stopped)
RETRY_DEAD_DAYS = env_num("RETRY_DEAD_DAYS", 7.0)  # a link that gave nothing MAX_TRIES nights running rests this long
STOP_FOLDER = env("STOP_FOLDER", "cl-stops")  # in SHARE_REPO: when a night stops because pages in a row gave nothing,
#   those pages' links and what each one said go here as one small file, for whoever keeps the list to look at
STOP_REST_DAYS = env_num("STOP_REST_DAYS", 3.0)  # ...and those links rest this long, so the next night doesn't stop
#   at the same place (they'd still be at the top of the list)
STOP_STATUS = "stopped here"  # how such a link is written in the progress
NIGHT = {"id": "", "quota": 0, "pages": 0, "stopped": "", "session": "", "list": ""}  # tonight, for this account
NIGHTS = {}  # (night, account) -> [pages, why it stopped, the sign-in's mark, the list's mark]: what this run knows,
#   for COUNT_FILE
SESSION = {"state": None, "mark": ""}  # the account's sign-in in use, and the mark of its saved file
LIST_NOW = {"mark": ""}  # the mark of the list as this run found it
EARLY = {"seconds": 0.0}  # how long until this account's start time tonight, when a run begins a little before it
SESSION_KEYS = []


def night_number(night, what, lo, hi):
    """A number from lo to hi that is the same whenever it's asked for that night and account (so a restart doesn't
    pick another one), differs from night to night, and can't be worked out without the key."""
    digest = hmac.new((LINK_KEY or "night").encode(), f"{what}|{night}|{PART}".encode(), hashlib.sha256).digest()
    return lo + int.from_bytes(digest[:4], "big") % (hi - lo + 1)


def clock_text(minutes):
    return f"{minutes // 60 % 24}:{minutes % 60:02d}"


def night_now(now=None):
    """(the night's name, True if a run may start now, True if a run that's going may open another page now).
    A night is named after the day it starts on in NIGHT_ZONE; if the hours run over midnight, the small hours belong
    to the evening before."""
    from datetime import timedelta
    from zoneinfo import ZoneInfo
    zone = ZoneInfo(NIGHT_ZONE)
    t = datetime.fromtimestamp(now if now is not None else time.time(), zone)
    a, b = NIGHT_HOURS
    if b - a >= 1440:
        return t.date().isoformat(), True, True
    at = t.hour * 60 + t.minute
    last = max(NIGHT_LATEST, b) if a < b else (NIGHT_LATEST if NIGHT_LATEST <= a else b)
    if a >= b:  # the hours run over midnight
        day = t.date() - timedelta(days=1) if at < max(b, last) else t.date()
        start, go_on = (at >= a or at < b), (at >= a or at < max(b, last))
    else:
        day, start, go_on = t.date(), a <= at < b, a <= at < last
    night = day.isoformat()
    EARLY["seconds"] = 0.0
    if NIGHT_START_SPREAD_MINUTES > 0 and (start or go_on):
        first = datetime(day.year, day.month, day.day, a // 60, a % 60, tzinfo=zone) + timedelta(
            minutes=night_number(night, "start", 0, int(NIGHT_START_SPREAD_MINUTES)))
        if start and t < first:  # the hours have begun, this account's own start time hasn't: a run waits for it
            EARLY["seconds"] = (first - t).total_seconds()
        start, go_on = start and t >= first, go_on and t >= first
    return night, start, go_on


def night_quota(night):
    return night_number(night, "pages", min(NIGHT_PAGES), max(NIGHT_PAGES))


def night_file():
    return os.path.join(os.path.dirname(os.path.abspath(STATUS_FILE)), "night.json")


def load_counts():
    """COUNT_FILE: {(night, account): [pages, why it stopped, the sign-in's mark, the list's mark]}."""
    rows = {}
    if COUNT_FILE and os.path.isfile(COUNT_FILE):
        with open(COUNT_FILE, newline="", encoding="utf-8") as f:
            for r in csv.DictReader(f):
                try:
                    rows[(r["night"], int(r["part"]))] = [int(r["pages"] or 0), r.get("stopped") or "",
                                                          r.get("session") or "", r.get("list") or ""]
                except (KeyError, ValueError):
                    pass
    return rows


def save_counts():
    """What this run knows of the nights goes into COUNT_FILE (its own count wins unless the file's is larger; the
    last 90 nights are kept)."""
    if not COUNT_FILE or not NIGHTS:
        return
    rows = load_counts()
    for k, mine in NIGHTS.items():
        if k not in rows or mine[0] >= rows[k][0]:
            rows[k] = list(mine)
    with open(COUNT_FILE, "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["night", "part", "pages", "stopped", "session", "list"])
        for (night, part), row in sorted(rows.items())[-90 * max(1, PARTS):]:
            w.writerow([night, part] + row)


def note_night():
    """Tonight's count, kept on this machine after every page (so a crash can't lose more than the page in hand)."""
    if not NIGHT["id"]:
        return
    NIGHTS[(NIGHT["id"], PART)] = [NIGHT["pages"], NIGHT["stopped"], NIGHT["session"], NIGHT["list"]]
    try:
        with open(night_file(), "w", encoding="utf-8") as f:
            json.dump(dict(NIGHT, part=PART), f)
    except OSError:
        pass


def recall_night():
    """The night this machine last worked on, from its own note (for saving the count after the run)."""
    try:
        with open(night_file(), encoding="utf-8") as f:
            local = json.load(f)
        if local.get("id") and local.get("part") == PART:
            NIGHT.update(id=local["id"], quota=int(local.get("quota") or 0), pages=int(local.get("pages") or 0),
                         stopped=local.get("stopped") or "", session=local.get("session") or "",
                         list=local.get("list") or "")
            NIGHTS[(NIGHT["id"], PART)] = [NIGHT["pages"], NIGHT["stopped"], NIGHT["session"], NIGHT["list"]]
    except (OSError, ValueError):
        pass


def load_night():
    """Sets NIGHT for the night it is now: its number of pages, how many are used, whether it was stopped.
    Returns True if a run may start at this hour."""
    night, inside, _ = night_now()
    pages, stopped, session, mark_ = load_counts().get((night, PART), [0, "", "", ""])
    known = NIGHTS.get((night, PART))
    if known is None:
        recall_night()
        known = NIGHTS.get((night, PART))
    if known is not None and known[0] >= pages:
        pages, stopped, session, mark_ = known
    NIGHT.update(id=night, quota=night_quota(night), pages=pages, stopped=stopped, session=session,
                 list=LIST_NOW["mark"] or mark_)
    return inside


def known_nights():
    """Every night on record: COUNT_FILE and what this run knows itself."""
    rows = load_counts()
    rows.update({k: v for k, v in NIGHTS.items() if k not in rows or v[0] >= rows[k][0]})
    return rows


def hours_since(stamp):
    """How long ago a progress record's time was, in hours (no time: very long ago)."""
    try:
        then = datetime.strptime(str(stamp), "%Y-%m-%d %H:%M UTC").replace(tzinfo=timezone.utc)
    except ValueError:
        return 1e9
    return (datetime.now(timezone.utc) - then).total_seconds() / 3600


def list_mark(links):
    """A short mark of the list as it is (which links, in which order) - to tell whether it has been changed."""
    return hashlib.sha256("\n".join(key_of(u) for _, u in links).encode("utf-8")).hexdigest()[:10]


def account_todo(mine, status, links):
    """ACCOUNT_MODE: tonight's links - the list as it is now, from the top - and a few words on the rest.
    Passed over: a link opened in the last REREAD_AFTER_HOURS (already done tonight), and one that gave nothing
    MAX_TRIES nights running (for RETRY_DEAD_DAYS). A link read on an earlier night is opened again - the list is
    made new for each night, so what's on it is what's wanted - unless the list hasn't changed since the last night
    that opened pages: then that night's work isn't done twice, and the run carries on down the same list."""
    mark_, night = list_mark(links), night_now()[0]
    LIST_NOW["mark"] = NIGHT["list"] = mark_
    before = sorted((n, row) for (n, part), row in known_nights().items() if part == PART and n < night and row[0] > 0)
    same = bool(before) and before[-1][1][3] == mark_
    todo, tonight, earlier, resting, stopped = [], 0, 0, 0, 0
    for row, link in mine:
        r = status.get(key_of(link))
        age = hours_since(r.get("time")) if r else 1e9
        if r is None:
            todo.append((row, link))
        elif age < REREAD_AFTER_HOURS:
            tonight += 1
        elif same and is_done(r):
            earlier += 1
        elif r["status"] == STOP_STATUS and age < STOP_REST_DAYS * 24:
            stopped += 1
        elif r["status"] != "saved" and r["tries"] >= MAX_TRIES and age < RETRY_DEAD_DAYS * 24:
            resting += 1
        else:
            todo.append((row, link))
    words = ", ".join(w for w in (
        f"{tonight:,} opened in the last {REREAD_AFTER_HOURS:g} hours" if tonight else "",
        f"{earlier:,} read before on this same list (it hasn't changed since the night of {before[-1][0]})" if earlier else "",
        f"{stopped:,} resting after a night stopped at them" if stopped else "",
        f"{resting:,} resting after giving nothing {MAX_TRIES} nights running" if resting else "") if w)
    return todo, words


def last_signin_stop():
    """(night, the sign-in's mark) of the last night this account ended on the site's sign-in page, or None."""
    mine = sorted((night, row) for (night, part), row in known_nights().items()
                  if part == PART and row[1] == "sign-in")
    return (mine[-1][0], mine[-1][1][2]) if mine else None


def account_gate():
    """ACCOUNT_MODE: "" if pages may be opened now, else why not. Leaves the account's saved sign-in in SESSION."""
    inside = load_night()
    if ONLY_ACCOUNT and ONLY_ACCOUNT != PART:
        return f"this run was started for account {ONLY_ACCOUNT} only"
    if not inside and not TRY_PAGES and EARLY["seconds"] <= 0:
        return (f"it's outside the hours a run may start in ({clock_text(NIGHT_HOURS[0])} to "
                f"{clock_text(NIGHT_HOURS[1])}, {NIGHT_ZONE})")
    if NIGHT["pages"] >= NIGHT["quota"]:
        return f"tonight's pages are done ({NIGHT['pages']})"
    if NIGHT["stopped"] and NIGHT["stopped"] != "sign-in" and not TRY_PAGES:
        return f"tonight's run was stopped ({NIGHT['stopped']}) and stays stopped until tomorrow night"
    state, mark_, why = load_session()
    if state is None:
        if SESSION_KEY_WHERE in why:  # the key, not the sign-in: nothing to sign in again for
            return (f"account {PART}'s saved sign-in can't be used ({why}). Copy the text of cl-session-key.txt (in "
                    "the home folder on the Mac) into the CL_SESSION_KEY secret in this repo: Settings > Secrets "
                    "and variables > Actions. The next run picks it up")
        return (f"account {PART} isn't signed in for this run ({why}). Sign in with {SIGNIN_HELPER} on the Mac; "
                "the next run picks it up")
    dead = last_signin_stop()
    if dead and dead[1] == mark_:
        return (f"account {PART}'s saved sign-in stopped working (the night of {dead[0]}). Sign in again with "
                f"{SIGNIN_HELPER} on the Mac; the next run picks it up")
    if NIGHT["stopped"]:  # signed in again since (or a trial by hand): tonight carries on
        NIGHT["stopped"] = ""
        note_night()
    SESSION.update(state=state, mark=mark_)
    return ""


# ---- the account's saved sign-in ----
def session_keys():
    if not SESSION_KEYS:
        master = hashlib.pbkdf2_hmac("sha256", SESSION_KEY.encode("utf-8"), b"cl-session|v1", 200000, 32)
        SESSION_KEYS.extend((hmac.new(master, b"lock", hashlib.sha256).digest(),
                             hmac.new(master, b"seal", hashlib.sha256).digest()))
    return SESSION_KEYS


def session_stream(key, nonce, n):
    return b"".join(hmac.new(key, nonce + i.to_bytes(8, "big"), hashlib.sha256).digest() for i in range(n // 32 + 1))


def lock_session(state):
    """The sign-in as text nobody can read or alter without SESSION_KEY (scrambled, then sealed)."""
    lock, seal_ = session_keys()
    data = zlib.compress(json.dumps(state, ensure_ascii=False, separators=(",", ":")).encode("utf-8"), 9)
    data += os.urandom(-len(data) % 1024)  # (zlib ignores what follows its end; this hides the exact size)
    nonce = os.urandom(16)
    body = bytes(a ^ b for a, b in zip(data, session_stream(lock, nonce, len(data))))
    raw = b"CLS1" + nonce + hmac.new(seal_, b"CLS1" + nonce + body, hashlib.sha256).digest() + body
    text = base64.b64encode(raw).decode("ascii")
    return "\n".join(text[i:i + 76] for i in range(0, len(text), 76)) + "\n"


def unlock_session(text):
    """The sign-in lock_session() locked (None if it wasn't locked with this SESSION_KEY, or was altered)."""
    try:
        raw = base64.b64decode("".join(str(text).split()), validate=True)
        lock, seal_ = session_keys()
        head, nonce, tag, body = raw[:4], raw[4:20], raw[20:52], raw[52:]
        if not SESSION_KEY or head != b"CLS1" or not hmac.compare_digest(
                tag, hmac.new(seal_, head + nonce + body, hashlib.sha256).digest()):
            return None
        data = bytes(a ^ b for a, b in zip(body, session_stream(lock, nonce, len(body))))
        state = json.loads(zlib.decompressobj().decompress(data).decode("utf-8"))
        return state if isinstance(state, dict) else None
    except Exception:
        return None


def session_mark(text):
    return hashlib.sha256("".join(str(text).split()).encode("ascii", "ignore")).hexdigest()[:10]


def load_session():
    """(the account's saved sign-in, the mark of its file, "") - or (None, "", why there's none to use)."""
    if not SESSION_KEY:
        return None, "", f"{SESSION_KEY_WHERE} isn't set"
    if not (SHARE_REPO and (SHARE_KEY or SHARE_URL)):
        return None, "", f"{SHARE_KEY_WHERE} isn't set"
    name = f"{SESSION_FOLDER}/{PART}.txt"
    try:
        with SHARE_LOCK:
            share_open()
            rc, out = share_git(["fetch", "-q", "--depth", "1", "origin", f"+{SHARE_REF}:{SHARE_TIP}"])
            if rc != 0 and "couldn't find remote ref" not in out.lower():
                return None, "", f"couldn't look in {share_name()} ({out.strip()[:100]})"
            base = share_open()
            rc, out = share_git(["ls-tree", "--name-only", base, name]) if base else (0, "")
            if rc != 0 or name not in out.split("\n"):
                return None, "", "no sign-in is saved for it yet"
            rc, out = share_git(["cat-file", "-p", f"{base}:{name}"])  # (downloads that one file)
            if rc != 0:  # asked for by its id instead, then read
                rc, blob = share_git(["rev-parse", f"{base}:{name}"])
                if rc == 0:
                    share_git(["fetch", "-q", "origin", blob.strip()])
                    rc, out = share_git(["cat-file", "-p", blob.strip()])
    except ShareRefused as e:
        return None, "", str(e)
    except Exception as e:
        return None, "", f"couldn't look in {share_name()} ({short(e)})"
    if rc != 0:
        return None, "", "its saved sign-in couldn't be downloaded"
    state = unlock_session(out)
    if state is None:
        return None, "", f"{SESSION_KEY_WHERE} isn't the same text as the key it was locked with"
    return state, session_mark(out), ""


def site_base(url):
    """The site a page belongs to: its registered name, without www or other prefixes."""
    host = (urlparse(url).hostname or "").lower()
    try:
        from tld import get_fld
        found = get_fld(url, fail_silently=True)
        if found:
            return found.lower()
    except Exception:
        pass
    parts = host.split(".")
    return ".".join(parts[-2:]) if len(parts) > 2 and not parts[-1].isdigit() else host


def trim_session(state, sites):
    """Only the cookies and storage of `sites` - nothing of any other site the browser has been to."""
    def mine(host):
        host = (host or "").lstrip(".").lower()
        return any(host == s or host.endswith("." + s) for s in sites)

    return {"cookies": [c for c in (state.get("cookies") or []) if mine(c.get("domain"))],
            "origins": [o for o in (state.get("origins") or []) if mine(urlparse(o.get("origin") or "").hostname)]}


def same_session(a, b):
    def canon(s):
        return json.dumps([sorted(s.get("cookies") or [], key=lambda c: (c.get("domain"), c.get("path"), c.get("name"))),
                           sorted(s.get("origins") or [], key=lambda o: o.get("origin") or "")], sort_keys=True)

    return canon(a) == canon(b)


async def keep_session(worker, job):
    """The browser's sign-in as it is now is saved (locked) for the next night, if it changed since it was saved."""
    old = SESSION["state"]
    if not old or worker.browser is None:
        return
    try:
        now = await worker.take_session()
    except Exception as e:
        say(f"Couldn't take the browser's sign-in for safekeeping ({short(e)}); the last saved one stays.")
        return
    if not (now["cookies"] or now["origins"]) or same_session(now, old):
        return  # (never an empty one over a good one)
    new = dict(old, cookies=now["cookies"], origins=now["origins"],
               saved=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
    text = lock_session(new)
    try:
        await asyncio.to_thread(share_save, [(f"{PART}.txt", text.encode("ascii"))], SESSION_FOLDER)
    except Exception as e:
        say(f"Couldn't save the sign-in for the next night ({short(e)}); the last saved one stays.")
        return
    SESSION.update(state=new, mark=session_mark(text))


async def save_stop(job, pages):
    """A night stopped because pages in a row gave nothing: their links, and what each one said, are saved as one
    file in STOP_FOLDER of SHARE_REPO (never in the log), and the links rest for STOP_REST_DAYS. True if saved."""
    for p in pages:
        r = job.status.get(key_of(p["link"]))
        if r is None or r["status"] != "read":  # (a page that said "no card" is settled: it has its own record)
            mark(job, p["row"], p["link"], STOP_STATUS, count_try=False)
    stamp = datetime.now(timezone.utc)
    doc = {"night": NIGHT["id"], "account": PART, "stopped": "nothing read",
           "at": stamp.strftime("%Y-%m-%dT%H:%M:%SZ"), "rest_days": STOP_REST_DAYS,
           "pages": [{"row": p["row"], "link": p["link"], "reason": p["reason"], "note": p["note"]} for p in pages]}
    name = f"stop_{NIGHT['id']}_account{PART}_{int(stamp.timestamp() * 1000)}.json"
    data = json.dumps(doc, ensure_ascii=False, indent=1).encode("utf-8")
    try:
        await asyncio.to_thread(share_save, [(name, data)], STOP_FOLDER)
        return True
    except Exception as e:
        say(f"Couldn't save the pages' links to {share_name()} ({short(e)}).")
        return False


def sort_records(reads, late=False):
    """ACCOUNT_MODE: what the extension left for a page -> (records worth saving, was the card read, the reason to
    stop for the night or "", the reasons seen). A read has "status": "read" (also under a warning); "no-card" is
    saved too, as the answer for that link; the rest ("nothing" with any other reason) is not saved.
    late = records that turned up after their own page's turn: only reads are kept, and only the daily limit counts
    as a reason to stop (anything else is said again by the next page, if it's still so)."""
    keep, read, reasons = {}, False, []
    for key, rec in (reads or {}).items():
        if not isinstance(rec, dict):
            continue
        reason, status = str(rec.get("reason") or ""), str(rec.get("status") or "")
        if reason:
            reasons.append(reason)
        if status == "read" or (not status and not reason):
            keep[key], read = rec, True
        elif reason in DONE_REASONS and not late:
            keep[key] = rec
    halt = next((r for r in (("limit",) if late else STOP_REASONS) if r in reasons), "")
    return keep, read, halt, reasons
TRACKERS = {
    "google-analytics.com", "googletagmanager.com", "doubleclick.net", "googlesyndication.com",
    "googleadservices.com", "adservice.google.com", "connect.facebook.net", "facebook.net", "hotjar.com",
    "hotjar.io", "clarity.ms", "segment.com", "segment.io", "cdn.segment.com", "bat.bing.com",
    "scorecardresearch.com", "quantserve.com", "criteo.com", "criteo.net", "taboola.com", "outbrain.com",
    "adsrvr.org", "amazon-adsystem.com", "analytics.tiktok.com", "sc-static.net", "ct.pinterest.com",
    "js-agent.newrelic.com", "bam.nr-data.net", "fullstory.com", "mouseflow.com", "crazyegg.com",
    "optimizely.com", "branch.io", "adnxs.com", "rubiconproject.com", "pubmatic.com", "casalemedia.com",
    "moatads.com", "chartbeat.com", "mixpanel.com", "amplitude.com", "heap.io", "intercomcdn.com",
}
# Blocked through the browser's debugging channel, not Playwright routing: routing turns the cache off,
# which made every page download the site's code again (2.4 MB a page in the first real run).
BLOCK_PATTERNS = ([{"resourceType": t, "requestStage": "Request"} for t in ("Image", "Media", "Font")]
                  + [{"urlPattern": p, "requestStage": "Request"} for d in sorted(TRACKERS) for p in (f"*://{d}/*", f"*://*.{d}/*")])
SECRETS = [s for s in (PASSWORD, KEY, LINK_KEY, SHARE_KEY, SESSION_KEY) if len(s) >= 6]  # (links with a password in them are hidden whole anyway)
URL_RE = re.compile(r"""\b(?:https?|wss?|file)://[^\s"'<>)]+""", re.I)
HOSTS_RE = None  # the hostnames in the links file, hidden from all output
# ATTACH: each read's file also gets what the page itself says about the card, as new keys after the extension's own
# (none of those is touched): "spec" = the number in the page's spec link; with ATTACH_DATA, on a page without such a
# link, "data" = the page's own answers that name the cert, and the link addresses, picture addresses, attributes and
# scripts in the page that hold a number. Nothing extra is asked of the site.
ATTACH = env_bool("ATTACH", False)
ATTACH_DATA = env_bool("ATTACH_DATA", False)
ATTACH_MAX_BYTES = int(float(os.environ.get("ATTACH_MAX_BYTES", "") or 20000))
EXTRAS = {}  # the extension's key of a read -> the extra keys for its file
ATTACHED = {"spec": 0, "data": 0, "chars": 0}  # how many reads got an extra key this run (for the log)
# With a word in ATTACH_LINK_WORD "data" is only {"links": [...]}: the page's links whose address holds this word and a
# digit (own-site ones as path + query). A page without such a link gets no "data".
ATTACH_LINK_WORD = os.environ.get("ATTACH_LINK_WORD", "").strip().lower()
JS_SPEC = r"""() => {
  for (const a of document.querySelectorAll('a[href*="/spec/"]')) {
    const m = /\/spec\/[a-z0-9-]+\/(\d{1,12})(?:[\/?#]|$)/i.exec(a.getAttribute('href') || '');
    if (m) return m[1];
  }
  return '';
}"""
JS_DATA = r"""(cert) => {
  const NUM = /(?<![0-9])[0-9]{5,9}(?![0-9])/;
  const two = h => h.split('.').slice(-2).join('.'), mine = two(location.hostname);
  const has = s => NUM.test(cert ? (s || '').split(cert).join(' ') : (s || ''));  // a number that isn't the cert
  const uniq = a => [...new Set(a)];
  const links = [], pictures = [], attributes = [], scripts = [];
  for (const a of document.querySelectorAll('a[href]')) {
    let u; try { u = new URL(a.href, location.href); } catch (x) { continue; }
    const p = u.pathname + u.search;
    if (p.length <= 400 && has(p)) links.push(two(u.hostname) === mine ? p : u.href);
  }
  for (const el of document.querySelectorAll('img, source')) {
    const s = el.getAttribute('src') || el.getAttribute('srcset') || '';
    if (s.length <= 400 && has(s)) pictures.push(s);
  }
  const skip = new Set(['href', 'src', 'srcset', 'style', 'class', 'd', 'points', 'viewbox', 'transform']);
  for (const el of document.querySelectorAll('*')) for (const a of el.attributes) {
    if (!skip.has(a.name.toLowerCase()) && a.value.length <= 300 && has(a.value)) attributes.push(a.name + '=' + a.value);
  }
  for (const s of document.querySelectorAll('script:not([src])')) {
    const t = s.textContent || '';
    if (cert && t.includes(cert)) scripts.push(t);
  }
  return {links: uniq(links).slice(0, 40), pictures: uniq(pictures).slice(0, 20),
          attributes: uniq(attributes).slice(0, 40), scripts: scripts.slice(0, 4)};
}"""
JS_LINKS = r"""(word) => {
  const two = h => h.split('.').slice(-2).join('.'), mine = two(location.hostname), out = [];
  for (const a of document.querySelectorAll('a[href]')) {
    let u; try { u = new URL(a.href, location.href); } catch (x) { continue; }
    const p = u.pathname + u.search;
    if (p.length <= 400 && p.toLowerCase().includes(word) && /[0-9]/.test(p))
      out.push(two(u.hostname) === mine ? p : u.href);
  }
  return [...new Set(out)].slice(0, 10);
}"""


def page_data(parts, answers, room):
    """The "data" key for a read: the page's own answers that name the cert, and what JS_DATA found in the page.
    Empty parts are left out; when it wouldn't fit in `room` characters the scripts go first, then the answers.
    Returns (data or None, the sizes of its parts)."""
    data = {}
    if answers:
        data["answers"] = answers
    for k in ("links", "pictures", "attributes", "scripts"):
        if (parts or {}).get(k):
            data[k] = parts[k]
    size = lambda d: len(json.dumps(d, ensure_ascii=False, separators=(",", ":")))
    sizes = {k: size(v) for k, v in data.items()}
    for k in ("scripts", "answers", "attributes", "pictures", "links"):
        if data and size(data) > room:
            data.pop(k, None)
    return (data or None), sizes
csv.field_size_limit(min(sys.maxsize, 2**31 - 1))


# ---------- privacy and output ----------
def mask(text):
    text = URL_RE.sub("[link]", str(text))
    if HOSTS_RE is not None:
        text = HOSTS_RE.sub("[the site]", text)
    for s in SECRETS:
        text = text.replace(s, "[secret]").replace(quote(s, safe=""), "[secret]")
    return text


def say(msg):
    print(f"[{datetime.now(timezone.utc):%H:%M:%S}] {mask(msg)}", flush=True)


class MaskLogs(logging.Filter):
    def filter(self, record):
        msg = re.sub(r"\s*Call log:(?:\n\s+-[^\n]*)*\s*", " ", record.getMessage())  # Playwright's step list
        record.msg, record.args = mask(msg), None
        return True


def short(e):
    return mask(f"{type(e).__name__}: {str(e).splitlines()[0] if str(e) else ''}")[:180]


class Stop(Exception):
    """Something the owner has to fix; the run stops and says what."""


def summary(lines):
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if path:
        with open(path, "a", encoding="utf-8") as f:
            f.write("\n".join(mask(l) for l in lines) + "\n\n")


def output(**values):
    path = os.environ.get("GITHUB_OUTPUT")
    if path:
        with open(path, "a", encoding="utf-8") as f:
            for k, v in values.items():
                f.write(f"{k}={mask(v)}\n")


def now_utc():
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")


def to_int(v, default=0):
    try:
        return int(float(v))
    except (TypeError, ValueError):
        return default


def status_name(kind):
    return {"not_found": "not found", "ip_ban": "ip ban", "rate_limit": "rate limit"}.get(kind, kind or "error")


# ---------- the links file ----------
URL_IN_CELL = re.compile(r"""(?:https?://|www\.)[^\s"'<>)]+""", re.I)
NOT_LINKS = re.compile(r"(results(-\d+)?|opened)\.csv", re.I)


def cell_link(text):
    m = URL_IN_CELL.search(text or "")
    if not m:
        return ""
    link = m.group(0).rstrip(".,;")
    return link if link.lower().startswith("http") else "https://" + link


def links_path():
    if LINKS_FILE:
        path = os.path.join(REPO, LINKS_FILE)
        return path if os.path.isfile(path) else None
    names = sorted(n for n in os.listdir(REPO) if n.lower().endswith(".csv") and not NOT_LINKS.fullmatch(n))
    if not names:
        return None
    pick = next((n for n in names if n.lower() == "links.csv"), names[0])
    if len(names) > 1:
        say(f"There are {len(names)} CSV files in the top folder; using "
            f"{'links.csv' if pick.lower() == 'links.csv' else 'the first one by name'}. Set LINKS_FILE in 23.yml to choose.")
    return os.path.join(REPO, pick)


def hide_hosts(links):
    global HOSTS_RE
    hosts = set()
    for _, link in links:
        h = (urlparse(link).hostname or "").lower()
        if h:
            hosts.update({h, h[4:] if h.startswith("www.") else h})
    if hosts:
        parts = sorted((re.escape(h) for h in hosts), key=len, reverse=True)
        HOSTS_RE = re.compile(r"(?<![\w.-])(?:" + "|".join(parts) + r")(?![\w-])", re.I)


def read_links():
    """[(row, link)] in file order, one per row that has a link. Row 1 is the file's first line."""
    path = links_path()
    if path is None:
        return None
    with open(path, newline="", encoding="utf-8-sig", errors="replace") as f:
        text = f.read()
    try:
        dialect = csv.Sniffer().sniff(text[:20000], delimiters=",;\t|")
    except csv.Error:
        dialect = csv.excel
    rows = list(csv.reader(text.splitlines(), dialect))
    column = None
    if LINK_COLUMN.isdigit() and int(LINK_COLUMN) > 0:
        column = int(LINK_COLUMN) - 1
    elif not LINK_COLUMN.isdigit() and rows:
        heads = [h.strip().lower() for h in rows[0]]
        if LINK_COLUMN.lower() not in heads:
            raise Stop("LINK_COLUMN in 23.yml names a column heading that isn't in the links file.")
        column = heads.index(LINK_COLUMN.lower())
    links, empty, seen = [], 0, set()
    for i, row in enumerate(rows, start=1):
        cells = [row[column]] if column is not None and column < len(row) else ([] if column is not None else row)
        link = next((cell_link(c) for c in cells if cell_link(c)), "")
        if not link:
            empty += any(c.strip() for c in row)
            continue
        if link not in seen:
            seen.add(link)
            links.append((i, link))
    hide_hosts(links)
    if empty > max(5, len(links)):
        say("Most rows of the links file have no web address in them. If it came from a spreadsheet with "
            "clickable links, the export may have kept only the link text - export again with the addresses showing.")
    return links


# ---------- opened.csv ----------
STATUS_COLS = ["row", "link", "status", "tries", "time", "run"]


def load_status(path=None):
    path = path or STATUS_FILE
    status = {}
    if os.path.exists(path):
        with open(path, newline="", encoding="utf-8-sig", errors="replace") as f:
            for r in csv.DictReader(f):
                if r.get("link"):
                    status[r["link"]] = {"row": to_int(r.get("row")), "link": r["link"], "status": r.get("status") or "",
                                         "tries": to_int(r.get("tries")), "time": r.get("time") or "", "run": r.get("run") or ""}
    return status


def save_status(status, path=None):
    path = path or STATUS_FILE
    with open(path + ".tmp", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, STATUS_COLS)
        w.writeheader()
        for r in sorted(status.values(), key=lambda r: (r["row"], r["link"])):
            w.writerow({k: r.get(k, "") for k in STATUS_COLS})
    os.replace(path + ".tmp", path)


def status_rank(r):
    """Which of two records of the same link counts: a finished one, then the one with more tries, then the newer."""
    if ACCOUNT_MODE:  # (a link is opened again on later nights: its newest record is the one that counts)
        return r.get("time") or "", r.get("status") in ("saved", "not found"), to_int(r.get("tries"))
    return r.get("status") in ("saved", "not found"), to_int(r.get("tries")), r.get("time") or ""


def merge_status(into, records):
    for k, r in records.items():
        if k not in into or status_rank(r) > status_rank(into[k]):
            into[k] = r
    return into


def in_my_part(link):
    """PARTS: True if this link is in this machine's share of the list."""
    return PARTS <= 1 or int(hashlib.sha256(link.encode("utf-8")).hexdigest()[:8], 16) % PARTS == PART - 1


SHARED_LOCK = threading.Lock()


def push_shared_status(records):
    """SHARED_STATUS: merges this machine's progress into the shared file and saves that to GitHub. True if saved."""
    if not SHARED_STATUS or not LINK_KEY:  # (never save links themselves where others can see them)
        return False
    folder, name = os.path.dirname(os.path.abspath(SHARED_STATUS)), os.path.basename(SHARED_STATUS)
    branch = os.environ.get("GITHUB_REF_NAME") or "main"
    who = ["-c", "user.name=github-actions[bot]", "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
           "-c", "commit.gpgsign=false"]
    out = ""
    with SHARED_LOCK:
        for attempt in range(8):
            rc, out = git(["fetch", "-q", "--depth", "1", "origin", f"refs/heads/{branch}"], cwd=folder, timeout=120)
            if rc == 0:
                rc, out = git(["reset", "-q", "--hard", "FETCH_HEAD"], cwd=folder, timeout=60)
            if rc != 0:
                break
            merged = merge_status(load_status(SHARED_STATUS), records)
            save_status(merged, SHARED_STATUS)
            git(["add", name], cwd=folder)
            if ACCOUNT_MODE and COUNT_FILE:
                save_counts()
                git(["add", os.path.basename(COUNT_FILE)], cwd=folder)
            if git(["diff", "--cached", "--quiet"], cwd=folder)[0] == 0:
                return True  # nothing new
            done = sum(1 for r in merged.values() if r["status"] in ("saved", "not found"))
            rc, out = git(who + ["commit", "-q", "-m", f"{name}: progress ({done:,} done)"], cwd=folder)
            if rc == 0:
                rc, out = git(["push", "-q", "origin", f"HEAD:refs/heads/{branch}"], cwd=folder, timeout=120)
            if rc == 0:
                return True
            time.sleep(random.uniform(2, 6) + attempt)  # another machine saved just then: take theirs and go again
    say(f"Couldn't save the shared progress ({out.strip()[:120]}); it goes up next time.")
    return False


def key_of(link):
    """How a link is recorded in the progress file: the link itself, or its scrambled code when LINK_KEY is set."""
    if not LINK_KEY:
        return link
    return hmac.new(LINK_KEY.encode("utf-8"), link.encode("utf-8"), hashlib.sha256).hexdigest()


def is_done(r):
    if r is None:
        return False
    if r["status"] in ("saved", "not found"):
        return True
    return (not RETRY_FAILED) and r["tries"] >= MAX_TRIES


def list_restarted(links, status):
    """RESTART_ON_CLEAR: True when the list was cleared and started over - a link with a record is gone from it, or
    sits higher up than it did (within a show the list only grows at the bottom)."""
    where = {}
    for row, link in links:
        k = key_of(link)
        where[k] = max(where.get(k, 0), row)
    return any(k not in where or (r.get("row") or 0) > where[k] for k, r in status.items())


def start_over(status):
    say(f"The list was cleared and started over (a new show), so every link in it is opened fresh "
        f"({len(status):,} earlier record{'s' if len(status) != 1 else ''} set aside).")
    status.clear()


def plan(quiet=False):
    links = read_links()
    if links is None:
        if not quiet:
            say(f"There's no {LINKS_FILE} in the top folder yet, so there's nothing to open." if LINKS_FILE else
                "There's no links CSV in the repo's top folder yet. Upload it there and a run starts by itself.")
        return [], [], {}
    status = load_status()
    if SHARED_STATUS:  # what every machine has saved so far
        merge_status(status, load_status(SHARED_STATUS))
    if RESTART_ON_CLEAR and status and list_restarted(links, status):
        start_over(status)
    if ADDRESS_REST_MINUTES > 0:  # tries used up by earlier cut-offs don't count any more
        for r in status.values():
            if r["status"] in BLOCK_NAMES:
                r.update(status="", tries=0)
    for row, link in links:  # keep row numbers current if rows moved
        if key_of(link) in status:
            status[key_of(link)]["row"] = row
    mine = [(r, u) for r, u in links if in_my_part(u)]
    todo = [(r, u) for r, u in mine if not is_done(status.get(key_of(u)))]
    if NEWEST_FIRST:
        todo.reverse()
    if ACCOUNT_MODE:  # tonight's links: the list as it is now, from the top
        todo, words = account_todo(mine, status, links)
        why = account_gate() if todo else ""
        if not quiet:
            say(f"{len(mine):,} links on the list" + (f" ({words})" if words else "") + f": {len(todo):,} to open, "
                "from the top" + (f" - but nothing is opened now: {why}." if why else
                                  ", once this account's start time tonight has come." if EARLY["seconds"] > 0
                                  and not TRY_PAGES else "."))
        return ([] if why else todo), links, status
    if not quiet:
        share = f" (this machine's share: part {PART} of {PARTS}, {len(mine):,} links)" if PARTS > 1 else ""
        say(f"{len(links):,} links{share}: {len(mine) - len(todo):,} done, {len(todo):,} to go"
            + (f". This run opens up to {min(LIMIT, len(todo)):,}." if LIMIT and todo else "."))
    return todo, links, status


# ---------- the extension ----------
# A blank page of our own, added to (the run's copy of) the extension's folder. A tab on it can read the
# extension's storage like the popup can, but none of the popup's own code runs there (a popup may close
# itself when it loses focus, for example). The popup is only used if this file can't be written.
HELPER_PAGE = "link-opener.html"


def find_extension():
    """(folder, page for reading its storage) of the extension in the results repo."""
    folder = os.path.join(REPO, EXTENSION_FOLDER)
    if not os.path.isfile(os.path.join(folder, "manifest.json")):
        found = []
        for base, dirs, files in os.walk(REPO):
            dirs[:] = [d for d in dirs if not d.startswith(".") and base.count(os.sep) - REPO.count(os.sep) < 3]
            if "manifest.json" in files:
                found.append(base)
        if len(found) != 1:
            raise Stop(f"Can't find the extension: there's no manifest.json in the '{EXTENSION_FOLDER}' folder of this "
                       "repo. Upload the extension's folder, or set EXTENSION_FOLDER in 23.yml to its name.")
        folder = found[0]
    folder = os.path.realpath(folder)
    try:
        with open(os.path.join(folder, "manifest.json"), encoding="utf-8-sig") as f:
            manifest = json.load(f)
    except ValueError:
        raise Stop("The extension's manifest.json isn't valid JSON.")
    popup = ((manifest.get("action") or manifest.get("browser_action") or {}).get("default_popup")
             or (manifest.get("options_ui") or {}).get("page") or manifest.get("options_page") or "popup.html")
    try:
        with open(os.path.join(folder, HELPER_PAGE), "w", encoding="utf-8") as f:
            f.write("<!doctype html><meta charset=utf-8><title>Link opener</title>\n")
        return folder, HELPER_PAGE
    except OSError:
        return folder, popup.lstrip("/")


def extension_id(folder):
    """The id Chromium gives an unpacked extension without a "key": from its folder's path."""
    h = hashlib.sha256(folder.encode("utf-8")).hexdigest()[:32]
    return "".join(chr(ord("a") + int(c, 16)) for c in h)


# ---------- saving to the inbox repo ----------
AUTH_WORDS = ("403", "401", "authentication failed", "could not read username", "permission to",
              "invalid username or password", "repository not found", "access denied", "write access")


def git(args, cwd=None, timeout=600, stdin=None, extra=None):
    env_ = dict(os.environ, GIT_TERMINAL_PROMPT="0", **(extra or {}))
    # With a key in the address, keep git's saved-login helper out of it, so the key is never stored
    # (on a Mac it would otherwise go into the Keychain in place of your own GitHub login).
    pre = ["-c", "credential.helper="] if (KEY and not INBOX_URL) or (SHARE_KEY and not SHARE_URL) else []
    feed = {"input": stdin} if stdin is not None else {"stdin": subprocess.DEVNULL}  # (git never waits for typing)
    r = subprocess.run(["git"] + pre + args, cwd=cwd, capture_output=True, text=True, timeout=timeout, env=env_,
                       start_new_session=True, **feed)  # (so Ctrl+C can't cut a save off halfway)
    return r.returncode, mask((r.stdout or "") + (r.stderr or ""))


def inbox_url():
    return INBOX_URL or f"https://x-access-token:{quote(KEY, safe='')}@github.com/{INBOX_REPO}.git"


def file_for(rec, ms, extra=None, key=""):
    """(file name, bytes) for one read: <name>_<number>.json, the read written whole and as it is. The name is the
    read's own NAME_KEY, else the key the extension keeps it under, else "read". None if the read isn't a record.
    ATTACH: extra keys from the page itself follow the extension's own; a key the extension wrote is never replaced."""
    if not isinstance(rec, dict) or not rec:
        return None
    rec = {k: v for k, v in rec.items() if k != "file"}
    for k, v in (extra or {}).items():
        rec.setdefault(k, v)
    tidy = lambda v: re.sub(r"[^A-Za-z0-9_-]", "", str(v if v is not None else ""))[:80].strip("-_")
    name = tidy(rec.get(NAME_KEY)) or tidy(key) or "read"
    return f"{name}_{ms}.json", json.dumps(rec, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def push_reads(files):
    """Saves the files [(name, bytes)] to the inbox repo in one commit. Returns how many were saved."""
    if not files:
        return 0
    os.makedirs(WORK, exist_ok=True)
    for attempt in range(6):
        folder = tempfile.mkdtemp(dir=WORK, prefix="inbox-")
        try:
            rc, out = git(["clone", "-q", "--depth", "1", inbox_url(), folder])
            if rc == 0:
                os.makedirs(os.path.join(folder, INBOX_FOLDER), exist_ok=True)
                for name, data in files:
                    with open(os.path.join(folder, INBOX_FOLDER, name), "wb") as f:
                        f.write(data)
                git(["config", "user.name", "github-actions[bot]"], cwd=folder)
                git(["config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com"], cwd=folder)
                git(["add", "-A"], cwd=folder)
                rc, out = git(["commit", "-q", "-m", f"{len(files)} reads from the link opener"], cwd=folder)
                if rc == 0:
                    rc, out = git(["push", "-q", "origin", "HEAD"], cwd=folder)
            if rc == 0:
                return len(files)
            if any(w in out.lower() for w in AUTH_WORDS):
                raise Stop(f"GitHub turned down {KEY_WHERE}: it's wrong, expired, or can't write to "
                           f"{INBOX_REPO}. Make a new key with Contents: Read and write on that repo and save it "
                           "again. Reads from this run weren't saved; those links get opened again next run.")
            say(f"Saving to the inbox repo didn't go through (try {attempt + 1}): {out.strip()[:150]}")
        finally:
            shutil.rmtree(folder, ignore_errors=True)
        time.sleep(min(60, 5 * 2 ** attempt))
    return 0


INBOX_COPY = os.path.join(WORK, "inbox-copy")


def push_reads_fast(files):
    """FAST_SAVE: saves the files through one copy of the inbox that stays open for the whole run. Only the repo's
    structure is downloaded, never the reads already in it; when someone else saved in between, the copy catches up
    and the save goes again. Returns how many were saved: 0 = others kept saving in between (the reads wait for the
    next save), None = this way doesn't work here (use the usual way)."""
    folder, names = INBOX_COPY, [f"{INBOX_FOLDER}/{n}" for n, _ in files]
    try:
        if not os.path.isdir(os.path.join(folder, ".git")):
            shutil.rmtree(folder, ignore_errors=True)
            rc, out = git(["clone", "-q", "--depth", "1", "--filter=blob:none", "--sparse", inbox_url(), folder])
            if rc != 0:
                if any(w in out.lower() for w in AUTH_WORDS):
                    raise Stop(f"GitHub turned down {KEY_WHERE}: it's wrong, expired, or can't write to {INBOX_REPO}.")
                return None
            git(["sparse-checkout", "set", "--no-cone", f"/{INBOX_FOLDER}/.link-opener"], cwd=folder)  # check out nothing
            git(["config", "user.name", "github-actions[bot]"], cwd=folder)
            git(["config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com"], cwd=folder)
        os.makedirs(os.path.join(folder, INBOX_FOLDER), exist_ok=True)
        for name, data in files:
            with open(os.path.join(folder, INBOX_FOLDER, name), "wb") as f:
                f.write(data)
        for attempt in range(8):
            if git(["add", "--sparse", "--"] + names, cwd=folder)[0] != 0:
                raise RuntimeError("couldn't add the reads")
            rc, out = git(["commit", "-q", "-m", f"{len(files)} read{'s' if len(files) != 1 else ''} from the link opener"],
                          cwd=folder)
            if rc != 0:
                raise RuntimeError(out.strip()[:120] or "couldn't commit")
            rc, out = git(["push", "-q", "origin", "HEAD"], cwd=folder)
            if rc == 0:
                return len(files)
            if any(w in out.lower() for w in AUTH_WORDS):
                raise Stop(f"GitHub turned down {KEY_WHERE}: it's wrong, expired, or can't write to {INBOX_REPO}.")
            # someone else saved in between: take their latest, keep ours on top, and go again
            if git(["fetch", "-q", "--depth", "1", "origin", "HEAD"], cwd=folder)[0] != 0 or \
                    git(["reset", "-q", "FETCH_HEAD"], cwd=folder)[0] != 0:
                raise RuntimeError("couldn't catch up with the others' saves")
            time.sleep(random.uniform(1, 3) * (1 + attempt / 2))
        return 0
    except Stop:
        raise
    except Exception as e:
        say(f"The quick save didn't work ({short(e)}); saving the usual way.")
    shutil.rmtree(folder, ignore_errors=True)  # start a fresh copy next time
    return None


# ---------- the copy to share (SHARE_REPO) ----------
# Each save builds one new entry holding everything that was there plus the new reads, with no entry before it, and
# puts it in place of the old one. Like the inbox copy above, only the repo's structure is downloaded, never the reads.
SHARE_COPY = os.path.join(WORK, "share-copy")
SHARE_LOCK = threading.Lock()  # one change to that repo at a time
SHARE_REF, SHARE_TIP = "refs/heads/main", "refs/remotes/origin/main"
SHARE_WHO = {"GIT_AUTHOR_NAME": SHARE_NAME, "GIT_AUTHOR_EMAIL": "scans@example.invalid",
             "GIT_COMMITTER_NAME": SHARE_NAME, "GIT_COMMITTER_EMAIL": "scans@example.invalid"}
SHARE_AUTH = re.compile(r"\b40[13]\b|authentication failed|could not read username|permission to|invalid username or "
                        r"password|repository not found|access denied|write access", re.I)


class ShareRefused(Exception):
    pass


def share_name():
    return SHARE_REPO.rsplit("/", 1)[-1] or "the share repo"


def share_url():
    return SHARE_URL or f"https://x-access-token:{quote(SHARE_KEY, safe='')}@github.com/{SHARE_REPO}.git"


def share_git(args, cwd=SHARE_COPY, timeout=120, **kw):
    rc, out = git(args, cwd=cwd, timeout=timeout, **kw)
    if rc != 0 and SHARE_AUTH.search(out):
        raise ShareRefused(f"GitHub turned down {SHARE_KEY_WHERE}: it's wrong, expired, or can't write to "
                           f"{share_name()}. Reads still go to the inbox repo.")
    return rc, out


def share_open():
    """The kept-open copy of SHARE_REPO. Returns its latest entry ('' while the repo is empty)."""
    if not os.path.isdir(os.path.join(SHARE_COPY, ".git")):
        shutil.rmtree(SHARE_COPY, ignore_errors=True)
        os.makedirs(WORK, exist_ok=True)
        rc, out = share_git(["clone", "-q", "--depth", "1", "--filter=blob:none", "--no-checkout", share_url(),
                             SHARE_COPY], cwd=WORK)
        if rc != 0:
            shutil.rmtree(SHARE_COPY, ignore_errors=True)
            raise RuntimeError(out.strip()[:150] or "couldn't get a copy")
    rc, out = share_git(["rev-parse", "-q", "--verify", SHARE_TIP + "^{commit}"])
    return out.strip() if rc == 0 else ""


def share_entry(base, entries):
    """One new entry: base's files plus `entries` (index lines), with nothing before it. None if nothing changes."""
    index = {"GIT_INDEX_FILE": os.path.join(SHARE_COPY, ".git", "share-index")}
    try:
        os.remove(index["GIT_INDEX_FILE"])
    except FileNotFoundError:
        pass
    steps = [(["read-tree", base] if base else ["read-tree", "--empty"], None),
             (["update-index", "--add", "--index-info"], entries)]
    for args, stdin in steps:
        rc, out = share_git(args, stdin=stdin, extra=index)
        if rc != 0:
            raise RuntimeError(out.strip()[:150])
    rc, tree = share_git(["write-tree", "--missing-ok"], extra=index)  # (the reads already there aren't downloaded)
    if rc != 0:
        raise RuntimeError(tree.strip()[:150])
    tree = tree.strip()
    if base and share_git(["rev-parse", base + "^{tree}"])[1].strip() == tree:
        return None
    rc, out = share_git(["commit-tree", tree], stdin="", extra=SHARE_WHO)  # (no message)
    if rc != 0:
        raise RuntimeError(out.strip()[:150])
    return out.strip()


def share_save(files, folder=None):
    """Adds the files [(name, bytes)] to SHARE_FOLDER (or `folder`) in SHARE_REPO, as one entry in place of the old
    one."""
    if not files:
        return
    with SHARE_LOCK:
        share_open()
        stage = tempfile.mkdtemp(dir=WORK, prefix="share-")
        try:
            paths = []
            for i, (_, data) in enumerate(files):
                paths.append(os.path.join(stage, str(i)))
                with open(paths[-1], "wb") as f:
                    f.write(data)
            rc, out = share_git(["hash-object", "-w", "--stdin-paths"], stdin="\n".join(paths) + "\n")
        finally:
            shutil.rmtree(stage, ignore_errors=True)
        blobs = out.split()
        if rc != 0 or len(blobs) != len(files):
            raise RuntimeError(out.strip()[:150] or "couldn't store the files")
        entries = "".join(f"100644 {b}\t{folder or SHARE_FOLDER}/{name}\n" for b, (name, _) in zip(blobs, files))
        for attempt in range(8):
            base = share_open()
            new = share_entry(base, entries)
            if new is None:  # all there already
                return
            rc, out = share_git(["push", "-q", f"--force-with-lease={SHARE_REF}:{base}", "origin", f"{new}:{SHARE_REF}"])
            if rc == 0:
                share_git(["update-ref", SHARE_TIP, new])
                return
            # it changed on GitHub since (or this copy is behind): take the latest and build on that
            rc2, out2 = share_git(["fetch", "-q", "--depth", "1", "origin", f"+{SHARE_REF}:{SHARE_TIP}"])
            if rc2 != 0 and "couldn't find remote ref" in out2.lower():
                share_git(["update-ref", "-d", SHARE_TIP])  # emptied: start it again
            time.sleep(random.uniform(0.5, 2) + attempt / 2)
        raise RuntimeError(out.strip()[:150] or "the save didn't go through")


OLD_READ = re.compile(r"^[A-Za-z0-9._ -]+_(\d{13})\.json$")  # <name>_<when it was saved, in ms>.json


def share_clean(days, now=None):
    """Takes the reads older than `days` out of SHARE_FOLDER in SHARE_REPO, going by the time at the end of each
    file's own name. Like a save: one new entry in place of the old one. Nothing else in the repo is touched, and
    no file is opened. Returns (how many were taken out, how many newer ones stay, how many files there have names
    it doesn't recognise and so leaves alone)."""
    cutoff = ((now if now is not None else time.time()) - days * 86400) * 1000
    with SHARE_LOCK:
        share_open()
        out = ""
        for attempt in range(8):
            rc, out = share_git(["fetch", "-q", "--depth", "1", "origin", f"+{SHARE_REF}:{SHARE_TIP}"])
            if rc != 0:
                if "couldn't find remote ref" in out.lower():
                    return 0, 0, 0  # (nothing there at all)
                time.sleep(2 + attempt)
                continue
            base = share_open()
            rc, out = share_git(["ls-tree", "--name-only", base, f"{SHARE_FOLDER}/"])
            if rc != 0:
                raise RuntimeError(out.strip()[:150] or "couldn't list the reads")
            old, newer, odd = [], 0, 0
            for path in out.splitlines():
                found = OLD_READ.match(path.rsplit("/", 1)[-1]) if path.startswith(SHARE_FOLDER + "/") else None
                if not found or int(found.group(1)) <= 1.7e12:  # (not a time this reader could have written)
                    odd += 1
                elif int(found.group(1)) < cutoff:
                    old.append(path)
                else:
                    newer += 1
            if not old:
                return 0, newer, odd
            new = share_entry(base, "".join(f"0 {'0' * 40}\t{p}\n" for p in old))
            if new is None:
                return 0, newer, odd
            rc, out = share_git(["push", "-q", f"--force-with-lease={SHARE_REF}:{base}", "origin", f"{new}:{SHARE_REF}"])
            if rc == 0:
                share_git(["update-ref", SHARE_TIP, new])
                return len(old), newer, odd
            time.sleep(random.uniform(0.5, 2) + attempt / 2)  # it changed on GitHub meanwhile: look again
        raise RuntimeError(out.strip()[:150] or "the clean-up didn't go through")


def clean_old_reads():
    """The "clean" step, once a night: SHARE_KEEP_DAYS, unless the list has stayed the same too long."""
    if SHARE_KEEP_DAYS <= 0:
        say("Old reads: all kept (SHARE_KEEP_DAYS isn't set).")
        return
    if not (SHARE_REPO and (SHARE_KEY or SHARE_URL)):
        say(f"Old reads: {SHARE_KEY_WHERE} isn't set, so nothing was cleared out.")
        return
    recall_night()
    marks = [v[3] for (_, part), v in sorted(known_nights().items()) if part == PART and v[3]]
    last = marks[-SHARE_KEEP_PAUSE_NIGHTS:] if SHARE_KEEP_PAUSE_NIGHTS > 0 else []
    if last and len(last) == SHARE_KEEP_PAUSE_NIGHTS and len(set(last)) == 1:
        say(f"Old reads: nothing was cleared out. The list has been exactly the same for {SHARE_KEEP_PAUSE_NIGHTS} "
            "nights, so the reads may not have been filed yet; they're kept until the list changes again.")
        return
    n, newer, odd = share_clean(SHARE_KEEP_DAYS)
    say((f"Old reads: cleared out {n:,} older than {SHARE_KEEP_DAYS:g} days from {SHARE_FOLDER}/ in {share_name()}; "
         f"{newer:,} newer ones stay." if n else
         f"Old reads: none older than {SHARE_KEEP_DAYS:g} days in {SHARE_FOLDER}/ in {share_name()} yet "
         f"({newer:,} reads there).")
        + (f" {odd:,} file(s) there have names the clean-up doesn't recognise; those are left alone." if odd else ""))


def share_sync():
    """Copies the reads in the inbox folder that SHARE_REPO doesn't have yet (the first time: all of them).
    Returns how many."""
    with SHARE_LOCK:
        base = share_open()
        rc, out = share_git(["ls-tree", "--name-only", base, f"{SHARE_FOLDER}/"]) if base else (0, "")
        have = {p.rsplit("/", 1)[-1] for p in out.splitlines()}
    folder = tempfile.mkdtemp(dir=WORK, prefix="inbox-list-")
    try:
        rc, out = git(["clone", "-q", "--depth", "1", "--filter=blob:none", "--sparse", inbox_url(), folder])
        if rc != 0:
            raise RuntimeError(out.strip()[:150] or "couldn't look in the inbox repo")
        rc, out = git(["ls-tree", "--name-only", "HEAD", f"{INBOX_FOLDER}/"], cwd=folder)
        missing = [p for p in out.splitlines() if p.endswith(".json") and p.rsplit("/", 1)[-1] not in have]
        if rc != 0 or not missing:
            return 0
        if git(["sparse-checkout", "set", INBOX_FOLDER], cwd=folder)[0] != 0:  # (downloads that folder only)
            raise RuntimeError("couldn't get the inbox folder")
        files = []
        for p in missing:
            try:
                with open(os.path.join(folder, p), "rb") as f:
                    files.append((p.rsplit("/", 1)[-1], f.read()))
            except OSError:
                pass
        share_save(files)
        return len(files)
    finally:
        shutil.rmtree(folder, ignore_errors=True)


class Share:
    """SHARE_REPO: copies reads there in the background once they're in the inbox repo, so it never holds a read up.
    A copy that doesn't go through is made by the next run (it copies whatever the inbox has that the repo hasn't)."""

    def __init__(self):
        self.on = bool(SHARE_REPO) and bool(SHARE_KEY or SHARE_URL)
        self.pending = []  # (name, bytes)
        self.copied = 0
        self.task = None

    def start(self):
        if SHARE_REPO and not self.on:
            say(f"{SHARE_KEY_WHERE[0].upper() + SHARE_KEY_WHERE[1:]} isn't set yet, so reads only go to the inbox repo.")
        if self.on and INBOX_SAVE:  # (with no inbox copy there's nothing to catch up from)
            self.task = asyncio.ensure_future(self.run(sync=True))

    def add(self, files):
        if self.on and files:
            self.pending.extend(files)
            if self.task is None or self.task.done():
                self.task = asyncio.ensure_future(self.run())

    async def run(self, sync=False):
        try:
            if sync:
                try:
                    n = await asyncio.to_thread(share_sync)
                    if n:
                        say(f"Copied {n} earlier read{'s' if n != 1 else ''} to {share_name()}.")
                except ShareRefused:
                    raise
                except Exception as e:
                    say(f"Couldn't copy earlier reads to {share_name()} ({short(e)}); the next run tries again.")
            fails = 0
            while self.pending and fails < 3:
                batch, self.pending = self.pending, []
                try:
                    await asyncio.to_thread(share_save, batch)
                    self.copied += len(batch)
                    fails = 0
                except ShareRefused:
                    raise
                except Exception as e:
                    self.pending[:0] = batch
                    fails += 1
                    say(f"Copying to {share_name()} didn't go through ({short(e)}); trying again.")
                    await asyncio.sleep(5 * fails)
        except ShareRefused as e:
            self.on = False
            say(str(e))


class Saver:
    """Collects reads from all browsers and saves them in batches."""

    def __init__(self, status):
        self.status = status
        self.pending = {}  # key -> record
        self.links = {}  # key -> links it came from
        self.saved = 0
        self.saves = 0
        self.lock = asyncio.Lock()
        self.task = None  # FAST_SAVE: the background save
        self.last_save = 0.0
        self.share = Share()  # SHARE_REPO: the copy to share

    def add(self, reads, link):
        for key, rec in reads.items():
            old = self.pending.get(key)
            if old is None or str(rec.get("read_at", "")) >= str(old.get("read_at", "")):
                self.pending[key] = rec
            self.links.setdefault(key, set()).add(link)

    async def flush(self, force=False):
        async with self.lock:
            want = min(FIRST_BATCH, BATCH) if self.saves == 0 else BATCH
            if not self.pending or (not force and len(self.pending) < want):
                return
            batch, links = dict(self.pending), {k: set(v) for k, v in self.links.items()}
            ms = int(time.time() * 1000)
            files = [f for i, (key, rec) in enumerate(batch.items())
                     if (f := file_for(rec, ms + i, EXTRAS.get(key), key))]
            where = "the inbox repo" if INBOX_SAVE else share_name()
            try:
                if not INBOX_SAVE:  # straight to SHARE_REPO, the only place these reads are kept
                    if files:
                        await asyncio.to_thread(share_save, files)
                    n = len(files)
                else:
                    n = await asyncio.to_thread(push_reads_fast, files) if FAST_SAVE and files else None
                    if n is None:
                        n = await asyncio.to_thread(push_reads, files)
            except Stop:
                raise
            except ShareRefused:
                raise Stop(f"GitHub turned down {SHARE_KEY_WHERE}: it's wrong, expired, or can't write to "
                           f"{share_name()}, so reads can't be saved.")
            except Exception as e:
                say(f"Saving to {where} failed ({short(e)}).")
                n = 0
            if not n:
                say(f"Couldn't save {len(batch)} reads to {where}; trying again with the next batch.")
                return
            for key in batch:
                if self.pending.get(key) is batch[key]:
                    self.pending.pop(key, None)
                    for link in links.get(key, ()):
                        r = self.status.get(key_of(link))
                        if r and r["status"] == "read":
                            r.update(status="saved", tries=0 if ACCOUNT_MODE else r["tries"] + 1)
                    self.links.pop(key, None)
            self.saved += n
            self.saves += 1
            if INBOX_SAVE:
                self.share.add(files)
            else:
                self.share.copied += n
            save_status(self.status)
            say(f"Saved {n} read{'s' if n != 1 else ''} to {where} ({self.saved} this run).")

    def soon(self, job):
        """FAST_SAVE: starts a save in the background if one isn't going already. Reads that come in during a save go
        into the next one, so the browsers never wait for saving."""
        if self.task is None or self.task.done():
            self.task = asyncio.ensure_future(self.save_all(job))

    async def save_all(self, job):
        fails = 0
        try:
            while self.pending and not job.stop and fails < 3:
                wait = SAVE_EVERY_SECONDS - (time.time() - self.last_save)
                if wait > 0:  # (reads that come in meanwhile go into this save)
                    await asyncio.sleep(wait)
                    if job.stop:
                        break  # the last save at the end takes them
                before = self.saved
                await self.flush(force=True)
                self.last_save = time.time()
                if self.saved == before:  # didn't go through: try again a little later (the next read tries too)
                    fails += 1
                    await asyncio.sleep(15)
                else:
                    fails = 0
        except Stop as e:
            job.problem = job.problem or str(e)
            job.stop, job.why = True, job.why or "problem"


# ---------- pages ----------
def classify(page):
    status = page.status
    title = (page.css("title::text").get("") or "").strip().lower()
    text = (page.body or b"")[:300000].decode("utf-8", "ignore").lower()
    m = re.search(r"\berror(?: code)?:?\s*(10\d\d)\b", text) if "cloudflare" in text else None
    code = m.group(1) if m else ""
    headers = {k.lower(): v for k, v in (page.headers or {}).items()}
    if status == 407:
        return "error"  # the proxy turned the login down: the browser is started again, and that check stops the run
    if status == 429 or code == "1015" or "you are being rate limited" in text:
        return "rate_limit"
    if code in ("1005", "1006", "1007", "1008"):
        return "ip_ban"
    if code == "1010":
        return "fingerprint"
    if code == "1020" or "sorry, you have been blocked" in text:
        return "firewall"
    if any(t in title for t in CHALLENGE_TITLES) or headers.get("cf-mitigated") == "challenge":
        return "challenge"
    if status == 403 or "access denied" in title:
        return "firewall"
    if status in (404, 410):
        return "not_found"
    if status is not None and status >= 500:
        return "site_error"  # the site's own server error (busy or overloaded); the browser is fine
    return None


def says_limited(page):
    """True if the page's visible text says there have been too many lookups."""
    try:
        text = str(page.get_all_text(separator=" ")).lower()
    except Exception:
        text = (page.body or b"")[:300000].decode("utf-8", "ignore").lower()
    return any(w in text for w in LIMIT_WORDS)


def site_of(url):
    host = (urlparse(url).hostname or "").lower()
    return host[4:] if host.startswith("www.") else host


class Ports:
    def __init__(self, spec):
        ports = []
        for part in str(spec).replace(" ", "").split(","):
            if "-" in part:
                a, b = part.split("-")
                ports += list(range(int(a), int(b) + 1))
            elif part:
                ports.append(int(part))
        random.shuffle(ports)
        self.free, self.resting = ports, {}
        self.turned_away = {}  # ADDRESS_REST: port -> minutes of its last rest

    def rest_for(self, port):
        """ADDRESS_REST: how many minutes this port rests now (twice as long while the site keeps turning it away)."""
        last = self.turned_away.get(port)
        minutes = min(ADDRESS_REST_MAX_MINUTES, last * 2) if last else ADDRESS_REST_MINUTES
        self.turned_away[port] = minutes
        return minutes

    def welcome(self, port):
        """A read came back on this port: its next rest starts from the shortest again."""
        self.turned_away.pop(port, None)

    async def take(self, job=None):
        said = False
        while True:
            now = time.time()
            for p, until in list(self.resting.items()):
                if until <= now:
                    del self.resting[p]
                    self.free.append(p)
            if self.free:
                return self.free.pop(0)
            if job is not None and job.stop:
                raise RuntimeError("stopping")
            if job is not None and now > job.deadline:  # (out of time while waiting: wrap up and save)
                job.out_of_time, job.stop = True, True
                raise RuntimeError("stopping")
            wait = max(5, min(self.resting.values()) - now)
            if not said:
                say(f"All proxy ports are resting after blocks or failures - waiting {int(wait // 60)}m {int(wait % 60)}s.")
                said = True
            await asyncio.sleep(min(5, wait))

    def give_back(self, port, blocked=False, rest=None):
        if port is None:
            return
        if blocked:
            self.resting[port] = time.time() + (rest or PORT_COOLDOWN_SECONDS)
        else:
            self.free.append(port)


JS_READS = "() => chrome.storage.local.get('records').then(r => r.records || {})"
JS_FORGET = """async (taken) => {
  const s = await chrome.storage.local.get(['records', 'outbox']);
  const r = s.records || {}, o = s.outbox || {};
  for (const [k, at] of taken) {  // (a read with no read_at is forgotten by its key alone)
    if (r[k] && (r[k].read_at === at || (at == null && r[k].read_at == null))) { delete r[k]; delete o[k]; }
  }
  await chrome.storage.local.set({records: r, outbox: o});
}"""
JS_SETUP = "async () => { await chrome.storage.local.remove('ghKey'); await chrome.storage.local.set({autoSave: false}); }"


class Worker:
    """One browser with the extension loaded, on one proxy port (so one IP)."""

    def __init__(self, n, job):
        self.n, self.job = n, job
        self.port = None
        self.browser = None
        self.ext = None
        self.passed = set()
        self.profile = os.path.join(WORK, f"browser-{n}")  # kept between restarts: the cache saves proxy data
        self.cdp = []  # one debugging session per tab, used to skip pictures, fonts, video and trackers
        self.blocking = False
        self.last_status = None  # the HTTP status of the last page, for messages
        self.last_problem = ""  # why the last page didn't load, for messages
        self.answers = []  # ATTACH_DATA: (kind, text) of the answers the page on view got from its own site
        self.page_url = ""

    async def ip_timezone(self):
        """(time zone of this port's address or None, True if the proxy address itself didn't get through)."""
        from scrapling.fetchers import FetcherSession

        try:
            async with FetcherSession(retries=1, timeout=20, proxy=self.job.proxy_url(self.port)) as s:
                r = await s.get(IP_CHECK_URL)
            if USE_PROXY and r.status == 407:
                raise Stop(PROXY_LOGIN_REFUSED)
            info = json.loads((r.body or b"{}").decode("utf-8", "ignore"))
            return (info.get("city") or {}).get("time_zone") or info.get("time_zone") or info.get("timezone"), False
        except Stop:
            raise
        except Exception as e:
            text = str(e).lower()
            if USE_PROXY and "407" in text:  # the login stopped working mid-run (the plan ran out of data, say)
                raise Stop(PROXY_LOGIN_REFUSED)
            return None, USE_PROXY and ("tunnel" in text or "proxy" in text)

    async def open(self, new_ip=False, rest=None):
        from scrapling.fetchers import AsyncStealthySession

        await self.close()
        if USE_PROXY and (new_ip or self.port is None):
            self.job.ports.give_back(self.port, blocked=new_ip, rest=rest)
            self.port = await self.job.ports.take(self.job)
        self.passed.clear()
        folder = self.job.ext_folder
        options = dict(headless=HEADLESS, real_chrome=False, solve_cloudflare=True, hide_canvas=True, block_webrtc=True,
                       timeout=60000, retries=2, user_data_dir=self.profile,
                       extra_flags=[f"--disable-extensions-except={folder}", f"--load-extension={folder}"])
        if MATCH_TIMEZONE:
            tz, down = await self.ip_timezone()
            for _ in range(3):  # this address isn't getting through (it may have gone offline): try another one
                if not down:
                    break
                old = self.port
                self.job.ports.give_back(old, blocked=True, rest=DEAD_PORT_REST_SECONDS)
                self.port = await self.job.ports.take(self.job)
                say(f"Browser {self.n}: port {old} isn't getting through - trying port {self.port}.")
                tz, down = await self.ip_timezone()
            if tz:
                options["timezone_id"] = tz
            say(f"Browser {self.n}: " + (f"port {self.port}, " if USE_PROXY else "")
                + (f"clock set to {tz}." if tz else "couldn't look up its time zone, using the default."))
        if USE_PROXY:
            options["proxy"] = {"server": f"http://{PROXY_HOST}:{self.port}", "username": PROXY_USER, "password": PASSWORD}
        self.browser = AsyncStealthySession(**options)
        await self.browser.start()
        ctx = self.browser.context
        ctx.on("requestfinished", self.job.count_bytes)
        if ATTACH and ATTACH_DATA and not ATTACH_LINK_WORD:
            ctx.on("response", self.keep_answer)
        self.cdp, self.blocking = [], False
        for p in ctx.pages:
            await self.attach(p)
        ctx.on("page", lambda p: asyncio.ensure_future(self.attach(p)))
        self.ext = None
        try:
            await self.storage(JS_SETUP)
        except Exception as e:
            ids = {w.url.split("/")[2] for w in ctx.service_workers if w.url.startswith("chrome-extension://")}
            if len(ids) == 1 and self.job.ext_id not in ids:
                self.job.ext_id = ids.pop()
                if self.ext is not None:
                    await self.ext.close()
                self.ext = None
                await self.storage(JS_SETUP)
            else:
                raise Stop(f"The extension didn't load in the browser ({short(e)}). Check that its folder in this repo "
                           "is the whole extension, with manifest.json at its top.")
        if ACCOUNT_MODE and SESSION["state"]:
            await self.use_session()

    async def attach(self, page):
        try:
            cdp = await self.browser.context.new_cdp_session(page)
        except Exception:
            return

        async def skip(ev):
            try:
                await cdp.send("Fetch.failRequest", {"requestId": ev["requestId"], "errorReason": "BlockedByClient"})
            except Exception:
                pass

        cdp.on("Fetch.requestPaused", lambda ev: asyncio.ensure_future(skip(ev)))
        self.cdp.append(cdp)
        if self.blocking:
            await self.block(cdp, True)

    @staticmethod
    async def block(cdp, on):
        try:
            if on:
                await cdp.send("Fetch.enable", {"patterns": BLOCK_PATTERNS})
            else:
                await cdp.send("Fetch.disable")
        except Exception:
            pass

    async def set_blocking(self, on):
        if on != self.blocking:
            self.blocking = on
            for cdp in list(self.cdp):
                await self.block(cdp, on)

    async def rest_address(self, minutes):
        """ADDRESS_REST: this browser's address rests; the browser starts again on the next free one when needed."""
        await self.close()
        self.job.ports.give_back(self.port, blocked=True, rest=minutes * 60)
        self.port = None

    async def close(self):
        if self.browser is not None:
            try:
                await self.browser.close()
            except Exception:
                pass
            self.browser, self.ext = None, None

    async def ext_tab(self):
        """The tab used to read the extension's storage. If anything closed it, a new one is opened."""
        if self.ext is not None and self.ext.is_closed():
            say(f"Browser {self.n}: the extension's tab was closed - opening it again.")
            self.ext = None
        if self.ext is None:
            self.ext = await self.browser.context.new_page()
            await self.ext.goto(f"chrome-extension://{self.job.ext_id}/{self.job.ext_page}", timeout=20000)
        return self.ext

    async def storage(self, js, arg=None):
        for attempt in range(2):
            tab = await self.ext_tab()
            try:
                return await tab.evaluate(js, arg, isolated_context=False)
            except Exception:
                if attempt or not tab.is_closed():
                    raise  # closed while we used it: open it once more

    async def reads(self):
        return await self.storage(JS_READS)

    async def forget(self, reads):
        await self.storage(JS_FORGET, [[k, r.get("read_at")] for k, r in reads.items()])

    def keep_answer(self, response):
        """ATTACH_DATA: notes the answers the page on view asks its own site for while it loads - text of any kind
        (JSON, HTML pieces, plain text), at most 16 a page. Nothing extra is asked of the site."""
        try:
            rq = response.request
            if rq.resource_type not in ("xhr", "fetch") or len(self.answers) >= 16:
                return
            kind = (response.headers.get("content-type") or "").lower().split(";")[0].strip()
            if kind and not (kind.startswith("text/") or any(w in kind for w in ("json", "xml", "javascript", "x-component"))):
                return
            two = lambda u: ".".join((urlparse(u).hostname or "").split(".")[-2:])
            if two(response.url) and two(response.url) == two(self.page_url):
                asyncio.ensure_future(self.take_answer(response, self.answers, kind or "unnamed"))
        except Exception:
            pass

    async def take_answer(self, response, into, kind):
        try:
            body = await response.body()
            if body and len(body) <= 200000:
                into.append((kind, body.decode("utf-8", "replace")))
        except Exception:
            pass

    async def data_for(self, page, cert):
        """ATTACH_DATA: (the "data" key for the read on this page or None, the sizes of its parts). Nothing is asked
        of the site: it is what the page already holds."""
        if ATTACH_LINK_WORD:
            try:
                links = await asyncio.wait_for(page.evaluate(JS_LINKS, ATTACH_LINK_WORD), 3)
            except Exception:
                links = []
            links = [x for x in links if isinstance(x, str)]
            return ({"links": links} if links else None), ({"links": len(json.dumps(links))} if links else {})
        answers = []
        for _, a in self.answers:
            if len(cert) >= 6 and cert in a and len(a) <= ATTACH_MAX_BYTES:
                try:
                    answers.append(json.loads(a))
                except ValueError:
                    answers.append(a)
        try:
            parts = await asyncio.wait_for(page.evaluate(JS_DATA, cert if len(cert) >= 6 else ""), 3)
        except Exception:
            parts = {}
        return page_data(parts, answers, ATTACH_MAX_BYTES)

    async def attach_extras(self, page, found):
        """ATTACH: notes the extra keys for the reads just taken from this page (never holds a read back long)."""
        try:
            spec = await asyncio.wait_for(page.evaluate(JS_SPEC), 2)
        except Exception:
            spec = ""
        for key, rec in found.items():
            had = EXTRAS.get(key) or {}
            if spec:
                ATTACHED["spec"] += "spec" not in had  # (each read counted once)
                EXTRAS[key] = dict(had, spec=str(spec))
            elif ATTACH_DATA:
                data, _ = await self.data_for(page, str(rec.get("cert") or ""))
                if data:
                    if "data" not in had:
                        ATTACHED["data"] += 1
                        ATTACHED["chars"] += len(json.dumps(data, ensure_ascii=False, separators=(",", ":")))
                    EXTRAS[key] = dict(had, data=data)
            while len(EXTRAS) > 5000:
                EXTRAS.pop(next(iter(EXTRAS)))

    async def wait_for_read(self, page, box, patience=1):
        """Runs after Cloudflare's check: waits until the extension has read the page and stopped changing."""
        try:
            title = (await page.title() or "").lower()
            if any(t in title for t in CHALLENGE_TITLES):
                return
            start, last, since = time.time(), None, None
            while True:
                found = await self.reads()
                sig = json.dumps(found, sort_keys=True)
                now = time.time()
                if found and sig == last:
                    if now - since >= SETTLE_SECONDS:
                        break
                elif found:
                    last, since = sig, now
                if not found and now - start > READ_WAIT_SECONDS * patience:
                    break
                if found and now - start > READ_WAIT_SECONDS + 30:
                    break
                await asyncio.sleep(0.5)
            if found and ATTACH:
                await self.attach_extras(page, found)
            box["reads"] = found
        except Exception as e:
            box["error"] = short(e)

    @staticmethod
    async def dont_wait_for_everything(page):
        """Some pages never finish loading (one small piece hangs), although what your extension reads is there
        long before. Waiting for the whole page made those a 60 s timeout, opened twice more, then an error.
        Now a page counts as opened once its HTML is in, plus up to LOAD_WAIT_SECONDS for the rest; the
        extension then has its usual time to read it."""
        real_goto, real_wait = page.goto, page.wait_for_load_state

        async def goto(url, **kwargs):
            kwargs.setdefault("wait_until", "domcontentloaded")
            return await real_goto(url, **kwargs)

        async def wait_for_load_state(state=None, **kwargs):
            if state in (None, "load", "networkidle"):
                try:
                    return await real_wait(state or "load", timeout=LOAD_WAIT_SECONDS * 1000)
                except Exception as e:
                    if type(e).__name__ != "TimeoutError":
                        raise
                    return None  # something on the page is still loading: carry on
            return await real_wait(state, **kwargs)

        page.goto, page.wait_for_load_state = goto, wait_for_load_state

    async def read_anyway(self):
        """After a page failed to open: the extension's read, if it got one regardless."""
        try:
            found = await self.reads()
            if found:
                await asyncio.sleep(SETTLE_SECONDS)  # let it finish
                found = await self.reads() or found
            return found or {}
        except Exception:
            return {}

    async def visit(self, url, light, patience=1):
        box = {}
        self.answers, self.page_url = [], url  # (a new page: its own answers only)

        async def action(page):
            await self.wait_for_read(page, box, patience)

        await self.set_blocking(light)
        try:
            page = await self.browser.fetch(url, page_action=action, page_setup=self.dont_wait_for_everything,
                                            google_search=False)
        except Exception:
            reads = await self.read_anyway()
            if reads:  # the page never finished, but the extension read it: that counts
                return None, reads
            raise
        if box.get("error"):  # couldn't check the extension's storage: the browser gets started again
            raise RuntimeError(box["error"])
        self.last_status = page.status
        kind, reads = classify(page), box.get("reads") or {}
        if kind is None and not reads and says_limited(page):
            kind = "rate_limit"
        return kind, reads

    async def drop_strays(self):
        """Forgets whatever the extension noted that isn't a list page's (the blank pages storage is read through)."""
        try:
            stray = await self.reads()
            if stray:
                await self.forget(stray)
        except Exception:
            pass

    async def use_session(self):
        """ACCOUNT_MODE: the account's saved sign-in goes into this browser (the site isn't asked anything for it)."""
        s = SESSION["state"]
        await asyncio.wait_for(self.browser.context.set_storage_state(
            {"cookies": s.get("cookies") or [], "origins": s.get("origins") or []}), 120)
        await self.drop_strays()

    async def take_session(self):
        """ACCOUNT_MODE: this browser's sign-in as it is now - the site's own cookies and storage, nothing else."""
        state = await asyncio.wait_for(self.browser.context.storage_state(indexed_db=True), 120)
        await self.drop_strays()
        return trim_session(state, SESSION["state"].get("sites") or [])

    async def lookup_once(self, row, url):
        """ACCOUNT_MODE: one visit of one page - no second try, no other address. (status, reads, late reads): status
        None = the page opened; late reads are ones that arrived after their own page's turn."""
        if self.browser is None:
            await self.open()
        late = {}
        try:
            late = await self.reads()
            if late:
                await self.forget(late)
        except Exception:
            late = {}
        NIGHT["pages"] += 1  # (every page opened counts, whatever comes of it)
        note_night()
        try:
            kind, reads = await self.visit(url, False, 1)
        except Exception as e:
            failure = next((f for f in PAGE_FAILURES if f in str(e)), None)
            self.last_problem = ("it took too long" if failure == "Timeout"
                                 else failure[4:].replace("_", " ").lower() if failure else short(e))
            if not failure and not self.job.stop:
                try:
                    await self.open()  # the browser itself broke: a fresh one for the next page (this one isn't retried)
                except Exception:
                    pass
            return ("page_error" if failure else "stopped" if self.job.stop else "error"), {}, late
        if reads:
            try:
                await self.forget(reads)
            except Exception:
                pass
        return kind, reads, late

    async def lookup(self, row, url, patience=1):
        """(status, reads). status None = read by the extension. patience 2 = wait twice as long for the read."""
        job, site = self.job, site_of(url)
        if self.browser is None:
            await self.open()
        try:
            leftovers = await self.reads()
        except Exception as e:
            say(f"Row {row}: the browser stopped responding ({short(e)}) - starting it again.")
            await self.open()
            leftovers = await self.reads()
        if leftovers:  # a read that arrived late for an earlier link: keep it
            job.saver.add(leftovers, "")
            await self.forget(leftovers)
        moves, second_look, reopened, full_retry, proxy_moves = 0, False, False, False, 0
        while True:
            light = LIGHT and not job.light_off and site in self.passed and not full_retry
            try:
                kind, reads = await self.visit(url, light, patience)
            except Exception as e:
                kind, reads = "error", {}
                if USE_PROXY and proxy_moves < 3 and not job.stop and any(f in str(e) for f in PROXY_FAILURES):
                    proxy_moves += 1  # the proxy address stopped getting through, not the site: use another one
                    old = self.port
                    await self.open(new_ip=True, rest=DEAD_PORT_REST_SECONDS)
                    say(f"Row {row}: the proxy address on port {old} isn't getting through - Browser {self.n} moved "
                        f"to port {self.port}.")
                    continue
                failure = next((f for f in PAGE_FAILURES if f in str(e)), None)
                if failure and not job.stop:  # the page didn't load, but the browser is fine: no restart
                    self.last_problem = ("it took too long" if failure == "Timeout"
                                         else failure[4:].replace("_", " ").lower())
                    return "page_error", {}
                say(f"Row {row}: browser error ({short(e)}).")
            if kind is None:
                self.passed.add(site)
                if reads:
                    if full_retry:
                        job.full_needed += 1
                        if job.full_needed >= FULL_LOADS_BEFORE_LIGHT_OFF and not job.light_off:
                            job.light_off = True
                            say("Your extension needs the full page on this site, so pages now load in full.")
                    try:
                        await self.forget(reads)
                    except Exception:
                        pass  # the read is kept anyway; at worst it's saved twice
                    return None, reads
                if light:
                    full_retry = True  # maybe skipping something stopped the read: try once in full
                    continue
                return "no read", {}
            if kind in ("not_found", "site_error"):  # (a server error isn't the browser's fault: no restart)
                return kind, {}
            if kind == "error":
                if job.stop:
                    return "stopped", {}
                if not reopened:
                    reopened = True
                    await self.open()
                    continue
                return "error", {}
            if kind == "challenge" and not second_look:
                second_look = True
                await asyncio.sleep(random.uniform(4, 8))
                continue
            if USE_PROXY and ADDRESS_REST_MINUTES > 0:
                return kind, {}  # no hopping: this address rests and the link waits its turn (see worker_loop)
            if USE_PROXY and moves < 2 and not job.stop:
                moves, second_look = moves + 1, False
                old = self.port
                await self.open(new_ip=True)
                say(f"Row {row}: blocked ({status_name(kind)}) on port {old} - Browser {self.n} moved to port {self.port}.")
                if kind == "rate_limit":
                    await asyncio.sleep(random.uniform(20, 40))
                continue
            return kind, {}


class Job:
    def __init__(self, status, folder, page):
        self.status = status
        self.ports = Ports(PROXY_PORTS) if USE_PROXY else None
        self.ext_folder, self.ext_page, self.ext_id = folder, page, extension_id(folder)
        self.saver = Saver(status)
        self.light_off, self.full_needed = not LIGHT, 0
        self.blocks_in_a_row, self.errors_in_a_row, self.pauses, self.pause_until = 0, 0, 0, 0
        self.started = time.time()
        self.deadline = self.started + RUN_MINUTES * 60 if RUN_MINUTES > 0 else float("inf")
        self.taken, self.stop, self.out_of_time, self.problem = 0, False, False, None
        self.why = None  # why it stopped early: "errors", "blocked", "failing", "user" or "problem"
        self.recent = []  # the last FAIL_WINDOW outcomes: "read", "not found", "blocked", "error" or "no read"
        self.bytes = 0
        self.by_type = {}
        self.stats = {"read": 0, "no read": 0, "blocked": 0, "error": 0, "not found": 0, "limited": 0, "turned away": 0}
        self.todo = []  # (row, link) still to open, in order
        self.site_gap = {}  # site -> seconds kept between its pages (0 = full speed)
        self.site_next = {}  # site -> earliest time its next page may be opened
        self.site_log = {}  # site -> its last SITE_WINDOW outcomes (True = read)
        self.second_looks = {}  # link -> earliest time for its second look
        self.site_rest = {}  # site -> minutes of its last rest (doubles while it keeps limiting this address)
        self.site_rest_until = {}  # site -> time its rest ends
        self.queued = set()  # links already put in line this run
        self.last_busy = time.time()  # the last time a link was taken (WATCH_MINUTES counts from there)

    def watching(self):
        """WATCH_MINUTES: True while the run should stay open for new links."""
        return (WATCH_MINUTES > 0 and not self.stop and time.time() < self.deadline
                and time.time() - self.last_busy < WATCH_MINUTES * 60)

    def take(self, second_looks_only=False):
        """The next link that may be opened now: ((row, link), 0). If every one left has to wait:
        (None, seconds until the first may go). If none are left: (None, None)."""
        now, soonest = time.time(), None
        for i, (row, url) in enumerate(self.todo):
            if second_looks_only and url not in self.second_looks:
                continue
            site = site_of(url)
            ready = max(self.site_next.get(site, 0), self.site_rest_until.get(site, 0), self.second_looks.get(url, 0))
            if ready <= now:
                del self.todo[i]
                self.site_next[site] = now + self.site_gap.get(site, 0)
                return (row, url), 0
            soonest = ready if soonest is None else min(soonest, ready)
        return None, (None if soonest is None else soonest - now)

    def look_again(self, row, url):
        """A page with nothing to read: back in the line for a second look later."""
        self.second_looks[url] = time.time() + SECOND_LOOK_AFTER
        self.todo.insert(0, (row, url))

    def rest_site(self, site, row, url):
        """The site says there have been too many lookups: leave it alone for a while. The link waits in line."""
        now = time.time()
        self.todo.insert(0, (row, url))
        if now < self.site_rest_until.get(site, 0):  # already resting (another browser found out first)
            return
        rest = min(SITE_REST_MAX_MINUTES, self.site_rest[site] * 2) if self.site_rest.get(site) else SITE_REST_MINUTES
        self.site_rest[site] = rest
        self.site_rest_until[site] = now + rest * 60
        say(f"Row {row}: that site says there have been too many lookups from this address - leaving it alone "
            f"for {rest:g} min. Its links wait their turn (no tries used); other sites carry on.")

    def outcome(self, site, row, read):
        """Notes whether a page from this site had something to read, and sets the site's pace from that."""
        log = self.site_log.setdefault(site, [])
        log.append(read)
        del log[:-SITE_WINDOW]
        empty = log.count(False)
        old = self.site_gap.get(site, 0)
        gap = next((g for n, g in SITE_GAPS if empty >= n), 0.0)
        if gap != old:
            if gap > old:
                say(f"Row {row}: {empty} of the last {len(log)} pages from that site had nothing to read or an error - "
                    f"slowing down on it to one page every {gap:.0f} s.")
            elif gap:
                say(f"Reads are coming back from that site - one page every {gap:.0f} s now.")
            else:
                say("Reads are coming back from that site - full speed on it again.")
        self.site_gap[site] = gap
        if read:
            self.site_rest.pop(site, None)  # the next cut-off starts again from the shortest rest
        else:
            self.site_next[site] = max(self.site_next.get(site, 0), time.time() + gap)

    def tally(self, what):
        """Notes how a page went. Too many failures among the recent ones stops the run (they cost data)."""
        self.recent.append(what)
        del self.recent[:-max(1, FAIL_WINDOW)]
        failed = [w for w in self.recent if w in FAILED]
        if FAIL_STOP and len(failed) >= FAIL_STOP and not self.stop:
            self.stop, self.why = True, "failing"
            counts = ", ".join(f"{failed.count(k)} {k}" for k in FAILED if failed.count(k))
            say(f"{len(failed)} of the last {len(self.recent)} pages failed ({counts}) - stopping, so data isn't "
                "spent on failures.")

    def proxy_url(self, port):
        if not USE_PROXY:
            return None
        return f"http://{quote(PROXY_USER, safe='')}:{quote(PASSWORD, safe='')}@{PROXY_HOST}:{port}"

    async def count_bytes(self, request):
        try:
            if request.url.startswith(("http://", "https://")):
                sizes = await request.sizes()
                n = (sizes.get("responseBodySize") or 0) + (sizes.get("responseHeadersSize") or 0) \
                    + (sizes.get("requestHeadersSize") or 0) + (sizes.get("requestBodySize") or 0)
                self.bytes += n
                kind = request.resource_type or "other"
                self.by_type[kind] = self.by_type.get(kind, 0) + n
        except Exception:
            pass


def mark(job, row, link, status_text, count_try=True):
    k = key_of(link)
    r = job.status.setdefault(k, {"row": row, "link": k, "status": "", "tries": 0, "time": "", "run": ""})
    r.update(row=row, status=status_text, time=now_utc(), run=str(RUN_ID))
    if count_try:
        r["tries"] += 1


async def worker_loop(worker, job):
    while not job.stop:
        only_second = bool(LIMIT and job.taken >= LIMIT)  # the limit is reached: just finish the second looks
        if only_second and not job.second_looks:
            return
        if time.time() > job.deadline:
            job.out_of_time = True
            return
        while time.time() < job.pause_until and not job.stop:
            await asyncio.sleep(min(5, max(0.1, job.pause_until - time.time())))
        if job.stop:
            return
        item, wait = job.take(only_second)
        if item is None:
            if wait is None and not job.watching():
                return
            await asyncio.sleep(min(5, max(0.1, wait if wait is not None else 2)))  # wait a little (or for new links)
            continue
        job.last_busy = time.time()
        row, url = item
        second = url in job.second_looks
        if not second:
            job.taken += 1
        try:
            kind, reads = await worker.lookup(row, url, patience=2 if second else 1)
        except Stop:
            raise
        except Exception as e:
            kind, reads = "error", {}
            say(f"Row {row}: {short(e)}")
        if kind == "stopped" or (job.stop and kind == "error"):
            return  # cut off by stopping: it's opened again next time, without using a try

        if kind == "rate_limit" and not USE_PROXY:
            job.stats["limited"] += 1
            job.second_looks.pop(url, None)
            if not second:
                job.taken -= 1  # it's opened again later and counted then
            job.outcome(site_of(url), row, False)
            job.rest_site(site_of(url), row, url)
            await asyncio.sleep(random.uniform(*PAUSE_SECONDS))
            continue
        if kind in BLOCK_KINDS and USE_PROXY and ADDRESS_REST_MINUTES > 0:
            job.stats["turned away"] += 1
            job.second_looks.pop(url, None)
            if not second:
                job.taken -= 1  # it's opened again later and counted then
            job.todo.insert(0, (row, url))  # back in line, no try used
            port, minutes = worker.port, job.ports.rest_for(worker.port)
            await worker.rest_address(minutes)
            say(f"Row {row}: the site turned away the address on port {port} ({status_name(kind)}) - that address "
                f"rests {minutes:g} min; the link waits its turn (no try used).")
            continue
        if kind in ("site_error", "page_error"):
            why = (f"the site answered with a server error ({worker.last_status})" if kind == "site_error"
                   else f"the page didn't load ({worker.last_problem})")
            if not second:  # the site is busy: this link goes back in line, and the site's pages slow down
                job.outcome(site_of(url), row, False)
                job.tally("error")
                job.look_again(row, url)
                say(f"Row {row}: {why} - it gets another try in a minute or more.")
                await asyncio.sleep(random.uniform(*PAUSE_SECONDS))
                continue
            say(f"Row {row}: {why} again.")
            kind = "error"
        if kind == "no read" and not second:
            job.outcome(site_of(url), row, False)
            job.tally("no read")
            job.look_again(row, url)
            say(f"Row {row}: nothing to read yet - it gets a second look in a minute or more.")
            await asyncio.sleep(random.uniform(*PAUSE_SECONDS))
            continue
        job.second_looks.pop(url, None)
        if kind is None:
            job.stats["read"] += 1
            job.tally("read")
            if job.ports is not None:
                job.ports.welcome(worker.port)
            job.outcome(site_of(url), row, True)
            job.blocks_in_a_row = job.errors_in_a_row = 0
            mark(job, row, url, "read", count_try=False)  # counted once it's saved
            job.saver.add(reads, url)
            say(f"Row {row}: read by the extension ({len(reads)} read{'s' if len(reads) != 1 else ''}).")
            if FAST_SAVE:
                job.saver.soon(job)
            else:
                await job.saver.flush()
        else:
            bucket = ("blocked" if kind in BLOCK_KINDS else "not found" if kind == "not_found"
                      else "no read" if kind == "no read" else "error")
            job.stats[bucket] += 1
            job.tally(bucket)
            if bucket in ("no read", "error"):
                job.outcome(site_of(url), row, False)
            mark(job, row, url, status_name(kind))
            say(f"Row {row}: {status_name(kind)}.")
            job.errors_in_a_row = job.errors_in_a_row + 1 if bucket == "error" else 0
            if job.errors_in_a_row >= ERRORS_BEFORE_STOP:
                job.stop, job.why = True, job.why or "errors"
                say(f"{ERRORS_BEFORE_STOP} errors in a row - something's wrong with the connection, so this run stops. "
                    "The next run tries again.")
                return
            if bucket == "blocked":
                job.blocks_in_a_row += 1
                if job.blocks_in_a_row >= BLOCKS_BEFORE_PAUSE and time.time() >= job.pause_until:
                    job.pauses += 1
                    job.blocks_in_a_row = 0
                    if job.pauses >= PAUSES_BEFORE_STOP:
                        job.stop, job.why = True, job.why or "blocked"
                        say("Still blocked after several pauses - stopping this run. The next run tries again later.")
                        return
                    job.pause_until = time.time() + PAUSE_ALL_MINUTES * 60
                    say(f"{BLOCKS_BEFORE_PAUSE} blocked lookups in a row - pausing for {PAUSE_ALL_MINUTES:g} min.")
        if not second and job.taken % 25 == 0:
            report(job)
        await asyncio.sleep(random.uniform(*PAUSE_SECONDS))


async def account_loop(worker, job):
    """ACCOUNT_MODE: the night's pages for one signed-in account - one at a time, at the set pace, inside the night
    hours, up to the night's number, and not one more after the site shows a limit, a sign-in page or a warning."""
    seen = {"good": 0}
    try:
        await account_pages(worker, job, seen)
    finally:
        if seen["good"] and NIGHT["stopped"] != "sign-in":  # (never a signed-out browser's state over a good one)
            await keep_session(worker, job)
        note_night()


async def account_pages(worker, job, seen):
    bad, session, last_start, empty = 0, 0, 0.0, []

    def halt(word, text):
        job.stop = True
        NIGHT["stopped"] = NIGHT["stopped"] or word
        if word == "sign-in":
            NIGHT["session"] = SESSION["mark"]
        note_night()
        say(f"{text} No more pages tonight.")

    def keep(records, url):
        if records:
            job.saver.add(records, url)

    while not job.stop:
        if time.time() > job.deadline:
            job.out_of_time = True
            return
        night, _, go_on = night_now()
        if night != NIGHT["id"] or not (go_on or TRY_PAGES):
            say(f"It's past {clock_text(max(NIGHT_LATEST, NIGHT_HOURS[1]))} - the rest waits for the next night.")
            return
        if NIGHT["pages"] >= NIGHT["quota"]:
            say(f"Tonight's pages are done ({NIGHT['pages']}) - the rest waits for tomorrow night.")
            return
        if TRY_PAGES and session >= TRY_PAGES:
            say(f"The trial's {session} pages are done.")
            return
        item, wait = job.take()
        if item is None:
            if wait is None:
                return  # the list is done
            await asyncio.sleep(min(5, max(0.1, wait)))
            continue
        gap = (SLOW_START_SECONDS if session < SLOW_START_PAGES else PAGE_EVERY_SECONDS) + random.uniform(0, PACE_JITTER_SECONDS)
        while time.time() < last_start + gap and not job.stop:
            await asyncio.sleep(0.25)
        if job.stop:
            job.todo.insert(0, item)
            return
        row, url = item
        job.taken, session, last_start = job.taken + 1, session + 1, time.time()
        try:
            kind, reads, late = await worker.lookup_once(row, url)
        except Stop:
            raise
        except Exception as e:
            kind, reads, late = "error", {}, {}
            say(f"Row {row}: {short(e)}")
        if kind == "stopped":
            return
        late_keep, _, late_halt, _ = sort_records(late, late=True)
        keep(late_keep, "")
        records, read, stop_reason, reasons = sort_records(reads)
        stop_reason = stop_reason or late_halt
        if read or records:  # the card was read, or the page said for good that there is none
            job.stats["read" if read else "not found"] += 1
            seen["good"] += 1 if read else 0
            mark(job, row, url, "read", count_try=False)  # counted once it's saved
            keep(records, url)
            say(f"Row {row}: " + ("read by the extension" if read else "no card there (noted)")
                + (" - under a warning from the site" if read and stop_reason == "warning" else "") + ".")
            if FAST_SAVE:
                job.saver.soon(job)
            else:
                await job.saver.flush()
        elif stop_reason:
            pass  # (the link keeps its place and uses no try: it wasn't the link's fault)
        elif kind in BLOCK_KINDS:
            job.stats["blocked"] += 1
        elif kind == "not_found":
            job.stats["not found"] += 1
            mark(job, row, url, status_name(kind))
            say(f"Row {row}: the site has no such page.")
        else:
            job.stats["no read"] += 1
            mark(job, row, url, "no read")
            why = (", ".join(sorted(set(reasons))) if reasons else
                   f"the page didn't load ({worker.last_problem})" if kind in ("page_error", "error") else
                   f"the site answered with an error ({worker.last_status})" if kind == "site_error" else
                   "the extension left nothing")
            say(f"Row {row}: nothing read ({why}) - it gets another turn on a later night.")
        if stop_reason:
            halt(stop_reason, {"limit": "The site says the account's daily limit is reached.",
                               "sign-in": "The site showed its sign-in page: the account isn't signed in here.",
                               "warning": "The site showed a warning."}[stop_reason])
            return
        if kind in BLOCK_KINDS and not read:
            halt("turned away", f"Row {row}: the site turned the address away ({status_name(kind)}).")
            return
        bad = 0 if read else bad + 1
        if read:
            empty = []
        else:
            notes = [str(rec.get("note") or "") for rec in (reads or {}).values() if isinstance(rec, dict)]
            empty.append({"row": row, "link": url, "note": next((n for n in notes if n), ""),
                          "reason": (", ".join(sorted(set(reasons))) if reasons else
                                     "page didn't load" if kind in ("page_error", "error") else
                                     status_name(kind) if kind else "the extension left nothing")})
        if bad >= BAD_IN_A_ROW:
            saved = await save_stop(job, empty[-BAD_IN_A_ROW:])
            rows = " and ".join(str(p["row"]) for p in empty[-BAD_IN_A_ROW:])
            job.stop_detail = (f"rows {rows} gave nothing ({'; '.join(p['reason'] for p in empty[-BAD_IN_A_ROW:])})"
                               + (f". Their links are saved in {share_name()}, folder {STOP_FOLDER}, and rest "
                                  f"{STOP_REST_DAYS:g} days so the next night doesn't stop at the same place"
                                  if saved else ""))
            halt("nothing read", f"{bad} pages in a row with nothing read: {job.stop_detail}.")
            return
        if seen["good"] and session % SESSION_SAVE_PAGES == 0:
            await keep_session(worker, job)
        if job.taken % 25 == 0:
            report(job)
            say(f"Tonight so far: {NIGHT['pages']} pages.")


def report(job, final=False):
    s = job.stats
    mins = (time.time() - job.started) / 60
    pages = s["read"] + s["no read"] + s["not found"]
    data = (f" Proxy data: about {job.bytes / 1e6:.2f} MB"
            + (f", {job.bytes / 1e3 / pages:.0f} KB per page." if pages else ".")) if USE_PROXY else ""
    part = f" (part {PART} of {PARTS})" if PARTS > 1 else ""
    line = (f"{'Done' if final else 'So far'}{part}: {s['read']} read by the extension, {job.saver.saved} saved, "
            f"{s['no read']} no read, {s['blocked']} blocked, {s['error']} errors, {s['not found']} not found - "
            f"{mins:.0f} min.{data}")
    if s["limited"]:
        line += f" The site said 'too many lookups' {s['limited']} time{'s' if s['limited'] != 1 else ''}."
    if s["turned away"]:
        line += f" Addresses turned away by the site (and rested): {s['turned away']}."
    if job.saver.share.on:
        line += f" {job.saver.share.copied} copied to {share_name()}."
    if ATTACHED["spec"] or ATTACHED["data"]:
        line += (f" Added to the reads: the spec number on {ATTACHED['spec']}, data on {ATTACHED['data']}"
                 + (f" (about {ATTACHED['chars'] // ATTACHED['data']:,} characters each)" if ATTACHED["data"] else "") + ".")
    say(line)
    if final and USE_PROXY and pages and job.by_type:
        top = sorted(job.by_type.items(), key=lambda kv: -kv[1])[:6]
        say("Data per page by type: " + ", ".join(f"{k} {v / 1e3 / pages:.0f} KB" for k, v in top)
            + f". Skipping pictures/fonts/video/trackers: {'off' if job.light_off else 'on'}.")
    return line


async def check_proxy(job):
    """Checks Decodo accepts the password, on up to 3 ports (one address may be offline)."""
    from scrapling.fetchers import FetcherSession

    problem = ""
    for port in job.ports.free[:3]:
        try:
            async with FetcherSession(retries=1, timeout=30, proxy=job.proxy_url(port)) as s:
                r = await s.get(IP_CHECK_URL)
            status = r.status
        except Exception as e:
            status, problem = (407 if "407" in str(e) else None), short(e)
        if status == 407:
            raise Stop(PROXY_LOGIN_REFUSED + " No links were tried.")
        if status is not None:
            say("Proxy password accepted." if status == 200 else f"The proxy answered (status {status}); carrying on.")
            return
    raise Stop(f"Couldn't reach the Decodo proxy ({problem}). No links were tried; the next run tries again.")


def check_share_key():
    """INBOX_SAVE off: the reads' only home is SHARE_REPO, so its key is checked before anything is opened."""
    if not (SHARE_REPO and (SHARE_KEY or SHARE_URL)):
        raise Stop(f"{SHARE_KEY_WHERE[0].upper() + SHARE_KEY_WHERE[1:]} isn't set, and these reads are saved to "
                   f"{share_name()} only. No links were tried.")
    rc, out = git(["ls-remote", "-q", share_url(), "HEAD"], timeout=60)
    if rc != 0:
        if SHARE_AUTH.search(out):
            raise Stop(f"GitHub turned down {SHARE_KEY_WHERE}: it's wrong, expired, or can't write to "
                       f"{share_name()}. No links were tried.")
        raise Stop(f"Couldn't reach {share_name()} ({out.strip()[:120]}). No links were tried; the next run tries again.")
    say(f"The key for {share_name()} was accepted.")


def check_key():
    rc, out = git(["ls-remote", "-q", inbox_url(), "HEAD"], timeout=60)
    if rc != 0:
        if any(w in out.lower() for w in AUTH_WORDS):
            raise Stop(f"GitHub turned down {KEY_WHERE}: it's wrong, expired, or can't reach {INBOX_REPO}. "
                       "No links were tried.")
        raise Stop(f"Couldn't reach the inbox repo ({out.strip()[:120]}). No links were tried; the next run tries again.")
    say("Inbox key accepted.")


def refresh_links():
    """WATCH_MINUTES: brings the links file up to date with REFRESH_LINKS. Returns (ok, why not)."""
    if not REFRESH_LINKS:
        return True, ""
    try:
        r = subprocess.run(REFRESH_LINKS, shell=True, capture_output=True, text=True, timeout=90, start_new_session=True)
    except subprocess.TimeoutExpired:
        return False, "it took too long"
    out = (r.stderr or r.stdout or "").strip().splitlines()
    return r.returncode == 0, mask(out[-1][:150] if out else f"exit {r.returncode}")


async def watch_list(job):
    """WATCH_MINUTES: while the run is open, checks the links file every WATCH_EVERY seconds and puts new links in
    line straight away (also while the earlier ones are still being opened)."""
    complained = 0.0
    while not job.stop:
        await asyncio.sleep(WATCH_EVERY)
        if job.stop:
            return
        ok, why = await asyncio.to_thread(refresh_links)
        if not ok:
            if time.time() - complained > 600:
                complained = time.time()
                say(f"Couldn't check the list for new links ({why}); trying again.")
            continue
        try:
            links = read_links() or []
        except Exception:
            continue
        if RESTART_ON_CLEAR and job.status and list_restarted(links, job.status):
            start_over(job.status)  # (the same records the saver keeps up to date)
            current = {u for _, u in links}
            job.todo = [(r, u) for r, u in job.todo if u in current]
            job.queued = {u for _, u in job.todo}
            for u in [u for u in job.second_looks if u not in current]:
                del job.second_looks[u]
        new = [(r, u) for r, u in links
               if u not in job.queued and in_my_part(u) and not is_done(job.status.get(key_of(u)))]
        if new:
            job.queued.update(u for _, u in new)
            if NEWEST_FIRST:
                job.todo[:0] = new[::-1]  # ahead of the older ones still waiting
            else:
                job.todo.extend(new)
            job.last_busy = time.time()
            say(f"{len(new)} new link{'s' if len(new) != 1 else ''} in the list - opening "
                f"{'them' if len(new) != 1 else 'it'} now.")


async def keep_sharing_status(job):
    """SHARED_STATUS: this machine's progress goes into the shared file now and then, not only at the end."""
    while not job.stop:
        await asyncio.sleep(SHARE_STATUS_MINUTES * 60)
        await asyncio.to_thread(push_shared_status, {k: dict(r) for k, r in job.status.items()})


DRIVERS = []  # the browser drivers' processes, so a second Ctrl+C can close the browsers at once


def keep_browsers_out_of_ctrl_c():
    """Ctrl+C in a terminal goes to every program started from it, so it used to close the browsers mid-page
    (and the pages they were on were lost). The browser driver now runs on its own: Ctrl+C reaches only this
    script, which finishes the pages in progress, saves and closes the browsers itself."""
    if os.name != "posix" or getattr(asyncio.create_subprocess_exec, "own_session", False):
        return
    real = asyncio.create_subprocess_exec

    async def exec_on_its_own(*args, **kwargs):
        kwargs.setdefault("start_new_session", True)
        proc = await real(*args, **kwargs)
        DRIVERS.append(proc)
        return proc

    exec_on_its_own.own_session = True
    asyncio.create_subprocess_exec = exec_on_its_own


async def open_links():
    keep_browsers_out_of_ctrl_c()
    todo, links, status = plan()
    if not todo:
        output(more="false")
        return None
    if USE_PROXY and not PASSWORD:
        raise Stop("The DECODO_PASSWORD secret isn't set. In this repo: Settings > Secrets and variables > Actions > "
                   "New repository secret. No links were tried.")
    if INBOX_SAVE and not KEY and not INBOX_URL:
        raise Stop("The CARD_INBOX_KEY secret isn't set: the GitHub key that can write to the inbox repo. In this repo: "
                   "Settings > Secrets and variables > Actions > New repository secret. No links were tried.")
    folder, page = find_extension()
    if ACCOUNT_MODE and not TRY_PAGES and EARLY["seconds"] > 0:
        mins = max(1, round(EARLY["seconds"] / 60))
        say(f"Account {PART} starts in about {mins} minute{'s' if mins != 1 else ''} tonight; waiting until then.")
        while EARLY["seconds"] > 0:
            await asyncio.sleep(min(60, EARLY["seconds"] + 1))
            night_now()
        if not load_night():
            say("The hours a run may start in are over; nothing is opened.")
            output(more="false")
            return None
    job = Job(status, folder, page)
    loop = asyncio.get_running_loop()
    presses = []

    def ask_stop():
        presses.append(1)
        job.stop, job.why = True, "user"
        if len(presses) == 1:
            say("Stopping: finishing the pages in progress and saving. Press Ctrl+C again to close the browsers now.")
        elif len(presses) == 2:
            say("Closing the browsers now and saving what's been read. Press Ctrl+C again to quit without saving.")
            for proc in DRIVERS:
                try:
                    proc.kill()
                except Exception:
                    pass
        else:
            say("Quit without saving the last reads; those links get opened again next time.")
            os._exit(130)

    try:
        loop.add_signal_handler(signal.SIGINT, ask_stop)
    except (NotImplementedError, RuntimeError, ValueError):
        pass
    if INBOX_SAVE:
        check_key()
    else:
        check_share_key()
    job.saver.share.start()  # (catches up on earlier reads in the background while the browsers start)
    if USE_PROXY:
        await check_proxy(job)
    job.todo = list(todo)
    job.queued = {u for _, u in todo}
    want = min(LIMIT, len(todo)) if LIMIT else len(todo)
    count = max(1, min(BROWSERS, BROWSERS if WATCH_MINUTES > 0 else want, len(job.ports.free) if USE_PROXY else BROWSERS))
    workers = [Worker(i + 1, job) for i in range(count)]
    say(f"Starting {count} browser(s) with the extension" + (" through Decodo." if USE_PROXY else " without a proxy."))
    tasks = [asyncio.create_task((account_loop if ACCOUNT_MODE else worker_loop)(w, job)) for w in workers]
    watcher = asyncio.create_task(watch_list(job)) if WATCH_MINUTES > 0 else None
    sharer = asyncio.create_task(keep_sharing_status(job)) if SHARED_STATUS else None
    if watcher:
        say(f"Links added to the list during this run are opened too; it stays open {WATCH_MINUTES:g} min after the "
            "last one.")
    try:
        waiting = set(tasks)
        while waiting:  # if one browser hits a problem, the others finish their link and stop too
            done, waiting = await asyncio.wait(waiting, return_when=asyncio.FIRST_EXCEPTION)
            if any(t.exception() for t in done):
                job.stop, job.why = True, job.why or "problem"
        for t in tasks:
            e = t.exception()
            if isinstance(e, Stop):
                job.problem = job.problem or str(e)
            elif e is not None:
                say(f"A browser stopped with an error: {short(e)}")
    finally:
        if watcher:
            watcher.cancel()
        for w in workers:  # take any last reads before the browsers close
            try:
                if w.ext is not None:
                    last = await w.reads()
                    if ACCOUNT_MODE:
                        last = sort_records(last, late=True)[0]
                    if last:
                        job.saver.add(last, "")
            except Exception:
                pass
            await w.close()
        if job.saver.task is not None and not job.saver.task.done():  # let a background save finish
            try:
                await asyncio.wait_for(asyncio.shield(job.saver.task), 300)
            except Exception:
                pass
        try:  # (also after a problem: saving doesn't go through the proxy, and a refused key just stops again)
            await job.saver.flush(force=True)
        except Stop as e:
            job.problem = job.problem or str(e)
        share = job.saver.share
        if share.task is not None and not share.task.done():  # let the copy to share finish
            try:
                await asyncio.wait_for(asyncio.shield(share.task), 180)
            except Exception:
                pass
        if share.on and share.pending:
            say(f"{len(share.pending)} read(s) weren't copied to {share_name()} yet; the next run copies them.")
        if sharer:
            sharer.cancel()
        unsaved = 0
        for r in status.values():
            if r["status"] == "read":
                r["status"] = "not saved"
                unsaved += 1
        save_status(status)
        if SHARED_STATUS:
            await asyncio.to_thread(push_shared_status, {k: dict(r) for k, r in status.items()})
        line = report(job, final=True)
        if ACCOUNT_MODE:
            say(f"Tonight ({NIGHT['id']}): {NIGHT['pages']} of {NIGHT['quota']} pages opened"
                + (f"; stopped for the night: {NIGHT['stopped']}." if NIGHT["stopped"] else "."))
            if NIGHT["stopped"] in ALERT_STOPS:  # (a failed run gets noticed)
                job.problem = job.problem or (f"Stopped for the night after {NIGHT['pages']} pages: "
                                              f"{NIGHT['stopped']}"
                                              + (f" - {job.stop_detail}" if getattr(job, "stop_detail", "") else "")
                                              + ". Nothing more is opened until tomorrow night"
                                              + (f", and not before account {PART} is signed in again with "
                                                 f"{SIGNIN_HELPER} on the Mac." if NIGHT["stopped"] == "sign-in" else "."))
        if unsaved:
            say(f"{unsaved} read(s) couldn't be saved; those links get opened again next run.")
        if job.out_of_time:
            say(f"Reached RUN_MINUTES ({RUN_MINUTES:g}); the rest wait for the next run.")
        summary([f"**Link opener** - {line}"])  # a stop reason is added by main()
        try:
            links = (read_links() or links) if WATCH_MINUTES > 0 else links  # (new links may have come in)
        except Exception:
            pass
        left = sum(1 for _, u in links if in_my_part(u) and not is_done(status.get(key_of(u))))
        output(more=str(bool(left) and job.saver.saved > 0 and not job.problem).lower(),
               message=f"Opened links: {job.saver.saved} saved, {left} to go")
    if job.problem:
        raise Stop(job.problem)
    return job


SIGNIN_PAGE = """<html><head><title>Sign in - account {n}</title></head>
<body style="font: 18px/1.5 -apple-system, Helvetica, sans-serif; max-width: 34em; margin: 0 auto; padding: 4em 1em; color: #111; background: #fff">
<h2>Account {n}</h2>
<p>1. In this tab, type the site's address in the bar at the top and sign in to <b>account {n}</b> the way you always do.</p>
<p>2. When you can see you're signed in, leave this window open, go back to VS Code and press Return there.</p>
<p>Keep to this one site in this window, and don't sign out afterwards (signing out ends the saved sign-in too).</p>
</body></html>"""


async def sign_in():
    """Run by 27.py on your Mac: opens a browser window on the account's own address for you to sign in by hand.
    When you say so, the signed-in session - that site's cookies and storage, nothing else - is saved, locked with
    its own key (SESSION_KEY), for the cloud run to use. Nothing of it is shown, logged or left on the Mac, and no password
    is ever seen by this program."""
    from scrapling.fetchers import AsyncStealthySession, FetcherSession

    if not SESSION_KEY:
        raise Stop(f"{SESSION_KEY_WHERE[0].upper() + SESSION_KEY_WHERE[1:]} is missing, so the sign-in couldn't be "
                   "locked. Nothing was opened.")
    if not (SHARE_REPO and (SHARE_KEY or SHARE_URL)):
        raise Stop(f"{SHARE_KEY_WHERE[0].upper() + SHARE_KEY_WHERE[1:]} is missing, so there's nowhere to save the "
                   "sign-in. Nothing was opened.")
    if USE_PROXY and not PASSWORD:
        raise Stop("The proxy password is missing. Nothing was opened.")
    rc, out = git(["ls-remote", "-q", share_url(), "HEAD"], timeout=60)
    if rc != 0:
        if SHARE_AUTH.search(out):
            raise Stop(f"GitHub turned down {SHARE_KEY_WHERE}: it's wrong, expired, or can't write to {share_name()}. "
                       "Nothing was opened.")
        raise Stop(f"Couldn't reach GitHub ({out.strip()[:120]}). Check the internet connection and try again.")
    if "isn't the same text" in load_session()[2]:  # (a sign-in saved earlier, by the cloud run or from here)
        say(f"Note: the sign-in saved for account {PART} before can't be unlocked with {SESSION_KEY_WHERE}, so that "
            "key and the CL_SESSION_KEY secret on GitHub may not hold the same text. After this, check that the "
            "secret is a copy of it.")
    port = sorted(Ports(PROXY_PORTS).free)[0] if USE_PROXY else None
    zone = None
    if USE_PROXY:
        proxy = f"http://{quote(PROXY_USER, safe='')}:{quote(PASSWORD, safe='')}@{PROXY_HOST}:{port}"
        try:
            async with FetcherSession(retries=1, timeout=30, proxy=proxy) as s:
                r = await s.get(IP_CHECK_URL)
            if r.status == 407:
                raise Stop(PROXY_LOGIN_REFUSED)
            info = json.loads((r.body or b"{}").decode("utf-8", "ignore"))
            zone = (info.get("city") or {}).get("time_zone") or info.get("time_zone") or info.get("timezone")
        except Stop:
            raise
        except Exception as e:
            if "407" in str(e):
                raise Stop(PROXY_LOGIN_REFUSED)
            raise Stop(f"Couldn't get through account {PART}'s address ({short(e)}). Check the internet connection "
                       "and try again. Nothing was opened.")
    profile = os.path.join(WORK, f"sign-in-{PART}")
    shutil.rmtree(profile, ignore_errors=True)
    options = dict(headless=HEADLESS, real_chrome=SIGNIN_REAL_CHROME, solve_cloudflare=False, hide_canvas=True,
                   block_webrtc=True, timeout=60000, user_data_dir=profile)
    if zone and MATCH_TIMEZONE:
        options["timezone_id"] = zone
    if USE_PROXY:
        options["proxy"] = {"server": f"http://{PROXY_HOST}:{port}", "username": PROXY_USER, "password": PASSWORD}
    browser = AsyncStealthySession(**options)
    await browser.start()
    saved = False
    try:
        ctx = browser.context
        page = ctx.pages[0] if ctx.pages else await ctx.new_page()
        try:
            await page.set_content(SIGNIN_PAGE.replace("{n}", str(PART)))
        except Exception:
            pass
        say(f"A browser window is open on account {PART}'s own address. In it, go to the site and sign in to account "
            f"{PART} the way you always do.")
        auto, tries = os.environ.get("SIGNIN_AUTO", ""), 0
        while True:
            tries += 1
            if auto:  # (for testing only: goes to a page itself instead of waiting for a person)
                if tries > 1:
                    raise Stop("The test page left no sign-in.")
                await page.goto(auto, timeout=30000)
                await page.wait_for_timeout(2500)
                answer = ""
            else:
                try:
                    answer = await asyncio.to_thread(
                        input, "\nWhen you're signed in, press Return here (or type q and Return to cancel): ")
                except EOFError:
                    raise Stop("This needs a terminal to wait for you in. In VS Code, run it with the triangle "
                               "(Run Python File).")
            if answer.strip().lower() in ("q", "quit", "cancel"):
                say("Cancelled.")
                return False
            sites = sorted({site_base(p.url) for p in ctx.pages if p.url.startswith(("http://", "https://"))} - {""})
            if not sites:
                say("No site is open in the window yet. Go to the site there and sign in, then press Return here.")
                continue
            if len(sites) > 1:
                say("More than one site is open in the window. Close the other tabs so only the site you signed in "
                    "to is left, then press Return here.")
                continue
            state = trim_session(await asyncio.wait_for(ctx.storage_state(indexed_db=True), 120), sites)
            if not (state["cookies"] or state["origins"]):
                say("The site hasn't kept anything in this window yet, so there's no sign-in to save. Make sure "
                    "you're signed in, then press Return here.")
                continue
            break
        state.update(v=1, account=PART, sites=sites, saved=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
        text = lock_session(state)
        if unlock_session(text) is None:
            raise Stop("The sign-in couldn't be locked properly, so it wasn't saved. Try again.")
        await asyncio.to_thread(share_save, [(f"{PART}.txt", text.encode("ascii"))], SESSION_FOLDER)
        saved = True
        say(f"Saved: account {PART}'s sign-in ({len(state['cookies'])} cookies, {len(state['origins'])} storage "
            f"area(s) of that one site), locked, in {share_name()}. The cloud run uses it from its next start.")
        say("You can leave the rest to it: the window closes now. Don't sign out of the site; just stop using this "
            "account in any other browser while the cloud run has it.")
        return True
    finally:
        try:
            await browser.close()
        except Exception:
            pass
        shutil.rmtree(profile, ignore_errors=True)  # nothing of the sign-in stays on this computer...
        shutil.rmtree(SHARE_COPY, ignore_errors=True)  # ...nor the working copy it was saved through
        if not saved:
            say("Nothing was saved.")


def setup_logging():
    """Scrapling's own log messages: warnings only, with links and secrets hidden."""
    from scrapling.fetchers import AsyncStealthySession, FetcherSession  # loading these sets up its logger

    del AsyncStealthySession, FetcherSession
    logging.getLogger("scrapling").addFilter(MaskLogs())
    logging.getLogger("scrapling").setLevel(logging.WARNING)


def refresh_progress():
    """On GitHub, a run that waited in line is handed this repo as it was when it was queued, so it would miss the
    progress the run before it saved - it would read those links again, and then fail to save its own progress. So
    the progress file's repo is brought up to date first."""
    folder = os.path.dirname(os.path.abspath(SHARED_STATUS or STATUS_FILE))
    if not os.environ.get("GITHUB_ACTIONS") or not os.path.isdir(os.path.join(folder, ".git")):
        return
    branch = os.environ.get("GITHUB_REF_NAME") or "main"
    rc, out = git(["fetch", "-q", "--depth", "1", "origin", f"refs/heads/{branch}"], cwd=folder, timeout=120)
    if rc == 0:
        rc, out = git(["reset", "-q", "--hard", "FETCH_HEAD"], cwd=folder, timeout=60)
    if rc != 0:
        say(f"Couldn't bring the progress up to date ({out.strip()[:120]}); carrying on with this copy.")


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else ""
    if what not in ("plan", "open", "save", "signin", "clean"):
        sys.exit("Use: python 24.py plan | open | save | signin | clean")
    if what == "signin":
        try:
            setup_logging()
            sys.exit(0 if asyncio.run(sign_in()) else 1)
        except Stop as e:
            say(str(e))
            sys.exit(1)
    if not os.path.isdir(REPO):
        sys.exit(f"Can't find the results repo folder ({REPO}).")
    refresh_progress()
    try:
        if ACCOUNT_MODE and what == "save":
            recall_night()
        if what == "save":  # SHARED_STATUS: this machine's progress into the shared file (after the run, to be sure)
            if push_shared_status(load_status()):
                say("Progress saved.")
            else:
                sys.exit(1)
        elif what == "plan":
            todo, _, _ = plan()
            output(work=str(bool(todo)).lower())
        elif what == "clean":
            clean_old_reads()
        else:
            setup_logging()
            asyncio.run(open_links())
    except Stop as e:
        say(str(e))
        summary([f"**Stopped:** {e}"])
        sys.exit(1)
    except Exception:
        print(mask(traceback.format_exc()), file=sys.stderr, flush=True)
        sys.exit(1)


if __name__ == "__main__":
    main()
