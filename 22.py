"""
22.py - the link opener for your extension, as the scan run uses it (15.yml). The list run (17.yml) and the
Mac helpers (13.py, 19.py) keep using 11.py, which is left as it was.

The link opener for your extension. It runs on GitHub's computers (12.yml starts it in
your results repo), so it keeps working with your laptop off.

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
Settings come from the env: section of 12.yml; the defaults are below. 13.py runs this same code on
your Mac instead (home internet, no proxy) for the big list.

Ctrl+C (or cancelling the run) finishes the pages in progress and saves before stopping. Pressed twice, it
closes the browsers at once and still saves what's been read.

By hand:  python 22.py plan | open
"""

import asyncio
import base64
import csv
import hashlib
import hmac
import io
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


# "Extra settings" typed into the Run workflow box (SET, like "BROWSERS=6 SETTLE_FAST_SECONDS=2"): for that run only,
# and only for the speed settings named here.
TUNABLE = ("BROWSERS", "PARTS", "BLOCK", "SETTLE_SECONDS", "SETTLE_FAST_SECONDS", "SETTLE_AFTER", "FAST_PAGE", "WARM",
           "POLL_SECONDS", "PAUSE_SECONDS", "LATE_WATCH_SECONDS", "DRILL_WAIT_SECONDS", "SHARE_PARALLEL", "HOP_FAST",
           "LIGHT", "COUNT_BYTES", "ATTACH", "ATTACH_DATA", "ATTACH_LOOK", "LOOK_ONLY", "DRILL_ROWS", "SPEC_LEARN", "SPEC_PROVE", "SHARE_FIRST", "KEEP_FULL", "PICTURE_STANDIN", "BROWSER_NICE", "UNFINISHED_GIVE_UP", "UNFINISHED_RELOAD_SECONDS", "READ_WAIT_SECONDS", "WATCH_HOT_EVERY", "WARM_AGAIN_MINUTES", "TROUBLE_PER_MINUTE",
           "TROUBLE_PAUSE_SECONDS", "WARM_OFF_MINUTES", "WARM_AT_ONCE", "WARM_GAP_SECONDS", "WARM_MAX_SECONDS",
           "LOOKUP_MAX_SECONDS", "PAGE_RETRY_SECONDS", "PAGE_ERROR_TRIES", "LATER_TRIES", "LATER_SECONDS",
           "START_GAP_SECONDS", "PAGE_TIMEOUT_SECONDS", "PROXY_REST_SECONDS", "DRILL_MAX_SECONDS", "SAVE_EVERY_SECONDS",
           "TREE_SAVE", "WATCH_EVERY", "RESPONSE_MAX_SECONDS", "CHECK_MAX_SECONDS", "RENEW_PASS", "RENEW_MINUTES", "RENEW_FIRST_MINUTES",
           "RENEW_STEP_SECONDS", "RENEW_GAP_SECONDS", "UNFINISHED_MAX_SECONDS")
for _kv in os.environ.get("SET", "").split():
    _k, _, _v = _kv.partition("=")
    if _k in TUNABLE and re.fullmatch(r"[A-Za-z0-9.,:-]+", _v):
        os.environ[_k] = _v

# ---------------- settings (set them in 12.yml) ----------------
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

EXTENSION_FOLDER = env("EXTENSION_FOLDER", "cert-reader")  # the extension's folder in the results repo
INBOX_REPO = env("INBOX_REPO", "driftcodedev/card-inbox")  # where reads are saved
INBOX_FOLDER = env("INBOX_FOLDER", "certs")  # folder in that repo
KEY = os.environ.get("CARD_INBOX_KEY", "").strip()  # GitHub key that can write to INBOX_REPO; never printed
KEY_WHERE = env("KEY_WHERE", "the CARD_INBOX_KEY secret")  # where that key is kept, for messages
# reads per save (the first save of a run is after 5, to check the key early); 25 on the Mac, so a hard stop loses little
BATCH = env_num("BATCH", 100 if os.environ.get("GITHUB_ACTIONS") else 25)

READ_WAIT_SECONDS = env_num("READ_WAIT_SECONDS", 25)  # longest wait for the extension's first read
SETTLE_SECONDS = env_num("SETTLE_SECONDS", 5)  # a read counts as finished after this long without changing
LOAD_WAIT_SECONDS = env_num("LOAD_WAIT_SECONDS", 10)  # longest wait for a page's last pieces once its HTML is in
BROWSER_NICE = int(env_num("BROWSER_NICE", 0))  # 1-19: the browsers run at this lower priority (0: as usual)
COUNT_BYTES = env_bool("COUNT_BYTES", True)  # adds up each page's data by type (one more question per request)
LIGHT = env_bool("LIGHT", True)  # skip pictures, fonts, video and trackers (after each IP's first page)
HEADLESS = env_bool("HEADLESS", False)  # 12.yml runs a hidden screen, so a "visible" browser works there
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
SPARE = env_num("PART", 1) > PARTS  # this machine isn't needed (the workflow has more machines than PARTS)
# Their progress goes into one shared file (SHARED_STATUS, in this repo's checkout). Each machine keeps its own in
# STATUS_FILE and merges it into the shared one every SHARE_STATUS_MINUTES and at the end - a finished link wins - so
# the machines never overwrite each other. Only scrambled codes are ever saved there (it needs LINK_KEY).
SHARED_STATUS = env("SHARED_STATUS", "")
SHARE_STATUS_MINUTES = env_num("SHARE_STATUS_MINUTES", 10.0)
# FAST_SAVE with several machines saving to the same repos: each saves at most once every SAVE_EVERY_SECONDS, with
# whatever came in meanwhile in the same save. 0 = save each read straight away (the scan run).
SAVE_EVERY_SECONDS = env_num("SAVE_EVERY_SECONDS", 0.0)

# ---- the scan run's speed settings (15.yml turns them on; left out, everything works as it did) ----
# FAST_PAGE: a page counts as open once its HTML is in, and the browser tool's Cloudflare step runs only when there is
# a check on the page (left to itself it waits 5 seconds on every page to see whether one turns up).
FAST_PAGE = env_bool("FAST_PAGE", False)
POLL_SECONDS = env_num("POLL_SECONDS", 0.5)  # how often the extension's storage is looked at while a page is open
# A read counts as finished after SETTLE_SECONDS without changing. Once the last SETTLE_AFTER reads all stayed as they
# first appeared, SETTLE_FAST_SECONDS is enough; the first read that does change (or that the extension updates after
# it was taken) puts SETTLE_SECONDS back for the rest of the run.
SETTLE_FAST_SECONDS = env_num("SETTLE_FAST_SECONDS", float(SETTLE_SECONDS))
SETTLE_AFTER = env_num("SETTLE_AFTER", 10)
# The page stays open after its read is taken; if the extension still updates the read within LATE_WATCH_SECONDS, the
# newer read is saved as well (the newest read of a cert is the one that counts).
LATE_WATCH_SECONDS = env_num("LATE_WATCH_SECONDS", 0.0)
# WARM: browsers open when the run starts (not at the first link), and each one first opens a page it has read before
# on every site, so Cloudflare's check is behind it when a scan comes in; while scans keep coming, a browser that
# hasn't opened a site's page for WARM_AGAIN_MINUTES does so again. WARM_START: the run stays open with nothing to read.
WARM = env_bool("WARM", False)
WARM_START = env_bool("WARM_START", False)
WARM_AGAIN_MINUTES = env_num("WARM_AGAIN_MINUTES", 20.0)
# RENEW_PASS: Cloudflare's pass for a site runs out in a browser after some minutes, and the next page there then
# waits 25-50 s for the check. (The date on the pass's cookie is a year off, so it's no help.) The run learns how
# long a pass lasts on each site from what it sees - how old a browser's pass was when a page still opened without
# the check, and how old when the check had come back. A browser with nothing to do then opens one page there as
# soon as its pass is that old and takes the check, so that a scan doesn't have to. While that age isn't known (or
# only roughly), one browser at a time tries: first when its pass is RENEW_FIRST_MINUTES old, then RENEW_STEP_SECONDS
# older each time. Only for RENEW_MINUTES after the run started or the list last changed.
# UNFINISHED_MAX_SECONDS: a read that still holds a piece the page was seen to take away again (on that site,
# after it had finished loading) is waited for this long at most, counted from when the read first appeared.
UNFINISHED_MAX_SECONDS = env_num("UNFINISHED_MAX_SECONDS", 0.0)
LANE_LINKS_URL = os.environ.get("LANE_LINKS_URL", "").strip()  # address 1: new links (GET)
LANE_READS_URL = os.environ.get("LANE_READS_URL", "").strip()  # address 2: a finished read (POST)
LANE_HEADER = os.environ.get("LANE_HEADER", "").strip()
LANE_SECRET = os.environ.get("LANE_SECRET", "").strip()
LANE_WAIT = int(env_num("LANE_WAIT_SECONDS", 25))  # how long address 1 may hold a request open
LANE_RETRY_SECONDS = env_num("LANE_RETRY_SECONDS", 300.0)  # off: one single try this often
LANE = {"off_until": 0.0, "state": "", "links": 0, "posted": 0, "lost": 0}
LANE_BUSY_SECONDS = env_num("LANE_BUSY_SECONDS", 30.0)  # after "too many requests": the next try this much later
LANE_POST_GAP_SECONDS = env_num("LANE_POST_GAP_SECONDS", 0.0)  # (a pause after each post, per poster; none is needed)
LANE_POSTERS = max(1, int(env_num("LANE_POSTERS", 8)))  # reads posted at the same time, at most
LANE_POST_MAX_WAIT = env_num("LANE_POST_MAX_WAIT", 15.0)  # a read that waited longer isn't posted (GitHub has it)
LANE_Q, LANE_LOCK = [], threading.Lock()  # the reads waiting to be posted: (name, bytes, when)
LANE_KEYS = set()  # links that came over the lane and aren't in the list yet (their records stay out of the files)
LANE_SEEN = set()  # every link that came over the lane in this show (the list's copy of it is never opened again)
ATTACH = env_bool("ATTACH", False)  # extra keys from the page itself go into the read's file (new keys only)
ATTACH_DATA = env_bool("ATTACH_DATA", False)  # the page's own data answer for its cert goes in as the key "data"
ATTACH_MAX_BYTES = int(env_num("ATTACH_MAX_BYTES", 20000))  # a bigger answer is left out (and its size logged once)
ATTACH_LOOK = env_bool("ATTACH_LOOK", False)
# With a word here "data" is only {"links": [...]}: the page's links whose address holds this word and a digit (own-site
# ones as path + query). A page without such a link gets no "data". Nothing else of the page goes into the read.
ATTACH_LINK_WORD = os.environ.get("ATTACH_LINK_WORD", "").strip().lower()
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


def digit_lens(items, cert):
    # {how many digits: how many different numbers}, for the 5-9 digit numbers in the items (the cert left out)
    out = {}
    for n in {n for s in items for n in re.findall(r"(?<![0-9])[0-9]{5,9}(?![0-9])", str(s))} - {cert}:
        out[len(n)] = out.get(len(n), 0) + 1
    return dict(sorted(out.items()))


LOOK_ONLY = env_bool("LOOK_ONLY", False)  # a speed-test run that only warms up and looks: no link is read again
JS_WHERE = r"""(certs) => {
  const NUM = /(?<![0-9])[0-9]{5,9}(?![0-9])/g;
  const two = h => h.split('.').slice(-2).join('.'), mine = two(location.hostname);
  const html = document.documentElement.outerHTML;
  const grab = (s, into) => { for (const n of ((s || '').match(NUM) || [])) into.add(n); };
  const drop = s => { certs.forEach(c => s.delete(c)); return s.size; };
  const ownL = new Set(), otherL = new Set();
  let ownAll = 0, ownWith = 0, otherAll = 0, otherWith = 0;
  for (const a of document.querySelectorAll('a[href]')) {
    let u; try { u = new URL(a.href, location.href); } catch (x) { continue; }
    const s = new Set(); grab(u.pathname + u.search + u.hash, s);
    if (two(u.hostname) === mine) { ownAll++; if (s.size) { ownWith++; s.forEach(n => ownL.add(n)); } }
    else { otherAll++; if (s.size) { otherWith++; s.forEach(n => otherL.add(n)); } }
  }
  const scr = new Set(); let scrN = 0, scrLen = 0, scrCert = 0;
  for (const s of document.querySelectorAll('script:not([src])')) {
    const t = s.textContent || ''; scrN++; scrLen += t.length; grab(t, scr);
    if (certs.some(c => c && t.includes(c))) scrCert++;
  }
  const skip = new Set(['href', 'src', 'srcset', 'style', 'class', 'd', 'points', 'viewbox', 'transform']);
  const att = new Set(), img = new Set(), txt = new Set(), hid = new Set();
  for (const el of document.querySelectorAll('*')) for (const a of el.attributes) {
    if (!skip.has(a.name.toLowerCase())) grab(a.value, att);
  }
  for (const el of document.querySelectorAll('img, source'))
    grab((el.getAttribute('src') || '') + ' ' + (el.getAttribute('srcset') || ''), img);
  grab(document.body ? document.body.innerText : '', txt);
  const hidden = document.querySelectorAll('input[type=hidden]');
  for (const el of hidden) grab(el.value, hid);
  return {cert: certs.map(c => c ? html.split(c).length - 1 : 0), ownAll, ownWith, ownNums: drop(ownL),
          otherAll, otherWith, otherNums: drop(otherL), scrN, scrLen, scrCert, scrNums: drop(scr),
          attNums: drop(att), imgNums: drop(img), txtNums: drop(txt), hidden: hidden.length, hidNums: drop(hid)};
}"""  # logs what a warm-up page is made of (sizes and counts, never content)
EXTRAS = {}  # the extension's key of a read -> the extra keys for its file
ATTACHED = {"spec": 0, "data": 0, "chars": 0}  # how many reads got an extra key this run (for the log)
SPEC_LEARN = env_bool("SPEC_LEARN", False)
SPEC_PROVE = max(1, int(env_num("SPEC_PROVE", 3)))  # a place counts after this many pages where it gave the number
SPEC_LEARN_PAGES = int(env_num("SPEC_LEARN_PAGES", 80))  # the places are learned on this many pages of a run
SPEC_WAYS = {}  # (site, kind, name) -> [pages where it gave exactly the spec number, pages where it gave something else]
SPEC_STATS = {"learned": 0, "link": 0, "elsewhere": 0, "none": 0}
SPEC_SITES = set()  # sites where a spec link was seen (only their pages can be "without one")
JS_SPEC_WAYS = r"""([spec, known, plain]) => {
  // spec: the page's spec number ('' when it has no spec link). known: [[kind, name], ...] places to look at.
  // Returns [[kind, name, [the different numbers found there]], ...] - with a spec, also every place that holds it.
  const two = h => h.split('.').slice(-2).join('.'), mine = two(location.hostname);
  let text = '';
  for (const s of document.querySelectorAll('script:not([src])')) text += (s.textContent || '') + '\n';
  const out = new Map();
  const put = (kind, name, v) => {
    const k = kind + '\u0001' + name;
    if (!out.has(k)) out.set(k, new Set());
    if (v !== null) out.get(k).add(v);
  };
  const esc = s => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  const TAIL = '\\\\*"\\s*:\\s*\\\\*"?';  // (the quotes may be escaped, as inside the page's own data)
  const names = new Set(known.filter(w => w[0] === 'key').map(w => w[1]));
  if (spec) {
    const re = new RegExp('([A-Za-z_][A-Za-z0-9_]{1,40})' + TAIL + spec + '(?![0-9.])', 'g');
    let m; while ((m = re.exec(text)) && names.size < 40) names.add(m[1]);
  }
  for (const name of names) {
    put('key', name, null);
    const re = new RegExp('(?<![A-Za-z0-9_])' + esc(name) + TAIL + '([0-9]{1,12})(?![0-9.])', 'g');
    let m, n = 0; while ((m = re.exec(text)) && n++ < 500) put('key', name, m[1]);
  }
  const temps = new Set(known.filter(w => w[0] === 'link').map(w => w[1])), links = [];
  for (const a of document.querySelectorAll('a[href]')) {
    let u; try { u = new URL(a.href, location.href); } catch (x) { continue; }
    if (two(u.hostname) !== mine) continue;
    const p = u.pathname + u.search;
    if (p.length > 300 || /\/spec\//i.test(p)) continue;
    const runs = [...p.matchAll(/[0-9]+/g)];
    for (const r of runs) {
      let t = '', at = 0;
      for (const q of runs) { t += p.slice(at, q.index) + (q.index === r.index ? '{S}' : '{N}'); at = q.index + q[0].length; }
      links.push([t + p.slice(at), r[0]]);
    }
  }
  if (spec) for (const [t, v] of links) if (v === spec && temps.size < 40) temps.add(t);
  for (const t of temps) put('link', t, null);
  for (const [t, v] of links) if (temps.has(t)) put('link', t, v);
  const rows = [...out.entries()].map(([k, v]) => { const i = k.indexOf('\u0001'); return [k.slice(0, i), k.slice(i + 1), [...v].slice(0, 6)]; });
  if (spec && plain) {  // (for a look: how often the number shows in the page, and what stands before it - words only)
    const words = new Set(plain), one = () => new RegExp('(?<![0-9])' + spec + '(?![0-9])', 'g');
    const count = t => (t.match(one()) || []).length;
    let addr = 0, value = 0, other = 0, m; const seen = new Set(), re = one();
    while ((m = re.exec(text))) {
      const before = text.slice(Math.max(0, m.index - 40), m.index);
      if (/\/spec\/[A-Za-z0-9-]+\/$/i.test(before)) addr++;
      else if (/[A-Za-z0-9_]\\*"\s*:\s*\\*"?$/.test(before)) value++;
      else {
        other++;
        if (seen.size < 6) seen.add(before.slice(-24).replace(/[0-9]+/g, 'N')
          .replace(/[A-Za-z]+/g, w => words.has(w.toLowerCase()) ? w : '?' + w.length));
      }
    }
    rows.push(['count', 'page', [String(count(document.documentElement.outerHTML))]], ['count', 'data', [String(count(text))]],
              ['count', 'text', [String(count(document.body ? document.body.innerText : ''))]],
              ['count', 'address', [String(addr)]], ['count', 'value', [String(value)]], ['count', 'other', [String(other)]]);
    for (const c of seen) rows.push(['before', c, []]);
  }
  return rows;
}"""
PLAIN_WORDS = set("spec id ids number num no card cards item items set sets key code pop population report reports cert certs "
                  "value ref slug path url href link category type product sku uid guid price prices guide auction auctions "
                  "detail details registry search view page lookup info data name title grade year".split())


def spec_mask(kind, name):
    # a place's name for the log: everyday words stay as they are, any other word shows only how long it is
    word = lambda w: w if w.lower() in PLAIN_WORDS else f"?{len(w)}"
    if kind == "key":
        return "value named " + " ".join(word(w) for w in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])|[0-9]+", name))
    return "link like " + re.sub(r"[{][SN][}]|[A-Za-z]+", lambda m: m.group(0) if m.group(0)[0] == "{" else word(m.group(0)), name)


def spec_learn(site, spec, found):
    # a page with a spec link: which other places gave exactly that number, which gave something else
    SPEC_SITES.add(site)
    SPEC_STATS["learned"] += 1
    for kind, name, values in found:
        if kind not in ("key", "link"):
            continue
        way = SPEC_WAYS.setdefault((site, kind, name), [0, 0])
        if values == [spec]:
            way[0] += 1
        elif values:
            way[1] += 1  # (another number, or several different ones: not a place to trust)


def spec_proven(site):
    return [[k, n] for (s, k, n), (a, d) in SPEC_WAYS.items() if s == site and a >= SPEC_PROVE and d == 0]


def spec_from(site, found):
    # a page without a spec link: the number, when every proven place that holds anything holds one number, the same one
    proven = {tuple(w) for w in spec_proven(site)}
    got = [v for kind, name, v in found if (kind, name) in proven and v]
    return got[0][0] if got and all(len(v) == 1 and v == got[0] for v in got) else ""
JS_SPEC = r"""() => {
  for (const a of document.querySelectorAll('a[href*="/spec/"]')) {
    const m = /\/spec\/[a-z0-9-]+\/(\d{1,12})(?:[\/?#]|$)/i.exec(a.getAttribute('href') || '');
    if (m) return m[1];
  }
  return '';
}"""
JS_LOOK = r"""() => {
  const two = h => h.split('.').slice(-2).join('.'), mine = two(location.hostname);
  const asked = performance.getEntriesByType('resource')
    .filter(e => e.initiatorType === 'xmlhttprequest' || e.initiatorType === 'fetch');
  const own = asked.filter(e => { try { return two(new URL(e.name).hostname) === mine; } catch (x) { return false; } });
  const inside = [];
  for (const s of document.querySelectorAll('script')) {
    const t = s.textContent || '', ty = (s.type || '').toLowerCase();
    let kind = '';
    if (s.id === '__NEXT_DATA__') kind = 'next-data';
    else if (ty.includes('ld+json')) kind = 'ld-json';
    else if (ty.includes('json')) kind = 'json';
    else if (/__NUXT__/.test(t)) kind = 'nuxt';
    else if (/__next_f/.test(t)) kind = 'next-flight';
    else if (/window\.__[A-Za-z0-9_]+__\s*=/.test(t)) kind = 'state';
    if (kind) inside.push([kind, t.length]);
  }
  return {page: document.documentElement.outerHTML.length, asked: asked.length,
          own: own.map(e => e.decodedBodySize || 0), inside: inside,
          spec: document.querySelectorAll('a[href*="/spec/"]').length};
}"""
SHARE_FIRST = env_bool("SHARE_FIRST", False)  # a read is handed to the share repo's queue the moment it is in
KEEP_FULL = env_bool("KEEP_FULL", False)  # a page drops a piece of its read again: the fuller read is the one saved
PICTURE_STANDIN = env_bool("PICTURE_STANDIN", False)  # a skipped picture gets a one-dot picture, not an error
ONE_DOT = "R0lGODlhAQABAIAAAAAAAP///yH5BAEAAAAALAAAAAABAAEAAAIBRAA7"  # (a 1 x 1 see-through GIF)
UNFINISHED_RELOAD_SECONDS = env_num("UNFINISHED_RELOAD_SECONDS", 0.0)  # still unfinished then: load the page again
UNFINISHED_GIVE_UP = max(1, int(env_num("UNFINISHED_GIVE_UP", 12)))  # this many reads in a row kept the piece: it stays
RENEW_PASS = env_bool("RENEW_PASS", False)
RENEW_MINUTES = env_num("RENEW_MINUTES", 150.0)
RENEW_GAP_SECONDS = env_num("RENEW_GAP_SECONDS", 150.0)  # never more often than this, per browser and site
RENEW_FIRST_MINUTES = env_num("RENEW_FIRST_MINUTES", 10.0)
RENEW_STEP_SECONDS = env_num("RENEW_STEP_SECONDS", 150.0)
WARM_FILE = env("WARM_FILE", "")  # a few links to warm up with, kept scrambled next to the progress file (needs LINK_KEY)
# Checking the list: LIST_TIP is a quick command that prints the list's latest version, and REFRESH_LINKS then only runs
# when that changed. For WATCH_HOT_MINUTES after a change the check runs every WATCH_HOT_EVERY seconds.
LIST_TIP = env("LIST_TIP", "")
LIST_TIME = env("LIST_TIME", "")  # a command that prints when the list's latest version was saved (Unix time)
WATCH_HOT_EVERY = env_num("WATCH_HOT_EVERY", WATCH_EVERY)
WATCH_HOT_MINUTES = env_num("WATCH_HOT_MINUTES", 15.0)
# Several machines on the scan list. SPLIT=row gives the list out in blocks of BLOCK rows (the first block to machine 1,
# the next to machine 2...), so a table of scans goes to as few machines as it needs, each with a browser free for every
# link. PORTS_SPLIT gives each machine its own share of PROXY_PORTS. STATUS_PER_PART: each machine keeps its own
# progress file (the plain name for machine 1; name-2, name-3... for the others) and saves it to this repo itself.
SPLIT = env("SPLIT", "hash")
BLOCK = max(1, env_num("BLOCK", BROWSERS))
PORTS_SPLIT = env_bool("PORTS_SPLIT", False)
STATUS_PER_PART = env_bool("STATUS_PER_PART", False)
STATUS_PUSH_SECONDS = env_num("STATUS_PUSH_SECONDS", 60.0)
PART_CHECK = env("PART_CHECK", "")  # a command that lists the machines of this run that have stopped
PART_CHECK_SECONDS = env_num("PART_CHECK_SECONDS", 75.0)
RUN_STARTED = env_num("RUN_STARTED", 0.0)  # when the whole run started (Unix time): the same on every machine
# The stopwatch: one row of times per link in TIMING_FILE (kept next to the progress file; numbers only).
TIMING_FILE = env("TIMING_FILE", "")
# DRILL: a speed test. The newest DRILL links in the list are read again, all given out at the same moment (DRILL_AT, or
# DRILL_WAIT_SECONDS after the run started), and the stopwatch's result is posted. Progress isn't touched.
DRILL = max(0, env_num("DRILL", 0))
DRILL_ROWS = {int(x) for x in re.findall(r"[0-9]+", os.environ.get("DRILL_ROWS", ""))}  # these rows, not the newest
DRILL_AT = env_num("DRILL_AT", 0.0)
DRILL_WAIT_SECONDS = env_num("DRILL_WAIT_SECONDS", 240.0)
DRILL_MAX_SECONDS = env_num("DRILL_MAX_SECONDS", 180.0)
DRILL_HOLD_SECONDS = env_num("DRILL_HOLD_SECONDS", 240.0)  # a machine not up at that moment may hold its links this long
SHARE_PARALLEL = env_bool("SHARE_PARALLEL", False)  # the copy to share is saved at the same moment as the inbox's
# TREE_SAVE: both repos hold a few hundred thousand reads, and the usual save goes through the whole list of them
# (30 MB, read and written twice a save). With TREE_SAVE only the one folder's own list and the top one are built
# again - a few hundredths of a second however big the rest is. If that can't be done, the usual way is used.
TREE_SAVE = env_bool("TREE_SAVE", False)
HOP_FAST = env_bool("HOP_FAST", False)  # a blocked link goes straight to another browser (never waits for an address)
REAL_CHROME = env_bool("REAL_CHROME", False)  # (for testing: the installed Chrome instead of the bundled browser)
if DRILL:  # (a speed test doesn't watch the list, so nothing can look "cleared" to it)
    RESTART_ON_CLEAR, WARM_START = False, False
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
                       "Check Decodo's dashboard, the DECODO_PASSWORD secret and PROXY_USER in 12.yml.")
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
# NO_READ_FAILS=false (the scan run): pages with nothing to read - a misread or made-up barcode - aren't counted.
FAILED = ("blocked", "error", "no read") if env_bool("NO_READ_FAILS", True) else ("blocked", "error")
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
# What keeps a failing page from being tried over and over, and a browser from waiting without end (each is off at 0):
TROUBLE_PER_MINUTE = env_num("TROUBLE_PER_MINUTE", 0)  # this many pages failing to open on this machine within a minute:
TROUBLE_PAUSE_SECONDS = env_num("TROUBLE_PAUSE_SECONDS", 30.0)  # ...every browser here waits this long before the next
WARM_OFF_MINUTES = env_num("WARM_OFF_MINUTES", 15.0)  # ...and no warm-up pages for this long
WARM_FAILS_OFF = max(1, env_num("WARM_FAILS_OFF", 3))  # this many warm-up pages failing within 5 minutes: the same
WARM_AT_ONCE = max(1, env_num("WARM_AT_ONCE", 3))  # warm-up pages open at the same moment on this machine
WARM_GAP_SECONDS = env_num("WARM_GAP_SECONDS", 0.0)  # at least this long between two warm-up pages' starts
WARM_RETRY_MINUTES = env_num("WARM_RETRY_MINUTES", 10.0)  # a browser whose warm-up failed warms up again after this
WARM_MAX_SECONDS = env_num("WARM_MAX_SECONDS", 60.0)  # a warm-up page is given up after this long
LOOKUP_MAX_SECONDS = env_num("LOOKUP_MAX_SECONDS", 0.0)  # a link with no result after this long goes to another browser
STORAGE_MAX_SECONDS = env_num("STORAGE_MAX_SECONDS", 0.0)  # longest wait for the extension's storage to answer
PAGE_RETRY_SECONDS = env_num("PAGE_RETRY_SECONDS", SECOND_LOOK_AFTER)  # a page that didn't load is tried again after this
START_GAP_SECONDS = env_num("START_GAP_SECONDS", 0.0)  # at least this long between two pages' starts on this machine
PAGE_TIMEOUT_SECONDS = env_num("PAGE_TIMEOUT_SECONDS", 60.0)  # longest wait for a page to open
PAGE_TRIES = max(1, env_num("PAGE_TRIES", 2))  # how often the browser tool itself tries a page that doesn't open
PAGE_ERROR_TRIES = max(1, env_num("PAGE_ERROR_TRIES", 2))  # how often a link whose page doesn't load is tried in all
LATER_TRIES = env_num("LATER_TRIES", 0)  # a link that ended blocked or in an error is tried again this many times
LATER_SECONDS = env_num("LATER_SECONDS", 45.0)  # ...after this long (twice as long each time), while the run is open
PROXY_REST_SECONDS = env_num("PROXY_REST_SECONDS", 1800.0)  # an address the proxy didn't let through rests this long
END_GRACE_SECONDS = env_num("END_GRACE_SECONDS", 0.0)  # browsers still busy this long after nothing is left are stopped
RESPONSE_MAX_SECONDS = env_num("RESPONSE_MAX_SECONDS", 0.0)  # once the read is in (or given up), the browser tool has
#                                                              this long to hand the page back (half a second with a read)
CHECK_MAX_SECONDS = env_num("CHECK_MAX_SECONDS", 0.0)  # longest the passing of Cloudflare's check may take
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
STATUS_DIR = os.path.dirname(os.path.abspath(STATUS_FILE))


def part_file(k):
    """STATUS_PER_PART: machine k's progress file - the plain name for machine 1, name-k for the others."""
    if k <= 1:
        return STATUS_FILE
    base, ext = os.path.splitext(STATUS_FILE)
    return f"{base}-{k}{ext}"


# STATUS_PER_PART: MY_NAME is this machine's progress file in the repo; while the run works, its own copy is kept in
# MY_STATUS (outside the checkout, which is brought up to date - and so overwritten - at every start).
MY_NAME = os.path.basename(part_file(PART))
MY_STATUS = os.path.join(WORK, f"progress-{PART}.csv") if STATUS_PER_PART else STATUS_FILE
if DRILL:
    MY_STATUS = os.path.join(WORK, "drill-progress.csv")  # (a speed test keeps its notes to itself)
CF_FRAME = re.compile(r"^https?://challenges\.cloudflare\.com/cdn-cgi/challenge-platform/.*")

CHALLENGE_TITLES = ("just a moment", "verify you are human", "attention required", "checking your browser")
BLOCK_KINDS = {"challenge", "firewall", "fingerprint", "ip_ban", "rate_limit"}
BLOCK_NAMES = {"challenge", "firewall", "fingerprint", "ip ban", "rate limit"}  # (as they're written in the progress)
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
SECRETS = [s for s in (PASSWORD, KEY, LINK_KEY, SHARE_KEY) if len(s) >= 6]  # (links with a password in them are hidden whole anyway)
URL_RE = re.compile(r"""\b(?:https?|wss?|file)://[^\s"'<>)]+""", re.I)
HOSTS_RE = None  # the hostnames in the links file, hidden from all output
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
            f"{'links.csv' if pick.lower() == 'links.csv' else 'the first one by name'}. Set LINKS_FILE in 12.yml to choose.")
    return os.path.join(REPO, pick)


HIDDEN_HOSTS = set()


def hide_hosts(links):
    global HOSTS_RE
    before = len(HIDDEN_HOSTS)
    for _, link in links:
        h = (urlparse(link).hostname or "").lower()
        if h:
            HIDDEN_HOSTS.update({h, h[4:] if h.startswith("www.") else h})
    if HIDDEN_HOSTS and (len(HIDDEN_HOSTS) != before or HOSTS_RE is None):
        parts = sorted((re.escape(h) for h in HIDDEN_HOSTS), key=len, reverse=True)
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
            raise Stop("LINK_COLUMN in 12.yml names a column heading that isn't in the links file.")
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
    path = path or MY_STATUS
    status = {}
    if os.path.exists(path):
        with open(path, newline="", encoding="utf-8-sig", errors="replace") as f:
            for r in csv.DictReader(f):
                if r.get("link"):
                    status[r["link"]] = {"row": to_int(r.get("row")), "link": r["link"], "status": r.get("status") or "",
                                         "tries": to_int(r.get("tries")), "time": r.get("time") or "", "run": r.get("run") or ""}
    return status


def status_text(status):
    out = io.StringIO()
    w = csv.DictWriter(out, STATUS_COLS, lineterminator="\r\n")
    w.writeheader()
    for r in sorted(status.values(), key=lambda r: (r["row"], r["link"])):
        if r["link"] in LANE_KEYS:
            continue  # (not in the list yet: a record of it would look like a cleared list to the next run)
        w.writerow({k: r.get(k, "") for k in STATUS_COLS})
    return out.getvalue()


def records_in(text):
    """The progress records in a progress file's text."""
    status = {}
    for r in csv.DictReader(io.StringIO(text)):
        if r.get("link"):
            status[r["link"]] = {"row": to_int(r.get("row")), "link": r["link"], "status": r.get("status") or "",
                                 "tries": to_int(r.get("tries")), "time": r.get("time") or "", "run": r.get("run") or ""}
    return status


def save_status(status, path=None):
    path = path or MY_STATUS
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(path + ".tmp", "w", newline="", encoding="utf-8") as f:
        f.write(status_text(status))
    os.replace(path + ".tmp", path)


def status_rank(r):
    """Which of two records of the same link counts: a finished one, then the one with more tries, then the newer."""
    return r.get("status") in ("saved", "not found"), to_int(r.get("tries")), r.get("time") or ""


def merge_status(into, records):
    for k, r in records.items():
        if k not in into or status_rank(r) > status_rank(into[k]):
            into[k] = r
    return into


DEAD = set()  # SPLIT=row: machines of this run that have stopped; their share is divided among the others


def owner_of(link, row=0):
    """PARTS: the machine (1..PARTS) whose share this link is in."""
    if PARTS <= 1:
        return 1
    if SPLIT == "row":  # blocks of BLOCK rows, machine after machine (row 2 is the list's first link)
        n = max(0, row - 2)
        k = (n // BLOCK) % PARTS + 1
        if k in DEAD:
            alive = [p for p in range(1, PARTS + 1) if p not in DEAD] or [PART]
            k = alive[n % len(alive)]
        return k
    return int(hashlib.sha256(link.encode("utf-8")).hexdigest()[:8], 16) % PARTS + 1


def in_my_part(link, row=0):
    """PARTS: True if this link is in this machine's share of the list."""
    return PARTS <= 1 or owner_of(link, row) == PART


def drill_share(links):
    """DRILL: this machine's share of the speed test - [(row, link)] among the newest DRILL links of the list, given
    out in blocks like a table of new scans would be."""
    picked = ([(r, u) for r, u in links if r in DRILL_ROWS] if DRILL_ROWS else links[-DRILL:]) if DRILL else []
    return [(r, u) for i, (r, u) in enumerate(picked) if PARTS <= 1 or (i // BLOCK) % PARTS == PART - 1]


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
    isn't on the row it was on (within a show the list only grows at the bottom, so a link never moves)."""
    where = {}
    for row, link in links:
        k = key_of(link)
        where[k] = max(where.get(k, 0), row)
    return any((k not in where and k not in LANE_KEYS) or (k in where and (r.get("row") or 0) != where[k])
               for k, r in status.items())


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
    if DRILL:  # a speed test: nothing is planned from the progress, and none is kept
        if not quiet:
            mine = drill_share(links)
            say((f"Speed test: {len(DRILL_ROWS)} chosen row{'s' if len(DRILL_ROWS) != 1 else ''}" if DRILL_ROWS else
                 f"Speed test: the newest {min(DRILL, len(links)):,}") + f" of the {len(links):,} links in the list are read again"
                + (f"; {len(mine)} of them on this machine (part {PART} of {PARTS})." if PARTS > 1 else "."))
        return [], links, {}
    if STATUS_PER_PART:  # every machine's own file; one from an earlier show is left out whole
        status, stale = {}, 0
        for k in range(1, PARTS + 1):
            records = load_status(part_file(k))
            if RESTART_ON_CLEAR and records and list_restarted(links, records):
                stale += 1
                continue
            merge_status(status, records)
        if stale and not quiet:
            say("The list was cleared and started over since the last run (a new show), so every link in it is opened "
                "fresh.")
    else:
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
    mine = [(r, u) for r, u in links if in_my_part(u, r)]
    todo = [(r, u) for r, u in mine if not is_done(status.get(key_of(u)))]
    if NEWEST_FIRST:
        todo.reverse()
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
                       "repo. Upload the extension's folder, or set EXTENSION_FOLDER in 12.yml to its name.")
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


def file_for(rec, ms, extra=None):
    """(file name, bytes) for one read, exactly as the extension names and writes it. None if incomplete.
    ATTACH: extra keys from the page itself follow the extension's own; a key the extension wrote is never replaced."""
    rec = {k: v for k, v in rec.items() if k != "file"}
    for k, v in (extra or {}).items():
        rec.setdefault(k, v)
    grader = re.sub(r"[^a-z0-9-]", "", str(rec.get("grader") or "").lower())
    cert = str(rec.get("cert") or "")
    if not grader or not re.fullmatch(r"\d{4,14}", cert) or not rec.get("read_at"):
        return None
    return f"{grader}_{cert}_{ms}.json", json.dumps(rec, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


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


# ---------- TREE_SAVE: a save that doesn't go through the whole list of files ----------
SAVE_TOOK = {"inbox": [], "inbox send": [], "share": [], "share send": []}  # seconds per save, for the run's last lines
SAVE_AGAIN = {"inbox": 0, "share": 0}  # sends turned down because someone else had saved in between
OTHERS = {}  # repo -> when someone else was last seen saving there
OTHERS_SECONDS = env_num("OTHERS_SECONDS", 120.0)


def others_write(name):
    """True while someone else saves to that repo too: then the latest entry is fetched before a save is sent
    (a short look) instead of finding out by having the save turned down (a whole send lost)."""
    return PARTS > 1 or time.time() - OTHERS.get(name, 0) < OTHERS_SECONDS


def others_seen(name):
    OTHERS[name] = time.time()
    SAVE_AGAIN[name] += 1
TREE_LOCK = threading.Lock()


def git_out(args, cwd, stdin=None, extra=None, timeout=120):
    """git for the small steps below: (it worked, what it printed). Error text is kept apart, so a listing comes back
    clean."""
    feed = {"input": stdin} if stdin is not None else {"stdin": subprocess.DEVNULL}
    r = subprocess.run(["git"] + args, cwd=cwd, capture_output=True, text=True, timeout=timeout,
                       env=dict(os.environ, GIT_TERMINAL_PROMPT="0", **(extra or {})), start_new_session=True, **feed)
    return r.returncode == 0, (r.stdout or "") if r.returncode == 0 else mask(r.stderr or r.stdout or "")


def one_folder(folder):
    """True if `folder` is a single folder at the top of its repo (what TREE_SAVE can do)."""
    return TREE_SAVE and bool(folder) and "/" not in folder and folder not in (".", "..")


def store_blobs(cwd, files):
    """Stores the contents of the files [(name, bytes)] in the copy at cwd. Returns [(its id there, name)]."""
    os.makedirs(WORK, exist_ok=True)
    stage = tempfile.mkdtemp(dir=WORK, prefix="blobs-")
    try:
        paths = []
        for i, (_, data) in enumerate(files):
            paths.append(os.path.join(stage, str(i)))
            with open(paths[-1], "wb") as f:
                f.write(data)
        ok, out = git_out(["hash-object", "-w", "--stdin-paths"], cwd, stdin="\n".join(paths) + "\n")
    finally:
        shutil.rmtree(stage, ignore_errors=True)
    ids = out.split()
    if not ok or len(ids) != len(files) or not all(re.fullmatch(r"[0-9a-f]{40,64}", i) for i in ids):
        raise RuntimeError(out.strip()[:150] or "couldn't store the files")
    return [(i, name) for i, (name, _) in zip(ids, files)]


def tree_list(cwd, tree):
    """{name: what it is} for the folder listing `tree`."""
    ok, out = git_out(["ls-tree", "-z", tree], cwd)
    if not ok:
        raise RuntimeError(out.strip()[:150] or "couldn't list a folder")
    found = {}
    for line in out.split("\0"):
        if line:
            what, _, name = line.partition("\t")
            found[name] = what
    return found


def tree_make(cwd, listing):
    """The id of the folder listing {name: what it is}."""
    ok, out = git_out(["mktree", "-z", "--missing"], cwd, stdin="".join(f"{w}\t{n}\0" for n, w in listing.items()))
    if not ok or not re.fullmatch(r"[0-9a-f]{40,64}", out.strip()):
        raise RuntimeError(out.strip()[:150] or "couldn't build a folder's list")
    return out.strip()


def tree_with(cwd, base, folder, blobs, memo):
    """The files of the entry `base` ('' = nothing there yet) with `blobs` [(id, name)] put into `folder`. Only that
    folder's list and the top one are built again. Returns (the new tree, base's tree). memo remembers the tree of
    the last entry saved from here (see tree_kept), so a save on top of it lists nothing again."""
    if base and memo.get("base") == base:
        old, top, sub = memo["tree"], dict(memo["top"]), dict(memo["sub"])
    else:
        old, top, sub = "", {}, {}
        if base:
            ok, out = git_out(["rev-parse", base + "^{tree}"], cwd)
            if not ok:
                raise RuntimeError(out.strip()[:150] or "couldn't read the latest entry")
            old = out.strip()
            top = tree_list(cwd, old)
            if folder in top:
                if not top[folder].startswith("040000 tree "):
                    raise RuntimeError(f"{folder} isn't a folder in that repo")
                sub = tree_list(cwd, top[folder].split()[2])
    for i, name in blobs:
        sub[name] = f"100644 blob {i}"
    top[folder] = f"040000 tree {tree_make(cwd, sub)}"
    new = tree_make(cwd, top)
    memo["next"] = (new, top, sub)
    return new, old


def tree_kept(memo, entry):
    """`entry` was saved with the tree tree_with() built last: the next save on top of it lists nothing again."""
    new, top, sub = memo.pop("next")
    memo.update(base=entry, tree=new, top=top, sub=sub)


INBOX_LIGHT = os.path.join(WORK, "inbox-light")
INBOX_MEMO = {}


def inbox_light_open():
    """TREE_SAVE: the copy of the inbox kept for this way of saving (its structure only, none of the reads).
    Returns (the inbox's branch, its latest entry)."""
    folder = INBOX_LIGHT
    if not os.path.isdir(os.path.join(folder, ".git")):
        shutil.rmtree(folder, ignore_errors=True)
        os.makedirs(WORK, exist_ok=True)
        rc, out = git(["clone", "-q", "--depth", "1", "--filter=blob:none", "--no-checkout", inbox_url(), folder])
        if rc != 0:
            shutil.rmtree(folder, ignore_errors=True)
            if any(w in out.lower() for w in AUTH_WORDS):
                raise Stop(f"GitHub turned down {KEY_WHERE}: it's wrong, expired, or can't write to {INBOX_REPO}.")
            raise RuntimeError(out.strip()[:150] or "couldn't get a copy of the inbox")
    ok, out = git_out(["rev-parse", "--abbrev-ref", "origin/HEAD"], folder)
    branch = out.strip().split("/", 1)[1] if ok and "/" in out.strip() else "main"
    ok, out = git_out(["rev-parse", "-q", "--verify", f"refs/remotes/origin/{branch}^{{commit}}"], folder)
    if not ok or not out.strip():
        raise RuntimeError("the inbox copy has no latest entry")
    return branch, out.strip()


def inbox_light_fetch(branch):
    return git(["fetch", "-q", "--depth", "1", "origin", f"+refs/heads/{branch}:refs/remotes/origin/{branch}"],
               cwd=INBOX_LIGHT, timeout=120)[0] == 0


def push_reads_light(files):
    """TREE_SAVE: saves the files [(name, bytes)] to the inbox repo as one new entry on top of its latest one.
    Returns how many were saved: 0 = others kept saving in between (the reads wait for the next save), None = this
    way doesn't work here (the usual way is used)."""
    if not one_folder(INBOX_FOLDER):
        return None
    try:
        with TREE_LOCK:
            branch, base = inbox_light_open()
            blobs = store_blobs(INBOX_LIGHT, files)
            message = f"{len(files)} read{'s' if len(files) != 1 else ''} from the link opener"
            if others_write("inbox") and inbox_light_fetch(branch):
                branch, base = inbox_light_open()
            for attempt in range(8):
                tree, old = tree_with(INBOX_LIGHT, base, INBOX_FOLDER, blobs, INBOX_MEMO)
                if tree == old:
                    return len(files)  # all there already
                ok, out = git_out(["commit-tree", tree, "-p", base, "-m", message], INBOX_LIGHT, stdin="", extra=SCRAP_WHO)
                if not ok:
                    raise RuntimeError(out.strip()[:150] or "couldn't make the entry")
                new, sent = out.strip(), time.time()
                rc, out = git(["push", "-q", "origin", f"{new}:refs/heads/{branch}"], cwd=INBOX_LIGHT)
                if rc == 0:
                    git_out(["update-ref", f"refs/remotes/origin/{branch}", new], INBOX_LIGHT)
                    tree_kept(INBOX_MEMO, new)
                    SAVE_TOOK["inbox send"].append(time.time() - sent)
                    return len(files)
                if any(w in out.lower() for w in AUTH_WORDS):
                    raise Stop(f"GitHub turned down {KEY_WHERE}: it's wrong, expired, or can't write to {INBOX_REPO}.")
                # someone else saved in between: take their latest and build on that
                others_seen("inbox")
                if not inbox_light_fetch(branch):
                    raise RuntimeError("couldn't catch up with the others' saves")
                branch, base = inbox_light_open()
                time.sleep(random.uniform(0.05, 0.4) * (1 + attempt / 2))
            return 0
    except Stop:
        raise
    except Exception as e:
        say(f"The lighter save didn't work ({short(e)}); saving the usual way.")
    INBOX_MEMO.clear()
    shutil.rmtree(INBOX_LIGHT, ignore_errors=True)  # start a fresh copy next time
    return None


INBOX_COPY = os.path.join(WORK, "inbox-copy")


def inbox_open():
    """FAST_SAVE: the copy of the inbox that stays open for the whole run (its structure only, none of the reads in
    it). False if it can't be made this way."""
    folder = INBOX_COPY
    if os.path.isdir(os.path.join(folder, ".git")):
        return True
    shutil.rmtree(folder, ignore_errors=True)
    os.makedirs(WORK, exist_ok=True)
    rc, out = git(["clone", "-q", "--depth", "1", "--filter=blob:none", "--sparse", inbox_url(), folder])
    if rc != 0:
        if any(w in out.lower() for w in AUTH_WORDS):
            raise Stop(f"GitHub turned down {KEY_WHERE}: it's wrong, expired, or can't write to {INBOX_REPO}.")
        return False
    git(["sparse-checkout", "set", "--no-cone", f"/{INBOX_FOLDER}/.link-opener"], cwd=folder)  # check out nothing
    git(["config", "user.name", "github-actions[bot]"], cwd=folder)
    git(["config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com"], cwd=folder)
    return True


def inbox_freshen():
    """Brings the kept inbox copy up to date with what others saved, so the next save goes through at the first try.
    (Called when new links come in - a few seconds before their reads - never during a save.)"""
    if one_folder(INBOX_FOLDER):
        try:
            with TREE_LOCK:
                fresh = not os.path.isdir(os.path.join(INBOX_LIGHT, ".git"))
                branch, _ = inbox_light_open()
                if not fresh:
                    inbox_light_fetch(branch)
            return
        except Stop:
            raise
        except Exception:
            pass  # (the usual copy is made ready instead)
    try:
        fresh = not os.path.isdir(os.path.join(INBOX_COPY, ".git"))
        if inbox_open() and not fresh:
            if git(["fetch", "-q", "--depth", "1", "origin", "HEAD"], cwd=INBOX_COPY, timeout=120)[0] == 0:
                git(["reset", "-q", "FETCH_HEAD"], cwd=INBOX_COPY, timeout=120)
    except Exception:
        pass  # (the save itself catches up if it has to)


def push_reads_fast(files):
    """FAST_SAVE: saves the files through one copy of the inbox that stays open for the whole run. Only the repo's
    structure is downloaded, never the reads already in it; when someone else saved in between, the copy catches up
    and the save goes again. Returns how many were saved: 0 = others kept saving in between (the reads wait for the
    next save), None = this way doesn't work here (use the usual way)."""
    folder, names = INBOX_COPY, [f"{INBOX_FOLDER}/{n}" for n, _ in files]
    try:
        if not inbox_open():
            return None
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
            time.sleep((random.uniform(0.05, 0.4) if SHARE_PARALLEL else random.uniform(1, 3)) * (1 + attempt / 2))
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


SHARE_MEMO = {}


def share_catch_up():
    """Takes the share repo's latest entry from GitHub."""
    rc, out = share_git(["fetch", "-q", "--depth", "1", "origin", f"+{SHARE_REF}:{SHARE_TIP}"])
    if rc != 0 and "couldn't find remote ref" in out.lower():
        share_git(["update-ref", "-d", SHARE_TIP])  # emptied: start it again


def share_entry(base, entries, blobs=None):
    """One new entry: base's files plus `entries` (index lines), with nothing before it. None if nothing changes.
    With TREE_SAVE (and blobs, the same files as [(id, name)]) only SHARE_FOLDER's list is built again."""
    if blobs is not None and one_folder(SHARE_FOLDER):
        tree, old = tree_with(SHARE_COPY, base, SHARE_FOLDER, blobs, SHARE_MEMO)
        if tree == old:
            return None
        rc, out = share_git(["commit-tree", tree], stdin="", extra=SHARE_WHO)  # (no message)
        if rc != 0:
            raise RuntimeError(out.strip()[:150])
        return out.strip()
    SHARE_MEMO.clear()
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


def share_save(files):
    """Adds the files [(name, bytes)] to SHARE_FOLDER in SHARE_REPO, as one entry in place of the old one."""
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
        entries = "".join(f"100644 {b}\t{SHARE_FOLDER}/{name}\n" for b, (name, _) in zip(blobs, files))
        light = [(b, name) for b, (name, _) in zip(blobs, files)] if one_folder(SHARE_FOLDER) else None
        for attempt in range(8):
            if attempt == 0 and others_write("share"):
                share_catch_up()
            base = share_open()
            try:
                new = share_entry(base, entries, light)
            except ShareRefused:
                raise
            except Exception:
                if light is None:
                    raise
                light = None  # (the lighter way didn't work here: the usual way, from now on in this save)
                new = share_entry(base, entries)
            if new is None:  # all there already
                return
            sent = time.time()
            rc, out = share_git(["push", "-q", f"--force-with-lease={SHARE_REF}:{base}", "origin", f"{new}:{SHARE_REF}"])
            if rc == 0:
                share_git(["update-ref", SHARE_TIP, new])
                if light is not None and "next" in SHARE_MEMO:
                    tree_kept(SHARE_MEMO, new)
                SAVE_TOOK["share send"].append(time.time() - sent)
                return
            # it changed on GitHub since (or this copy is behind): take the latest and build on that
            others_seen("share")
            share_catch_up()
            time.sleep((random.uniform(0.05, 0.4) if SHARE_PARALLEL else random.uniform(0.5, 2)) + attempt / 2)
        raise RuntimeError(out.strip()[:150] or "the save didn't go through")


def share_freshen():
    """Brings the kept copy of SHARE_REPO up to date, so the next save builds on the latest entry at the first try."""
    with SHARE_LOCK:
        share_open()
        share_git(["fetch", "-q", "--depth", "1", "origin", f"+{SHARE_REF}:{SHARE_TIP}"])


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
        self.clock = None  # the stopwatch, told when a copy is saved

    def start(self):
        if SHARE_REPO and not self.on:
            say(f"{SHARE_KEY_WHERE[0].upper() + SHARE_KEY_WHERE[1:]} isn't set yet, so reads only go to the inbox repo.")
        # (with STATUS_PER_PART one machine catches up on earlier reads, not all of them; a speed test doesn't at all)
        if self.on and not DRILL and (PART == 1 or not STATUS_PER_PART):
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
                    began = time.time()
                    await asyncio.to_thread(share_save, batch)
                    SAVE_TOOK["share"].append(time.time() - began)
                    self.copied += len(batch)
                    fails = 0
                    if self.clock is not None:
                        self.clock.saved([n for n, _ in batch], "share")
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
        self.stamps = {}  # (key, when it was read) -> the time in its file's name, kept if a save has to go again
        self.clock = None  # the stopwatch
        self.fresh = None  # the task bringing the kept copies up to date

    def freshen(self):
        """FAST_SAVE: brings the kept copies of the inbox and the share repo up to date in the background. Called when
        new links come in, so that by the time their reads are there, each save goes through at the first try."""
        if not (FAST_SAVE and SHARE_PARALLEL) or (self.fresh is not None and not self.fresh.done()):
            return

        async def both():
            async def inbox():
                async with self.lock:  # (never while a save is using the copy)
                    await asyncio.to_thread(inbox_freshen)

            jobs = [inbox()] + ([asyncio.to_thread(share_freshen)] if self.share.on else [])
            await asyncio.gather(*jobs, return_exceptions=True)

        self.fresh = asyncio.ensure_future(both())

    def add(self, reads, link):
        for key, rec in reads.items():
            old = self.pending.get(key)
            if old is None or str(rec.get("read_at", "")) >= str(old.get("read_at", "")):
                self.pending[key] = rec
                if SHARE_FIRST and SHARE_PARALLEL and self.share.on and rec != old:
                    self.share_now(key, rec, link)
            self.links.setdefault(key, set()).add(link)

    def share_now(self, key, rec, link):
        """SHARE_FIRST: the read goes to the share repo's queue right away, under the file name the inbox save will
        use as well, so it doesn't wait behind an inbox save that is under way."""
        k = (key, str(rec.get("read_at", "")))
        stamp = max(int(time.time() * 1000), self.stamps.get(k, 0) + 1)  # (a newer version: a newer name)
        self.stamps[k] = stamp
        f = file_for(rec, stamp, EXTRAS.get(key))
        if f:
            if self.clock is not None:
                self.clock.named(f[0], set(self.links.get(key, ())) | {link})
            if LANE["state"] == "on" and lane_set():
                lane_queue(*f)  # (first of all, and never waited for)
            self.share.add([f])

    async def flush(self, force=False):
        async with self.lock:
            want = min(FIRST_BATCH, BATCH) if self.saves == 0 else BATCH
            if not self.pending or (not force and len(self.pending) < want):
                return
            batch, links = dict(self.pending), {k: set(v) for k, v in self.links.items()}
            ms = int(time.time() * 1000)
            files = []
            for i, (key, rec) in enumerate(batch.items()):
                stamp = self.stamps.setdefault((key, str(rec.get("read_at", ""))), ms + i)
                f = file_for(rec, stamp, EXTRAS.get(key))
                if f:
                    files.append(f)
                    if self.clock is not None:
                        self.clock.named(f[0], links.get(key, ()))
            if SHARE_PARALLEL and not SHARE_FIRST:
                self.share.add(files)  # (the same moment as the inbox; a file that's there already is left as it is)
            try:
                began, n = time.time(), None
                if FAST_SAVE and files:
                    n = await asyncio.to_thread(push_reads_light, files)
                    if n is None:
                        n = await asyncio.to_thread(push_reads_fast, files)
                if n is None:
                    n = await asyncio.to_thread(push_reads, files)
                if n:
                    SAVE_TOOK["inbox"].append(time.time() - began)
            except Stop:
                raise
            except Exception as e:
                say(f"Saving to the inbox repo failed ({short(e)}).")
                n = 0
            if not n:
                say(f"Couldn't save {len(batch)} reads to the inbox repo; trying again with the next batch.")
                return
            for key in batch:
                if self.pending.get(key) is batch[key]:
                    self.pending.pop(key, None)
                    for link in links.get(key, ()):
                        r = self.status.get(key_of(link))
                        if r and r["status"] == "read":
                            r.update(status="saved", tries=r["tries"] + 1)
                    self.links.pop(key, None)
            self.saved += n
            self.saves += 1
            if not SHARE_PARALLEL:
                self.share.add(files)
            if self.clock is not None:
                self.clock.saved([name for name, _ in files], "inbox")
            for key, rec in batch.items():
                self.stamps.pop((key, str(rec.get("read_at", ""))), None)
            save_status(self.status)
            say(f"Saved {n} read{'s' if n != 1 else ''} to the inbox repo ({self.saved} this run).")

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


# ---------- small files kept in this repo (each machine's progress, the stopwatch's rows) ----------
SCRAP_LOCK = threading.Lock()
SCRAP_WHO = {"GIT_AUTHOR_NAME": "github-actions[bot]", "GIT_COMMITTER_NAME": "github-actions[bot]",
             "GIT_AUTHOR_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
             "GIT_COMMITTER_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com"}


def git_raw(args, cwd=None, timeout=120):
    """Like git(), for reading one of this repo's own small files: its text comes back as it is."""
    r = subprocess.run(["git"] + args, cwd=cwd, capture_output=True, text=True, timeout=timeout,
                       env=dict(os.environ, GIT_TERMINAL_PROMPT="0"), stdin=subprocess.DEVNULL, start_new_session=True)
    return r.returncode, r.stdout or ""


def scrap_branch():
    return os.environ.get("GITHUB_REF_NAME") or "main"


def scrap_read(name):
    """The text of one of this repo's files as it is on GitHub right now ('' if it isn't there)."""
    folder = STATUS_DIR
    if git(["rev-parse", "--git-dir"], cwd=folder)[0] != 0:
        return ""
    with SCRAP_LOCK:
        if git(["fetch", "-q", "--depth", "1", "origin", f"refs/heads/{scrap_branch()}"], cwd=folder, timeout=120)[0] != 0:
            return ""
        rc, text = git_raw(["cat-file", "blob", f"FETCH_HEAD:{name}"], cwd=folder)
    return text if rc == 0 else ""


def scrap_put(files, message):
    """Saves small files to this repo on GitHub without touching the checked-out copy. files: {name: its text, or a
    function that gets the file's text as it is now and returns the new text}. True if saved (or nothing changed)."""
    folder = STATUS_DIR
    if not files or git(["rev-parse", "--git-dir"], cwd=folder)[0] != 0:
        return False
    os.makedirs(WORK, exist_ok=True)
    index = {"GIT_INDEX_FILE": os.path.join(WORK, "put-index")}
    out = ""
    with SCRAP_LOCK:
        for attempt in range(8):
            rc, out = git(["fetch", "-q", "--depth", "1", "origin", f"refs/heads/{scrap_branch()}"], cwd=folder, timeout=120)
            if rc != 0:
                break
            base = git(["rev-parse", "FETCH_HEAD"], cwd=folder)[1].strip()
            try:
                os.remove(index["GIT_INDEX_FILE"])
            except FileNotFoundError:
                pass
            rc, out = git(["read-tree", base], cwd=folder, extra=index)
            for name, text in files.items():
                if rc != 0:
                    break
                if callable(text):
                    rc0, old = git_raw(["cat-file", "blob", f"{base}:{name}"], cwd=folder)
                    text = text(old if rc0 == 0 else "")
                rc, out = git(["hash-object", "-w", "--stdin"], cwd=folder, stdin=text)
                if rc == 0:
                    rc, out = git(["update-index", "--add", "--cacheinfo", f"100644,{out.strip()},{name}"], cwd=folder,
                                  extra=index)
            if rc != 0:
                break
            rc, out = git(["write-tree", "--missing-ok"], cwd=folder, extra=index)
            if rc != 0:
                break
            tree = out.strip()
            if git(["rev-parse", base + "^{tree}"], cwd=folder)[1].strip() == tree:
                return True  # nothing new
            rc, out = git(["commit-tree", tree, "-p", base, "-m", message], cwd=folder, extra=SCRAP_WHO)
            if rc != 0:
                break
            rc, out = git(["push", "-q", "origin", f"{out.strip()}:refs/heads/{scrap_branch()}"], cwd=folder, timeout=120)
            if rc == 0:
                return True
            time.sleep(random.uniform(0.5, 2) + attempt / 2)  # someone else saved just then: go again on top of theirs
    say(f"Couldn't save to this repo ({out.strip()[:120]}); it goes up next time.")
    return False


def seal_key():
    return hashlib.sha256(b"seal|" + LINK_KEY.encode("utf-8")).digest()


def seal_stream(key, nonce, n):
    return b"".join(hmac.new(key, nonce + i.to_bytes(8, "big"), hashlib.sha256).digest() for i in range(n // 32 + 1))


def seal(text):
    """Scrambles text with LINK_KEY, so it can be kept where others can see it. unseal() turns it back."""
    key, nonce = seal_key(), os.urandom(16)
    data = text.encode("utf-8")
    data += b" " * (-len(data) % 512)
    body = bytes(a ^ b for a, b in zip(data, seal_stream(key, nonce, len(data))))
    return base64.b64encode(nonce + hmac.new(key, nonce + body, hashlib.sha256).digest() + body).decode("ascii")


def unseal(sealed):
    """The text seal() scrambled ('' if it wasn't made with this LINK_KEY)."""
    try:
        raw = base64.b64decode("".join(sealed.split()), validate=True)
        key, nonce, tag, body = seal_key(), raw[:16], raw[16:48], raw[48:]
        if not LINK_KEY or not hmac.compare_digest(tag, hmac.new(key, nonce + body, hashlib.sha256).digest()):
            return ""
        return bytes(a ^ b for a, b in zip(body, seal_stream(key, nonce, len(body)))).decode("utf-8").rstrip(" ")
    except Exception:
        return ""


def run_quick(cmd, timeout=30):
    """Runs one of the small commands the workflow hands over (LIST_TIP, LIST_TIME, PART_CHECK): its output, or ''."""
    if not cmd:
        return ""
    try:
        r = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=timeout, start_new_session=True)
    except Exception:
        return ""
    return (r.stdout or "").strip() if r.returncode == 0 else ""


def list_time():
    """LIST_TIME: when the list's latest version was saved (Unix time; 0 = not known)."""
    t = to_int((run_quick(LIST_TIME).split() or ["0"])[0])
    return t if 0 < t <= time.time() + 120 else 0


# ---------- the stopwatch ----------
TIMING_COLS = ["run", "part", "drill", "batch", "row", "cold", "land", "seen", "start", "page", "first", "last", "taken",
               "inbox", "share", "changes", "bytes", "browser", "busy", "fresh", "check", "tries", "how",
               "go", "resp", "html", "dom", "load", "pass", "c0", "c1", "rq", "proto", "again", "lane"]
# c0 / c1: the connection to the site is started / ready; rq: the request for the page goes out; proto: how the
# browser talked to the site (h2 ...). When c0 = c1 an open connection was used again.
# pass: how old (seconds) the browser's pass from Cloudflare for the site was when it took the link (blank: none yet).
# go: the browser is told to open the page; resp: the site's first answer is there; html: the page's HTML is in;
# dom: the page is ready for its scripts' results; load: how busy the machine is (processes wanting a processor).
JS_NAV = ("() => { const n = performance.getEntriesByType('navigation')[0]; "
          "return n ? [performance.timeOrigin, n.responseStart, n.responseEnd, n.domInteractive, n.connectStart, "
          "n.connectEnd, n.requestStart, String(n.nextHopProtocol || '').slice(0, 12)] : null; }")
TIMING_KEEP = 6000  # rows kept in TIMING_FILE
HOW = {"read": 1, "no read": 2, "blocked": 3, "error": 4, "not found": 5, "late": 6, "ready": 7, "pass": 8, "lane": 9}
# (a "pass" row: browser = the site's number, pass = how old a pass was when the check had come back, changes = how
# old one was that still worked, busy = pages opened so far to get a new pass)


def fnum(r, k):
    try:
        return float(r.get(k) or 0)
    except (TypeError, ValueError):
        return 0.0


def timing_text(old, rows):
    """TIMING_FILE's new text: the rows it has (old) plus `rows`, the newest TIMING_KEEP of them."""
    kept = []
    if old.strip():
        try:
            lines = csv.reader(io.StringIO(old))
            head = next(lines, [])
            if head and head == TIMING_COLS[:len(head)]:  # (a file from before the newest columns keeps its rows)
                kept = [x + [""] * (len(TIMING_COLS) - len(x)) for x in lines if x]
        except csv.Error:
            kept = []
    for d in rows:
        kept.append(["" if d.get(k) in (None, "") else (f"{d[k]:.2f}" if isinstance(d[k], float) else str(d[k]))
                     for k in TIMING_COLS])
    out = io.StringIO()
    w = csv.writer(out, lineterminator="\n")
    w.writerow(TIMING_COLS)
    w.writerows(kept[-TIMING_KEEP:])
    return out.getvalue()


def calm_browsers():
    """BROWSER_NICE: lowers the priority of every browser process (and each of its threads) that isn't there yet.
    Returns how many threads it changed. New pages' processes start from an already lowered one."""
    if BROWSER_NICE <= 0 or not os.path.isdir("/proc"):
        return 0
    changed, me = 0, os.getuid()
    for pid in os.listdir("/proc"):
        if not pid.isdigit():
            continue
        try:
            if os.stat(f"/proc/{pid}").st_uid != me:
                continue
            with open(f"/proc/{pid}/comm", encoding="utf-8", errors="replace") as f:
                name = f.read().strip().lower()
            if not (name.startswith("chrom") or name.startswith("headless_shell")):
                continue
            for tid in os.listdir(f"/proc/{pid}/task"):
                try:
                    if os.getpriority(os.PRIO_PROCESS, int(tid)) < BROWSER_NICE:
                        os.setpriority(os.PRIO_PROCESS, int(tid), BROWSER_NICE)
                        changed += 1
                except (OSError, ValueError):
                    pass
        except OSError:
            pass
    return changed


async def keep_browsers_calm(job):
    total, told = 0, False
    while not job.stop:
        try:
            total += await asyncio.to_thread(calm_browsers)
        except Exception:
            pass
        if total and not told:
            told = True
            say(f"The browsers run at a lower priority than this program and its saves (BROWSER_NICE={BROWSER_NICE}).")
        await asyncio.sleep(3 if time.time() - job.started < 180 else 10)


LAG = []  # one entry a second: (time, this program's processor seconds so far, worst hold-up, hold-ups added up, looks)


async def lag_watch(job):
    """Measures how late this program's own clockwork runs (it handles every browser's messages on one thread)."""
    cur = [time.time(), 0.0, 0.0, 0]
    while not job.stop:
        t = time.monotonic()
        await asyncio.sleep(0.1)
        late = max(0.0, time.monotonic() - t - 0.1)
        cur[1], cur[2], cur[3] = max(cur[1], late), cur[2] + late, cur[3] + 1
        if time.time() - cur[0] >= 1:
            LAG.append((time.time(), time.process_time(), cur[1], cur[2], cur[3]))
            del LAG[:-900]
            cur = [time.time(), 0.0, 0.0, 0]


def busy_note(since):
    rows = [r for r in LAG if r[0] >= since - 1]
    if len(rows) < 3:
        return ""
    wall, cpu = rows[-1][0] - rows[0][0], rows[-1][1] - rows[0][1]
    looks = max(1, sum(r[4] for r in rows[1:]))
    return (f" This program itself used {100 * cpu / max(wall, 0.1):.0f}% of one processor meanwhile and ran "
            f"{1000 * sum(r[3] for r in rows[1:]) / looks:.0f} ms late on average, {max(r[2] for r in rows[1:]):.1f} s "
            "at worst.")


def stopwatch_line(rows, who=""):
    """What the stopwatch says about one batch of links, in words. rows: TIMING_COLS as numbers or text."""
    reads = [r for r in rows if to_int(r.get("how")) == 1 and fnum(r, "taken")]
    others = sum(1 for r in rows if to_int(r.get("how")) in (2, 3, 4, 5))
    extra = f" {others} more had nothing to read or didn't open." if others else ""
    if not reads:
        return f"Stopwatch{who}: no reads in this batch.{extra}"

    def end(r):
        return fnum(r, "share") or fnum(r, "inbox") or fnum(r, "taken")

    landed = all(fnum(r, "land") for r in reads)
    total = sorted(max(0.0, end(r) - (fnum(r, "land") if landed else fnum(r, "seen"))) for r in reads)

    def avg(a, b):
        v = [max(0.0, fnum(r, b) - fnum(r, a)) for r in reads if fnum(r, a) and fnum(r, b)]
        return sum(v) / len(v) if v else 0.0

    n = len(reads)
    line = (f"Stopwatch{who}: {n} link{'s' if n != 1 else ''} - first result {total[0]:.1f} s after "
            f"{'landing in the list' if landed else 'this run noticed them'}, last {total[-1]:.1f} s, "
            f"middle {total[n // 2]:.1f} s.")
    steps = [f"noticed after {avg('land', 'seen'):.1f} s"] if landed else []
    steps += [f"waited {avg('seen', 'start'):.1f} s for a free browser", f"page open in {avg('start', 'page'):.1f} s",
              f"read there {avg('page', 'first'):.1f} s later", f"settled {avg('first', 'taken'):.1f} s",
              f"saved {sum(max(0.0, end(r) - fnum(r, 'taken')) for r in reads) / n:.1f} s after that"]
    return f"{line} Per link on average: {', '.join(steps)}.{extra}"


def timing_report():
    """`22.py timing`: what the stopwatch recorded in this run, all machines together (for the run's report)."""
    path = os.path.join(STATUS_DIR, TIMING_FILE) if TIMING_FILE else ""
    if not path or not os.path.exists(path):
        return
    with open(path, newline="", encoding="utf-8") as f:
        rows = [r for r in csv.DictReader(f) if to_int(r.get("run")) == RUN_ID]
    ready = sorted((to_int(r.get("part")), fnum(r, "taken") - fnum(r, "land"), to_int(r.get("browser")))
                   for r in rows if to_int(r.get("how")) == 7 and fnum(r, "land"))
    if ready:
        print("Ready after the run started - " + ", ".join(f"machine {p}: {s:.0f} s ({b} browsers)" for p, s, b in ready)
              + ".")
    batches, first, test = {}, None, None
    for r in sorted((r for r in rows if to_int(r.get("how")) in (1, 2, 3, 4, 5)), key=lambda r: to_int(r.get("batch"))):
        b = to_int(r.get("batch"))
        if to_int(r.get("drill")):  # a speed test is one batch, whichever machine gave its share out when
            test = b if test is None else test
            batches.setdefault(test, []).append(r)
            continue
        if first is None or b - first > 4:  # (links that landed within a few seconds are one batch)
            first = b
        batches.setdefault(first, []).append(r)
    for b in sorted(batches)[-12:]:
        when = datetime.fromtimestamp(b, timezone.utc).strftime("%H:%M:%S")
        test = any(to_int(r.get("drill")) for r in batches[b])
        print(stopwatch_line(batches[b], f" - {'speed test given out at' if test else 'links of'} {when} UTC"))
        slow = sorted({to_int(r.get("part")) for r in batches[b] if to_int(r.get("drill")) and to_int(r.get("cold")) == 2})
        if slow:
            print(f"(Machine{'s' if len(slow) != 1 else ''} {', '.join(map(str, slow))} wasn't up at the agreed moment and "
                  "gave its links out later; each link's time counts from when it was given out.)")
    late = sum(1 for r in rows if to_int(r.get("how")) == 6)
    if late:
        print(f"{late} read{'s were' if late != 1 else ' was'} updated by the extension after being taken (saved again).")


class Clock:
    """The stopwatch. For each link: when it landed in the list, when this run noticed it, when a browser took it,
    when its page was open, when the extension's read first appeared, when the read was taken, and when it was saved to
    the inbox repo and to the share repo. Row numbers and times only."""

    def __init__(self, job):
        self.job = job
        self.t = {}  # link -> its times so far
        self.files = {}  # a read's file name -> the links it came from
        self.rows = []  # finished rows that aren't in TIMING_FILE yet
        self.batches = {}  # batch -> [links still open, rows done, when it was first seen]
        self.parked = set()  # links waiting for a later try
        self.on = bool(TIMING_FILE) or bool(DRILL)  # (without a stopwatch file nothing is kept)
        self.first_row = self.last_row = 0.0

    def seen(self, links, land=0, cold=0):
        """These links [(row, link)] were just noticed. land: when they landed in the list (0 = not known)."""
        now = time.time()
        if not self.on:
            return
        if land and not DRILL and now - land > 900:
            land = 0  # (they were in the list long before this run saw them: no fresh arrival to time)
        batch = int(land or now)
        box = self.batches.setdefault(batch, [set(), [], now])
        for row, link in links:
            if link not in self.t:
                self.t[link] = {"row": row, "land": float(land or 0), "cold": cold, "seen": now, "batch": batch, "tries": 0}
                box[0].add(link)

    def start(self, link, worker):
        """A browser takes the link. Returns the link's times, for the page's steps to be written into."""
        d = self.t.get(link)
        if d is None:
            return {}
        d["tries"] += 1
        self.parked.discard(link)
        d.setdefault("start", time.time())
        for k in ("page", "first", "last", "taken", "changes", "bytes", "check", "go", "resp", "html", "dom", "load",
                  "pass", "c0", "c1", "rq", "proto", "again"):
            d.pop(k, None)  # (an earlier try's)
        d.update(browser=worker.n, busy=self.job.busy)
        return d

    def named(self, name, links):
        links = [u for u in links if u in self.t]
        if links:
            self.files[name] = links

    def saved(self, names, where):
        """These files are saved: where = "inbox" or "share". A link is finished once it's in both."""
        now = time.time()
        final = "share" if self.job.saver.share.on else "inbox"
        for name in names:
            for link in self.files.get(name, ()):
                d = self.t.get(link)
                if d is not None:
                    d.setdefault(where, now)
                    if final in d and "inbox" in d:
                        self.finish(link, 1)
            if not any(u in self.t for u in self.files.get(name, ())):
                self.files.pop(name, None)

    def park(self, link):
        """The link waits for a later try (a second look in a minute, say): its batch is summed up without it."""
        d = self.t.get(link)
        if d is None:
            return
        self.parked.add(link)
        box = self.batches.get(d["batch"])
        if box:
            box[0].discard(link)
            if not box[0]:
                self.tell(d["batch"])

    def active(self, links):
        """True while one of these links is still on its way to a result (not counting those waiting for a later try)."""
        return any(u in self.t and u not in self.parked for _, u in links)

    def finish(self, link, how):
        d = self.t.pop(link, None)
        self.parked.discard(link)
        if d is None:
            return
        row = dict(d, run=RUN_ID, part=PART, drill=DRILL, how=how)
        self.note(row)
        box = self.batches.get(d["batch"])
        if box:
            box[0].discard(link)
            box[1].append(row)
            if not box[0]:
                self.tell(d["batch"])

    def note(self, row):
        now = time.time()
        if not self.rows:
            self.first_row = now
        self.last_row = now
        self.rows.append(row)

    def mark(self, how, **times):
        """A row that isn't a link's: a late update (6) or this machine being ready (7)."""
        self.note(dict(times, run=RUN_ID, part=PART, drill=DRILL, how=how))

    def tell(self, batch):
        box = self.batches.pop(batch, None)
        if box and any(r["how"] == 1 for r in box[1]):
            since = min((float(r["seen"]) for r in box[1] if r.get("seen")), default=0.0)
            say(stopwatch_line(box[1], f" (machine {PART})" if PARTS > 1 else "") + busy_note(since))

    def tidy(self):
        """A batch that has been open a long time (a link waiting for its second look, say) is summed up as far as it
        got."""
        now = time.time()
        for batch, box in list(self.batches.items()):
            if now - box[2] > 150:
                self.tell(batch)

    def close(self):
        """At the end of the run: a link that was read but whose save didn't finish still gets its row."""
        for link in [u for u, d in self.t.items() if d.get("taken")]:
            self.finish(link, 1)

    def take_rows(self):
        rows, self.rows = self.rows, []
        return rows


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
        if PORTS_SPLIT:  # this machine's own addresses: every PARTS-th one, the lowest first
            ports = sorted(ports)[PART - 1::PARTS] if PARTS > 1 else sorted(ports)
        else:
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

    def free_now(self):
        """True if an address is free to move to right now."""
        now = time.time()
        for p, until in list(self.resting.items()):
            if until <= now:
                del self.resting[p]
                self.free.append(p)
        return bool(self.free)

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
            if job is not None and WARM and not job.todo and not job.watching():
                raise RuntimeError("stopping")  # (nothing left to open: no need for an address any more)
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
  for (const [k, at] of taken) { if (r[k] && r[k].read_at === at) { delete r[k]; delete o[k]; } }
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
        self.last_block = ""  # HOP_FAST: what kind of block sent the last link on to another browser
        self.solving = False  # FAST_PAGE: Cloudflare's check is being passed (the page's loading is waited for again)
        self.proven = 0.0  # when a page last opened fine on this browser's address
        self.warmed = {}  # WARM: site -> when this browser last opened one of its pages
        self.warm_n = 0
        self.warm_next, self.warm_bad = 0.0, 0  # no warm-up before this moment; warm-ups that failed in a row
        self.bad_pages = 0  # pages in a row that didn't load on this browser
        self.late = None  # LATE_WATCH: (until when, row, site) of the last read taken
        self.nav_go = 0.0  # when the last page was asked for
        self.answers = []  # ATTACH_DATA: (kind, text) of the answers the page on view got from its own site
        self.page_url = ""
        self.pass_at = {}  # site -> when this browser last got Cloudflare's pass there (took the check)
        self.renewed = {}  # site -> when this browser last opened a page there to get a new pass
        self.last_reads = {}  # the read taken last (a later update is compared with it, in numbers)
        self.own = {}  # site -> the page this browser read there last (to get its pass anew with)
        self.ready = False  # the browser is open and the extension answers
        self.warm_page = False  # WARM: the page that's open was only opened to warm up (its read was saved long ago)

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
        self.proven, self.late = 0.0, None
        self.warmed.clear()
        self.pass_at.clear()  # (a pass belongs to the address it was given on)
        options = dict(headless=HEADLESS, real_chrome=REAL_CHROME, solve_cloudflare=True, hide_canvas=True, block_webrtc=True,
                       timeout=int(PAGE_TIMEOUT_SECONDS * 1000), retries=PAGE_TRIES, user_data_dir=self.profile,
                       extra_flags=[f"--disable-extensions-except={folder}", f"--load-extension={folder}"])
        if MATCH_TIMEZONE:
            tz, down = await self.ip_timezone()
            for _ in range(3):  # this address isn't getting through (it may have gone offline): try another one
                if not down:
                    break
                old = self.port
                self.job.trouble()
                self.job.ports.give_back(old, blocked=True, rest=min(DEAD_PORT_REST_SECONDS, PROXY_REST_SECONDS))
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
        if COUNT_BYTES:
            ctx.on("requestfinished", self.job.count_bytes)
        if (ATTACH_DATA and not ATTACH_LINK_WORD) or ATTACH_LOOK:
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
        self.ready = True

    async def attach(self, page):
        try:
            cdp = await self.browser.context.new_cdp_session(page)
        except Exception:
            return

        async def skip(ev):
            try:
                if PICTURE_STANDIN and ev.get("resourceType") == "Image":
                    # (a page that drops its picture links when a picture fails to load keeps them this way, and
                    # nothing is downloaded all the same)
                    await cdp.send("Fetch.fulfillRequest", {
                        "requestId": ev["requestId"], "responseCode": 200, "body": ONE_DOT,
                        "responseHeaders": [{"name": "Content-Type", "value": "image/gif"},
                                            {"name": "Access-Control-Allow-Origin", "value": "*"}]})
                    return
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
        self.ready = False
        if self.browser is not None:
            browser, self.browser, self.ext = self.browser, None, None
            try:
                await asyncio.wait_for(browser.close(), 30)
            except Exception:  # it wouldn't close: it's left behind, and the next one starts in a folder of its own
                self.profile = os.path.join(WORK, f"browser-{self.n}-{int(time.time())}")

    async def ext_tab(self):
        """The tab used to read the extension's storage. If anything closed it, a new one is opened."""
        if self.ext is not None and self.ext.is_closed():
            say(f"Browser {self.n}: the extension's tab was closed - opening it again.")
            self.ext = None
        if self.ext is None:
            self.ext = await asyncio.wait_for(self.browser.context.new_page(), 30)
            await self.ext.goto(f"chrome-extension://{self.job.ext_id}/{self.job.ext_page}", timeout=20000)
        return self.ext

    async def storage(self, js, arg=None):
        for attempt in range(2):
            tab = await self.ext_tab()
            try:
                call = tab.evaluate(js, arg, isolated_context=False)
                return await (asyncio.wait_for(call, STORAGE_MAX_SECONDS) if STORAGE_MAX_SECONDS > 0 else call)
            except Exception:
                if attempt or not tab.is_closed():
                    raise  # closed while we used it: open it once more

    async def reads(self):
        return await self.storage(JS_READS)

    async def forget(self, reads):
        await self.storage(JS_FORGET, [[k, r.get("read_at")] for k, r in reads.items()])

    @staticmethod
    async def on_check_page(page):
        """True if the page's title is that of Cloudflare's check (False too while the page is on the move)."""
        try:
            title = (await asyncio.wait_for(page.title(), 10) or "").lower()
        except Exception:
            return False
        return any(w in title for w in CHALLENGE_TITLES)

    async def pass_check(self, page, sure=False):
        """FAST_PAGE: if Cloudflare's check is on the page, the browser tool passes it. True if there was one.
        (With sure=True the page's title already says so.)"""
        try:
            kind = self.browser._detect_cloudflare(await asyncio.wait_for(page.content(), 10))
            if kind == "embedded" and not any(CF_FRAME.match(f.url or "") for f in page.frames):
                kind = None  # (a check built into the page that isn't up - or isn't needed)
        except Exception:
            kind = None
        if kind is None:
            if not sure:
                return False
            if not await self.on_check_page(page):
                return True  # (it passed by itself in the meantime)
        async def solve():
            await self.browser._cloudflare_solver(page)
            await self.browser._wait_for_page_stability(page, True, False)

        self.solving = True
        try:
            await (asyncio.wait_for(solve(), CHECK_MAX_SECONDS) if CHECK_MAX_SECONDS > 0 else solve())
        except asyncio.TimeoutError:
            pass  # (the caller looks at the page next: if the check is still up, this address isn't let through)
        finally:
            self.solving = False
        return True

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

    async def spec_elsewhere(self, page, site, spec, warm):
        """SPEC_LEARN: on a page with a spec link, notes where else in the page that number sits; on a page without
        one, takes the number from the places that have proven themselves. Returns the page's spec number or ""."""
        link, note = bool(spec), ""
        look = self.page_url in self.job.look_rows
        try:
            if spec:
                if SPEC_STATS["learned"] < SPEC_LEARN_PAGES:
                    known = [[k, n] for (s, k, n) in SPEC_WAYS if s == site]
                    found = await asyncio.wait_for(page.evaluate(
                        JS_SPEC_WAYS, [spec, known, sorted(PLAIN_WORDS) if look else None]), 3)
                    spec_learn(site, spec, found)
                    if look:
                        c = {n: v[0] for k, n, v in found if k == "count"}
                        note = (f"the number shows {c.get('page')} times in the page, {c.get('text')} in the text on view, "
                                f"{c.get('data')} in the page's own data ({c.get('address')} inside a spec address, "
                                f"{c.get('value')} as a named value, {c.get('other')} otherwise"
                                + "".join(f"; after [{n}]" for k, n, v in found if k == "before") + "); other places "
                                f"that hold it: {sum(1 for k, n, v in found if k in ('key', 'link') and spec in v)}")
            elif site in SPEC_SITES or look:
                for _ in range(240 if look else 0):  # (a look waits for the pages with a link to be learned from)
                    if spec_proven(site) or self.job.stop:
                        break
                    await asyncio.sleep(0.5)
                ways = spec_proven(site)
                found = await asyncio.wait_for(page.evaluate(JS_SPEC_WAYS, ["", ways, None]), 3) if ways else []
                spec = spec_from(site, found)
                held = [v for _, _, v in found if v]
                note = (f"{len(ways)} proven places looked at: {sum(1 for v in held if len(v) == 1)} hold one number, "
                        f"{sum(1 for v in held if len(v) > 1)} hold several, {len(ways) - len(held)} hold none"
                        + ("" if spec or not held else "; they don't agree, so none is taken"))
            if not warm and (link or site in SPEC_SITES):
                SPEC_STATS["link" if link else "elsewhere" if spec else "none"] += 1
        except Exception as e:
            note = f"couldn't look ({type(e).__name__})"
        if look and self.page_url not in self.job.looked:
            self.job.looked.add(self.page_url)
            say(f"Row {self.job.look_rows[self.page_url]} (site {self.job.site_no(site)}): a spec link on the page: "
                f"{'yes' if link else 'no'}" + ((f" ({note})" if note else "") if link else f"; the number from elsewhere on the page: "
                                               f"{'found' if spec else 'not found'} ({note or 'no proven places yet'})") + ".")
        return spec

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

    async def wait_for_read(self, page, box, patience=1, t=None, site=""):
        """Runs once the page is open: waits until the extension has read the page and stopped changing. With
        FAST_PAGE it also looks out for Cloudflare's check here (straight away, and each second while there's no read
        yet) and has it passed. t: the link's times, for the stopwatch."""
        t = {} if t is None else t
        try:
            opened = t["page"] = time.time()
            wall = await self.on_check_page(page)
            if wall and not FAST_PAGE:
                return
            settle = t.get("settle") or self.job.settle_for(site)
            start, last, since, changes = time.time(), None, None, 0
            look, hold, prev = start + 1.0, False, None
            held_from, again, kept = None, False, None  # (the wait for a finished read; the page loaded a second time)
            full = None  # KEEP_FULL: the read as it was before the page dropped a piece of it again
            while True:
                if FAST_PAGE and last is None and (wall or look <= time.time() <= opened + 7):
                    look = time.time() + 1.0
                    if await self.pass_check(page, wall):
                        t["check"] = 1
                        if await self.on_check_page(page):
                            return  # still there: this address isn't let through
                        start = t["page"] = time.time()  # (the page itself is open from here)
                    wall = False
                found = await self.reads()
                sig = json.dumps(found, sort_keys=True)
                now = time.time()
                if again and not found:  # (loading again emptied the extension's read: the one from before stands)
                    if now - held_from >= UNFINISHED_MAX_SECONDS:
                        found = kept
                        break
                    await asyncio.sleep(POLL_SECONDS)
                    continue
                if found and sig == last:
                    if (hold and not again and UNFINISHED_RELOAD_SECONDS > 0
                            and now - held_from >= UNFINISHED_RELOAD_SECONDS):
                        again, kept, t["again"] = True, found, 2
                        say(f"Row {t.get('row', '?')}: the page still hadn't finished {now - held_from:.0f} s after its "
                            "read first showed - loading it again.")
                        try:
                            await page.reload(wait_until="commit", timeout=15000)
                        except Exception:
                            pass
                        held_from = time.time()
                        continue
                    if now - since >= settle and not (hold and now - held_from < UNFINISHED_MAX_SECONDS):
                        break
                elif found:
                    done = False
                    if last is None:
                        t["first"] = held_from = now
                    elif self.job.learn_gone(site, prev, found):
                        done = True  # only such a piece went: not a read that changed
                        if KEEP_FULL and full is None:
                            full = prev
                    else:
                        changes += 1
                        full = None
                    last, t["last"], prev = sig, now, found
                    if not done or since is None:
                        since = now  # (a read that only finished is taken as soon as the rest has been still long enough)
                    hold = (UNFINISHED_MAX_SECONDS > 0 and not KEEP_FULL and not t.get("warm")
                            and self.job.unfinished(site, found))
                if not found and now - start > READ_WAIT_SECONDS * patience:
                    break
                if found and now - start > READ_WAIT_SECONDS + 30:
                    break
                await asyncio.sleep(POLL_SECONDS)
            if found and full is not None:
                found = full  # (the fuller read, as the extension wrote it a moment earlier)
            if (found and UNFINISHED_MAX_SECONDS > 0 and not KEEP_FULL and site in self.job.volatile
                    and not t.get("warm")):
                still = self.job.unfinished(site, found)
                if again:
                    t["again"] = 2 if still else 1
                    say(f"Row {t.get('row', '?')}: " + ("still not finished after loading it again - saved as it is."
                                                       if still else "finished after loading it again."))
                elif still:
                    t["again"] = 3  # (waited the full time, never finished, not loaded again)
                self.job.waited_out(site, found)
            if found and self.nav_go:
                t["go"] = self.nav_go
                asyncio.ensure_future(self.nav_times(page, t))  # (never holds the read up)
            if found and ATTACH and (SPEC_LEARN or not t.get("warm")):
                try:
                    spec = await asyncio.wait_for(page.evaluate(JS_SPEC), 2)
                except Exception:
                    spec = ""
                if SPEC_LEARN:
                    spec = await self.spec_elsewhere(page, site, str(spec or ""), bool(t.get("warm")))
                for key in ([] if t.get("warm") else found):
                    if spec:
                        ATTACHED["spec"] += "spec" not in (EXTRAS.get(key) or {})  # (each read counted once)
                        EXTRAS[key] = dict(EXTRAS.get(key) or {}, spec=str(spec))
                    if len(EXTRAS) > 5000:
                        EXTRAS.pop(next(iter(EXTRAS)))
            if found and ATTACH_DATA and not t.get("warm"):
                for key, rec in found.items():
                    if (EXTRAS.get(key) or {}).get("spec"):
                        continue  # (a page with a spec link: its reads get that, not this)
                    data, sizes = await self.data_for(page, str(rec.get("cert") or ""))
                    if data:
                        if "data" not in (EXTRAS.get(key) or {}):  # (each read counted once)
                            ATTACHED["data"] += 1
                            ATTACHED["chars"] += len(json.dumps(data, ensure_ascii=False, separators=(",", ":")))
                        EXTRAS[key] = dict(EXTRAS.get(key) or {}, data=data)
                    if sum(sizes.values()) > ATTACH_MAX_BYTES and site not in self.job.too_big:
                        self.job.too_big.add(site)
                        say(f"Site {self.job.site_no(site)}: the data for a read came to {sum(sizes.values()):,} "
                            f"characters (parts: {sizes}) - over the {ATTACH_MAX_BYTES:,} allowed, so the biggest "
                            f"parts were left out.")
            if ATTACH_LOOK and t.get("warm") and site not in self.job.looked and not self.job.look_rows:
                self.job.looked.add(site)
                try:
                    await asyncio.sleep(3)
                    certs = [str(r.get("cert") or "") for r in (found or {}).values()]
                    say(f"Site {self.job.site_no(site)}: answers the page got from its own site: "
                        + str([[k, len(a), "names the cert" if any(len(c) >= 6 and c in a for c in certs) else "-",
                                len(set(re.findall(r"(?<![0-9])[0-9]{5,9}(?![0-9])", a)) - set(certs))]
                               for k, a in self.answers])
                        + " (kind, size, names the cert?, other 5-9 digit numbers in it).")
                    for c in certs[:1]:
                        d, sizes = await self.data_for(page, c)
                        lens = lambda items: digit_lens(items, c)
                        say(f"Site {self.job.site_no(site)}: the data key for this page would be "
                            f"{len(json.dumps(d, ensure_ascii=False, separators=(',', ':'))) if d else 0:,} characters "
                            f"(sizes of its parts: {sizes}; how many there are: "
                            f"{ {k: len(v) for k, v in (d or {}).items()} }; its numbers by how many digits they have: "
                            f"{ {k: lens(v) for k, v in (d or {}).items()} }).")
                    w = await asyncio.wait_for(page.evaluate(JS_WHERE, certs), 5)
                    say(f"Where numbers sit in a site {self.job.site_no(site)} page (counts only, 5-9 digits, the cert "
                        f"left out): the cert shows {w['cert']} times in the page; links to its own site: {w['ownAll']}, "
                        f"{w['ownWith']} of them hold a number ({w['ownNums']} different); links elsewhere: "
                        f"{w['otherAll']}, {w['otherWith']} with a number ({w['otherNums']} different); scripts inside "
                        f"the page: {w['scrN']} ({w['scrLen']:,} characters, {w['scrCert']} name the cert, "
                        f"{w['scrNums']} different numbers); other attributes: {w['attNums']}; picture addresses: "
                        f"{w['imgNums']}; text on view: {w['txtNums']}; hidden fields: {w['hidden']} "
                        f"({w['hidNums']} numbers).")
                    m = await asyncio.wait_for(page.evaluate(JS_LOOK), 3)
                    say(f"What a site {self.job.site_no(site)} page is made of: {m['page']:,} characters; it asked for "
                        f"{m['asked']} answers while loading, {len(m['own'])} of them from its own site "
                        f"(sizes {sorted(m['own'], reverse=True)[:8]}); data inside the page: {m['inside'][:8]}; "
                        f"spec links: {m['spec']}.")
                except Exception as e:
                    say(f"Couldn't look at what a site {self.job.site_no(site)} page is made of ({short(e)}).")
            box["reads"] = found
            t["changes"] = changes
        except Exception as e:
            box["error"] = short(e)

    def pass_note(self, site, check):
        """A page on `site` just opened in this browser - after Cloudflare's check (check) or without it. Keeps when
        the browser last got its pass there, and tells the job how old the pass was when it still worked or didn't."""
        now, got = time.time(), self.pass_at.get(site)
        if got:
            self.job.pass_sample(site, (self.nav_go or now) - got, bool(check))
        if check:
            self.pass_at[site] = now

    @staticmethod
    async def nav_times(page, t):
        """The stopwatch's finer marks for a page that was read: when the site's first answer came, when the page's
        HTML was in, and when the page was ready. Times only, asked of the browser."""
        try:
            v = await asyncio.wait_for(page.evaluate(JS_NAV), 3)
            if v and v[0] and v[1]:
                t.update(resp=(v[0] + v[1]) / 1000, html=(v[0] + v[2]) / 1000, dom=(v[0] + v[3]) / 1000)
                if len(v) > 7:
                    t.update(c0=(v[0] + v[4]) / 1000, c1=(v[0] + v[5]) / 1000, rq=(v[0] + v[6]) / 1000,
                             proto=re.sub(r"[^A-Za-z0-9./-]", "", str(v[7])))
        except Exception:
            pass

    async def dont_wait_for_everything(self, page):
        """Some pages never finish loading (one small piece hangs), although what your extension reads is there
        long before. Waiting for the whole page made those a 60 s timeout, opened twice more, then an error.
        Now a page counts as opened once its HTML is in, plus up to LOAD_WAIT_SECONDS for the rest; the
        extension then has its usual time to read it. (With FAST_PAGE nothing waits for the rest at all: the read is
        watched for from the moment the HTML is in.)"""
        if getattr(page, "_opener_set_up", False):
            return  # (the same tab is used for page after page: once is enough)
        page._opener_set_up = True
        real_goto, real_wait = page.goto, page.wait_for_load_state

        async def goto(url, **kwargs):
            kwargs.setdefault("wait_until", "domcontentloaded")
            self.nav_go = time.time()
            return await real_goto(url, **kwargs)

        async def wait_for_load_state(state=None, **kwargs):
            if state in (None, "load", "networkidle"):
                if FAST_PAGE and not self.solving:
                    return None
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

    async def fetch_page(self, url, action, how, box, over):
        """The browser tool opens the page and runs `action` on it. With RESPONSE_MAX_SECONDS, once the action is over
        the tool has only that long (half a second when the read is in) to put the page's own answer together - now
        and then it never finishes. Returns the tool's page, or None when it was cut off (what was found is in box)."""
        call = self.browser.fetch(url, page_action=action, page_setup=self.dont_wait_for_everything,
                                  google_search=False, **how)
        if RESPONSE_MAX_SECONDS <= 0:
            return await call
        task = asyncio.ensure_future(call)
        task.add_done_callback(lambda x: x.cancelled() or x.exception())
        waiter = asyncio.ensure_future(over.wait())
        try:
            await asyncio.wait({task, waiter}, return_when=asyncio.FIRST_COMPLETED)
            if not task.done():
                await asyncio.wait({task}, timeout=0.5 if box.get("reads") else RESPONSE_MAX_SECONDS)
            if task.done():
                return task.result()
            task.cancel()
            await asyncio.wait({task}, timeout=5)
        except asyncio.CancelledError:
            task.cancel()
            raise
        finally:
            waiter.cancel()
        if box.get("error") or box.get("reads"):
            return None
        raise RuntimeError("Timeout: the page gave no answer once it was open")

    async def visit(self, url, light, patience=1, t=None):
        box, over = {}, asyncio.Event()
        self.answers = []  # (a new page: its own answers only)
        self.page_url = url

        async def action(page):
            try:
                await self.wait_for_read(page, box, patience, t, site_of(url))
            finally:
                over.set()

        await self.job.calm()
        await self.set_blocking(light)
        how = {"solve_cloudflare": False} if FAST_PAGE else {}  # (wait_for_read has the check passed when there is one)
        try:
            page = await self.fetch_page(url, action, how, box, over)
        except Exception:
            reads = await self.read_anyway()
            if reads:  # the page never finished, but the extension read it: that counts
                return None, reads
            self.job.trouble()
            raise
        if box.get("error"):  # couldn't check the extension's storage: the browser gets started again
            raise RuntimeError(box["error"])
        if page is None:  # the read is in; only the browser tool's own summary of the page was cut off
            return None, box["reads"]
        self.last_status = page.status
        kind, reads = classify(page), box.get("reads") or {}
        if FAST_PAGE and kind == "challenge" and reads and (page.status or 200) < 400:
            kind = None  # (the check was on the first answer only: it's passed, and the extension has read the page)
        if kind is None and not reads and says_limited(page):
            kind = "rate_limit"
        if kind in BLOCK_KINDS:
            self.job.trouble()
        return kind, reads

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
        if leftovers:  # a read that arrived late for an earlier link: keep it (not one from a warm-up page)
            if not self.warm_page:
                job.saver.add(leftovers, "")
            await self.forget(leftovers)
        self.warm_page = False
        moves, second_look, reopened, full_retry, proxy_moves = 0, False, False, False, 0
        t = job.clock.start(url, self)
        if self.pass_at.get(site):
            t["pass"] = round(time.time() - self.pass_at[site])
        while True:
            light = LIGHT and not job.light_off and site in self.passed and not full_retry
            t["fresh"] = 0 if site in self.passed else 1
            try:
                kind, reads = await self.visit(url, light, patience, t)
            except Exception as e:
                kind, reads = "error", {}
                if USE_PROXY and proxy_moves < 3 and not job.stop and any(f in str(e) for f in PROXY_FAILURES):
                    proxy_moves += 1  # the proxy address stopped getting through, not the site: use another one
                    if HOP_FAST and proxy_moves == 1:  # (the proxy may just have had too many at once: once more)
                        await asyncio.sleep(random.uniform(2, 4))
                        continue
                    if HOP_FAST and not job.ports.free_now():
                        self.last_block = "proxy"  # no other address is free: another browser takes the link
                        return "handoff", {}
                    old = self.port
                    await self.open(new_ip=True, rest=min(DEAD_PORT_REST_SECONDS, PROXY_REST_SECONDS))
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
                    now = time.time()
                    t.update(taken=now, bytes=len(json.dumps(reads)))
                    try:
                        t["load"] = os.getloadavg()[0]
                    except (OSError, AttributeError):
                        pass
                    job.steady_note(site, row, bool(t.get("changes")))
                    self.proven = self.warmed[site] = now
                    self.bad_pages = 0
                    self.late = (now + LATE_WATCH_SECONDS, row, site) if LATE_WATCH_SECONDS > 0 else None
                    self.pass_note(site, t.get("check"))
                    self.last_reads = reads
                    self.own[site] = url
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
                if HOP_FAST and not job.ports.free_now():
                    self.last_block = kind  # no other address is free: another browser takes the link (worker_loop)
                    return "handoff", {}
                moves, second_look = moves + 1, False
                old = self.port
                await self.open(new_ip=True)
                say(f"Row {row}: blocked ({status_name(kind)}) on port {old} - Browser {self.n} moved to port {self.port}.")
                if kind == "rate_limit" and not HOP_FAST:
                    await asyncio.sleep(random.uniform(20, 40))
                continue
            return kind, {}


def is_empty(v):
    return v is None or v == "" or v == [] or v == {}


def went_away(old, new):
    """The names of the pieces that were filled in `old` and are empty (or gone) in `new`, for the same read."""
    names = set()
    for key, rec in (new or {}).items():
        before = (old or {}).get(key)
        if isinstance(before, dict) and isinstance(rec, dict):
            names.update(k for k, v in before.items() if k != "read_at" and not is_empty(v) and is_empty(rec.get(k)))
    return names


def read_diff(old, new):
    """How a newer read differs from the one taken before - numbers only: (fields added, dropped, filled in, emptied,
    changed, characters more or fewer)."""
    def empty(v):
        return v is None or v == "" or v == [] or v == {}

    added = dropped = filled = emptied = changed = 0
    for key, rec in new.items():
        before = (old or {}).get(key)
        if not isinstance(before, dict) or not isinstance(rec, dict):
            continue
        added += sum(1 for k in rec if k not in before)
        dropped += sum(1 for k in before if k not in rec)
        for k in rec:
            if k in before and k != "read_at" and rec[k] != before[k]:
                if empty(before[k]):
                    filled += 1
                elif empty(rec[k]):
                    emptied += 1
                else:
                    changed += 1
    return added, dropped, filled, emptied, changed, len(json.dumps(new)) - len(json.dumps(old or {}))


async def late_update(worker):
    """LATE_WATCH: the page of the last read is still open. If the extension has updated its read since it was taken,
    the newer read is saved too. True while the watch is still on."""
    job = worker.job
    until, row, site = worker.late
    if time.time() >= until or worker.browser is None:
        worker.late = None
        return False
    try:
        found = await worker.reads()
        if found:
            await worker.forget(found)
    except Exception:
        return True
    if found:
        gone = job.learn_gone(site, worker.last_reads, found, row)
        if gone and KEEP_FULL:  # (the page only dropped a piece again: the fuller read stays the one on file)
            if row not in job.kept_full:
                job.kept_full.add(row)
                say(f"Row {row}: the page dropped a piece of its read again after the read was saved - the fuller "
                    "read stays the one on file.")
            return True
        job.saver.add(found, "")
        if not gone:
            job.steady_note(site, row, True, late=True)
        job.clock.mark(HOW["late"], row=row, taken=time.time(), browser=worker.n, bytes=len(json.dumps(found)))
        try:
            a, d, f, e, c, n = read_diff(worker.last_reads, found)
            how = f" ({a} fields added, {d} dropped, {f} filled in, {e} emptied, {c} changed; {n:+d} characters)"
        except Exception:
            how = ""
        worker.last_reads = found
        say(f"Row {row}: the extension updated its read after it was taken{how} - the newer read is saved as well.")
        if FAST_SAVE:
            job.saver.soon(job)
        else:
            await job.saver.flush()
    return True


async def warm_up(worker):
    """WARM: opens one page this browser has read before on a site it has no recent visit of, so Cloudflare's check
    (and the site's own code) is behind it when a scan comes in. True if a page was opened."""
    job, now = worker.job, time.time()
    if job.warming >= WARM_AT_ONCE:  # (a few at a time, so most browsers stay free for a scan)
        return False
    if now < max(job.warm_off_until, worker.warm_next, job.warm_last + WARM_GAP_SECONDS):
        return False
    for site in list(dict.fromkeys(list(job.warm_links) + list(worker.own))):
        links = job.warm_links.get(site) or [worker.own[site]]
        last = worker.warmed.get(site)
        again = last is not None and now - last > WARM_AGAIN_MINUTES * 60 and now - job.list_changed < 3600
        if not links or now < job.site_rest_until.get(site, 0):
            continue
        renew = last is not None and not again and job.renew_due(worker, site, now)  # its pass there is about to be
        if not (last is None or again or renew):  # ... or has just run out
            continue
        if renew:
            job.renewed += 1
            worker.renewed[site] = now
        url = links[((PART - 1) * BROWSERS + worker.n - 1 + worker.warm_n) % len(links)]
        worker.warmed[site], worker.warm_n = now, worker.warm_n + 1  # (also if it fails: tried again later)
        job.warming += 1
        job.busy += 1
        job.warm_last, fine, moved, tw = now, False, False, {"settle": 0.3, "warm": 1}
        try:
            light = LIGHT and not job.light_off and site in worker.passed
            worker.warm_page = True
            kind, reads = await asyncio.wait_for(worker.visit(url, light, 0.4, tw), WARM_MAX_SECONDS)
            if reads:
                await worker.forget(reads)  # (read and saved before: not saved again)
            if kind is None:
                worker.passed.add(site)
                worker.proven, fine = time.time(), True
                worker.pass_note(site, tw.get("check"))
            elif kind in BLOCK_KINDS and USE_PROXY and not job.stop:
                say(f"Browser {worker.n}: the address on port {worker.port} is being turned away - it rests "
                    f"{PORT_COOLDOWN_SECONDS // 60} min.")
                moved = job.ports.free_now()
                await worker.rest_address(PORT_COOLDOWN_SECONDS / 60)
        except Stop:
            raise
        except Exception as e:
            if not any(f in str(e) for f in PAGE_FAILURES + PROXY_FAILURES):
                await worker.close()  # the browser itself may be in trouble: it's started again when it's needed
            elif USE_PROXY and not job.stop and job.ports.free_now():  # a spare address is free: this one rests
                port, moved = worker.port, True
                await worker.rest_address(PORT_COOLDOWN_SECONDS / 60)
                say(f"Browser {worker.n}: a warm-up page didn't open on port {port} - that address rests "
                    f"{PORT_COOLDOWN_SECONDS // 60} min.")
        finally:
            job.warming -= 1
            job.busy -= 1
        if fine:
            worker.warm_bad = 0
        else:  # never again straight away: this browser's next warm-up is a good while off (longer each time)
            worker.warm_bad += 1
            wait = 20.0 if moved and worker.warm_bad == 1 else min(120.0, WARM_RETRY_MINUTES * 2 ** (worker.warm_bad - 1)) * 60
            worker.warm_next = time.time() + wait  # (once more soon only on a new address; otherwise a good while off)
            job.warm_failed()
        return True
    return False


async def idle(worker, seconds):
    """A browser with no link to open: watches for a late update of its last read, warms up if that's due, and
    otherwise waits - until new links come in, `seconds` at the most."""
    job = worker.job
    if worker.late is not None:
        if await late_update(worker):
            seconds = min(seconds, 1.0)
    elif WARM and worker.browser is not None and not job.todo and not job.stop and job.watching():
        if await warm_up(worker):
            return
    await job.nap(seconds)


class Job:
    def __init__(self, status, folder, page):
        self.status = status
        self.ports = Ports(PROXY_PORTS) if USE_PROXY else None
        self.ext_folder, self.ext_page, self.ext_id = folder, page, extension_id(folder)
        self.saver = Saver(status)
        self.clock = self.saver.clock = self.saver.share.clock = Clock(self)  # the stopwatch
        self.light_off, self.full_needed = not LIGHT, 0
        self.blocks_in_a_row, self.errors_in_a_row, self.pauses, self.pause_until = 0, 0, 0, 0
        self.started = time.time()
        if 0 <= self.started - RUN_STARTED < 900:
            self.started = RUN_STARTED  # (the same moment on every machine of the run, so they also finish together)
        self.deadline = self.started + RUN_MINUTES * 60 if RUN_MINUTES > 0 else float("inf")
        self.wake = asyncio.Event()  # set when links come in: browsers waiting for work look again at once
        self.workers = []
        self.busy = 0  # browsers with a page open right now
        self.warming = 0
        self.fails, self.fail_total = [], 0  # when pages lately failed to open (see trouble())
        self.calm_until = 0.0  # no browser opens a page before this moment
        self.warm_off_until = time.time() + (random.uniform(0, 5) if PARTS > 1 else 0)  # no warm-up pages before this
        self.warm_fails, self.warm_last = [], 0.0  # when warm-up pages failed; when the last one started
        self.page_last = 0.0  # START_GAP_SECONDS: when the last page started
        self.list_len, self.list_changed = 0, 0.0  # the list's length, and when it last changed (any machine's links)
        self.steady, self.unsteady = {}, set()  # SETTLE_FAST: site -> reads in a row that never changed; sites that did
        self.warm_links = {}  # WARM: site -> links read before, the newest first
        self.handoffs = {}  # HOP_FAST: link -> times it went on to another browser after a block
        self.drill_done = False
        self.pushed = None  # STATUS_PER_PART: the progress file's text as it was last saved to this repo
        self.steady_start = 0  # SETTLE_FAST: what a site's count of whole reads starts at (see settle_prior)
        self.warm_memo, self.warm_saved = {}, 0.0  # WARM_FILE: what's kept there, and when it was last saved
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
        self.page_tries = {}  # link -> times its page didn't load and it went back in line for a quick try
        self.later = {}  # LATER_TRIES: link -> rounds it has failed so far
        self.site_rest = {}  # site -> minutes of its last rest (doubles while it keeps limiting this address)
        self.site_rest_until = {}  # site -> time its rest ends
        self.volatile = {}  # site -> names of pieces the page takes away again once it has finished loading
        self.vol_stuck = {}  # (site, name) -> reads in a row that still held the piece when their wait was over
        self.vol_dropped = {}  # site -> pieces this run stopped waiting for (they stayed three reads in a row)
        self.kept_full = set()  # rows whose later, emptier read was left out
        self.looked = set()  # ATTACH_LOOK: sites whose page make-up is in the log
        self.look_rows = {}  # LOOK_ONLY with DRILL_ROWS: link -> row of the pages to look at
        self.too_big = set()  # ATTACH_DATA: sites whose data answer is over the size allowed
        self.vol_saved = {}  # what of that is in the memo file
        self.pass_ok = {}  # site -> the oldest a browser's pass was (s) when a page there still opened without the check
        self.pass_gone = {}  # site -> the youngest a pass was (s) when the check had come back
        self.probed = {}  # site -> when a browser last tried whether a pass of that age still works
        self.site_names = []  # sites in the order they came up ("site 1", "site 2" in the log)
        self.renewed = 0  # RENEW_PASS: pages opened to get a new pass
        self.queued = set()  # links already put in line this run
        self.last_busy = time.time()  # the last time a link was taken (WATCH_MINUTES counts from there)

    def watching(self):
        """WATCH_MINUTES: True while the run should stay open for new links."""
        if DRILL:
            return not self.drill_done and not self.stop and time.time() < self.deadline
        return (WATCH_MINUTES > 0 and not self.stop and time.time() < self.deadline
                and time.time() - max(self.last_busy, self.list_changed) < WATCH_MINUTES * 60)

    def trouble(self):
        """A page didn't open (or the site or the proxy turned it away). TROUBLE_PER_MINUTE of those within a minute:
        every browser on this machine waits before its next page, and warm-ups stop for a while - so nothing that
        fails is ever tried over and over."""
        now = time.time()
        self.fail_total += 1
        self.fails = [t for t in self.fails if now - t < 60] + [now]
        if TROUBLE_PER_MINUTE and len(self.fails) >= TROUBLE_PER_MINUTE and now >= self.calm_until:
            self.calm_until = now + TROUBLE_PAUSE_SECONDS
            self.warm_off_until = max(self.warm_off_until, now + WARM_OFF_MINUTES * 60)
            say(f"{len(self.fails)} pages didn't open within a minute - every browser on this machine waits "
                f"{TROUBLE_PAUSE_SECONDS:g} s before its next page, and warm-ups are off for {WARM_OFF_MINUTES:g} min.")

    def warm_failed(self):
        """A warm-up page didn't open. WARM_FAILS_OFF within five minutes: no more warm-ups on this machine for a
        while."""
        now = time.time()
        self.warm_fails = [t for t in self.warm_fails if now - t < 300] + [now]
        if len(self.warm_fails) >= WARM_FAILS_OFF and now >= self.warm_off_until:
            self.warm_off_until = now + WARM_OFF_MINUTES * 60
            say(f"{len(self.warm_fails)} warm-up pages didn't open - no more warm-ups on this machine for "
                f"{WARM_OFF_MINUTES:g} min. Scans are read as they come in.")

    async def calm(self):
        """Before a page is opened: waits while pages are failing (see trouble()), and keeps START_GAP_SECONDS between
        two pages' starts on this machine."""
        while not self.stop and time.time() < self.calm_until:
            await asyncio.sleep(min(1.0, max(0.05, self.calm_until - time.time())))
        if START_GAP_SECONDS > 0:
            now = time.time()
            at = max(now, self.page_last + START_GAP_SECONDS)
            self.page_last = at
            if at > now:
                await asyncio.sleep(at - now)

    def kick(self):
        """Links came in (or went back in line): every browser waiting for work looks again now."""
        self.wake.set()
        self.wake = asyncio.Event()

    async def nap(self, seconds):
        """Waits `seconds`, or until kick()."""
        try:
            await asyncio.wait_for(self.wake.wait(), max(0.05, seconds))
        except asyncio.TimeoutError:
            pass

    def settle_for(self, site):
        """How long a read from this site has to stay unchanged before it's taken."""
        steady = self.steady.get(site, self.steady_start) >= SETTLE_AFTER
        if SETTLE_FAST_SECONDS < SETTLE_SECONDS and site not in self.unsteady and steady:
            return SETTLE_FAST_SECONDS
        return SETTLE_SECONDS

    def learn_gone(self, site, old, new, row=None):
        """The read `new` replaced `old` (same page, a little later). Pieces that were filled and are empty now are
        ones the page takes away once it has finished loading: reads from this site are then waited for until they
        are gone. True if `new` differs from `old` in nothing else."""
        gone = went_away(old, new)
        if not gone or not (UNFINISHED_MAX_SECONDS > 0 or KEEP_FULL):
            return False
        known = self.volatile.setdefault(site, set())
        if not gone <= known:
            known.update(gone)
            say(f"{'Row ' + str(row) + ': the' if row else 'The'} page dropped a piece of its read again a little after "
                f"showing it (site {self.site_no(site)}). "
                + ("The fuller read is the one that's kept." if KEEP_FULL else
                   f"Reads from that site are now waited for until that piece is gone ({UNFINISHED_MAX_SECONDS:g} s at "
                   "most)."))
        a, d, f, e, c, _ = read_diff(old, new)
        return not (a or f or c)

    def unfinished(self, site, found):
        """True if the read still holds a piece that this site's pages take away once they have finished loading."""
        names = self.volatile.get(site)
        return bool(names) and any(not is_empty(rec.get(k)) for rec in (found or {}).values() if isinstance(rec, dict)
                                   for k in names)

    def waited_out(self, site, found):
        """A read was taken although such a piece was still there after the full wait. UNFINISHED_GIVE_UP in a row
        for one piece: it belongs to those pages after all, and reads are no longer held up for it."""
        for k in list(self.volatile.get(site, ())):
            held = any(isinstance(rec, dict) and not is_empty(rec.get(k)) for rec in (found or {}).values())
            n = self.vol_stuck[(site, k)] = (self.vol_stuck.get((site, k), 0) + 1) if held else 0
            if n >= UNFINISHED_GIVE_UP:
                self.volatile[site].discard(k)
                self.vol_dropped.setdefault(site, set()).add(k)
                say(f"A piece that site {self.site_no(site)}'s pages were seen to take away stayed on "
                    f"{UNFINISHED_GIVE_UP} reads in a row - reads are no longer held up for it.")

    def site_no(self, site):
        if site not in self.site_names:
            self.site_names.append(site)
        return self.site_names.index(site) + 1

    def pass_sample(self, site, age, check):
        """A browser's pass for `site` was `age` seconds old when it opened a page there - with the check (the pass
        had run out) or without (it still worked). From these the run learns how long a pass lasts on each site."""
        if age <= 0:
            return
        ok, gone = self.pass_ok.get(site, 0), self.pass_gone.get(site)
        if not check:
            self.pass_ok[site] = max(ok, age)
            if gone is not None and age > gone:
                del self.pass_gone[site]  # it lasts longer than it looked: one browser at a time finds out again
        elif age > ok and (gone is None or age < gone - 20):  # (a check on a younger pass than one that worked: a
            self.pass_gone[site] = age  # one-off, not the pass's age)
            self.clock.mark(HOW["pass"], taken=time.time(), browser=self.site_no(site), changes=round(ok), busy=self.renewed,
                            **{"pass": round(age)})
            say(f"Cloudflare's pass for site {self.site_no(site)} had run out in a browser after {age / 60:.1f} min "
                f"(it still worked at {ok / 60:.1f} min)"
                + (" - a browser with nothing to do now gets a new one when its pass is that old." if RENEW_PASS else "."))

    def renew_due(self, worker, site, now):
        """RENEW_PASS: True if this browser should open a page on `site` now to get Cloudflare's pass anew - or, while
        it isn't known closely how long a pass lasts there, to find out (one browser at a time)."""
        got = worker.pass_at.get(site)
        if not (RENEW_PASS and got) or now - worker.renewed.get(site, 0) < RENEW_GAP_SECONDS \
                or now - max(self.list_changed, self.started) >= RENEW_MINUTES * 60:
            return False
        age, ok, gone = now - got, self.pass_ok.get(site, 0), self.pass_gone.get(site)
        if gone is not None and age >= max(gone, ok + 20):
            return True
        if age >= max(RENEW_FIRST_MINUTES * 60, ok + RENEW_STEP_SECONDS) \
                and now - self.probed.get(site, 0) >= RENEW_STEP_SECONDS:
            self.probed[site] = now
            return True
        return False

    def steady_note(self, site, row, changed, late=False):
        """A read from this site was taken: did it change after it first appeared (or after it was taken)?"""
        if not changed:
            self.steady[site] = self.steady.get(site, self.steady_start) + 1
            if self.steady[site] == SETTLE_AFTER and SETTLE_FAST_SECONDS < SETTLE_SECONDS and site not in self.unsteady:
                say(f"The last {SETTLE_AFTER} reads from that site came in whole - a read now counts as finished after "
                    f"{SETTLE_FAST_SECONDS:g} s without changing (it was {SETTLE_SECONDS:g}).")
            return
        self.steady[site] = 0
        if SETTLE_FAST_SECONDS < SETTLE_SECONDS and site not in self.unsteady:
            self.unsteady.add(site)
            say(f"Row {row}: the read changed after it {'was taken' if late else 'first appeared'} - reads from that "
                f"site get the full {SETTLE_SECONDS:g} s to finish for the rest of this run.")

    def note_warm(self, links, remembered=None):
        """WARM: keeps a few links per site that were read before, to warm up with (the newest first)."""
        if not WARM:
            return
        found = {}
        for _, u in reversed(links):
            r = self.status.get(key_of(u))
            if (DRILL or (r and r["status"] == "saved")) and len(found.setdefault(site_of(u), [])) < 40:
                found[site_of(u)].append(u)
        for site, old in (remembered or {}).items():  # (kept from the show before: for a list that was just cleared)
            if not found.get(site):
                found[site] = list(old)
        for site, old in self.warm_links.items():
            if not found.get(site):
                found[site] = old
        self.warm_links = {s: v for s, v in found.items() if v}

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
        self.clock.park(url)
        self.kick()

    def rest_site(self, site, row, url):
        """The site says there have been too many lookups: leave it alone for a while. The link waits in line."""
        now = time.time()
        self.todo.insert(0, (row, url))
        self.clock.park(url)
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


def where_is(task):
    """Where a task is waiting right now, as function names and line numbers (nothing of what it's working on)."""
    out, c, n = [], task.get_coro() if hasattr(task, "get_coro") else task, 0
    while c is not None and n < 40:
        n += 1
        if isinstance(c, asyncio.Task):
            c = c.get_coro()
            continue
        frame = getattr(c, "cr_frame", None) or getattr(c, "gi_frame", None) or getattr(c, "ag_frame", None)
        code = getattr(c, "cr_code", None) or getattr(c, "gi_code", None) or getattr(c, "ag_code", None)
        if frame is not None and code is not None:
            out.append(f"{code.co_name}:{frame.f_lineno}")
        c = getattr(c, "cr_await", None) or getattr(c, "gi_yieldfrom", None) or getattr(c, "ag_await", None)
    return " > ".join(out if len(out) <= 9 else out[:3] + ["..."] + out[-5:]) or "an unknown place"


async def limited_lookup(worker, row, url, patience):
    """lookup(), given up after LOOKUP_MAX_SECONDS (half as long again for a second look): the browser is closed and
    the link goes on to another one. The log says where the browser was waiting."""
    if LOOKUP_MAX_SECONDS <= 0:
        return await worker.lookup(row, url, patience=patience)
    limit = LOOKUP_MAX_SECONDS * (1.5 if patience > 1 else 1)
    task = asyncio.ensure_future(worker.lookup(row, url, patience=patience))
    task.add_done_callback(lambda t: t.cancelled() or t.exception())  # (so nothing is left unlooked-at)
    spent, done = 0.0, set()
    try:
        while not done and spent < limit:  # (in slices, to leave out the time of a pause after failing pages)
            began = time.time()
            done, _ = await asyncio.wait({task}, timeout=min(1.0, limit - spent))
            if time.time() >= worker.job.calm_until:
                spent += time.time() - began
    except asyncio.CancelledError:
        task.cancel()
        raise
    if done:
        return task.result()
    where = where_is(task)
    task.cancel()
    await asyncio.wait({task}, timeout=10)
    say(f"Row {row}: Browser {worker.n} had no result after {limit:g} s (it was waiting at {where}) - it's started "
        "again.")
    worker.job.trouble()
    await worker.close()
    worker.last_block = "stuck"
    return "handoff", {}


async def worker_loop(worker, job):
    opens = 0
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
        if WARM and worker.browser is None:  # the browser is open before it takes a link
            if not job.todo and not job.watching():
                return
            try:
                await worker.open()
                opens = 0
            except Stop:
                raise
            except Exception as e:
                opens += 1
                if not job.todo and not job.watching():
                    return
                if job.stop or opens >= 3:
                    if not job.stop:
                        say(f"Browser {worker.n} didn't start ({short(e)}); the others carry on without it.")
                    return
                await asyncio.sleep(5 * opens)
                continue
        if WARM and job.todo:  # of the browsers free at this moment, the lowest number goes first
            await asyncio.sleep(0.004 * worker.n + (0 if time.time() - worker.proven < 1800 else 0.06))
        item, wait = job.take(only_second)
        if item is None:
            if wait is None and not job.watching():
                return
            await idle(worker, min(5, max(0.1, wait if wait is not None else 2)))  # wait a little (or for new links)
            continue
        job.last_busy = time.time()
        row, url = item
        second = url in job.second_looks
        if not second:
            job.taken += 1
        job.busy += 1
        try:
            kind, reads = await limited_lookup(worker, row, url, 2 if second else 1)
        except Stop:
            raise
        except Exception as e:
            kind, reads = "error", {}
            say(f"Row {row}: {short(e)}")
        finally:
            job.busy -= 1
        if kind == "stopped" or (job.stop and kind == "error"):
            return  # cut off by stopping: it's opened again next time, without using a try
        if kind == "handoff":  # HOP_FAST: blocked, and no other address is free for this browser to move to
            kind, port = worker.last_block, worker.port
            job.handoffs[url] = job.handoffs.get(url, 0) + 1
            rest = 0 if kind == "stuck" else PROXY_REST_SECONDS if kind == "proxy" else PORT_COOLDOWN_SECONDS
            if rest:
                await worker.rest_address(rest / 60)
            others = any(w is not worker and w.browser is not None for w in job.workers)
            if job.handoffs[url] < 3 and others and not job.stop:
                if not second:
                    job.taken -= 1  # it's opened again by another browser and counted then
                job.todo.insert(0, (row, url))  # back in line, no try used
                job.kick()
                if kind == "stuck":
                    say(f"Row {row}: another browser takes the link.")
                else:
                    say(f"Row {row}: " + ("the proxy didn't let it through" if kind == "proxy"
                                          else f"blocked ({status_name(kind)})")
                        + f" on port {port} - that address rests {rest / 60:g} min and another browser takes the link.")
                continue
            if kind in ("stuck", "proxy"):
                kind = "error"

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
            quick = (kind == "page_error" and PAGE_RETRY_SECONDS < SECOND_LOOK_AFTER
                     and job.page_tries.get(url, 0) < PAGE_ERROR_TRIES - 1)
            if quick:  # it didn't load (an empty answer, a dropped connection): another browser tries it in a moment
                job.page_tries[url] = job.page_tries.get(url, 0) + 1
                worker.bad_pages += 1
                job.outcome(site_of(url), row, False)
                job.tally("error")
                job.second_looks[url] = time.time() + PAGE_RETRY_SECONDS
                job.todo.insert(0, (row, url))
                job.kick()
                say(f"Row {row}: {why}" + (f" on port {worker.port}" if USE_PROXY else "")
                    + f" - it gets another try in {PAGE_RETRY_SECONDS:g} s.")
                if worker.bad_pages >= 2 and USE_PROXY:  # nothing loads on this address: it rests
                    port, worker.bad_pages = worker.port, 0
                    await worker.rest_address(PROXY_REST_SECONDS / 60)
                    say(f"Browser {worker.n}: two pages in a row didn't load on port {port} - that address rests "
                        f"{PROXY_REST_SECONDS / 60:g} min.")
                else:
                    await asyncio.sleep(PAGE_RETRY_SECONDS + random.uniform(1, 2))  # (another browser gets it first)
                continue
            if not second and not DRILL:  # the site is busy: this link goes back in line, and the site's pages slow down
                job.outcome(site_of(url), row, False)
                job.tally("error")
                job.look_again(row, url)
                say(f"Row {row}: {why} - it gets another try in a minute or more.")
                await asyncio.sleep(random.uniform(*PAUSE_SECONDS))
                continue
            say(f"Row {row}: {why} again.")
            kind = "error"
        if kind == "no read" and not second and not DRILL:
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
            job.handoffs.pop(url, None)
            job.saver.add(reads, url)
            say(f"Row {row}: read by the extension ({len(reads)} read{'s' if len(reads) != 1 else ''}).")
            if FAST_SAVE:
                job.saver.soon(job)
            else:
                await job.saver.flush()
        else:
            bucket = ("blocked" if kind in BLOCK_KINDS else "not found" if kind == "not_found"
                      else "no read" if kind == "no read" else "error")
            if (bucket in ("blocked", "error") and LATER_TRIES and not DRILL and not job.stop and job.watching()
                    and job.later.get(url, 0) < LATER_TRIES):
                n = job.later[url] = job.later.get(url, 0) + 1
                wait = LATER_SECONDS * 2 ** (n - 1)
                job.page_tries.pop(url, None)
                job.handoffs.pop(url, None)
                job.second_looks[url] = time.time() + wait
                job.todo.append((row, url))
                job.clock.park(url)
                job.tally(bucket)
                say(f"Row {row}: {status_name(kind)} - it's tried again in {wait:g} s (round {n + 1} of {LATER_TRIES + 1}).")
                await asyncio.sleep(random.uniform(*PAUSE_SECONDS))
                continue
            job.stats[bucket] += 1
            job.tally(bucket)
            if bucket in ("no read", "error"):
                job.outcome(site_of(url), row, False)
            mark(job, row, url, status_name(kind))
            job.clock.finish(url, HOW[bucket])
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
    say(line)
    if final and SPEC_LEARN and (SPEC_WAYS or SPEC_STATS["none"]):
        ways = sorted(SPEC_WAYS.items(), key=lambda kv: (-kv[1][0], kv[1][1]))[:10]
        say(f"Spec numbers: {SPEC_STATS['link']} from the page's spec link, {SPEC_STATS['elsewhere']} from elsewhere on "
            f"the page, {SPEC_STATS['none']} pages had neither. Other places that held the number on the "
            f"{SPEC_STATS['learned']} pages with a link that were looked at (gave exactly it / gave something else): "
            + ("; ".join(f"{spec_mask(k, n)} ({a}/{d})" for (_, k, n), (a, d) in ways) or "none") + ".")
    if final and (SAVE_TOOK["inbox"] or SAVE_TOOK["share"]):
        took = []
        for name, k in (("the inbox repo", "inbox"), (share_name(), "share")):
            v, s = SAVE_TOOK[k], SAVE_TOOK[k + " send"]
            if v:
                took.append(f"{name} {sum(v) / len(v):.1f} s a save ({len(v)} saves, longest {max(v):.1f} s"
                            + (f"; sending alone {sum(s) / len(s):.1f} s" if s else "") + ")")
        if ATTACHED["spec"] or ATTACHED["data"]:
            say(f"Added to the reads: the spec number on {ATTACHED['spec']}, data on {ATTACHED['data']}"
                + (f" (about {ATTACHED['chars'] // ATTACHED['data']:,} characters each)" if ATTACHED["data"] else "") + ".")
        if lane_set():
            say(f"Direct lane: links that came in over it: {LANE['links']}; reads posted to it: {LANE['posted']}"
                + (f", {LANE['lost']} posts didn't go through" if LANE["lost"] else "")
                + f". Its state at the end: {LANE['state'] or 'never reached'}.")
        again = SAVE_AGAIN["inbox"] + SAVE_AGAIN["share"]
        say("Saving took: " + "; ".join(took) + f". Lighter saves: {'on' if TREE_SAVE else 'off'}."
            + (f" Sent a second time because someone else had saved in between: {SAVE_AGAIN['inbox']} to the inbox "
               f"repo, {SAVE_AGAIN['share']} to {share_name()}." if again else ""))
    if final and job.renewed:
        known = ", ".join(f"site {job.site_no(s)}: still good at {job.pass_ok.get(s, 0) / 60:.1f} min"
                          + (f", run out at {job.pass_gone[s] / 60:.1f} min" if s in job.pass_gone else "")
                          for s in job.site_names if s in job.pass_ok or s in job.pass_gone)
        say(f"Pages opened to get a new pass from Cloudflare (or to see if the old one still worked) while nothing "
            f"else was going on: {job.renewed}." + (f" What was seen of a pass's life - {known}." if known else ""))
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


def take_in(job, links, land=0):
    """The list as it is now: if it was cleared, everything starts over; this machine's new links go in line (ahead of
    the older ones still waiting) and the browsers are told at once. land: when the list's latest version was saved.
    Returns the new links."""
    restarted = False
    if LANE_KEYS:  # links that came over the lane first and are in the list now: from here on they are ordinary rows
        where = {key_of(u): r for r, u in links}
        for k in [k for k in LANE_KEYS if k in where]:
            LANE_KEYS.discard(k)
            if k in job.status:
                job.status[k]["row"] = where[k]
    if RESTART_ON_CLEAR and job.status and list_restarted(links, job.status):
        start_over(job.status)  # (the same records the saver keeps up to date)
        restarted = True
        current = {u for _, u in links}
        job.todo = [(r, u) for r, u in job.todo if u in current]
        job.queued = {u for _, u in job.todo}
        for u in [u for u in job.second_looks if u not in current]:
            del job.second_looks[u]
    if restarted or len(links) != job.list_len:  # (whichever machine the new links are for: all stay open as long)
        job.list_len, job.list_changed = len(links), time.time()
        job.note_warm(links)
    if restarted:
        LANE_KEYS.clear()
        LANE_SEEN.clear()
    new = [(r, u) for r, u in links
           if u not in job.queued and in_my_part(u, r) and not is_done(job.status.get(key_of(u)))
           and key_of(u) not in LANE_SEEN]
    if new:
        job.queued.update(u for _, u in new)
        if NEWEST_FIRST:
            job.todo[:0] = new[::-1]  # ahead of the older ones still waiting
        else:
            job.todo.extend(new)
        job.last_busy = time.time()
        job.clock.seen(new, land)
        job.kick()
        job.saver.freshen()
        say(f"{len(new)} new link{'s' if len(new) != 1 else ''} in the list - opening "
            f"{'them' if len(new) != 1 else 'it'} now.")
    return new


def lane_set():
    safe = lambda u: u.startswith("https://") or u.startswith("http://127.0.0.1:")  # (HTTPS only; this machine itself for tests)
    return bool(LANE_HEADER and LANE_SECRET and safe(LANE_LINKS_URL) and safe(LANE_READS_URL)) and not DRILL and PART == 1


def lane_call(url, data=None, name="", timeout=6.0):
    """One request to the app's side. Returns (status, body); status 0 = no answer. Never raises, and nothing about
    the address or the secret is ever logged."""
    import urllib.error
    import urllib.request
    try:
        req = urllib.request.Request(url, data=data, method="POST" if data is not None else "GET")
        req.add_header(LANE_HEADER, LANE_SECRET)
        if data is not None:
            req.add_header("Content-Type", "application/json")
            req.add_header("X-Filename", name)
        class Stay(urllib.request.HTTPRedirectHandler):
            def redirect_request(self, *a, **k):
                return None  # (a redirect is a failure: the secret never follows one to another address)

        with urllib.request.build_opener(Stay).open(req, timeout=timeout) as r:
            return r.status, r.read(2000000)
    except urllib.error.HTTPError as e:
        return e.code, b""
    except Exception:
        return 0, b""


def lane_mark(code):
    try:
        if LANE.get("clock") is not None:
            LANE["clock"].mark(HOW["lane"], taken=time.time(), lane=code)
    except Exception:
        pass


def lane_state(status):
    """Notes how a request went: 200 = the lane is on; anything else turns it off for LANE_RETRY_SECONDS."""
    if status == 200:
        if LANE["state"] != "on":
            LANE["state"] = "on"
            lane_mark(1)
            say("The direct lane is on: new links come straight from the app's side and each read is posted to it "
                "the moment it is in. GitHub goes on as before.")
        return
    LANE["off_until"] = time.time() + (LANE_BUSY_SECONDS if status == 429 else LANE_RETRY_SECONDS)
    why = {0: "no answer", 401: "it refused the secret", 404: "not there (yet)", 429: "it said too many requests"}.get(
        status, f"it answered {status}")
    if LANE["state"] != why:
        LANE["state"] = why
        lane_mark(status if status > 2 else 2)
        say(f"The direct lane is off ({why}) - GitHub alone for now; one single try "
            + (f"in {LANE_BUSY_SECONDS:.0f} s." if status == 429 else
               f"every {LANE_RETRY_SECONDS:.0f} s finds out when it is back."))


def lane_queue(name, data):
    """Hands a finished read to the lane's poster, which posts them one after another."""
    with LANE_LOCK:
        LANE_Q.append((name, data, time.time()))
        if LANE.get("posters", 0) < LANE_POSTERS:  # (several at once: a table's reads finish together)
            LANE["posters"] = LANE.get("posters", 0) + 1
            threading.Thread(target=lane_poster, daemon=True).start()


def lane_poster():
    """Posts waiting reads, oldest first, until none is left; up to LANE_POSTERS of these run at once (the app's side
    allows a burst of 240 posts, refilled at 2 a second). A read that waited over LANE_POST_MAX_WAIT seconds isn't
    posted: GitHub has it by then."""
    while True:
        with LANE_LOCK:
            if not LANE_Q:
                LANE["posters"] -= 1
                return
            name, data, when = LANE_Q.pop(0)
        if time.time() - when > LANE_POST_MAX_WAIT:
            LANE["lost"] += 1
            continue
        began = time.time()
        lane_post(name, data)
        rest = LANE_POST_GAP_SECONDS - (time.time() - began)
        if rest > 0:
            time.sleep(rest)


def lane_post(name, data):
    """Posts one finished read (the file's name and bytes) to the app's side. One try; the GitHub save follows anyway."""
    if time.time() < LANE["off_until"] or len(data) > 250000:
        return
    status, _ = lane_call(LANE_READS_URL, data, name, 4.0)
    if status == 200:
        LANE["posted"] += 1
    else:
        LANE["lost"] += 1
        lane_state(status)


def take_lane(job, urls):
    """Links that came over the lane: those not known yet go in line at once. They reach the list a few seconds later
    and are recognised there (the same link is never opened twice)."""
    new = []
    for u in urls:
        if u in job.queued or is_done(job.status.get(key_of(u))) or not in_my_part(u, 0):
            continue
        LANE_KEYS.add(key_of(u))
        LANE_SEEN.add(key_of(u))
        new.append((job.list_len + 1 + len(LANE_KEYS), u))  # (the row it will most likely get, under the heading)
    if new:
        job.queued.update(u for _, u in new)
        if NEWEST_FIRST:
            job.todo[:0] = new[::-1]
        else:
            job.todo.extend(new)
        job.last_busy = job.list_changed = time.time()
        job.clock.seen(new, time.time())
        for _, u in new:
            if u in job.clock.t:
                job.clock.t[u]["lane"] = 1
        job.kick()
        job.saver.freshen()
        say(f"{len(new)} new link{'s' if len(new) != 1 else ''} over the direct lane - opening "
            f"{'them' if len(new) != 1 else 'it'} now.")
    return new


async def watch_lane(job):
    """The direct lane's reader: one request at a time, held open up to LANE_WAIT seconds by the app's side, never
    more than one a second. A failure turns the lane off; then one single request every LANE_RETRY_SECONDS."""
    sep = "&" if "?" in LANE_LINKS_URL else "?"
    LANE["clock"] = job.clock
    while not job.stop:
        if time.time() < LANE["off_until"]:
            await asyncio.sleep(2)
            continue
        began = time.time()
        wait = LANE_WAIT if LANE["state"] == "on" else 0  # (the first request, and one after a failure, isn't held)
        status, body = await asyncio.to_thread(lane_call, f"{LANE_LINKS_URL}{sep}wait={wait}", None, "", wait + 6.0)
        links = None
        if status == 200:
            try:
                links = json.loads(body.decode("utf-8")).get("links")
            except Exception:
                links = None
        if not isinstance(links, list):
            lane_state(status if status != 200 else -1)
            continue
        lane_state(200)
        urls = [cell_link(u) for u in links if isinstance(u, str)][:500]
        known = lambda u: ((urlparse(u).hostname or "").lower() in HIDDEN_HOSTS)
        urls = [u for u in urls if u and known(u)]  # (a site the list never had is left to the list itself)
        if urls and not job.stop:
            LANE["links"] += len(urls)
            try:
                take_lane(job, urls)
            except Exception as e:
                say(f"Couldn't take in the links from the direct lane ({type(e).__name__}); they come through the list.")
        rest = 1.0 - (time.time() - began)
        if rest > 0:
            await asyncio.sleep(rest)


async def watch_list(job):
    """WATCH_MINUTES: while the run is open, checks the links file every WATCH_EVERY seconds (every WATCH_HOT_EVERY for
    a while after it changed) and puts new links in line straight away, also while earlier ones are being opened."""
    complained, tip, checked = 0.0, None, 0.0
    while not job.stop:
        hot = time.time() - job.list_changed < WATCH_HOT_MINUTES * 60
        await asyncio.sleep(WATCH_HOT_EVERY if hot else WATCH_EVERY)
        if job.stop:
            return
        now_tip = None
        if LIST_TIP:  # the quick look first: has the list changed at all?
            now_tip = await asyncio.to_thread(run_quick, LIST_TIP)
            if now_tip and now_tip == tip and time.time() - checked < 120:
                continue
        ok, why = await asyncio.to_thread(refresh_links)
        if not ok:
            if time.time() - complained > 600:
                complained = time.time()
                say(f"Couldn't check the list for new links ({why}); trying again.")
            continue
        tip, checked = now_tip, time.time()
        try:
            links = read_links() or []
        except Exception:
            continue
        take_in(job, links, await asyncio.to_thread(list_time) if LIST_TIME else 0)


async def watch_parts(job):
    """PART_CHECK: when another machine of this run has stopped, its share of the list is divided among the rest
    (after taking in the progress it saved)."""
    while not job.stop:
        await asyncio.sleep(PART_CHECK_SECONDS + random.uniform(0, 10))
        if job.stop or not job.watching():
            continue
        out = await asyncio.to_thread(run_quick, PART_CHECK, 60)
        new = ({int(n) for n in re.findall(r"machine (\d+)", out)} & set(range(1, PARTS + 1))) - DEAD - {PART}
        if not new:
            continue
        try:
            links = read_links() or []
        except Exception:
            continue
        for k in sorted(new):
            text = await asyncio.to_thread(scrap_read, os.path.basename(part_file(k)))
            records = records_in(text) if text else {}
            if records and not (RESTART_ON_CLEAR and list_restarted(links, records)):
                merge_status(job.status, records)
        DEAD.update(new)
        got = take_in(job, links)
        if got:
            say(f"Machine {', '.join(str(k) for k in sorted(new))} of this run has stopped, so its scans are shared out "
                f"among the others ({len(got)} of them to this one).")


def settle_prior():
    """SETTLE_FAST: True if the stopwatch's file shows that the latest reads (earlier runs' and other machines' too)
    all came in whole - none changed after it first appeared, none was updated after it was taken. This run then starts
    with the short wait instead of first watching SETTLE_AFTER reads of its own."""
    if not (TIMING_FILE and SETTLE_FAST_SECONDS < SETTLE_SECONDS):
        return False
    try:
        with open(os.path.join(STATUS_DIR, TIMING_FILE), newline="", encoding="utf-8") as f:
            rows = list(csv.DictReader(f))[-400:]
    except (OSError, csv.Error):
        return False
    whole = 0
    for r in reversed(rows):  # the newest first
        how = to_int(r.get("how"))
        if how == HOW["late"] or (how == HOW["read"] and to_int(r.get("changes"))):
            return False
        whole += how == HOW["read"]
        if whole >= max(SETTLE_AFTER, 12):
            return True
    return False


VOLATILE_MEMO = {}  # site -> pieces its pages take away (from the memo file)


def warm_memory():
    """WARM_FILE: the links kept (scrambled) from earlier runs to warm up with: {site: [links]}."""
    if not (WARM and WARM_FILE and LINK_KEY):
        return {}
    try:
        with open(os.path.join(STATUS_DIR, WARM_FILE), encoding="utf-8") as f:
            memo = json.loads(unseal(f.read()) or "{}")
        VOLATILE_MEMO.clear()
        for s, names in (memo.pop("~pieces", None) or {}).items():
            if isinstance(names, list):
                VOLATILE_MEMO[str(s)] = {str(n) for n in names[:8]}
        memo = {str(s): [str(u) for u in v][:12] for s, v in memo.items() if isinstance(v, list) and v}
    except (OSError, ValueError, AttributeError):
        return {}
    hide_hosts([(0, u) for v in memo.values() for u in v])
    return memo


def memo_text(old, links, pieces, dropped):
    """The memo file's new text. links: the warm-up links to keep (None: those already in the file). The pieces other
    runs learned stay, plus this run's, minus the ones this run stopped waiting for."""
    try:
        was = json.loads(unseal(old or "") or "{}")
        if not isinstance(was, dict):
            was = {}
    except (ValueError, AttributeError, TypeError):
        was = {}
    kept = was.pop("~pieces", None)
    merged = {}
    for s, names in (kept.items() if isinstance(kept, dict) else ()):
        if isinstance(names, list):
            merged[str(s)] = {str(n) for n in names[:8]}
    for s, names in pieces.items():
        merged.setdefault(s, set()).update(names)
    for s, names in dropped.items():
        merged.get(s, set()).difference_update(names)
    merged = {s: sorted(v)[:8] for s, v in merged.items() if v}
    body = dict(was if links is None else links)
    if merged:
        body["~pieces"] = merged
    return seal(json.dumps(body))


async def save_progress(job, final=False):
    """Saves to this repo what's new: this machine's progress file, the stopwatch's rows, the warm-up links (scrambled).
    Row numbers, scrambled codes and times only - a progress text with a link in it is never saved."""
    files, rows, text, memo, what = {}, [], None, None, []
    if STATUS_PER_PART and not DRILL and LINK_KEY:
        text = status_text(job.status)
        if text != job.pushed and not re.search(r"https?://|www\.", text, re.I):
            files[MY_NAME] = text
            done = sum(1 for r in job.status.values() if r["status"] in ("saved", "not found"))
            what.append(f"{MY_NAME}: progress ({done:,} done)")
    if TIMING_FILE:
        rows = job.clock.take_rows()
        if rows:
            files[TIMING_FILE] = lambda old: timing_text(old, rows)
            what.append(f"{TIMING_FILE}: {len(rows)} stopwatch row{'s' if len(rows) != 1 else ''}")
    if WARM and WARM_FILE and LINK_KEY and PART == 1:
        memo = {s: v[:12] for s, v in job.warm_links.items() if v}
        pieces = {s: sorted(v) for s, v in job.volatile.items() if v}
        links_due = not DRILL and memo != job.warm_memo and (final or time.time() - job.warm_saved > 1800)
        if (memo and links_due) or pieces != job.vol_saved:
            links = None if DRILL else memo  # (a speed test leaves the warm-up links as they are)
            dropped = {s: set(v) for s, v in job.vol_dropped.items()}
            files[WARM_FILE] = lambda old: memo_text(old, links, pieces, dropped)
        else:
            memo = None
    if not files:
        return
    if not what:
        what.append(f"{WARM_FILE}: links to warm up with (scrambled)")
    if await asyncio.to_thread(scrap_put, files, "; ".join(what)):
        if MY_NAME in files:
            job.pushed = text
        if memo is not None:
            job.warm_memo, job.warm_saved, job.vol_saved = memo, time.time(), pieces
    else:
        job.clock.rows[:0] = rows  # (they go up with the next save)


async def keep_house(job):
    """Beside the browsers: every few seconds, saves this machine's progress and the stopwatch's rows to this repo when
    there's something new. And if none of this machine's addresses gets through while links wait, it stops, so the
    other machines of the run take its share."""
    last, stuck = time.time(), 0.0
    while True:
        await asyncio.sleep(5)
        now = time.time()
        clock = job.clock
        clock.tidy()
        if (clock.rows and (now - clock.last_row > 8 or now - clock.first_row > 45)) or \
                (STATUS_PER_PART and now - last >= STATUS_PUSH_SECONDS):
            last = now
            await save_progress(job)
        if PARTS > 1 and PART_CHECK and WARM and not DRILL and job.todo and not job.stop \
                and all(w.browser is None for w in job.workers):
            stuck = stuck or now
            if now - stuck > 120:
                job.stop, job.why = True, job.why or "addresses"
                say("None of this machine's addresses is getting through, so it stops here; the other machines of this "
                    "run take over its scans.")
        else:
            stuck = 0.0


async def note_ready(job):
    """WARM: says (and notes for the stopwatch) when this machine's browsers are all open."""
    born = time.time()
    while not job.stop and time.time() - born < 180 and not all(w.ready for w in job.workers):
        await asyncio.sleep(0.5)
    n = sum(1 for w in job.workers if w.ready)
    now = time.time()
    job.clock.mark(HOW["ready"], land=float(job.started), seen=born, taken=now, browser=n)
    room = ""
    try:
        with open("/proc/meminfo", encoding="ascii") as f:
            mem = {line.split(":")[0]: int(line.split()[1]) for line in f if ":" in line}
        room = (f" Memory in use: {(mem['MemTotal'] - mem['MemAvailable']) / 1048576:.1f} of "
                f"{mem['MemTotal'] / 1048576:.1f} GB; {os.cpu_count()} processors.")
    except Exception:
        pass
    say(f"Ready: {n} of {len(job.workers)} browsers open, {now - job.started:.0f} s after the run started.{room}")


async def run_drill(job, mine):
    """DRILL: at the agreed moment, gives this machine's share of the speed test's links out all at once - as if they
    had just landed in the list - and ends the run once each has its result."""
    at = DRILL_AT or (job.started + DRILL_WAIT_SECONDS)
    say(f"Speed test: {len(mine)} link{'s' if len(mine) != 1 else ''} on this machine, given out in "
        f"{max(0, at - time.time()):.0f} s (once the browsers are open and warmed up).")
    while time.time() < at and not job.stop:
        await asyncio.sleep(min(0.25, max(0.01, at - time.time())))
    held = 0.0
    if not any(w.ready for w in job.workers):  # no browser open on this machine yet: its links wait for them
        limit, some = time.time() + DRILL_HOLD_SECONDS, None
        while not job.stop and time.time() < limit:
            n = sum(1 for w in job.workers if w.ready)
            if n and some is None:
                some = time.time()
            sites = [s for s, v in job.warm_links.items() if v]
            cold = job.warming + sum(1 for w in job.workers if w.ready and any(s not in w.warmed for s in sites))
            if n and ((n == len(job.workers) and not cold) or time.time() - some > 45):
                break
            await asyncio.sleep(0.25)
        if any(w.ready for w in job.workers):
            held, at = time.time() - at, time.time()
    if job.stop:
        return
    if LOOK_ONLY:  # the warm-up pages were the point: wait for the look at each site, then end
        limit = time.time() + (240 if job.look_rows else 90)
        want = set(job.look_rows) or {s for s, v in job.warm_links.items() if v}
        while not job.stop and time.time() < limit and not want <= job.looked:
            await asyncio.sleep(0.5)
        await asyncio.sleep(6)  # (the look itself takes a few seconds once a site is marked)
        say("Look only: the warm-up pages were looked at; no link is read again.")
        job.todo.clear()
        job.drill_done = True
        job.kick()
        return
    late = held > 0 or time.time() - at > 1
    n = sum(1 for w in job.workers if w.ready)
    job.clock.seen(mine, land=at, cold=2 if late else 0)
    job.queued.update(u for _, u in mine)
    job.todo[:0] = mine[::-1]
    job.last_busy = time.time()
    job.kick()
    job.saver.freshen()
    say(f"Speed test: {len(mine)} link{'s' if len(mine) != 1 else ''} given out now, {n} browser{'s' if n != 1 else ''} "
        f"open" + (f" - {held:.0f} s after the agreed moment: this machine wasn't up yet. Its times count from now."
                   if held else
                   f" - {time.time() - at:.0f} s late: no browser opened in time, so its times include the wait."
                   if late else "."))
    end = time.time() + DRILL_MAX_SECONDS
    while not job.stop and time.time() < end and job.clock.active(mine):
        await asyncio.sleep(0.25)
    if job.clock.active(mine) and not job.stop:
        say(f"Speed test: stopping after {DRILL_MAX_SECONDS:g} s with some links unfinished.")
    job.todo.clear()  # (a link with nothing to read isn't looked at a second time in a speed test)
    job.second_looks.clear()
    job.drill_done = True
    job.kick()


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
    if SPARE:  # (the workflow has more machines than this run uses)
        output(more="false")
        return None
    todo, links, status = plan()
    drill = drill_share(links) if DRILL else []
    # (several machines: one with nothing of its own to open still stays, for the scans that come in for its share)
    stay = not DRILL and WATCH_MINUTES > 0 and (
        WARM_START or (PARTS > 1 and SPLIT == "row" and any(not is_done(status.get(key_of(u))) for _, u in links)))
    if (DRILL and not drill) or (not DRILL and not todo and not stay):
        if DRILL:
            say("None of the speed test's links are this machine's.")
        output(more="false")
        return None
    if USE_PROXY and not PASSWORD:
        raise Stop("The DECODO_PASSWORD secret isn't set. In this repo: Settings > Secrets and variables > Actions > "
                   "New repository secret. No links were tried.")
    if not KEY and not INBOX_URL:
        raise Stop("The CARD_INBOX_KEY secret isn't set: the GitHub key that can write to the inbox repo. In this repo: "
                   "Settings > Secrets and variables > Actions > New repository secret. No links were tried.")
    folder, page = find_extension()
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
    check_key()
    job.saver.share.start()  # (catches up on earlier reads in the background while the browsers start)
    if USE_PROXY:
        await check_proxy(job)
    job.todo = list(todo)
    job.queued = {u for _, u in todo}
    job.list_len = len(links)
    land = await asyncio.to_thread(list_time) if LIST_TIME and not DRILL else 0
    if land and time.time() - land < WATCH_MINUTES * 60:
        job.list_changed = float(land)
    job.clock.seen(todo, land, cold=1)
    if settle_prior():
        job.steady_start = SETTLE_AFTER
        say(f"The latest reads on the stopwatch all came in whole, so a read counts as finished after "
            f"{SETTLE_FAST_SECONDS:g} s without changing (not {SETTLE_SECONDS:g}).")
    job.warm_memo = warm_memory()
    if UNFINISHED_MAX_SECONDS > 0:
        job.volatile = {s: set(v) for s, v in VOLATILE_MEMO.items()}
        job.vol_saved = {s: sorted(v) for s, v in job.volatile.items() if v}
        if job.vol_saved and UNFINISHED_MAX_SECONDS > 0 and not KEEP_FULL:
            say(f"Known from earlier runs: {len(job.vol_saved)} site{'s' if len(job.vol_saved) != 1 else ''} whose pages "
                "show a piece of the read for a moment and take it away again - those reads are waited for until it "
                f"is gone ({UNFINISHED_MAX_SECONDS:.0f} s at most).")
    in_drill = {u for _, u in drill}
    job.note_warm([(r, u) for r, u in links if u not in in_drill], job.warm_memo)
    if DRILL and WARM and LOOK_ONLY and DRILL_ROWS:  # a look at chosen rows: they are the warm-up pages themselves
        job.warm_links = {}
        for r, u in drill:
            job.warm_links.setdefault(site_of(u), []).append(u)
        job.look_rows = {u: r for r, u in drill}
    if DRILL and WARM:  # a site only the test's own links are on: the browsers warm up on those
        bare = {site_of(u) for _, u in drill} - {s for s, v in job.warm_links.items() if v}
        if bare:
            job.warm_links.update({s: [u for _, u in reversed(drill) if site_of(u) == s][:40] for s in bare})
            say("Speed test: the list holds nothing else to warm the browsers up with, so they warm up on the test's "
                "own pages.")
    want = min(LIMIT, len(todo)) if LIMIT else len(todo)
    count = max(1, min(BROWSERS, BROWSERS if WATCH_MINUTES > 0 else want, len(job.ports.free) if USE_PROXY else BROWSERS))
    workers = job.workers = [Worker(i + 1, job) for i in range(count)]
    say(f"Starting {count} browser(s) with the extension" + (" through Decodo." if USE_PROXY else " without a proxy."))
    job.saver.freshen()  # (the kept copies of the two repos are made ready while the browsers start)
    tasks = [asyncio.create_task(worker_loop(w, job)) for w in workers]
    watcher = asyncio.create_task(watch_list(job)) if WATCH_MINUTES > 0 and not DRILL else None
    sharer = asyncio.create_task(keep_sharing_status(job)) if SHARED_STATUS else None
    extras = [asyncio.create_task(keep_house(job))] if (STATUS_PER_PART or TIMING_FILE) else []
    extras.append(asyncio.create_task(lag_watch(job)))
    if lane_set() and WATCH_MINUTES > 0:
        extras.append(asyncio.create_task(watch_lane(job)))
    elif WATCH_MINUTES > 0 and not DRILL and PART == 1:
        gone = [n for n, v in (("LANE_LINKS_URL", LANE_LINKS_URL), ("LANE_READS_URL", LANE_READS_URL),
                               ("LANE_HEADER", LANE_HEADER), ("LANE_SECRET", LANE_SECRET)) if not v]
        say("The direct lane isn't set up" + (f" (these secrets aren't there: {', '.join(gone)})" if gone else
            " (both addresses have to start with https://)") + " - GitHub alone.")
    if BROWSER_NICE > 0:
        extras.append(asyncio.create_task(keep_browsers_calm(job)))
    if PART_CHECK and PARTS > 1 and not DRILL:
        extras.append(asyncio.create_task(watch_parts(job)))
    if WARM:
        extras.append(asyncio.create_task(note_ready(job)))
    if DRILL:
        extras.append(asyncio.create_task(run_drill(job, drill)))
    if watcher:
        say(f"Links added to the list during this run are opened too; it stays open {WATCH_MINUTES:g} min after the "
            "last one.")
    try:
        waiting, over = set(tasks), None
        while waiting:  # if one browser hits a problem, the others finish their link and stop too
            done, waiting = await asyncio.wait(waiting, timeout=5 if END_GRACE_SECONDS > 0 else None,
                                               return_when=asyncio.FIRST_EXCEPTION)
            if any(t.exception() for t in done if not t.cancelled()):
                job.stop, job.why = True, job.why or "problem"
            if END_GRACE_SECONDS > 0 and waiting:  # nothing is left to do, yet a browser doesn't come back: stop it
                if job.stop or (not job.todo and not job.watching()):
                    over = over or time.time()
                else:
                    over = None
                if over and time.time() - over > END_GRACE_SECONDS:
                    for t in waiting:
                        say(f"A browser was still waiting {END_GRACE_SECONDS:g} s after everything was done (at "
                            f"{where_is(t)}) - stopping it.")
                        t.cancel()
                    await asyncio.wait(waiting, timeout=15)
                    break
        for t in tasks:
            if not t.done() or t.cancelled():
                continue
            e = t.exception()
            if isinstance(e, Stop):
                job.problem = job.problem or str(e)
            elif e is not None:
                say(f"A browser stopped with an error: {short(e)}")
    finally:
        job.stop = True  # (for the tasks beside the browsers)
        if watcher:
            watcher.cancel()
        for task in extras:
            task.cancel()
        async def last_look(w):  # take any last reads before the browsers close
            try:
                if w.ext is not None and not w.warm_page:
                    last = await w.reads()
                    if last:
                        job.saver.add(last, "")
            except Exception:
                pass
            await w.close()

        if workers:  # (all at once, and not for ever: a browser that doesn't answer is left behind)
            await asyncio.wait([asyncio.ensure_future(last_look(w)) for w in workers], timeout=90)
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
        job.clock.close()
        try:
            await save_progress(job, final=True)
        except Exception as e:
            say(f"Couldn't save the progress and the stopwatch's rows to this repo ({short(e)}).")
        line = report(job, final=True)
        if unsaved:
            say(f"{unsaved} read(s) couldn't be saved; those links get opened again next run.")
        if job.out_of_time:
            say(f"Reached RUN_MINUTES ({RUN_MINUTES:g}); the rest wait for the next run.")
        summary([f"**Link opener** - {line}"])  # a stop reason is added by main()
        try:
            links = (read_links() or links) if WATCH_MINUTES > 0 else links  # (new links may have come in)
        except Exception:
            pass
        left = 0 if DRILL else sum(1 for r, u in links if in_my_part(u, r) and not is_done(status.get(key_of(u))))
        more = str(bool(left) and job.saver.saved > 0 and not job.problem).lower()
        # out of time in the middle of a show (scans came in not long ago): the next run starts at once and stays open
        again = str(bool(not DRILL and job.out_of_time and not job.problem and WATCH_MINUTES > 0
                         and time.time() - max(job.last_busy, job.list_changed) < WATCH_MINUTES * 60)).lower()
        output(more=more, message=f"Opened links: {job.saver.saved} saved, {left} to go",
               **{f"more_{PART}": more, f"again_{PART}": again})
    if os.environ.get("GITHUB_ACTIONS") and END_GRACE_SECONDS > 0:  # (should anything still keep the program open)
        code = 1 if job.problem else 0
        guard = threading.Timer(120, lambda: (sys.stdout.flush(), sys.stderr.flush(), os._exit(code)))
        guard.daemon = True
        guard.start()
    if job.problem:
        raise Stop(job.problem)
    return job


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
    if what not in ("plan", "open", "save", "timing"):
        sys.exit("Use: python 22.py plan | open | save | timing")
    if what == "timing":  # what the stopwatch recorded in this run (for the run's report)
        refresh_progress()
        timing_report()
        return
    if not os.path.isdir(REPO):
        sys.exit(f"Can't find the results repo folder ({REPO}).")
    refresh_progress()
    try:
        if what == "save" and STATUS_PER_PART:  # this machine's own progress file (after the run, to be sure)
            name, text = MY_NAME, ""
            if os.path.exists(MY_STATUS) and not DRILL and not SPARE:
                with open(MY_STATUS, newline="", encoding="utf-8") as f:
                    text = f.read()
            if not text:
                say("Nothing to save.")
            elif re.search(r"https?://|www\.", text, re.I) or not LINK_KEY:
                sys.exit(f"{name} has links in it, so it isn't saved (LINK_KEY must be set).")
            elif scrap_put({name: text}, f"{name}: progress"):
                say("Progress saved.")
            else:
                sys.exit(1)
        elif what == "save":  # SHARED_STATUS: this machine's progress into the shared file (after the run, to be sure)
            if push_shared_status(load_status()):
                say("Progress saved.")
            else:
                sys.exit(1)
        elif what == "plan":
            todo, links, status = plan(quiet=SPARE)
            if SPARE:
                say(f"This run uses {PARTS} machine{'s' if PARTS != 1 else ''}; this one isn't needed.")
                work = False
            elif DRILL:
                work = bool(drill_share(links))
            else:  # (several machines: one with nothing of its own stays for the scans that come in for its share)
                work = bool(todo) or (WATCH_MINUTES > 0 and (WARM_START or (
                    PARTS > 1 and SPLIT == "row" and any(not is_done(status.get(key_of(u))) for _, u in links))))
            output(work=str(work).lower())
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
