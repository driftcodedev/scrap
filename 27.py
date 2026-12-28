"""
27.py - signs one of your accounts in for the CL run on GitHub (23.yml). You sign in yourself, by hand, in a browser
window on this Mac; this only opens the window on the right address and saves the result, locked.

Why it's needed: the CL run opens its pages as a signed-in account, from a browser on GitHub's machines that starts
out empty every night. So the signed-in session is made here once and handed to it.

What happens when you press Run (the triangle in VS Code):
  1. A browser window opens. It's a new, empty browser (not your own Chrome), and it goes out through that
     account's own Decodo address - the same one the CL run uses - so the site sees the account at one address only.
  2. In that window, go to the site and sign in to the account the way you always do (password, a Google button, a
     code by email - whatever the site asks). Nothing you type is seen or kept by this program.
  3. When you're signed in, come back to VS Code, click in the terminal at the bottom and press Return.
  4. The signed-in session - that one site's cookies and saved storage, nothing of any other site - is locked with
     a key of its own and saved to scan-results as cl-session/<account>.txt. The window closes and nothing of it is
     left on this Mac. Without that key the saved file can't be read by anyone.
From then on the CL run uses it, and saves it again each night as the site renews it, so normally this is done once
per account. If the site ever signs the account out, the CL run stops for the night, says so, and waits until you
run this again.

Files in your home folder that it uses:
  - decodo-isp-password.txt   the ISP plan's proxy password (you have it already)
  - scan-results-key.txt      the key you saved as the SCAN_RESULTS_KEY secret (the one that can write to scan-results)
  - cl-session-key.txt        the key the sign-in is locked with. You don't make this one: the first time, 27.py makes
                              it, saves it here, and walks you through adding the same text to GitHub as one new
                              secret, CL_SESSION_KEY (it's put on your clipboard for that, never shown). Keep the file:
                              it's the only copy you can read, since GitHub doesn't show a secret again.

While the CL run has an account, don't use that account in another browser (and stop the laptop's nightly run for
it): one account in two places at once is what sites notice. Don't sign out in the window either - just let it close.
"""

# ---------------- settings ----------------
ACCOUNT = 1  # the account you're signing in now: 1 or 2
ACCOUNT_PORTS = {1: "10050", 2: "10049"}  # each account's own Decodo address (the same as in 23.yml: don't change one
#                                           without the other)
USE_YOUR_CHROME = False  # True = use the Chrome installed on this Mac for the window (still new and empty, not your
#                          own profile). Try it only if the site won't let you sign in in the plain window.

PASSWORD_FILE = "~/decodo-isp-password.txt"  # the ISP plan's proxy password, only on this Mac
PROXY_HOST = "isp.decodo.com"
PROXY_USER = "spdtx2m9da"
SHARE_REPO = "driftcodedev/scan-results"  # the saved sign-in goes here, locked, as cl-session/<account>.txt
SHARE_KEY_FILE = "~/scan-results-key.txt"  # a GitHub key that can write to scan-results
SESSION_KEY_FILE = "~/cl-session-key.txt"  # the key the sign-in is locked with (made here the first time); the
#                                            CL_SESSION_KEY secret in scrap holds the same text
SECRET_PAGE = "https://github.com/driftcodedev/scrap/settings/secrets/actions/new"  # where that secret is added
CODE_REPO = "driftcodedev/scrap"  # where the latest 24.py comes from
FOLDER = "~/scrap-private"  # this Mac's working folder
# -------------------------------------------

import asyncio
import importlib.metadata
import importlib.util
import os
import secrets as token_maker
import shutil
import subprocess
import sys
import traceback
from datetime import datetime, timezone

HERE = os.path.dirname(os.path.abspath(__file__))
HOME_FOLDER = os.path.expanduser(FOLDER)
WORK = os.path.join(HOME_FOLDER, "cl-signin-work")
CODE_COPY = os.path.join(WORK, "scrap")
# (each of these can be changed from outside for testing; normally they're built from the settings above)
CODE_URL = os.environ.get("CODE_URL") or f"https://github.com/{CODE_REPO}.git"
PROXY_HOST = os.environ.get("TEST_PROXY_HOST") or PROXY_HOST
PROXY_USER = os.environ.get("TEST_PROXY_USER") or PROXY_USER
ACCOUNT = int(os.environ.get("TEST_ACCOUNT") or ACCOUNT)

opener = None  # 24.py, once loaded
secrets = []


class Problem(Exception):
    """Something to fix before it can carry on; the message says what."""


def hide(text):
    text = str(text)
    if opener is not None:
        return opener.mask(text)
    for s in secrets:
        text = text.replace(s, "[secret]")
    return text


def note(msg):
    print(f"[{datetime.now(timezone.utc):%H:%M:%S}] {hide(msg)}", flush=True)


def git(args, cwd=None, timeout=600):
    """Git with this Mac's own GitHub login (the keys in the files are only ever handed to 24.py)."""
    try:
        r = subprocess.run(["git"] + args, cwd=cwd, capture_output=True, text=True, timeout=timeout,
                           env=dict(os.environ, GIT_TERMINAL_PROMPT="0"), stdin=subprocess.DEVNULL)
    except (OSError, subprocess.TimeoutExpired) as e:
        return 1, str(e)
    return r.returncode, hide((r.stdout or "") + (r.stderr or ""))


def last_line(out):
    lines = [l.strip() for l in out.strip().splitlines() if l.strip()]
    return lines[-1][:150] if lines else "no details"


def read_file(path):
    path = os.path.expanduser(path)
    if not os.path.isfile(path):
        return ""
    with open(path, encoding="utf-8-sig") as f:
        return f.read().strip()


HOW_TO_SAVE = ("In TextEdit: New Document, Format > Make Plain Text, paste {what}, Cmd+S, name it {name}, press "
               "Shift+Cmd+H (your home folder) and Save. Then press Run again.")


def check_python():
    if sys.version_info < (3, 10):
        raise Problem(f"This Python is {sys.version.split()[0]}; it needs 3.10 or newer. In VS Code: Cmd+Shift+P -> "
                      "'Python: Select Interpreter' -> pick the same 3.10+ Python you used for 19.py, then Run again.")


def check_git():
    rc, _ = git(["--version"], timeout=120)
    if rc != 0:
        raise Problem("Git isn't set up on this Mac yet, and it's needed to save the sign-in. Run  xcode-select "
                      "--install  in Terminal, then press Run again.")


def check_scrapling():
    try:
        version = importlib.metadata.version("scrapling")
    except importlib.metadata.PackageNotFoundError:
        raise Problem("Scrapling isn't installed for this Python. Run 3.py first (it installs it), then press Run again.")
    if not version.startswith("0.5"):
        note(f"This was built for Scrapling 0.5, and this Python has {version}. If anything misbehaves, run 3.py again.")


def get_code():
    """The path of the newest 24.py available."""
    got = False
    if os.path.isdir(os.path.join(CODE_COPY, ".git")):
        rc, out = git(["fetch", "-q", "--depth", "1", "origin", "HEAD"], cwd=CODE_COPY)
        if rc == 0:
            rc, out = git(["reset", "-q", "--hard", "FETCH_HEAD"], cwd=CODE_COPY)
        got = rc == 0
    else:
        shutil.rmtree(CODE_COPY, ignore_errors=True)
        rc, out = git(["clone", "-q", "--depth", "1", CODE_URL, CODE_COPY])
        got = rc == 0
    latest, beside = os.path.join(CODE_COPY, "24.py"), os.path.join(HERE, "24.py")
    if got and os.path.isfile(latest):
        return latest
    for path in (latest, beside):
        if os.path.isfile(path):
            note("Couldn't get the latest 24.py from GitHub, so using " +
                 ("the copy from last time." if path == latest else "the 24.py next to 27.py."))
            return path
    raise Problem(f"Couldn't get 24.py from GitHub ({last_line(out)}), and there's no 24.py next to 27.py. Check the "
                  "internet connection and press Run again - or download 24.py from the scrap repo into the same "
                  "folder as 27.py.")


def load_opener(path):
    spec = importlib.util.spec_from_file_location("cl_opener", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    if not hasattr(mod, "sign_in"):
        raise Problem("The 24.py it found is an older version without the sign-in. Download the latest 24.py from the "
                      "scrap repo into the same folder as 27.py, then press Run again.")
    return mod


def clipboard(text):
    """Puts text on the clipboard (or clears it). False if this computer has no way to."""
    if not shutil.which("pbcopy"):
        return False
    try:
        subprocess.run(["pbcopy"], input=text.encode("utf-8"), timeout=20, check=True)
        return True
    except (OSError, subprocess.SubprocessError):
        return False


def session_key():
    """The key the sign-in is locked with. The first time, it's made here and you add the same text to GitHub as the
    CL_SESSION_KEY secret: it goes onto your clipboard for that and is never shown."""
    path, added = os.path.expanduser(SESSION_KEY_FILE), os.path.join(WORK, "key-added")
    key = read_file(SESSION_KEY_FILE)
    if key and os.path.isfile(added):
        return key
    if not key:
        key = token_maker.token_urlsafe(48)
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)  # (only you can read the file)
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(key + "\n")
        note(f"First time: a key to lock the sign-in with was made and saved in {SESSION_KEY_FILE}. Keep that file.")
    secrets.append(key)
    copied = clipboard(key)
    opened = False
    if not os.environ.get("TEST_NO_PAGE") and shutil.which("open"):
        opened = subprocess.run(["open", SECRET_PAGE], capture_output=True).returncode == 0
    note("One thing to do on GitHub, once: the CL run needs the same key, as a secret in scrap.")
    print("    1. " + ("GitHub's 'New secret' page for scrap is opening in your browser."
                       if opened else f"In your browser, open  {SECRET_PAGE}")
          + " (Or: scrap > Settings > Secrets and variables > Actions > New repository secret.)", flush=True)
    print("    2. In 'Name' type:  CL_SESSION_KEY", flush=True)
    print("    3. Click in 'Secret' and " + ("press Cmd+V (the key is on your clipboard)."
                                             if copied else f"paste the text of {SESSION_KEY_FILE} (open it in "
                                             "TextEdit, Cmd+A, Cmd+C).") + " Then click 'Add secret'.", flush=True)
    try:
        answer = input("\nWhen the secret is added, press Return here (or type q and Return to stop): ")
    except EOFError:
        raise Problem("This needs a terminal to wait for you in. In VS Code, run it with the triangle (Run Python File).")
    finally:
        if copied:
            clipboard("")  # (the key doesn't stay on the clipboard)
    if answer.strip().lower() in ("q", "quit", "cancel"):
        raise Problem("Stopped before the sign-in. Press Run again when you're ready; it picks up at this step.")
    with open(added, "w", encoding="utf-8") as f:
        f.write("the CL_SESSION_KEY secret was added\n")
    return key


def set_up():
    """Hands 24.py what it needs from the files on this Mac."""
    if ACCOUNT not in ACCOUNT_PORTS:
        raise Problem(f"ACCOUNT at the top of 27.py is {ACCOUNT}; it has to be one of {sorted(ACCOUNT_PORTS)}.")
    share_key = read_file(SHARE_KEY_FILE)
    if not share_key and not os.environ.get("SHARE_URL"):
        raise Problem(f"There's no {SHARE_KEY_FILE} yet. It must hold the key you saved as the SCAN_RESULTS_KEY secret "
                      "in scrap (the one that can write to scan-results). "
                      + HOW_TO_SAVE.format(what="just the key", name=os.path.basename(SHARE_KEY_FILE)))
    password = read_file(PASSWORD_FILE)
    if password.startswith(PROXY_HOST + ":") and password.count(":") >= 3:
        password = password.split(":", 3)[3]  # a whole copied endpoint line: host:port:username:password
    if not password:
        raise Problem(f"There's no proxy password in {PASSWORD_FILE} yet. "
                      + HOW_TO_SAVE.format(what="just the password", name=os.path.basename(PASSWORD_FILE)))
    secrets.extend(s for s in (share_key, password) if s)
    key = session_key()
    run_dir = os.path.join(WORK, "run")
    os.makedirs(run_dir, exist_ok=True)
    os.environ.update({
        "SESSION_KEY": key, "SESSION_KEY_WHERE": f"the key in {SESSION_KEY_FILE}",
        "SHARE_REPO": SHARE_REPO, "SHARE_KEY_WHERE": f"the key in {SHARE_KEY_FILE}",
        "DECODO_PASSWORD": password, "PROXY_HOST": PROXY_HOST, "PROXY_USER": PROXY_USER, "USE_PROXY": "true",
        "PROXY_PORTS": os.environ.get("TEST_PROXY_PORTS") or ACCOUNT_PORTS[ACCOUNT],
        "PART": str(ACCOUNT), "PARTS": str(max(ACCOUNT_PORTS)), "ACCOUNT_MODE": "true", "MATCH_TIMEZONE": "true",
        "HEADLESS": "false", "SIGNIN_HELPER": "27.py", "WORK_DIR": WORK, "REPO_DIR": run_dir,
        "STATUS_FILE": os.path.join(run_dir, "progress.csv"),
        "SIGNIN_REAL_CHROME": "true" if USE_YOUR_CHROME or os.environ.get("TEST_REAL_CHROME") else "false",
    })
    if share_key:
        os.environ["SHARE_KEY"] = share_key


def main():
    global opener
    os.makedirs(WORK, exist_ok=True)
    print(f"\n===== 27.py started, {datetime.now(timezone.utc):%Y-%m-%d %H:%M} UTC =====", flush=True)
    try:
        check_python()
        check_git()
        check_scrapling()
        code = get_code()
        set_up()
        opener = load_opener(code)
        opener.setup_logging()
        note(f"Signing in account {ACCOUNT}. A browser window opens in a moment (a new, empty one, on that account's "
             "own address).")
        try:
            done = asyncio.run(opener.sign_in())
        except opener.Stop as e:
            raise Problem(str(e).replace("the DECODO_PASSWORD secret and PROXY_USER in 23.yml",
                                         f"{PASSWORD_FILE} and PROXY_USER at the top of 27.py"))
        if done:
            note(f"Done. Account {ACCOUNT} is signed in for the CL run. If this is its first time, tell Claude, so the "
                 "run can be switched on with a short trial first.")
    except Problem as e:
        note(str(e))
        sys.exit(1)
    except KeyboardInterrupt:
        note("Stopped. Nothing was saved.")
    except Exception:
        print(hide(traceback.format_exc()), file=sys.stderr, flush=True)
        sys.exit(1)


if __name__ == "__main__":
    main()
