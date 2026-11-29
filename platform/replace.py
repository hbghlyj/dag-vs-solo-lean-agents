#!/usr/bin/env python3
"""replace.py RUN OLD NEW : release OLD's claim, register NEW, write NEW's prompt with a restart note."""
import sys, subprocess
run, old, new = sys.argv[1:4]
d = f"/home/claude/exp10/{run}"
r = subprocess.run(["python3", "-I", "p2m.py", "release", "--agent", old], cwd=d, capture_output=True, text=True); print(r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr.strip()[-200:])
subprocess.run(["python3", "-I", "p2m.py", "admin", "register", run, new], cwd=d, capture_output=True)
src = open(f"{d}/prompts/{old}.txt").read().split("\n\nRESTART NOTE:")[0].replace(old, new)
if run[1] == "S":
    note = (f"\n\nRESTART NOTE: you replace agent {old} on this run, which stopped early without verifying the goal. Read the lessons in `status` first; "
            "earlier agents' files are in work/ (you may read them). Stopping early is not allowed: submit real attempts with `prove`, fix the errors "
            "the checker reports, and keep going until the goal is verified or your checks are used up.\n")
else:
    note = (f"\n\nRESTART NOTE: you replace agent {old} on this run, which stopped early. Read the lessons in `status` first; "
            "earlier agents' files are in work/ (you may read them). Stopping early is not allowed: keep running `next` until it says DONE, "
            "and submit real attempts with `prove` or `sketch`.\n")
open(f"{d}/prompts/{new}.txt", "w").write(src + note); print("prompt", new, "ok")
