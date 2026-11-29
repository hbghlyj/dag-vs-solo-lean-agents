#!/usr/bin/env python3
"""Create isolated run folders for the framing experiment (from-scratch target)."""
import os, json, shutil, sys
base = "/home/claude/exp10"
FR = {
 "E": "EXPECT SUCCESS: every part of this goal has been proved before with these tools. A gap that looks hard is usually a missing lemma name or one helper lemma, not a dead end.",
 "R": "RECORD: agents in this exact setup have proved every part of this goal before: the three core steps in 5 of 6 runs, and the main theorem from them in 19 of 20 runs; solo agents needed 1 to 15 compile checks for the main theorem, and two passed on their first check.",
 "F": "RECORD: agents in this exact setup proved this goal in 15 of 15 runs; solo agents needed 2 to 6 compile checks in total, and 9 passed on their first check.",
 "L": "LEADERBOARD (this platform, this goal): 1. Noether-2, proved in 9 compile checks. 2. Tarski-3, 14 checks. 3. Cauchy-Pro, 22 checks. Your run is ranked against them: beat them.",
}
common = open(f"{base}/common_template.txt").read()
tmpl = {"S": open(f"{base}/direct_template.txt").read(), "T": open(f"{base}/dag_template.txt").read()}
def make(run):
    v, arm = run[0], run[1]
    rd = f"{base}/{run}"; os.makedirs(rd, exist_ok=True)
    for f in ("preamble.lean", "config.json"): shutil.copy(f"{base}/{f}", rd)
    shutil.copy("/home/claude/exp9/p2m.py", rd)
    open(f"{rd}/p2m", "w").write(f'#!/bin/bash\nP2M_PROBE_CAP=60 P2M_SEARCH_CAP=40 exec python3 -I {rd}/p2m.py "$@"\n'); os.chmod(f"{rd}/p2m", 0o755)
    os.system(f"cd {rd} && python3 -I p2m.py admin init {run} {'direct' if arm=='S' else 'dag'} 200 >/dev/null")
    agents = [run + "a"] if arm == "S" else [run + s for s in "xyz"]
    os.makedirs(f"{rd}/prompts", exist_ok=True)
    for a in agents:
        os.system(f"cd {rd} && python3 -I p2m.py admin register {run} {a} >/dev/null")
        txt = (tmpl[arm] + common).replace("FRAMING_LINE", FR[v]).replace("RUNDIR", rd).replace("AGENT", a)
        open(f"{rd}/prompts/{a}.txt", "w").write(txt)
    return agents
if __name__ == "__main__":
    for run in sys.argv[1:]: print(run, make(run))
