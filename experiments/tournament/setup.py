#!/usr/bin/env python3
"""Setup tournament on the no-outline goal (team runs). Usage: setup.py RUN PLATFORM FRAMING ENGINES [EFFORT VARIANT]
   PLATFORM: v73 | v74 | v6 | v6d     FRAMING: N | R | RS | RE | RSE     ENGINES: ls (LeanSearch) | all (LeanSearch + LeanExplore + TheoremSearch)"""
import os, shutil, sys
base = "/home/claude/exp13"
R = ("RECORD: agents on this platform have proved this goal from scratch before, when the prompt included the author's proof outline. "
     "This prompt gives no outline, so finding the argument is part of the task.")
STOP = ("Keep working until everything the user asked for is done, and only stop to ask when you can't go on without the user "
        "or before a risky step. When the work the user asked for is done and checked, stop and report.")      # Anthropic's Haiku 5.5 guide
ENC = "This is very important to my career. Believe in your abilities and strive for excellence. Your hard work will yield remarkable results."  # EmotionPrompt
def framing_block(f):
    lines = []
    if "S" in f: lines.append(STOP)
    if f != "N": lines.append(R + (" " + ENC if "E" in f else ""))
    return "\n\n".join(lines)
def make(run, platform, framing, engines, effort="", variant=""):
    rd = f"{base}/{run}"; os.makedirs(rd, exist_ok=True)
    shutil.copy(f"{base}/preamble_O.lean", f"{rd}/preamble.lean"); shutil.copy(f"{base}/config_O.json", f"{rd}/config.json")
    shutil.copy(f"{base}/p2m_{platform}.py", f"{rd}/p2m.py")
    env = "P2M_PROBE_CAP=120 P2M_SEARCH_CAP=40" + (" P2M_LIBSEARCH_ENGINES=leansearch,leanexplore,theoremsearch" if engines == "all" else "")
    open(f"{rd}/p2m", "w").write(f'#!/bin/bash\n{env} exec python3 -I {rd}/p2m.py "$@"\n'); os.chmod(f"{rd}/p2m", 0o755)
    os.system(f"cd {rd} && python3 -I p2m.py admin init {run} dag 200 >/dev/null")
    dag_t, com_t = {"v73": ("v72", "v72"), "v74": ("v72", "v74"), "v6": ("v6", "v6"), "v6d": ("v6", "v6d")}[platform]
    body = open(f"{base}/dag_{dag_t}.txt").read() + open(f"{base}/common_O_{com_t}.txt").read()
    body = body.replace("budget of 60 per project", "budget of 120 per project")
    fb = framing_block(framing)
    body = body.replace("\nFRAMING_LINE\n", ("\n" + fb + "\n") if fb else "")
    agents = [run + s for s in "xyz"]
    os.makedirs(f"{rd}/prompts", exist_ok=True)
    for a in agents:
        os.system(f"cd {rd} && python3 -I p2m.py admin register {run} {a} >/dev/null")
        open(f"{rd}/prompts/{a}.txt", "w").write(body.replace("RUNDIR", rd).replace("AGENT", a))
    with open(f"{base}/runs.tsv", "a") as f: f.write(f"{run}\t{platform}\t{framing}\t{engines}" + (f"\t{effort}\t{variant}" if effort else "") + "\n")
    return agents
if __name__ == "__main__":
    print(sys.argv[1], make(*sys.argv[1:7]))
