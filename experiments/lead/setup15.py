#!/usr/bin/env python3
"""Checked-doubts comparison on the no-outline goal. Usage: setup15.py RUN ARM   ARM: v9 (v7.4.2 + checked doubts) | base (v7.4.2)
Both arms: 4 workers, framing RS (stop rule + true record), LeanSearch only, probe budget 120, search budget 40,
no replacements, no lead, medium effort (set at launch)."""
import os, shutil, sys
base = "/home/claude/exp14"
R = ("RECORD: agents on this platform have proved this goal from scratch before, when the prompt included the author's proof outline. "
     "This prompt gives no outline, so finding the argument is part of the task.")
STOP = ("Keep working until everything the user asked for is done, and only stop to ask when you can't go on without the user "
        "or before a risky step. When the work the user asked for is done and checked, stop and report.")
FRAMING = STOP + "\n\n" + R
def make(run, arm):
    assert arm in ("v9", "base")
    rd = f"{base}/{run}"; os.makedirs(rd)
    shutil.copy(f"{base}/preamble_O.lean", f"{rd}/preamble.lean"); shutil.copy(f"{base}/config_O.json", f"{rd}/config.json")
    shutil.copy(f"{base}/p2m_{'v9' if arm == 'v9' else 'v742'}.py", f"{rd}/p2m.py")
    open(f"{rd}/p2m", "w").write(f'#!/bin/bash\nP2M_PROBE_CAP=120 P2M_SEARCH_CAP=40 exec python3 -I {rd}/p2m.py "$@"\n'); os.chmod(f"{rd}/p2m", 0o755)
    os.system(f"cd {rd} && python3 -I p2m.py admin init {run} dag 200 >/dev/null")
    com = open(f"{base}/common_O_{'v9' if arm == 'v9' else 'v74'}.txt").read()
    dag = open(f"{base}/dag_{'v9' if arm == 'v9' else 'v72'}.txt").read()
    assert dag.count("one of 3 agents working together") == 1
    dag = dag.replace("one of 3 agents working together", "one of 4 agents working together")
    body = (dag + com).replace("budget of 60 per project", "budget of 120 per project").replace("\nFRAMING_LINE\n", "\n" + FRAMING + "\n")
    assert "FRAMING_LINE" not in body and "budget of 60" not in body
    assert ("disprove <node> <file>" in body) == (arm == "v9")
    os.makedirs(f"{rd}/prompts", exist_ok=True)
    agents = [run + s for s in "xyzw"]
    for a in agents:
        os.makedirs(f"{rd}/work/{a}", exist_ok=True)
        os.system(f"cd {rd} && python3 -I p2m.py admin register {run} {a} >/dev/null")
        open(f"{rd}/prompts/{a}.txt", "w").write(body.replace("RUNDIR", rd).replace("AGENT", a))
    with open(f"{base}/runs.tsv", "a") as f: f.write(f"{run}\t{arm}\t{' '.join(agents)}\n")
    return agents
if __name__ == "__main__":
    print(sys.argv[1], make(sys.argv[1], sys.argv[2]))
