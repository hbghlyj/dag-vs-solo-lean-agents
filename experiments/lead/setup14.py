#!/usr/bin/env python3
"""Lead-agent comparison on the no-outline goal. Usage: setup14.py RUN ARM   ARM: lead (v8: 3 workers + a lead) | ctrl (v7.4.1: 4 workers)
Both arms: framing RS (stop rule + true record), LeanSearch only, probe budget 120, search budget 40, no replacements, medium effort (set at launch)."""
import os, shutil, sys
base = "/home/claude/exp14"
R = ("RECORD: agents on this platform have proved this goal from scratch before, when the prompt included the author's proof outline. "
     "This prompt gives no outline, so finding the argument is part of the task.")
STOP = ("Keep working until everything the user asked for is done, and only stop to ask when you can't go on without the user "
        "or before a risky step. When the work the user asked for is done and checked, stop and report.")
FRAMING = STOP + "\n\n" + R
def make(run, arm):
    rd = f"{base}/{run}"; os.makedirs(rd, exist_ok=True)
    shutil.copy(f"{base}/preamble_O.lean", f"{rd}/preamble.lean"); shutil.copy(f"{base}/config_O.json", f"{rd}/config.json")
    shutil.copy(f"{base}/p2m_{'v8' if arm == 'lead' else 'v741'}.py", f"{rd}/p2m.py")
    open(f"{rd}/p2m", "w").write(f'#!/bin/bash\nP2M_PROBE_CAP=120 P2M_SEARCH_CAP=40 exec python3 -I {rd}/p2m.py "$@"\n'); os.chmod(f"{rd}/p2m", 0o755)
    os.system(f"cd {rd} && python3 -I p2m.py admin init {run} dag 200 >/dev/null")
    com = open(f"{base}/common_O_{'v8' if arm == 'lead' else 'v74'}.txt").read()
    dag = open(f"{base}/dag_v72.txt").read()
    if arm == "lead":
        dag = dag.replace("one of 3 agents working together on one Lean 4 + Mathlib project on a small Prove2Me-style platform. There is no central plan: run `next` to be given the most urgent work.",
                          "one of 3 worker agents on one Lean 4 + Mathlib project on a small Prove2Me-style platform. A LEAD agent (it does not prove) checks doubts and posts guidance; run `next` to be given the most urgent work.")
    else:
        dag = dag.replace("one of 3 agents working together", "one of 4 agents working together")
    assert "LEAD agent" in dag or arm == "ctrl"
    body = (dag + com).replace("budget of 60 per project", "budget of 120 per project").replace("\nFRAMING_LINE\n", "\n" + FRAMING + "\n")
    os.makedirs(f"{rd}/prompts", exist_ok=True)
    workers = [run + s for s in ("xyz" if arm == "lead" else "xyzw")]
    for a in workers:
        os.system(f"cd {rd} && python3 -I p2m.py admin register {run} {a} >/dev/null")
        open(f"{rd}/prompts/{a}.txt", "w").write(body.replace("RUNDIR", rd).replace("AGENT", a))
    agents = list(workers)
    if arm == "lead":
        lead = run + "L"
        os.system(f"cd {rd} && python3 -I p2m.py admin register-lead {run} {lead} >/dev/null")
        goal = com[com.index("THE GOAL (node [0]): ") + len("THE GOAL (node [0]): "):com.index("\n\nCOMMIT RULE")]
        lp = open(f"{base}/lead_O_v8.txt").read().replace("GOAL_TEXT", goal).replace("\nFRAMING_LINE\n", "\n" + FRAMING + "\n")
        open(f"{rd}/prompts/{lead}.txt", "w").write(lp.replace("RUNDIR", rd).replace("AGENT", lead))
        agents.append(lead)
    with open(f"{base}/runs.tsv", "a") as f: f.write(f"{run}\t{arm}\t{' '.join(agents)}\n")
    return agents
if __name__ == "__main__":
    print(sys.argv[1], make(sys.argv[1], sys.argv[2]))
