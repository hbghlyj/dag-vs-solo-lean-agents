#!/usr/bin/env python3
"""Replace an agent that stopped before the goal was verified.

Usage: python3 replace_agent.py DIR OLD NEW     (for example: replace_agent.py myproj a2 a4)

Releases OLD's claim, registers NEW, writes DIR/prompts/NEW.txt (OLD's prompt plus a restart note),
and prints the line to give the new agent.
"""
import json, os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from new_project import write_prompt, launch_line

rundir, old, new = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3]
name = os.path.basename(rundir); p = json.load(open(f"{rundir}/project.json"))
subprocess.run([f"{rundir}/p2m", "release", "--agent", old], capture_output=True)
subprocess.run([f"{rundir}/p2m", "admin", "register", name, new], check=True, capture_output=True)
write_prompt(rundir, new, p["agents"], p["goal_text"], p["record"], p["checks"], p["probes"], p["searches"])
note = (f"\nRESTART NOTE: you replace agent {old}, which stopped early. Read the lessons and doubts in `status` first; "
        "`next` shows what earlier agents left on each node, including checkpoints: start from them. Earlier agents' files are in work/ "
        "(you may read them). Stopping early is not allowed: keep running `next` until it says DONE.\n")
with open(f"{rundir}/prompts/{new}.txt", "a") as f: f.write(note)
print(launch_line(rundir, new))
