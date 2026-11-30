#!/usr/bin/env python3
"""Create a project folder for a team of agents proving your own Lean 4 + Mathlib theorem(s).

Usage:
  python3 new_project.py DIR --config CONFIG.json --preamble PREAMBLE.lean [options]

Options:
  --agents N        number of worker agents to start with (default 3)
  --goal-text TEXT  a plain-language description of the goal for the prompt (default: the "desc" fields of CONFIG)
  --record TEXT     an optional line on what earlier runs achieved on this goal; leave it out if there is none
  --checks N        compile checks for the whole project (default 200)
  --probes N        probes for the whole project (default 120)
  --searches N      library searches for the whole project (default 40)

It copies p2m.py, CONFIG and PREAMBLE into DIR, writes DIR/p2m (the command agents run, with the budgets set),
creates the project, registers agents a1..aN, and writes one prompt per agent to DIR/prompts/<agent>.txt.
DIR/launch.txt holds the one-line instruction to give each agent.
"""
import argparse, json, os, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))

def write_prompt(rundir, agent, n_agents, goal_text, record, checks, probes, searches):
    t = open(f"{HERE}/worker_prompt.txt").read()
    rec = f"\nRECORD: {record}\n" if record else ""
    for k, v in {"{AGENT}": agent, "{RUNDIR}": rundir, "{N_AGENTS}": str(n_agents), "{GOAL_TEXT}": goal_text, "{RECORD}": rec,
                 "{CHECKS}": str(checks), "{PROBES}": str(probes), "{SEARCHES}": str(searches), "{CLAIM_CHECKS}": "10"}.items():
        t = t.replace(k, v)
    os.makedirs(f"{rundir}/prompts", exist_ok=True)
    open(f"{rundir}/prompts/{agent}.txt", "w").write(t)

def launch_line(rundir, agent):
    return (f"You are agent {agent}. Read {rundir}/prompts/{agent}.txt with the Read tool and follow it exactly; it is your full task. "
            f"Rules: use only the Bash, Read, Write and Edit tools; never use any tool whose name starts with `mcp__`; "
            f"never spawn agents or use the web; never read or touch anything outside {rundir}.")

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir"); ap.add_argument("--config", required=True); ap.add_argument("--preamble", required=True)
    ap.add_argument("--agents", type=int, default=3); ap.add_argument("--goal-text"); ap.add_argument("--record")
    ap.add_argument("--checks", type=int, default=200); ap.add_argument("--probes", type=int, default=120); ap.add_argument("--searches", type=int, default=40)
    ap.add_argument("--backend", choices=["axle", "kimina"], default="axle",
                    help="where compile checks run: AXLE (cloud, default) or a self-hosted Kimina Lean Server")
    ap.add_argument("--kimina-url", default="http://localhost:8000",
                    help="the Kimina server's address (with --backend kimina); an API key, if any, comes from P2M_KIMINA_API_KEY in your environment")
    a = ap.parse_args()
    rundir = os.path.abspath(a.dir); name = os.path.basename(rundir)
    if os.path.exists(f"{rundir}/runs"): sys.exit(f"{rundir} already holds a project.")
    cfg = json.load(open(a.config))
    if not cfg.get("roots"): sys.exit("CONFIG needs a non-empty \"roots\" list of {\"name\", \"type\", \"desc\"}.")
    os.makedirs(rundir, exist_ok=True)
    shutil.copy(f"{HERE}/p2m.py", f"{rundir}/p2m.py"); shutil.copy(a.config, f"{rundir}/config.json"); shutil.copy(a.preamble, f"{rundir}/preamble.lean")
    be = f" P2M_BACKEND=kimina P2M_KIMINA_URL={a.kimina_url}" if a.backend == "kimina" else ""
    open(f"{rundir}/p2m", "w").write(f'#!/bin/bash\nP2M_PROBE_CAP={a.probes} P2M_SEARCH_CAP={a.searches}{be} exec python3 -I {rundir}/p2m.py "$@"\n')
    os.chmod(f"{rundir}/p2m", 0o755)
    subprocess.run([f"{rundir}/p2m", "admin", "init", name, "dag", str(a.checks)], check=True, capture_output=True)
    goal_text = a.goal_text or " ".join(r.get("desc") or r["name"] for r in cfg["roots"])
    agents = [f"a{i}" for i in range(1, a.agents + 1)]
    for ag in agents:
        subprocess.run([f"{rundir}/p2m", "admin", "register", name, ag], check=True, capture_output=True)
        write_prompt(rundir, ag, a.agents, goal_text, a.record, a.checks, a.probes, a.searches)
    json.dump({"goal_text": goal_text, "record": a.record, "agents": a.agents, "checks": a.checks, "probes": a.probes, "searches": a.searches},
              open(f"{rundir}/project.json", "w"), indent=1)
    open(f"{rundir}/launch.txt", "w").write("\n\n".join(launch_line(rundir, ag) for ag in agents) + "\n")
    print(f"Project {name} ready in {rundir} with agents {', '.join(agents)}.\nGive each agent its line from {rundir}/launch.txt.")

if __name__ == "__main__":
    main()
