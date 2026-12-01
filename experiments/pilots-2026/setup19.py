#!/usr/bin/env python3
"""Framing pilot on K4: framing R (resolution only, modeled on the prompt OpenAI published for the unit-distance problem)
against framing S (Anthropic's stop rule, as in every earlier pilot). Platform v9.3, probe budget 120, search budget 40,
200 checks, no replacements, Haiku at medium effort (set at launch), general-purpose agents with the launch rules (r4).
Team arm: 4 workers (team S control: T01, T02 from setup18). Solo arm: one agent in direct mode.
Framing R replaces the stop rule only; the budget paragraph ("Do not stop early ...") is the same in both arms.
Usage: setup19.py RUN team|solo S|R"""
import os, shutil, sys
from setup17 import STOP, SOLO_DOUBT
from setup18 import GOAL, TAIL_K4, DECLS_LINE, make as make_team_S

base = "/home/claude/exp14"
_FAILS = ("These are known ways earlier runs failed: agents stopping with most checks unused while the goal was open; "
          "{lem} that drop a hypothesis {who}, which makes them false (check that each lemma states every hypothesis it needs); "
          "and agents re-proving facts that Mathlib already has (search first). Keep working until the goal is verified or the "
          "project budget is exhausted; when the goal is verified, stop and report.")
FRAMING_R_TEAM = ("WHAT COUNTS: only the goal, node [0], verified by the platform. Partial progress does not count. A sketch whose lemmas "
                  "are still open, a checkpoint that lists gaps, a lemma off the goal's path, a lesson and a doubt are not results in "
                  "themselves, and none of them is a reason to stop; nodes on the goal's path count only through the goal they help "
                  "verify. " + _FAILS.format(lem="sketched lemmas", who="of the node they split"))
FRAMING_R_SOLO = ("WHAT COUNTS: only a complete proof of the goal, node [0], verified by the platform. Partial progress does not count. "
                  "A proof with a remaining gap, a checkpoint that lists gaps, a lemma proved on the way and a lesson are not results, "
                  "and none of them is a reason to stop. " + _FAILS.format(lem="lemmas", who="they need"))


def make_team(run, framing):
    workers = make_team_S(run, "K4", "p2m_v93.py")
    if framing == "R":
        for a in workers:
            p = f"{base}/{run}/prompts/{a}.txt"; s = open(p).read()
            assert s.count(STOP) == 1
            open(p, "w").write(s.replace(STOP, FRAMING_R_TEAM))
    lines = open(f"{base}/runs.tsv").read().rstrip("\n").split("\n")
    assert lines[-1].startswith(run + "\t")
    lines[-1] = lines[-1].replace("\tteam-v93-K4\t", f"\tteam-v93-K4-{framing}\t")
    open(f"{base}/runs.tsv", "w").write("\n".join(lines) + "\n")
    return workers


def make_solo(run, framing):
    rd = f"{base}/{run}"; os.makedirs(rd)
    shutil.copy(f"{base}/contr/preamble_K4.lean", f"{rd}/preamble.lean")
    shutil.copy(f"{base}/contr/config_K4.json", f"{rd}/config.json")
    shutil.copy(f"{base}/p2m_v93.py", f"{rd}/p2m.py")
    open(f"{rd}/p2m", "w").write(f'#!/bin/bash\nP2M_PROBE_CAP=120 P2M_SEARCH_CAP=40 exec python3 -I {rd}/p2m.py "$@"\n'); os.chmod(f"{rd}/p2m", 0o755)
    os.system(f"cd {rd} && python3 -I p2m.py admin init {run} direct 200 >/dev/null")
    head = open("/home/claude/exp11/direct_template.txt").read()
    com = open(f"{base}/common_O_v91.txt").read()
    i, j = com.index("THE GOAL (node [0]): "), com.index("\n\nCOMMIT RULE")
    com = com[:i] + GOAL["K4"] + TAIL_K4 + com[j:]
    k = com.index("IF YOU THINK A STATEMENT CANNOT BE PROVED"); l = com.index("\n", k)
    com = com[:k] + SOLO_DOUBT + com[l:]
    body = (head.rstrip("\n") + "\n\n" + com).replace("budget of 60 per project", "budget of 120 per project")
    body = body.replace("\nFRAMING_LINE\n", "\n" + (STOP if framing == "S" else FRAMING_R_SOLO) + "\n")
    assert body.count("libsearch <plain English>") == 1
    body = body.replace("libsearch <plain English>", DECLS_LINE + "libsearch <plain English>")
    assert "FRAMING_LINE" not in body and "budget of 60" not in body and "j_*" not in body
    a = run + "a"
    os.makedirs(f"{rd}/work/{a}", exist_ok=True); os.makedirs(f"{rd}/prompts", exist_ok=True)
    os.system(f"cd {rd} && python3 -I p2m.py admin register {run} {a} >/dev/null")
    open(f"{rd}/prompts/{a}.txt", "w").write(body.replace("RUNDIR", rd).replace("AGENT", a))
    with open(f"{base}/runs.tsv", "a") as f: f.write(f"{run}\tsolo-v93-K4-{framing}\t{a}\n")
    return [a]


if __name__ == "__main__":
    run, mode, framing = sys.argv[1:4]
    assert mode in ("team", "solo") and framing in ("S", "R")
    print(run, (make_team if mode == "team" else make_solo)(run, framing))
