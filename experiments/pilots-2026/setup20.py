#!/usr/bin/env python3
"""Web-access pilot on target H (H¹ characterization; no proof published anywhere): team runs with and without the web.
Platform v9.3, framing S, 4 Haiku workers at medium effort (set at launch), probe budget 120, search budget 40, 200 checks,
no replacements, no hints. The web arm may use WebSearch and WebFetch (logged by the agents in work/AGENT/web_log.txt),
never the project's own repository; the control arm keeps the usual rule (no web).
Usage: setup20.py RUN web|noweb"""
import os, shutil, sys
from setup17 import STOP
from setup18 import DECLS_LINE

base = "/home/claude/exp14"
GOAL_H = ("THE GOAL (node [0]): for a sheaf I of abelian groups on a space M, H¹(W, I|_W) = 0 for every open W (stated as: "
          "`Sheaf.H (restr W I) 1` is a subsingleton) if and only if, for every open W, every short exact sequence "
          "0 → I|_W → F → G → 0 of sheaves on W is onto on sections over W (stated as: for all i : restr W I ⟶ F and q : F ⟶ G "
          "with w : i ≫ q = 0, if (ShortComplex.mk i q w).ShortExact then q is onto on sections over the whole of W, op ⊤).")
TAIL_H = ("\nNo proof is given: finding the mathematical argument is part of the task. The preamble defines `restr W I`, the "
          "restriction of I to the open subspace W (its sections over V ⊆ W are I(V) by definition). `Sheaf.H F n` is Mathlib's "
          "sheaf cohomology (by definition Ext from the constant sheaf).")
WEB_PAR = ("\n\nWEB: you may search the web and read web pages (the WebSearch and WebFetch tools) for mathematics and for Lean and "
           "Mathlib documentation, at most 40 searches and page reads in all. The checker's Mathlib is the one for Lean 4.36.0 "
           "(very likely the Mathlib release tagged v4.36.0, source at https://github.com/leanprover-community/mathlib4/tree/v4.36.0/Mathlib); "
           "the documentation site https://leanprover-community.github.io/mathlib4_docs/ may show a newer Mathlib, so confirm every "
           "name and signature with `probe` and `#check` before you rely on it. Never open the project's own repository "
           "(github.com/hbghlyj/dag-vs-solo-lean-agents) or any copy of it, and do not download or clone anything with the shell. "
           "Write every search query and every URL you open, one per line, to RUNDIR/work/AGENT/web_log.txt.")


def make(run, arm):
    assert arm in ("web", "noweb")
    rd = f"{base}/{run}"; os.makedirs(rd)
    shutil.copy(f"{base}/contr/preamble_H.lean", f"{rd}/preamble.lean")
    shutil.copy(f"{base}/contr/config_H.json", f"{rd}/config.json")
    shutil.copy(f"{base}/p2m_v93.py", f"{rd}/p2m.py")
    open(f"{rd}/p2m", "w").write(f'#!/bin/bash\nP2M_PROBE_CAP=120 P2M_SEARCH_CAP=40 exec python3 -I {rd}/p2m.py "$@"\n'); os.chmod(f"{rd}/p2m", 0o755)
    os.system(f"cd {rd} && python3 -I p2m.py admin init {run} dag 200 >/dev/null")
    dag = open(f"{base}/dag_v9.txt").read().replace("one of 3 agents working together", "one of 4 agents working together")
    com = open(f"{base}/common_O_v91.txt").read()
    i, j = com.index("THE GOAL (node [0]): "), com.index("\n\nCOMMIT RULE")
    com = com[:i] + GOAL_H + TAIL_H + (WEB_PAR if arm == "web" else "") + com[j:]
    body = (dag + com).replace("budget of 60 per project", "budget of 120 per project").replace("\nFRAMING_LINE\n", "\n" + STOP + "\n")
    assert body.count("libsearch <plain English>") == 1
    body = body.replace("libsearch <plain English>", DECLS_LINE + "libsearch <plain English>")
    assert "FRAMING_LINE" not in body and "budget of 60" not in body and "disprove <node> <file>" in body
    os.makedirs(f"{rd}/prompts", exist_ok=True)
    workers = [run + s for s in "xyzw"]
    for a in workers:
        os.makedirs(f"{rd}/work/{a}", exist_ok=True)
        os.system(f"cd {rd} && python3 -I p2m.py admin register {run} {a} >/dev/null")
        open(f"{rd}/prompts/{a}.txt", "w").write(body.replace("RUNDIR", rd).replace("AGENT", a))
    with open(f"{base}/runs.tsv", "a") as f: f.write(f"{run}\tteam-v93-H-{arm}\t{' '.join(workers)}\n")
    return workers


if __name__ == "__main__":
    print(sys.argv[1], make(sys.argv[1], sys.argv[2]))
