#!/usr/bin/env python3
"""Per-variant summary: runs solved, agents, agents that stopped early, and early stoppers with no real check (prove/sketch/checkpoint/define)."""
import csv, json, os, collections
runs = {l.split("\t")[0]: l.split("\t") for l in open("/home/claude/exp13/runs.tsv").read().splitlines() if l.strip()}
U = list(csv.DictReader(open("/home/claude/exp13/usage.csv")))
S = collections.defaultdict(lambda: dict(runs=0, solved=0, agents=0, early=0, early0=0, tokens=[], mins=[]))
for r, f in runs.items():
    key = f[5] if len(f) > 5 else "?"
    R = f"/home/claude/exp13/{r}/runs/{r}"
    d = json.load(open(f"{R}/dag.json")); s = S[key]; s["runs"] += 1
    ok = d["nodes"]["0"]["verified"]; s["solved"] += ok
    ag = [u for u in U if u["run"] == r]
    s["agents"] += len(ag); s["early"] += sum(u["stopped_early"] == "yes" for u in ag)
    chk = collections.Counter(json.loads(l)["agent"] for l in open(f"{R}/log.jsonl") if json.loads(l).get("kind") in ("prove", "sketch", "checkpoint", "define"))
    s["early0"] += sum(u["stopped_early"] == "yes" and chk[u["agent"]] == 0 for u in ag)
    s["tokens"].append(sum(int(u["tokens"]) for u in ag))
    if ok:
        t0 = float(open(f"{R}/t0").read()); log = [json.loads(l) for l in open(f"{R}/log.jsonl")]
        s["mins"].append(round((max(e["ts"] for e in log if e.get("kind") in ("prove", "sketch") and e.get("ok")) - t0) / 60, 1))
for k, s in sorted(S.items()):
    print(f"{k}: solved {s['solved']}/{s['runs']} | minutes {s['mins']} | agents {s['agents']}, stopped early {s['early']}, of them with no check {s['early0']} | tokens {s['tokens']}")
