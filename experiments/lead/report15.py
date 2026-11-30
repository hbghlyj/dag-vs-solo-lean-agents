#!/usr/bin/env python3
"""Per-run and per-agent results of the checked-doubts comparison (D = v9, B = v7.4.2)."""
import json, csv, collections, sys
base = "/home/claude/exp14"
usage = {r[0]: (int(r[1]), int(r[2]), int(r[3])) for r in csv.reader(open(f"{base}/usage_v9.csv"))}
runs = [f"D0{i}" for i in range(1, 9)] + [f"B0{i}" for i in range(1, 9)]
CHECK = ("prove", "sketch", "checkpoint", "define", "disprove")
rows, arows = [], []
for r in runs:
    R = f"{base}/{r}/runs/{r}"; d = json.load(open(f"{R}/dag.json")); t0 = float(open(f"{R}/t0").read())
    log = [json.loads(l) for l in open(f"{R}/log.jsonl")]
    k = collections.Counter(e["kind"] for e in log)
    solved = d["nodes"]["0"]["verified"]
    ok = [e for e in log if e.get("ok") and e["kind"] in ("prove", "sketch")]
    mins = round((ok[-1]["ts"] - t0) / 60, 1) if solved else ""
    agents = [r + s for s in "xyzw"]
    checks = collections.Counter(e["agent"] for e in log if e["kind"] in CHECK)
    proved = collections.Counter(e["agent"] for e in log if e["kind"] == "prove" and e.get("ok"))
    doubts = collections.Counter(e["agent"] for e in log if e["kind"] == "doubt")
    zero = [a for a in agents if checks[a] == 0]
    tok = sum(usage[a][0] for a in agents)
    rows.append({"run": r, "arm": "v9" if r[0] == "D" else "base", "solved": solved, "minutes": mins, "checks": d["used"],
                 "tokens": tok, "agents": 4, "workers_zero_check": len(zero), "doubts": k["doubt"],
                 "disproofs_tried": k["disprove"], "disproofs_ok": sum(1 for e in log if e["kind"] == "disprove" and e.get("ok")),
                 "withdrawn": sum(1 for n in d["nodes"].values() if n.get("withdrawn")), "nodes": len(d["nodes"]),
                 "nodes_verified": sum(n["verified"] for n in d["nodes"].values())})
    for a in agents:
        t, tu, ms = usage[a]
        arows.append({"agent": a, "run": r, "arm": rows[-1]["arm"], "tokens": t, "tool_uses": tu, "duration_ms": ms,
                      "checks": checks[a], "proofs_accepted": proved[a], "doubts_filed": doubts[a]})
w = csv.DictWriter(open(f"{base}/v9_comparison.csv", "w", newline=""), fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
w = csv.DictWriter(open(f"{base}/v9_comparison_agents.csv", "w", newline=""), fieldnames=list(arows[0])); w.writeheader(); w.writerows(arows)
for x in rows: print(x)
from scipy.stats import fisher_exact
s = {a: sum(1 for x in rows if x["arm"] == a and x["solved"]) for a in ("v9", "base")}
print("solved", s, "Fisher p =", round(fisher_exact([[s["v9"], 8 - s["v9"]], [s["base"], 8 - s["base"]]])[1], 3))
c = [json.loads('{"x":0}')]
lc = list(csv.DictReader(open(f"{base}/lead_comparison.csv"))); cs = sum(1 for x in lc if x["arm"] == "ctrl" and x["solved"] == "True")
print("pooled controls", s["base"] + cs, "/ 16; Fisher p (8 vs 16) =", round(fisher_exact([[s["v9"], 8 - s["v9"]], [s["base"] + cs, 16 - s["base"] - cs]])[1], 3))
for a in ("v9", "base"):
    R = [x for x in rows if x["arm"] == a]
    m = sorted(x["minutes"] for x in R if x["solved"])
    print(a, "minutes", m, "zero-check workers", sum(x["workers_zero_check"] for x in R), "/ 32", "tokens median",
          sorted(x["tokens"] for x in R)[3:5], "mean", round(sum(x["tokens"] for x in R) / 8), "doubts", sum(x["doubts"] for x in R),
          "checks median", sorted(x["checks"] for x in R)[3:5])
