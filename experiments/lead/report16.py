#!/usr/bin/env python3
"""Per-run and per-agent results of the checked-doubts comparison (D = v9, B = v7.4.2)."""
import json, csv, collections, sys
base = "/home/claude/exp14"
usage = {r[0]: (int(r[1]), int(r[2]), int(r[3])) for r in csv.reader(open(f"{base}/usage_v10.csv"))}
runs = [f"K0{i}" for i in range(1, 9)] + [f"W0{i}" for i in range(1, 9)]
CHECK = ("prove", "sketch", "checkpoint", "define", "disprove")
rows, arows = [], []
for r in runs:
    R = f"{base}/{r}/runs/{r}"; d = json.load(open(f"{R}/dag.json")); t0 = float(open(f"{R}/t0").read())
    log = [json.loads(l) for l in open(f"{R}/log.jsonl")]
    k = collections.Counter(e["kind"] for e in log)
    solved = d["nodes"]["0"]["verified"]
    ok = [e for e in log if e.get("ok") and e["kind"] in ("prove", "sketch")]
    mins = round((ok[-1]["ts"] - t0) / 60, 1) if solved else ""
    agents = [r + s for s in ("xyzL" if r[0] == "K" else "xyzw")]; workers = [a for a in agents if not a.endswith("L")]
    checks = collections.Counter(e["agent"] for e in log if e["kind"] in CHECK)
    proved = collections.Counter(e["agent"] for e in log if e["kind"] == "prove" and e.get("ok"))
    doubts = collections.Counter(e["agent"] for e in log if e["kind"] == "doubt")
    zero = [a for a in workers if checks[a] == 0]
    tok = sum(usage[a][0] for a in agents)
    rows.append({"run": r, "arm": "v10" if r[0] == "K" else "v91", "solved": solved, "minutes": mins, "checks": d["used"],
                 "tokens": tok, "agents": 4, "workers_zero_check": len(zero), "doubts": k["doubt"],
                 "disproofs_tried": k["disprove"], "disproofs_ok": sum(1 for e in log if e["kind"] == "disprove" and e.get("ok")),
                 "withdrawn": sum(1 for n in d["nodes"].values() if n.get("withdrawn")), "refuted": k["refuted"], "guides": k["guide"], "nodes": len(d["nodes"]),
                 "nodes_verified": sum(n["verified"] for n in d["nodes"].values())})
    for a in agents:
        t, tu, ms = usage[a]
        arows.append({"agent": a, "run": r, "arm": rows[-1]["arm"], "tokens": t, "tool_uses": tu, "duration_ms": ms,
                      "checks": checks[a], "proofs_accepted": proved[a], "doubts_filed": doubts[a]})
w = csv.DictWriter(open(f"{base}/v10_comparison.csv", "w", newline=""), fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
w = csv.DictWriter(open(f"{base}/v10_comparison_agents.csv", "w", newline=""), fieldnames=list(arows[0])); w.writeheader(); w.writerows(arows)
for x in rows: print(x)
from scipy.stats import fisher_exact
s2 = {a: sum(1 for x in rows if x["arm"] == a and x["solved"]) for a in ("v10", "v91")}
print("solved", s2, "Fisher p =", round(fisher_exact([[s2["v10"], 8 - s2["v10"]], [s2["v91"], 8 - s2["v91"]]])[1], 3))
for a, nw in (("v10", 24), ("v91", 32)):
    R = [x for x in rows if x["arm"] == a]
    m = sorted(x["minutes"] for x in R if x["solved"])
    print(a, "minutes", m, "zero-check workers", sum(x["workers_zero_check"] for x in R), "/", nw, "tokens sorted", sorted(x["tokens"] for x in R),
          "doubts", sum(x["doubts"] for x in R), "refuted", sum(x["refuted"] for x in R), "disproofs ok", sum(x["disproofs_ok"] for x in R), "checks", sorted(x["checks"] for x in R))
