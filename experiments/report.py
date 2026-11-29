#!/usr/bin/env python3
import json, os, glob
for rd in sorted(glob.glob("/home/claude/exp10/[ERFL][ST][0-9]")):
    run = os.path.basename(rd); R = f"{rd}/runs/{run}"
    if not os.path.exists(f"{R}/t0"): print(f"{run}: not started"); continue
    d = json.load(open(f"{R}/dag.json")); t0 = float(open(f"{R}/t0").read())
    log = [json.loads(l) for l in open(f"{R}/log.jsonl")] if os.path.exists(f"{R}/log.jsonl") else []
    ch = [x for x in log if x["kind"] in ("prove", "sketch", "define")]
    g = "✓" if d["nodes"]["0"]["verified"] else ("~" if d["nodes"]["0"]["routes"] else "·")
    last = (max([x["ts"] for x in log]) - t0) if log else 0
    print(f"{run} ({d['mode']}): goal [{g}] nodes {sum(n['verified'] for n in d['nodes'].values())}/{len(d['nodes'])} | checks {d['used']} | probes {d.get('probes_used',0)} | searches {d.get('searches_used',0)} | last +{last:.0f}s")
