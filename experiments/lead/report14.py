#!/usr/bin/env python3
import json, os, glob, collections
for rd in sorted(glob.glob("/home/claude/exp14/[LC][0-9][0-9]")):
    run = os.path.basename(rd); R = f"{rd}/runs/{run}"
    if not os.path.exists(f"{R}/t0"): print(f"{run}: not started"); continue
    d = json.load(open(f"{R}/dag.json")); t0 = float(open(f"{R}/t0").read())
    log = [json.loads(l) for l in open(f"{R}/log.jsonl")]
    k = collections.Counter(e["kind"] for e in log)
    g = "✓" if d["nodes"]["0"]["verified"] else ("~" if d["nodes"]["0"]["routes"] else "·")
    last = (max(e["ts"] for e in log) - t0) / 60
    print(f"{run}: goal [{g}] nodes {sum(n['verified'] for n in d['nodes'].values())}/{len(d['nodes'])} | checks {d['used']} | doubts {k['doubt']} refuted {k['refuted']} upheld {k['upheld']} withdrawn {k['withdraw']} guides {k['guide']} | last +{last:.0f} min")
