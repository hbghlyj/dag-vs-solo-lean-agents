"""Replay the v9.2 doubt detector (platform/p2m.py: DOUBT_RE, RESOLVED_RE, is_doubt) on the doubts and shared lessons
of the comparison runs (B, C, D, K, L, W). Usage: python3 replay_doubt_detector.py EXP_DIR OUT.csv
EXP_DIR holds <RUN>/runs/*/log.jsonl and lessons.md. Logs keep only the first 300 characters of a lesson,
so the replay is approximate: the platform tests the whole text."""
import csv, glob, json, re, sys, os
src = open(os.path.join(os.path.dirname(__file__), "../../platform/p2m.py")).read()
ns = {"re": re}
for name in ("DOUBT_RE", "RESOLVED_RE"):
    m = re.search(rf"^{name} = re\.compile\(.*?, re\.I\)\n", src, re.S | re.M); exec(m.group(0), ns)
is_doubt = lambda t: bool(ns["DOUBT_RE"].search(t)) and not ns["RESOLVED_RE"].search(t)
exp, out = sys.argv[1], sys.argv[2]; rows = []
for f in sorted(glob.glob(f"{exp}/[BCDKLW]0*/runs/*/log.jsonl")):
    run = f.split("/")[-4]
    for line in open(f):
        e = json.loads(line)
        if e["kind"] in ("doubt", "lesson") and e["agent"] != "platform":
            rows.append({"run": run, "agent": e["agent"], "old": "private doubt" if e["kind"] == "doubt" else "shared",
                         "v9.2": "private doubt" if is_doubt(e["text"]) else "shared", "text": e["text"]})
with open(out, "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=["run", "agent", "old", "v9.2", "text"]); w.writeheader(); w.writerows(rows)
from collections import Counter
print(Counter((r["old"], r["v9.2"]) for r in rows))
