"""Replay the v9.2 sketch-time hypothesis note (platform/p2m.py: hypotheses, missing_hypotheses) on every lemma sketched
in the comparison runs. Usage: python3 replay_hyp_note.py EXP_DIR OUT.csv   (EXP_DIR holds <RUN>/runs/*/dag.json)"""
import csv, glob, json, os, re, sys
src = open(os.path.join(os.path.dirname(__file__), "../../platform/p2m.py")).read()
a = src.index("# ---------------- v9.2: sketch-time hypothesis note")
b = src.index("\n\n", src.index("return [] if (only_if_none and stated_any) else out"))
ns = {"re": re}; exec(src[a:b], ns)
rows = []
for f in sorted(glob.glob(f"{sys.argv[1]}/[BCDKLW]0*/runs/*/dag.json")):
    run = f.split("/")[-4]; d = json.load(open(f))
    for k, m in d["nodes"].items():
        for r in m.get("routes", []):
            if r["kind"] != "sketch": continue
            for c in r["children"]:
                n = d["nodes"][str(c)]; miss = ns["missing_hypotheses"](m["type"], n["type"])
                hyps = ns["hypotheses"](m["type"])[0]
                rows.append({"run": run, "parent": m["name"], "lemma": n["name"], "flagged": bool(miss),
                             "hypotheses_flagged": " ".join(str(hyps.index(h) + 1) for h in miss), "lemma_proved": n["verified"]})
with open(sys.argv[2], "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
fl = [r for r in rows if r["flagged"]]
print(f"{len(rows)} sketched lemmas; {len(fl)} flagged; {sum(r['lemma_proved'] for r in fl)} of the flagged were proved")
