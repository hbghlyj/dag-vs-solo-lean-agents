import json,sys,re
for r in sys.argv[1:]:
    d=f"/home/claude/exp13/{r}/runs/{r}"
    t0=float(open(f"{d}/t0").read())
    ev=[json.loads(l) for l in open(f"{d}/log.jsonl")]
    sub=[e for e in ev if e.get("kind") in("prove","sketch")]
    okp=[e for e in sub if e.get("ok")]
    fin=open(f"{d}/final.lean").read()
    bad=len(re.findall(r"\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|implemented_by|@\[extern",fin,re.M))
    print(f"{r}: solved at +{(okp[-1]['ts']-t0)/60:.1f} min | checks {len(sub)} (ok {len(okp)}) | probes {sum(e.get('kind')=='probe' for e in ev)} | searches {sum(e.get('kind') in('libsearch','loogle') for e in ev)} | final {fin.count(chr(10))} lines | forbidden {bad}")
