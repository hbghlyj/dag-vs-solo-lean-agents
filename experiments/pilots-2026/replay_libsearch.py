#!/usr/bin/env python3
"""Replay for the proposed v9.4 sketch-time library search: run `exact?` on every lemma sketched in the 2026 pilot team runs,
in the run's own context (preamble + agent definitions), and record what it finds, next to what the agents spent on that lemma.
Usage: python3 replay_libsearch.py OUT.csv   (results cached in replay_libsearch_cache.json; one AXLE call per lemma)"""
import csv, glob, json, os, re, sys, time, threading
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, "/home/claude/exp14/R02")
import importlib.util
spec = importlib.util.spec_from_file_location("p2m", "/home/claude/exp14/R02/p2m.py"); P = importlib.util.module_from_spec(spec)
os.chdir("/home/claude/exp14/R02"); spec.loader.exec_module(P)          # only for its AXLE client
BASE = "/home/claude/exp14"
RUNS = "P01 P02 Q01 Q02 R01 R02 S01 S02 U01 U02 V01 V02 T01 T02".split()
CACHE = f"{BASE}/replay_libsearch_cache.json"
HEARTBEATS = 400000
REL_LEAN = r"""
open Lean Elab Command in
elab "#p2m_related " id:ident : command => do
  let env ← getEnv
  let some ci := env.find? id.getId | throwError "unknown"
  let S := ci.type.getUsedConstants
  let mut freq : Std.HashMap Name Nat := {}
  for c in S do freq := freq.insert c 0
  let mut thms : Array (Name × Array Name) := #[]
  for (n, c) in env.constants.toList do
    if let .thmInfo _ := c then
      if (env.getModuleIdxFor? n).isSome && !n.isInternal then
        let used := c.type.getUsedConstants
        let mut hit : Array Name := #[]
        for k in used do
          if let some v := freq.get? k then
            freq := freq.insert k (v + 1); hit := hit.push k
        if hit.size ≥ 2 then thms := thms.push (n, hit)
  let notable := S.filter fun c => match freq.get? c with | some v => 0 < v && v ≤ 3000 | none => false
  let score (h : Array Name) : Float := h.foldl (fun acc c => if notable.contains c then acc + 1.0 / (freq.getD c 1).toFloat.sqrt else acc) 0.0
  let nmatch (h : Array Name) : Nat := (h.filter notable.contains).size
  let need := min 2 notable.size
  let ranked := (thms.filter fun (_, h) => nmatch h ≥ need).qsort fun a b => score a.2 > score b.2
  let out ← (ranked.toList.take 8).mapM fun (n, _) => do
    let some c := env.find? n | return s!"{n}"
    let f ← liftTermElabM (Meta.ppExpr c.type)
    let s := (toString f).replace "\n" " "
    return s!"{n} : {if s.length > 300 then String.mk (s.toList.take 300) ++ "…" else s}"
  logInfo m!"P2MREL\n{String.intercalate "\n" out}"
"""
lock = threading.Lock()


def test_text(run, typ):
    pre = open(f"{BASE}/{run}/preamble.lean").read()
    dp = glob.glob(f"{BASE}/{run}/runs/*/defs.lean")
    defs = open(dp[0]).read() if dp else ""
    return (pre + "\n" + defs + f"\n\nset_option maxHeartbeats {HEARTBEATS} in\ntheorem p2m_libchk : {typ} := by\n  intros\n  exact?\n"
            + f"\naxiom p2m_lemma : {typ}\n" + REL_LEAN + "\n#p2m_related p2m_lemma\n")


def classify(msgs):
    if isinstance(msgs, str): return "backend", msgs[:200], ""
    rel = [t for k, _, _, t in msgs if k == "info" and "P2MREL" in t]
    related = rel[0].split("P2MREL", 1)[1].strip() if rel else ""
    hits = [t for k, _, _, t in msgs if k == "info" and "Try this:" in t]
    if hits: return "hit", " ".join(hits[0].split())[:300], related
    errs = [t for k, _, _, t in msgs if k == "error"]
    if any("could not close the goal" in e for e in errs): return "none", "", related
    if any("heartbeat" in e or "timeout" in e.lower() for e in errs): return "timeout", "", related
    return "error", " ".join(errs[0].split())[:200] if errs else "no message", related


def work(job):
    run, nid, typ = job
    key = f"{run}|{nid}"
    with lock:
        cache = json.load(open(CACHE)) if os.path.exists(CACHE) else {}
        if key in cache: return key, cache[key]
    t0 = time.time()
    msgs, ok = P.axle(test_text(run, typ))
    res = classify(msgs if ok else str(msgs)) + (round(time.time() - t0, 1),)
    if res[0] == "backend": return key, res          # not cached: retried on the next run
    with lock:
        cache = json.load(open(CACHE)) if os.path.exists(CACHE) else {}
        cache[key] = res; json.dump(cache, open(CACHE, "w"), ensure_ascii=False, indent=0)
    return key, res


def main(out):
    jobs, meta = [], {}
    for run in RUNS:
        d = json.load(open(glob.glob(f"{BASE}/{run}/runs/*/dag.json")[0]))
        L = [json.loads(l) for l in open(glob.glob(f"{BASE}/{run}/runs/*/log.jsonl")[0])]
        for k, n in d["nodes"].items():
            if n.get("root"): continue
            checks = sum(1 for e in L if e["kind"] in ("prove", "checkpoint", "sketch", "disprove") and str(e.get("node")) == k)
            lines, proof = "", ""
            if n.get("verified"):
                r = next((r for r in n["routes"] if r["kind"] == "prove"), None)
                if r:
                    proof = open(f"{os.path.dirname(glob.glob(f'{BASE}/{run}/runs/*/dag.json')[0])}/{r['sub']}").read()
                    lines = proof.count("\n")
            meta[f"{run}|{k}"] = dict(run=run, node=int(k), name=n["name"], verified=bool(n.get("verified")), checks=checks,
                                      proof_lines=lines, refers_to_lemmas=bool(n.get("tdeps")), _proof=proof)
            if not n.get("tdeps"): jobs.append((run, k, n["type"]))
    print(len(jobs), "lemmas to search;", len(meta) - len(jobs), "skipped (statement names other lemmas)")
    with ThreadPoolExecutor(6) as ex:
        for i, (key, res) in enumerate(ex.map(work, jobs)):
            if res[0] == "hit": print("HIT", key, meta[key]["name"], res[1][:160], flush=True)
            if i % 20 == 0: print(i, "done", flush=True)
    cache = json.load(open(CACHE))
    with open(out, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["run", "node", "name", "verified", "checks", "proof_lines", "refers_to_lemmas",
                                          "exact_result", "suggestion", "related_top8", "agent_proof_cites_related", "seconds"])
        w.writeheader()
        for key, m in meta.items():
            r = cache.get(key, ("skipped", "", "", ""))
            names = [ln.split(" : ", 1)[0].strip() for ln in r[2].split("\n") if ln.strip()] if r[0] != "skipped" else []
            proof = m.pop("_proof", "")
            cites = [nm for nm in names if nm.split(".")[-1] and re.search(r"(?<![\w.])" + re.escape(nm.split(".")[-1]) + r"(?![\w'])", proof)]
            w.writerow({**m, "exact_result": r[0], "suggestion": r[1], "related_top8": " | ".join(names),
                        "agent_proof_cites_related": " ".join(cites), "seconds": r[3]})


if __name__ == "__main__":
    main(sys.argv[1])
