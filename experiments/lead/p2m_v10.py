#!/usr/bin/env python3
"""Mini Prove2Me platform, v10 (v8 + v9.1 on v7.4.2: the lead keeps `refute`, `guide` and `watch` but loses `uphold` and `withdraw`; a lemma is withdrawn only when Lean accepts a disproof (`disprove`, open to workers and the lead); a doubt reaches the workers only once the lead refutes it) — v8 (v7.4.1 + a LEAD agent: it never proves; it rules on doubts (`refute`, `uphold`), withdraws a lemma it finds false and reopens its parent (`withdraw`), writes guidance shown to every worker (`guide`), and follows the project with `watch`) — v7.4.1 (v7.4 with doubts detected on the whole lesson text, not only its stored prefix) — v7.4 (v7.3 + doubts: a lesson that says a statement cannot be proved is filed as an unverified DOUBT, shown apart from the Lean lessons with a note on re-routing; the handoff for a stuck lemma names its parent for re-routing) — v7.3 (v7.2 + default probe budget 120 per project: on the harder target, 60 probes ran out). v7.2 = (v7.1 + a sketch lemma must be a proposition; data must come from `define`). v7.1 = (v7 + in team mode the goal must be sketched before it can be checkpointed, so teammates get lemmas to claim). v7 = (v6 + no automatic re-routing: `next` sends agents to stuck lemmas with the earlier attempts, checkpoints and lessons; + `checkpoint`: a real check that accepts `sorry`, lists each remaining gap with its goal, and is shown to the next agent; the commit rule accepts it). v6 = (v5 + `goals`: proof states per line via AXLE extract_proof_states; + commit rule: at most COMMIT_EVERY probes between real checks). v5 = (v4 + `libsearch`/`loogle`: Mathlib search through LeanSearch and Loogle; + `probe`: free-standing Lean runs from a separate budget; + `next`: a pull scheduler that claims the most urgent node for the agent and re-routes around stuck lemmas). v4 = (v3 + alternative routes: a conditionally proved node can be claimed again and given another proof; it is verified as soon as any one of its proofs has all its lemmas verified).

Agents pick their own work (frontier / claim / release, 10-minute leases), may add definitions
(`define`, each with a description), describe every lemma (doc comment on each `axiom` of a sketch),
search the project (`search`) and read accepted proofs (`show`). Several root goals per project.
Every compile check runs on AXLE's Lean 4.36.0 environment with Mathlib.
Kept from v2: cross-node citation with cycle prevention, shared lessons, handoff, pinned statements,
axiom audit, per-claim and per-project budgets.
"""
import sys, os, json, re, time, fcntl, argparse, urllib.request, urllib.error, urllib.parse

HOME = os.path.dirname(os.path.abspath(__file__))
RUNS = os.environ.get("P2M_RUNS", f"{HOME}/runs")
AGENTS = os.environ.get("P2M_AGENTS", f"{HOME}/agents.json")
CFG = json.load(open(f"{HOME}/config.json"))
PREAMBLE = open(f"{HOME}/preamble.lean").read().rstrip() + "\n"
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ROOTS = CFG["roots"]
RESERVED = set(CFG.get("reserved", [])) | {r["name"] for r in ROOTS}
IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
MAX_LESSONS, MAX_LESSON_LEN = 30, 300
LEASE = 600
SEARCH_CAP = int(os.environ.get("P2M_SEARCH_CAP", "30"))        # library searches per project (cached repeats are free)
# Optional: which natural-language engines `libsearch` asks (comma-separated; one search is charged per call however many are listed).
# leansearch (default) | leanexplore (www.leanexplore.com, Mathlib only) | theoremsearch (api.theoremsearch.com, its Lean/Mathlib index)
LIBSEARCH_ENGINES = [e.strip() for e in os.environ.get("P2M_LIBSEARCH_ENGINES", "leansearch").split(",") if e.strip()]
COMMIT_EVERY = int(os.environ.get("P2M_COMMIT_EVERY", "4"))     # probes/goals allowed between real compile checks
LEAD_PROBES = int(os.environ.get("P2M_LEAD_PROBES", "40"))       # v8: probes the lead may use (it is exempt from the commit rule)
LEAD_IDLE = int(os.environ.get("P2M_LEAD_IDLE", "480"))          # v8: `watch` says DONE after this many seconds with no worker activity
LEAD_MAX = int(os.environ.get("P2M_LEAD_MAX", "6000"))           # v8: and after this many seconds in all
PROBE_CAP = int(os.environ.get("P2M_PROBE_CAP", "120"))          # probes per project, separate from compile checks
STUCK_CLAIMS = int(os.environ.get("P2M_STUCK_CLAIMS", "2"))   # claims ended without a proof before a node counts as stuck
CLAIM_BUDGET = int(os.environ.get("P2M_CLAIM_BUDGET", "10"))
AXLE = "https://axle.axiommath.ai/api/v1/check"

FORBID = [r"\bsorry\b", r"\badmit\b", r"native_decide", r"implemented_by", r"\bextern\b",
          r"\bunsafe\b", r"\bopaque\b", r"set_option\s+debug", r"skipKernelTC", r"\brun_cmd\b",
          r"\brun_tac\b", r"\brun_elab\b", r"#eval", r"\belab\b", r"\bmacro\b", r"\bsyntax\b",
          r"\bimport\b", r"\binitialize\b", r"\bLean\.(Elab|Meta|Parser|Compiler|Environment)", r"#exit",
          r"\bmeta\b", r"open private", r"\bbv_decide\b"]

def norm(t): return " ".join(re.sub(r"--[^\n]*", "", t).split())
def rd(run): return f"{RUNS}/{run}"
def load(run): return json.load(open(f"{rd(run)}/dag.json"))
def save(run, d):
    tmp = f"{rd(run)}/dag.json.tmp"; json.dump(d, open(tmp, "w"), indent=1, ensure_ascii=False)
    os.replace(tmp, f"{rd(run)}/dag.json")
def log(run, rec):
    rec["t"] = time.strftime("%H:%M:%S"); rec["ts"] = time.time()
    with open(f"{rd(run)}/log.jsonl", "a") as f: f.write(json.dumps(rec, ensure_ascii=False) + "\n")

class Lock:
    def __init__(self, run): self.p = f"{rd(run)}/.lock"
    def __enter__(self): self.f = open(self.p, "w"); fcntl.flock(self.f, fcntl.LOCK_EX); return self
    def __exit__(self, *a): fcntl.flock(self.f, fcntl.LOCK_UN); self.f.close()

# ---------------- AXLE backend ----------------
def axle(text):
    """Compile on AXLE. Returns (messages, ok_backend); each message = (kind, line, col, full_text), line relative to `text`."""
    body = json.dumps({"content": text, "environment": "lean-4.36.0", "timeout_seconds": 180}).encode()
    for attempt in range(4):
        try:
            req = urllib.request.Request(AXLE, data=body, headers={"Content-Type": "application/json"})
            res = json.load(urllib.request.urlopen(req, timeout=400))
            break
        except urllib.error.HTTPError as e:
            if e.code in (429, 500, 502, 503, 504) and attempt < 3: time.sleep(5 * (attempt + 1)); continue
            return f"AXLE error {e.code}", False
        except Exception as e:
            if attempt < 3: time.sleep(5 * (attempt + 1)); continue
            return f"AXLE unreachable: {e}", False
    proc = res.get("content", "")
    head = proc.find(text[:80]); off = proc.count("\n", 0, head) if head >= 0 else 2
    msgs = []
    lm = res.get("lean_messages", {})
    for kind in ("errors", "warnings", "infos"):
        for m in lm.get(kind, []):
            mm = re.match(r"^-:(\d+):(\d+)(?:-\d+:\d+)?: (.*)$", m.strip(), re.S)
            if mm: msgs.append((kind[:-1], int(mm[1]) - off, int(mm[2]), mm[3].strip()))
            else: msgs.append((kind[:-1], -1, 0, m.strip()))
    return msgs, True

def axle_goals(text):
    """Proof states via AXLE extract_proof_states. Returns (states, msgs, ok); states = [(line, state)], lines relative to `text`."""
    url = AXLE.replace("/check", "/extract_proof_states")
    body = json.dumps({"content": text, "environment": "lean-4.36.0", "timeout_seconds": 180}).encode()
    for attempt in range(4):
        try:
            req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"})
            res = json.load(urllib.request.urlopen(req, timeout=400)); break
        except urllib.error.HTTPError as e:
            if e.code in (429, 500, 502, 503, 504) and attempt < 3: time.sleep(5 * (attempt + 1)); continue
            return None, f"AXLE error {e.code}", False
        except Exception as e:
            if attempt < 3: time.sleep(5 * (attempt + 1)); continue
            return None, f"AXLE unreachable: {e}", False
    proc = res.get("content", "")
    head = proc.find(text[:80]); off = proc.count("\n", 0, head) if head >= 0 else 2
    states = [(int(x["line"]) - off, x.get("proof_state", "")) for x in res.get("proof_states", [])]
    msgs = []
    for kind in ("errors", "warnings", "infos"):
        for m in res.get("lean_messages", {}).get(kind, []):
            mm = re.match(r"^-:(\d+):(\d+)(?:-\d+:\d+)?: (.*)$", m.strip(), re.S)
            msgs.append((kind[:-1], int(mm[1]) - off, int(mm[2]), mm[3].strip()) if mm else (kind[:-1], -1, 0, m.strip()))
    if res.get("error"): msgs.append(("error", -1, 0, str(res.get("error"))))
    return states, msgs, True

def fmt(msgs, cs, clen, axmap=None, name=None, typ=None):
    """Format messages for the agent: full text, mapped to the agent's own file lines.
    axmap: {checked-file line -> (agent line, lemma name)} for lemma statements moved out of the agent's file."""
    out, werr = [], False
    for kind, L, C, txt in msgs:
        if kind == "warning" and "declaration uses" in txt and "sorry" in txt: continue
        if axmap and L in axmap:
            al, nm = axmap[L]
            out.append(f"your file line {al} (statement of lemma `{nm}`), col {C}: {txt}")
        elif cs <= L < cs + clen:
            out.append(f"your file line {L - cs + 1}:{C}: {txt}")
        else:
            if kind != "error": continue          # warnings/infos from the preamble or wrapper are noise for the agent
            werr = True
            out.append(f"[platform statement check] {txt}")
    if werr and name:
        out.append(f"HINT: your file must define `theorem {name}` whose statement is exactly: {typ}")
    s = "\n".join(out)
    return s if len(s) < 7000 else s[:7000] + "\n...(truncated)"

def remap(out, cs, clen, name=None, typ=None):
    res, werr = [], False
    for line in out.splitlines():
        m = re.match(r"^\S+?\.lean:(-?\d+):(\d+): (.*)$", line)
        if m:
            L, C, rest = int(m[1]), int(m[2]), m[3]
            if cs <= L < cs + clen: line = f"your file line {L - cs + 1}:{C}: {rest}"
            else: line = f"[platform statement check]: {rest}"; werr = werr or rest.startswith("error")
        res.append(line)
    if werr and name:
        res.append(f"HINT: your file must define `theorem {name}` whose statement is exactly: {typ}")
    return "\n".join(res)

def errors_only(msg):
    keep = [l for l in msg.splitlines() if "error" in l.split(":", 3)[-1][:12] or l.startswith("HINT") or "error" in l[:40]]
    return "\n".join(keep) if keep else msg

def first_error(msg):
    for l in msg.splitlines():
        if "error" in l: return l[:240]
    return msg.splitlines()[0][:240] if msg else ""

def msgs_text(msgs): return "\n".join(t for _, _, _, t in msgs)

def axioms_of(out, name):
    if isinstance(out, list): out = msgs_text(out)
    m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", out)
    if m: return {a.strip() for a in m[1].split(",") if a.strip()}
    if re.search(r"'" + re.escape(name) + r"' does not depend on any axioms", out): return set()
    return None

def has_error(msgs): return any(k == "error" for k, _, _, _ in msgs)

# ---------------- parsing ----------------
def extract_axioms(code):
    """Axioms `axiom name : stmt` at column 0, each optionally preceded by a `/-- description -/`.
    Returns (list of (name, stmt, desc)), code with those lines blanked, error)."""
    lines = code.split("\n"); out = list(lines); axs = []; i = 0
    while i < len(lines):
        m = re.match(r"^axiom\s+(\S+)(.*)$", lines[i])
        if m:
            name, rest = m[1], m[2].strip()
            if not IDENT.match(name): return None, None, f"axiom name `{name}` must be a plain identifier (no dots)."
            if not rest.startswith(":"):
                return None, None, (f"write lemma `{name}` as `axiom {name} : <statement>` with no binders "
                                    "before the colon (use ∀ inside the statement).")
            desc = ""
            j = i - 1
            if j >= 0 and lines[j].rstrip().endswith("-/"):
                k = j
                while k >= 0 and "/--" not in lines[k]: k -= 1
                if k >= 0:
                    desc = " ".join(" ".join(lines[k:j + 1]).replace("/--", "").replace("-/", "").split())
                    for t in range(k, j + 1): out[t] = ""
            parts = [rest[1:]]; out[i] = ""; j = i + 1
            while j < len(lines) and lines[j].strip() != "" and lines[j][:1] in (" ", "\t"):
                parts.append(lines[j]); out[j] = ""; j += 1
            axs.append((name, "\n".join(parts).strip(), desc, i + 1)); i = j
        elif re.match(r"^\s+axiom\b", lines[i]):
            return None, None, "`axiom` declarations must start at column 0."
        else: i += 1
    return axs, "\n".join(out), None

DEF_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:protected\s+)?(def|abbrev|structure|inductive|class|instance)\s+([^\s:({\[]+)?", re.M)

def parse_defs(code):
    names, descs = [], []
    lines = code.split("\n")
    for i, l in enumerate(lines):
        m = DEF_RE.match(l)
        if not m: continue
        kind, name = m[1], m[2]
        if kind != "instance" and not name: return None, None, f"line {i+1}: could not read the declaration name."
        j = i - 1
        while j >= 0 and lines[j].startswith("@["): j -= 1
        if j < 0 or not lines[j].rstrip().endswith("-/"):
            return None, None, f"`{name or 'instance'}` (line {i+1}) needs a `/-- one-line description -/` right above it."
        k = j
        while k >= 0 and "/--" not in lines[k]: k -= 1
        desc = " ".join(" ".join(lines[k:j + 1]).replace("/--", "").replace("-/", "").split())
        if name: names.append(name); descs.append(desc)
    if not names: return None, None, "no named definition found (def/abbrev/structure/inductive/class)."
    if re.search(r"^\s*(theorem|lemma|axiom)\b", code, re.M):
        return None, None, "`define` takes definitions only (no theorem/lemma/axiom); prove facts as DAG nodes."
    return names, descs, None

# ---------------- graph ----------------
def children_all(n): return {c for r in n["routes"] for c in r["children"]} | set(n.get("tdeps", []))
def name_refs(d, text, exclude=None):
    return sorted(int(k) for k, v in d["nodes"].items()
                  if int(k) != exclude and re.search(r"(?<![\w.'])" + re.escape(v["name"]) + r"(?![\w'])", text))
def dependents(d, nid):
    rev = {}
    for k, n in d["nodes"].items():
        for c in children_all(n): rev.setdefault(c, set()).add(int(k))
    seen, stack = set(), [nid]
    while stack:
        x = stack.pop()
        for p in rev.get(x, ()):
            if p not in seen: seen.add(p); stack.append(p)
    return seen
def usable(d, nid):
    if d["mode"] == "direct": return []
    bad = dependents(d, nid) | {nid}
    return [int(k) for k in sorted(d["nodes"], key=int) if int(k) not in bad and not d["nodes"][k].get("root")
            and not d["nodes"][k].get("withdrawn")]
def recompute(d):
    ch = True
    while ch:
        ch = False
        for n in d["nodes"].values():
            if not n["verified"] and all(d["nodes"][str(t)]["verified"] for t in n.get("tdeps", [])) and \
               any(all(d["nodes"][str(c)]["verified"] for c in r["children"]) for r in n["routes"]):
                n["verified"] = True; ch = True
def roots_done(d): return all(d["nodes"][str(i)]["verified"] for i in range(len(ROOTS)))
def needed_set(d):
    need, st = set(), list(range(len(ROOTS)))
    while st:
        x = st.pop()
        if x in need: continue
        need.add(x); st += list(children_all(d["nodes"][str(x)]))
    return need
def node_by_name(d, nm):
    for k, v in d["nodes"].items():
        if v["name"] == nm: return int(k)
    return None
def live_claim(d, k):
    c = d["claims"].get(str(k))
    return c if c and time.time() - c["last"] < LEASE else None
def defs_code(run):
    p = f"{rd(run)}/defs.lean"
    return open(p).read() if os.path.exists(p) else ""
def lessons(run):
    p = f"{rd(run)}/lessons.md"
    return open(p).read().strip().splitlines() if os.path.exists(p) else []
def one(t): return " ".join(t.split())

# v7.4: lessons that question whether a statement can be proved are filed as doubts, apart from the Lean lessons
DOUBT_RE = re.compile(r"cannot be (proved|proven|closed|shown)|can't be (proved|proven|closed)|not provable|unprovable|\bis false\b|may be false|might be false|looks false|counterexample|\bblocked\b|\bdensity\b|\bdense\b|missing hypothes|(needs?|requires?|add|adding) (an? |the )?(extra |additional |missing |new )?hypothes|statement (is|must|should|would|needs?)[^.]{0,30}chang|unless the statement|cannot be applied|does not apply|applies only (if|when)|only applies (if|when)|\bunresolved\b|no (route|way) (past|around)|did not find a (route|way)|doesn't apply|not justified", re.I)
DOUBT_NOTE = ("DOUBTS REFUTED BY THE LEAD (a worker thought a statement could not be proved; the lead found the wrong step). "
              "Doubts the lead has not refuted are not shown; a lemma is withdrawn only when Lean accepts a disproof (`disprove`). "
              "Goal statements were pinned by the author and hold as stated: a doubt that implies a goal needs an extra hypothesis has a wrong step.")
LEAD_DOUBT_NOTE = ("DOUBTS raised by workers (workers see a doubt only after you refute it). For each: `refute d<k> <reason>` if it has a wrong step, "
                   "or, if a lemma really is false, prove that in Lean with `disprove <node> <file>`.")
def is_lead(d, aid): return d.get("lead") == aid
def doubt_lines(d, run, lead_view=False):
    out = []
    for i, line in enumerate(doubts(run), 1):
        r = d.get("doubt_status", {}).get(str(i))
        if not r and not lead_view: continue
        tag = f"{r['status'].upper()} by the lead: {r['reason']}" if r else "not yet ruled on"
        out.append(f"[d{i}] {line[2:] if line.startswith('- ') else line}\n      -> {tag}")
    return out
def guide_lines(d):
    g = d.get("guide")
    return [f"\nLEAD GUIDANCE (from the lead agent {d['lead']}; read it before choosing an approach):\n  {g['text']}"] if g else []
def doubts(run):
    p = f"{rd(run)}/doubts.md"
    return open(p).read().strip().splitlines() if os.path.exists(p) else []
def parents_of(d, k):
    return sorted(int(p) for p, n in d["nodes"].items() if any(k in r["children"] for r in n["routes"]))

# ---------------- views ----------------
def status_text(d, aid=None):
    run = d["run"]
    L = [f"Project {run} ({d['mode']}) — goals {sum(d['nodes'][str(i)]['verified'] for i in range(len(ROOTS)))}/{len(ROOTS)} verified — project checks used {d['used']}/{d['cap']} — probes used {d.get('probes_used', 0)}/{PROBE_CAP} — library searches used {d.get('searches_used', 0)}/{SEARCH_CAP}"]
    if aid:
        a = d["agents"][aid]
        if a.get("node") is None: L.append(f"Agent {aid}: you hold no claim (use `p2m frontier`, then `p2m claim <node>`).")
        else: L.append(f"Your claim: agent {aid}, node [{a['node']}] {d['nodes'][str(a['node'])]['name']}, checks left {a['budget'] - a['used']}")
    L += guide_lines(d)
    les = lessons(run)
    L.append("\nLESSONS shared by agents in this project (read before writing Lean):")
    L += les if les else ["  (none yet)"]
    lv = bool(aid) and is_lead(d, aid); dl = doubt_lines(d, run, lead_view=lv)
    if dl: L += ["\n" + (LEAD_DOUBT_NOTE if lv else DOUBT_NOTE)] + dl
    if d["defs"]:
        L.append("\nDefinitions added by agents (usable in any statement or proof; `p2m defs` prints their code):")
        L += [f"  {', '.join(x['names'])} — {x['desc']}  ({x['by']})" for x in d["defs"]]
    L.append("\nNodes:")
    for k in sorted(d["nodes"], key=int):
        n = d["nodes"][k]
        if n.get("withdrawn"): st = f"REFUTED IN LEAN ({n['withdraw_reason']}); withdrawn, do not cite it"
        elif n["verified"]: st = "VERIFIED"
        elif n["routes"]:
            st = "OPEN (proved conditionally; waiting on " + " | ".join(
                ",".join(f"[{c}]" for c in r["children"] if not d["nodes"][str(c)]["verified"]) or "-" for r in n["routes"]) + ")"
        else: st = "OPEN"
        c = live_claim(d, int(k)); who = f", claimed by {c['agent']}" if c and not n["verified"] else ""
        if n.get("fails") and not n["verified"]: who += f", {n['fails']} failed attempt(s)"
        if n.get("best_ckpt") and not n["verified"]: who += f", best checkpoint: {n['best_ckpt']['gaps']} gap(s) left"
        L.append(f"[{k}]{' GOAL' if n.get('root') else ''} {n['name']}  {st}{who}\n    : {one(n['type'])}" + (f"\n    -- {n['desc']}" if n.get("desc") else ""))
    if aid and d["agents"][aid].get("node") is not None:
        a = d["agents"][aid]; nid = a["node"]
        us = usable(d, nid)
        if d["mode"] != "direct":
            L.append("\nLemmas you may CITE by name in your proof instead of re-proving them "
                     "(verified, or not yet proved — citing an unproved one makes your node wait for it):")
            L += [f"  {d['nodes'][str(k)]['name']} : {one(d['nodes'][str(k)]['type'])}"
                  f"{'' if d['nodes'][str(k)]['verified'] else '   (not yet proved)'}" for k in us] or ["  (none)"]
        lf = d["nodes"][str(nid)].get("last_fail")
        if lf: L.append(f"\nPrevious failed attempt on your node: {lf['sub']}\n  first error: {lf['err']}\n  (you may start from it)")
        L += checkpoint_lines(d["nodes"][str(nid)])
    return "\n".join(L)

def frontier_text(d, aid):
    need = needed_set(d); demand = {}
    for k, n in d["nodes"].items():
        for c in children_all(n): demand[c] = demand.get(c, 0) + 1
    L = [f"Project {d['run']}: goals verified {sum(d['nodes'][str(i)]['verified'] for i in range(len(ROOTS)))}/{len(ROOTS)}; project checks used {d['used']}/{d['cap']}."]
    a = d["agents"][aid]
    if a.get("node") is not None: L.append(f"You currently hold node [{a['node']}].")
    L.append("Open nodes (unproved, no proof submitted yet):")
    rows = []
    for k in sorted(d["nodes"], key=int):
        n = d["nodes"][k]
        if n["verified"] or n["routes"]: continue
        if d["mode"] == "direct" and not n.get("root"): continue
        c = live_claim(d, int(k)); who = f"claimed by {c['agent']}" if c else "UNCLAIMED"
        kind = "GOAL" if n.get("root") else ("needed by a goal" if int(k) in need else "helper (not yet cited)")
        rows.append(f"  [{k}] {n['name']}  {who} | {kind} | proofs waiting on it: {demand.get(int(k), 0)}"
                    f"{' | has a failed attempt' if n.get('last_fail') else ''}"
                    f"{' | STUCK (' + str(n.get('dead_claims', 0)) + ' claims ended without a proof)' if is_stuck(d, int(k)) else ''}\n      : {one(n['type'])}"
                    + (f"\n      -- {n['desc']}" if n.get("desc") else ""))
    L += rows or ["  (none)"]
    waiting = [k for k in sorted(d["nodes"], key=int) if not d["nodes"][k]["verified"] and d["nodes"][k]["routes"]]
    if waiting:
        L.append("Proved conditionally (claimable: add an ALTERNATIVE proof that avoids a stuck lemma; the node is verified as soon as any one of its proofs is complete):")
        for k in waiting:
            n = d["nodes"][k]; c = live_claim(d, int(k)); who = f"claimed by {c['agent']}" if c else "UNCLAIMED"
            opts = " | ".join(",".join(f"[{x}]{'(' + str(d['nodes'][str(x)].get('fails', 0)) + ' fails)' if d['nodes'][str(x)].get('fails') else ''}"
                                       for x in r["children"] if not d["nodes"][str(x)]["verified"]) or "-" for r in n["routes"])
            L.append(f"  [{k}] {n['name']}  {who} | {len(n['routes'])} proof(s), waiting on {opts}")
    return "\n".join(L)

def search_text(d, run, q):
    toks = [t.lower() for t in re.findall(r"[\w'.]+", q)]
    hits = []
    for k, n in d["nodes"].items():
        hay = f"{n['name']} {n['type']} {n.get('desc','')}".lower()
        s = sum(hay.count(t) for t in toks)
        if s: hits.append((s, f"node [{k}] {n['name']} ({'VERIFIED' if n['verified'] else 'open'}) : {one(n['type'])}" + (f"\n      -- {n['desc']}" if n.get('desc') else "")))
    for x in d["defs"]:
        hay = f"{' '.join(x['names'])} {x['desc']} {x['code']}".lower()
        s = sum(hay.count(t) for t in toks)
        if s: hits.append((s, f"definition {', '.join(x['names'])} — {x['desc']}"))
    hits.sort(key=lambda h: -h[0])
    return "\n".join(h[1] for h in hits[:12]) or "(no matches in this project; Mathlib itself is searchable from Lean with `exact?`, `apply?`, `#check`)"

def show_text(d, run, k):
    if str(k) not in d["nodes"]: return f"No node [{k}]."
    n = d["nodes"][str(k)]
    L = [f"[{k}] {n['name']} — {'VERIFIED' if n['verified'] else ('proved conditionally' if n['routes'] else 'open')}",
         f"statement: {one(n['type'])}"]
    if n.get("desc"): L.append(f"description: {n['desc']}")
    for r in n["routes"]:
        L.append(f"\n--- accepted {r['kind']} ({r['sub']}), cites {r['children']} ---")
        L.append(open(f"{rd(run)}/{r['sub']}").read())
    return "\n".join(L)

# ---------------- actions ----------------
def get_agent(aid):
    reg = json.load(open(AGENTS)) if os.path.exists(AGENTS) else {}
    if aid not in reg: sys.exit(f"Unknown agent id {aid}")
    return reg[aid]

def charge(d, a, nid):
    a["probes_since_check"] = 0
    a["used"] += 1; a["total"] = a.get("total", 0) + 1; d["used"] += 1
    c = d["claims"].get(str(nid))
    if c: c["last"] = time.time()

def common_checks(d, a, aid, run, path):
    nid = a.get("node")
    c = d["claims"].get(str(nid)) if nid is not None else None
    if c is None or c["agent"] != aid:
        a["node"] = None; save(run, d)
        return None, None, "REJECTED (no check used): you hold no claim. Run `p2m frontier`, then `p2m claim <node>`."
    if d["nodes"][str(nid)]["verified"]: return None, None, f"Node [{nid}] is already VERIFIED."
    if a["used"] >= a["budget"]: return None, None, "REJECTED: your checks for this claim are used up. `p2m release` and pick another node."
    if d["used"] >= d["cap"]: return None, None, "REJECTED: the project's check budget is exhausted. Stop and report."
    try: code = open(path).read()
    except Exception as e: return None, None, f"REJECTED (no check used): cannot read {path}: {e}"
    for pat in FORBID:
        if re.search(pat, code): return None, None, f"REJECTED (no check used): forbidden token matching /{pat}/."
    return nid, code, None

def seqno(run):
    p = f"{rd(run)}/log.jsonl"
    return (sum(1 for _ in open(p)) if os.path.exists(p) else 0) + 1

def submit(kind, aid, path):
    run = get_agent(aid)
    with Lock(run):
        d = load(run); a = d["agents"][aid]
        if d["mode"] == "direct" and kind != "prove": return print("REJECTED: only `prove` is available in this mode.")
        nid, code, err = common_checks(d, a, aid, run, path)
        if err: return print(err)
        n = d["nodes"][str(nid)]
        if kind == "prove":
            if re.search(r"^\s*axiom\b", code, re.M): return print("REJECTED (no check used): `axiom` is not allowed in a proof (use `sketch`).")
            axs, body = [], code
        else:
            axs, body, e = extract_axioms(code)
            if e: return print(f"REJECTED (no check used; sketch format): {e}")
        us = usable(d, nid); us_names = {d["nodes"][str(k)]["name"]: k for k in us}
        new_axs = []
        for nm, t, ds, ln in axs:
            if nm in RESERVED: return print(f"REJECTED (no check used): lemma name `{nm}` is reserved.")
            k = node_by_name(d, nm)
            if k is not None and d["nodes"][str(k)].get("withdrawn"):
                return print(f"REJECTED (no check used): lemma `{nm}` was refuted in Lean ({d['nodes'][str(k)]['withdraw_reason']}). "
                             "State a corrected lemma under a new name.")
            if k is not None:
                if norm(d["nodes"][str(k)]["type"]) != norm(t):
                    return print(f"REJECTED (no check used): `{nm}` already names a different lemma in the DAG; rename yours.")
                if k not in us: return print(f"REJECTED (no check used): using `{nm}` here would create a cycle.")
                continue
            new_axs.append((nm, t, ds, ln))
    if new_axs:   # v7.2: every sketched lemma must be a proposition; data (a map, an object) must come from `define`
        pre = PREAMBLE + defs_code(run) + "\n" + "\n".join(f"axiom {d['nodes'][str(k)]['name']} : {one(d['nodes'][str(k)]['type'])}" for k in us) + "\n"
        pre += "\n".join(f"example : Prop := ({one(t)})" for nm, t, ds, ln in new_axs) + "\n"
        pmsgs, pok = axle(pre)
        if pok:
            ln0 = pre.count("\n") - len(new_axs) + 1
            for m in pmsgs:
                if m[0] == "error" and "expected to have type" in m[3] and "Prop" in m[3].split("expected to have type")[-1][:40]:
                    bad = new_axs[min(max(m[1] - ln0, 0), len(new_axs) - 1)][0]
                    return print(f"REJECTED (no check used): lemma `{bad}` is not a proposition: its statement is data (a map, an object, a number), "
                                 "and a sketch lemma must be a statement that can be proved. Introduce data with `define` first "
                                 "(each definition with a `/-- description -/`), then state lemmas about it.")
            for m in pmsgs:   # v7.4.2: a statement that does not elaborate on its own would break every later check
                if m[0] == "error":   # everything before the new statements compiled in earlier checks
                    bad = new_axs[min(max(m[1] - ln0, 0), len(new_axs) - 1)][0]
                    return print(f"REJECTED (no check used): the statement of lemma `{bad}` does not elaborate on its own: {' '.join(m[3].split())[:300]}\n"
                                 "State lemmas as plain propositions (no `by` blocks or proofs inside a statement; pass such facts as hypotheses).")
    with Lock(run):
        d = load(run); a = d["agents"][aid]; n = d["nodes"][str(nid)]
        c = d["claims"].get(str(nid))
        if c is None or c["agent"] != aid: return print("REJECTED (no check used): your claim lapsed while checking the lemma statements. Run `next`.")
        charge(d, a, nid)
        seq = seqno(run); sub = f"subs/{seq:03d}_{aid}_{kind}_n{nid}.lean"; open(f"{rd(run)}/{sub}", "w").write(code)
        rec = {"seq": seq, "agent": aid, "node": nid, "kind": kind, "sub": sub, "ok": False}
        ctx_lines = defs_code(run).split("\n") + [""]
        ctx_lines += [f"axiom {d['nodes'][str(k)]['name']} : {one(d['nodes'][str(k)]['type'])}" for k in us]
        base, axmap = PREAMBLE.count("\n"), {}
        for nm, t, ds, ln in new_axs:
            start = base + 1 + len(ctx_lines)
            tl = f"axiom {nm} : {t}".split("\n")
            for i in range(len(tl)): axmap[start + i] = (ln + i, nm)
            ctx_lines += tl
        head = PREAMBLE + "\n".join(ctx_lines) + "\n" + f"namespace N{nid}\n"
        cs = head.count("\n") + 1
        text = head + body.rstrip() + f"\nend N{nid}\ntheorem {n['name']} : {n['type']}\n  := @N{nid}.{n['name']}\n#print axioms {n['name']}\n"
        msgs, okb = axle(text)
        if not okb:
            a["used"] -= 1; a["total"] -= 1; d["used"] -= 1; save(run, d)
            return print(f"Backend problem, no check charged: {msgs}. Wait a minute and resubmit.")
        used = axioms_of(msgs, n["name"])
        allowed = STD_AXIOMS | set(us_names) | {nm for nm, _, _, _ in new_axs}
        problems = []
        if has_error(msgs) or used is None:
            problems.append(fmt(msgs, cs, code.count("\n") + 1, axmap, n["name"], n["type"]))
        elif not used <= allowed:
            problems.append(f"Non-standard axioms used: {sorted(used - allowed)}")
        else:
            banned = {norm(n["type"])} | {norm(d["nodes"][str(x)]["type"]) for x in dependents(d, nid)}
            for nm, t, _, _ in new_axs:
                if norm(t) in banned: problems.append(f"lemma `{nm}` restates the goal or a node that depends on it (circular).")
        if problems:
            msg = "\n".join(problems)
            n["last_fail"] = {"sub": f"{rd(run)}/{sub}", "err": first_error(msg)}; n["fails"] = n.get("fails", 0) + 1
            print(f"FAILED ✗ node [{nid}] {n['name']}.\n{msg}")
            if a["used"] >= a["budget"]:
                d["claims"].pop(str(nid), None); a["node"] = None; end_claim_unproved(d, nid)
                print(f"Your {CLAIM_BUDGET} checks for this node are used up; your claim was released (your last attempt stays visible).")
        else:
            cited = {us_names[x] for x in used if x in us_names}
            cited |= {k for nm, k in us_names.items() if re.search(r"(?<![\w.'])" + re.escape(nm) + r"(?![\w'])", body)}
            kids = sorted(cited); lib = []
            new_ids = []
            for nm, t, ds, _ in new_axs:   # every declared lemma becomes a node; unused ones are shared helpers
                cid = len(d["nodes"])
                d["nodes"][str(cid)] = {"id": cid, "name": nm, "type": t, "desc": ds, "routes": [], "verified": False, "last_fail": None, "by": aid}
                (kids if nm in used else lib).append(cid); new_ids.append(cid)
            for cid in new_ids:            # statement dependencies: lemmas named inside this lemma's statement
                d["nodes"][str(cid)]["tdeps"] = name_refs(d, d["nodes"][str(cid)]["type"], exclude=cid)
            if lib: print("Shared helper lemmas registered (not used by this proof, citable by others): "
                          + ", ".join(f"[{c}] {d['nodes'][str(c)]['name']}" for c in lib))
            n["routes"].append({"kind": kind, "sub": sub, "children": kids})
            rec["ok"] = True; rec["children"] = kids; n["last_fail"] = None
            d["claims"].pop(str(nid), None); a["node"] = None
            recompute(d)
            if n["verified"]: print(f"VERIFIED ✓ node [{nid}] {n['name']}.")
            else:
                print(f"ACCEPTED ✓ node [{nid}] {n['name']} is proved conditionally on: "
                      + ", ".join(f"[{c}] {d['nodes'][str(c)]['name']}" for c in kids if not d['nodes'][str(c)]['verified'])
                      + ". It becomes VERIFIED automatically once those are proved.")
            undescribed = [nm for nm, _, ds, _ in new_axs if not ds]
            if undescribed: print("Note: add a `/-- description -/` above each lemma next time: " + ", ".join(undescribed))
        log(run, rec); save(run, d)
        print(f"Checks used on this claim: {a['used']}/{a['budget']}. Project checks: {d['used']}/{d['cap']}. Goals verified: {sum(d['nodes'][str(i)]['verified'] for i in range(len(ROOTS)))}/{len(ROOTS)}.")

CKPT_FORBID = [p for p in FORBID if p != r"\bsorry\b"]   # checkpoint: `sorry` marks the gaps

def axle_sorry_lemmas(text):
    """AXLE sorry2lemma: each `sorry` becomes a lemma whose statement is the exact goal at that gap. Returns a list of statements, or None."""
    url = AXLE.replace("/check", "/sorry2lemma")
    body = json.dumps({"content": text, "environment": "lean-4.36.0", "timeout_seconds": 180}).encode()
    try:
        res = json.load(urllib.request.urlopen(urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"}), timeout=400))
    except Exception:
        return None
    out = []
    for m in re.finditer(r"(?ms)^(?:lemma|theorem)\s+(\S*sorried\S*)\s(.*?):=\s*sorry\s*$", res.get("content", "")):
        out.append(" ".join(m[2].split()))
    return out

def checkpoint_lines(n):
    out = []
    for key, title in (("best_ckpt", "Best checkpoint on this node (fewest gaps, compiles)"), ("last_ckpt", "Latest checkpoint on this node")):
        c = n.get(key)
        if not c or (key == "last_ckpt" and n.get("best_ckpt") and c["sub"] == n["best_ckpt"]["sub"]): continue
        out.append(f"\n{title}: {c['sub']} by {c['agent']} — {c['errors']} error(s), {c['gaps']} gap(s). Start from it:")
        out += [f"  gap at line {g['line']}: {g['goal']}" for g in c["gap_list"][:8]]
        if c.get("first_error"): out.append(f"  first error: {c['first_error']}")
    return out

def checkpoint(aid, path):
    run = get_agent(aid)
    with Lock(run):
        d = load(run); a = d["agents"][aid]
        nid = a.get("node")
        c = d["claims"].get(str(nid)) if nid is not None else None
        if c is None or c["agent"] != aid:
            a["node"] = None; save(run, d)
            return print("REJECTED (no check used): you hold no claim. Run `p2m next` (or `claim`) first.")
        n = d["nodes"][str(nid)]
        if n["verified"]: return print(f"Node [{nid}] is already VERIFIED.")
        if d["mode"] == "dag" and n.get("root") and not n["routes"]:
            # v7.1: in a team, a checkpointed goal leaves the other agents with nothing to claim. Split it first.
            return print("REJECTED (no check used): in a team, split the goal with `sketch` first: state each gap as a lemma "
                         "(`axiom name : statement` with a `/-- description -/`) so the other agents can claim them. "
                         "`checkpoint` is for lemma nodes and for a goal that already has a sketch.")
        if a["used"] >= a["budget"]: return print("REJECTED: your checks for this claim are used up. `p2m release`, then `p2m next`.")
        if d["used"] >= d["cap"]: return print("REJECTED: the project's check budget is exhausted. Stop and report.")
        try: code = open(path).read()
        except Exception as e: return print(f"REJECTED (no check used): cannot read {path}: {e}")
        for pat in CKPT_FORBID:
            if re.search(pat, code): return print(f"REJECTED (no check used): forbidden token matching /{pat}/.")
        if re.search(r"^\s*axiom\b", code, re.M): return print("REJECTED (no check used): no `axiom` in a checkpoint; mark gaps with `sorry`.")
        gap_lines = [i + 1 for i, ln in enumerate(code.split("\n")) if re.search(r"\bsorry\b", ln.split("--")[0])]
        us = usable(d, nid)
        charge(d, a, nid)
        seq = seqno(run); sub = f"subs/{seq:03d}_{aid}_checkpoint_n{nid}.lean"; open(f"{rd(run)}/{sub}", "w").write(code)
        ctx_lines = defs_code(run).split("\n") + [""]
        ctx_lines += [f"axiom {d['nodes'][str(k)]['name']} : {one(d['nodes'][str(k)]['type'])}" for k in us]
        head = PREAMBLE + "\n".join(ctx_lines) + "\n" + f"namespace N{nid}\n"
        cs = head.count("\n") + 1; clen = code.count("\n") + 1
        text = head + code.rstrip() + f"\nend N{nid}\ntheorem {n['name']} : {n['type']}\n  := @N{nid}.{n['name']}\n"
        save(run, d)
    states, msgs, okb = axle_goals(text)
    with Lock(run):
        d = load(run); a = d["agents"][aid]; n = d["nodes"][str(nid)]
        if not okb:
            a["used"] -= 1; a["total"] -= 1; d["used"] -= 1; save(run, d)
            return print(f"Backend problem, no check charged: {msgs}. Wait a minute and retry.")
        errs = [m for m in msgs if m[0] == "error"]
        err_txt = fmt(errs, cs, clen, None, n["name"], n["type"]).strip() if errs else ""
        bystate = {}
        for L, st in states:
            if cs <= L < cs + clen: bystate.setdefault(L - cs + 1, st)
        gap_list = []
        lem = axle_sorry_lemmas(text) if gap_lines else []
        for i, gl in enumerate(gap_lines):
            if lem and len(lem) == len(gap_lines): goal = "proves " + _short(lem[i], 700)
            else: goal = "(goal not available; run `goals` on your file to see it)"
            gap_list.append({"line": gl, "goal": goal})
        rec = {"agent": aid, "sub": f"{rd(run)}/{sub}", "errors": len(errs), "gaps": len(gap_lines), "gap_list": gap_list,
               "first_error": first_error(err_txt) if err_txt else "", "t": time.time()}
        n["last_ckpt"] = rec
        b = n.get("best_ckpt")
        if not errs and (b is None or len(gap_lines) <= b["gaps"]): n["best_ckpt"] = rec
        log(run, {"seq": seq, "agent": aid, "node": nid, "kind": "checkpoint", "sub": sub, "ok": not errs, "gaps": len(gap_lines), "errors": len(errs)})
        if errs:
            print(f"CHECKPOINT saved with {len(errs)} error(s) and {len(gap_lines)} gap(s). Fix the errors first; the gaps are listed below.\n{err_txt}")
        elif gap_lines:
            print(f"CHECKPOINT OK: the file compiles with {len(gap_lines)} gap(s) left. It is saved and shown to the next agent in `status`."
                  + (" In a team, consider turning large gaps into lemmas with `sketch`, so other agents can take them." if d["mode"] == "dag" else ""))
        else:
            print("CHECKPOINT OK with no gaps: this file is a complete proof. Submit it now with `prove` to verify the node.")
        for g in gap_list: print(f"  gap at line {g['line']}: {g['goal']}")
        if a["used"] >= a["budget"]:
            d["claims"].pop(str(nid), None); a["node"] = None; end_claim_unproved(d, nid)
            print(f"Your {CLAIM_BUDGET} checks for this claim are used up; your claim was released (your checkpoint stays visible). Run `next` to continue.")
        save(run, d)
        print(f"Checks used on this claim: {a['used']}/{a['budget']}. Project checks: {d['used']}/{d['cap']}. A checkpoint never verifies a node; only `prove` or `sketch` can.")

def define(aid, path):
    run = get_agent(aid)
    with Lock(run):
        d = load(run); a = d["agents"][aid]
        if d["mode"] == "direct": return print("REJECTED: `define` is not available in this mode.")
        nid, code, err = common_checks(d, a, aid, run, path)
        if err: return print(err)
        if re.search(r"^\s*axiom\b", code, re.M): return print("REJECTED (no check used): no axioms in definitions.")
        names, descs, e = parse_defs(code)
        if e: return print(f"REJECTED (no check used; define format): {e}")
        clash = [x for x in names if x in RESERVED or node_by_name(d, x) is not None or any(x in y["names"] for y in d["defs"])]
        if clash: return print(f"REJECTED (no check used): name already in use: {clash}")
        charge(d, a, nid)
        seq = seqno(run); sub = f"subs/{seq:03d}_{aid}_define.lean"; open(f"{rd(run)}/{sub}", "w").write(code)
        head = PREAMBLE + defs_code(run) + "\n"
        cs = head.count("\n") + 1
        text = head + code.rstrip() + "\n" + "".join(f"#print axioms {x}\n" for x in names)
        msgs, okb = axle(text)
        if not okb:
            a["used"] -= 1; a["total"] -= 1; d["used"] -= 1; save(run, d)
            return print(f"Backend problem, no check charged: {msgs}. Wait a minute and resubmit.")
        rec = {"seq": seq, "agent": aid, "node": nid, "kind": "define", "sub": sub, "ok": False, "names": names}
        bad = [x for x in names if (axioms_of(msgs, x) or set()) - STD_AXIOMS]
        if has_error(msgs) or bad:
            print("FAILED ✗ definitions rejected.\n" + fmt(msgs, cs, code.count("\n") + 1)
                  + (f"\nNon-standard axioms in: {bad}" if bad else ""))
        else:
            with open(f"{rd(run)}/defs.lean", "a") as f: f.write(f"\n-- added by {aid}\n" + code.rstrip() + "\n")
            d["defs"].append({"names": names, "desc": "; ".join(descs), "code": code, "by": aid})
            rec["ok"] = True
            print(f"DEFINED ✓ {', '.join(names)}. They are now available in every statement and proof of this project. Your claim on [{nid}] continues.")
        log(run, rec); save(run, d)
        print(f"Checks used on this claim: {a['used']}/{a['budget']}. Project checks: {d['used']}/{d['cap']}.")

def end_claim_unproved(d, k):
    """A claim on node k ended without a new proof (release, budget used up, or lapsed)."""
    n = d["nodes"].get(str(k))
    if n is not None and not n["verified"]:
        n["dead_claims"] = n.get("dead_claims", 0) + 1

def claim(aid, node):
    run = get_agent(aid)
    with Lock(run):
        d = load(run); a = d["agents"][aid]
        if str(node) not in d["nodes"]: return print(f"REJECTED: no node [{node}].")
        n = d["nodes"][str(node)]
        if d["mode"] == "direct" and not n.get("root"): return print("REJECTED: only goals can be claimed in this mode.")
        if a.get("node") is not None and live_claim(d, a["node"]) and d["claims"][str(a["node"])]["agent"] == aid and a["node"] != node:
            return print(f"REJECTED: you already hold node [{a['node']}]. Finish it or `p2m release` first.")
        if n["verified"]: return print(f"REJECTED: node [{node}] is already VERIFIED. Pick another.")
        c = live_claim(d, node)
        if c and c["agent"] != aid: return print(f"REJECTED: node [{node}] is claimed by {c['agent']}. Pick another or wait.")
        old = d["claims"].get(str(node))
        if old and not c: end_claim_unproved(d, node)          # a lapsed claim ended without a proof
        now = time.time(); d["claims"][str(node)] = {"agent": aid, "since": now, "last": now}
        a.update({"node": node, "budget": CLAIM_BUDGET, "used": 0}); a.setdefault("claims", []).append(node)
        log(run, {"kind": "claim", "agent": aid, "node": node, "seq": 0, "ok": True}); save(run, d)
    alt = (" It already has a conditional proof waiting on unproved lemmas; anything you submit is added as an ALTERNATIVE proof"
           " (the node is verified as soon as any one of its proofs has all its lemmas verified), so avoid the stuck lemmas.") if n["routes"] else ""
    print(f"CLAIMED node [{node}] {n['name']}. You have {CLAIM_BUDGET} checks for it.{alt} Run `p2m status` for citable lemmas and any previous attempt.")

def is_stuck(d, k):
    n = d["nodes"][str(k)]
    return not n["verified"] and n.get("dead_claims", 0) >= STUCK_CLAIMS

def is_blocked(d, k, seen=None):
    """Unverified, and every way to prove it runs into a stuck node."""
    seen = set() if seen is None else seen
    n = d["nodes"][str(k)]
    if n["verified"] or k in seen: return False
    seen = seen | {k}
    if not n["routes"]: return is_stuck(d, k)
    return all(any(is_stuck(d, c) or is_blocked(d, c, seen) for c in r["children"] if not d["nodes"][str(c)]["verified"])
               for r in n["routes"])

def pick_next(d):
    """(node, reason) for the most urgent claimable node, ('WAIT', msg) or ('DONE', msg)."""
    if roots_done(d): return "DONE", "All goals are VERIFIED. Stop and report."
    if d.get("disproved_goal"): return "DONE", "A goal was DISPROVED in Lean: its pinned statement is false. Stop and report."
    if d["used"] >= d["cap"]: return "DONE", "The project's check budget is exhausted. Stop and report."
    need = needed_set(d); demand = {}
    for k, n in d["nodes"].items():
        for c in children_all(n): demand[c] = demand.get(c, 0) + 1
    free = lambda k: live_claim(d, k) is None
    nodes = [int(k) for k in d["nodes"] if not d["nodes"][k]["verified"]]
    if d["mode"] == "direct":
        roots = [k for k in nodes if d["nodes"][str(k)].get("root") and free(k)]
        if roots: return roots[0], "the goal"
        return "WAIT", "The goal is claimed. Run `next` again in a minute."
    # v7: no automatic re-routing. Every open lemma the goals need is a candidate, stuck ones included:
    # most-awaited first, then fewest claims that ended without a proof, then oldest.
    opn = [(-demand.get(k, 0), d["nodes"][str(k)].get("dead_claims", 0), k) for k in nodes
           if not d["nodes"][str(k)]["routes"] and k in need and free(k)]
    if opn:
        k = sorted(opn)[0][2]
        if d["nodes"][str(k)].get("root"): return k, "a goal"
        if is_stuck(d, k):
            return k, (f"a STUCK lemma the goal needs ({d['nodes'][str(k)].get('dead_claims', 0)} claims ended without a proof, "
                       f"{demand.get(k, 0)} proof(s) wait on it). Start from what earlier agents left (below), not from scratch")
        return k, f"an open lemma the goal needs ({demand.get(k, 0)} proof(s) wait on it)"
    return "WAIT", "All remaining work is claimed by other agents. Run `sleep 60`, then `next` again."

def next_cmd(aid):
    run = get_agent(aid)
    with Lock(run):
        d = load(run); a = d["agents"][aid]
        log(run, {"kind": "next", "agent": aid, "node": -1, "seq": 0, "ok": True})
        k = a.get("node")
        if k is not None and live_claim(d, k) and d["claims"][str(k)]["agent"] == aid and not d["nodes"][str(k)]["verified"] \
           and a["used"] < a["budget"] and d["used"] < d["cap"]:
            return print(f"You still hold node [{k}] {d['nodes'][str(k)]['name']} with {a['budget'] - a['used']} checks left. "
                         f"Keep working on it, or run `release` and then `next`.")
        if k is not None and (not live_claim(d, k) or d["claims"].get(str(k), {}).get("agent") != aid or d["nodes"][str(k)]["verified"]):
            a["node"] = None
        pick, why = pick_next(d)
        if pick in ("DONE", "WAIT"):
            save(run, d); return print(f"{pick}: {why}")
    claim(aid, pick)
    d2 = load(run); c = d2["claims"].get(str(pick))
    if not c or c["agent"] != aid: return print("Another agent took that node a moment ago. Run `next` again.")
    n = d2["nodes"][str(pick)]
    hand = []
    if n.get("last_fail"): hand.append(f"  last failed attempt: {n['last_fail']['sub']}\n    first error: {n['last_fail']['err']}")
    hand += checkpoint_lines(n)
    if hand or is_stuck(d2, pick): hand.append("  Lessons from earlier agents are in `status`; their files are in work/ (you may read them).")
    par = parents_of(d2, pick)
    if par and not n.get("root") and (is_stuck(d2, pick) or doubts(run)):
        hand.append(f"  If you find this lemma false as stated (for example, a missing hypothesis), re-route instead of stopping: `claim {par[0]}` and `sketch` it again "
                    f"with a corrected lemma; node [{par[0]}] keeps its other routes and is verified as soon as any route is.")
    if d2.get("doubt_status"): hand.append("  The lead refuted doubts that agents raised; see `status` for each one and the wrong step.")
    if n.get("reopened"): hand.append(f"  REOPENED: {n['reopened']}. Split this node again with `sketch`, using a corrected lemma.")
    g = d2.get("guide")
    if g: hand.append(f"  LEAD GUIDANCE: {g['text']}")
    print(f"ASSIGNED by `next`: node [{pick}] {n['name']} — {why}\n  statement: {one(n['type'])}"
          + (f"\n  description: {n['desc']}" if n.get("desc") else "")
          + ("\nHANDOFF from earlier agents:\n" + "\n".join(hand) if hand else "")
          + "\nWhen you are done, out of checks, or stuck: `release` if you still hold it, then run `next` again.")

PROBE_FORBID = [p for p in FORBID if p not in (r"\bsorry\b", r"\badmit\b")]   # sorry is fine in a probe

def probe_cmd(aid, path):
    run = get_agent(aid)
    with Lock(run):
        d = load(run); a = d["agents"][aid]
        used = d.get("probes_used", 0)
        if used >= PROBE_CAP: return print(f"REJECTED: the project's {PROBE_CAP} probes are used up. Use compile checks instead.")
        if is_lead(d, aid):
            if a.get("probes", 0) >= LEAD_PROBES: return print(f"REJECTED: the lead's {LEAD_PROBES} probes are used up.")
        elif a.get("probes_since_check", 0) >= COMMIT_EVERY:
            return print(f"COMMIT FIRST (no probe used): you have run {a['probes_since_check']} probes/goals since your last real check. "
                         "Commit now with `prove`, `sketch`, or `checkpoint` (claim a node first if needed). "
                         "`checkpoint` accepts a file that still has `sorry` gaps: it compiles it, lists each gap with its goal, and saves it for the next agent.")
        try: code = open(path).read()
        except Exception as e: return print(f"REJECTED (no probe used): cannot read {path}: {e}")
        for pat in PROBE_FORBID:
            if re.search(pat, code): return print(f"REJECTED (no probe used): forbidden token matching /{pat}/.")
        if re.search(r"^\s*axiom\b", code, re.M): return print("REJECTED (no probe used): no `axiom` in probes; state a test as `example : ... := by sorry`.")
        d["probes_used"] = used + 1; a["probes"] = a.get("probes", 0) + 1; a["probes_since_check"] = a.get("probes_since_check", 0) + 1
        nodes = [k for k in sorted(d["nodes"], key=int) if not d["nodes"][k].get("root")]
        ctx = defs_code(run).split("\n") + [""] + [f"axiom {d['nodes'][k]['name']} : {one(d['nodes'][k]['type'])}" for k in nodes]
        head = PREAMBLE + "\n".join(ctx) + f"\nnamespace Probe_{aid}\n"
        cs = head.count("\n") + 1
        text = head + code.rstrip() + f"\nend Probe_{aid}\n"
        save(run, d)
    msgs, okb = axle(text)
    if not okb:
        with Lock(run):
            d = load(run); d["probes_used"] -= 1; d["agents"][aid]["probes"] -= 1; save(run, d)
        return print(f"Backend problem, no probe charged: {msgs}. Wait a minute and resubmit.")
    out = fmt(msgs, cs, code.count("\n") + 1)
    log(run, {"kind": "probe", "agent": aid, "node": a.get("node", -1) if a.get("node") is not None else -1, "seq": 0, "ok": not has_error(msgs)})
    print((out.strip() or "No messages: everything in the probe elaborated.")
          + f"\nProbes used: {used + 1}/{PROBE_CAP} (compile checks unaffected; nothing recorded on any node).")

def _http_json(url, body=None, timeout=30):
    req = urllib.request.Request(url, data=(json.dumps(body).encode() if body is not None else None),
                                 headers={"Content-Type": "application/json", "User-Agent": "p2m-research-platform"})
    with urllib.request.urlopen(req, timeout=timeout) as r: return json.load(r)

def _short(t, n): t = " ".join(str(t).split()); return t if len(t) <= n else t[:n - 1] + "…"

def _leansearch(q):
    res = _http_json("https://leansearch.net/search", {"query": [q], "num_results": 5})
    hits = res[0] if res and isinstance(res[0], list) else res
    out = []
    for h in hits[:5]:
        r = h.get("result", h)
        name = ".".join(r.get("name", [])) if isinstance(r.get("name"), list) else r.get("name", "?")
        mod = ".".join(r.get("module_name", [])) if isinstance(r.get("module_name"), list) else r.get("module_name", "")
        out.append(f"- {name}  [{r.get('kind', '')}, {mod}]\n    : {_short(r.get('type') or r.get('signature', ''), 400)}"
                   + (f"\n    -- {_short(r.get('informal_description', ''), 220)}" if r.get("informal_description") else ""))
    return "\n".join(out) or "(no results)"

def _leanexplore(q):
    res = _http_json("https://www.leanexplore.com/api/v2/search?" + urllib.parse.urlencode({"q": q, "limit": 5, "packages": "Mathlib"}))
    out = []
    for r in res.get("results", [])[:5]:
        sig = (r.get("source_text") or "").split(":=")[0]
        out.append(f"- {r.get('name', '?')}  [{r.get('module', '')}]\n    : {_short(sig, 400)}"
                   + (f"\n    -- {_short(r.get('informalization') or r.get('docstring') or '', 220)}" if (r.get("informalization") or r.get("docstring")) else ""))
    return "\n".join(out) or "(no results)"

def _theoremsearch(q):
    res = _http_json("https://api.theoremsearch.com/graph/embedding?" + urllib.parse.urlencode(
        {"query": q, "formality": "formal", "sources": "Lean Repo", "n_results": 5}))
    out = []
    for r in res.get("results", [])[:5]:
        body = (r.get("body") or "").split(":=")[0]
        out.append(f"- {r.get('name', '?')}  [{r.get('kind', '')}, {r.get('title', '')}]\n    : {_short(body, 400)}"
                   + (f"\n    -- {_short(r.get('slogan', ''), 220)}" if r.get("slogan") else ""))
    return "\n".join(out) or "(no results)"

ENGINE_FN = {"leansearch": _leansearch, "leanexplore": _leanexplore, "theoremsearch": _theoremsearch}

def _libsearch_all(q):
    """Ask every configured engine; a failing engine is reported but does not sink the others."""
    parts, ok = [], False
    for e in LIBSEARCH_ENGINES:
        fn = ENGINE_FN.get(e)
        if fn is None: parts.append(f"[{e}] unknown engine (skipped)"); continue
        try: txt = fn(q); ok = True
        except Exception as ex: txt = f"(service problem: {_short(ex, 150)})"
        parts.append(txt if len(LIBSEARCH_ENGINES) == 1 else f"[{e}]\n{txt}")
    if not ok: raise RuntimeError("; ".join(parts))
    return "\n".join(parts)

def _loogle(q):
    res = _http_json("https://loogle.lean-lang.org/json?q=" + urllib.parse.quote(q))
    if "error" in res:
        sug = res.get("suggestions") or []
        return f"Loogle could not parse the query: {_short(res['error'], 300)}" + (f"\nSuggestions: {'; '.join(sug[:5])}" if sug else "")
    hits = res.get("hits", [])
    out = [_short(res.get("header", ""), 200)]
    for h in hits[:5]:
        out.append(f"- {h.get('name')}  [{h.get('module', '')}]\n    : {_short(h.get('type', ''), 400)}"
                   + (f"\n    -- {_short(h.get('doc') or '', 220)}" if h.get("doc") else ""))
    return "\n".join(out)

def libsearch_cmd(aid, kind, q):
    run = get_agent(aid)
    q = " ".join(q.split())[:300]
    if not q: return print("Empty query.")
    cpath = f"{rd(run)}/search_cache.json"
    with Lock(run):
        d = load(run)
        cache = json.load(open(cpath)) if os.path.exists(cpath) else {}
        key = f"{kind}|{q}" if (kind != "libsearch" or LIBSEARCH_ENGINES == ["leansearch"]) else f"{kind}[{','.join(LIBSEARCH_ENGINES)}]|{q}"
        if key in cache:
            return print(cache[key] + f"\n(cached; searches used {d.get('searches_used', 0)}/{SEARCH_CAP})")
        if d.get("searches_used", 0) >= SEARCH_CAP:
            return print(f"REJECTED: the project's {SEARCH_CAP} library searches are used up. Use `probe` with `exact?` or `#check`.")
    try:
        text = _libsearch_all(q) if kind == "libsearch" else _loogle(q)
    except Exception as e:
        return print(f"Search service problem, nothing charged: {_short(e, 200)}. Try again later, or use `probe`.")
    if text.startswith("Loogle could not parse"):
        return print(text + "\n(query not understood: nothing charged; Loogle takes constant names, lemma-name fragments in quotes, or patterns like `_ + 0 = _`)")
    text += "\nNote: these sites index a recent Mathlib, which can differ slightly from the checker's; confirm a name with one `probe` (`#check`) before relying on it."
    with Lock(run):
        d = load(run); d["searches_used"] = d.get("searches_used", 0) + 1
        cache = json.load(open(cpath)) if os.path.exists(cpath) else {}
        cache[key] = text; json.dump(cache, open(cpath, "w"), ensure_ascii=False)
        log(run, {"kind": kind, "agent": aid, "text": q, "ok": True, "node": -1, "seq": 0}); save(run, d)
        print(text + f"\n(searches used {d['searches_used']}/{SEARCH_CAP})")

def goals_cmd(aid, path):
    run = get_agent(aid)
    with Lock(run):
        d = load(run); a = d["agents"][aid]
        used = d.get("probes_used", 0)
        if used >= PROBE_CAP: return print(f"REJECTED: the project's {PROBE_CAP} probes are used up (goals share that budget).")
        if is_lead(d, aid):
            if a.get("probes", 0) >= LEAD_PROBES: return print(f"REJECTED: the lead's {LEAD_PROBES} probes are used up.")
        elif a.get("probes_since_check", 0) >= COMMIT_EVERY:
            return print(f"COMMIT FIRST (nothing used): you have run {a['probes_since_check']} probes/goals since your last real check. "
                         "Commit first with `prove`, `sketch`, or `checkpoint` (`checkpoint` accepts `sorry` gaps).")
        try: code = open(path).read()
        except Exception as e: return print(f"REJECTED (nothing used): cannot read {path}: {e}")
        for pat in PROBE_FORBID:
            if re.search(pat, code): return print(f"REJECTED (nothing used): forbidden token matching /{pat}/.")
        if re.search(r"^\s*axiom\b", code, re.M): return print("REJECTED (nothing used): no `axiom` here; use `sorry` for gaps.")
        d["probes_used"] = used + 1; a["probes"] = a.get("probes", 0) + 1; a["probes_since_check"] = a.get("probes_since_check", 0) + 1
        nodes = [k for k in sorted(d["nodes"], key=int) if not d["nodes"][k].get("root")]
        ctx = defs_code(run).split("\n") + [""] + [f"axiom {d['nodes'][k]['name']} : {one(d['nodes'][k]['type'])}" for k in nodes]
        head = PREAMBLE + "\n".join(ctx) + f"\nnamespace Goals_{aid}\n"
        cs = head.count("\n") + 1; clen = code.count("\n") + 1
        text = head + code.rstrip() + f"\nend Goals_{aid}\n"
        save(run, d)
    states, msgs, okb = axle_goals(text)
    if not okb:
        with Lock(run):
            d = load(run); d["probes_used"] -= 1; a2 = d["agents"][aid]; a2["probes"] -= 1; a2["probes_since_check"] -= 1; save(run, d)
        return print(f"Backend problem, nothing charged: {msgs}. Wait a minute and retry.")
    out, last, total = [], None, 0
    for L, st in states:
        if not (cs <= L < cs + clen) or st == last: continue
        last = st; blk = f"your file line {L - cs + 1}:\n{_short_block(st, 1500)}"
        total += len(blk)
        if total > 9000: out.append("(more proof states omitted)"); break
        out.append(blk)
    log(run, {"kind": "goals", "agent": aid, "node": -1, "seq": 0, "ok": not has_error(msgs)})
    errs = fmt([m for m in msgs if m[0] != "info"], cs, clen).strip()
    print(("\n".join(out) or "(no tactic proof states in your file)") + (f"\n--- messages ---\n{errs}" if errs else "")
          + f"\nProbes used: {used + 1}/{PROBE_CAP}; probes/goals since your last real check: {a.get('probes_since_check', 0)}/{COMMIT_EVERY}.")

def _short_block(t, n): return t if len(t) <= n else t[:n - 1] + "…"

def release(aid):
    run = get_agent(aid)
    with Lock(run):
        d = load(run); a = d["agents"][aid]; k = a.get("node")
        if k is None: return print("You hold no claim.")
        c = d["claims"].get(str(k))
        if c and c["agent"] == aid: d["claims"].pop(str(k)); end_claim_unproved(d, k)
        a["node"] = None; log(run, {"kind": "release", "agent": aid, "node": k, "seq": 0, "ok": True}); save(run, d)
    print(f"Released node [{k}].")

def add_lesson(aid, text):
    run = get_agent(aid)
    full = " ".join(text.split()); text = full[:MAX_LESSON_LEN]
    if not text: return print("Empty lesson ignored.")
    with Lock(run):
        if DOUBT_RE.search(full):   # v7.4.1: test the whole text, not only the stored prefix
            with open(f"{rd(run)}/doubts.md", "a") as f: f.write(f"- {text}  ({aid})\n")
            log(run, {"agent": aid, "kind": "doubt", "text": text, "ok": True, "node": -1, "seq": 0})
            return print("Sent to the LEAD only, as a DOUBT: unchecked doubts are not shown to teammates (in earlier runs most were wrong, and teammates who read them gave up). "
                         "The lead will refute it (then everyone sees it with the correction) or try to disprove the lemma in Lean.\n"
                         "If you are sure a lemma node is false, prove it yourself: `disprove <node> <file>`, where the file defines "
                         "`theorem disproof : ¬ (<statement exactly as status prints it>) := by ...` (a counterexample or a special case is enough; you may cite only VERIFIED nodes). "
                         "If Lean accepts it, the lemma is withdrawn and its parent reopened for a new split.\n"
                         "If you are sure a lemma is false but a disproof is out of reach (for example, it dropped a hypothesis the goal has), re-route instead of stopping: `claim` its parent and `sketch` the parent again with a corrected lemma (the parent keeps its other routes and is verified as soon as any route is).\n"
                         "A goal holds as stated: if your argument says a goal needs an extra hypothesis, one of its steps is wrong, so recheck it. "
                         "Keep working on your node with another approach, or `release` and run `next`.")
        les = lessons(run)
        if any(text.lower() in l.lower() for l in les): return print("Lesson already recorded.")
        if len(les) >= MAX_LESSONS: return print("Lessons list is full.")
        with open(f"{rd(run)}/lessons.md", "a") as f: f.write(f"- {text}  ({aid})\n")
        log(run, {"agent": aid, "kind": "lesson", "text": text, "ok": True, "node": -1, "seq": 0})
    print("Lesson recorded (free).")

# ---------------- v9: disprove ----------------
def disprove(aid, node, path):
    run = get_agent(aid)
    with Lock(run):
        d = load(run); a = d["agents"][aid]; k = str(node)
        if k not in d["nodes"]: return print(f"REJECTED: no node [{node}].")
        n = d["nodes"][k]
        if n["verified"]: return print(f"REJECTED: node [{node}] is VERIFIED, so it is true.")
        if n.get("withdrawn"): return print(f"Node [{node}] is already refuted.")
        if d["used"] >= d["cap"]: return print("REJECTED: the project's check budget is exhausted. Stop and report.")
        try: code = open(path).read()
        except Exception as e: return print(f"REJECTED (no check used): cannot read {path}: {e}")
        for pat in FORBID:
            if re.search(pat, code): return print(f"REJECTED (no check used): forbidden token matching /{pat}/.")
        if re.search(r"^\s*axiom\b", code, re.M): return print("REJECTED (no check used): no `axiom` in a disproof.")
        if not re.search(r"\btheorem\s+disproof\b", code): return print("REJECTED (no check used): the file must define `theorem disproof : ¬ (<statement>) := ...`.")
        ver = [int(x) for x, m in d["nodes"].items() if m["verified"] and not m.get("root")]
        d["used"] += 1; a["total"] = a.get("total", 0) + 1; a["probes_since_check"] = 0
        seq = seqno(run); sub = f"subs/{seq:03d}_{aid}_disprove_n{node}.lean"; open(f"{rd(run)}/{sub}", "w").write(code)
        ctx_lines = defs_code(run).split("\n") + [""] + [f"axiom {d['nodes'][str(x)]['name']} : {one(d['nodes'][str(x)]['type'])}" for x in ver]
        head = PREAMBLE + "\n".join(ctx_lines) + "\n" + f"namespace D{node}\n"
        cs = head.count("\n") + 1
        text = head + code.rstrip() + f"\nend D{node}\ntheorem disproof_check_{node} : ¬ ({n['type']})\n  := @D{node}.disproof\n#print axioms disproof_check_{node}\n"
        save(run, d)
    msgs, okb = axle(text)
    with Lock(run):
        d = load(run); n = d["nodes"][k]
        if not okb:
            d["used"] -= 1; save(run, d); return print(f"Backend problem, no check charged: {msgs}. Wait a minute and retry.")
        used = axioms_of(msgs, f"disproof_check_{node}")
        allowed = STD_AXIOMS | {d["nodes"][str(x)]["name"] for x in ver}
        ok = not has_error(msgs) and used is not None and used <= allowed
        log(run, {"seq": seq, "agent": aid, "node": node, "kind": "disprove", "sub": sub, "ok": ok})
        if not ok:
            save(run, d)
            return print(f"FAILED ✗ disproof of node [{node}] not accepted:\n" + fmt(msgs, cs, code.count("\n") + 1, None, "disproof", "")
                         + f"\nProject checks: {d['used']}/{d['cap']}.")
        reason = f"disproved in Lean by {aid}, {sub}"
        if n.get("root"):
            d["disproved_goal"] = {"node": node, "agent": aid, "sub": sub}; save(run, d)
            return print(f"DISPROVED ✓ goal [{node}]: its pinned statement is false. The run is over; report this.")
        n["withdrawn"] = True; n["withdraw_reason"] = reason; reopened = []
        for pk, pn in d["nodes"].items():
            before = len(pn["routes"])
            pn["routes"] = [r for r in pn["routes"] if node not in r["children"]]
            if node in pn.get("tdeps", []): pn["tdeps"] = [t for t in pn["tdeps"] if t != node]
            if len(pn["routes"]) < before:
                if not pn["routes"]: pn["reopened"] = f"lemma [{node}] {n['name']} was disproved in Lean ({sub})"
                reopened.append(int(pk))
        c = d["claims"].pop(k, None)
        if c and c["agent"] in d["agents"] and d["agents"][c["agent"]].get("node") == node: d["agents"][c["agent"]]["node"] = None
        recompute(d); save(run, d)
        with open(f"{rd(run)}/lessons.md", "a") as f: f.write(f"- Lean REFUTED lemma [{node}] {n['name']} ({sub}); it is withdrawn and node(s) {reopened} reopened.  (platform)\n")
    print(f"DISPROVED ✓ node [{node}] {n['name']}. It is withdrawn; routes citing it were removed from node(s) {reopened}, and a node left with no route is open again for a new split.")

# ---------------- v8: the lead ----------------
def lead_only(aid):
    run = get_agent(aid); d = load(run)
    if not is_lead(d, aid): sys.exit("REJECTED: only the lead agent can use this command.")
    return run

def refute_cmd(aid, idx, reason, status="refuted"):
    run = lead_only(aid)
    with Lock(run):
        d = load(run)
        if not (1 <= idx <= len(doubts(run))): return print(f"REJECTED: no doubt d{idx} (there are {len(doubts(run))}).")
        d.setdefault("doubt_status", {})[str(idx)] = {"status": status, "reason": " ".join(reason.split())[:500], "ts": time.time()}
        log(run, {"kind": status, "agent": aid, "node": -1, "doubt": idx, "text": reason, "seq": 0, "ok": True}); save(run, d)
    print(f"Doubt d{idx} marked {status.upper()}. Every worker now sees this doubt with your correction in `status`.")

def withdraw_cmd(aid, node, reason):
    return print("REJECTED: in this platform a lemma is withdrawn only when Lean accepts a disproof: use `disprove <node> <file>`.")
    run = lead_only(aid)
    with Lock(run):
        d = load(run); k = str(node)
        if k not in d["nodes"]: return print(f"REJECTED: no node [{node}].")
        n = d["nodes"][k]
        if n.get("root"): return print("REJECTED: a goal cannot be withdrawn: goals were pinned by the author and hold as stated.")
        if n["verified"]: return print(f"REJECTED: node [{node}] is VERIFIED, so it is not false.")
        if n.get("withdrawn"): return print(f"Node [{node}] is already withdrawn.")
        reason = " ".join(reason.split())[:500]
        n["withdrawn"] = True; n["withdraw_reason"] = reason
        reopened = []
        for pk, pn in d["nodes"].items():
            before = len(pn["routes"])
            pn["routes"] = [r for r in pn["routes"] if node not in r["children"]]
            if node in pn.get("tdeps", []): pn["tdeps"] = [t for t in pn["tdeps"] if t != node]
            if len(pn["routes"]) < before:
                if not pn["routes"]: pn["reopened"] = f"lemma [{node}] {n['name']} was withdrawn as false ({reason})"
                reopened.append(int(pk))
        c = d["claims"].pop(k, None)
        if c and c["agent"] in d["agents"] and d["agents"][c["agent"]].get("node") == node: d["agents"][c["agent"]]["node"] = None
        recompute(d)
        log(run, {"kind": "withdraw", "agent": aid, "node": node, "text": reason, "parents": reopened, "seq": 0, "ok": True}); save(run, d)
    print(f"WITHDRAWN node [{node}]. Routes citing it were removed from node(s) {reopened}; a node left with no route is open again, "
          "and `next` sends a worker to split it anew. Consider a `guide` note on what the corrected lemma should say.")

def guide_cmd(aid, text):
    run = lead_only(aid)
    text = " ".join(text.split())[:700]
    with Lock(run):
        d = load(run); d["guide"] = {"text": text, "ts": time.time()}
        log(run, {"kind": "guide", "agent": aid, "node": -1, "text": text, "seq": 0, "ok": True}); save(run, d)
    print("Guidance updated. Every worker sees it in `status` and in each `next` handoff.")

def watch_cmd(aid):
    run = lead_only(aid)
    start = time.time(); interest = ("doubt", "lesson", "sketch", "prove", "checkpoint", "define", "release", "disprove")
    d = load(run); seen = d["agents"][aid].get("seen", 0); t_first = d["agents"][aid].setdefault("t_first", start)
    while True:
        d = load(run)
        log_ = [json.loads(l) for l in open(f"{rd(run)}/log.jsonl")]
        new = [e for e in log_[seen:] if e.get("agent") not in (aid, "-") and e.get("kind") in interest]
        workers = [e for e in log_ if e.get("agent") not in (aid, "-") and e.get("kind") != "init"]
        last_w = max([e["ts"] for e in workers], default=t_first)
        if roots_done(d): msg = "DONE: all goals are VERIFIED. Stop and report."
        elif time.time() - max(last_w, t_first) > LEAD_IDLE: msg = f"DONE: no worker has acted for {LEAD_IDLE // 60} minutes, so the workers have stopped. Stop and report."
        elif time.time() - t_first > LEAD_MAX: msg = "DONE: the lead's time is up. Stop and report."
        else: msg = None
        if msg or new or time.time() - start > 150: break
        time.sleep(10)
    with Lock(run):
        d = load(run); d["agents"][aid]["seen"] = len(log_); d["agents"][aid]["t_first"] = t_first; save(run, d)
    if msg: return print(msg)
    L = [f"WATCH: {len(new)} new event(s) since your last watch." if new else "WATCH: nothing new in the last 2.5 minutes."]
    for e in new:
        L.append(f"  {e['agent']} {e['kind']}" + (f" node [{e['node']}]" if e.get("node", -1) >= 0 else "")
                 + (" OK" if e.get("ok") and e["kind"] in ("prove", "sketch", "checkpoint", "disprove") else (" FAILED" if e["kind"] in ("prove", "sketch", "disprove") else ""))
                 + (f": {e['text'][:300]}" if e.get("text") else ""))
    unruled = [i for i in range(1, len(doubts(run)) + 1) if str(i) not in d.get("doubt_status", {})]
    if unruled: L.append(f"Doubts you have not refuted: {', '.join('d' + str(i) for i in unruled)} (see `status`; workers do not see them).")
    opn = [k for k, n in d["nodes"].items() if not n["verified"] and not n.get("withdrawn") and not n["routes"] and int(k) in needed_set(d)]
    L.append(f"Open nodes the goal needs: {', '.join('[' + k + ']' for k in sorted(opn, key=int)) or 'none'}; goal verified: {roots_done(d)}.")
    print("\n".join(L))

def assemble(run):
    d = load(run); recompute(d)
    if not roots_done(d): return print("Not all goals verified.")
    parts, done = [PREAMBLE, defs_code(run) + "\n"], set()
    def emit(nid):
        if nid in done: return
        n = d["nodes"][str(nid)]
        r = next(r for r in n["routes"] if all(d["nodes"][str(c)]["verified"] for c in r["children"]))
        for t in n.get("tdeps", []): emit(t)
        for c in r["children"]: emit(c)
        code = open(f"{rd(run)}/{r['sub']}").read()
        if r["kind"] == "sketch": code = extract_axioms(code)[1]
        parts.append(f"namespace N{nid}\n{code.rstrip()}\nend N{nid}\ntheorem {n['name']} : {n['type']}\n  := @N{nid}.{n['name']}\n")
        done.add(nid)
    for i in range(len(ROOTS)): emit(i)
    parts += [f"#print axioms {r['name']}\n" for r in ROOTS]
    text = "".join(parts); open(f"{rd(run)}/final.lean", "w").write(text)
    msgs, okb = axle(text)
    if not okb: return print(f"Backend problem: {msgs}")
    axs = [axioms_of(msgs, r["name"]) for r in ROOTS]
    ok = not has_error(msgs) and all(x is not None and x <= STD_AXIOMS for x in axs)
    print(("FINAL OK" if ok else "FINAL FAILED") + f" ({len(done)} nodes, {text.count(chr(10))} lines)\n"
          + "\n".join(f"{k} line {L}: {t[:300]}" for k, L, _, t in msgs if k != "warning")[-2500:])

def main():
    ap = argparse.ArgumentParser(prog="p2m")
    sp = ap.add_subparsers(dest="cmd", required=True)
    for c in ("status", "prove", "sketch", "define", "lesson", "frontier", "claim", "release", "search", "show", "defs", "next", "probe", "libsearch", "loogle", "goals", "checkpoint",
              "refute", "guide", "watch", "disprove"):
        p = sp.add_parser(c); p.add_argument("--agent", required=True)
        if c in ("claim", "show", "disprove"): p.add_argument("node", type=int)
        if c in ("prove", "sketch", "define", "probe", "goals", "checkpoint", "disprove"): p.add_argument("file")
        if c == "refute": p.add_argument("doubt")
        if c in ("lesson", "search", "libsearch", "loogle", "guide", "refute"): p.add_argument("text", nargs="+")
    ad = sp.add_parser("admin"); ad.add_argument("op"); ad.add_argument("args", nargs="*")
    a = ap.parse_args()
    if a.cmd == "admin":
        op, args = a.op, a.args
        if op == "init":            # init RUN MODE CAP     (MODE: dag | direct)
            run, mode, cap = args[0], args[1], int(args[2]); os.makedirs(f"{rd(run)}/subs", exist_ok=True)
            nodes = {str(i): {"id": i, "name": r["name"], "type": r["type"], "desc": r.get("desc", ""), "routes": [],
                              "verified": False, "last_fail": None, "root": True} for i, r in enumerate(ROOTS)}
            save(run, {"run": run, "mode": mode, "cap": cap, "used": 0, "agents": {}, "claims": {}, "defs": [], "nodes": nodes})
            log(run, {"kind": "init", "agent": "-", "node": -1, "seq": 0, "ok": True}); print("init", run, mode, cap)
        elif op == "register":      # register RUN AID
            run, aid = args[0], args[1]
            with Lock(run):
                d = load(run); d["agents"][aid] = {"node": None, "budget": CLAIM_BUDGET, "used": 0, "total": 0, "claims": []}; save(run, d)
            reg = json.load(open(AGENTS)) if os.path.exists(AGENTS) else {}
            reg[aid] = run; json.dump(reg, open(AGENTS, "w"), indent=1)
            os.makedirs(f"{HOME}/work/{aid}", exist_ok=True); print("registered", aid, "->", run)
        elif op == "register-lead":   # register-lead RUN AID   (v8)
            run, aid = args[0], args[1]
            with Lock(run):
                d = load(run); d["agents"][aid] = {"node": None, "budget": 0, "used": 0, "total": 0, "claims": [], "lead": True}; d["lead"] = aid; save(run, d)
            reg = json.load(open(AGENTS)) if os.path.exists(AGENTS) else {}
            reg[aid] = run; json.dump(reg, open(AGENTS, "w"), indent=1)
            os.makedirs(f"{HOME}/work/{aid}", exist_ok=True); print("registered lead", aid, "->", run)
        elif op == "show": print(status_text(load(args[0])))
        elif op == "assemble": assemble(args[0])
        return
    run = get_agent(a.agent); d = load(run)
    if is_lead(d, a.agent) and a.cmd in ("prove", "sketch", "define", "checkpoint", "claim", "release", "next", "lesson"):
        return print("REJECTED: the lead does not prove, claim or record lessons. Use watch, status, show, probe, refute, guide and disprove.")
    if a.cmd == "status": print(status_text(d, a.agent))
    elif a.cmd == "refute": refute_cmd(a.agent, int(a.doubt.lstrip("d")), " ".join(a.text))
    elif a.cmd == "disprove": disprove(a.agent, a.node, a.file)
    elif a.cmd == "guide": guide_cmd(a.agent, " ".join(a.text))
    elif a.cmd == "watch": watch_cmd(a.agent)
    elif a.cmd == "frontier": print(frontier_text(d, a.agent))
    elif a.cmd == "search": print(search_text(d, run, " ".join(a.text)))
    elif a.cmd == "show": print(show_text(d, run, a.node))
    elif a.cmd == "defs": print(defs_code(run) or "(no definitions added yet)")
    elif a.cmd in ("prove", "sketch"): submit(a.cmd, a.agent, a.file)
    elif a.cmd == "define": define(a.agent, a.file)
    elif a.cmd == "lesson": add_lesson(a.agent, " ".join(a.text))
    elif a.cmd == "claim": claim(a.agent, a.node)
    elif a.cmd == "release": release(a.agent)
    elif a.cmd == "next": next_cmd(a.agent)
    elif a.cmd == "probe": probe_cmd(a.agent, a.file)
    elif a.cmd == "goals": goals_cmd(a.agent, a.file)
    elif a.cmd == "checkpoint": checkpoint(a.agent, a.file)
    elif a.cmd in ("libsearch", "loogle"): libsearch_cmd(a.agent, a.cmd, " ".join(a.text))

if __name__ == "__main__":
    main()
