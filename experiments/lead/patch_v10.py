"""Build p2m_v10.py = v8 (lead) + v9 (checked doubts) on v7.4.2.
The lead still reads every doubt and can refute it (a refuted doubt is shown to all with the lead's correction) and write guidance,
but it cannot withdraw a lemma or uphold a doubt: a lemma is withdrawn only when Lean accepts a disproof (`disprove`, open to workers and lead).
Doubts the lead has not refuted are never shown to workers."""
import re, shutil
base = "/home/claude/exp14"
shutil.copy(f"{base}/p2m_v8.py", f"{base}/p2m_v10.py")
p = f"{base}/p2m_v10.py"; s = open(p).read()
def rep(a, b, cnt=1):
    global s
    assert s.count(a) == cnt, (s.count(a), a[:90]); s = s.replace(a, b)

rep('"""Mini Prove2Me platform, v8 (',
    '"""Mini Prove2Me platform, v10 (v8 + v9 on v7.4.2: the lead keeps `refute`, `guide` and `watch` but loses `uphold` and `withdraw`; '
    'a lemma is withdrawn only when Lean accepts a disproof (`disprove`, open to workers and the lead); a doubt reaches the workers only once the lead refutes it) — v8 (')

# ---- v7.4.2 pre-check (same code as platform/p2m.py)
rep('''                                 "(each definition with a `/-- description -/`), then state lemmas about it.")
''', '''                                 "(each definition with a `/-- description -/`), then state lemmas about it.")
            for m in pmsgs:   # v7.4.2: a statement that does not elaborate on its own would break every later check
                if m[0] == "error":   # everything before the new statements compiled in earlier checks
                    bad = new_axs[min(max(m[1] - ln0, 0), len(new_axs) - 1)][0]
                    return print(f"REJECTED (no check used): the statement of lemma `{bad}` does not elaborate on its own: {' '.join(m[3].split())[:300]}\\n"
                                 "State lemmas as plain propositions (no `by` blocks or proofs inside a statement; pass such facts as hypotheses).")
''')

# ---- doubts: workers see only refuted ones; the lead sees all
rep('''DOUBT_NOTE = ("DOUBTS raised by agents (opinions that a statement cannot be proved; Lean has not checked them). "
              "The LEAD agent checks each doubt: it marks it REFUTED (with the wrong step) or UPHELD; a lemma it finds false is WITHDRAWN and its parent reopened for a new split. "
              "Goal statements were pinned by the author and hold as stated: a doubt that implies a goal needs an extra hypothesis has a wrong step.")''',
'''DOUBT_NOTE = ("DOUBTS REFUTED BY THE LEAD (a worker thought a statement could not be proved; the lead found the wrong step). "
              "Doubts the lead has not refuted are not shown; a lemma is withdrawn only when Lean accepts a disproof (`disprove`). "
              "Goal statements were pinned by the author and hold as stated: a doubt that implies a goal needs an extra hypothesis has a wrong step.")
LEAD_DOUBT_NOTE = ("DOUBTS raised by workers (workers see a doubt only after you refute it). For each: `refute d<k> <reason>` if it has a wrong step, "
                   "or, if a lemma really is false, prove that in Lean with `disprove <node> <file>`.")''')
rep('''def doubt_lines(d, run):
    out = []
    for i, line in enumerate(doubts(run), 1):
        r = d.get("doubt_status", {}).get(str(i))
        tag = f"{r['status'].upper()} by the lead: {r['reason']}" if r else "not yet checked by the lead"''',
'''def doubt_lines(d, run, lead_view=False):
    out = []
    for i, line in enumerate(doubts(run), 1):
        r = d.get("doubt_status", {}).get(str(i))
        if not r and not lead_view: continue
        tag = f"{r['status'].upper()} by the lead: {r['reason']}" if r else "not yet ruled on"''')
rep('''    if doubts(run): L += ["\\n" + DOUBT_NOTE] + doubt_lines(d, run)''',
'''    lv = bool(aid) and is_lead(d, aid); dl = doubt_lines(d, run, lead_view=lv)
    if dl: L += ["\\n" + (LEAD_DOUBT_NOTE if lv else DOUBT_NOTE)] + dl''')
rep('''            return print("Recorded as a DOUBT (free), not as a Lean lesson. The lead agent will check it and refute it, uphold it, or withdraw the lemma and reopen its parent.\\n"
                         "A goal holds as stated: if your argument says a goal needs an extra hypothesis, one of its steps is wrong, so recheck it. "
                         "Don't stop while the lead checks: keep working on your node with another approach, or `release` and run `next`.")''',
'''            return print("Sent to the LEAD only, as a DOUBT: unchecked doubts are not shown to teammates (in earlier runs most were wrong, and teammates who read them gave up). "
                         "The lead will refute it (then everyone sees it with the correction) or try to disprove the lemma in Lean.\\n"
                         "If you are sure a lemma node is false, prove it yourself: `disprove <node> <file>`, where the file defines "
                         "`theorem disproof : ¬ (<statement exactly as status prints it>) := by ...` (a counterexample or a special case is enough; you may cite only VERIFIED nodes). "
                         "If Lean accepts it, the lemma is withdrawn and its parent reopened for a new split.\\n"
                         "A goal holds as stated: if your argument says a goal needs an extra hypothesis, one of its steps is wrong, so recheck it. "
                         "Keep working on your node with another approach, or `release` and run `next`.")''')

# ---- node status and sketch-name check: withdrawn now means refuted in Lean
rep('''        if n.get("withdrawn"): st = f"WITHDRAWN by the lead as false ({n['withdraw_reason']}); do not cite it"''',
'''        if n.get("withdrawn"): st = f"REFUTED IN LEAN ({n['withdraw_reason']}); withdrawn, do not cite it"''')
rep('''                return print(f"REJECTED (no check used): lemma `{nm}` was withdrawn by the lead as false ({d['nodes'][str(k)]['withdraw_reason']}). "''',
'''                return print(f"REJECTED (no check used): lemma `{nm}` was refuted in Lean ({d['nodes'][str(k)]['withdraw_reason']}). "''')

# ---- next: DONE on a disproved goal; handoff notes
rep('''    if roots_done(d): return "DONE", "All goals are VERIFIED. Stop and report."''',
'''    if roots_done(d): return "DONE", "All goals are VERIFIED. Stop and report."
    if d.get("disproved_goal"): return "DONE", "A goal was DISPROVED in Lean: its pinned statement is false. Stop and report."''')
rep('''    if doubts(run): hand.append("  Agents raised DOUBTS; see `status` for each one and the lead's ruling on it.")
    if n.get("reopened"): hand.append(f"  REOPENED by the lead: {n['reopened']}. Split this node again with `sketch`, using a corrected lemma.")''',
'''    if d2.get("doubt_status"): hand.append("  The lead refuted doubts that agents raised; see `status` for each one and the wrong step.")
    if n.get("reopened"): hand.append(f"  REOPENED: {n['reopened']}. Split this node again with `sketch`, using a corrected lemma.")''')

# ---- the lead: no uphold, no withdraw
rep('''    print(f"Doubt d{idx} marked {status.upper()}. Every agent now sees your ruling next to it in `status`.")''',
'''    print(f"Doubt d{idx} marked {status.upper()}. Every worker now sees this doubt with your correction in `status`.")''')
rep('''def withdraw_cmd(aid, node, reason):
    run = lead_only(aid)''',
'''def withdraw_cmd(aid, node, reason):
    return print("REJECTED: in this platform a lemma is withdrawn only when Lean accepts a disproof: use `disprove <node> <file>`.")
    run = lead_only(aid)''')
rep('''    start = time.time(); interest = ("doubt", "lesson", "sketch", "prove", "checkpoint", "define", "release")''',
'''    start = time.time(); interest = ("doubt", "lesson", "sketch", "prove", "checkpoint", "define", "release", "disprove")''')
rep('''+ (" OK" if e.get("ok") and e["kind"] in ("prove", "sketch", "checkpoint") else (" FAILED" if e["kind"] in ("prove", "sketch") else ""))''',
'''+ (" OK" if e.get("ok") and e["kind"] in ("prove", "sketch", "checkpoint", "disprove") else (" FAILED" if e["kind"] in ("prove", "sketch", "disprove") else ""))''')
rep('''    unruled = [i for i in range(1, len(doubts(run)) + 1) if str(i) not in d.get("doubt_status", {})]
    if unruled: L.append(f"Doubts not yet ruled on: {', '.join('d' + str(i) for i in unruled)} (see `status`).")''',
'''    unruled = [i for i in range(1, len(doubts(run)) + 1) if str(i) not in d.get("doubt_status", {})]
    if unruled: L.append(f"Doubts you have not refuted: {', '.join('d' + str(i) for i in unruled)} (see `status`; workers do not see them).")''')

# ---- disprove (same code as v9) and command wiring
v9 = open(f"{base}/p2m_v9.py").read()
i0 = v9.index("# ---------------- v9: disprove ----------------"); i1 = v9.index("def assemble(run):", i0)
rep("# ---------------- v8: the lead ----------------", v9[i0:i1] + "# ---------------- v8: the lead ----------------")
rep('''              "refute", "uphold", "withdraw", "guide", "watch"):''', '''              "refute", "guide", "watch", "disprove"):''')
rep('''        if c in ("prove", "sketch", "define", "probe", "goals", "checkpoint"): p.add_argument("file")
        if c in ("claim", "show", "withdraw"): p.add_argument("node", type=int)
        if c in ("refute", "uphold"): p.add_argument("doubt")
        if c in ("lesson", "search", "libsearch", "loogle", "guide", "refute", "uphold", "withdraw"): p.add_argument("text", nargs="+")''',
'''        if c in ("claim", "show", "disprove"): p.add_argument("node", type=int)
        if c in ("prove", "sketch", "define", "probe", "goals", "checkpoint", "disprove"): p.add_argument("file")
        if c == "refute": p.add_argument("doubt")
        if c in ("lesson", "search", "libsearch", "loogle", "guide", "refute"): p.add_argument("text", nargs="+")''')
rep('''        return print("REJECTED: the lead does not prove, claim or record lessons. Use watch, status, show, probe, refute, uphold, withdraw and guide.")''',
'''        return print("REJECTED: the lead does not prove, claim or record lessons. Use watch, status, show, probe, refute, guide and disprove.")''')
rep('''    elif a.cmd == "uphold": refute_cmd(a.agent, int(a.doubt.lstrip("d")), " ".join(a.text), status="upheld")
    elif a.cmd == "withdraw": withdraw_cmd(a.agent, a.node, " ".join(a.text))
''', '''    elif a.cmd == "disprove": disprove(a.agent, a.node, a.file)
''')
open(p, "w").write(s); print("built", p)
