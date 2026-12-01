"""Tabulate the 2026 pilot runs on new targets.

Usage: python3 tabulate.py <exp_dir> <out_dir>
Reads <exp_dir>/runs.tsv and each run's runs/<RUN>/log.jsonl and dag.json;
writes pilots_2026.csv (one row per run) and pilots_2026_agents.csv (one row per agent).
Token counts were recorded only for K4 (usage_K4.csv), the framing pilot (usage_framing.csv) and the web pilot (usage_web.csv).
Minutes are counted from each run's first agent action.
"""
import csv, glob, json, os, sys

TARGET = {'M': 'contractible (homotopy-invariant pullbacks given)', 'N': 'contractible, as asked',
          'G': 'flasque on compact', 'A': 'Cech induction', 'K': 'Cech chain v1',
          'K2': 'Cech chain v2', 'K3': 'Cech chain v3', 'K4': 'Cech chain v4 (cocycle sheaf, no cokernel)',
          'H': 'H1 characterization (both directions)'}
VOID = {'X01', 'X02', 'J02', 'Y02'}   # stopped mid-run when the operator's turn was interrupted (2026-12-01)
CHECK_KINDS = ('prove', 'sketch', 'checkpoint', 'disprove')


def main(exp, out):
    runs = []
    for ln in open(os.path.join(exp, 'runs.tsv')):
        run, arm, agents = ln.rstrip('\n').split('\t')
        if run[0] in 'MNGPQRSUVTXJYHE' and '-' in arm and run not in VOID:
            runs.append((run, arm, agents.split()))
    rows, arows = [], []
    for run, arm, agents in runs:
        parts = arm.split('-')
        mode, plat, tgt = parts[:3]
        variant = parts[3] if len(parts) > 3 else 'S'   # framing S/R, or web/noweb (framing S)
        L = [json.loads(l) for l in open(glob.glob(f'{exp}/{run}/runs/*/log.jsonl')[0])]
        d = json.load(open(glob.glob(f'{exp}/{run}/runs/*/dag.json')[0]))
        nodes = d['nodes']
        root = [m for m in nodes.values() if m.get('root')][0]
        solved = bool(root['verified'])
        t0 = next(e['ts'] for e in L if e['kind'] not in ('init', 'register'))   # first agent action (launch)
        ok = [e for e in L if e['kind'] in ('prove', 'sketch', 'checkpoint') and e.get('ok')]
        if solved:
            # the goal is verified at the last accepted proof or sketch
            t1 = max(e['ts'] for e in ok if e['kind'] in ('prove', 'sketch'))
        else:
            t1 = L[-1]['ts']
        checks = {a: 0 for a in agents}
        accepted = {a: 0 for a in agents}
        doubts = {a: 0 for a in agents}
        for e in L:
            a = e.get('agent')
            if a not in checks:
                continue
            if e['kind'] in CHECK_KINDS:
                checks[a] += 1
                if e.get('ok') and e['kind'] in ('prove', 'sketch'):
                    accepted[a] += 1
            if e['kind'] == 'doubt':
                doubts[a] += 1
        notes = [e for e in L if e['kind'] == 'sketch' and e.get('ok') and e.get('hyp_note')]
        flagged = sorted({n for e in notes for n in e['hyp_note']})
        rows.append(dict(
            run=run, target=tgt, target_desc=TARGET[tgt], arm=mode, variant=variant, platform=plat.replace('v9', 'v9.'),
            solved=solved, minutes=round((t1 - t0) / 60, 1), checks=sum(checks.values()),
            agents=len(agents), workers_zero_check=sum(1 for a in agents if checks[a] == 0),
            doubts=sum(doubts.values()), decls_calls=sum(1 for e in L if e['kind'] == 'decls'),
            hyp_note_lemmas=len(flagged), nodes=len(nodes),
            nodes_verified=sum(1 for m in nodes.values() if m.get('verified'))))
        for a in agents:
            arows.append(dict(agent=a, run=run, target=tgt, arm=mode, variant=variant, checks=checks[a],
                              proofs_accepted=accepted[a], doubts_filed=doubts[a]))
    os.makedirs(out, exist_ok=True)
    for name, data in (('pilots_2026.csv', rows), ('pilots_2026_agents.csv', arows)):
        with open(os.path.join(out, name), 'w', newline='') as f:
            w = csv.DictWriter(f, fieldnames=list(data[0]))
            w.writeheader()
            w.writerows(data)
    for r in rows:
        print(r)


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
