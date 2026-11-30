# Team Lean prover with no local Lean

A small platform where a team of Claude agents proves Lean 4 + Mathlib theorems together. The agents split the goal into lemmas on a shared graph, claim them, prove them and share what they learn. Every compile check runs on [AXLE](https://axle.axiommath.ai), Axiom's cloud Lean service, so nothing about Lean is installed on your machine. The whole platform is one Python file, [`platform/p2m.py`](platform/p2m.py), using only the standard library.

The setup below is the one recommended by our experiments ([PAPER.md](PAPER.md)).

## What you need

- **Python 3.** No packages to install.
- **Network access** to `axle.axiommath.ai` (compiling), `leansearch.net` and `loogle.lean-lang.org` (library search).
- **A way to run several agents at once,** each with a shell, for example Claude Code subagents. Our experiments used Claude Haiku.
- **Your theorem as a Lean 4 statement** that elaborates against Mathlib in AXLE's Lean 4.36.0 environment.

## Recommended setup

- **Platform:** v9.3, the current [`platform/p2m.py`](platform/p2m.py): v9.1, the setup we tested, plus untested fixes for problems later runs exposed. v9.2 narrows the doubt detector and adds a private sketch-time note on lemmas that may have dropped a hypothesis (PAPER §6.12). v9.3 adds `decls` and a clearer refusal of goal checkpoints (version table in PAPER §3.3; used in the 2026 pilots, PAPER §6.13). A doubt that a statement can be proved stays private unless Lean backs it: an agent can remove a false lemma only with `disprove` (a Lean proof of its negation), or route around it with a new sketch of its parent.
- **Team:** 3 worker agents.
- **Replacements:** when an agent stops before the goal is verified, start a new one in its place. We allowed up to 5 replacements; agents that stop early are cheap.
- **Effort:** medium.
- **Budgets per project:** 200 compile checks, 120 probes, 40 library searches (the defaults below).
- **Prompt:** the template already includes Anthropic's stop rule for long agent prompts. Add a record line (`--record`) only if earlier runs really proved this goal; never invent one.

## 1. Write the goal

Two files. A config with the pinned statement(s), as in [`platform/example/config.json`](platform/example/config.json):

```json
{
 "roots": [
  {
   "name": "gauss_sum",
   "type": "∀ n : ℕ, 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1)",
   "desc": "Twice the sum 0 + 1 + ... + n equals n(n+1)."
  }
 ],
 "reserved": []
}
```

- `name` is the theorem's name and `type` its statement; the agents' final proof must match it exactly.
- `desc` is a plain-language description shown to the agents.
- `roots` may hold several goals; list in `reserved` any names the agents must not reuse (for example, names your preamble defines).

And a preamble with the definitions, `open` and `universe` lines the statement needs ([`platform/example/preamble.lean`](platform/example/preamble.lean)). Do not put `import Mathlib` in it: AXLE adds it.

## 2. Create the project

```bash
python3 platform/new_project.py myproj --config my_config.json --preamble my_preamble.lean \
    --goal-text "A sentence or two on what the goal says and which preamble definitions it uses."
```

This creates `myproj/` with the platform, the project, agents `a1`–`a3` and one prompt per agent. Options: `--agents N`, `--record TEXT`, `--checks`, `--probes`, `--searches`.

Check that your statement elaborates before launching anyone: put `example : <your statement> := by sorry` in a file and run `myproj/p2m probe that_file.lean --agent a1`.

## 3. Launch the agents

`myproj/launch.txt` holds one line per agent. Give each line to its own agent, all running at the same time. In Claude Code, for example:

> Launch 3 background subagents with model haiku and effort medium, and give each one its line from myproj/launch.txt.

Run the agents in a sandbox with nothing sensitive in it. They are told to use only a shell inside `myproj/`, but agents do sometimes call tools they were told not to use.

## 4. Watch and replace

- `myproj/p2m admin show myproj` prints the lemma graph and what is verified.
- An agent's final message starts with `RESULT: goals_verified=k/n ...`. If it stopped before every goal was verified, replace it:

  ```bash
  python3 platform/replace_agent.py myproj a2 a4    # prints the line to give the new agent a4
  ```

- Stop when an agent reports that `next` said DONE.

## 5. Get the proof

```bash
myproj/p2m admin assemble myproj
```

This writes `myproj/runs/myproj/final.lean`: the preamble and every accepted lemma and proof in one file. It recompiles the file on AXLE and prints `FINAL OK` with the axioms used. Add `import Mathlib` at the top to compile it elsewhere against Lean 4.36.0 and a matching Mathlib.

## Optional: run the checks on your own Lean server

By default every check goes to AXLE. If you would rather not depend on an outside service (rate limits, outages, private code), the platform can use a self-hosted [Kimina Lean Server](https://github.com/project-numina/kimina-lean-server) instead:

```bash
python3 platform/new_project.py myproj --config my_config.json --preamble my_preamble.lean \
    --goal-text "..." --backend kimina --kimina-url http://localhost:8000
```

- Start the server first (its README: `docker compose up`). Lean and Mathlib are whatever that server was built with, which may differ from AXLE's Lean 4.36.0, so Mathlib names can differ too.
- If the server requires an API key, export `P2M_KIMINA_API_KEY` in the shell that starts the agents; it is not written into the project.
- `goals` reads proof states from the server's info tree, and `checkpoint` lists the goal at each `sorry` from the server's report.
- Status: the request and response handling was tested against a mock that follows the server's published API, not yet against a running server. Run one `probe` and one `goals` on your server before launching agents.

## What counts as proved

- **Pinned statements:** each check wraps the agent's file in its own namespace and restates the pinned statement, so a changed statement fails.
- **Axioms:** `#print axioms` may list only `propext`, `Classical.choice` and `Quot.sound`.
- **Banned in proofs:** `sorry`, `admit`, new axioms, `native_decide`, imports and metaprogramming.
- **Final check:** the assembled file is recompiled as a whole.
- **Trust:** proofs are checked by AXLE's server (or your Kimina server), not re-checked by a local Lean kernel.

## What the agents do

| Command | Cost | What it does |
| --- | --- | --- |
| `next` | free | Claim the most urgent open node, or say WAIT or DONE |
| `status`, `frontier`, `show`, `defs`, `search` | free | Lessons, the graph, citable lemmas, accepted proofs |
| `prove <file>` | 1 check | Prove the claimed node |
| `sketch <file>` | 1 check | Split the node into lemmas (stated as `axiom`s), each a new node. If a new lemma states none of the node's hypotheses but uses the same notions, only the sketcher is told to check whether it needs one |
| `checkpoint <file>` | 1 check | Save a partial proof with `sorry` gaps for the next agent |
| `define <file>` | 1 check | Add definitions everyone can use |
| `probe <file>`, `goals <file>` | probe | Run any Lean file, or show the proof state line by line |
| `libsearch`, `loogle` | search | Mathlib search by description or by constants and patterns |
| `decls <fragment>` | search | List every Mathlib declaration whose name contains a fragment (v9.3), e.g. `decls IsFlasque` |
| `disprove <node> <file>` | 1 check | Prove a lemma false in Lean; it is withdrawn and its parent reopens for a new split |
| `lesson <text>` | free | Share a Lean pitfall; a claim that a statement cannot be proved is kept private, not shown to teammates |

## Limits

- **One Lean environment:** whatever AXLE offers (Lean 4.36.0 with its Mathlib), unless you run your own Kimina server.
- **Network:** an AXLE outage stalls every agent, and many agents at once may hit rate limits.
- **No guarantee:** in our experiments, teams of Haiku agents proved a research-level sheaf-cohomology statement from scratch in most runs, often after several agents quit early.

## The experiments

[PAPER.md](PAPER.md) has the study behind this setup: teams against single agents, platform versions, prompt framings and effort levels, and two-run pilots on five new targets, with every result. [`routes/`](routes/README.md) compares the proof routes the agents found. Verified proofs are in [`lean/proofs/`](lean/proofs), per-run data in [`results/`](results), and the experiment scripts and older platform versions in [`experiments/`](experiments).
