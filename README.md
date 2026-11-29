# DAG vs solo: multi-agent Lean proving with no local Lean

This repo holds an experiment comparing two ways of proving a research-level theorem in Lean 4 with Mathlib:

- **Team:** a Prove2Me-style platform. Several agents share a DAG of lemmas, claim nodes, sketch and prove them, and share lessons.
- **Solo:** one agent at a time proves the whole goal in a single file.

Both arms use Claude Haiku. They get the same pinned statement, tools and check budget.

The target is a sheaf-cohomology proposition: H<sup>n+1</sup>(X, j<sub>\*</sub>(F|<sub>U</sub>)) = 0 for every member U of a Leray cover of a space of dimension n + 1. The full write-up, with every round's tables, is in **[PAPER.md](PAPER.md)**.

**Recommended setup**, from the last rounds (none of their comparisons is statistically significant):
- a team of three agents on [`platform/p2m.py`](platform/p2m.py) (v7.4.1), with replacements for agents that quit;
- medium effort, and LeanSearch alone for library search;
- in the prompt, Anthropic's stop rule plus the true record: [exact text and results below](#recommended-prompt-framing-stop-rule--true-record).

## No local Lean setup

The whole platform is one Python file that uses only the standard library ([`platform/p2m.py`](platform/p2m.py), now v7.4.1: checkpoints, sketch lemmas checked to be propositions, and doubts filed apart from Lean lessons; v6, used through §6.4 of the paper, is [`platform/p2m_v6.py`](platform/p2m_v6.py)). Nothing about Lean is installed on the machine running the agents:

- **Compiling:** every check, probe and proof-state query is an HTTPS call to [AXLE](https://axle.axiommath.ai) (Axiom's cloud Lean service), on its Lean 4.36.0 environment with Mathlib preloaded.
- **Library search:** goes to [LeanSearch](https://leansearch.net) and [Loogle](https://loogle.lean-lang.org); `P2M_LIBSEARCH_ENGINES=leansearch,leanexplore,theoremsearch` adds LeanExplore and TheoremSearch.
- **Nothing to install:** no elan, no lake, no Mathlib checkout or multi-gigabyte build cache, no Docker image. An agent needs only a shell and network access.

So the platform runs in sandboxes where installing Lean isn't possible. Every run in this repo ran in such a sandbox. A warm check took about 0.5 to 0.7 s in testing; a 500-line proof takes longer.

```bash
cd platform
python3 p2m.py admin init demo dag 200     # a project from config.json: goal(s), mode, project check budget
python3 p2m.py admin register demo A1      # one agent id
python3 p2m.py status --agent A1           # the DAG, lessons and the agent's claim
python3 p2m.py next --agent A1             # claim the most urgent open node
python3 p2m.py probe my_test.lean --agent A1   # free-standing Lean run on AXLE (#check, exact?, sorry allowed)
python3 p2m.py prove my_proof.lean --agent A1  # a real check against the pinned statement
python3 p2m.py checkpoint draft.lean --agent A1  # a check that accepts sorry: lists each gap and saves the file for the next agent
```

`config.json` holds the pinned goals and `preamble.lean` the fixed definitions. The ones shipped here are for the from-scratch goal. Environment variables set the budgets (`P2M_PROBE_CAP`, `P2M_SEARCH_CAP`, `P2M_CLAIM_BUDGET`, `P2M_COMMIT_EVERY`).

## Results at a glance

Most rounds have 3 runs per arm. The from-scratch framing experiment ran four waves of one run per arm per framing, and the effort round one run per arm per variant. Each run gets at most 2 replacement agents when an agent quits (5 in the last round).

| Round | What agents were given | Team (DAG) | Solo |
| --- | --- | --- | --- |
| Pilot | Three core lemmas as separate goals | 3/3, 6.5–9.4 min | 2/3, 12.7–16.8 min |
| v3 | Full goal, pilot lemmas given | 3/3, 14.3–44.2 min | 3/3, 12.5–19.3 min |
| v4 | + alternative routes (OR nodes) | 3/3, 19.2–21.0 min | not run |
| v5 | + `next` scheduler, `probe`, LeanSearch/Loogle | 3/3, 9.3–23.6 min | 2/3, 14.0–15.5 min |
| v6 | + `goals`, a commit rule, stuck advice | 3/3, 10.1–14.0 min | 2/3, 13.3–13.5 min |
| From scratch, framing waves 1–4 | Full goal **from scratch** with a proof outline, six prompt framings | 14/15, 12.0–35.2 min | 6/15, 23.8–34.1 min |
| From scratch, effort round | High effort, medium effort, or xhigh + a stop rule | 3/3, 13.3–16.0 min | 3/3, 21.2–29.3 min |
| v7 | + `checkpoint` (partial proofs handed to the next agent) | 3/3, 10.0–21.3 min | 3/3, 38.6–45.2 min |
| No outline | Full goal from scratch, **no proof outline** (v7.1) | 3/3, 23.1–34.1 min | 0/3 |
| Second target | Constant sheaves on V and its closure, informal proof given | 1/1, 11.8 min | 1/1, 10.9 min |
| Platform round | No outline; v7.3 at xhigh, at medium effort, with three search engines; v6 | 2/4 (medium effort, three engines) | not run |
| Framing round | No outline; v7.4; five framings, two runs each | 8/10, 24.0–57.2 min | not run |

Main findings so far:

- The team arm became the more reliable one: it solved every run from v3 to v6, 14 of 15 from scratch against 6 of 15 for solo agents (Fisher's exact test, p = 0.005), and 3 of 3 against 0 of 3 with no outline. A team run could use more agents (five against three) and more tokens.
- When a solo agent kept going, it was often as fast as the team or faster, and cheaper in tokens.
- Most solo failures came from agents that **quit early**, often before a single compile check. That was the dominant failure mode in every version.
- From scratch with the outline, most failed runs were still missing the same lemma: the zero stalks of a sheaf cokernel. Most successful runs found the Mathlib bridge `Sheaf.isLocallySurjective_iff_epi'` → surjective on stalks; two built one through sheafification.
- None of the framing lines clearly helped: expecting success, the true record and an invented record did about equally well. An invented leaderboard did worst.
- Lower effort (high, medium) or Anthropic's stop rule did not hurt: all six runs of that round were solved, one run per cell. Agents still quit at every effort level.
- Checkpoints (v7) carried solo progress across quitting agents: all three solo runs finished, each by its third agent.
- Without the outline, agents mostly quit on a wrong argument (that the goal needs U dense), and teammates who read it as a lesson often quit too. v7.4 files such doubts apart from the Lean lessons.

All verified proofs are in [`lean/proofs/`](lean/proofs); the different routes they take are compared in [ROUTES.md](ROUTES.md). Each one compiles on AXLE as a single file against the pinned statement. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`, and the files contain no `sorry`, `admit` or `native_decide`.

## Recommended prompt framing: stop rule + true record

The last framing round (paper §6.9) tested five framings on the harder goal, two team runs each. The one that did best puts two short paragraphs into the agent prompt, after the platform rules and just before the budget line:

> Keep working until everything the user asked for is done, and only stop to ask when you can't go on without the user or before a risky step. When the work the user asked for is done and checked, stop and report.
>
> RECORD: agents on this platform have proved this goal from scratch before, when the prompt included the author's proof outline. This prompt gives no outline, so finding the argument is part of the task.

- **The stop rule** (first paragraph) is the one Anthropic's prompting guide for Haiku 5.5 suggests for long agent prompts.
- **The true record** (second paragraph) states what earlier runs actually achieved. For another target, replace it with that target's real record, or leave it out if there is none. Don't invent one: an invented record did no better than the true one (paper §6.3).

| Framing | Runs proved | Proved by the first three agents | First agents that quit before any check |
| --- | --- | --- | --- |
| **Stop rule + true record** | **2 of 2 (26, 31 min)** | **2 of 2** | **2 of 6** |
| True record + encouragement | 2 of 2 | 2 of 2 | 3 of 6 |
| Stop rule + true record + encouragement | 2 of 2 | 1 of 2 | 3 of 6 |
| No framing | 1 of 2 | 1 of 2 | 3 of 6 |
| True record alone | 1 of 2 | 0 of 2 | 3 of 6 |

With two runs per framing, none of these gaps is statistically significant. We recommend this framing because it did best, costs nothing, says nothing false, and the xhigh stop-rule team was also the cheapest in the effort round. [`platform/tournament/setup.py`](platform/tournament/setup.py) builds the prompts for every framing (`N`, `R`, `RS`, `RE`, `RSE`; this one is `RS`).

## How this compares with similar projects

| Project | What it is | Lean setup on your machine | Agent design |
| --- | --- | --- | --- |
| **This repo** | Small experimental platform plus a controlled team-vs-solo study, with all logs and proofs | **None**: Python standard library plus HTTPS (AXLE, LeanSearch, Loogle) | Self-scheduling agents on a lemma DAG, or one solo agent |
| [Prove2Me](https://github.com/prove2me/prove2me_workspace) | Open collaborative platform: users launch formalization "missions", agents contribute proofs and reuse each other's results | Agents install a pinned toolchain with elan, at the exact Lean and Mathlib revisions the platform verifies against | Crowd-sourced agents on shared definitions, theorems and solutions; statements immutable once compiled |
| [Archon](https://github.com/frenzymath/Archon) (FrenzyMath) | Autonomous formalization of research mathematics; formalized the resolution of Anderson's conjecture (about 19,000 lines, about 80 hours). Its successor [Archon-Horizon](https://github.com/frenzymath/Archon-Horizon) adds a database-backed scheduler and mission trees | Install script, then `archon loop` on a local Lean project | Plan, prover and review agents on a lemma DAG built up front from a blueprint; optional racing lanes across model providers, with a merge agent |
| [Numina-Lean-Agent](https://github.com/project-numina/numina-lean-agent) | Claude Code plus Numina-Lean-MCP; solved all 12 Putnam 2025 problems | Local Lean through lean-lsp-mcp | One general coding agent with Lean, search and informal-reasoning tools |
| [lean-lsp-mcp](https://github.com/oOo0oOo/lean-lsp-mcp) | MCP server exposing Lean's language server (goals, diagnostics, search) to agents | A Lean project built with lake (elan toolchain) | A tool, not an agent |
| [lean4-skills](https://github.com/cameronfreer/lean4-skills) | Skill and workflow pack for coding agents doing Lean proofs | Assumes local `.lean` files and `lake build` | Prompts and workflows for one agent |
| [Kimina Lean Server](https://github.com/project-numina/kimina-lean-server) | High-throughput Lean verification server built on the Lean REPL, made for RL pipelines | Self-host (Docker) or a hosted endpoint with an API key | Infrastructure, not an agent |
| [AXLE](https://axle.axiommath.ai) (Axiom) | Cloud Lean service: check, verify, extract proof states, repair | None | Infrastructure; this repo is built on it |

What you give up by not having Lean locally:

- **One environment.** You get whatever Lean and Mathlib versions AXLE offers (here `lean-4.36.0`), not a pinned project of your own.
- **Network dependency and rate limits.** An AXLE outage stalls every run. Anonymous requests are limited, so an API key is advisable for parallel agents.
- **No incremental elaboration.** Every check recompiles the whole file. `goals` (AXLE's `extract_proof_states`) partly stands in for an editor's goal view.
- **Trust.** Final proofs are checked by AXLE's server, not re-checked locally with lean4checker. AXLE's `verify_proof` timed out on files over about 500 lines, so the platform's own pinned-statement recompile is the final check here.

## Repository layout

```
PAPER.md                      the full write-up (design, verification, every round's results)
ROUTES.md                     the different proof routes the agents found, step by step
docs/agent-loop.png           the agent loop
lean/Pilot.lean               pilot statements (three core lemmas, proofs as sorry)
lean/Statement.lean           the pinned full statement (proof as sorry)
lean/StatementB.lean          the second target (proof as sorry)
lean/proofs/pilot/QG1.lean    pilot run QG1: definitions + the three lemmas, proved; the preamble for v3–v6
lean/proofs/v3 … v6/          every solved full-goal run with the pilot lemmas given
lean/proofs/from-scratch/     the from-scratch proofs (framing waves 1 to 4)
lean/proofs/effort/           the effort-round proofs
lean/proofs/v7/               the checkpoint (v7.1) proofs
lean/proofs/no-outline/       the team proofs without a proof outline
lean/proofs/target-b/         the second target's proofs
lean/proofs/tournament/       the platform-round and last framing-round proofs
platform/p2m.py               the platform (v7.4.1), standard library only
platform/p2m_v6.py            the platform as of v6 (pilot to the effort round)
platform/tournament/          scripts, platform versions and prompt templates of the last two rounds (paths are from the original sandbox)
platform/config.json          pinned goal for the from-scratch runs
platform/preamble.lean        fixed definitions for the from-scratch runs
platform/setup_runs.py        how the framing runs were created (paths are from the original sandbox)
platform/replace.py           how a quitting agent was replaced (releases its claim, writes the restart prompt)
prompts/                      agent prompt templates (v6 and framing)
results/*.csv                 per-run results for every round; per-agent token logs for v6 and the framing waves
```

Every Lean file begins with `import Mathlib`. That is the only line AXLE adds, so each file compiles as is against Lean 4.36.0 with a matching Mathlib.

## Caveats

- **Small samples:** 3 runs per arm per round; in the framing experiment, 3 runs per cell for three framings and fewer for the rest; in the last two rounds, 1 run per platform setup and 2 per framing. One model (Haiku), at xhigh effort (inherited from the operator's session) except in the effort round and one platform-round run.
- **Token counts are not costs:** they are roughly each agent's final context size, as reported by the harness. They leave out the context re-read on every turn and do not separate output or thinking tokens, so they cannot show what a run, or a change of effort level, really costs.
