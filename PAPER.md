# Team vs solo Lean agents: a Prove2Me-style DAG on a sheaf-cohomology theorem

Nov 28–29, 2026

**Abstract.** We compare two ways for Claude Haiku agents to prove a research-level theorem in Lean 4 with Mathlib: Hⁿ⁺¹(X, j\_\*(𝓕|U)) = 0 for a member U of a Leray cover of a space of dimension n + 1. The team arm is a Prove2Me-style platform: agents claim lemmas in a shared DAG, sketch and prove them, and share lessons. The solo arm is one agent proving the goal in one file. Every compile check runs on AXLE's cloud Lean service, so neither arm needs a local Lean installation. Mathlib lacks three theories the proof uses: Čech-to-derived comparison, the Leray spectral sequence and covering dimension. We state the facts the proof takes from them as hypotheses, and the agents prove everything else. With the three core lemmas given, the team arm solved every run from v3 to v6 (12 of 12) and the solo arm 7 of 9. Solo agents that kept going were often faster and cheaper, but many quit before trying. From scratch, over three waves, teams solved 12 of 13 runs and solo agents 6 of 13 (Fisher's exact test, p = 0.03). Every failed run ended with its last agent quitting while one step was still open: the stalks of a sheaf cokernel, which needs a Mathlib bridge from a sheaf epimorphism to surjectivity on stalks. A framing line in the prompt made no clear difference, except that an invented leaderboard did worst. A last round at lower effort (high, medium) or with Anthropic's suggested stop rule solved all six of its runs; agents still quit at every level.

## 1. Introduction

Recent large formalizations, such as Anthropic's work on Fermat's Last Theorem and the Prove2Me platform, coordinate many agents on a dependency graph of lemmas. Agents pick open lemmas, state helper lemmas with plain-language descriptions, reuse each other's results, and build up a proof that no single context holds. We ask whether that design helps a small model on one hard theorem, compared with a single agent working alone, when both get the same tools and the same compile budget.

Earlier comparisons on two small theorems found that a single agent was never beaten. On unique factorization (about 230 lines of proof):

| Unique factorization, mean of 3 runs | Solo | DAG v1 | DAG v2 |
| --- | --- | --- | --- |
| Runs that proved it | 3/3 | 3/3 | 3/3 |
| Time to a verified proof | 267 s | 285 s | 254 s |
| Tokens, all agents combined | 131k | 330k | 217k |
| Largest single agent's context | 131k | 98k | 84k |
| Compile attempts (of which failed) | 2.0 (1.0) | 7.0 (2.7) | 10.7 (3.7) |

There were two reasons. The proof fit in one agent's context. And v2's central scheduler handed out the hardest lemma last: in every v2 run it started at +176 s, then took only 57 to 105 s. This paper therefore removes the central scheduler, adopts more of the FLT setup, and scales the target to a research-level statement in sheaf cohomology.

Contributions:

1. **A small team platform** (one Python file, standard library only) where agents self-schedule on a lemma DAG. Every check runs on a cloud Lean service, with no local Lean.
2. **A research-level target formalized around Mathlib's gaps.** The missing theories become explicit, reviewable hypotheses.
3. **Controlled team-vs-solo comparisons:** a pilot, four platform versions, and a three-wave framing experiment on the full goal from scratch.
4. **Everything released:** every verified proof, the prompts and the per-run logs.

## 2. The target theorem

### 2.1 Statement and proof

**Proposition.** Let X be a space of dimension n + 1 (for example an (n+1)-manifold), 𝓕 a sheaf of abelian groups on X, and 𝔘 a Leray cover of X for 𝓕. For every member U of 𝔘, with inclusion j : U → X, Hⁿ⁺¹(X, j\_\*(𝓕|U)) = 0.

The proof has three steps.

1. Let η : 𝓕 → j\_\*(𝓕|U) be the unit. Its cokernel has zero stalks on U and on the interior of X ∖ U, so it is supported on ∂U, a closed set with empty interior and so of dimension at most n. The cokernel therefore has no Hⁿ⁺¹. Its kernel has no Hⁿ⁺², because X has dimension n + 1. Two long exact sequences then make η\_\* : Hⁿ⁺¹(X, 𝓕) → Hⁿ⁺¹(X, j\_\*(𝓕|U)) surjective.
2. By Leray's theorem, every class in Hⁿ⁺¹(X, 𝓕) comes from a Čech cocycle on 𝔘. Pushing the cocycle along η gives a Čech cocycle of j\_\*(𝓕|U), and that Čech complex is the one of the cover {Uᵢ ∩ U} of U. That cover contains U itself, so a contracting homotopy makes every cocycle a coboundary. Hence η\_\* is zero.
3. η\_\* is zero and onto, so Hⁿ⁺¹(X, j\_\*(𝓕|U)) = 0.

### 2.2 What Mathlib has

| Ingredient the proof uses | In Mathlib (Lean 4.36.0, checked on AXLE) |
| --- | --- |
| Sheaves on a space, pushforward j\_\*, unit of the pullback–pushforward adjunction | Yes (`TopCat.Sheaf`, `TopCat.Sheaf.pushforward`, `pullbackPushforwardAdjunction`) |
| Sheaf cohomology Hᵠ(X, 𝓕) | Yes, defined via Ext from the constant sheaf (`CategoryTheory.Sheaf.H`) |
| Long exact sequences | Yes (`Abelian.Ext.covariant_sequence_exact₂`, `…₃`) |
| Stalks | Yes (`TopCat.Presheaf.stalk`) |
| Manifolds, paracompactness, second countability | Yes (`ChartedSpace`, `ParacompactSpace`, `SecondCountableTopology`) |
| Čech complex of a cover, comparison map to sheaf cohomology, Leray's theorem | No |
| Leray spectral sequence (low-degree terms) | No; only general spectral sequences |
| Covering dimension, vanishing above it, Hurewicz–Wallman | No |

Proving every fact from scratch would mean building the last three rows first: months of expert work, far beyond this experiment.

### 2.3 Formalizing around the gaps

We kept the proof's own reasoning and replaced each missing theory with exactly the fact the proof takes from it.

- **Missing definitions are written out and fixed.** Čech cochains of a family of opens (all ordered tuples of indices), the Čech differential, and j\_\*(𝓕|U) as the presheaf V ↦ 𝓕(V ∩ U) are defined in the statement file. j\_\*(𝓕|U) is proved to be a sheaf through an isomorphism with Mathlib's pushforward of the restriction (`restrictPushIso`), and the unit η is defined as restriction. These definitions are part of the pinned statement, so agents cannot change them.
- **Covering dimension becomes two hypotheses.** `hdim`: Hⁿ⁺² of every sheaf vanishes. `hdimNowhereDense`: Hⁿ⁺¹ vanishes for every sheaf whose stalks vanish outside a closed set with empty interior. Both hold on every (n+1)-manifold, so the theorem is stated for any space with these two properties.
- **Leray's theorem becomes data plus one hypothesis.** A structure `CechComparison 𝔘 n` provides a class in Hⁿ⁺¹(X, G) for every Čech (n+1)-cocycle of every sheaf G. These classes vanish on coboundaries and are natural in G. The standard Čech-to-derived comparison of an open cover has these properties. The hypothesis `hLeray` says the classes of 𝓕's cocycles cover all of Hⁿ⁺¹(X, 𝓕), which is Leray's conclusion for a Leray cover.
- **The H¹ half of the original proposition is left out.** Its proof is exactly the two facts it cites, the low-degree injection into H¹(U, 𝓕|U) and the vanishing of H¹(U, 𝓕|U). In Lean it would only restate its hypotheses.
- **Dimension is written n + 1.** The top degree is then at least 1, so Čech coboundaries exist in it without casts.

The result is a conditional theorem. It proves the proposition for every space and cover that satisfy the stated facts, but it does not prove those facts for manifolds. That would need the missing theories. The hypotheses are mathematically satisfiable, since the standard comparison map and dimension theory provide them, but that has not been shown in Lean. One Mathlib gap of a different kind was left for the agents. Mathlib has all the parts needed for the stalks of a sheaf cokernel, but no lemma that states them directly. Section 6.3 shows that this step decided the from-scratch runs.

### 2.4 The Lean statements

The pinned goal ([`lean/Statement.lean`](lean/Statement.lean), proof left as `sorry`):

```lean
theorem top_cohomology_pushRestrict_eq_zero
    {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    -- Dimension fact 1: cohomology vanishes above the dimension `n + 1`.
    (hdim : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2)))
    -- Dimension fact 2: a closed set with empty interior has dimension at most `n`, so sheaves
    -- supported on it have no cohomology in degree `n + 1`.
    (hdimNowhereDense : ∀ Z : Set X, IsClosed Z → interior Z = ∅ →
      ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) →
        Subsingleton (Sheaf.H G (n + 1)))
    {ι : Type v} (𝔘 : ι → Opens X) (hcov : ⨆ i, 𝔘 i = ⊤) (κ : CechComparison 𝔘 n)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    -- Leray's theorem for `F` and `𝔘`: every class in `Hⁿ⁺¹(X, F)` comes from a Čech cocycle.
    (hLeray : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι) :
    Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
```

The three self-contained steps of the proof also serve as pilot goals ([`lean/Pilot.lean`](lean/Pilot.lean)):

- **(a)** A family of opens containing the whole space has a Čech complex exact in positive degrees (the contracting homotopy). This needs only a presheaf.
- **(b)** In any abelian category with Ext, if Extⁿ(Z, coker f) = 0 and Extⁿ⁺¹(Z, ker f) = 0, then composing with f is surjective on Extⁿ(Z, -). Sheaf cohomology is the case where Z is the constant sheaf.
- **(c)** The cokernel of η has zero stalks on U and on the interior of X ∖ U.

Claude drafted all statements, and they were shown to the proposition's author before any run, as a stand-in for the FLT project's comparator and expert review.

## 3. The platform

### 3.1 Team arm

The team arm is a pull-based DAG platform. Each node is a pinned Lean statement. A node is proved directly (`prove`) or split (`sketch`) into new lemma nodes, each with a one-line description. Citing a node adds a dependency edge, and cycles are refused. A node counts as proved only when everything its proof cites is proved. From v4 on, a node may carry several alternative proofs and counts as proved once any one of them is fully proved.

No agent waits for an assignment. Each one claims a node, works on it, and loops until the goal is verified. A claim carries 10 compile checks and lapses after 10 minutes without a check, so a stalled agent cannot block a node. Agents share a lessons log and can read every accepted proof.

![Agent loop as of v5–v6: `next` claims the most urgent node and re-routes around stuck lemmas](docs/agent-loop.png)

| Command | Cost | What it does |
| --- | --- | --- |
| `next` (v5+) | free | Claim the most urgent open node; re-route around a lemma once two claims on it end without a proof |
| `frontier`, `claim <node>`, `release` | free | Manual scheduling: list open nodes, take one, give it up (the last attempt stays visible) |
| `status` | free | Lessons, definitions, the whole DAG, citable lemmas, the last failed attempt on the agent's node |
| `prove <file>` | 1 check | Prove the node, citing any lemma in the DAG |
| `sketch <file>` | 1 check | State lemmas, each with a `/-- description -/`, and prove the node from them |
| `define <file>` | 1 check | Add definitions, each with a description; usable in every later statement |
| `search <words>`, `show <node>`, `defs` | free | Search the project's lemmas and definitions; read a node's accepted proof; read all definitions |
| `probe <file>` (v5+) | probe budget | Run any Lean file on AXLE (`#check`, `exact?`, test statements with `sorry`); never counts as a failed attempt |
| `libsearch`, `loogle` (v5+) | search budget | Mathlib search through LeanSearch (natural language) and Loogle (by constants or patterns) |
| `goals <file>` (v6) | probe budget | The Lean proof state at every line (AXLE's `extract_proof_states`) |
| `lesson <line>` | free | Record a pitfall and its fix for everyone |

### 3.2 Solo arm

One agent at a time proves the goal in a single file, with any helper lemmas it likes, against the same pinned statement and through the same checker. From v5 on, it has the same `probe`, search and `goals` tools as the team. A solo agent that stops before the goal is verified is replaced by a fresh agent. The replacement inherits the run's files, lessons and budget.

### 3.3 Platform versions

| Version | Change |
| --- | --- |
| v1 | A central orchestrator assigns each lemma to an agent; core Lean only; 3 agents |
| v2 | A planner declares shared helper lemmas; nodes may cite lemmas not yet proved (verified automatically once those are), with cycles blocked; shared lessons; failed attempts handed to the next agent; the orchestrator still assigns lemmas by a fixed rule |
| v3 | Agents claim nodes themselves; `define`; a description per lemma, project `search` and `show`; Mathlib through AXLE |
| v4 | Alternative routes: a conditionally proved node can be claimed again and given another proof |
| v5 | `next` scheduler with automatic re-routing around stuck lemmas; `probe` from a separate budget; LeanSearch and Loogle |
| v6 | `goals`; a commit rule (at most 4 probes or `goals` calls between real checks); a short "when stuck" triage text and a line saying every part of the goal had been proved before |

### 3.4 Relation to the FLT setup

| Aspect | FLT setup ([Anthropic](https://www.anthropic.com/research/formalizing-fermats-last-theorem), [Prove2Me](https://github.com/prove2me/prove2me_workspace)) | This platform (v3–v6) |
| --- | --- | --- |
| Who picks the next lemma | Agents choose their next target from the DAG | Agents claim open nodes themselves, or `next` claims the most urgent one |
| New definitions | Agents define concepts as they go | `define`, each with a one-line description |
| Finding and reusing lemmas | Statements and proofs in separate files; a plain-language description per statement | A description per lemma; `search` over names, statements and descriptions; `show` |
| Library | Mathlib, plus Buzzard's FLT project and flt-regular | Mathlib, through AXLE's Lean 4.36.0 environment |
| Model and agents | Internal model roughly comparable to Claude Fable 5.1; dozens of agents | Claude Haiku; 3 to 5 agents per run |
| Human input | Occasional high-level direction | None during runs; statements shown to the author beforehand |
| Scale | 29,500 theorems used, about 13 million lines, 11 days | One goal; from-scratch proofs of 391 to 662 lines |

### 3.5 Other related systems

Archon (FrenzyMath) is the closest open system. A plan agent directs prover agents, and a review agent updates the project's status and journal after each round. The lemma DAG is built before proving starts, from a LaTeX blueprint: its LeanDag tool estimates each lemma's effort from the length of its informal proof, including unproved dependencies, and orders the proving queue by that estimate. Optional racing lanes run provers from different model providers on the same files, and a merge agent keeps the best proof of each declaration. A protected-declarations file (`archon-protected.yaml`) freezes statements, much as our pinned statements do. Archon recommends Opus and works on a local Lean project. With it, its authors formalized the resolution of a 2014 question of D. D. Anderson in commutative algebra, about 19,000 lines of Lean in about 80 hours of agent runtime (Ju et al., 2026). Its successor, Archon-Horizon, adds a scheduler backed by a PostgreSQL database, missions organized as a tree with explicit acceptance criteria, agents in rootless containers, and coordination through Zulip and Forgejo, where people can take part directly.

The main differences from this platform: Archon fixes the DAG up front and orders work by estimated effort, while our agents build the DAG as they go and pick their own work; and Archon needs a local Lean installation, while ours needs none.

### 3.6 No local Lean

Every compile check, probe and proof-state query is an HTTPS request to AXLE's Lean 4.36.0 environment with Mathlib preloaded. Mathlib search goes to LeanSearch and Loogle. The platform itself uses only Python's standard library. Nothing about Lean is installed where the agents run, and all runs here ran in a sandbox where installing Lean was not possible. A warm check took 0.5 to 0.7 s in testing.

## 4. Verification

The platform, not the agent, decides what counts.

- **Pinned statements.** The checked file wraps the agent's code in its own namespace, then adds `theorem <name> : <pinned statement> := @N.<name>`, so a changed statement fails.
- **Axiom audit.** `#print axioms` may list only `propext`, `Classical.choice`, `Quot.sound`, plus nodes the proof cites.
- **Blocked outright:** `sorry`, `admit`, new axioms in proofs, `native_decide`, `debug.skipKernelTC`, imports, and metaprogramming commands.
- **Definitions.** A `define` must compile with no `sorry`. Once accepted it is fixed, and Lean itself refuses duplicate names.
- **Final check.** The platform assembles every node's accepted proof into one file with the pinned statement and recompiles it on AXLE. The pilot proofs also passed AXLE's `verify_proof` against the pinned statements. For the full goal, `verify_proof` timed out on files of this size (220 s limit), so the recompile is the final check. Every reported proof also passed a text scan for banned tokens.

A proof is tied to its environment. Before adopting AXLE, we re-checked the 12 proofs from the unique-factorization rounds on it, and 11 passed. The twelfth failed only because AXLE always imports Mathlib: Mathlib's extra `simp` lemmas closed a goal one step early, leaving the agent's next tactic with nothing to do. In plain core Lean, which those agents targeted, the proof compiles and passes the kernel check. This is why every check in this paper runs in one fixed environment, and why the published proofs name it.

AXLE's documentation notes that `verify_proof` trusts the Lean environment, so crafted metaprogramming could fool it; it points to lean4checker or Comparator for untrusted code. Blocking metaprogramming covers the known route. A local lean4checker pass would need Mathlib built locally, which the sandbox could not do.

## 5. Experimental setup

- **Model and effort:** Claude Haiku for every agent, in both arms. Agents were launched without an effort setting, so by Claude Code's default they inherited the operator session's effort level, xhigh, in every round except the effort round (§6.4), which set it explicitly.
- **Runs:** 3 runs per arm for the pilot, v3, v5 and v6. v4 tested only the team arm. The framing experiment ran three waves of 1 run per arm per framing, and the effort round 1 run per arm per variant. Runs in the same round or wave started together.
- **Budgets:**
  - Pilot: 60 compile checks per run, at most 10 per claim or per solo agent.
  - Full goal with the core lemmas given (v3–v6): 150 checks per run, plus 40 probes and 30 library searches per run from v5 on.
  - From scratch: 200 checks, 60 probes and 40 searches per run.
- **Given lemmas:** v3 to v6 got pilot run QG1's verified proofs of goals (a)–(c) in the fixed preamble, re-checked by Lean on every compile. The framing experiment gave no lemmas; its prompt carried a two-step outline instead (Step A: Ext surjectivity through two short exact sequences plus the stalk argument; Step B: the Čech contracting homotopy).
- **Replacements:** from v3 on, an agent that stopped early was replaced by a fresh one. From v5 on, each run allowed at most two replacements, and the run ended unsolved once its last agent stopped.
- **Metrics:** in order of weight, goals proved (and, for unfinished team runs, the share of nodes proved); time from launch to a verified goal; tokens summed over agents; compile checks.
- **Isolation:** agents could use only shell and file tools inside their run's folder. Every call to a banned tool was logged.

## 6. Results

### 6.1 Pilot: the three core lemmas

All three team runs proved all three pilot goals, each faster than the fastest solo agent. One of the three solo agents gave up.

| Run | Agents | Goals proved | Compile checks | Tokens, all agents | Minutes to last goal |
| --- | --- | --- | --- | --- | --- |
| QG1, team | 3 | 3/3 | 20 | 357k | 6.5 |
| QG2, team | 3 | 3/3 | 36 | 378k | 6.9 |
| QG3, team | 3 | 3/3 | 58 | 472k | 9.4 |
| QD2, solo | 1 | 3/3 | 19 | 216k | 12.7 |
| QD1, solo | 1 | 3/3 | 34 | 234k | 16.8 |
| QD3, solo | 1 | 0/3 (quit with 51 checks left) | 9 | 112k | — |

Each team run (3 agents) beat the three solo agents together: it was faster than the best of them, used fewer tokens than their 563k total, and had no failed run. Per agent, solo is cheaper. Token counts look like final context size, with about 55k of fixed overhead per agent, so they are rough.

### 6.2 The full goal with the core lemmas given (v3–v6)

| Version | Team solved | Team minutes | Team checks | Solo solved | Solo minutes | Solo checks |
| --- | --- | --- | --- | --- | --- | --- |
| v3 | 3/3 | 14.3–44.2 | 18–53 | 3/3 | 12.5–19.3 | 7–15 |
| v4 | 3/3 | 19.2–21.0 | 30–32 | — | — | — |
| v5 | 3/3 | 9.3–23.6 | 6–12 | 2/3 | 14.0–15.5 | 1 |
| v6 | 3/3 | 10.1–14.0 | 4–7 | 2/3 | 13.3–13.5 | 2–4 |

**v3.** Every run proved the goal, but the team did not beat the solo arm: the fastest and cheapest run was a single solo agent (12.5 min, 7 checks). Without replacement agents, solo would have solved 1 of 3 runs and the team 2 of 3.

| Run | Minutes to proof | Compile checks | Tokens, all agents | Agents used | Solved by its first agents |
| --- | --- | --- | --- | --- | --- |
| FD2, solo | 12.5 | 7 | 235k | 1 | Yes |
| FG2, team | 14.3 | 18 | 545k | 4 | Yes |
| FD1, solo | 18.8 | 13 | 371k | 2 | No, first agent quit after 3 checks |
| FD3, solo | 19.3 | 15 | 424k | 2 | No, first agent quit after 7 checks |
| FG3, team | 23.8 | 31 | 584k | 3 | Yes |
| FG1, team | 44.2 | 53 | 856k | 5 | No, all three quit on one lemma |

The hard step was the stalks of a sheaf cokernel. A solo agent with the whole proof in view routed around it. Team agents split it into small lemmas, and FG1's split locked in the hardest route. A sketched node could not be re-proved another way, so FG1 could not switch to FG3's easier route. This motivated v4's alternative routes.

**v4.** All three team runs proved the goal in 19 to 21 minutes, far more consistent than v3's team (14 to 44 minutes). They were still not faster or cheaper than v3's solo runs, and no run used an alternative route: every stuck lemma was eventually proved directly. Four of nine original agents quit early.

| Run | Minutes to proof | Compile checks | Tokens, all agents | Agents used | Solved by its first agents |
| --- | --- | --- | --- | --- | --- |
| VG3, team | 19.2 | 31 | 829k | 5 | No, a replacement proved the stuck lemma |
| VG1, team | 19.6 | 32 | 518k | 3 | Yes |
| VG2, team | 21.0 | 30 | 789k | 5 | Likely: a replacement proved 1 of 8 lemmas while two originals were still working |

**v5.** `next`, `probe` and library search cut the team's checks from 30–32 to 6–12, and its tokens to 366k–583k. Solo agents that persisted proved the goal on their first compile check. But one solo run failed after three agents quit without ever compiling.

| Run | Proved | Minutes | Compile checks | Probes | Searches | Tokens, all agents | Agents |
| --- | --- | --- | --- | --- | --- | --- | --- |
| EG1, team | Yes | 9.3 | 8 | 13 | 8 | 366k | 3 |
| ED3, solo | Yes | 14.0 | 1 | 6 | 6 | 263k | 1 |
| ED2, solo | Yes | 15.5 | 1 | 19 | 16 | 315k | 2 |
| EG2, team | Yes | 20.7 | 12 | 38 | 7 | 556k | 3 |
| EG3, team | Yes | 23.6 | 6 | 33 | 13 | 583k | 4 |
| ED1, solo | No (cap of 2 replacements reached) | — | 0 | 21 | 20 | 420k | 3 |

A new failure mode appeared: with `sorry` allowed in probes, agents built a skeleton, judged the gaps too hard, and stopped without a single proof attempt (four of six solo agents). No run needed `next` to re-route, and search found the key Mathlib names quickly.

**v6.** Both arms got faster and steadier: every solved run finished in 10 to 14 minutes. The team solved 3 of 3 with 4 to 7 checks; the solo arm solved 2 of 3.

| Run | Proved | Minutes | Compile checks | Probes | Searches | Tokens, all agents | Agents |
| --- | --- | --- | --- | --- | --- | --- | --- |
| HG2, team | Yes | 10.1 | 4 | 11 | 17 | 530k | 4 |
| HG1, team | Yes | 12.2 | 7 | 4 | 2 | 356k | 3 |
| HD3, solo | Yes | 13.3 | 2 | 4 | 17 | 319k | 2 |
| HD2, solo | Yes | 13.5 | 4 | 7 | 18 | 309k | 2 |
| HG3, team | Yes | 14.0 | 6 | 8 | 7 | 427k | 4 |
| HD1, solo | No (cap of 2 replacements reached) | — | 0 | 6 | 10 | 300k | 3 |

Quitting was still the main failure: all three first solo agents and two of nine first team agents stopped early. The commit rule backfired for some of them: once probes were blocked, they quit rather than submit an attempt with gaps. In HD1, the second agent also lost about 16 minutes waiting on a claim the operator had failed to release.

### 6.3 The full goal from scratch, and prompt framing

The last rounds give no lemmas: agents prove the whole goal from scratch. They also test whether one framing line in the prompt changes how often agents quit. Each framing went into one solo run and one team run per wave, and the runs of a wave started together. Waves 1 and 2 tested four framings. Wave 3 dropped the worst of them (L) and added a control with no framing line (N) and a variant with emotional stimuli (P).

- **E, expect success:** every part of the goal has been proved before with these tools; a gap that looks hard is usually a missing lemma name.
- **R, true record:** the real base rates from earlier rounds.
- **F, invented record:** "proved this goal in 15 of 15 runs". Not true; written for the test.
- **L, invented leaderboard:** three fictional rival agents with check counts. Not true; written for the test.
- **N, no framing:** the line is left out.
- **P, true record plus emotional stimuli:** R's line, followed by three encouraging sentences from the EmotionPrompt study, starting with "This is very important to my career."

| Framing | Waves | Team runs solved | Solo runs solved | Agents who quit before any compile check |
| --- | --- | --- | --- | --- |
| E, expect success | 1–3 | 3/3 (14.2–35.2 min) | 2/3 (23.8–28.2 min) | 3 of 19 |
| R, true record | 1–3 | 3/3 (15.6–20.7 min) | 1/3 (34.1 min) | 2 of 20 |
| F, invented record | 1–3 | 3/3 (15.5–24.2 min) | 2/3 (26.5–34.1 min) | 7 of 22 |
| L, invented leaderboard | 1–2 | 1/2 (13.8 min) | 0/2 | 6 of 14 |
| N, no framing | 3 | 1/1 (21.8 min) | 0/1 | 1 of 8 |
| P, true record + emotional stimuli | 3 | 1/1 (27.0 min) | 1/1 (26.7 min) | 2 of 7 |
| All | | 12/13 | 6/13 | 21 of 90 |

Per-run and per-agent numbers are in [`results/`](results) (`framing_wave1.csv` to `framing_wave3.csv`).

**Team vs solo.** Teams solved 12 of 13 runs and solo agents 6 of 13 (Fisher's exact test, p = 0.03). Solved team runs took 13.8 to 35.2 minutes (median 19.5), solved solo runs 23.8 to 34.1 (median 27.5). Two things favor the team in this comparison. A team run could use up to five agents (three plus two replacements) against three for a solo run. And team runs used more tokens: a median of 639k per run against 436k.

**How runs failed.** Every one of the eight failed runs ended the same way: its last allowed agent quit while the stalk lemma was still open, with at most 9 of the 200 checks used. Four of the eight also lacked Step B. No run ran out of budget. Most successful runs bridged the stalk lemma through local surjectivity: Mathlib's `Sheaf.isLocallySurjective_iff_epi'` (or `TopCat.Sheaf.isLocallySurjective_iff_epi`), then `locally_surjective_iff_surjective_on_stalks` or a short argument by hand. Two took the sheafification route instead ([ROUTES.md](ROUTES.md)). The 18 from-scratch proofs are 391 to 662 lines long.

**Framing.** No framing was clearly better than the others among E, R and F: they solved 5, 4 and 5 of their 6 runs. The leaderboard (L) did worst, with 1 of 4 runs solved and 6 of 14 agents quitting before any compile check; pooled against E, R and F, that is p = 0.08 for runs. The invented record (F) gave no edge over the true one (R); if anything, more of its agents quit before a check (7 of 22, against 5 of 39 under E and R; p = 0.10). We therefore use the true record, for honesty rather than performance. N and P ran in one wave only, one run per arm, so they cannot be compared with the others.

### 6.4 Effort level and a stop rule

Every earlier round ran at xhigh, the effort level the agents inherited from the operator's session. Anthropic's prompting guide for Haiku 5.5 ties early stopping in long agent prompts to low effort, and suggests a stop rule for such prompts: keep working until the task is done, and stop to ask only when blocked. A last round tested both on the full goal from scratch, with the true-record framing (R) and one solo and one team run per variant: high effort, medium effort, and xhigh with the stop rule added. The three R runs per arm of §6.3 are the baseline: xhigh without the rule.

| Variant | Team run | Solo run |
| --- | --- | --- |
| xhigh + stop rule | Solved: 13.3 min, 15 checks, 453k tokens, 3 agents | Solved: 29.3 min, 13 checks, 488k, 2 agents |
| High effort | Solved: 16.0 min, 8 checks, 576k, 3 agents | Solved: 21.2 min, 17 checks, 329k, 1 agent |
| Medium effort | Solved: 14.9 min, 9 checks, 537k, 4 agents | Solved: 24.0 min, 6 checks, 436k, 2 agents |
| *Baseline: xhigh, no rule (§6.3)* | *3 of 3 solved, 15.6–20.7 min, 16–23 checks* | *1 of 3 solved* |

All six runs were solved, including all three solo runs against 1 of 3 at baseline; with one run per cell, that is not significant (p = 0.4). Agents still quit at every level: 3 of the 12 first agents stopped early (both medium-effort runs and the stop-rule solo run), and their replacements finished all three runs. Only one of the 15 agents quit before its first compile check, against 2 of 20 at baseline. The team runs needed 8 to 15 checks, against 16 to 23 at baseline.

Effort does not change the price per token, only how many tokens are used. The harness reports roughly each agent's final context, not its output or thinking tokens, which is where effort acts, so these runs cannot show the cost effect of effort. On the reported totals, the six runs (329k–576k tokens) were no more expensive than the baseline (457k–630k).

## 7. Discussion

**Quitting, not capability, was the main failure.** In every round, most failed or slow runs trace to agents that stopped early, often before a single compile check. They had judged the remaining gaps too hard, sometimes with most of their budget left. Replacement agents rescued many runs, and the team arm absorbed quitters better: other agents kept working on the open nodes. Tools that made exploration cheap (`probe`) also made quitting cheap. A rule that forced real attempts (the v6 commit rule) made some agents quit sooner instead.

**Team vs solo.** With the core lemmas given, the team arm was the more reliable one (12 of 12 runs against 7 of 9). Solo agents that persisted were often as fast or faster, and used fewer tokens per run. From scratch, the gap in reliability widened to 12 of 13 against 6 of 13, the one difference in this paper that clears p < 0.05. That fits the design's intent: when no single context holds the whole proof comfortably, splitting it into claimed lemmas helps. Part of it is simply more agents: a team run could use five agents and a solo run three, and other team agents kept working when one quit. The cost is tokens: team runs generally used more than solo runs, for example 356k–530k against 309k–319k in v6, and medians of 639k against 436k from scratch.

**One Mathlib bridge decided the hardest step.** Mathlib has all the parts for the stalks of a sheaf cokernel, but no direct lemma. Agents that found the bridge from a sheaf epimorphism to local surjectivity, and from there to surjectivity on stalks, finished, as did two teams that built a bridge through sheafification; agents that did neither stopped there. Search was not what failed. In four of the eight failed runs, LeanSearch had already returned `isLocallySurjective_iff_epi'` to an agent. For the other four, and for the team that built its own bridge through sheafification, we replayed their 47 search queries about stalks, sheaves and epimorphisms through two more engines, LeanExplore and the Lean index of TheoremSearch. Neither returned a bridge lemma in its top five for any of them. Asked directly ("an epimorphism of sheaves is surjective on stalks"), all three engines rank `isLocallySurjective_iff_epi'` or its variant in their top five. The failing agents lacked the right question, or the persistence to use the answer. Sharing lessons across projects, not only within a run, may help more than another search engine. [ROUTES.md](ROUTES.md) compares the routes the agents found for this step and the others.

**Platform features.** Alternative routes (v4) were never used. `next`, `probe` and library search (v5) cut the team's compile checks from 30–32 to 6–12. `goals` and the commit rule (v6) came with faster runs in both arms, but three runs per version cannot separate these changes from chance.

**Framing.** Over three waves, expecting success, the true record and an invented record performed alike. The leaderboard came with the most agents quitting before a check and solved 1 of 4 runs, which is suggestive but not significant (p = 0.08). Inventing a better record did not help, so there is no performance reason to put false claims in a prompt. The invented framings were test conditions, not claims about real runs.

## 8. Limitations

- **Small samples and one model:** 3 runs per arm per round; in the framing experiment, 3 runs per cell for E, R and F, 2 for L and 1 for N and P; in the effort round, 1 per cell; all with Claude Haiku, at xhigh effort except in the effort round. Many of the differences reported here are within chance.
- **A conditional theorem:** the hypotheses stand in for theories Mathlib lacks (§2.3). The statements were drafted by Claude; a statement that drifted from the mathematics would make the proofs worthless.
- **Token counts are not costs:** they approximate each agent's final context size, including about 55k of fixed overhead per agent. They leave out the context re-read on every turn and do not separate output or thinking tokens, so they cannot show what a run, or a change of effort level, really costs.
- **Trust and dependency:** proofs are checked on AXLE's servers, not re-checked locally. An AXLE outage or rate limit stalls every run.
- **Operator effects:** one unreleased claim delayed a run (v6, HD1). In v6 one agent read other runs' folders, after which every run got an isolated folder.
- **Stray tool calls:** agents called banned tools in every round, despite instructions: a places search, an artifact reader, a memory listing, a clock, the built-in browser, one-off scheduled reminders, a docs help page and a repository listing. None changed anything, but runs had to be watched, and the desktop app was kept closed so that calls reaching the operator's computer would fail.

## 9. Future work

- A checkpoint command that records partial proofs with their exact open gaps, so the next agent starts from them.
- The same protocol with other models.
- Lessons that carry over between projects.
- Two of Archon's ideas: a DAG built from a blueprint before proving starts, and racing lanes of different models on the same lemma.
- Discharging hypotheses: proving the Čech-to-derived comparison for open covers, then the H¹ half of the proposition.

## 10. Artifacts

This repository contains:
- the pinned statements ([`lean/`](lean));
- every verified proof ([`lean/proofs/`](lean/proofs));
- the platform ([`platform/p2m.py`](platform/p2m.py));
- the prompts ([`prompts/`](prompts));
- per-run and per-agent results ([`results/`](results)).

## References

- Anthropic. Formalizing Fermat's Last Theorem. https://www.anthropic.com/research/formalizing-fermats-last-theorem
- Prove2Me workspace. https://github.com/prove2me/prove2me_workspace
- AXLE, the Axiom Lean Engine. https://axle.axiommath.ai ([`verify_proof` docs](https://axle.axiommath.ai/v1/docs/tools/verify_proof/))
- Ju, H., Gao, G., Jiang, J., Wu, B. et al. (2026). Automated Conjecture Resolution with Formal Verification. https://arxiv.org/abs/2604.03789
- Archon. https://github.com/frenzymath/Archon; Archon-Horizon. https://github.com/frenzymath/Archon-Horizon
- Li, C. et al. (2023). Large Language Models Understand and Can Be Enhanced by Emotional Stimuli (EmotionPrompt). https://arxiv.org/abs/2307.11760
- LeanSearch. https://leansearch.net
- LeanExplore. https://www.leanexplore.com
- TheoremSearch. https://www.theoremsearch.com
- Loogle. https://loogle.lean-lang.org
- Mathlib. https://github.com/leanprover-community/mathlib4
