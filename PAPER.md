# Team vs solo Lean agents: a Prove2Me-style DAG on a sheaf-cohomology theorem

Nov 28–30, 2026

**Abstract.** We compare two ways for Claude Haiku agents to prove a research-level theorem in Lean 4 with Mathlib: Hⁿ⁺¹(X, j\_\*(𝓕|U)) = 0 for a member U of a Leray cover of a space of dimension n + 1. The team arm is a Prove2Me-style platform: agents claim lemmas in a shared DAG, sketch and prove them, and share lessons. The solo arm is one agent proving the goal in one file. Every compile check runs on AXLE's cloud Lean service, so neither arm needs a local Lean installation. Mathlib lacks three theories the proof uses: Čech-to-derived comparison, the Leray spectral sequence and covering dimension. We state the facts the proof takes from them as hypotheses, and the agents prove everything else. With the three core lemmas given, the team arm solved every run from v3 to v6 (12 of 12) and the solo arm 7 of 9. Solo agents that kept going were often faster and cheaper, but many quit before trying. From scratch with a proof outline in the prompt, over four waves, teams solved 14 of 15 runs and solo agents 6 of 15 (Fisher's exact test, p = 0.005). Every failed run ended with its last agent quitting; in most, the stalks of a sheaf cokernel were still open, a step that needs a Mathlib bridge from a sheaf epimorphism to surjectivity on stalks. A framing line in the prompt made no clear difference, except that an invented leaderboard did worst. Lower effort (high, medium) or Anthropic's suggested stop rule solved all six runs of an effort round. Checkpoints that pass partial proofs to the next agent (v7) let all three solo runs finish. Without the outline, teams solved 3 of 3 runs and solo agents 0 of 3. On that harder goal, agents mostly quit on a wrong mathematical argument, and teammates who read it often quit too; a platform change that files such doubts apart from the Lean lessons came before a round that proved 8 of 10 runs. In three later comparisons of eight runs per arm, a non-proving lead agent solved 5 against 3, hiding doubts that no one had checked in Lean solved 6 against 3 with half as many agents quitting before a check, and a lead on top of hidden doubts tied 5 against 5; none of these differences is beyond chance. Two-run pilots on five new targets repeated the team-vs-solo pattern on a small scale: on the two targets both arms ran, teams proved 3 of 4 runs and solo agents 0 of 4. A three-step chain on Čech cohomology was proved in 2 of 2 runs once the preamble supplied the two facts at which every earlier attempt had stopped, after two versions that proved 0 of 4. A fourth version replaced the cokernel by the sheaf of Čech 1-cocycles and supplied only general sheaf facts; it was also proved in 2 of 2 runs, with every Čech-specific step done by the agents. Two later pilots borrowed from the prompt OpenAI published for the unit-distance problem. A resolution-only framing proved that version 2 of 2, faster than the standard framing, but agents still quit early. Web access made no difference on a target that the platform's own library search already made easy. No platform variant or framing in the last rounds was clearly better than another; on the evidence we have, we recommend teams with checkpoints and private doubts (v9.1, or v9.3, which adds untested fixes on top of it), medium effort, one search engine, and the true record with Anthropic's stop rule.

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
3. **Controlled team-vs-solo comparisons:** a pilot, platform versions v3 to v7, a four-wave framing experiment on the full goal from scratch, the same goal with no outline, and a second target; then team-only rounds on the harder goal to choose a platform setup and a framing; and two-run pilots on five new targets (§6.13).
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

The cover hypothesis `hcov` (the union of the 𝔘 i is all of X; Lean reads `⨆ i, 𝔘 i = ⊤` as `(⨆ i, 𝔘 i) = ⊤`) is not used by any proof. Everything a cover is needed for in the mathematics is already assumed by `hLeray`, so the argument works for any family of opens; we keep `hcov` so that the statement says what the proposition says.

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
| `checkpoint <file>` (v7+) | 1 check | Compile a file with `sorry` at the gaps; list each gap with its exact goal (AXLE's `sorry2lemma`) and save it for the next agent; never verifies a node |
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
| v7 | `checkpoint`; `next` shows the next agent the best and the last checkpoint on its node; no automatic re-routing |
| v7.1 | In a team, the goal can be checkpointed only after it has been split with `sketch` |
| v7.2 | Sketched lemmas must be propositions; data has to come from `define` |
| v7.3 | Probe budget raised from 60 to 120 per project |
| v7.4 | Doubts: a lesson saying a statement cannot be proved is filed apart from the Lean lessons, as an unverified doubt with a note on re-routing; the handoff for a stuck lemma names its parent for re-routing; a prompt paragraph on doubts |
| v7.4.2 | A sketch lemma whose statement does not elaborate on its own is rejected (v7.4.1 tested doubts on a lesson's whole text) |
| v8 | A lead agent (§6.10): it never proves; it rules on doubts, withdraws lemmas it finds false (reopening their parent) and writes guidance shown to every worker |
| v9 | Checked doubts (§6.11), on v7.4.2: a lemma is withdrawn only when Lean accepts a proof of its negation (`disprove`), and unchecked doubts are not shown to teammates |
| v9.1 | v9 with the re-route advice back next to `disprove` (re-sketch the parent when a lemma is false but a disproof is out of reach) |
| v9.2 | v9.1 with a narrower doubt detector: a lesson is kept private only when it says a statement cannot be proved, that the hypotheses do not reach it, or calls itself a doubt; topic words such as "density" no longer count, and a lesson that says the objection is resolved is shared. A sketcher is told privately when a new lemma states none of the hypotheses of the node it splits but uses the same notions. Not tested in a comparison |
| v9.3 | v9.2 plus two fixes for problems exposed by the 2026 pilot runs on new targets ([`routes/`](routes/README.md)). (1) `decls <fragment>` lists every declaration in the checker's Mathlib whose name contains a fragment. Agents in all six flasque runs missed `IsFlasque.epi_of_shortExact` and `of_shortExact_of_isFlasque₁₂`, and Q02 re-proved both. (2) A goal checkpoint refused in team mode now says how to turn the file into a sketch. Two of the four team workers in those runs who quit without a check (Q01x, R01x) quit right after that refusal. Used in the K2, K3 and K4 pilots (§6.13) but not tested in a comparison; the platform in [`platform/p2m.py`](platform/p2m.py) |
| v10 | v8's lead on top of v9.1: it refutes doubts (a refuted doubt is shown to all with the correction) and writes guidance, but cannot uphold a doubt or withdraw a lemma |

Each change from v7.1 on fixed a problem seen in a run: v7.0 let a team agent checkpoint the unsplit goal, and its teammates then sat idle; a team on the second target (§6.7) stated a sheaf morphism as a sketch axiom, which no one could ever prove; the harder target used up 60 probes; and on the harder target, agents filed mistaken doubts as lessons, and teammates who read them quit (§6.8). Search through more engines is an option (`P2M_LIBSEARCH_ENGINES`: LeanSearch, LeanExplore and TheoremSearch's Lean index), off by default.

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

- **Model and effort:** Claude Haiku for every agent, in both arms. Agents were launched without an effort setting, so by Claude Code's default they inherited the operator session's effort level, xhigh, in every round except the effort round (§6.4) and the medium-effort run of the platform round (§6.8), the comparisons of §6.10–6.12 and the pilots of §6.13, which set it explicitly.
- **Runs:** 3 runs per arm for the pilot, v3, v5 and v6. v4 tested only the team arm. The framing experiment ran four waves of 1 run per arm per framing, and the effort round 1 run per arm per variant. The v7 and no-outline rounds ran 3 runs per arm; the second target 1 per arm; the platform round 1 team run per setup; the last framing round 2 team runs per framing. Runs in the same round or wave started together, except in the last two rounds, where new runs started as agents finished. The 2026 pilots (§6.13) ran 2 runs per cell with no replacements.
- **Budgets:**
  - Pilot: 60 compile checks per run, at most 10 per claim or per solo agent.
  - Full goal with the core lemmas given (v3–v6): 150 checks per run, plus 40 probes and 30 library searches per run from v5 on.
  - From scratch: 200 checks, 60 probes and 40 searches per run; 120 probes from v7.3 on.
- **Given lemmas:** v3 to v6 got pilot run QG1's verified proofs of goals (a)–(c) in the fixed preamble, re-checked by Lean on every compile. The framing experiment gave no lemmas; its prompt carried a two-step outline instead (Step A: Ext surjectivity through two short exact sequences plus the stalk argument; Step B: the Čech contracting homotopy).
- **Replacements:** from v3 on, an agent that stopped early was replaced by a fresh one. From v5 on, each run allowed at most two replacements, and the run ended unsolved once its last agent stopped. The last framing round (§6.9) allowed five.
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

The next rounds give no lemmas: agents prove the whole goal from scratch, with a two-step outline in the prompt. They also test whether one framing line in the prompt changes how often agents quit. Each framing went into one solo run and one team run per wave, and the runs of a wave started together. Waves 1 and 2 tested four framings. Wave 3 dropped the worst of them (L) and added a control with no framing line (N) and a variant with emotional stimuli (P). Wave 4 repeated N and P.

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
| N, no framing | 3–4 | 2/2 (21.8–24.4 min) | 0/2 | 5 of 16 |
| P, true record + emotional stimuli | 3–4 | 2/2 (12.0–27.0 min) | 1/2 (26.7 min) | 3 of 13 |
| All | | 14/15 | 6/15 | 26 of 104 |

Per-run and per-agent numbers are in [`results/`](results) (`framing_wave1.csv` to `framing_wave4.csv`).

**Team vs solo.** Teams solved 14 of 15 runs and solo agents 6 of 15 (Fisher's exact test, p = 0.005). Solved team runs took 12.0 to 35.2 minutes (median 19.5), solved solo runs 23.8 to 34.1 (median 27.5). Two things favor the team in this comparison. A team run could use up to five agents (three plus two replacements) against three for a solo run. And team runs used more tokens: a median of 639k per run against 431k.

**How runs failed.** Every one of the ten failed runs ended the same way: its last allowed agent quit, with at most 9 of the 200 checks used. In the first eight, the stalk lemma was still open, and four of them also lacked Step B. No run ran out of budget. Most successful runs bridged the stalk lemma through local surjectivity: Mathlib's `Sheaf.isLocallySurjective_iff_epi'` (or `TopCat.Sheaf.isLocallySurjective_iff_epi`), then `locally_surjective_iff_surjective_on_stalks` or a short argument by hand. Two took the sheafification route instead ([routes/pushrestrict.md](routes/pushrestrict.md)). The 20 proofs from these waves are 391 to 662 lines long.

**Framing.** None of E, R and F was clearly better than the others: they solved 5, 4 and 5 of their 6 runs. The leaderboard (L) did worst, with 1 of 4 runs solved and 6 of 14 agents quitting before any compile check; pooled against E, R and F, that is p = 0.08 for runs. The invented record (F) gave no edge over the true one (R); if anything, more of its agents quit before a check (7 of 22, against 5 of 39 under E and R; p = 0.10). We therefore use the true record, for honesty rather than performance. N and P ran in two waves, one run per arm each. P solved 3 of 4 runs and N 2 of 4; in wave 4, all three solo agents under N quit before a single compile check. These counts are too small to rank N and P.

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

### 6.5 Checkpoints (v7)

Through v6, a solo agent that quit took its partial proof with it: its replacement saw only the lessons and the last failed check. v7 adds `checkpoint`, a compile check that accepts `sorry`, lists each gap with its exact goal and saves the file; `next` shows the next agent the best and the last checkpoint on its node. v7 drops v6's automatic re-routing, which no run had needed. We tested v7.1 on the full goal from scratch with the outline, the true-record framing (R) and xhigh, three runs per arm.

| Run | Proved | Minutes | Compile checks | Of them checkpoints | Tokens, all agents | Agents |
| --- | --- | --- | --- | --- | --- | --- |
| VT4, team | Yes | 10.0 | 11 | 0 | 439k | 3 |
| VT6, team | Yes | 17.0 | 14 | 8 | 503k | 3 |
| VT5, team | Yes | 21.3 | 25 | 13 | 686k | 4 |
| VS1, solo | Yes | 38.6 | 12 | 11 | 626k | 3 |
| VS3, solo | Yes | 39.7 | 20 | 19 | 511k | 3 |
| VS2, solo | Yes | 45.2 | 19 | 18 | 598k | 3 |

All six runs were solved. Every solo run used all three of its agents in the same way: the first two quit, each leaving a checkpoint with fewer gaps (3 or 4 gaps, then 1), and the last agent closed the last gap, which was the stalk lemma every time. Under the same framing without checkpoints (§6.3, R), 1 of 3 solo runs was solved; 3 of 3 against 1 of 3 is not significant (p = 0.4), but the mechanism is visible in every run. Solo runs got slower (38.6–45.2 minutes against 34.1), since each agent spent time on its predecessor's checkpoint. Team runs solved in 10.0–21.3 minutes with 11–25 checks, against 15.6–20.7 minutes and 16–23 checks at R baseline.

A first version (v7.0) let a team agent checkpoint the unsplit goal; in all three team runs, one agent then held the goal while its teammates waited. v7.1 requires a sketch before the goal can be checkpointed in a team, and the team runs were repeated; the table shows the repeat.

### 6.6 No outline

The outline in the prompt gives away the two ideas the proof needs. A harder version of the task leaves it out: the prompt states the goal and the hypotheses, and the true-record line says that earlier agents proved the goal when the prompt included the author's outline. Three runs per arm, v7.1, xhigh.

| Run | Proved | Minutes | Compile checks | Tokens, all agents | Agents |
| --- | --- | --- | --- | --- | --- |
| OT3, team | Yes | 23.1 | 30 | 748k | 5 |
| OT2, team | Yes | 25.1 | 20 | 781k | 5 |
| OT1, team | Yes | 34.1 | 36 | 794k | 5 |
| OS1, solo | No | — | 2 | 209k | 3 |
| OS2, solo | No | — | 3 | 217k | 3 |
| OS3, solo | No | — | 3 | 209k | 3 |

Teams solved 3 of 3 and solo agents 0 of 3 (p = 0.1). Every solo run ended within 6.5 minutes: its three agents together made 2 or 3 checkpoints and no proof attempt. The missing idea is that j_*(F|_U) has zero stalks outside the closure of U, so the cokernel of the unit F → j_*(F|_U) is supported on the frontier of U, which is closed with empty interior, and the second hypothesis applies to it. Solo agents saw the cokernel supported on X ∖ U, concluded that U had to be dense, and stopped. In each team run some agent found the frontier argument and sketched the goal along it; other agents proved the pieces. In OT2, one agent had first posted the density claim as a lesson, and a later agent found the route anyway. The three team proofs are 568 to 715 lines.

### 6.7 A second target

To see whether the platform works beyond one theorem, we stated a second one, taken from the author's question about a counterexample on S³: for V ⊆ X and the inclusions j : V → X and ℓ : closure V → X, the pushforwards j_* M_V and ℓ_* M_{closure V} of constant sheaves are isomorphic, provided every point of closure V has arbitrarily small open neighbourhoods meeting V in a preconnected set ([`lean/StatementB.lean`](lean/StatementB.lean)). The prompt carried an informal proof. Solo run BS1 proved it in 10.9 minutes (2 agents, 7 checks, 299k tokens), through Mathlib's sheaf of locally constant functions and a locally bijective map from the constant presheaf. Team run BT2 proved it in 11.8 minutes (4 agents, 20 checks, 537k tokens). A first team run (BT1) had stated a sheaf morphism as a sketch axiom, which no one could prove; it was stopped after 4 minutes, and v7.2 now rejects such lemmas. With both arms solving it in about 11 minutes, this target does not separate them, so we ran no more on it.

### 6.8 Which platform setup is strongest

The no-outline goal separates teams from solo agents, so the last rounds used it, team runs only, to pick the strongest setup and then the best framing. Four setups ran side by side, one run each, with the true-record framing and at most two replacements per run (five agents):

| Run | Setup | Proved | Minutes | Compile checks | Agents | First agents that quit before any check |
| --- | --- | --- | --- | --- | --- | --- |
| T02 | v7.3, medium effort | Yes | 28.8 | 17 | 5 | 2 of 3 |
| T03 | v7.3, xhigh, three search engines | Yes | 33.7 | 45 | 5 | 0 of 3 |
| T01 | v7.3, xhigh | No: one lemma open at the cap | — | 22 | 5 | 2 of 3 |
| T04 | v6, xhigh (no checkpoints) | No: one lemma open at the cap | — | 21 | 5 | 3 of 3 |

Both failures came within one lemma: T01's last open node was the stalk of a sheaf cokernel, T04's the Čech cone homotopy. T03 made only 13 library searches, and its proof uses the same Mathlib lemmas as runs with LeanSearch alone, so its success says nothing about search. With one run per setup, none of these differences means anything on its own.

The round showed a failure we had not seen at this scale. Within six minutes, 7 of the 12 first agents quit without a single check, and most of them gave the same reason. The cokernel of the unit is supported on X ∖ U, they argued, so the second hypothesis applies only if U is dense, and the goal must be missing a hypothesis. The step they missed is that j_*(F|_U) has zero stalks off the closure of U, which puts the support on the frontier. The first agent to reach this conclusion recorded it as a lesson; teammates who read the lesson agreed and quit, often within a minute or two. In T03 a sketched lemma really had lost a hypothesis, and the agent who found that quit too, believing that only the author could change a statement, though re-sketching its parent was allowed.

We therefore made v7.4 (§3.3) before the framing round. A lesson that says a statement cannot be proved is filed as an unverified doubt, shown apart from the Lean lessons, with a note that a sketched lemma can be false and should be routed around by re-sketching its parent, while a goal holds as stated, so an argument that it needs an extra hypothesis has a wrong step. The handoff for a stuck lemma names its parent. From v7.4 on, a run could also use up to eight agents (five replacements).

### 6.9 Framing on the harder target

The framing round ran on v7.4 at xhigh, two runs per framing. Every framing kept the platform's own text, including v7.4's paragraph on doubts.

- **N:** no framing line.
- **R:** the true record (agents proved this goal before when the prompt included the author's outline; this prompt has none).
- **RS:** Anthropic's stop rule for long agent prompts, then R.
- **RE:** R, then the three EmotionPrompt sentences (P in §6.3).
- **RSE:** the stop rule, R and the EmotionPrompt sentences.

| Framing | Runs proved | Proved by the first three agents | Minutes | First agents that quit before any check |
| --- | --- | --- | --- | --- |
| RS, stop rule + true record | 2 of 2 | 2 of 2 | 26.1, 30.9 | 2 of 6 |
| RE, true record + encouragement | 2 of 2 | 2 of 2 | 29.8, 45.8 | 3 of 6 |
| RSE, all three | 2 of 2 | 1 of 2 | 24.0, 57.2 | 3 of 6 |
| N, no framing | 1 of 2 | 1 of 2 | 25.9 | 3 of 6 |
| R, true record | 1 of 2 | 0 of 2 | 44.5 | 3 of 6 |

Per-run and per-agent numbers are in [`results/`](results) (`platform_tournament.csv`, `framing_hard.csv`).

Eight of the ten runs were proved, every one of them with at most four agents. The two that were not:

- **T05 (R)** used all eight agents and failed. Its first sketch had dropped the goal's hypotheses from a lemma, which made the lemma false. The six agents who came after all showed that it was false (with the zero comparison map and a one-set cover) and filed the doubt, but none re-sketched the goal around it, even with v7.4's pointer in the handoff.
- **T11 (N)**: all three first agents quit within three minutes, without a check, on the density argument. The session ended before replacements could run, so this run is unfinished rather than failed.

In four runs, a later agent explicitly refuted a teammate's doubt (T08, T09, T12, T14) and the team went on to prove the goal; in T09 the first three agents had all quit, and the first replacement proved every lemma.

The stop rule with the true record (RS) did best: both runs were proved by their first three agents, in 26 and 31 minutes, and the fewest of its first agents quit before a check. With two runs per framing, though, the gaps between framings are within chance: 14 of the 30 first agents quit before any check, spread between 2 and 3 per framing.

### 6.10 A lead agent

Danus (FrenzyMath) steers its workers with a main agent. We tested a light version: in platform v8, each run gets a lead agent that never proves. It rules on every doubt (`refute` or `uphold`, with a reason everyone sees), withdraws a lemma it judges false (the routes citing it are removed and its parent reopens), and keeps a short guidance note in every worker's handoff. The control arm had four workers on v7.4.1, so both arms ran four agents. Everything else was fixed in advance ([`experiments/lead/PLAN.md`](experiments/lead/PLAN.md)): the no-outline goal, Claude Haiku at medium effort for every agent including the lead, the stop rule with the true record, LeanSearch only, and no replacement agents. Eight runs per arm, launched in pairs of one lead run and one control run.

| Arm | Runs proved | Minutes to proof | Workers who quit before any check | Tokens per run (median) |
| --- | --- | --- | --- | --- |
| Lead + 3 workers (v8) | 5 of 8 | 19.7–48.5 (median 30.7) | 4 of 24 | 602k |
| 4 workers (v7.4.1) | 3 of 8 | 16.4–24.5 (median 24.2) | 9 of 32 | 590k |

The lead arm proved two more runs (Fisher's exact test, p = 0.62), and fewer of its workers quit before a check. Neither difference is beyond chance. Per-run and per-agent numbers are in [`results/`](results) (`lead_comparison.csv`).

What the leads did matters more than the totals. They ruled on 15 doubts and withdrew 3 lemmas, while the control arm's 9 doubts went unanswered:
- **Rescue.** In L01 a worker sketched a lemma with a `by` block inside its statement; stored on one line, it broke every later check in the run. The lead withdrew it and the team recovered. This was a platform defect, now rejected up front (v7.4.2).
- **Refutation.** In L03 and L07 the leads explained why the density argument fails (the cokernel lives on the frontier of U) and corrected a worker's exact sequence (the unit is not injective); both teams finished. In L08 the lead correctly withdrew a false lemma (that the unit is an epimorphism, with a counterexample).
- **Harm.** In L04 a worker claimed that the cokernel of F → 0 is F (it is the kernel; the cokernel is 0) and doubted a true lemma on that basis. The lead upheld the doubt, withdrew the lemma and told the team a correct lesson was wrong. It reversed itself later, but a withdrawal cannot be undone; the goal was left without a route, and the run failed.
- **Out of reach.** L05 stalled on a Lean step (stalks of a sheaf cokernel) that no ruling could help with.

Without a lead, unanswered wrong doubts did the most damage: in C06 all four agents quit within 7 minutes, without a single check, on the density argument.

A same-model lead helps when its judgment is right and hurts when it is wrong, and on platform actions it is not checked. That is the case for v9, which allows a withdrawal only on a disproof Lean accepts: L08's withdrawal would have needed one, and L04's could not have happened.

### 6.11 Checked doubts (v9)

Two failures in §6.10 had the same root: a doubt that nothing had checked. In L04 a lead withdrew a true lemma on a wrong doubt; in C06 four agents read each other's wrong doubt and quit. Platform v9 adds two rules on top of v7.4.2. A lemma can be withdrawn only by `disprove <node> <file>`, a Lean proof of its negation (one project check; it may cite only verified nodes; on success the routes citing the lemma are removed and its parent reopens). A doubt that is not backed by such a proof stays private: the platform records it but shows it to no teammate. The control arm ran the current recommended platform, v7.4.2, which files doubts apart from the Lean lessons and shows them to everyone with the advice to re-route. The plan was fixed before any run ([`experiments/lead/PLAN_v9.md`](experiments/lead/PLAN_v9.md)): four Haiku workers at medium effort per run, no lead, no replacements, the stop rule with the true record, LeanSearch only, eight runs per arm in batches of two v9 and two control runs.

| Arm | Runs proved | Minutes to proof | Workers who quit before any check | Tokens per run (median) |
| --- | --- | --- | --- | --- |
| Checked doubts (v9) | 6 of 8 | 18.2–33.3 (median 22.6) | 7 of 32 | 642k |
| Control (v7.4.2) | 3 of 8 | 21.1–40.3 (median 24.5) | 14 of 32 | 545k |

The v9 arm proved three more runs (Fisher's exact test, p = 0.32; against all 16 control runs, adding the eight of §6.10, 6 of 8 against 6 of 16, p = 0.19), and half as many of its workers quit before a compile check (p = 0.11, treating agents as independent, which they are not). None of these differences is beyond chance. Every proof was reassembled into one file and recompiled on AXLE; per-run and per-agent numbers are in [`results/`](results) (`v9_comparison.csv`). The control runs used fewer tokens mainly because several ended early.

No agent used `disprove`, in any of the 32 v9 workers. Whatever v9 changed, it did so by hiding unchecked doubts, not by checking them in Lean. Counterexamples here need a space and a sheaf with nonzero cohomology, which no agent tried to build.

What happened in the runs:
- **Doubts that did not spread.** In D02, D06 and D07 one agent quit at the start on the density argument, and in D06 another doubted a true lemma (the surjectivity half, which kept both hypotheses). Their teammates never saw these doubts; in D06 the next agent proved the doubted lemma by the frontier argument. All three runs finished.
- **Doubts that did.** In three control runs agents quit one after another, citing the doubts already filed: B02 (three agents; the fourth refuted the doubt and proved five lemmas, then stopped with two open), B03 (three agents) and B07, where all four quit without a single check.
- **A false lemma that v9 could not remove.** D04's first sketch dropped the dimension hypothesis from its surjectivity lemma, which made the lemma unprovable. Three agents saw that something was wrong, and none re-routed. v9's paragraph on doubts had replaced the control's advice ("if you are sure a lemma is false, re-route: claim its parent and sketch it again") with the `disprove` instruction, so the two arms also differ in that advice. A Lean disproof of a lemma that merely lacks a hypothesis is far harder than a re-sketch, so this run shows a weakness of v9 as built. In the control arm, B05's first sketch also had false lemmas (that the unit is a monomorphism); one agent found a counterexample and another re-routed around it, but the run ran out of agents with two true lemmas open.
- **Out of agents.** D01 failed on Lean work, with the stalks of a sheaf cokernel still open, and B08 failed the same way after an agent had refuted the density doubt.

Hiding unchecked doubts looks worth keeping; the evidence is suggestive, not conclusive. The version to test next keeps the re-route advice next to `disprove` and adds back a lead that can refute doubts but cannot withdraw anything (v10, in [`experiments/lead/`](experiments/lead)).

### 6.12 A lead on top of checked doubts (v10)

§6.10 found a lead useful when its judgment was right and harmful when it withdrew a true lemma; §6.11 found private doubts promising. Platform v10 combines them: on top of v9.1, a lead that reads every doubt (workers never see a doubt unless the lead refutes it), refutes doubts with a reason that every worker then sees, writes guidance, and can `disprove` a lemma in Lean, but has no `uphold` or `withdraw`. Its prompt forbids telling workers a statement is false unless Lean has disproved it, except to point out a hypothesis a lemma dropped. The control was v9.1 with four workers. Everything else matched §6.11, and the plan was fixed before any run ([`experiments/lead/PLAN_v10.md`](experiments/lead/PLAN_v10.md)).

| Arm | Runs proved | Minutes to proof | Workers who quit before any check | Tokens per run (median) |
| --- | --- | --- | --- | --- |
| Lead + 3 workers (v10) | 5 of 8 | 19.4–36.5 (median 20.5) | 3 of 24 | 604k |
| 4 workers (v9.1) | 5 of 8 | 17.7–30.9 (median 25.4) | 6 of 32 | 651k |

The arms tied (Fisher's exact test, p = 1). All ten proofs were reassembled and recompiled on AXLE; per-run numbers are in [`results/`](results) (`v10_comparison.csv`).

The leads were idle most of the time. Over runs of 19–40 minutes each lead took 3–11 actions that changed anything (25–51 tool calls, mostly `watch`, which waits up to 2.5 minutes for worker activity), and used 84k–124k tokens against 66k–265k per worker. Their few actions cut both ways:
- **Helped.** In K02 the lead disproved a false lemma in Lean (that the unit is a monomorphism, with a skyscraper sheaf on a point and U = ∅), one of two accepted disproofs in all runs (the other is T01z's, §6.13); the workers re-split its parent and finished. In K05, K06 and K08 the leads refuted the density doubt by pointing to the frontier of U.
- **Hurt.** In K03 the lead judged a wrong doubt correct (that the kernel of the unit blocks the argument; hypothesis 1 disposes of it) and repeated it in its guidance as the run's blocker; no worker took that lemma afterwards, and the run failed. In K01 and K05 the lead's first note passed the density worry to every worker before correcting it, and in K05 a worker cited the lead's guidance as part of its reason to quit. Guidance is unchecked text, so it can carry a doubt past the rule that keeps unchecked doubts private.

Re-routing came back with the restored advice: agents in K02, K05, K07, W01 and W06 went around a false or unprovable lemma with a corrected one. Agents in W03 saw that a lemma was false (it had no hypotheses at all) and still did not re-route.

The doubt detector misfiled useful lessons. It reacts to words such as "density" or "does not apply", and under private doubts a misfiled lesson is hidden: correct outlines from D05, D07 and W02, which said that density is not needed, were never shown to teammates. All three runs still finished.

Platform v9.2 narrows the detector to claims that a statement cannot be proved or that the hypotheses do not reach it, plus lessons that call themselves doubts, and shares a lesson that says the objection is resolved or corrected. Replayed on the 80 doubts filed in the comparison runs, it would share 34: outlines, corrections, Lean and platform notes, all but about two of them correct, including the three outlines above. On the 137 lessons that were shared it would newly file 6, all of them doubts. The logs keep only the first 300 characters of each lesson, so these counts are approximate.

v9.2 also adds a check aimed at dropped hypotheses, shown only to the sketcher. When a new lemma states none of the hypotheses of the node it splits, but uses at least half of the constants of one of them, the sketch reply lists those hypotheses and says to re-sketch with the hypothesis added if the lemma's proof needs it. Adding a hypothesis the parent has never makes a lemma false. On the 451 lemmas sketched in the comparison runs, this rule flags 64. 51 of those were later proved, so most flags are false alarms. The two lemmas known to be false for this reason, `hsurj_ax` (K05) and `coker_exact` (K07), are both flagged. We keep the note private because a public flag on a true lemma would act like a public wrong doubt (§6.11). Dropped hypotheses were rare here: these two lemmas were the only known cases in 48 runs, and agents caught both. So we did not test the note in a comparison: no feasible number of runs would show its effect on runs proved.

A lead that only reviews adds little on top of private doubts. A lead that also proves, and checks each new lemma against the goal's hypotheses, is the next comparison.

### 6.13 Pilots on new targets (2026)

Every comparison above used one theorem. To find a target for a replication, ideally one that raises more doubts, we piloted five new targets from the author's questions, two runs per cell ([`experiments/pilots-2026/`](experiments/pilots-2026/PILOT_NOTES.md)). A team had four Haiku workers at medium effort and no replacements. A solo run had one agent with the same budgets: 200 checks, 120 probes and 40 searches. The prompt carried Anthropic's stop rule and no record, since none existed. All runs used platform v9.2 except the six on K2, K3 and K4, which used v9.3. Per-run numbers are in [`results/`](results) (`pilots_2026.csv`, built by [`tabulate.py`](experiments/pilots-2026/tabulate.py)). The routes of the nine verified proofs are compared in [`routes/`](routes/README.md). Token counts were recorded only for K4 (`pilots_2026_k4_usage.csv`: 1.55 million tokens for its 8 agents) and for §6.14. Minutes count from each run's first agent action. An earlier version counted from run setup, which added about 6 minutes to target A's runs and under a minute to the others.

| Target | Pinned statement | Team | Solo | Team minutes to proof |
| --- | --- | --- | --- | --- |
| M: a contractible space has H⁰ = A and Hᵠ = 0 for q ≥ 1, with homotopy-invariant pullbacks given as hypotheses | [`StatementContractible.lean`](lean/StatementContractible.lean) | 2/2 | 0/2 | 13.0, 19.6 |
| N: the same with no homotopy invariance given, which Mathlib lacks | – | not run | 0/2 | – |
| G: a flasque sheaf on a compact space is acyclic | [`StatementFlasque.lean`](lean/StatementFlasque.lean) | 1/2 | 0/2 | 20.0 |
| A: if Ȟ¹ = 0 on every finite family of opens, all higher alternating Čech cohomology vanishes | [`StatementCechInduction.lean`](lean/StatementCechInduction.lean) | 2/2 | not run | 15.3, 19.0 |
| K, K2, K3, K4: the author's Ext-free chain, in four versions (below) | [`StatementCechChain.lean`](lean/StatementCechChain.lean) (K3), [`StatementCechChainK4.lean`](lean/StatementCechChainK4.lean) | 0/2, 0/2, 2/2, 2/2 | not run | 33.5, 38.9 (K3); 32.2, 34.3 (K4) |

All nine proofs were reassembled into one file each and recompiled on AXLE: 222 to 1552 lines, standard axioms only.

**Teams against solo agents.** On M and G, the two targets both arms ran, teams proved 3 of 4 runs and solo agents 0 of 4 (Fisher's exact test, p = 0.14). The arms are unequal: a team had four agents, a solo run one. All six solo agents stopped on their own with at least 195 of their 200 checks unused, and the N and G agents stopped within 3 minutes. Both M solo agents reached the same single gap, H⁰ of a point. Both M teams closed it, by different routes: P02 through a quotient presheaf whose map from the constant presheaf is locally bijective, and P01 through stalks. Mathlib has a shorter route that no agent found (`IsLocalSite.full_constantSheaf`).

**Missed Mathlib lemmas.** Mathlib has G's two key steps (`TopCat.Sheaf.IsFlasque.epi_of_shortExact` and `of_shortExact_of_isFlasque₁₂`), but no agent in the six G runs found them.
- **Q02** re-proved both and built "injective ⇒ flasque" itself, in 697 lines. One of its lessons wrongly told teammates that Mathlib has no such lemma.
- **Q01** failed after its sketch introduced a false lemma: that an epimorphic image of a flasque sheaf is flasque. The lemma drops the hypothesis that the kernel is flasque. No one flagged it, and all four workers stopped after 4 checks in total.

v9.3's `decls`, which lists declarations by a fragment of their name, is meant to make such lemmas easy to find.

**The chain, in four versions.** The chain is the author's proof, and it avoids Ext:
1. The hypothesis (every monomorphism out of I restricted to an open W is onto on sections after taking the cokernel) gives Ȟ¹ = 0 for every finite family, through the sheafified Čech complex on W.
2. A Mayer–Vietoris induction gives every degree. This step is target A, which both of A's teams proved without hints.
3. Compactness reduces any cover to a finite subcover.

The statement did not change from K to K3. Following the author's rule, each of those versions fixed what the runs before it exposed and recorded what changed and why ([routes/cech-chain.md](routes/cech-chain.md)). K4 came from the author's question whether the cokernel could be avoided.
- **K** (hints v1, platform v9.2): 0/2. S01 proved everything except Step 1, and S02 also left one step of the induction open. No worker tried to build the Čech sheaves on W that Step 1 needs: Step 1 (in S02, its main lemma) was released unproved eight times. The hints' induction dropped the last open, and that bookkeeping stalled S02, while both A teams had dropped the first.
- **K2** (preamble adds the Čech 0-cochain sheaf, proved a sheaf, and its augmentation ε; hints v2 with the first-open induction; platform v9.3): 0/2. Both runs now split Step 1, and the checkpoints on its parts named the same two gaps: ε is a monomorphism, and on sections the kernel of the cokernel map is the image of ε. Two agents in different runs (U02z, U01x) found, independently, that hints v2 were wrong: their link cochain is a cocycle only through δ∘δ = 0, which the hints said was not needed.
- **K3** (preamble proves both gaps, `cechEps_mono` and `cechEps_ker`; hints v3 use R01's link cochain, which needs no δ∘δ = 0): 2/2, in 33.5 and 38.9 minutes, with 16 and 27 checks and proofs of 1085 and 1541 lines.
- **K4** (no cokernel: the hypothesis is stated with short exact sequences, and Step 1 runs through 0 → I|_W → 𝒞⁰ → 𝒵¹ → 0, where 𝒵¹ = ker(𝒞¹ → 𝒞²). The preamble builds 𝒞^p and 𝒵¹ as sheaves, with ε and δ⁰ on W. It proves three general sheaf facts, injective on sections ⇒ mono, exact on sections ⇒ exact and locally onto ⇒ epi, but no fact specific to the Čech complex. Hints v4; platform v9.3): 2/2, in 32.2 and 34.3 minutes, with 31 and 22 checks and proofs of 1552 and 1517 lines. The agents proved all of Step 1 themselves: ε is injective on sections, the sequence is exact on sections, δ⁰ is locally onto, and the result carries from the family W ⊓ V back to V. They wrote 467 and 524 lines for it, against 446 and 460 in K3, where two of its facts were given. Step 1 was verified at 20.6 and 26.5 minutes, and Step 2 closed last.

K3 shows that teams of Haiku agents can assemble a long chain once its two hardest sheaf-theoretic facts are given. It does not show that they can build those facts: the operator (Claude, in the session that ran the experiment) proved them after K2 showed where every attempt stopped. Each version also changed more than one thing, and K → K2 changed the platform too, so these runs cannot say which change mattered. K4 narrows the gap: given general sheaf facts but no Čech-specific ones, both teams did every Čech-specific step of Step 1. Against K2, though, K4 changed the route, the general facts and the hints at once.

**Doubts.** The 62 agents filed three doubts. All three were correct and kept private by v9.2's detector, and in each case the agent who filed it also fixed the problem. In V02, a sketched lemma (`h1_sections`) had an overlap hypothesis too weak to prove it: with W = M it would make every restriction map onto. V02y noticed and filed it as a lesson. v9.2's detector classed it as a doubt and kept it from the team. V02y then re-sketched the parent with a corrected lemma, a teammate proved it, and the run finished. Here a private doubt did no harm, because the agent who found the flaw also fixed it. Unlike the agents in D04 (§6.11), V02y had the re-route advice that v9.1 restored. In T01, T01x's own sketch of Step 1 stated three lemmas for every open W, dropping W ≤ ⨆ V, and with the empty family they are false. T01x and T01z each filed a doubt. T01x re-sketched Step 1 with W := ⨆ V, and T01z disproved one of the false lemmas in Lean, with a skyscraper sheaf on a point and the empty family. That is the second accepted disproof in all runs and the first by a worker; the other was by K02's lead (§6.12), with the same kind of counterexample. Q01's false lemma was never doubted at all. With or without hints, these targets raised too few doubts to test the doubt rules.

**The sketch-time note** (v9.2) flagged 22 of the 163 lemmas sketched in team runs. Of these, 20 were later proved, and one more (δ∘δ = 0 in U01) is true but was still open when its run ended. The remaining one was `h1_sections`, which is false, but not because it lacks a hypothesis of its parent. The note did not fire on Q01's false lemma, for two reasons: there the hypotheses are instance arguments such as `[F.IsFlasque]`, which the note does not read, and the dropped hypothesis was about the kernel, not one of the parent's. It did not fire on T01's three false lemmas either.

**v9.3.** Agents called `decls` five times: once in each K3 run and three times in T01. None of the 24 workers on v9.3 ended without a check, against 6 of 32 team workers on v9.2. Two of those six never quit: they got WAIT from `next` for most of their run. The targets also differ, so this is not a test of v9.3.

**What the pilots suggest.** Four-worker teams proved M, G and A without hints (G in one run of two), and solo agents proved none of the targets they ran. The chain needs support. With K4's support (general sheaf facts, no Čech-specific ones), both teams did all of the Čech mathematics. None of these targets raises enough doubts to replicate §6.11 and §6.12.

### 6.14 A resolution-only framing and web access (2026-12)

OpenAI published the prompt behind its proof that the planar unit-distance conjecture fails (Erdős problem #90). The prompt asks for a complete proof or a complete disproof, says that partial progress does not count, lists the partial results that do not count, and gives no hints, literature or tools. A general-purpose model, not scaffolded for proof search, answered it. Two pilots tested features of that setup on our platform, with two team runs per arm, platform v9.3, four Haiku workers at medium effort and no replacements. Setups and notes are in [`experiments/pilots-2026/`](experiments/pilots-2026) (`setup19.py`, `setup20.py`, `PILOT_NOTES.md`), with per-agent token counts in [`results/`](results) (`pilots_2026_framing_usage.csv`, `pilots_2026_web_usage.csv`).

**Framing R.** Framing R replaces only the stop rule of framing S. It says three things:
- only a verified goal counts;
- partial progress does not count and is no reason to stop (a sketch with open lemmas, a checkpoint with gaps, a lesson or a doubt);
- three ways earlier runs failed: stopping with checks unused, sketched lemmas that drop a hypothesis, and re-proving Mathlib.

The budget paragraph, which already says not to stop early, is the same in both arms. The control is T01 and T02 (§6.13), run the day before with the same prompt apart from that paragraph.

| Run | Framing | Proved | Minutes | Checks | Lines |
| --- | --- | --- | --- | --- | --- |
| T01 | S | yes | 34.3 | 22 | 1517 |
| T02 | S | yes | 32.2 | 31 | 1552 |
| [X03](lean/proofs/cech-chain/X03.lean) | R | yes | 17.7 | 24 | 1331 |
| [X04](lean/proofs/cech-chain/X04.lean) | R | yes | 28.5 | 23 | 1310 |

- **Speed.** The framing-R runs were faster, with about as many checks. Two runs per arm, run on different days, cannot separate this from chance.
- **Quitting.** Framing R did not stop agents from quitting. In X04 two of the four workers stopped with the goal open and most checks unused. The one solo agent under framing R (Y01) stopped after 3 of 200 checks, saying that this was the early stop its prompt warned about. The solo agent under framing S (J01) stopped after 2.
- **Solo cells dropped.** The author dropped the solo cells after one run each, since the team arm's advantage is settled for these targets.
- **A void first launch.** The first launch (X01, X02 and two solo runs) stopped mid-run when the operator's turn was interrupted, which stops every background agent. Those runs are void and are excluded from `pilots_2026.csv`.

**Web access.** The target needed a proof that was not published anywhere, so that a solve could not come from finding the answer. Target H is the author's "surjectivity characterization" ([`lean/StatementH1Char.lean`](lean/StatementH1Char.lean)): H¹(W, I|_W) = 0 for every open W if and only if every short exact sequence 0 → I|_W → F → G → 0 is onto on sections over W. There were no hints, and the preamble defines only `restr`.
- **Arms.** In E01 and E02 the prompt allowed WebSearch and WebFetch: at most 40 calls per agent, never the project's repository, no downloads through the shell, and every call logged by the agent. In H01 and H02 the usual rule (no web) applied.
- **Result.** All four runs proved H: H01 in 12.6 minutes with 6 checks, H02 in 4.2 with 4, E01 in 3.6 with 2 and E02 in 6.6 with 7. The four proofs recompile on AXLE with only the standard axioms.
- **The web was barely used.** Agents used it four times in all, and only two E01 agents did, neither of whom contributed to the proof. Every run found its Mathlib lemmas (`Sheaf.H.longSequence_exact₃`, `Sheaf.H.equiv₀`, `Abelian.Ext.subsingleton_of_injective` and others) with the platform's `decls` search.
- **Too easy.** H turned out too easy to test the web: the offline library search was enough.
- **Two caveats.** The repository ban rests on the agents' own logs, because the operator cannot see a subagent's tool calls. Half the workers (8 of 16) made no check: with one or two open nodes held by teammates, `next` said WAIT until the goal was verified.

The routes are compared in [routes/h1-char.md](routes/h1-char.md). H01 was slow because it proved the converse through an injective resolution; the others used an injective embedding and the long exact sequence.

**Library search at sketch time (a replay toward v9.4).** The proposal is that the platform search Mathlib for every new lemma when a sketch is accepted.
- **`exact?` alone.** Run on all 175 lemmas sketched in the 2026 team runs, `exact?` closes 14 ([`results/libsearch_replay_exact.csv`](results/libsearch_replay_exact.csv)). Thirteen are trivial, and the agents proved each in one check of 3 to 7 lines. The fourteenth is Q02's `flasque_quotient_flasque`, which `IsFlasque.of_shortExact_of_isFlasque₁₂` closes outright and which Q02 rebuilt.
- **A related-theorem search.** This ranks Mathlib theorems by the rare constants they share with the lemma. For Q02's `flasque_sections_surj`, it ranked `IsFlasque.epi_of_shortExact` and `of_shortExact_of_isFlasque₁₂` first and second. It costs about 130 seconds per lemma on AXLE, and the full replay was paused so as not to slow the pilots ([`replay_libsearch.py`](experiments/pilots-2026/replay_libsearch.py)).

**A restricted agent type.** The prompt asks agents to use only shell and file tools, and some did not (§8). An agent type whose only tools are Bash, Read, Write and Edit is now in [`.claude/agents/lean-worker.md`](.claude/agents/lean-worker.md). The session that ran these pilots loads agent types only at start, so it is untested.

## 7. Discussion

**Quitting, not capability, was the main failure.** In every round, most failed or slow runs trace to agents that stopped early, often before a single compile check. They had judged the remaining gaps too hard, sometimes with most of their budget left. Replacement agents rescued many runs, and the team arm absorbed quitters better: other agents kept working on the open nodes. Tools that made exploration cheap (`probe`) also made quitting cheap. A rule that forced real attempts (the v6 commit rule) made some agents quit sooner instead.

**Agents quit on wrong arguments, and teammates believed them.** On the harder target, the most common reason to quit was a mathematical claim, not a Lean error: that the goal needed U to be dense. The claim was wrong, but a teammate who read it as a lesson usually agreed and quit within a minute or two. Teams still won because someone eventually checked the claim instead of trusting it: in OT2, T08, T09, T12 and T14 a later agent found the frontier argument and refuted the doubt. A doubt can also be right: a sketch sometimes lost a hypothesis, which made a lemma false (twice before §6.11, and in D04). Then the agents who saw this quit instead of re-sketching the parent, though the platform allowed it and, from v7.4 on, said so in the handoff. Agents treated a pinned statement, even one written by another agent, as something only the author could change. A lead agent that rules on doubts (§6.10) refuted several wrong ones, but also once accepted a wrong doubt and withdrew a true lemma. Keeping unchecked doubts private (§6.11) halved the number of workers who quit before a check and came with three more solved runs out of eight, within chance. A lead on top of private doubts (§6.12) tied with no lead, 5 of 8 each: it was idle most of the time, and its guidance sometimes repeated the doubts the platform was hiding.

**New targets.** Two-run pilots on five new targets (§6.13) repeated the team-vs-solo pattern on a small scale: 3 of 4 runs against 0 of 4 where both arms ran. They also showed how support decides a hard target. On the author's three-step chain, teams went from 0 of 4 to 2 of 2 once the two facts at which every attempt stopped were given. A version through the sheaf of Čech 1-cocycles, which gave only general sheaf facts, was also proved 2 of 2, with the agents doing all of the Čech mathematics. Recording each fix as a numbered version, with what changed and why, made the series easy to follow: each version's failures named the next fix. Agents also checked the support they were given: two found the same flaw in the hints independently. Doubts were rare on all these targets. The three doubts filed were all correct and kept private, and in each case the agent who filed it fixed the problem, once with a disproof in Lean.

**Prompt and tools.** Telling agents that only a verified goal counts (§6.14) made the two team runs faster but did not stop individual agents from quitting with most checks unused. Quitting looks like a habit of the model, not something the stop rule causes. Web access was hardly used when the platform's own Mathlib search already found what the proof needed, so the web's value for these agents remains untested.

**Team vs solo.** With the core lemmas given, the team arm was the more reliable one (12 of 12 runs against 7 of 9). Solo agents that persisted were often as fast or faster, and used fewer tokens per run. From scratch, the gap in reliability widened to 14 of 15 against 6 of 15, the one difference in this paper that clears p < 0.05; without the outline it was 3 of 3 against 0 of 3. That fits the design's intent: when no single context holds the whole proof comfortably, splitting it into claimed lemmas helps. Part of it is simply more agents: a team run could use five agents and a solo run three, and other team agents kept working when one quit. The cost is tokens: team runs generally used more than solo runs, for example 356k–530k against 309k–319k in v6, and medians of 639k against 431k from scratch.

**One Mathlib bridge decided the hardest step.** Mathlib has all the parts for the stalks of a sheaf cokernel, but no direct lemma. Agents that found the bridge from a sheaf epimorphism to local surjectivity, and from there to surjectivity on stalks, finished, as did two teams that built a bridge through sheafification; agents that did neither stopped there. Search was not what failed. In four of the eight failed runs, LeanSearch had already returned `isLocallySurjective_iff_epi'` to an agent. For the other four, and for the team that built its own bridge through sheafification, we replayed their 47 search queries about stalks, sheaves and epimorphisms through two more engines, LeanExplore and the Lean index of TheoremSearch. Neither returned a bridge lemma in its top five for any of them. Asked directly ("an epimorphism of sheaves is surjective on stalks"), all three engines rank `isLocallySurjective_iff_epi'` or its variant in their top five. The failing agents lacked the right question, or the persistence to use the answer. Sharing lessons across projects, not only within a run, may help more than another search engine. [routes/pushrestrict.md](routes/pushrestrict.md) compares the routes the agents found for this step and the others.

**Platform features.** Alternative routes (v4) were never used. `next`, `probe` and library search (v5) cut the team's compile checks from 30–32 to 6–12. `goals` and the commit rule (v6) came with faster runs in both arms, but three runs per version cannot separate these changes from chance.

**Framing.** Over the four waves of §6.3, expecting success, the true record and an invented record performed alike. The leaderboard came with the most agents quitting before a check and solved 1 of 4 runs, which is suggestive but not significant (p = 0.08). Inventing a better record did not help, so there is no performance reason to put false claims in a prompt. The invented framings were test conditions, not claims about real runs.

**The strongest setup and framing.** No comparison in the last two rounds clears chance: one run per setup, two per framing. What the evidence supports, all of it from this paper:
- **Teams, not single agents,** when the argument has to be found: 3 of 3 against 0 of 3 without the outline, 14 of 15 against 6 of 15 with it (p = 0.005).
- **Checkpoints (v7.1 or later)** rather than v6: they carried solo progress across quitting agents in every v7 solo run, and the one v6 run of the platform round failed with one lemma left.
- **Private doubts (v9.1)**: in §6.11, hiding doubts that no one had checked came with 6 of 8 runs solved against 3 of 8 and half as many workers quitting before a check (within chance), with the re-route advice restored after D04. And enough replacements: every solved run of the last round needed at most four agents, but the two runs that failed at the five-agent cap of the platform round each had one lemma left. Agents that quit early are cheap (about 75k tokens each).
- **Medium effort is enough:** it solved its run, and the medium-effort runs of §6.4 solved theirs; tokens cost the same at every effort level, and lower effort usually means fewer of them.
- **LeanSearch alone:** extra search engines did not change what the agents found (§6.8 and the replay above).
- **Framing: the true record with Anthropic's stop rule (RS).** It did best in the last round, the xhigh stop-rule team was also the cheapest in §6.4, and it states nothing false. The evidence for it over the true record alone is weak.

## 8. Limitations

- **Small samples and one model:** 3 runs per arm per round; in the framing experiment, 3 runs per cell for E, R and F, 2 for L, N and P; on the harder target, 1 run per platform setup, 2 per framing, and 8 per arm in the lead-agent, checked-doubts and lead-with-checked-doubts comparisons; in the effort round, 1 per cell; in the 2026 pilots, 2 per cell; all with Claude Haiku, at xhigh effort except in the effort round, §6.10–6.12 and §6.13, which used medium. Many of the differences reported here are within chance.
- **The 2026 pilots (§6.13)** compare one solo agent with four team workers. The chain's support (preamble lemmas and hints) was written by the author and the operator, and the K3 preamble proves the two facts at which every K2 run stopped (the K4 preamble proves general sheaf facts). Each chain version changed several things at once. Token counts were recorded only for K4 and §6.14.
- **The December pilots (§6.14)** ran 2 runs per arm. The framing control ran a day earlier, and the web target was too easy to show an effect. Whether agents kept away from the repository rests on their own logs.
- **A conditional theorem:** the hypotheses stand in for theories Mathlib lacks (§2.3). The statements were drafted by Claude; a statement that drifted from the mathematics would make the proofs worthless.
- **Token counts are not costs:** they approximate each agent's final context size, including about 55k of fixed overhead per agent. They leave out the context re-read on every turn and do not separate output or thinking tokens, so they cannot show what a run, or a change of effort level, really costs.
- **Trust and dependency:** proofs are checked on AXLE's servers, not re-checked locally. An AXLE outage or rate limit stalls every run.
- **Operator effects:** one unreleased claim delayed a run (v6, HD1). In v6 one agent read other runs' folders, after which every run got an isolated folder. In the last framing round one run (T11) ended after its first three agents because the session ran out of time, not because its replacements were spent. That round also changed two things at once relative to the platform round (v7.4, and up to eight agents), so the two rounds cannot be compared directly. v7.4 tested doubts only on the first 300 characters of a lesson, so a few doubts were filed as lessons; the published v7.4.1 tests the whole text.
- **Stray tool calls:** agents called banned tools in every round, despite instructions: a places search, an artifact reader, a memory listing, a clock, the built-in browser, one-off scheduled reminders, a docs help page and a repository listing. In the checked-doubts comparison five of 64 agents reported such a call themselves (a clock three times, an artifact reader, an artifact file listing). In the lead-with-checked-doubts comparison seven did: an artifact-type listing, a repository listing, two empty calls to a document tool and a tool-list lookup (all refused or read-only), a one-off reminder that was created in the session and fired with the text "unused", and one attempt to run a shell on the operator's computer, which failed on its input; the computer was not connected. In the 2026 pilots eight of 88 agents did, all before December (none of the 26 agents in §6.14 reported one): a scheduled-task listing (read-only, empty), a clock, two attempts to run a shell on the operator's computer (one tool not loaded, one input rejected), a tool that does not exist, two calls to a document tool (both denied), and a one-off reminder, created in the session, that fired once with the text "unused". The launch rules were revised three times to name each of these tools; the calls went on. None changed anything, but runs had to be watched, and the desktop app was kept closed so that calls reaching the operator's computer would fail.

## 9. Future work

- Making re-routing the default when agents agree that a sketched lemma is false: the platform could re-open its parent itself, as v6 did for stuck lemmas.
- A lead that also proves and audits new lemmas against the goal's hypotheses, instead of waiting (§6.12).
- A way for an agent to mark a lesson as not a doubt; v9.2's narrower detector still relies on phrase patterns.
- A library of verified lemmas shared across projects, so later runs can cite what earlier runs proved.
- Testing v9.3 in a comparison, and making the sketch-time note read instance-argument hypotheses (§6.13).
- Targets where the agents must build infrastructure, like the Čech sheaves on an open that no K or K2 run built (§6.13).
- Web access on a target where the platform's library search is not enough, and the sketch-time library search of §6.14 as platform v9.4.
- The restricted agent type of §6.14 in place of the tool rules in the prompt.
- The same protocol with other models.
- Lessons that carry over between projects.
- Two of Archon's ideas: a DAG built from a blueprint before proving starts, and racing lanes of different models on the same lemma.
- Discharging hypotheses: proving the Čech-to-derived comparison for open covers, then the H¹ half of the proposition.

## 10. Artifacts

This repository contains:
- the pinned statements ([`lean/`](lean)), including the 2026 pilot targets;
- every verified proof ([`lean/proofs/`](lean/proofs));
- the platform: v9.3 in [`platform/p2m.py`](platform/p2m.py) (v9.1 with a narrower doubt detector, a private sketch-time note, `decls` and a clearer goal-checkpoint refusal; with an optional Kimina Lean Server backend), with a project setup script and the worker prompt template; v6 in [`experiments/p2m_v6.py`](experiments/p2m_v6.py), and the scripts and prompt templates of the experiments in [`experiments/`](experiments);
- the prompts of the earlier rounds ([`experiments/prompts/`](experiments/prompts));
- the 2026 pilot notes, the four versions of the chain's hints and the tabulation script ([`experiments/pilots-2026/`](experiments/pilots-2026));
- one page per theorem comparing the routes of its verified proofs ([`routes/`](routes/README.md));
- the December pilots' setups (`setup19.py`, `setup20.py`) and the library-search replay ([`experiments/pilots-2026/`](experiments/pilots-2026)), and the restricted agent type ([`.claude/agents/`](.claude/agents));
- per-run and per-agent results ([`results/`](results)), including the lead-agent (`lead_comparison*.csv`) and checked-doubts (`v9_comparison*.csv`) and lead-with-checked-doubts (`v10_comparison*.csv`) comparisons, and the 2026 pilots (`pilots_2026*.csv`).

## Appendix A. Results at a glance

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
| Lead agent (§6.10) | No outline; 4 agents, no replacements; lead + 3 workers (v8) vs 4 workers (v7.4.1) | 5/8 with a lead, 3/8 without | not run |
| Checked doubts (§6.11) | No outline; 4 workers, no replacements; v9 vs v7.4.2 | 6/8 on v9, 3/8 on v7.4.2 | not run |
| Lead + checked doubts (§6.12) | No outline; 4 agents, no replacements; lead + 3 workers (v10) vs 4 workers (v9.1) | 5/8 with a lead, 5/8 without | not run |
| Framing R on K4 (§6.14) | Resolution-only framing vs the standard one; 4 workers, medium effort, no replacements | R 2/2 (17.7, 28.5 min) vs S 2/2 (34.3, 32.2 min) | R 0/1, S 0/1 (both stopped within 3 checks) |
| Web access (§6.14) | Target H, no hints; web allowed vs not; 4 workers | web 2/2 (3.6, 6.6 min), no web 2/2 (12.6, 4.2 min); web used 4 times | not run |
| 2026 pilots (§6.13) | Five new targets; 4 workers or 1 solo agent, medium effort, no replacements; hints only for the chain | M 2/2, G 1/2, A 2/2; chain 0/2, 0/2, then 2/2 (K3) and 2/2 (K4); 13.0–38.9 min | M 0/2, N 0/2, G 0/2 |

Main findings:

- The team arm became the more reliable one: it solved every run from v3 to v6, 14 of 15 from scratch against 6 of 15 for solo agents (Fisher's exact test, p = 0.005), and 3 of 3 against 0 of 3 with no outline. A team run could use more agents (five against three) and more tokens.
- When a solo agent kept going, it was often as fast as the team or faster, and cheaper in tokens.
- Most solo failures came from agents that **quit early**, often before a single compile check. That was the dominant failure mode in every version.
- From scratch with the outline, most failed runs were still missing the same lemma: the zero stalks of a sheaf cokernel. Most successful runs found the Mathlib bridge `Sheaf.isLocallySurjective_iff_epi'` → surjective on stalks; two built one through sheafification.
- None of the framing lines clearly helped: expecting success, the true record and an invented record did about equally well. An invented leaderboard did worst.
- Lower effort (high, medium) or Anthropic's stop rule did not hurt: all six runs of that round were solved, one run per cell. Agents still quit at every effort level.
- Checkpoints (v7) carried solo progress across quitting agents: all three solo runs finished, each by its third agent.
- Without the outline, agents mostly quit on a wrong argument (that the goal needs U dense), and teammates who read it as a lesson often quit too. v7.4 files such doubts apart from the Lean lessons; v9, which hides doubts no one has checked, solved 6 of 8 runs against 3 of 8 (p = 0.32), with half as many workers quitting before a check.
- On new targets (§6.13), teams proved 3 of 4 runs where solo agents proved 0 of 4. The author's three-step chain was proved in 2 of 2 runs once two hard facts were given, after two versions that proved 0 of 4, and in 2 of 2 again through the sheaf of Čech 1-cocycles with only general sheaf facts given.
- A resolution-only framing (§6.14) proved K4 in 2 of 2 runs, faster than the standard framing, but agents still quit early. Web access was hardly used on a target that the platform's library search made easy.

All verified proofs are in [`lean/proofs/`](lean/proofs); the different routes they take are compared in [`routes/`](routes/README.md), one page per theorem. Each one compiles on AXLE as a single file against the pinned statement. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`, and the files contain no `sorry`, `admit` or `native_decide`.

## Appendix B. The recommended framing lines

The last framing round (§6.9) tested five framings on the harder goal, two team runs each. The one that did best puts two short paragraphs into the agent prompt, after the platform rules and just before the budget line:

> Keep working until everything the user asked for is done, and only stop to ask when you can't go on without the user or before a risky step. When the work the user asked for is done and checked, stop and report.
>
> RECORD: agents on this platform have proved this goal from scratch before, when the prompt included the author's proof outline. This prompt gives no outline, so finding the argument is part of the task.

- **The stop rule** (first paragraph) is the one Anthropic's prompting guide for Haiku 5.5 suggests for long agent prompts.
- **The true record** (second paragraph) states what earlier runs actually achieved. For another target, replace it with that target's real record, or leave it out if there is none. Don't invent one: an invented record did no better than the true one (§6.3).

| Framing | Runs proved | Proved by the first three agents | First agents that quit before any check |
| --- | --- | --- | --- |
| **Stop rule + true record** | **2 of 2 (26, 31 min)** | **2 of 2** | **2 of 6** |
| True record + encouragement | 2 of 2 | 2 of 2 | 3 of 6 |
| Stop rule + true record + encouragement | 2 of 2 | 1 of 2 | 3 of 6 |
| No framing | 1 of 2 | 1 of 2 | 3 of 6 |
| True record alone | 1 of 2 | 0 of 2 | 3 of 6 |

With two runs per framing, none of these gaps is statistically significant. We recommend this framing because it did best, costs nothing, says nothing false, and the xhigh stop-rule team was also the cheapest in the effort round. [`experiments/tournament/setup.py`](experiments/tournament/setup.py) builds the prompts for every framing (`N`, `R`, `RS`, `RE`, `RSE`; this one is `RS`).

## Appendix C. Similar projects, and what no local Lean costs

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
- OpenAI (2026). Planar Point Sets with Many Unit Distances. https://cdn.openai.com/pdf/74c24085-19b0-4534-9c90-465b8e29ad73/unit-distance-proof.pdf; announcement (May 20, 2026): https://openai.com/index/model-disproves-discrete-geometry-conjecture/
