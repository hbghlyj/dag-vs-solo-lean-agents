# Team vs solo Lean agents: a Prove2Me-style DAG on a sheaf-cohomology theorem

Nov 28–29, 2026

**Abstract.** We compare two ways for Claude Haiku agents to prove a research-level theorem in Lean 4 with Mathlib: Hⁿ⁺¹(X, j\_\*(𝓕|U)) = 0 for a member U of a Leray cover of a space of dimension n + 1. The team arm is a Prove2Me-style platform where agents claim lemmas in a shared DAG, sketch and prove them, and share lessons; the solo arm is one agent proving the goal in one file. Every compile check runs on AXLE's cloud Lean service, so neither arm needs a local Lean installation. With the three core lemmas given, the team arm solved every run from v3 to v6 (12 of 12) and the solo arm 7 of 9; solo agents that kept going were often faster and cheaper, but many quit before trying. From scratch, teams solved 3 of 4 runs and solo agents 1 of 4, and every failed run was still missing the same Mathlib bridge, from a sheaf epimorphism to surjectivity on stalks. The sections follow the experiment in order, starting from the v3 design.

## Goal

v3 has to beat a single direct Haiku chat on a theorem big enough that the direct chat sometimes fails or runs long, judged first on success rate, then time to a verified proof, then tokens.

On the two small theorems so far, direct chat was never beaten:

| Unique factorization, mean of 3 runs | Direct chat | DAG v1 | DAG v2 |
| --- | --- | --- | --- |
| Runs that proved it | 3/3 | 3/3 | 3/3 |
| Time to a verified proof | 267 s | 285 s | 254 s |
| Tokens, all agents combined | 131k | 330k | 217k |
| Largest single agent's context | 131k | 98k | 84k |
| Compile attempts (of which failed) | 2.0 (1.0) | 7.0 (2.7) | 10.7 (3.7) |

Two causes, both fixable. The proofs (about 230 lines) were small enough for one agent. And my scheduler handed out the hardest lemma last: in every v2 run it started at +176 s, then took only 57 to 105 s. v3 removes the scheduler and scales the target up.

## What changes from v2

v3 adopts four features of the FLT setup and keeps the model fixed, so any difference can be credited to the design rather than the model.

| Aspect | FLT setup ([Anthropic](https://www.anthropic.com/research/formalizing-fermats-last-theorem), [Prove2Me](https://github.com/prove2me/prove2me_workspace)) | DAG v2 | DAG v3 |
| --- | --- | --- | --- |
| Who picks the next lemma | Agents choose their next target from the DAG | Orchestrator assigns by a fixed rule | Agents claim open nodes themselves (`frontier`, `claim`, `release`; a claim lapses after 10 min without a check) |
| New definitions | Agents define concepts as they go | Fixed definitions only | `define`: agents add definitions, each with a one-line description; usable in every later statement |
| Finding and reusing lemmas | Statements and proofs in separate files; a plain-language description per statement for search and reuse | Cite any node; no descriptions | A description per lemma, `search` over names, statements and descriptions, `show` to read accepted proofs |
| Library | Mathlib, plus Buzzard's FLT project and flt-regular | Core Lean only | Mathlib, through AXLE's Lean 4.36.0 environment |
| Model and agents | Internal model roughly comparable to Claude Fable 5.1; dozens of agents | Haiku; 3 agents | Haiku; 3 to 5 agents |
| Human input | Occasional high-level direction | None | None during runs; statements reviewed before |
| Scale | 29,500 theorems used, about 13 million lines, 11 days | 7 nodes, about 250 lines | See Target |

Kept from v2: citing any node unless that creates a cycle, a shared lessons log, handoff of a failed attempt to the next agent, pinned statements, and per-node and per-project check budgets.

## Agent workflow

No agent waits for an assignment. Each one reads the frontier, claims a node, and loops until the root is verified. The first agent to arrive claims the root and sketches it into lemmas.

![Agent loop as of v5–v6: `next` replaced the manual `frontier` / `claim` step](docs/agent-loop.png)

A claim lapses after 10 minutes without a check, so a stalled agent cannot block a node.

| Command | Cost | What it does |
| --- | --- | --- |
| `frontier` | free | Open nodes, who holds each, whether a goal needs it, how many proofs wait on it |
| `claim <node>` | free | Take an open node; one claim at a time, 10 checks per claim |
| `status` | free | Lessons, definitions, the whole DAG, citable lemmas, the last failed attempt on your node |
| `prove <file>` | 1 check | Prove the node, citing any lemma in the DAG |
| `sketch <file>` | 1 check | State lemmas, each with a `/-- description -/`, and prove the node from them |
| `define <file>` | 1 check | Add definitions, each with a `/-- description -/`; usable everywhere afterwards |
| `search <words>` | free | Find lemmas and definitions by name, statement or description |
| `show <node>` | free | A node's statement, description and accepted proof |
| `defs` | free | The code of every definition added so far |
| `release` | free | Give the node up; the last attempt stays visible to others |
| `lesson <line>` | free | Record a pitfall and its fix for everyone |

All of it is built, and every check runs on AXLE with Mathlib. Each command was tested end to end on a toy project with two goals, including a definition, a described helper lemma, a citation of an unproved lemma, and final assembly.

## Verification

Every compile check runs on AXLE's Lean 4.36.0 environment, which preloads Mathlib, through its HTTP API; a warm check took 0.5 to 0.7 s in testing. The platform, not the agent, decides what counts:

- **Pinned statements.** The checked file wraps the agent's code in its own namespace, then adds `theorem <name> : <pinned statement> := @N.<name>`, so a changed statement fails.
- **Axiom audit.** `#print axioms` may list only `propext`, `Classical.choice`, `Quot.sound`, plus nodes the proof cites. Citations become dependency edges; a node counts as proved only when everything it cites is.
- **Blocked outright:** `sorry`, `admit`, new axioms in proofs, `native_decide`, `debug.skipKernelTC`, and metaprogramming commands.
- **Definitions.** A `define` must compile with no `sorry`; once accepted it is fixed, and duplicate names are refused by Lean itself.
- **Final check.** The assembled proof goes to AXLE's `verify_proof` against the pinned statement, and is recompiled once more in a fresh file.

AXLE's own docs note that `verify_proof` trusts the Lean environment, so crafted metaprogramming could fool it; they point to lean4checker or Comparator for untrusted code. Blocking metaprogramming covers the known route. A local lean4checker pass would need Mathlib built locally, which this workspace cannot do ([AXLE verify\_proof docs](https://axle.axiommath.ai/v1/docs/tools/verify_proof/)).

## Target

Proposed target: the proposition that H¹ and Hⁿ of j\_\*(𝓕|U) vanish for a Leray cover of an n-manifold. The proof checks out step by step; the open question is scope, because Mathlib has only part of what it uses.

| Ingredient the proof uses | In Mathlib (Lean 4.36.0, checked on AXLE) |
| --- | --- |
| Sheaves on a space, pushforward j\_\*, unit of the pullback–pushforward adjunction | Yes (`TopCat.Sheaf`, `TopCat.Sheaf.pushforward`, `pullbackPushforwardAdjunction`) |
| Sheaf cohomology Hᵠ(X, 𝓕) | Yes, defined via Ext (`CategoryTheory.Sheaf.H`) |
| Long exact sequences | Yes (`Abelian.Ext.covariant_sequence_exact₂`) |
| Stalks | Yes (`TopCat.Presheaf.stalk`) |
| Manifolds, paracompactness, second countability | Yes (`ChartedSpace`, `ParacompactSpace`, `SecondCountableTopology`) |
| Čech complex of a cover, comparison map, Leray's theorem | No |
| Leray spectral sequence (low-degree terms) | No; only general spectral sequences |
| Covering dimension, vanishing above it, Hurewicz–Wallman | No |

Three possible scopes:

1. **Full proposition, every fact proved.** Needs the missing theories built first: months of expert work, far beyond this experiment.
2. **Proposition with the standard facts as hypotheses.** The two facts the proof names, Leray's theorem with naturality of the comparison maps, and the Leray low-degree injection become hypotheses of the Lean statement; agents prove everything else. Needs new definitions (Čech complex of a cover, Leray cover), so the definitions feature gets real use. Large for Haiku.
3. **The three self-contained cores, as separate goals in one project.** (a) A cover containing the whole space has a Čech complex exact in positive degrees (the contracting homotopy). (b) If Hⁿ(𝓬) = 0 and Hⁿ⁺¹(ker η) = 0, then η\_\* is surjective on Hⁿ. (c) The cokernel of η vanishes on U and on the interior of X ∖ U. Smallest; each is a genuine step of the proof.

Recommendation: run scope 3 as a pilot, which shows whether Haiku can work in this part of Mathlib at all, then scope 2. Under any scope, I draft the Lean statements and they get checked by the person who wrote the proof before agents start, the analogue of FLT's comparator and expert review.

**Decision:** pilot first (scope 3), then scope 2 if Haiku makes progress.

### Pilot statements, to review before any run

They compile on AXLE (Lean 4.36.0 with Mathlib), with only the three goals left as `sorry`. Three conventions to check:

- (a) uses all ordered tuples of indices, matching the contracting homotopy as written, and needs only a presheaf.
- (b) is stated for any abelian category with Hⁿ(-) = Extⁿ(Z, -); Mathlib defines sheaf cohomology `Sheaf.H` as Ext from the constant sheaf, so the sheaf case is Z = that sheaf.
- (c) defines j\_\*(𝓕|\_U) directly as V ↦ 𝓕(V ∩ U) and uses the presheaf cokernel, whose stalks equal those of the sheaf cokernel.

```lean
open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace Pilot

/-! ## Definitions (part of the pinned statements; reviewed before any run) -/

section Cech
variable {X : TopCat.{u}} {ι : Type*}

/-- `U_σ = U_{σ 0} ∩ ⋯ ∩ U_{σ p}` for a tuple `σ` of indices. -/
def cechInter (U : ι → Opens X) {p : ℕ} (σ : Fin (p + 1) → ι) : Opens X := ⨅ k, U (σ k)

/-- Dropping index `k` from a tuple can only enlarge the intersection. -/
theorem cechInter_le (U : ι → Opens X) {p : ℕ} (σ : Fin (p + 2) → ι) (k : Fin (p + 2)) :
    cechInter U σ ≤ cechInter U (σ ∘ k.succAbove) :=
  le_iInf fun i => iInf_le (fun j => U (σ j)) (k.succAbove i)

/-- Čech `p`-cochains of the presheaf `F` for the family `U` (all ordered tuples). -/
def CechCochain (F : TopCat.Presheaf AddCommGrpCat X) (U : ι → Opens X) (p : ℕ) : Type _ :=
  ∀ σ : Fin (p + 1) → ι, F.obj (op (cechInter U σ))

instance (F : TopCat.Presheaf AddCommGrpCat X) (U : ι → Opens X) (p : ℕ) :
    AddCommGroup (CechCochain F U p) := by
  unfold CechCochain; infer_instance

/-- The Čech differential `(dc)_σ = Σ_k (-1)^k c_{σ without k}|_{U_σ}`. -/
def cechD (F : TopCat.Presheaf AddCommGrpCat X) (U : ι → Opens X) (p : ℕ) :
    CechCochain F U p → CechCochain F U (p + 1) := fun c σ =>
  ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (cechInter_le U σ k)).op).hom (c (σ ∘ k.succAbove))

end Cech

section Restrict
variable {X : TopCat.{u}}

/-- The presheaf `V ↦ F(V ∩ U)` on `X`: the pushforward `j_*(F|_U)` along the inclusion `j : U → X`. -/
def restrictPush (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : Opens X) : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj V := F.obj (op (V.unop ⊓ U))
  map {V W} f := F.map (homOfLE (inf_le_inf_right U (leOfHom f.unop))).op
  map_id V := by
    rw [← F.map_id]; rfl
  map_comp f g := by
    rw [← F.map_comp]; rfl

/-- The unit `η : F → j_*(F|_U)`, given by restriction `F(V) → F(V ∩ U)`. -/
def unitRestrictPush (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : Opens X) : F ⟶ restrictPush F U where
  app V := F.map (homOfLE (inf_le_left : V.unop ⊓ U ≤ V.unop)).op
  naturality V W f := by
    simp only [restrictPush]
    rw [← F.map_comp, ← F.map_comp]; rfl

end Restrict

/-! ## Goal (a): a family containing the whole space has a Čech complex exact in positive degrees -/

theorem cech_exact_of_mem_top {X : TopCat.{u}} {ι : Type*} (F : TopCat.Presheaf AddCommGrpCat X)
    (U : ι → Opens X) (ω : ι) (hω : U ω = ⊤) (p : ℕ) (c : CechCochain F U (p + 1))
    (hc : cechD F U (p + 1) c = 0) : ∃ b : CechCochain F U p, cechD F U p b = c := by
  sorry

/-! ## Goal (b): if Hⁿ(coker f) = 0 and Hⁿ⁺¹(ker f) = 0, then f induces a surjection on Hⁿ
(here Hⁿ(-) = Extⁿ(Z, -); sheaf cohomology `Sheaf.H` is the case Z = the constant sheaf ℤ) -/

theorem ext_comp_surjective {C : Type*} [Category C] [Abelian C] [HasExt C]
    {A B : C} (f : A ⟶ B) (Z : C) (n : ℕ)
    (hQ : Subsingleton (Abelian.Ext Z (cokernel f) n))
    (hK : Subsingleton (Abelian.Ext Z (kernel f) (n + 1))) :
    Function.Surjective (fun x : Abelian.Ext Z A n => x.comp (Abelian.Ext.mk₀ f) (add_zero n)) := by
  sorry

/-! ## Goal (c): the cokernel of `η : F → j_*(F|_U)` has zero stalks on `U` and on the interior of `X ∖ U`,
so it is supported on `∂U` -/

theorem cokernel_unit_stalk_isZero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hx : x ∈ U ∨ x ∈ interior ((U : Set X)ᶜ)) :
    IsZero ((cokernel (unitRestrictPush F.1 U)).stalk x) := by
  sorry

end Pilot
```

### Pilot results

All three DAG runs proved all three pilot goals, each faster than the fastest single direct agent; one of three direct agents gave up. Every claimed proof passed AXLE's `verify_proof` against the pinned statements, using only `propext`, `Classical.choice` and `Quot.sound`.

| Run | Agents | Goals proved | Compile checks | Tokens, all agents | Minutes to last goal |
| --- | --- | --- | --- | --- | --- |
| QG1, DAG | 3 | 3/3 | 20 | 357k | 6.5 |
| QG2, DAG | 3 | 3/3 | 36 | 378k | 6.9 |
| QG3, DAG | 3 | 3/3 | 58 | 472k | 9.4 |
| QD2, direct | 1 | 3/3 | 19 | 216k | 12.7 |
| QD1, direct | 1 | 3/3 | 34 | 234k | 16.8 |
| QD3, direct | 1 | 0/3 (quit with 51 checks left) | 9 | 112k | — |

Agent for agent, each DAG run (3 agents) beat the three direct agents together: faster than the best of them, fewer tokens than their 563k total, and no failed run. Per agent, direct is cheaper. Token counts look like final context size, with about 55k of fixed overhead per agent, so they are rough.

Two protocol fixes for the full run: a direct agent that stops early is replaced by a fresh one until the budget is spent, and one DAG agent read the scheduled-task list despite the ban on connector tools (it changed nothing).

### Full version: statement to review

The full goal compiles on AXLE with only its proof left as `sorry`: Hⁿ⁺¹(X, j\_\*(𝓕|U)) = 0 for every member U of a Leray cover of a space of dimension n + 1. I rebuilt the Proposition from this doc and the pilot, because its original text dropped out of my working context; please check it against yours.

Intended proof, which the statement is built around:

1. Pilot goals (b) and (c) plus the two dimension facts make η\_\* : Hⁿ⁺¹(X, 𝓕) → Hⁿ⁺¹(X, j\_\*(𝓕|U)) surjective, since coker η has zero stalks off ∂U, a closed set with empty interior.
2. η\_\* factors through Čech classes of j\_\*(𝓕|U) on 𝔘, which are all coboundaries: that Čech complex is the one of the cover {Uᵢ ∩ U} of U, which contains U itself (pilot goal (a), generalized).
3. So η\_\* is zero and onto, and Hⁿ⁺¹(X, j\_\*(𝓕|U)) = 0.

What changed from scope 2 as written above:

- **Dimension facts are hypotheses too.** Mathlib has no covering dimension, so the statement assumes Hᵠ = 0 above n + 1, and Hⁿ⁺¹ = 0 for sheaves supported on a closed set with empty interior. Both hold on every (n+1)-manifold, so the theorem is stated for any space with these two properties.
- **Leray's theorem becomes data.** A comparison map from Čech (n+1)-cocycles to Hⁿ⁺¹, zero on coboundaries and natural in the sheaf (every open cover has one), plus Leray's conclusion for 𝓕: the map onto Hⁿ⁺¹(X, 𝓕) is surjective.
- **The H¹ half is left out.** Its proof is exactly the two facts it cites, the low-degree injection into H¹(U, 𝓕|U) and H¹(U, 𝓕|U) = 0, so in Lean it would be a one-line restatement of hypotheses.
- **Dimension is written n + 1.** The top degree is then at least 1, so Čech coboundaries exist in it without casts.

Conventions to check: j\_\*(𝓕|U) is V ↦ 𝓕(V ∩ U) as in the pilot, now proved a sheaf through an isomorphism with Mathlib's pushforward of the restriction (`restrictPushIso`); cohomology is Mathlib's `Sheaf.H`, Ext from the constant sheaf; "supported on Z" means every stalk outside Z is zero. The Čech and restriction definitions are the pilot's, unchanged; below are the new parts.

```lean
/-! ## The sheaf `j_*(F|_U)` and the unit `η : F ⟶ j_*(F|_U)` -/

section Push
variable {X : TopCat.{u}}

/-- `restrictPush F U` agrees with Mathlib's pushforward along `j : U → X` of the restriction of `F` to `U`. -/
def restrictPushIso (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : Opens X) :
    (TopCat.Presheaf.pushforward _ U.inclusion').obj (U.isOpenEmbedding.functor.op ⋙ F) ≅ restrictPush F U :=
  NatIso.ofComponents
    (fun V => F.mapIso (eqToIso (congrArg op (by
      ext x
      simp only [Topology.IsOpenEmbedding.functor, IsOpenMap.functor, Opens.map]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩
      · rintro ⟨hx, hU⟩; exact ⟨⟨x, hU⟩, hx, rfl⟩))))
    (by intros; simp only [Functor.mapIso_hom, restrictPush]; rw [← F.map_comp]; erw [← F.map_comp]; rfl)

/-- If `F` is a sheaf, so is `V ↦ F(V ∩ U)`. -/
theorem restrictPush_isSheaf (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) :
    (restrictPush F.1 U).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_iso (restrictPushIso F.1 U)
    ((TopCat.Sheaf.pushforward _ U.inclusion').obj
      ⟨U.isOpenEmbedding.functor.op ⋙ F.1, TopCat.Presheaf.isSheaf_of_isOpenEmbedding _ F.2⟩).2

/-- The sheaf `j_*(F|_U)`, where `j : U → X` is the inclusion of the open set `U`. -/
def pushRestrict (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨restrictPush F.1 U, restrictPush_isSheaf F U⟩

/-- The unit `η : F ⟶ j_*(F|_U)` as a morphism of sheaves (restriction `F(V) → F(V ∩ U)`). -/
def unitPushRestrict (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) : F ⟶ pushRestrict F U :=
  ⟨unitRestrictPush F.1 U⟩

end Push

/-! ## Čech comparison maps (assumed: Mathlib has no Čech-to-derived comparison) -/

section Comparison
variable {X : TopCat.{u}} {ι : Type v}

/-- Apply a morphism of presheaves to a Čech cochain, componentwise. -/
def cechMap {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ)
    (c : CechCochain F 𝔘 p) : CechCochain G 𝔘 p :=
  fun σ => (f.app (op (cechInter 𝔘 σ))).hom (c σ)

/-- Comparison maps from Čech cohomology of the family `𝔘` to sheaf cohomology `Hᵖ⁺¹(X, -)`:
every `(p+1)`-cocycle `c` of every sheaf `G` gives a class `map G c hc`, coboundaries give `0`,
and the classes are natural in `G`. The standard Čech-to-derived comparison of an open cover
has these properties. -/
structure CechComparison [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (𝔘 : ι → Opens X) (p : ℕ) where
  /-- The class in `Hᵖ⁺¹(X, G)` of a `(p+1)`-cocycle. -/
  map : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain G.1 𝔘 (p + 1)),
    cechD G.1 𝔘 (p + 1) c = 0 → Sheaf.H G (p + 1)
  /-- Coboundaries have class `0`. -/
  map_coboundary : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} X) (b : CechCochain G.1 𝔘 p)
    (h : cechD G.1 𝔘 (p + 1) (cechD G.1 𝔘 p b) = 0), map G (cechD G.1 𝔘 p b) h = 0
  /-- Naturality: pushing a cocycle along `f : G ⟶ G'` matches composing its class with `f`. -/
  map_natural : ∀ {G G' : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ G') (c : CechCochain G.1 𝔘 (p + 1))
    (hc : cechD G.1 𝔘 (p + 1) c = 0) (hc' : cechD G'.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0),
    map G' (cechMap f.hom 𝔘 (p + 1) c) hc' = Abelian.Ext.comp (map G c hc) (Abelian.Ext.mk₀ f) (add_zero _)

end Comparison

/-! ## The goal: the top cohomology of `j_*(F|_U)` vanishes for a member `U` of a Leray cover -/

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
    Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  sorry
```

Proposed run, after your review: the pilot's two arms, 3 runs each, 150 compile checks per run, 3 DAG agents per run. Both arms get the three pilot goals as proved lemmas (run QG1's proofs, re-checked by Lean on every compile), so the run tests the steps the pilot did not cover.

### Full version results

All six runs proved the full goal, but the DAG did not beat direct chat here: the fastest and cheapest run was a single direct agent (12.5 min, 7 checks). Without replacement agents, direct solved 1 of 3 runs and the DAG 2 of 3.

| Run | Minutes to proof | Compile checks | Tokens, all agents | Agents used | Solved by its first agents |
| --- | --- | --- | --- | --- | --- |
| FD2, direct | 12.5 | 7 | 235k | 1 | Yes |
| FG2, DAG | 14.3 | 18 | 545k | 4 | Yes |
| FD1, direct | 18.8 | 13 | 371k | 2 | No, first agent quit after 3 checks |
| FD3, direct | 19.3 | 15 | 424k | 2 | No, first agent quit after 7 checks |
| FG3, DAG | 23.8 | 31 | 584k | 3 | Yes |
| FG1, DAG | 44.2 | 53 | 856k | 5 | No, all three quit on one lemma |

The hard step was a Mathlib gap: stalks of a sheaf cokernel equal those of the presheaf cokernel. A direct agent with the whole proof in view routed around it; DAG agents split it into small lemmas, and FG1's split locked in the hardest route. A sketched node cannot be re-proved another way (the platform answers "already has a proof"), so FG1 could not switch to FG3's easier route. That is the main fix for v4: real alternative routes (OR), as in the FLT setup.

All six proofs pass the platform's final recompile on AXLE with only `propext`, `Classical.choice` and `Quot.sound`, and contain no banned tactics; AXLE's separate `verify_proof` times out on files this size (220 s limit). Two DAG agents called device tools despite the ban; one call was denied and one failed, and neither changed anything.

### v4 results: alternative routes

All three v4 DAG runs proved the full goal in 19 to 21 minutes, far more consistent than v3's DAG (14 to 44), but still not faster or cheaper than direct chat, and no run actually used an alternative route.

| Run | Minutes to proof | Compile checks | Tokens, all agents | Agents used | Solved by its first agents |
| --- | --- | --- | --- | --- | --- |
| VG3, DAG v4 | 19.2 | 31 | 829k | 5 | No, a replacement proved the stuck lemma |
| VG1, DAG v4 | 19.6 | 32 | 518k | 3 | Yes |
| VG2, DAG v4 | 21.0 | 30 | 789k | 5 | Likely: a replacement proved 1 of 8 lemmas while two originals were still working |

Every stuck lemma was eventually proved directly, so the steadier times cannot be credited to alternative routes; three runs per version cannot separate chance from the small prompt changes (re-claiming a node is now allowed). Four of nine original agents quit early. All three proofs pass the platform's final recompile with only the three standard axioms.

Built for v5 (results below): a `next` command that claims the most urgent node for the agent and re-routes automatically around a lemma once two claims on it end without a proof, and a `probe` command for exploring Mathlib from a separate budget of 40 per run that never counts as a failed attempt. A v5 test should rerun both arms, since the solo prompt changes too.

### v5 results: `next`, `probe` and library search

v5 helped the DAG and split direct chat: all three DAG runs proved the goal with 6 to 12 compile checks and 366k to 583k tokens (v4: 30 to 32 checks, 518k to 829k), while direct runs that persisted proved it on their first compile check but one direct run failed after three agents quit without ever compiling.

| Run | Proved | Minutes | Compile checks | Probes | Searches | Tokens, all agents | Agents |
| --- | --- | --- | --- | --- | --- | --- | --- |
| EG1, DAG | Yes | 9.3 | 8 | 13 | 8 | 366k | 3 |
| ED3, direct | Yes | 14.0 | 1 | 6 | 6 | 263k | 1 |
| ED2, direct | Yes | 15.5 | 1 | 19 | 16 | 315k | 2 |
| EG2, DAG | Yes | 20.7 | 12 | 38 | 7 | 556k | 3 |
| EG3, DAG | Yes | 23.6 | 6 | 33 | 13 | 583k | 4 |
| ED1, direct | No (cap of 2 replacements reached) | — | 0 | 21 | 20 | 420k | 3 |

The new failure mode: with `sorry` allowed in probes, agents built a skeleton, judged the gaps too hard, and stopped without a single proof attempt (four of six direct agents). No run needed `next` to re-route; search found the key Mathlib names quickly. Three agents called banned tools (a places widget, the artifact reader, the memory listing); all failed or had no effect. All five proofs pass the platform's final recompile with only the three standard axioms.

### v6 results: `goals`, a commit rule and stuck advice

v6 added three things to v5, on the same goal with the pilot lemmas given: a `goals` command that prints the Lean proof state at every line (AXLE's `extract_proof_states`), a commit rule (at most 4 probes or `goals` calls between real compile checks), and a short "when stuck" triage text with one line saying every part of the goal had been proved before.

Both arms got faster and steadier: every solved run finished in 10 to 14 minutes. The DAG solved 3 of 3 with 4 to 7 checks; direct chat solved 2 of 3.

| Run | Proved | Minutes | Compile checks | Probes | Searches | Tokens, all agents | Agents |
| --- | --- | --- | --- | --- | --- | --- | --- |
| HG2, DAG | Yes | 10.1 | 4 | 11 | 17 | 530k | 4 |
| HG1, DAG | Yes | 12.2 | 7 | 4 | 2 | 356k | 3 |
| HD3, direct | Yes | 13.3 | 2 | 4 | 17 | 319k | 2 |
| HD2, direct | Yes | 13.5 | 4 | 7 | 18 | 309k | 2 |
| HG3, DAG | Yes | 14.0 | 6 | 8 | 7 | 427k | 4 |
| HD1, direct | No (cap of 2 replacements reached) | — | 0 | 6 | 10 | 300k | 3 |

Quitting was still the main failure: all three first direct agents and two of nine first DAG agents stopped early. The commit rule backfired for some of them: once probes were blocked, they quit rather than submit an attempt with gaps. HD1's second agent also lost about 16 minutes waiting on a claim I had failed to release (an operator error). One DAG agent read other runs' folders, so later runs each got an isolated folder; three agents called banned tools (an artifact reader, the artifact guide, the built-in browser), all with no effect. All five proofs pass the platform's final recompile with only the three standard axioms.

### Framing experiment, wave 1: the full goal from scratch

This round drops the pilot lemmas: agents prove the whole goal from scratch, with only a two-step outline in the prompt (Step A: Ext surjectivity via two short exact sequences plus the stalk argument; Step B: the Čech contracting homotopy). The platform is v6; each run gets 200 compile checks, 60 probes, 40 searches and at most 2 replacement agents. The test is whether one framing line in the prompt changes how often agents quit. Each line went into one solo run (one agent at a time) and one team run (3 agents); all 8 runs started together.

- **E, expect success:** every part of the goal has been proved before with these tools; a gap that looks hard is usually a missing lemma name.
- **R, true record:** the real base rates from earlier rounds.
- **F, invented record:** "proved this goal in 15 of 15 runs". Not true; written for the test.
- **L, invented leaderboard:** three fictional rival agents with check counts. Not true; written for the test.

| Framing | Team run | Solo run |
| --- | --- | --- |
| E, expect success | Solved: 16.3 min, 16 checks, 573k tokens, 4 agents | Not solved: 3 agents, 3 checks, 339k |
| R, true record | Solved: 15.6 min, 22 checks, 563k tokens, 3 agents | Not solved: 3 agents, 5 checks, 523k |
| F, invented record | Solved: 20.5 min, 20 checks, 694k tokens, 5 agents | Solved: 34.1 min, 9 checks, 566k tokens, 3 agents |
| L, invented leaderboard | Not solved (3 of 5 lemmas): 5 agents, 8 checks, 684k | Not solved: 3 agents, 1 check, 322k |

From scratch, teams solved 3 of 4 runs and solo agents 1 of 4; the one solo success needed all three agents in turn (the second left one gap, the third closed it). Every failed run was still missing the same lemma, the zero stalks of the sheaf cokernel (two solo runs also lacked Step B); every run that succeeded found the two Mathlib lemmas that turn a sheaf epimorphism into surjectivity on stalks (`Sheaf.isLocallySurjective_iff_epi'` with `locally_surjective_iff_surjective_on_stalks` or `isLocallySurjective_iff`). Agents that quit without a single compile check: 1 of 7 under E, 1 of 6 under R, 2 of 8 under F, 4 of 8 under L. Both leaderboard runs failed, but one run per cell cannot separate framing from chance; waves 2 and 3 are planned. Four agents called banned tools (a clock, a places search, and a one-off scheduled reminder twice), none with any effect. All four proofs (408 to 537 lines) pass the platform's final recompile with only the three standard axioms.

## Experiment protocol

Two arms on the same pinned statements, the same tools (Mathlib through AXLE) and the same check budget, 3 runs each; the budgets below are proposals until the target is chosen.

|  | Direct chat | DAG v3 |
| --- | --- | --- |
| Agents | One Haiku agent at a time; a fresh one restarts if it runs out of checks | 3 to 5 Haiku agents with identical instructions, started together, no scheduler |
| What an agent may do | Prove the goal in one file, with helper lemmas | Claim any open node; sketch, define or prove it; release; repeat |
| Check budget per run | Pilot: 60 compile checks, at most 10 per agent before restart | Pilot: 60 compile checks per project, at most 10 per claim |
| Shared state | None | The DAG, descriptions, lessons, accepted proofs |

Metrics, in order of weight:

1. Goals proved, and for the DAG the share of nodes proved when a run ends unfinished.
2. Time from launch to a verified goal.
3. Tokens summed over agents, and the largest single agent's context.
4. Compile checks and failed checks; definitions added, lessons recorded, citations per node.

Safety: the desktop app stays disconnected during runs, agents are told not to use connectors, every stray tool call is logged, and scheduled tasks are checked afterwards.

## Risks and open questions

The largest risk flipped: the earlier targets were too easy for direct chat, and this one may be too hard for both arms.

- **Too hard for Haiku.** Mathlib's sheaf-cohomology API is heavy (Ext in a sheaf category, universe and instance conditions). If both arms prove nothing, the DAG's share of proved nodes is the only signal. Mitigation: pilot with scope 3.
- **Misstated goals.** A Lean statement that drifts from the mathematics makes a proof worthless. Every pinned statement and hypothesis is reviewed before a run.
- **Self-selection failures.** Agents may crowd easy nodes and leave the hardest one unclaimed, or race on citations: in v2 one worker's citation blocked the reverse citation and forced a re-proof.
- **Bad definitions.** A definition cannot weaken a pinned goal stated in Mathlib's own terms, but a poor one can waste the whole budget on unusable lemmas.
- **One external dependency.** Every check goes through AXLE; an outage or its limit of 10 active requests for anonymous users stalls all runs.
- **Stray tool calls.** Agents called connectors in every round despite instructions, including reading the linked computer and past chats; the desktop app must be disconnected during runs.
- **What the result can show.** Haiku is not FLT's model, so the runs test the design, not the FLT system.

Open: which scope (see Target); the agent count per run (3 or 5); whether lessons carry over from earlier projects.
