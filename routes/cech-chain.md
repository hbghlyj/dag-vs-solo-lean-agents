# Proof routes found by the agents: the Čech-chain target

**Statement** ([`lean/StatementCechChain.lean`](../lean/StatementCechChain.lean)). On a compact space M, let I be a sheaf of abelian groups such that, for every open W, every short exact sequence 0 → I|_W → F → G → 0 of sheaves on W is onto on sections over W. In the pinned form: for every monomorphism i : `restr W I ⟶ F`, F(W) maps onto (cokernel i)(W). Then every alternating Čech cocycle of positive degree, on any open cover of M, is a coboundary on some finite subcover. The statement and the proof are the project author's. Version K4 ([`lean/StatementCechChainK4.lean`](../lean/StatementCechChainK4.lean)) states the same hypothesis with short exact sequences: if (i, q) is short exact, q is onto on sections over W. The proof is Ext-free:
1. The hypothesis gives Ȟ¹ = 0 for every finite family, through the sheafified Čech complex on W.
2. A Mayer–Vietoris induction gives every degree, for finite families.
3. Compactness makes finite subcovers enough.

**Versions** ([PAPER.md §6.13](../PAPER.md#613-pilots-on-new-targets-2026)). The statement did not change from K to K3. K4 restates the hypothesis without a cokernel, at the author's request, and runs Step 1 through the sheaf of Čech 1-cocycles. Otherwise each version fixed what the previous pilot exposed ([`experiments/pilots-2026/`](../experiments/pilots-2026/PILOT_NOTES.md)).

| Version | Preamble | Hints | Platform | Team runs proved | What the runs exposed |
| --- | --- | --- | --- | --- | --- |
| K | the alternating Čech complex, `restr` | [v1](../experiments/pilots-2026/outline_K.txt) | v9.2 | 0/2 | No worker built the Čech sheaves on W (Step 1 was released 8 times). The hints' last-open induction stalled one chase. |
| K2 | + the Čech 0-cochain sheaf (`cech0Sheaf`, proved a sheaf) and the augmentation `cechEps` | [v2](../experiments/pilots-2026/outline_K2.txt) | v9.3 | 0/2 | The checkpoints on Step 1's parts named the same two gaps: ε is a monomorphism, and on sections the kernel of π is the image of ε. Hints v2 also had a flaw: their link cochain needs δ∘δ = 0, yet they said it did not. |
| K3 | + `cechEps_mono` and `cechEps_ker`, both proved | [v3](../experiments/pilots-2026/outline_K3.txt) | v9.3 | **2/2** | One agent found a false lemma and re-routed; its correct doubt stayed private. |
| K4 | hypothesis in short-exact-sequence form; the sheafified Čech complex 𝒞^p(U) = C^p(U ⊓ V) and 𝒵¹ = ker(𝒞¹ → 𝒞²), both proved sheaves, ε and δ⁰ on W, and three general sheaf facts (injective ⇒ mono, exact on sections ⇒ exact, locally onto ⇒ epi); no Čech-specific fact proved | [v4](../experiments/pilots-2026/outline_K4.txt) | v9.3 | **2/2** | The agents proved all of Step 1 themselves. One sketch dropped W ≤ ⨆ V; two correct doubts stayed private, and one agent disproved the false lemma in Lean. |

**K3 runs.** Haiku at medium effort, 4 workers each, no recorded result in the prompt.

| Run | Proved | Minutes to proof | Compile checks | Nodes | Lines |
| --- | --- | --- | --- | --- | --- |
| [V01](../lean/proofs/cech-chain/V01.lean) | yes | 33.5 | 16 | 10 | 1085 |
| [V02](../lean/proofs/cech-chain/V02.lean) | yes | 38.9 | 27 | 21 (plus one false lemma, abandoned) | 1541 |

**K4 runs.** The same setup as K3. X03 and X04 differ only in the stop rule, which framing R replaces (only a verified goal counts; [PAPER.md §6.14](../PAPER.md#614-a-resolution-only-framing-and-web-access-2026-12)). Minutes count from each run's first agent action.

| Run | Proved | Minutes to proof | Step 1 verified at (min) | Compile checks | Nodes | Lines |
| --- | --- | --- | --- | --- | --- | --- |
| [T01](../lean/proofs/cech-chain/T01.lean) | yes | 34.3 | 20.6 | 22 | 12 (plus one disproved and two abandoned false lemmas) | 1517 |
| [T02](../lean/proofs/cech-chain/T02.lean) | yes | 32.2 | 26.5 | 31 | 19 | 1552 |
| [X03](../lean/proofs/cech-chain/X03.lean) (framing R) | yes | 17.7 | 16.3 | 24 | 18 | 1331 |
| [X04](../lean/proofs/cech-chain/X04.lean) (framing R) | yes | 28.5 | 18.8 | 23 | 17 | 1310 |

Both K4 proofs also compile on AXLE with only the standard axioms. The K4 preamble is 370 lines (K3's: 158), which accounts for most of the difference in total length. Tokens per agent are in [`results/pilots_2026_k4_usage.csv`](../results/pilots_2026_k4_usage.csv).

Both assembled proofs compile on AXLE against the pinned statement, and `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

## The route

**Step 1 (Ȟ¹ = 0 for a finite family V, on W = ⨆ V).**
- **Setup.** Let ε = `cechEps W I V` and π its cokernel map. Extend a 1-cocycle z to all ordered pairs, with z_{αα} = 0 and z_{βα} = −z_{αβ} (V01's `cech_H1_z`, V02's `h1_zdata`).
- **Gluing.** The local 0-cochains y^α, with y^α_γ = z_{αγ}, differ by ε of a section on overlaps. So their images under π glue to a section σ of the cokernel over W (`TopCat.Sheaf.existsUnique_gluing'` with V := ⊤).
- **Lift.** The hypothesis gives y with π(y) = σ. Then `cechEps_ker` gives y − y^α = ε(t_α), and comparing components gives z = δ(y_k).
- **V01** (by V01y, `cech_H1_main`) did all of this in one lemma, using `let` for the local sections so that later steps can unfold them.
- **V02** split Step 1 into an overlap lemma and an assembly lemma (V02z). Its first overlap lemma was false (see below).

**Step 2 (the induction).** As in the [Čech-induction target](cech-induction.md), the step drops the first open. It splits the family into a tail family U ∘ `Fin.succ` and a link family U 0 ⊓ U (i + 1). The link cochain is g(τ) = c(0, succ ∘ τ) − b′(τ) restricted, which is a cocycle without δ∘δ = 0. The cone cochain is −h on tuples that start at 0.
- **V01:** `cech_glue` by V01z, with twelve helper lemmas in the proof file.
- **V02:** the step split into ten pieces (V02x's sketches; `link_cocycle` and `glue_exists` by V02z, `glue_identity` by V02y).

**Step 3 (compactness).** A finite subcover comes from `isCompact_univ.elim_finite_subcover`, enumerated by `Finset.orderEmbOfFin`, with `Finset.range_orderEmbOfFin` for the cover. Restriction along the subcover commutes with `altD` by `rfl`.

## Step 1 through the cocycle sheaf (K4)

Both K4 teams proved the short exact sequence 0 → I|_W → 𝒞⁰ → 𝒵¹ → 0 and then applied the hypothesis, as hints v4 describe. The agents wrote 467 (T01) and 524 (T02) lines for Step 1, against 446 and 460 in K3, where two of its facts were given.
- **ε ≫ δ⁰ = 0:** T01z (`cechEps_delta_zero`) and T02w (`altD_aug_zero`, `cechEps_comp_cechDelta_zero`), in 11 to 19 lines.
- **ε injective (E1):** T01x (`cechEps_mono_top`) and T02y (`cechEps_inj`), in 20 and 23 lines.
- **Exact on sections (E2):** T01w (`cechSeq_exact_top`) and T02x (`cechEps_exact_on_sections`), in 157 and 142 lines: glue the components of a 0-cocycle with `existsUnique_gluing'`.
- **δ⁰ locally onto (E3):** T01z (`cechDelta_epi_top`) and T02x, from T02y's draft (`cech_locally_onto`), in 231 and 269 lines. This was the largest piece in both runs: extend z to all ordered pairs, then compare components on U ⊓ V a.
- **The last step:** carrying Ȟ¹ = 0 from the family W ⊓ V back to V, by T01z (`cech_top_section`) and T02y (`cech_surj_to_coboundary`), in 23 lines each.

Step 2 closed last in both runs, as in K3. T01y proved it in one node, making `AltCochain` locally reducible (with `allowUnsafeReducibility`). T02 split it into six pieces (T02z's sketch); `cechA2_glue`, by T02y, was released four times before it was proved.

## The false lemmas in T01

T01x's sketch of Step 1 stated `cechEps_mono`, `cechSeq_exact` and `cechDelta_epi` for every open W. Without W ≤ ⨆ V they are false: with the empty family, 𝒞⁰ = 0 and ε is not a monomorphism.
- **The doubts.** T01x and T01z each filed a correct doubt. The v9.2 detector kept both private, so their teammates never saw them.
- **The re-route.** T01x re-sketched Step 1 with versions for W := ⨆ V (`cechEps_mono_top`, `cechSeq_exact_top`, `cechDelta_epi_top`), and the team proved those.
- **The disproof.** T01z disproved `cechEps_mono` in Lean, with a point, a skyscraper sheaf with stalk `ULift ℤ` and the empty family. This was the second accepted disproof in all runs, and the first by a worker: the other was by the lead in K02 (PAPER §6.12), with the same kind of counterexample.
- **The sketch-time note** did not fire on these lemmas.

## The false lemma in V02

V02z's sketch of Step 1 introduced `h1_sections`. Its overlap hypothesis only asked V α ⊓ V γ ≤ (image of Vs α) ⊓ V γ. With W = M and Vs α = ⊤, this would force every section over V α ⊓ V γ to extend to V γ, which fails for sheaves in general: restriction maps need not be onto.
- **The doubt.** V02y noticed this and filed it as a lesson. The v9.2 doubt detector correctly classed it as a doubt and kept it private, so V02's other workers never saw it. This is the first correct doubt in the 2026 pilots.
- **The re-route.** V02y re-sketched the parent lemma with a corrected statement that adds `hVs : W.isOpenEmbedding.functor.obj (Vs α) = V α`, and V02z proved it.
- **The sketch-time note** had fired privately to V02z on `h1_sections`, which states none of its parent's hypotheses. But the missing condition was a different one.
