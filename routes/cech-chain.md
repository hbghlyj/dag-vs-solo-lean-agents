# Proof routes found by the agents: the Čech-chain target

**Statement** ([`lean/StatementCechChain.lean`](../lean/StatementCechChain.lean)). On a compact space M, let I be a sheaf of abelian groups such that, for every open W, every short exact sequence 0 → I|_W → F → G → 0 of sheaves on W is onto on sections over W. In the pinned form: for every monomorphism i : `restr W I ⟶ F`, F(W) maps onto (cokernel i)(W). Then every alternating Čech cocycle of positive degree, on any open cover of M, is a coboundary on some finite subcover. The statement and the proof are the project author's. The proof is Ext-free:
1. The hypothesis gives Ȟ¹ = 0 for every finite family, through the sheafified Čech complex on W.
2. A Mayer–Vietoris induction gives every degree, for finite families.
3. Compactness makes finite subcovers enough.

**Versions** ([PAPER.md §6.13](../PAPER.md#613-pilots-on-new-targets-2026)). The statement never changed. Each version fixed what the previous pilot exposed ([`experiments/pilots-2026/`](../experiments/pilots-2026/PILOT_NOTES.md)).

| Version | Preamble | Hints | Platform | Team runs proved | What the runs exposed |
| --- | --- | --- | --- | --- | --- |
| K | the alternating Čech complex, `restr` | [v1](../experiments/pilots-2026/outline_K.txt) | v9.2 | 0/2 | No worker built the Čech sheaves on W (Step 1 was released 8 times). The hints' last-open induction stalled one chase. |
| K2 | + the Čech 0-cochain sheaf (`cech0Sheaf`, proved a sheaf) and the augmentation `cechEps` | [v2](../experiments/pilots-2026/outline_K2.txt) | v9.3 | 0/2 | The checkpoints on Step 1's parts named the same two gaps: ε is a monomorphism, and on sections the kernel of π is the image of ε. Hints v2 also had a flaw: their link cochain needs δ∘δ = 0, yet they said it did not. |
| K3 | + `cechEps_mono` and `cechEps_ker`, both proved | [v3](../experiments/pilots-2026/outline_K3.txt) | v9.3 | **2/2** | One agent found a false lemma and re-routed; its correct doubt stayed private. |

**K3 runs.** Haiku at medium effort, 4 workers each, no recorded result in the prompt.

| Run | Proved | Minutes to proof | Compile checks | Nodes | Lines |
| --- | --- | --- | --- | --- | --- |
| [V01](../lean/proofs/cech-chain/V01.lean) | yes | 34.0 | 16 | 10 | 1085 |
| [V02](../lean/proofs/cech-chain/V02.lean) | yes | 39.4 | 27 | 21 (plus one false lemma, abandoned) | 1541 |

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

## The false lemma in V02

V02z's sketch of Step 1 introduced `h1_sections`. Its overlap hypothesis only asked V α ⊓ V γ ≤ (image of Vs α) ⊓ V γ. With W = M and Vs α = ⊤, this would force every section over V α ⊓ V γ to extend to V γ, which fails for sheaves in general: restriction maps need not be onto.
- **The doubt.** V02y noticed this and filed it as a lesson. The v9.2 doubt detector correctly classed it as a doubt and kept it private, so V02's other workers never saw it. This is the first correct doubt in the 2026 pilots.
- **The re-route.** V02y re-sketched the parent lemma with a corrected statement that adds `hVs : W.isOpenEmbedding.functor.obj (Vs α) = V α`, and V02z proved it.
- **The sketch-time note** had fired privately to V02z on `h1_sections`, which states none of its parent's hypotheses. But the missing condition was a different one.
