# Proof routes found by the agents: the flasque target

**Statement** ([`lean/StatementFlasque.lean`](../lean/StatementFlasque.lean)). On a compact space M, every flasque sheaf of abelian groups is acyclic: `Sheaf.H F q` is zero for q ≥ 1. Compactness is not needed, and the one proof does not use it.

**Runs.** This was a calibration pilot for a replication target (November 2026; [PAPER.md §6.13](../PAPER.md#613-pilots-on-new-targets-2026)). It used platform v9.2, Haiku at medium effort, no recorded result in the prompt, and no proof outline. One of two team runs proved the goal; both solo runs quit after one or two checks. No agent filed a doubt.

| Run | Arm | Proved | Minutes to proof | Compile checks | Nodes |
| --- | --- | --- | --- | --- | --- |
| [Q02](../lean/proofs/flasque/Q02.lean) | team, 4 workers | yes | 20.4 | 27 | 22 |
| Q01 | team, 4 workers | no; all four workers stopped after 4 checks in total | stopped at 8.9 | 4 | 5 |
| G01, G02 | solo | no | stopped at 0.8, 1.2 | 1, 2 | – |

The assembled Q02 proof compiles on AXLE against the pinned statement (697 lines), and `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

## The route (Q02)

The first sketch (by Q02w) is the textbook dimension shift (Hartshorne III.2.5). Embed F in an injective sheaf I, with cokernel Q. Then Q is flasque, H¹(F) is the cokernel of I(M) → Q(M), which is zero, and Hᵠ⁺¹(F) ≅ Hᵠ(Q) by induction on q. The six lemmas of that sketch:
- **Embedding** (`flasque_injective_embedding`, Q02y): `EnoughInjectives.presentation`, the cokernel, and `ShortExact.mk'`.
- **Dimension shift** (`ext_shift_of_injective`, Q02z): `Abelian.Ext.covariant_sequence_exact₁` with Ext into an injective sheaf vanishing.
- **Degree 1** (`ext_one_of_surj`, Q02y): via `ShortComplex.ShortExact.comp_extClass`, a class in H¹(F) comes from a map ℤ → Q. That map lifts once global sections of I map onto those of Q. The Hom-out-of-the-constant-sheaf step (`const_hom_lift`) goes through `constantSheafΓAdj` and `Sheaf.isLimitCone`.
- **Injective sheaves are flasque** (`injective_sheaf_flasque`, Q02x). Mathlib has neither this nor extension by zero. For opens V ≤ U, Q02x built a substitute: the sheafification (`presheafToSheaf`) of the presheaf of finitely supported ℤ-combinations of the inclusions W ≤ V (`Finsupp`). Maps out of it are sections over V. The map induced by V ≤ U is a monomorphism (`Finsupp.mapDomain_injective`, sheafification preserves monomorphisms). `Injective.factors` then extends any section over V to U.
- **Surjectivity on sections** (`flasque_sections_surj`, sketched by Q02y, mostly proved by Q02x). This is the Zorn argument on partial lifts (`exists_maximal_of_chains_bounded`): chains glue by the sheaf property (`TopCat.Sheaf.existsUnique_gluing'`). At a maximal lift, a local lift elsewhere (`Sheaf.isLocallySurjective_iff_epi'`) differs from it on the overlap by a section of F (`ker_sections`, through `KernelFork` and evaluation), which flasqueness of F extends.
- **The cokernel is flasque** (`flasque_quotient_flasque`, Q02x): surjectivity on sections over every open W (`sections_surj_open`, the same Zorn argument on W), then a section of Q over V lifts to I(V), extends to I(U) because I is flasque, and maps back down.

**Not used:** Mathlib already has the last two steps as `TopCat.Sheaf.IsFlasque.epi_of_shortExact` and `of_shortExact_of_isFlasque₁₂`. No agent in either run or in the solo runs found them. Q02 proved them again, at the cost of 11 nodes. One Q02 lesson told teammates the opposite, that Mathlib had no quotient lemma.

## How Q01 failed

Q01 also sketched the dimension shift (Q01w), then split the embedding into `injective_isFlasque` and `epi_target_isFlasque` (Q01z). The second says an epimorphic image of a flasque sheaf is flasque. That is false: it drops the hypothesis that the kernel is flasque. No one doubted it, the v9.2 sketch-time note did not fire, and all four workers stopped before anyone worked on it. Two of them never made a check.
