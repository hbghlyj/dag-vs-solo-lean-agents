# Proof routes found by the agents: the contractible-space target

**Statement** ([`lean/StatementContractible.lean`](../lean/StatementContractible.lean)). For a contractible space X and an abelian group A, H⁰(X; A) ≅ A and Hᵠ(X; A) = 0 for q ≥ 1, where Hⁿ(X; A) is `Sheaf.H` of the constant sheaf. The goal also gives pullback maps on this cohomology for every continuous map, which respect identities and composition and agree on homotopic maps. Without that homotopy invariance the target is out of reach: Mathlib does not have it, and both solo runs on the bare statement quit after one check.

**Runs.** This was a calibration pilot for a second replication target (November 2026; [PAPER.md §6.13](../PAPER.md#613-pilots-on-new-targets-2026)). It used platform v9.2, Haiku at medium effort, no recorded result in the prompt, and no proof outline. Both team runs proved the goal; both solo runs stopped one lemma short. No agent filed a doubt.

| Run | Arm | Proved | Minutes to proof | Compile checks | Nodes |
| --- | --- | --- | --- | --- | --- |
| [P01](../lean/proofs/contractible/P01.lean) | team, 4 workers | yes | 19.6 | 16 | 5 |
| [P02](../lean/proofs/contractible/P02.lean) | team, 4 workers | yes | 13.0 | 21 | 11 |
| M01, M02 | solo | no, one gap left (H⁰ of a point) | stopped at 10.1, 15.3 | 3, 5 | – |

Both assembled proofs compile on AXLE against the pinned statement, and `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

## 1. Reduction to a point (every run, solo runs included)

Let c : X → pt and i : pt → X come from the homotopy equivalence `ContractibleSpace.hequiv_unit` (P01 used `id_nullhomotopic`). Then i ≫ c = 𝟙, and c ≫ i is homotopic to 𝟙. Functoriality and homotopy invariance make `pb n c` and `pb n i` inverse to each other, so Hⁿ(X; A) ≅ Hⁿ(pt; A) for every n. Both teams put this in the first sketch of the goal and split the rest into two facts about the point.

## 2. Hᵠ(pt; A) = 0 for q ≥ 1 (every run, solo runs included)

All four runs that got this far used the same argument. `Sheaf.H` is Ext out of the constant sheaf on ULift ℤ, so it is enough that this sheaf is projective (`Abelian.Ext.subsingleton_of_projective`).
- **Epimorphisms are onto on global sections.** On a point the only covering sieve of the top open is the maximal one, so a locally surjective map is surjective on sections over ⊤ (`Sheaf.isLocallySurjective_iff_epi'`, `Opens.mem_grothendieckTopology`).
- **Projectivity.** Hom out of the constant sheaf is sections over ⊤ (`constantSheafAdj` at the terminal open), and sections over ⊤ preserve epimorphisms. So the constant sheaf is projective, either through `Adjunction.map_projective` (P01, M01) or by lifting the generator by hand (P02's `const_int_projective`, M02).

## 3. H⁰(pt; A) ≅ A (the step that stopped both solo runs)

The degree-0 bookkeeping was the same in both teams: Ext⁰ is Hom (`Abelian.Ext.homEquiv₀`, made additive with `Ext.mk₀_add`), Hom out of the constant sheaf is sections over ⊤ (the `constantSheafAdj` hom-equivalence), and Hom out of ULift ℤ is evaluation at 1. What remains is that the sections over ⊤ of the constant sheaf on a point are A, that is, that sheafification leaves the value at ⊤ alone. The two teams proved this differently.
- **P01: through stalks** (`pt_toSheafify_top_iso`, by P01x). The neighbourhoods of the point have a terminal object (⊤), so the germ map at ⊤ is an isomorphism. The sheafification unit is an isomorphism on stalks (`stalkFunctor_map_unit_toSheafify_isIso`), so it is an isomorphism at ⊤.
- **P02: through an explicit sheaf** (`point_sections_top`, by P02x). Let Q(U) = A / K(U), with K(⊥) = A and K(U) = 0 otherwise. Q is a sheaf on the point (`isSheaf_on_punit_iff_isTerminal`). The quotient map from the constant presheaf is locally bijective, so sheafification turns it into an isomorphism (`GrothendieckTopology.W_of_isLocallyBijective`, `W_iff`). At ⊤ this gives A / 0 ≅ A.
- **Not used:** Mathlib's local-site API, `GrothendieckTopology.IsLocalSite.full_constantSheaf` and `faithful_constantSheaf`, would also do it: the opens of a point form a local site, so the constant-sheaf functor is fully faithful and the unit is an isomorphism. No agent found it.

## 4. How the teams split the goal

| Run | Nodes (by worker) |
| --- | --- |
| P01 | `pt_H_subsingleton` (P01y), `pt_H0_equiv` → `pt_unit_iso` → `pt_toSheafify_top_iso` (sketched by P01y, proved by P01x) |
| P02 | `point_Hq` → `const_int_projective` → `epi_surj_top` (P02z); `point_H0` → `point_sections_top` (P02x) and `point_H0_sections` → `ext_zero_addEquiv`, `hom_ulift_addEquiv` → `hom_const_ulift_addEquiv` (P02w), `ulift_hom_addEquiv` (P02z) |
