# Proof routes found by the agents

Every verified proof follows the same three-step outline ([PAPER.md](PAPER.md), §2.1):
- Step A: η\_\* is onto on Hⁿ⁺¹.
- Step B: η\_\* is zero on Hⁿ⁺¹.
- Conclude.

Within that outline, the agents found genuinely different ways to do the hard steps. This file collects them. Every attribution below was checked against the proof files in [`lean/proofs/`](lean/proofs).

Proof names:
- **From scratch** (framing experiment, no lemmas given): ES2, ET1, ET2, FS1, FT1, FT2, LT2, RS2, RT1, RT2, in [`from-scratch/`](lean/proofs/from-scratch).
- **v3–v6** (the three pilot lemmas given): FD1–FG3 and HD2–HG3, in [`v3/`](lean/proofs/v3) and [`v6/`](lean/proofs/v6).
- **Pilot** (the three core lemmas as separate goals): QG1, in [`pilot/QG1.lean`](lean/proofs/pilot/QG1.lean).

## 1. Zero stalks of the cokernel (the step that decided the runs)

**Statement.** For every x outside ∂U, the stalk at x of coker(η : 𝓕 → j\_\*(𝓕|U)) is zero. The full theorem needs the cokernel taken **in sheaves**, because its dimension hypothesis is about sheaves.

**Local facts shared by every route:**

- **(L1) At x ∈ U, η is onto on stalks.** A germ of j\_\*(𝓕|U) at x comes from a section of 𝓕 over V ∩ U. On W = V ∩ U the map η is an isomorphism, so the germ comes from 𝓕. The Lean names are `exists_germ_eq`, `germ_res_apply` and `stalkFunctor_map_germ_apply`.
- **(L2) Off the closure of U, j\_\*(𝓕|U) has zero stalks.** For V disjoint from U, j\_\*(𝓕|U)(V) = 𝓕(∅) = 0. Agents found three Mathlib facts for 𝓕(∅) = 0:
  - `TopCat.Sheaf.isTerminalOfEqEmpty`: ES2, ET2, FS1, FT1, FT2, LT2, RS2, RT2.
  - `Sheaf.isTerminalOfEmpty`: RT1, FD1, FD3, FG1, FG3, and the pilot.
  - `Sheaf.isTerminalOfBotCover`: ET1.
- **(L3) Points off ∂U are covered by these two cases.** Such a point lies in U or outside the closure of U, which is the interior of X ∖ U. Proofs use `IsOpen.frontier_eq` and `interior_compl`.

### Route 1: stalks commute with presheaf cokernels (pilot only)

The stalk functor is a left adjoint, so it preserves cokernels (`Limits.PreservesCokernel.iso`). By (L1) and (L2), η is onto on stalks. So the stalk of the cokernel is the cokernel of an epimorphism, which is zero.

This is the closest to the informal proof, but it works only for the **presheaf** cokernel. That was the form of pilot goal (c). Used by: the pilot, QG1 (`PilotC`), and ET2 as one half of Route 2.

### Route 2: through sheafification (v3–v6 building on the pilot lemma, and ET2 from scratch)

The sheaf cokernel is the sheafification of the presheaf cokernel. The map `toSheafify` is an isomorphism on stalks (`TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso`), and then Route 1 finishes. Agents built the identification in two ways:

- **Sheafification preserves cokernels.** It is a left adjoint, so `PreservesCokernel.iso` applies, combined with `sheafificationNatIso`. Used by: v6 HD2, HD3, HG3.
- **Build the sheaf cokernel by hand.** Give the sheafified presheaf cokernel a cokernel cofork, using `sheafifyLift` and its uniqueness. Used by: v3 FD2, FG1, FG2; v6 HG2.
- **Use Mathlib's colimit cocone for sheafification.** `Sheaf.isColimitSheafifyCocone` identifies the sheaf cokernel with the sheafified cocone, and then the stalk functor preserves the colimit. Used by: ET2, the only from-scratch proof on this route. Its team split the step into a Route 1 lemma (`stalk_cokernel_presheaf`) and this bridge (`stalk_sheaf_cokernel`).

### Route 3: an epimorphism of sheaves is onto on stalks (every from-scratch proof except ET2)

This route never computes the cokernel's stalk:
1. The sheaf cokernel's projection π is an epimorphism of sheaves, hence locally surjective (`Sheaf.isLocallySurjective_iff_epi'`), hence onto on each stalk.
2. So every germ of the cokernel at x is π(g) for some germ g of j\_\*(𝓕|U).
3. At x ∈ U, g = η(f) by (L1). Outside the closure of U, g = 0 by (L2).
4. π ∘ η = 0, so the germ is zero.

This avoids identifying the sheaf cokernel with the sheafified presheaf cokernel, which Mathlib does not state directly; Route 2 has to assemble that identification from several pieces. Agents got from local surjectivity to stalks in two ways:

- **With a Mathlib lemma:** `TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks`, or `isLocallySurjective_iff`. Used by: ES2, ET1, FS1, LT2, RS2, RT1, RT2; v6 HG1.
- **By hand:** `Presheaf.IsLocallySurjective.imageSieve_mem` with `Opens.mem_grothendieckTopology` finds a smaller open where the germ lifts. Used by: FT1, FT2; v3 FD1, FD3.
- v3 FG3 reached local surjectivity the same way but finished with its own germ argument.

## 2. The Čech step: η\_\* kills Hⁿ⁺¹

**Shared by every proof.** All use the contracting homotopy b(σ) = c(ω, σ) restricted to U\_σ ∩ U. It works because U\_(ω,σ) = U\_σ ∩ U, with U = U\_ω. The identity d b = η\_\* c comes from the cocycle identity at (ω, τ), after `Fin.sum_univ_succ` splits off the first index. Then `κ.map_natural` and `κ.map_coboundary` give η\_\* = 0. The pilot's goal (a) is the special case U\_ω = X.

`κ.map_coboundary` needs a proof that d(d b) = 0, and agents found two ways to supply it.

**Prove d² = 0 in general.** Write d(d c) as a double sum over pairs of removed indices (k, j) and cancel the terms in pairs with a sign-reversing involution (`Finset.sum_involution`). This needs the `Fin.succAbove` identity k.succAbove (j.succAbove i) = (j+1).succAbove (k.succAbove i) for k ≤ j. The proof is long, and LT2's agent needed six checks for it. Used by: LT2 (`cechD_cechD`), RT1 (`cechD_sq`), v6 HG2.

**Avoid d² = 0.** Since d b = η\_\* c and d commutes with η\_\* (naturality, `cechD_cechMap`), d(d b) = η\_\*(d c) = 0 follows from the cocycle condition. This is short and needs no combinatorics. Used by: ES2, ET1, FS1, FT1, FT2, RS2, RT2; v3 FG2, FG3.

**A shared Lean technique for dependent types.** The cochain c is applied to tuples that are only propositionally equal, such as (ω, τ) ∘ succAbove 0 and τ, so `rw` and `simp` fail with motive errors. Every successful Čech proof has a small transport lemma that generalizes the tuple and uses `subst`:
- `hgen`: the pilot.
- `cech_reidx`: RT1.
- `term_congr'`: FT1.
- `cech_transport`: ES2.
- `rt2z_cong`: RT2.

## 3. The Ext step: η\_\* is onto

Every proof uses the same mathematics. They factor f through its image and use two short exact sequences, 0 → ker f → A → im f → 0 and 0 → im f → B → coker f → 0. Then `Abelian.Ext.covariant_sequence_exact₂` and `₃` apply, and `Ext.mk₀_comp_mk₀` with `image.fac` glues the pieces. The differences are in the Lean plumbing.

**Exactness of ker f → A → im f:**
- Most proofs, and the pilot: `ShortComplex.exact_of_f_is_kernel` with an explicit `KernelFork.IsLimit.ofι`.
- FT1: transport along `kernelCompMono` and `kernelIsoOfEq`.
- RT2: works with `Limits.image` rather than `Abelian.image`, via `ShortComplex.Exact.isLimitImage'` and `isColimitImage`. It is the only proof to do so.

**Associativity of Ext composition:**
- `comp_assoc_of_second_deg_zero` or `comp_assoc_of_third_deg_zero`: the pilot, ET1, FT1, LT2, RT2.
- `comp_assoc` with explicit degree arguments: the others.

**A common pitfall.** `Abelian.image f` and `Limits.image f` are different terms that are not definitionally equal. Mixing them broke `cancel_mono` rewrites in several runs.

## 4. Interior of the frontier is empty

Every proof needs interior(∂U) = ∅ for open U, to apply the dimension hypothesis with Z = ∂U. `exact?` did not find it in one step. Agents used three routes:

- Mathlib's `interior_frontier` for the closed set X ∖ U, with `frontier_compl`. Used by most proofs.
- `IsOpen.frontier_eq` (∂U = closure U ∖ U) with `mem_closure_iff`, by hand. Used by RT1 and FT1.
- `IsOpen.inter_frontier_eq`. Used by ES2.

## 5. How the teams split the goal

Each team chose its own lemma DAG. Node names are as the agents gave them.

| Run | Lemma nodes below the goal |
| --- | --- |
| LT2 | `surj_aux`, `cokernel_unit_stalk_zero`, `interior_frontier_open`, `cech_unit_coboundary`, `cechD_cechD` |
| ET1 | `ext_mk0_surj`, `coker_unit_stalk_zero`, `interior_frontier_open`, `cechMap_unit_coboundary`, `cechD_cechMap`, `cechMap_zero` |
| FT2 | `ft2x_ext_surj`, `ft2x_stalk_cokernel`, `ft2x_interior_frontier`, `ft2x_cech_unit`, then `ft2w_epi_stalk`, `ft2w_unit_stalk`, `ft2w_push_stalk` |
| FT1 | `eta_factor` (η's image factorization as its own node), `eta_comp_const`, `cech_eta_homotopy`, `eta_ker_exact`, `eta_stalk_push_zero`, `eta_stalk_surj`, `eta_stalk_cokernel_zero`, `eta_mem_or_interior` |
| RT2 | `ext_surj_of_vanish`, `coker_unit_stalk_zero`, `cech_unit_coboundary`, `cech_unit_cocycle`, `epi_stalk_surj`, `unit_stalk_surj`, `pushRestrict_stalk_sub`, `epi_locally_surjective`, `loc_surj_stalk_surj` |
| ET2 | `absSurj`, `frontier_facts`, `stalkCoker`, `stalk_cokernel_presheaf`, `stalk_sheaf_cokernel`, `epi_stalk_unit`, `push_stalk_zero`, `stalkCoker_cokernel_stalk_isZero`, `stalkCoker_unit_stalk_epi`, `stepB`, `cech_unit_comm`, `cech_homotopy` |
| RT1 | `stepA`, `stepA_alg`, `stepA_short1`, `stepA_int_frontier`, `stepA_cok_stalk`, `stepA_epi_stalk`, `stepA_eta_stalk`, `stepA_G_stalk`, `stepB_zero`, `stepB_cobdry`, `cechD_sq` |

The shallowest split was LT2's, with 5 lemmas; the deepest were ET2's, with 12, and RT1's, with 11. Each team first stated the stalk lemma as one node, and every team except LT2 later split it into the facts (L1), (L2) and a bridge to the sheaf cokernel: Route 3 everywhere except ET2, which used Route 2. RT2 went furthest: its two Mathlib bridges, epi → locally surjective and locally surjective → onto on stalks, became nodes of their own. Each was a one-line proof once the right lemma name was found.
