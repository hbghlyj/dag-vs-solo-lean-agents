# Proof routes found by the agents: the main theorem (j_*(𝓕|U), the pushRestrict goal)

Every verified proof follows the same three-step outline ([PAPER.md](../PAPER.md), §2.1):
- Step A: η\_\* is onto on Hⁿ⁺¹.
- Step B: η\_\* is zero on Hⁿ⁺¹.
- Conclude.

Within that outline, the agents found genuinely different ways to do the hard steps. This file collects them. Every attribution below was checked against the proof files in [`lean/proofs/`](../lean/proofs).

Proof names:
- **From scratch** (framing experiment, no lemmas given): ES2, ES3, ET1, ET2, ET3, FS1, FS3, FT1, FT2, FT3, LT2, NT3, NT4, PS3, PT3, PT4, RS2, RT1, RT2, RT3, in [`from-scratch/`](../lean/proofs/from-scratch).
- **Checkpoints** (v7.1, from scratch): VS1, VS2, VS3, VT4, VT5, VT6, in [`v7/`](../lean/proofs/v7).
- **No outline** (v7.1, from scratch, no proof outline in the prompt): OT1, OT2, OT3, in [`no-outline/`](../lean/proofs/no-outline).
- **Platform and last framing rounds** (no outline, v7.3 or v7.4): T02, T03, T06, T07, T08, T09, T10, T12, T13, T14, in [`tournament/`](../lean/proofs/tournament).
- **Lead-agent comparison** (no outline; v8 with a lead agent for the L runs, v7.4.1 without one for the C runs): C01, C03, C05, L01, L02, L03, L06, L07, in [`lead/`](../lean/proofs/lead).
- **Checked-doubts comparison** (no outline; v9 for the D runs, v7.4.2 for the B runs): B01, B04, B06, D02, D03, D05, D06, D07, D08, in [`checked-doubts/`](../lean/proofs/checked-doubts).
- **Lead-with-checked-doubts comparison** (no outline; v10 for the K runs, v9.1 for the W runs): K01, K02, K04, K05, K08, W02, W04, W05, W06, W07, in [`lead-checked/`](../lean/proofs/lead-checked).
- **Effort round** (from scratch, at high effort, medium effort, or xhigh with a stop rule): HS4, HT4, MS4, MT4, SS4, ST4, in [`effort/`](../lean/proofs/effort).
- **v3–v6** (the three pilot lemmas given): FD1–FG3 and HD2–HG3, in [`v3/`](../lean/proofs/v3) and [`v6/`](../lean/proofs/v6).
- **Pilot** (the three core lemmas as separate goals): QG1, in [`pilot/QG1.lean`](../lean/proofs/pilot/QG1.lean).

## 1. Zero stalks of the cokernel (the step that decided the runs)

**Statement.** For every x outside ∂U, the stalk at x of coker(η : 𝓕 → j\_\*(𝓕|U)) is zero. The full theorem needs the cokernel taken **in sheaves**, because its dimension hypothesis is about sheaves.

**Local facts shared by every route:**

- **(L1) At x ∈ U, η is onto on stalks.** A germ of j\_\*(𝓕|U) at x comes from a section of 𝓕 over V ∩ U. On W = V ∩ U the map η is an isomorphism, so the germ comes from 𝓕. The Lean names are `exists_germ_eq`, `germ_res_apply` and `stalkFunctor_map_germ_apply`.
- **(L2) Off the closure of U, j\_\*(𝓕|U) has zero stalks.** For V disjoint from U, j\_\*(𝓕|U)(V) = 𝓕(∅) = 0. Agents found three Mathlib facts for 𝓕(∅) = 0:
  - `TopCat.Sheaf.isTerminalOfEqEmpty`: ES2, ET2, ET3, FS1, FT1, FT2, FT3, LT2, NT4, PT4, RS2, RT2, RT3; effort HS4, HT4, ST4; v7 VS1, VS3, VT4, VT5, VT6; no outline OT2, OT3; platform and framing rounds T02, T03, T10, T12, T13; lead comparison C01, C05, L01, L02, L03, L06, L07; checked-doubts comparison D05; lead-with-checked-doubts comparison K02, K04, K08, W05, W06.
  - `Sheaf.isTerminalOfEmpty`: FS3, PS3, PT3, RT1, FD1, FD3, FG1, FG3, and the pilot; effort SS4; no outline OT1; platform and framing rounds T06, T07, T08, T09, T14; lead comparison C03; checked-doubts comparison D06; lead-with-checked-doubts comparison K05, W04.
  - `Sheaf.isTerminalOfBotCover`: ES3, ET1, NT3; effort MS4, MT4; v7 VS2; checked-doubts comparison B01, B04, D02, D07, D08; lead-with-checked-doubts comparison K01, W02, W07.
  - From the sheaf condition for the empty sieve, by hand: checked-doubts comparison B06, D03.
- **(L3) Points off ∂U are covered by these two cases.** Such a point lies in U or outside the closure of U, which is the interior of X ∖ U. Proofs use `IsOpen.frontier_eq` and `interior_compl`.

### Route 1: stalks commute with presheaf cokernels (pilot only)

The stalk functor is a left adjoint, so it preserves cokernels (`Limits.PreservesCokernel.iso`). By (L1) and (L2), η is onto on stalks. So the stalk of the cokernel is the cokernel of an epimorphism, which is zero.

This is the closest to the informal proof, but it works only for the **presheaf** cokernel. That was the form of pilot goal (c). Used by: the pilot, QG1 (`PilotC`), ET2 as one half of Route 2, and PT3 inside its Route 3 bridge.

### Route 2: through sheafification (v3–v6 building on the pilot lemma; ET2 and PT3 from scratch; OT2, OT3, T14, C01, B01, D05, D07, W02 and W04 without the outline)

The sheaf cokernel is the sheafification of the presheaf cokernel. The map `toSheafify` is an isomorphism on stalks (`TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso`), and then Route 1 finishes. Agents built the identification in two ways:

- **Sheafification preserves cokernels.** It is a left adjoint, so `PreservesCokernel.iso` applies, combined with `sheafificationNatIso`. Used by: v6 HD2, HD3, HG3. C01 used the same fact in a different form: `isColimitOfPreserves` for the sheafification functor, with `sheafificationIso` and `toSheafify_naturality` to move the cocone (node `sheaf_cokernel_val`). It then took the presheaf cokernel's stalk with `cokernelComparison` for the stalk functor, which is Route 1. B01 and D05 identified the two cokernels with `cokernel.mapIso` along the counit isomorphisms of the sheafification adjunction and `PreservesCokernel.iso` for the sheafification functor (B01's node `sheaf_cokernel_iso`, D05's `cokernel_sheaf_presheafToSheaf`, W04's `sheaf_cokernel_stalk_iso`, with `cokernelComparison`). W02 built a sheaf cofork whose point is the sheafified presheaf cokernel and showed it is a colimit (node `cokernel_stalk_zero_of_iso`).
- **Build the sheaf cokernel by hand.** Give the sheafified presheaf cokernel a cokernel cofork, using `sheafifyLift` and its uniqueness. Used by: v3 FD2, FG1, FG2; v6 HG2. D07 used `sheafifyLift` the other way: the sheaf cokernel is a retract of the sheafified presheaf cokernel, whose stalk is the presheaf stalk (node `stalk_cokernel_zero_of_epi`).
- **Use Mathlib's colimit cocone for sheafification.** `Sheaf.isColimitSheafifyCocone` identifies the sheaf cokernel with the sheafified cocone, and then the stalk functor preserves the colimit. Used by: ET2. Its team split the step into a Route 1 lemma (`stalk_cokernel_presheaf`) and this bridge (`stalk_sheaf_cokernel`). OT2 split it the same way (`presheaf_cokernel_stalk_zero`, `sheaf_cokernel_is_sheafify`).
- **Build the isomorphism by hand.** PT3 proved that the sheaf cokernel, viewed as a presheaf, is isomorphic to the sheafified presheaf cokernel (node `sheaf_cokernel_eq_sheafify`), from `toSheafify_naturality`, `isIso_toSheafify` and `cokernel.mapIso`. It used this only inside Route 3 (below), to show that a sheaf epimorphism is onto on stalks. OT3 and T14 built the same isomorphism by hand (OT3's `sheaf_cokernel_is_sheafified`, T14's `sheaf_cokernel_is_sheafify`, with `toSheafify_naturality` and `cokernel.mapIso`) and used it directly, as Route 2: the stalk of the sheaf cokernel is the stalk of the sheafified presheaf cokernel, hence the cokernel of the stalk map.

### Route 3: an epimorphism of sheaves is onto on stalks (every proof from scratch except ET2, OT2, OT3, T14, C01, B01, D05, D07, K01, W02, W04 and VS2)

This route never computes the cokernel's stalk:
1. The sheaf cokernel's projection π is an epimorphism of sheaves, hence locally surjective (`Sheaf.isLocallySurjective_iff_epi'`, or `TopCat.Sheaf.isLocallySurjective_iff_epi`), hence onto on each stalk.
2. So every germ of the cokernel at x is π(g) for some germ g of j\_\*(𝓕|U).
3. At x ∈ U, g = η(f) by (L1). Outside the closure of U, g = 0 by (L2).
4. π ∘ η = 0, so the germ is zero.

This usually avoids identifying the sheaf cokernel with the sheafified presheaf cokernel, which Mathlib does not state directly; Route 2 has to assemble that identification from several pieces. Agents showed that π is onto on stalks in three ways:

- **Local surjectivity, then a Mathlib lemma:** `TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks`, or `isLocallySurjective_iff`. Used by: ES2, ES3, ET1, ET3, FS1, FT3, LT2, NT3, NT4, PS3, PT4, RS2, RT1, RT2, RT3; effort HS4, HT4, MS4, MT4, SS4; v7 VS3, VT4, VT5, VT6; no outline OT1, T02, T03, T06, T07, T08, T09, T10, T12, T13; lead comparison C03, C05, L01, L02, L06, L07; checked-doubts comparison B04, B06, D02, D03, D06; lead-with-checked-doubts comparison K02, K04, K05, K08, W05, W06, W07; v6 HG1.
- **Local surjectivity, then by hand:** `Presheaf.IsLocallySurjective.imageSieve_mem` with `Opens.mem_grothendieckTopology` finds a smaller open where the germ lifts. Used by: FS3, FT1, FT2; effort ST4; v7 VS1; v3 FD1, FD3; checked-doubts comparison D08 (with `Opens.mem_grothendieckTopology`, node `D08z_cokernel_locally_surjective`).
- **Through sheafification, without local surjectivity:** the cokernel of an epimorphism is zero, so by Route 2 its stalks are zero, and the stalk of the sheaf cokernel is the cokernel of the stalk map (`stalkFunctor_map_unit_toSheafify_isIso`, `PreservesCokernel.iso`). So the stalk map has zero cokernel and is onto (`AddCommGrpCat.epi_iff_surjective`). Used by: PT3, whose agents searched for a direct epi-to-stalks lemma and did not find `isLocallySurjective_iff_epi`. L03 took a shorter path through sheafification. It showed that the comparison map from the presheaf cokernel to the sheaf cokernel is an isomorphism on stalks, with an inverse built from `sheafifyLift` (node `sheafCoker_stalk_iso`). The sheaf projection π is the presheaf projection followed by this map, so it is onto on stalks.
- v3 FG3 reached local surjectivity the same way but finished with its own germ argument.

### Route 4: exactness on stalks (VS2, K01, part of W02)

Mathlib's `TopCat.Sheaf.exact_iff_stalkFunctor_map_exact` says a sequence of sheaves is exact exactly when it is exact on every stalk. VS2's last agent applied it twice: to 𝓕 → j\_\*(𝓕|U) → coker, which gives an exact sequence of stalks, and to coker → coker → 0, which shows that the projection is onto on stalks. With η onto on stalks off ∂U (L1, L2), the stalk of the cokernel is zero. This needs neither local surjectivity nor sheafification. K01 (node `coker_stalk_zero`) used the same lemma on the sequence coker → coker → 0, and W02 for its case where the target stalk is zero (`cokernel_stalk_zero_of_target_zero`).

## 2. The Čech step: η\_\* kills Hⁿ⁺¹

**Shared by every proof.** All use the contracting homotopy b(σ) = c(ω, σ) restricted to U\_σ ∩ U. It works because U\_(ω,σ) = U\_σ ∩ U, with U = U\_ω. The identity d b = η\_\* c comes from the cocycle identity at (ω, τ), after `Fin.sum_univ_succ` splits off the first index. Then `κ.map_natural` and `κ.map_coboundary` give η\_\* = 0. The pilot's goal (a) is the special case U\_ω = X.

`κ.map_coboundary` needs a proof that d(d b) = 0, and agents found two ways to supply it.

**Prove d² = 0 in general.** Write d(d c) as a double sum over pairs of removed indices (k, j) and cancel the terms in pairs with a sign-reversing involution (`Finset.sum_involution`). This needs the `Fin.succAbove` identity k.succAbove (j.succAbove i) = (j+1).succAbove (k.succAbove i) for k ≤ j. The proof is long, and LT2's agent needed six checks for it. Used by: ET3 (`h_cechD_cechD`), FT3 (split into four nodes: `cechD_cechD`, `cechD_cechD_pairs`, `cosimplicial_pair_involution`, `sum_involution_zero`), LT2 (`cechD_cechD`), PS3, PT3 (`cechD_comp_cechD`), RT1 (`cechD_sq`), effort SS4 (`cechD_cechD`), v6 HG2; lead comparison C01 (`cechD_cechD_zero`), C05 (`cech_d_sq`), L02 (split into five nodes: `cechD_sq`, `cechD_double_expand`, `cech_term_partner`, `fin_partner_involution`, `sum_involution_zero`), L03 and L06 (`cechD_cechD`; both used Mathlib's `Fin.removeNth_removeNth_eq_swap` for the index identity); checked-doubts comparison B01, D03, D06, D07 (`cechD_cechD`; D07 with the pairing (a, e) ↦ (a.succAbove e, e.predAbove a) and `Fin.succAbove_succAbove_predAbove`), D02 (`pr_cech_dd`, split into `pr_face_cancel` and `pr_face_swap`), D05 (`lemma_cech_d_d`).

**Avoid d² = 0.** Since d b = η\_\* c and d commutes with η\_\* (naturality, `cechD_cechMap`), d(d b) = η\_\*(d c) = 0 follows from the cocycle condition. This is short and needs no combinatorics. Used by: ES2, ES3, ET1, FS1, FS3, FT1, FT2, RS2, RT2, RT3; effort HS4 (`cechMap_cechD`), HT4 (its own node `cechD_cechMap`), MS4, MT4, ST4; v3 FG2, FG3; lead comparison C03, L07 (`cechD_cechMap`); checked-doubts comparison B06 (`lem_cech_natural`). NT3 found a shortcut: a lemma that rewrites η\_\* c as d b by `subst` (`cn_zero_of_cob`), so the cocycle proof for η\_\* c, which every proof needs anyway, becomes the proof that d(d b) = 0. L01 went one step further. Its node `pr_cone_exact` shows that every Čech cocycle of j\_\*(𝓕|U\_ω) on the cover, not only η\_\* c, is the coboundary of b(σ) = c(ω, σ). After `obtain ⟨b, rfl⟩`, the cocycle hypothesis is itself the proof that d(d b) = 0, so every class of j\_\*(𝓕|U\_ω) that comes from a Čech cocycle is zero. `κ.map_natural` then gives η\_\* = 0. D08 (`D08z_contract`) and B04 (`cech_pushRestrict_class_zero_B04`) did the same. D03's team also sketched a second route for the goal, through naturality, which avoids d² = 0; the assembled file uses the first.

**A shared Lean technique for dependent types.** The cochain c is applied to tuples that are only propositionally equal, such as (ω, τ) ∘ succAbove 0 and τ, so `rw` and `simp` fail with motive errors. Every successful Čech proof has a small transport lemma that generalizes the tuple and uses `subst`:
- `hgen`: the pilot.
- `cech_reidx`: RT1.
- `term_congr'`: FT1.
- `cech_transport`: ES2, ES3.
- `rt2z_cong`: RT2.
- `cochain_transport`: RT3.
- `cn_cochain_eq`: NT3.
- `presheaf_map_cast'`: PT3.

## 3. The Ext step: η\_\* is onto

Every proof uses the same mathematics. They factor f through its image and use two short exact sequences, 0 → ker f → A → im f → 0 and 0 → im f → B → coker f → 0. Then `Abelian.Ext.covariant_sequence_exact₂` and `₃` apply, and `Ext.mk₀_comp_mk₀` with `image.fac` glues the pieces. The differences are in the Lean plumbing.

**Exactness of ker f → A → im f:**
- Most proofs, and the pilot: `ShortComplex.exact_of_f_is_kernel` with an explicit `KernelFork.IsLimit.ofι`.
- FT1, FT3: transport along `kernelCompMono` and `kernelIsoOfEq`.
- NT3, and effort SS4: the exact sequence ker f → A → coim f (`ShortComplex.exact_cokernel`), moved to the image along the isomorphism `Abelian.coimageImageComparison` (`ShortComplex.exact_of_iso` or `exact_iff_of_iso`).
- Effort HS4 avoided this step: it stated the Ext lemma with the kernel of the map onto the image instead of the kernel of f, so both sequences are kernel–cokernel sequences (`ShortComplex.exact_kernel`). The dimension hypothesis holds for every sheaf, so it applies to that kernel directly.
- FS3: `ShortComplex.kernelSequence_exact`, with `exact_iff_exact_image_ι` for the second sequence.
- PT3, and effort ST4: `ShortComplex.exact_iff_image_eq_kernel`, with `imageSubobject_mono` or `kernelSubobject_comp_mono`; PT3 also `exact_of_g_is_cokernel`.
- RT2: works with `Limits.image` rather than `Abelian.image`, via `ShortComplex.Exact.isLimitImage'` and `isColimitImage`. It is the only proof to do so.

**Associativity of Ext composition:**
- `comp_assoc_of_second_deg_zero` or `comp_assoc_of_third_deg_zero`: the pilot, ET1, FT1, LT2, RT2; effort HS4.
- `comp_assoc` with explicit degree arguments: the others.

**A common pitfall.** `Abelian.image f` and `Limits.image f` are different terms that are not definitionally equal. Mixing them broke `cancel_mono` rewrites in several runs.

**A dropped hypothesis.** The Ext step needs Hⁿ⁺² = 0, for the kernel of η, as well as Hⁿ⁺¹ of the cokernel vanishing. Two teams stated the step without these, and both lemmas are false as stated.
- K05's `hsurj_ax` assumed neither. K05 re-routed with `hsurj2_ax`, which adds the goal's two hypotheses, and finished.
- K07's `coker_exact` assumed Hⁿ⁺¹(coker η) = 0 but not Hⁿ⁺² = 0. It was never proved, and K07 did not finish.

These are the only lemmas in the comparison runs known to be false because of a dropped hypothesis. Platform v9.2 privately warns the agent who sketches a lemma like these: one that states none of the hypotheses of the node it splits.

## 4. Interior of the frontier is empty

Every proof needs interior(∂U) = ∅ for open U, to apply the dimension hypothesis with Z = ∂U. `exact?` did not find it in one step. Agents used three routes:

- Mathlib's `interior_frontier` for the closed set X ∖ U, with `frontier_compl` or `interior_compl`. Used by most proofs, including ES3, ET3 and RT3, and effort HS4, MS4, MT4 and SS4.
- `IsOpen.frontier_eq` (∂U = closure U ∖ U) with `mem_closure_iff`, by hand. Used by RT1 and FT1.
- `IsOpen.inter_frontier_eq`. Used by ES2, ET3 and PS3.
- By hand from `interior_subset`, `interior_maximal` or `frontier_subset_closure`. Used by FS3, FT3, NT3 and PT3, and effort HT4 and ST4.

## 5. How the teams split the goal

Each team chose its own lemma DAG. Node names are as the agents gave them. The rows from T02 on are no-outline runs from the platform and framing rounds and the lead-agent, checked-doubts and lead-with-checked-doubts comparisons. They list only the nodes in the final proof, leaving out nodes that ended off the final route (T03's `surj_ax`, L01's withdrawn `pr_ses_kernel_image`, C01's unused `stalk_pushRestrict_isZero_of_not_closure`, D03's second route `cechD_natural` and `cechMap_zero`, D05's `lemma_cechInter_cons`, the false or bypassed K02 `unit_quotient` (disproved in Lean), `cech_unit_contract` and `cech_D_D`, K05's unjustified `hsurj_ax`, and W06's false `stalk_zero_of_sections_zero`).

| Run | Lemma nodes below the goal |
| --- | --- |
| LT2 | `surj_aux`, `cokernel_unit_stalk_zero`, `interior_frontier_open`, `cech_unit_coboundary`, `cechD_cechD` |
| ET1 | `ext_mk0_surj`, `coker_unit_stalk_zero`, `interior_frontier_open`, `cechMap_unit_coboundary`, `cechD_cechMap`, `cechMap_zero` |
| FT2 | `ft2x_ext_surj`, `ft2x_stalk_cokernel`, `ft2x_interior_frontier`, `ft2x_cech_unit`, then `ft2w_epi_stalk`, `ft2w_unit_stalk`, `ft2w_push_stalk` |
| FT1 | `eta_factor` (η's image factorization as its own node), `eta_comp_const`, `cech_eta_homotopy`, `eta_ker_exact`, `eta_stalk_push_zero`, `eta_stalk_surj`, `eta_stalk_cokernel_zero`, `eta_mem_or_interior` |
| RT2 | `ext_surj_of_vanish`, `coker_unit_stalk_zero`, `cech_unit_coboundary`, `cech_unit_cocycle`, `epi_stalk_surj`, `unit_stalk_surj`, `pushRestrict_stalk_sub`, `epi_locally_surjective`, `loc_surj_stalk_surj` |
| ET2 | `absSurj`, `frontier_facts`, `stalkCoker`, `stalk_cokernel_presheaf`, `stalk_sheaf_cokernel`, `epi_stalk_unit`, `push_stalk_zero`, `stalkCoker_cokernel_stalk_isZero`, `stalkCoker_unit_stalk_epi`, `stepB`, `cech_unit_comm`, `cech_homotopy` |
| RT3 | `image_ses_left`, `image_ses_right`, `ext_surj_of_subsing`, `cokernel_stalk_zero`, `eta_comp_zero` |
| NT3 | `abstract_surj`, `coker_stalk_zero`, `surj_sheaf`, `cechMap_cocycle`, `cech_null` |
| ET3 | `h_ext_surj`, `h_interior_frontier`, `h_stalk_coker_zero`, `h_cechD_cechD`, `h_cech_coboundary`, `h_image_exact` |
| FT3 | `ext_comp_mk0_surj`, `unit_comp_zero`, `coker_unit_stalk_zero`, `frontier_open_interior`, `cechD_cechD`, `cechMap_unit_isCoboundary`, `sum_involution_zero`, `cechD_cechD_pairs`, `cosimplicial_pair_involution` |
| PT3 | `ext_mk0_surj_of_vanishing`, `frontier_interior_empty`, `cokernel_unit_stalk_isZero`, `cechD_comp_cechD`, `cech_cocycle_unit_coboundary`, `cokernel_stalk_isZero_of_surj`, `unit_stalk_surj_of_mem`, `unit_stalk_surj_of_not_closure`, `stalk_map_surjective_of_epi`, `stalk_map_zero_hom`, `stalk_isZero_of_isZero_sheaf`, `stalk_surj_of_isZero_stalk_cokernel`, `stalk_cokernel_iso`, `sheaf_cokernel_eq_sheafify` |
| MT4 (effort, medium) | `surj_sheaf`, `coker_stalk_zero`, `frontier_interior_empty`, `unit_comp_zero` |
| HT4 (effort, high) | `frontier_open_interior_empty`, `ext_comp_mk0_surjective`, `stalk_cokernel_unitPushRestrict_isZero`, `cechD_cechMap`, `cechD_eq_cechMap_unitPushRestrict` |
| ST4 (effort, xhigh + stop rule) | `stepA_surj`, `unit_comp_zero`, `cokernel_stalk_zero`, `frontier_open_interior`, `ses_kernel_image`, `ses_image_cokernel` |
| RT1 | `stepA`, `stepA_alg`, `stepA_short1`, `stepA_int_frontier`, `stepA_cok_stalk`, `stepA_epi_stalk`, `stepA_eta_stalk`, `stepA_G_stalk`, `stepB_zero`, `stepB_cobdry`, `cechD_sq` |
| NT4 | `sheaf_ext_surj`, `coker_stalk_isZero`, `interior_frontier_open`, `unit_comp_eq_zero`, `cechD_cechD`, `cechMap_eq_cechD`, `ses_kernel_image`, `ses_image_cokernel` |
| PT4 | `ext_mk0_surjective`, `cechD_cechD`, `interior_frontier_of_isOpen`, `stalk_cokernel_isZero`, `cechMap_unit_coboundary`, `kernel_factorThruImage_shortExact`, `cons_inter_le`, `cocycle_restrict` |
| VT4 (v7) | `surj_unit`, `unit_kills_top`, `frontier_open_interior_empty`, `stalk_coker_unit_zero`, `exact_kernel_factor` |
| VT5 (v7) | `ext_surj_of_vanish`, `cok_eta_subsingleton`, `cech_eta_coboundary`, `cechD_cechD`, `ses_kernel_image`, `ses_image_cokernel`, `ext_comp_mk0_comp` |
| VT6 (v7) | `ext_surj_of_vanishing`, `stalk_cokernel_zero`, `cechMap_cocycle`, `cech_natural_zero`, `cech_contract` |
| OT1 (no outline) | `frontier_facts`, `unit_exact`, `cech_null`, `ext_exact_at_middle`, `cokernel_unit_stalk_zero`, `stalk_unit_iso`, `stalk_pushRestrict_zero`, `stalk_cokernel_of_iso`, `stalk_cokernel_of_zero`, `stalk_epi_of_epi`, `cechInter_cons`, `cechD_cechMap`, `cech_unit_identity` |
| OT2 (no outline) | `cechD_cechD`, `cechD_natural`, `unit_cech_cone`, `stalk_unit_epi`, `frontier_interior_empty`, `H_unit_subsingleton`, `coker_stalk_zero`, `factor_ses`, `presheaf_cokernel_stalk_zero`, `sheaf_cokernel_stalk_iso`, `sheaf_cokernel_is_sheafify` |
| OT3 (no outline) | `unit_H_surjective`, `pushRestrict_cech_coboundary`, `cechMap_cechD`, `unit_kills_leray`, `frontier_interior_empty`, `unit_factor`, `ext_epi_surj`, `ext_mono_mid`, `ext_comp_mk0_assoc`, `stalk_unit_iso_on_U`, `stalk_pushRestrict_zero_off_closure`, `stalk_cokernel_zero`, `unit_stalk_injective`, `unit_stalk_surjective`, `stalk_sheaf_cokernel_iso`, `sheaf_cokernel_is_sheafified`, `sheafify_stalk_iso`, `presheaf_cokernel_stalk`, `toSheafify_stalk_bijective` |
| T02 (platform round) | `cech_contract`, `cech_dd`, `cech_unit_cocycle`, `unit_ker_fac`, `unit_ses1`, `unit_ses2`, `frontier_open_interior_empty`, `coker_stalk_zero`, `ext_comp_unit`, `stalk_epi_of_epi`, `stalk_unit_epi`, `stalk_push_zero` |
| T03 (platform round) | `cocycle_unit_ax`, `unit_cob_ax`, `surj_ext`, `stalk_cok_ax`, `bdry_int_ax` |
| T06 (framing round) | `cech_unit_null`, `cechD_cechD`, `closure_diff_closed_empty_interior`, `coker_stalk_zero`, `H_mono_of_coker`, `stalk_of_epi_coker`, `unit_stalk_iso`, `push_stalk_zero`, `epi_surj_Ext`, `image_comp_Ext`, `ext_exact_at_middle` |
| T07 (framing round) | `bdry_interior_empty`, `coker_stalk_zero`, `ext_surj_of_coker`, `cechMap_cocycle`, `cech_class_zero`, `cech_contract` |
| T08 (framing round) | `cechMap_unit_cocycle`, `cech_unit_class_zero`, `unit_surjective_H`, `unit_coker_stalk_zero`, `stalk_epi_of_epi`, `stalk_unit_iso_of_mem`, `stalk_push_zero_of_not_mem_closure` |
| T09 (framing round) | `cech_pushRestrict_cocycle_isCoboundary`, `image_stalk_epi_of_mem`, `pushRestrict_stalk_isZero`, `stalk_cokernel_isZero`, `cechD_cechMap`, `cechMap_zero`, `ext_comp_mk0_comp_mk0` |
| T10 (framing round) | `unit_cech_image_zero`, `cechMap_cocycle`, `frontier_closed_interior_empty`, `unit_coker_stalk_zero`, `les_injective`, `unit_cechD_cechD`, `unit_cechMap_eq_coboundary`, `stalk_cokernel_pi_epi`, `unit_stalk_epi`, `pushRestrict_stalk_zero` |
| T12 (framing round) | `push_unit_kills`, `ses_of_epi`, `ses_of_mono`, `bdry_closed`, `bdry_interior`, `coker_stalk`, `ext_comp_mk0_mk0`, `cech_natural`, `cech_contract`, `stalk_surj_of_epi`, `stalk_surj_unit`, `stalk_pushRestrict_subsingleton`, `epi_locally_surj`, `locally_surj_stalk_surj` |
| T13 (framing round) | `cechD_cechD`, `cech_contract`, `sheaf_sequences`, `exact_factor`, `stalk_epi_of_epi`, `stalk_cokernel_zero`, `unit_stalk_iso`, `push_stalk_zero` |
| T14 (framing round) | `cech_contract_pushRestrict`, `cechMap_cocycle`, `surj_pushRestrict`, `frontier_isClosed`, `frontier_interior_empty`, `cokernel_stalk_zero`, `surj_of_coker`, `stalk_pushRestrict_zero_outside`, `stalk_unitPushRestrict_iso`, `stalk_cokernel_zero`, `kernel_factor_shortExact`, `image_cokernel_shortExact`, `cokernel_stalk_iff`, `stalk_sheafCokernel_eq_presheaf`, `stalk_presheafCokernel_iff`, `sheafify_stalk_iso`, `sheaf_cokernel_is_sheafify` |
| L01 (with lead) | `pr_bdry_closed`, `pr_bdry_interior`, `pr_coker_stalk_zero`, `pr_ext_surj`, `pr_cone_exact`, `pr_cechMap_cocycle`, `pr_stalk_epi`, `pr_unit_stalk_epi`, `pr_push_stalk_zero`, `pr_comp_zero_ker`, `pr_comp_zero_im`, `pr_ses_ker`, `pr_ses_im`, `pr_ext_assoc`, `pr_exact_ker`, `pr_ker_iso` |
| L02 (with lead) | `cech_unit_coboundary`, `unit_comp_zero`, `les_subsingleton`, `cokernel_unit_stalk_zero`, `cechD_sq`, `cok_stalk_zero_of_iso`, `cok_stalk_zero_of_zero`, `unit_stalk_iso`, `pushRestrict_stalk_zero`, `fin_partner_involution`, `sum_involution_zero`, `cech_term_partner`, `cechD_double_expand`, `stalk_map_epi_of_epi`, `stalk_map_zero_morphism`, `epi_zero_isZero` |
| L03 (with lead) | `cech_unit_coboundary`, `unit_kills_H`, `ext_comp_mk0_assoc`, `unit_cokernel_stalk_zero`, `interior_frontier_open`, `image_cokernel_shortExact`, `kernel_factor_shortExact`, `cechD_cechD`, `cokernel_proj_stalk_epi`, `cokernel_stalk_comp_zero`, `unit_stalk_epi_of_mem`, `complement_closure_inf_eq_bot`, `stalk_pushRestrict_zero_of_disjoint`, `sheafCoker_stalk_iso` |
| L06 (with lead) | `cech_unit_homotopy`, `leray_class_killed`, `ext_factor_through`, `unit_cokernel_stalks`, `interior_frontier_open_empty`, `cechD_cechD`, `stalk_epi_aux` |
| L07 (with lead) | `eta_kills_leray`, `unit_factor_frontier`, `sheaf_epi_stalk_epi`, `pushRestrict_stalk_zero_off_closure`, `cokernel_image_stalk_zero_on_U`, `cechD_cechMap`, `cechMap_unit_isCoboundary`, `sheaf_epi_topLocallySurjective`, `unit_stalk_iso_on_U`, `cechInter_cons`, `cech_unit_sum`, `stalk_iso_of_app_iso_nbhd`, `unit_app_iso_of_le` |
| C01 (without lead) | `leray_unit_kills`, `ext_unit_surjective`, `cokernel_unit_subsingleton`, `cechD_cechD_zero`, `cech_unit_coboundary`, `stalk_cokernel_isZero_of_epi`, `stalk_unit_epi_of_not_frontier`, `stalk_cokernel_iso`, `stalk_sheaf_cokernel_presheaf`, `stalk_cokernel_presheaf`, `sheaf_cokernel_val`, `stalk_sheafify_iso` |
| C03 (without lead) | `frontier_open_interior_empty`, `unit_factor`, `cechD_cechMap`, `cone_cobound`, `sheaf_factor_abelian`, `stalk_surjective_of_shortExact`, `unit_stalk_bijective`, `pushRestrict_stalk_zero` |
| C05 (without lead) | `cech_d_sq`, `cech_contract`, `ext_surj`, `epi_ext_surj`, `mono_ext_surj`, `cokernel_stalk_isZero`, `interior_frontier_open_empty`, `stalk_cokernel_zero_of_surj`, `stalk_unit_epi`, `stalk_pushRestrict_zero`, `stalk_map_surjective`, `sections_empty_subsingleton` |
| D02 (checked doubts) | `pr_cech_coboundary`, `pr_cech_dd`, `pr_stalk_unit_epi`, `pr_cokernel_stalk_isZero`, `pr_ext_lift`, `pr_face_cancel`, `pr_face_swap` |
| D03 (checked doubts) | `H_surj_of_epi`, `exact_middle_H`, `factor_unit_sequence`, `boundary_closed`, `boundary_interior_empty`, `ext_comp_mk0_comp`, `cechD_cechD`, `cech_contract`, `stalk_surjective_of_epi`, `stalk_pushRestrict_subsingleton`, `stalk_unit_surjective`, `sheaf_bot_subsingleton` |
| D05 (checked doubts) | `lemma_unit_kills`, `lemma_image_kills`, `lemma_les_injective`, `lemma_frontier`, `lemma_cech_d_d`, `lemma_cech_homotopy`, `stalk_cokernel_isZero_of_epi`, `unit_stalk_epi_of_mem`, `unit_stalk_epi_of_not_mem_closure`, `sheaf_cokernel_stalk_iso`, `cokernel_sheaf_presheafToSheaf` |
| D06 (checked doubts) | `cechD_cechD`, `cone_coboundary`, `unit_surj`, `quot_surj`, `sub_surj`, `coker_stalk_zero`, `frontier_interior_empty`, `stalk_cokernel_isZero`, `image_unit_stalk_epi`, `push_stalk_isZero`, `epi_of_isZero_target` |
| D07 (checked doubts) | `cechD_cechD`, `cech_unit_coboundary`, `unit_surjective_on_H`, `kernel_image_ses`, `stalk_cokernel_unit_isZero`, `interior_closure_diff_empty`, `stalk_cokernel_zero_of_epi`, `stalk_unit_epi`, `sheaf_bot_subsingleton` |
| D08 (checked doubts) | `D08z_cechMap_cocycle`, `D08z_contract`, `D08z_Z_closed`, `D08z_Z_interior`, `D08z_coker_stalk`, `D08z_ext_surj`, `D08w_coker_stalk_zero_of_epi`, `D08w_unit_stalk_epi_of_mem`, `D08w_unit_stalk_epi_of_not_closure`, `D08w_cokernel_proj_stalk_epi`, `D08z_cokernel_locally_surjective` |
| B01 (checked-doubts control) | `cechD_cechD`, `cech_unit_coboundary`, `unit_surjective_on_H`, `unit_factorization`, `frontier_interior_empty`, `ext_comp_mk0_comp`, `sheaf_image_ses`, `stalk_unit_epi`, `stalk_cokernel_zero`, `stalk_unit_epi_inside`, `stalk_outside_zero`, `sheaf_cokernel_iso` |
| B04 (checked-doubts control) | `interior_frontier_open_B04`, `coker_unit_stalk_zero_B04`, `cech_pushRestrict_class_zero_B04`, `unit_kills_H_B04`, `exact_mid_injective_B04`, `stalk_cokernel_isZero_B04`, `unit_stalk_epi_B04`, `pushRestrict_stalk_zero_B04`, `sheaf_cokernel_pi_stalk_epi_B04`, `sheaf_empty_subsingleton_B04`, `sheaf_epi_locally_surjective_B04`, `sheaf_bot_subsingleton_B04` |
| B06 (checked-doubts control) | `lem_cech_kills`, `lem_unit_surj`, `lem_cech_natural`, `lem_cech_map_zero`, `lem_cech_homotopy`, `lem_cons_inter`, `lem_homotopy_identity`, `cok_stalk_off_frontier`, `surj_of_les`, `cok_stalk_of_epi`, `unit_stalk_epi`, `sheaf_bot_subsingleton` |
| K01 (lead with checked doubts) | `frontier_interior_empty`, `cech_cone`, `cech_map_cocycle`, `sheaf_sequences`, `ext_chase`, `coker_stalk_zero`, `pushRestrict_stalk_zero`, `unit_stalk_iso` |
| K02 (lead with checked doubts) | `cech_unit_cocycle`, `unit_surj`, `cech_prepend_contract`, `unit_quot_stalk_frontier`, `k02z_stalk_surj_of_epi`, `k02z_stalk_unit_surj`, `k02z_stalk_pushRestrict_zero` |
| K04 (lead with checked doubts) | `boundary_closed_empty_interior`, `coker_unit_stalk_zero`, `coker_unit_Hn1_subsingleton`, `unit_surj_Hn1`, `cech_unit_coboundary`, `cechD_cechD`, `coker_proj_stalk_surj`, `unit_stalk_surj_of_mem`, `pushRestrict_stalk_subsingleton` |
| K05 (lead with checked doubts) | `step3_ax`, `hcomm_ax`, `hsurj2_ax`, `ses_mono_coker_ax`, `ses_epi_ker_ax`, `coker_sub_ax` |
| K08 (lead with checked doubts) | `cech_unit_homotopy`, `cech_d_sq`, `pushRestrict_unit_surj`, `pushRestrict_stalk_zero`, `unit_stalk_iso`, `cokernel_unit_stalk_zero`, `interior_closure_diff`, `ext_surj_factorThruImage`, `ext_surj_image_iota`, `cokernel_pi_stalk_epi`, `stalk_map_epi_of_sheaf_epi`, `unit_stalk_surj`, `unit_stalk_inj` |
| W02 (v9.1, no lead) | `pushRestrict_cocycle_cobdry`, `cechMap_unit_cocycle`, `coker_unit_subsingleton`, `pushRestrict_lift`, `pushRestrict_map_zero`, `unit_stalk_iso`, `pushRestrict_stalk_zero`, `cokernel_stalk_zero_of_iso`, `cokernel_stalk_zero_of_target_zero`, `closure_diff_closed_empty_interior` |
| W04 (v9.1, no lead) | `cechD_cechD`, `cech_unit_primitive`, `ext_image_surj`, `coker_unit_stalk_zero`, `interior_frontier_open`, `coker_stalk_zero_of_surj`, `unitPushRestrict_stalk_surj_of_mem`, `pushRestrict_stalk_subsingleton_of_not_closure`, `W04y_stalk_cokernel`, `presheaf_stalk_cokernel_iso`, `sheaf_cokernel_stalk_iso` |
| W05 (v9.1, no lead) | `w05_cechD_cechD`, `w05_unit_cech_homotopy`, `w05_ext_chase`, `w05_frontier_interior_empty`, `w05_coker_stalk_zero`, `w05_stalk_coker_of_epi`, `w05_unit_stalk_epi`, `w05_pushRestrict_stalk_zero` |
| W06 (v9.1, no lead) | `cover_contract`, `cech_unit_cocycle`, `ext_surj`, `ext_exact`, `ext_comp_sub`, `ext_comp_assoc`, `ses_kernel_image`, `ses_image_coker`, `interior_frontier_empty`, `stalk_cokernel_zero`, `stalk_cokernel_zero_of_epi`, `unit_stalk_epi`, `stalk_zero_of_small_sections_zero` |
| W07 (v9.1, no lead) | `cech_unit_kills_classes`, `unit_surjective_on_top`, `cechMap_cechD`, `cech_unit_cone`, `cokernel_unit_H_subsingleton`, `sheaf_epi_stalk_surj`, `pushRestrict_stalk_zero`, `unit_stalk_surj` |

The shallowest split was the medium-effort team MT4's, with 4 lemmas, then LT2's, RT3's, NT3's, HT4's, VT4's, VT6's and T03's, with 5; the deepest were the no-outline team OT3's, with 19, T14's, with 17, L01's and L02's, with 16, and PT3's, T12's and L03's, with 14. Without the outline, teams split the goal more finely: the 40 no-outline teams used 5 to 19 lemmas (median 11), and the 20 teams given the outline used 4 to 14 (median 6.5). In the lead-agent comparison, the teams with a lead used 7 to 16 lemmas and those without one 8 to 12, so the ranges overlap. Each team first stated the stalk lemma as one node. In waves 1 and 2 every team except LT2 later split it into the facts (L1), (L2) and a bridge to the sheaf cokernel: Route 3 everywhere except ET2, which used Route 2. In wave 3, ET3, FT3, NT3 and RT3 proved it as one node, while PT3 split it furthest: 10 of its 14 lemmas serve this one step. All three effort-round teams and all three v7 teams also proved it as one node; the no-outline teams split it again, into the local facts and a bridge (OT1, OT3) or into a presheaf lemma and a sheafification bridge (OT2). Of the 18 later no-outline teams, T03 and T07 kept it as one node. L06 also kept it as one node, but stated it about an unnamed sheaf: some K with an epimorphism q from j\_\*(𝓕|U), exact after η, whose stalks vanish off ∂U. The cokernel appears only inside that lemma's proof. The other 15 split it again into local facts, usually with a bridge as its own node; C01 merged (L1) and (L2) into one lemma, η onto on stalks off ∂U. RT2 went furthest: its two Mathlib bridges, epi → locally surjective and locally surjective → onto on stalks, became nodes of their own. Each was a one-line proof once the right lemma name was found. T12 later split the same two bridges off (`epi_locally_surj`, `locally_surj_stalk_surj`).
