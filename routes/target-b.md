# Proof routes found by the agents: target B

**Statement** ([`lean/StatementB.lean`](../lean/StatementB.lean); [PAPER.md](../PAPER.md) §6.7). For V ⊆ X, with inclusions j : V → X and ℓ : closure V → X, the pushforwards j_* M_V and ℓ_* M_{closure V} of constant sheaves are isomorphic, provided every point of closure V has arbitrarily small open neighbourhoods meeting V in a preconnected set. The prompt carried an informal proof.

| Run | Arm | Proved | Minutes | Compile checks |
| --- | --- | --- | --- | --- |
| [BS1](../lean/proofs/target-b/BS1.lean) | solo (2 agents) | yes | 10.9 | 7 |
| [BT2](../lean/proofs/target-b/BT2.lean) | team (4 agents) | yes | 11.8 | 20 |

## Routes

Both proofs have the same two steps.
1. **The constant sheaf is the sheaf of locally constant functions.** The map from the constant presheaf to locally constant functions is locally bijective, so sheafification turns it into an isomorphism (`GrothendieckTopology.W_of_isLocallyBijective`). The runs differ in how they build the target sheaf:
   - BS1 uses Mathlib's sheaf for a local predicate (`TopCat.LocalPredicate`, `subsheafToTypes`), with "locally constant" as the predicate.
   - BT2 writes the presheaf of locally constant functions by hand (`LocallyConstant.comap` for restriction) and proves the sheaf condition itself.
2. **Restriction from closure V to V is a bijection on locally constant functions over each open** (`lc_res_bij` in BS1; `restrict_LC_injective` and `restrict_LC_surjective` in BT2). A locally constant function is constant on each preconnected piece W ∩ V (`IsLocallyConstant.apply_eq_of_isPreconnected`, transported along the subspace embedding), so its values on V determine it and extend to closure V. The isomorphism of pushforwards then follows section by section.
