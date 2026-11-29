open CategoryTheory TopologicalSpace Topology

universe u

/-- The local fact behind the S³ counterexample, as an isomorphism of sheaves on `X`:
`j_* M_V ≅ ℓ_* M_A` for `A = closure V`, with `j : V → X`, `ℓ : A → X` the inclusions and
`M_V`, `M_A` Mathlib's constant sheaves, provided every point of `closure V` has arbitrarily
small open neighbourhoods meeting `V` in a preconnected set. -/
theorem pushforward_constantSheaf_closure_iso
    {X : TopCat.{u}} (M : Type u) (V : Set X)
    (hloc : ∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V)) :
    Nonempty
      ((TopCat.Sheaf.pushforward (Type u)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of V)) (Type u)).obj M) ≅
       (TopCat.Sheaf.pushforward (Type u)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj
          ((constantSheaf (Opens.grothendieckTopology (TopCat.of (closure V))) (Type u)).obj M)) := by
  sorry
