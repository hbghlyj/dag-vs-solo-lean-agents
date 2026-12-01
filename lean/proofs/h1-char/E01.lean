import Mathlib

/-! H¹-characterization target, team run E01 (platform v9.3, 4 Haiku workers, medium effort, framing S, no hints, web allowed).
    Assembled by the platform from the verified nodes; checked on AXLE (Lean 4.36.0 with Mathlib); AXLE adds only the `import Mathlib` line above. -/

open CategoryTheory Limits TopologicalSpace Opposite

universe u v w x

namespace H1Char

variable {X : TopCat.{u}}

/-- `restr W F`: the restriction of the sheaf `F` to the open subspace `W`; its sections over `V ⊆ W` are `F(V)`. -/
def restr (W : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat X).obj W) :=
  ⟨W.isOpenEmbedding.functor.op ⋙ F.1, TopCat.Presheaf.isSheaf_of_isOpenEmbedding _ F.2⟩

end H1Char

open H1Char

namespace N0
theorem H1_iff_surjective : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ W : Opens M, Subsingleton (Sheaf.H (restr W I) 1)) ↔ (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) := by
  intro M I
  constructor
  · intro h W F G i q w hS
    have : Subsingleton ((ShortComplex.mk i q w).X₁.H 1) := h W
    have hT : IsTerminal (⊤ : Opens ↑((Opens.toTopCat M).obj W)) := isTerminalTop
    intro y
    obtain ⟨x₂, hx₂⟩ := Sheaf.H.longSequence_equiv₀_exact₃ hS hT y (Subsingleton.elim _ _)
    exact ⟨x₂, hx₂⟩
  · intro h W
    let A := restr W I
    let e : A ⟶ Injective.under A := Injective.ι A
    let G := cokernel e
    let q : Injective.under A ⟶ G := cokernel.π e
    have w : e ≫ q = 0 := cokernel.condition e
    have hS : (ShortComplex.mk e q w).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel e) inferInstance inferInstance
    have hT : IsTerminal (⊤ : Opens ↑((Opens.toTopCat M).obj W)) := isTerminalTop
    have hsurj := h W (Injective.under A) G e q w hS
    have hJ : Subsingleton ((Injective.under A).H 1) := Abelian.Ext.subsingleton_of_injective _ _ 0
    have := hJ
    have hzero : ∀ x : (Injective.under A).H 0, (Sheaf.H.δ hS 0 1 rfl) (Sheaf.H.map q 0 x) = 0 := by
      intro x
      have hex := Sheaf.H.longSequence_exact₃' hS 0 1 rfl
      have hr := hex.ab_range_eq_ker
      have hmem : (Sheaf.H.map q 0) x ∈ (AddCommGrpCat.Hom.hom (AddCommGrpCat.ofHom (Sheaf.H.map q 0))).range :=
        AddMonoidHom.mem_range.mpr ⟨x, rfl⟩
      have hker := hr ▸ hmem
      exact AddMonoidHom.mem_ker.mp hker
    have key : ∀ y : A.H 1, y = 0 := by
      intro y
      have hy : Sheaf.H.map e 1 y = 0 := Subsingleton.elim _ _
      obtain ⟨x₃, hx₃⟩ := Sheaf.H.longSequence_exact₁ hS y hy (n₀ := 0) rfl
      obtain ⟨t, ht⟩ := hsurj ((Sheaf.H.equiv₀ G hT) x₃)
      have hnat := Sheaf.H.equiv₀_naturality hT q ((Sheaf.H.equiv₀ (Injective.under A) hT).symm t)
      rw [AddEquiv.apply_symm_apply] at hnat
      have hmap : Sheaf.H.map q 0 ((Sheaf.H.equiv₀ (Injective.under A) hT).symm t) = x₃ := by
        apply (Sheaf.H.equiv₀ G hT).injective
        rw [← hnat]
        exact ht
      rw [← hx₃, ← hmap]
      exact hzero _
    exact ⟨fun y z => (key y).trans (key z).symm⟩
end N0
theorem H1_iff_surjective : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ W : Opens M, Subsingleton (Sheaf.H (restr W I) 1)) ↔ (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤)))
  := @N0.H1_iff_surjective
#print axioms H1_iff_surjective
