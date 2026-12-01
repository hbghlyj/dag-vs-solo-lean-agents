import Mathlib

/-! H¹-characterization target, team run H02 (platform v9.3, 4 Haiku workers, medium effort, framing S, no hints, no web).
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

namespace N1
theorem H1_of_surj_into_injective : ∀ {Y : TopCat.{u}} (A J : TopCat.Sheaf AddCommGrpCat.{u} Y) [Injective J] (i : A ⟶ J) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤)) → Subsingleton (Sheaf.H A 1) := by
  intro Y A J _ i _ hs
  let hT : CategoryTheory.Limits.IsTerminal (⊤ : TopologicalSpace.Opens Y) :=
    CategoryTheory.Limits.IsTerminal.ofUniqueHom (fun U => CategoryTheory.homOfLE le_top)
      (fun U m => Subsingleton.elim _ _)
  have hSE : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance
  have hsub : Subsingleton (Sheaf.H J 1) := Abelian.Ext.subsingleton_of_injective _ _ 0
  have hall : ∀ x₁ : Sheaf.H A 1, x₁ = 0 := by
    intro x₁
    have hmap : Sheaf.H.map i 1 x₁ = 0 := Subsingleton.elim _ _
    obtain ⟨x₃, hx₃⟩ := Sheaf.H.longSequence_exact₁ hSE x₁ hmap (n₀ := 0) rfl
    have hz : Sheaf.H.δ hSE 0 1 rfl x₃ = 0 := by
      obtain ⟨t, ht⟩ := hs ((Sheaf.H.equiv₀ (cokernel i) hT) x₃)
      have hx₂ : Sheaf.H.map (cokernel.π i) 0 ((Sheaf.H.equiv₀ J hT).symm t) = x₃ := by
        apply (Sheaf.H.equiv₀ (cokernel i) hT).injective
        rw [← Sheaf.H.equiv₀_naturality hT (cokernel.π i) ((Sheaf.H.equiv₀ J hT).symm t),
          AddEquiv.apply_symm_apply]
        exact ht
      have key : ∀ (S : ShortComplex AddCommGrpCat.{u}), S.Exact → ∀ x : S.X₁,
          (ConcreteCategory.hom S.g) ((ConcreteCategory.hom S.f) x) = 0 := by
        intro S _ x
        simpa using ConcreteCategory.congr_hom S.zero x
      have hδ0 : Sheaf.H.δ hSE 0 1 rfl
          (Sheaf.H.map (cokernel.π i) 0 ((Sheaf.H.equiv₀ J hT).symm t)) = 0 :=
        key _ (Sheaf.H.longSequence_exact₃' hSE 0 1) ((Sheaf.H.equiv₀ J hT).symm t)
      rw [hx₂] at hδ0
      exact hδ0
    rw [← hx₃]
    exact hz
  exact ⟨fun a b => (hall a).trans (hall b).symm⟩
end N1
theorem H1_of_surj_into_injective : ∀ {Y : TopCat.{u}} (A J : TopCat.Sheaf AddCommGrpCat.{u} Y) [Injective J] (i : A ⟶ J) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤)) → Subsingleton (Sheaf.H A 1)
  := @N1.H1_of_surj_into_injective
namespace N0



theorem H1_iff_surjective : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ W : Opens M, Subsingleton (Sheaf.H (restr W I) 1)) ↔ (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) := by
  intro M I
  constructor
  · intro hH W F G i q w hS x₃
    let hT : CategoryTheory.Limits.IsTerminal (⊤ : TopologicalSpace.Opens ((Opens.toTopCat M).obj W)) :=
      CategoryTheory.Limits.IsTerminal.ofUniqueHom (fun U => CategoryTheory.homOfLE le_top)
        (fun U m => Subsingleton.elim _ _)
    have hδ : Sheaf.H.δ hS 0 1 rfl ((Sheaf.H.equiv₀ G hT).symm x₃) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨x₂, hx₂⟩ := Sheaf.H.longSequence_exact₃ hS ((Sheaf.H.equiv₀ G hT).symm x₃) rfl hδ
    have hx₂' : Sheaf.H.map q 0 x₂ = (Sheaf.H.equiv₀ G hT).symm x₃ := hx₂
    refine ⟨(Sheaf.H.equiv₀ F hT) x₂, ?_⟩
    rw [Sheaf.H.equiv₀_naturality hT q x₂, hx₂']
    exact (Sheaf.H.equiv₀ G hT).apply_symm_apply x₃
  · intro hsurj W
    have hSE : (ShortComplex.mk (Injective.ι (restr W I)) (cokernel.π (Injective.ι (restr W I)))
        (cokernel.condition _)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
    have hsQ := hsurj W (Injective.under (restr W I)) (cokernel (Injective.ι (restr W I)))
      (Injective.ι (restr W I)) (cokernel.π _) (cokernel.condition _) hSE
    exact H1_of_surj_into_injective (restr W I) (Injective.under (restr W I))
      (Injective.ι (restr W I)) hsQ
end N0
theorem H1_iff_surjective : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ W : Opens M, Subsingleton (Sheaf.H (restr W I) 1)) ↔ (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤)))
  := @N0.H1_iff_surjective
#print axioms H1_iff_surjective
