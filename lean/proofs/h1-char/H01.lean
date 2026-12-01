import Mathlib

/-! H¹-characterization target, team run H01 (platform v9.3, 4 Haiku workers, medium effort, framing S, no hints, no web).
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
theorem lift_of_H1 : ∀ {Y : TopCat.{u}} {I F G : TopCat.Sheaf AddCommGrpCat.{u} Y}, Subsingleton (Sheaf.H I 1) → ∀ (i : I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤)) := by
  intro Y I F G hH i q w hS s
  let hT : IsTerminal (⊤ : Opens Y) :=
    IsTerminal.ofUniqueHom (fun U => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  have hδ : (Sheaf.H.δ hS 0 1 rfl) ((Sheaf.H.equiv₀ G hT).symm s) = 0 :=
    @Subsingleton.elim _ hH _ _
  obtain ⟨x₂, hx₂⟩ := Sheaf.H.longSequence_exact₃ hS ((Sheaf.H.equiv₀ G hT).symm s) rfl hδ
  have hx₂' : Sheaf.H.map q 0 x₂ = (Sheaf.H.equiv₀ G hT).symm s := hx₂
  refine ⟨(Sheaf.H.equiv₀ F hT) x₂, ?_⟩
  have h1 := Sheaf.H.equiv₀_naturality hT q x₂
  rw [hx₂', AddEquiv.apply_symm_apply] at h1
  exact h1
end N1
theorem lift_of_H1 : ∀ {Y : TopCat.{u}} {I F G : TopCat.Sheaf AddCommGrpCat.{u} Y}, Subsingleton (Sheaf.H I 1) → ∀ (i : I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))
  := @N1.lift_of_H1
namespace N2
theorem H1_of_surj : ∀ {Y : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} Y), (∀ (F G : TopCat.Sheaf AddCommGrpCat.{u} Y) (i : I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → Subsingleton (Sheaf.H I 1) := by
  intro Y I hsurj
  have R : InjectiveResolution I := InjectiveResolution.of I
  refine ⟨fun a b => ?_⟩
  suffices hz : ∀ c : Sheaf.H I 1, c = 0 from (hz a).trans (hz b).symm
  intro c
  obtain ⟨f, hf, rfl⟩ := R.extMk_surjective c 2 rfl
  refine (R.extMk_eq_zero_iff f 2 rfl hf 0 rfl).2 ?_
  have hz0 : R.ι.f 0 ≫ R.cocomplex.d 0 1 = 0 := by
    rw [R.ι.comm 0 1]
    exact zero_comp
  have hmono : Mono (R.ι.f 0) := by infer_instance
  have hSES : (ShortComplex.mk (R.ι.f 0) (cokernel.π (R.ι.f 0)) (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) hmono inferInstance
  have hsurj' := hsurj _ _ (R.ι.f 0) (cokernel.π (R.ι.f 0)) (cokernel.condition _) hSES
  let h : cokernel (R.ι.f 0) ⟶ R.cocomplex.X 1 := cokernel.desc _ _ hz0
  have hd01 : cokernel.π (R.ι.f 0) ≫ h = R.cocomplex.d 0 1 := cokernel.π_desc _ _ _
  have hh : h ≫ R.cocomplex.d 1 2 = 0 := by
    apply (cancel_epi (cokernel.π (R.ι.f 0))).1
    rw [comp_zero, ← Category.assoc, hd01, R.cocomplex.d_comp_d 0 1 2]
  have hS0 : (ShortComplex.mk (R.ι.f 0) (R.cocomplex.d 0 1) hz0).Exact := R.exact₀
  have : Mono h := hS0.mono_cokernelDesc
  have hS0' : (ShortComplex.mk (R.cocomplex.d 0 1) (R.cocomplex.d 1 2) (R.cocomplex.d_comp_d 0 1 2)).Exact :=
    R.exact_succ 0
  let φ : ShortComplex.mk (R.cocomplex.d 0 1) (R.cocomplex.d 1 2) (R.cocomplex.d_comp_d 0 1 2) ⟶
      ShortComplex.mk h (R.cocomplex.d 1 2) hh :=
    ShortComplex.homMk (cokernel.π (R.ι.f 0)) (𝟙 _) (𝟙 _)
      (by simpa using hd01) (by simp)
  have e1 : Epi φ.τ₁ := by
    show Epi (cokernel.π (R.ι.f 0)); infer_instance
  have e2 : IsIso φ.τ₂ := by
    show IsIso (𝟙 (R.cocomplex.X 1)); infer_instance
  have e3 : Mono φ.τ₃ := by
    show Mono (𝟙 (R.cocomplex.X 2)); infer_instance
  have hS1 : (ShortComplex.mk h (R.cocomplex.d 1 2) hh).Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 hS0'
  have hlift_f := hS1.lift_f f hf
  have hx : ∃ x, x ≫ cokernel.π (R.ι.f 0) = hS1.lift f hf := by
    let hT : IsTerminal (⊤ : Opens Y) := IsTerminal.ofUniqueHom (fun W => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
    let adj := constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat.{u} hT
    let s0 := adj.homEquiv _ _ (hS1.lift f hf)
    obtain ⟨t, ht⟩ := hsurj' (s0 (ULift.up (1 : ℤ)))
    let ψ : ULift.{u, 0} ℤ →+ ((sheafSections (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj (op ⊤)).obj (R.cocomplex.X 0) :=
      AddMonoidHom.mk' (fun n : ULift.{u, 0} ℤ => n.down • t) (fun a b => by simp [add_smul])
    refine ⟨adj.homEquiv _ _ |>.symm (AddCommGrpCat.ofHom ψ), ?_⟩
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    ext ⟨k⟩
    have hk : (ULift.up k : ULift.{u, 0} ℤ) = k • ULift.up (1 : ℤ) := by
      apply ULift.ext; simp
    rw [hk]
    simp only [AddMonoidHom.comp_apply, map_zsmul]
    congr 1
    rw [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom, AddMonoidHom.mk'_apply]
    rw [show (ULift.up.{u, 0} (1:ℤ)).down = 1 from rfl, one_smul]
    exact ht
  obtain ⟨x, hx⟩ := hx
  refine ⟨x, ?_⟩
  rw [← hd01, ← Category.assoc, hx]
  exact hlift_f
end N2
theorem H1_of_surj : ∀ {Y : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} Y), (∀ (F G : TopCat.Sheaf AddCommGrpCat.{u} Y) (i : I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → Subsingleton (Sheaf.H I 1)
  := @N2.H1_of_surj
namespace N0






theorem H1_iff_surjective : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ W : Opens M, Subsingleton (Sheaf.H (restr W I) 1)) ↔ (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) := by
  intro M I
  constructor
  · intro H W F G i q w hS
    exact lift_of_H1 (H W) i q w hS
  · intro H W
    exact H1_of_surj (restr W I) (H W)
end N0
theorem H1_iff_surjective : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ W : Opens M, Subsingleton (Sheaf.H (restr W I) 1)) ↔ (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤)))
  := @N0.H1_iff_surjective
#print axioms H1_iff_surjective
