import Mathlib

/-! H¹-characterization target, team run E02 (platform v9.3, 4 Haiku workers, medium effort, framing S, no hints, web allowed).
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
theorem ax_term : ∀ {X : TopCat.{u}}, Nonempty (IsTerminal (⊤ : Opens X)) := by
  intro X
  exact ⟨CategoryTheory.Limits.isTerminalTop⟩
end N1
theorem ax_term : ∀ {X : TopCat.{u}}, Nonempty (IsTerminal (⊤ : Opens X))
  := @N1.ax_term
namespace N2
set_option synthInstance.maxHeartbeats 400000 in
theorem ax_env : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X), ∃ (J : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ J), Mono f ∧ Injective J := by
  intro X F
  obtain ⟨P⟩ := (EnoughInjectives.presentation (C := TopCat.Sheaf AddCommGrpCat.{u} X) F)
  exact ⟨P.J, P.f, P.mono, P.injective⟩
end N2
theorem ax_env : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X), ∃ (J : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ J), Mono f ∧ Injective J
  := @N2.ax_env
namespace N3
theorem ax_nat : ∀ {X : TopCat.{u}} (hT : IsTerminal (⊤ : Opens X)) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (q : F ⟶ G) (x : Sheaf.H F 0) (hn : (0 : ℕ) + 0 = 0), (Sheaf.H.equiv₀ G hT) (x.comp (Abelian.Ext.mk₀ q) hn) = q.hom.app (op ⊤) ((Sheaf.H.equiv₀ F hT) x) := by
  intro X hT F G q x hn
  have h1 : x.comp (Abelian.Ext.mk₀ q) hn = Sheaf.H.map q 0 x := rfl
  rw [h1]
  exact (Sheaf.H.equiv₀_naturality hT q x).symm
end N3
theorem ax_nat : ∀ {X : TopCat.{u}} (hT : IsTerminal (⊤ : Opens X)) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (q : F ⟶ G) (x : Sheaf.H F 0) (hn : (0 : ℕ) + 0 = 0), (Sheaf.H.equiv₀ G hT) (x.comp (Abelian.Ext.mk₀ q) hn) = q.hom.app (op ⊤) ((Sheaf.H.equiv₀ F hT) x)
  := @N3.ax_nat
namespace N4
theorem ax_kill : ∀ {X : TopCat.{u}} (c : TopCat.Sheaf AddCommGrpCat.{u} X) {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hS : S.ShortExact) (y : Abelian.Ext c S.X₂ 0) (hn : (0 : ℕ) + 0 = 0) (hm : (0 : ℕ) + 1 = 1), (y.comp (Abelian.Ext.mk₀ S.g) hn).comp hS.extClass hm = 0 := by
  intro X c S hS y hn hm
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero]
  rw [ShortComplex.ShortExact.comp_extClass]
  simp
end N4
theorem ax_kill : ∀ {X : TopCat.{u}} (c : TopCat.Sheaf AddCommGrpCat.{u} X) {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hS : S.ShortExact) (y : Abelian.Ext c S.X₂ 0) (hn : (0 : ℕ) + 0 = 0) (hm : (0 : ℕ) + 1 = 1), (y.comp (Abelian.Ext.mk₀ S.g) hn).comp hS.extClass hm = 0
  := @N4.ax_kill
namespace N0












theorem H1_iff_surjective : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ W : Opens M, Subsingleton (Sheaf.H (restr W I) 1)) ↔ (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) := by
  intro M I
  constructor
  · intro hH W F G i q w hS s
    have hsub := hH W
    haveI := hsub
    obtain hT : IsTerminal (⊤ : Opens ((Opens.toTopCat M).obj W)) := ax_term.some
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS ((Sheaf.H.equiv₀ G hT).symm s) rfl (Subsingleton.elim _ _)
    have hx : x₂.comp (Abelian.Ext.mk₀ q) rfl = (Sheaf.H.equiv₀ G hT).symm s := hx₂
    refine ⟨(Sheaf.H.equiv₀ F hT) x₂, ?_⟩
    rw [← ax_nat hT F G q x₂ rfl, hx]
    simp
  · intro hS W
    obtain hT : IsTerminal (⊤ : Opens ((Opens.toTopCat M).obj W)) := ax_term.some
    have hfin : ∀ x : Sheaf.H (restr W I) 1, x = 0 := by
      intro x
      obtain ⟨J, f, hmono, hinj⟩ := ax_env (restr W I)
      haveI := hinj
      have hx : x.comp (Abelian.Ext.mk₀ f) rfl = 0 := (Abelian.Ext.subsingleton_of_injective _ J 0).elim _ _
      have hSES : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) hmono inferInstance
      obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hSES x hx rfl
      obtain ⟨t, ht⟩ := hS W J (cokernel f) f (cokernel.π f) (cokernel.condition f) hSES ((Sheaf.H.equiv₀ _ hT) x₃)
      have hx₂ : ((Sheaf.H.equiv₀ J hT).symm t).comp (Abelian.Ext.mk₀ (cokernel.π f)) rfl = x₃ := by
        apply (Sheaf.H.equiv₀ (cokernel f) hT).injective
        rw [ax_nat hT J (cokernel f) (cokernel.π f) ((Sheaf.H.equiv₀ J hT).symm t) rfl]
        simpa using ht
      rw [← hx₃, ← hx₂]
      exact ax_kill _ hSES ((Sheaf.H.equiv₀ J hT).symm t) rfl rfl
    exact ⟨fun x y => (hfin x).trans (hfin y).symm⟩
end N0
theorem H1_iff_surjective : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ W : Opens M, Subsingleton (Sheaf.H (restr W I) 1)) ↔ (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤)))
  := @N0.H1_iff_surjective
#print axioms H1_iff_surjective
