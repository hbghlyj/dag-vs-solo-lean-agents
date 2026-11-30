import Mathlib

/-! No-outline target, lead-with-checked-doubts comparison, run W06, without a lead (v9.1: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

open CategoryTheory Limits TopologicalSpace Opposite

universe u v w x

namespace Full

/-! ## Definitions (part of the pinned statements; reviewed before any run) -/

section Cech
variable {X : TopCat.{u}} {ι : Type*}

/-- `U_σ = U_{σ 0} ∩ ⋯ ∩ U_{σ p}` for a tuple `σ` of indices. -/
def cechInter (U : ι → Opens X) {p : ℕ} (σ : Fin (p + 1) → ι) : Opens X := ⨅ k, U (σ k)

/-- Dropping index `k` from a tuple can only enlarge the intersection. -/
theorem cechInter_le (U : ι → Opens X) {p : ℕ} (σ : Fin (p + 2) → ι) (k : Fin (p + 2)) :
    cechInter U σ ≤ cechInter U (σ ∘ k.succAbove) :=
  le_iInf fun i => iInf_le (fun j => U (σ j)) (k.succAbove i)

/-- Čech `p`-cochains of the presheaf `F` for the family `U` (all ordered tuples). -/
def CechCochain (F : TopCat.Presheaf AddCommGrpCat X) (U : ι → Opens X) (p : ℕ) : Type _ :=
  ∀ σ : Fin (p + 1) → ι, F.obj (op (cechInter U σ))

instance (F : TopCat.Presheaf AddCommGrpCat X) (U : ι → Opens X) (p : ℕ) :
    AddCommGroup (CechCochain F U p) := by
  unfold CechCochain; infer_instance

/-- The Čech differential `(dc)_σ = Σ_k (-1)^k c_{σ without k}|_{U_σ}`. -/
def cechD (F : TopCat.Presheaf AddCommGrpCat X) (U : ι → Opens X) (p : ℕ) :
    CechCochain F U p → CechCochain F U (p + 1) := fun c σ =>
  ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (cechInter_le U σ k)).op).hom (c (σ ∘ k.succAbove))

end Cech

section Restrict
variable {X : TopCat.{u}}

/-- The presheaf `V ↦ F(V ∩ U)` on `X`: the pushforward `j_*(F|_U)` along the inclusion `j : U → X`. -/
def restrictPush (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : Opens X) : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj V := F.obj (op (V.unop ⊓ U))
  map {V W} f := F.map (homOfLE (inf_le_inf_right U (leOfHom f.unop))).op
  map_id V := by
    rw [← F.map_id]; rfl
  map_comp f g := by
    rw [← F.map_comp]; rfl

/-- The unit `η : F → j_*(F|_U)`, given by restriction `F(V) → F(V ∩ U)`. -/
def unitRestrictPush (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : Opens X) : F ⟶ restrictPush F U where
  app V := F.map (homOfLE (inf_le_left : V.unop ⊓ U ≤ V.unop)).op
  naturality V W f := by
    simp only [restrictPush]
    rw [← F.map_comp, ← F.map_comp]; rfl

end Restrict


/-! ## The sheaf `j_*(F|_U)` and the unit `η : F ⟶ j_*(F|_U)` -/

section Push
variable {X : TopCat.{u}}

/-- `restrictPush F U` agrees with Mathlib's pushforward along `j : U → X` of the restriction of `F` to `U`. -/
def restrictPushIso (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : Opens X) :
    (TopCat.Presheaf.pushforward _ U.inclusion').obj (U.isOpenEmbedding.functor.op ⋙ F) ≅ restrictPush F U :=
  NatIso.ofComponents
    (fun V => F.mapIso (eqToIso (congrArg op (by
      ext x
      simp only [Topology.IsOpenEmbedding.functor, IsOpenMap.functor, Opens.map]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩
      · rintro ⟨hx, hU⟩; exact ⟨⟨x, hU⟩, hx, rfl⟩))))
    (by intros; simp only [Functor.mapIso_hom, restrictPush]; rw [← F.map_comp]; erw [← F.map_comp]; rfl)

/-- If `F` is a sheaf, so is `V ↦ F(V ∩ U)`. -/
theorem restrictPush_isSheaf (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) :
    (restrictPush F.1 U).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_iso (restrictPushIso F.1 U)
    ((TopCat.Sheaf.pushforward _ U.inclusion').obj
      ⟨U.isOpenEmbedding.functor.op ⋙ F.1, TopCat.Presheaf.isSheaf_of_isOpenEmbedding _ F.2⟩).2

/-- The sheaf `j_*(F|_U)`, where `j : U → X` is the inclusion of the open set `U`. -/
def pushRestrict (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨restrictPush F.1 U, restrictPush_isSheaf F U⟩

/-- The unit `η : F ⟶ j_*(F|_U)` as a morphism of sheaves (restriction `F(V) → F(V ∩ U)`). -/
def unitPushRestrict (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) : F ⟶ pushRestrict F U :=
  ⟨unitRestrictPush F.1 U⟩

end Push

/-! ## Čech comparison maps (assumed: Mathlib has no Čech-to-derived comparison) -/

section Comparison
variable {X : TopCat.{u}} {ι : Type v}

/-- Apply a morphism of presheaves to a Čech cochain, componentwise. -/
def cechMap {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ)
    (c : CechCochain F 𝔘 p) : CechCochain G 𝔘 p :=
  fun σ => (f.app (op (cechInter 𝔘 σ))).hom (c σ)

/-- Comparison maps from Čech cohomology of the family `𝔘` to sheaf cohomology `Hᵖ⁺¹(X, -)`:
every `(p+1)`-cocycle `c` of every sheaf `G` gives a class `map G c hc`, coboundaries give `0`,
and the classes are natural in `G`. The standard Čech-to-derived comparison of an open cover
has these properties. -/
structure CechComparison [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (𝔘 : ι → Opens X) (p : ℕ) where
  /-- The class in `Hᵖ⁺¹(X, G)` of a `(p+1)`-cocycle. -/
  map : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain G.1 𝔘 (p + 1)),
    cechD G.1 𝔘 (p + 1) c = 0 → Sheaf.H G (p + 1)
  /-- Coboundaries have class `0`. -/
  map_coboundary : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} X) (b : CechCochain G.1 𝔘 p)
    (h : cechD G.1 𝔘 (p + 1) (cechD G.1 𝔘 p b) = 0), map G (cechD G.1 𝔘 p b) h = 0
  /-- Naturality: pushing a cocycle along `f : G ⟶ G'` matches composing its class with `f`. -/
  map_natural : ∀ {G G' : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ G') (c : CechCochain G.1 𝔘 (p + 1))
    (hc : cechD G.1 𝔘 (p + 1) c = 0) (hc' : cechD G'.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0),
    map G' (cechMap f.hom 𝔘 (p + 1) c) hc' = Abelian.Ext.comp (map G c hc) (Abelian.Ext.mk₀ f) (add_zero _)

end Comparison

end Full

open Full

namespace N1
theorem cech_cons_le {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) {p : ℕ} (ω : ι)
    (τ : Fin (p + 1) → ι) : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := by
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => exact inf_le_right
  | succ j =>
    show cechInter 𝔘 τ ⊓ 𝔘 ω ≤ 𝔘 (τ j)
    exact inf_le_left.trans (iInf_le (fun i => 𝔘 (τ i)) j)

theorem cech_zero_succAbove {ι : Type v} {p : ℕ} (ω : ι) (σ : Fin (p + 1) → ι) :
    (Fin.cons ω σ : Fin (p + 2) → ι) ∘ (0 : Fin (p + 2)).succAbove = σ := by
  funext i
  simp

theorem cech_tail_succAbove {ι : Type v} {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι) (j : Fin (m + 1)) :
    (Fin.cons ω σ : Fin (m + 2) → ι) ∘ (Fin.succ j).succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem restr_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x)
      = (F.map (homOfLE (hAB.trans hBC)).op).hom x :=
  (congrArg (fun φ => φ.hom x) (F.map_comp (homOfLE hBC).op (homOfLE hAB).op)).symm

theorem cech_transport {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {m : ℕ} (c : ∀ σ : Fin (m + 1) → ι, F.obj (op (cechInter 𝔘 σ)))
    (f g : Fin (m + 1) → ι) (h : f = g) (W : Opens X) (hf : W ≤ cechInter 𝔘 f) (hg : W ≤ cechInter 𝔘 g) :
    (F.map (homOfLE hf).op).hom (c f) = (F.map (homOfLE hg).op).hom (c g) := by
  subst h
  rfl

theorem cech_key {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F 𝔘 (n + 1))
    (hc : cechD F 𝔘 (n + 1) c = 0) :
    cechMap (unitRestrictPush F (𝔘 ω)) 𝔘 (n + 1) c =
      cechD (restrictPush F (𝔘 ω)) 𝔘 n
        (fun τ => (F.map (homOfLE (cech_cons_le 𝔘 ω τ)).op).hom (c (Fin.cons ω τ))) := by
  funext σ
  have h0 : cechD F 𝔘 (n + 1) c (Fin.cons ω σ) = 0 := congrFun hc _
  simp only [cechD] at h0
  rw [Fin.sum_univ_succ] at h0
  have hR := congrArg (F.map (homOfLE (cech_cons_le 𝔘 ω σ)).op).hom h0
  simp only [map_add, map_sum, map_zsmul, map_zero] at hR
  have hT0 : (F.map (homOfLE (cech_cons_le 𝔘 ω σ)).op).hom
      ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
        (c (Fin.cons ω σ ∘ (0 : Fin (n + 2 + 1)).succAbove)))
      = (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) :=
    (restr_comp F (cech_cons_le 𝔘 ω σ) (cechInter_le 𝔘 (Fin.cons ω σ) 0) _).trans
      (cech_transport F 𝔘 c _ σ (cech_zero_succAbove ω σ) _ _ _)
  have hTj : ∀ j : Fin (n + 2), (F.map (homOfLE (cech_cons_le 𝔘 ω σ)).op).hom
      ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j))).op).hom
        (c (Fin.cons ω σ ∘ (Fin.succ j).succAbove)))
      = (F.map (homOfLE ((inf_le_inf_right _ (cechInter_le 𝔘 σ j)).trans
          (cech_cons_le 𝔘 ω (σ ∘ j.succAbove)))).op).hom
          (c (Fin.cons ω (σ ∘ j.succAbove))) := fun j =>
    (restr_comp F (cech_cons_le 𝔘 ω σ) (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j)) _).trans
      (cech_transport F 𝔘 c _ _ (cech_tail_succAbove ω σ j) _ _ _)
  have hneg : ∀ (j : Fin (n + 2)) (x : F.obj (op (cechInter 𝔘 σ ⊓ 𝔘 ω))),
      (-1 : ℤ) ^ ((Fin.succ j : Fin (n + 3)) : ℕ) • x = -((-1 : ℤ) ^ (j : ℕ) • x) := by
    intro j x
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  have hRHS : (cechD (restrictPush F (𝔘 ω)) 𝔘 n
        (fun τ => (F.map (homOfLE (cech_cons_le 𝔘 ω τ)).op).hom (c (Fin.cons ω τ)))) σ
      = ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
          (F.map (homOfLE ((inf_le_inf_right _ (cechInter_le 𝔘 σ j)).trans
            (cech_cons_le 𝔘 ω (σ ∘ j.succAbove)))).op).hom
            (c (Fin.cons ω (σ ∘ j.succAbove))) := by
    simp only [cechD]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    exact restr_comp F _ _ _
  rw [hRHS]
  simp only [hT0, hTj, Fin.val_zero, pow_zero, one_smul, hneg, Finset.sum_neg_distrib] at hR
  exact add_neg_eq_zero.mp hR

theorem cover_contract {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v}
    (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι)
    (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0)
    (hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0) :
    κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc' = 0 := by
  let B : CechCochain (restrictPush F.1 (𝔘 ω)) 𝔘 n := fun τ =>
    (F.1.map (homOfLE (cech_cons_le 𝔘 ω τ)).op).hom (c (Fin.cons ω τ))
  have key : cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n B :=
    cech_key F.1 𝔘 n ω c hc
  have hb : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n B) = 0 := by
    rw [← key]
    exact hc'
  have hcob := κ.map_coboundary (pushRestrict F (𝔘 ω)) B hb
  have gen : ∀ (x y : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (hx : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) x = 0)
      (hy : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) y = 0), x = y →
      κ.map (pushRestrict F (𝔘 ω)) x hx = κ.map (pushRestrict F (𝔘 ω)) y hy := by
    intro x y hx hy e
    subst e
    rfl
  exact (gen _ _ hc' hb key).trans hcob
end N1
theorem cover_contract : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) (hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0), κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc' = 0
  := @N1.cover_contract
namespace N2
theorem cech_unit_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (p + 1)) (hc : cechD F.1 𝔘 (p + 1) c = 0), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c) = 0 := by
  intro X ι 𝔘 p F ω c hc
  funext σ
  have key : ∑ k : Fin (p + 3), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom (c (σ ∘ k.succAbove)) = 0 := congrFun hc σ
  have nat : ∀ (A B : Opens X) (h : A ≤ B) (x : F.1.obj (op B)), ((pushRestrict F (𝔘 ω)).1.map (homOfLE h).op).hom (((unitPushRestrict F (𝔘 ω)).hom.app (op B)).hom x) =((unitPushRestrict F (𝔘 ω)).hom.app (op A)).hom ((F.1.map (homOfLE h).op).hom x) := by
    intro A B h x
    have h2 := congrArg (fun φ => φ.hom x) ((unitPushRestrict F (𝔘 ω)).hom.naturality (homOfLE h).op)
    simp only [ConcreteCategory.comp_apply] at h2
    exact h2.symm
  have h3 := congrArg (fun y => ((unitPushRestrict F (𝔘 ω)).hom.app (op (cechInter 𝔘 σ))).hom y) key
  simp only [map_sum, map_zsmul, map_zero] at h3
  simp only [cechD, cechMap, nat]
  exact h3
end N2
theorem cech_unit_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (p + 1)) (hc : cechD F.1 𝔘 (p + 1) c = 0), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c) = 0
  := @N2.cech_unit_cocycle
namespace N3
theorem ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)) (hS : S.ShortExact) (n : ℕ) (hK : Subsingleton (Sheaf.H S.X₁ (n + 2))) (y : Sheaf.H S.X₃ (n + 1)), ∃ x : Sheaf.H S.X₂ (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ S.g) (add_zero _) = y := by
  intro X _ S hS n hK y
  haveI := hK
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS y (n₁ := n + 2) rfl (Subsingleton.elim _ _)
  exact ⟨x, hx⟩
end N3
theorem ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)) (hS : S.ShortExact) (n : ℕ) (hK : Subsingleton (Sheaf.H S.X₁ (n + 2))) (y : Sheaf.H S.X₃ (n + 1)), ∃ x : Sheaf.H S.X₂ (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ S.g) (add_zero _) = y
  := @N3.ext_surj
namespace N4
theorem ext_exact : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)) (hS : S.ShortExact) (n : ℕ) (x : Sheaf.H S.X₂ (n + 1)) (hx : Abelian.Ext.comp x (Abelian.Ext.mk₀ S.g) (add_zero _) = 0), ∃ a : Sheaf.H S.X₁ (n + 1), Abelian.Ext.comp a (Abelian.Ext.mk₀ S.f) (add_zero _) = x := by
  intro X _ S hS n x hx
  exact Abelian.Ext.covariant_sequence_exact₂ _ hS x hx
end N4
theorem ext_exact : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)) (hS : S.ShortExact) (n : ℕ) (x : Sheaf.H S.X₂ (n + 1)) (hx : Abelian.Ext.comp x (Abelian.Ext.mk₀ S.g) (add_zero _) = 0), ∃ a : Sheaf.H S.X₁ (n + 1), Abelian.Ext.comp a (Abelian.Ext.mk₀ S.f) (add_zero _) = x
  := @N4.ext_exact
namespace N5
theorem ext_comp_sub : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {B C : TopCat.Sheaf AddCommGrpCat.{u} X} (n : ℕ) (x y : Sheaf.H B (n + 1)) (f : B ⟶ C), Abelian.Ext.comp (x - y) (Abelian.Ext.mk₀ f) (add_zero _) = Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero _) - Abelian.Ext.comp y (Abelian.Ext.mk₀ f) (add_zero _) := by
  intro X _ B C n x y f
  simp only [sub_eq_add_neg, Abelian.Ext.add_comp, Abelian.Ext.neg_comp]
end N5
theorem ext_comp_sub : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {B C : TopCat.Sheaf AddCommGrpCat.{u} X} (n : ℕ) (x y : Sheaf.H B (n + 1)) (f : B ⟶ C), Abelian.Ext.comp (x - y) (Abelian.Ext.mk₀ f) (add_zero _) = Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero _) - Abelian.Ext.comp y (Abelian.Ext.mk₀ f) (add_zero _)
  := @N5.ext_comp_sub
namespace N6
theorem ext_comp_assoc : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {B C D : TopCat.Sheaf AddCommGrpCat.{u} X} (n : ℕ) (x : Sheaf.H B (n + 1)) (f : B ⟶ C) (g : C ⟶ D), Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero _)) (Abelian.Ext.mk₀ g) (add_zero _) = Abelian.Ext.comp x (Abelian.Ext.mk₀ (f ≫ g)) (add_zero _) := by
  intro X _ B C D n x f g
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero x (Abelian.Ext.mk₀ f) (Abelian.Ext.mk₀ g)]
  rw [Abelian.Ext.mk₀_comp_mk₀]
end N6
theorem ext_comp_assoc : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {B C D : TopCat.Sheaf AddCommGrpCat.{u} X} (n : ℕ) (x : Sheaf.H B (n + 1)) (f : B ⟶ C) (g : C ⟶ D), Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero _)) (Abelian.Ext.mk₀ g) (add_zero _) = Abelian.Ext.comp x (Abelian.Ext.mk₀ (f ≫ g)) (add_zero _)
  := @N6.ext_comp_assoc
namespace N7
theorem ses_kernel_image : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), (ShortComplex.mk (kernel.ι (factorThruImage η)) (factorThruImage η) (kernel.condition _)).ShortExact := by
  intro X F G η
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
end N7
theorem ses_kernel_image : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), (ShortComplex.mk (kernel.ι (factorThruImage η)) (factorThruImage η) (kernel.condition _)).ShortExact
  := @N7.ses_kernel_image
namespace N8
theorem ses_image_coker : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), (ShortComplex.mk (image.ι η) (cokernel.π (image.ι η)) (cokernel.condition _)).ShortExact := by
  intro X F G η
  exact ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel (image.ι η))
end N8
theorem ses_image_coker : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), (ShortComplex.mk (image.ι η) (cokernel.π (image.ι η)) (cokernel.condition _)).ShortExact
  := @N8.ses_image_coker
namespace N9
theorem interior_frontier_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_interior.mp hx
  have hxcl : x ∈ closure (U : Set X) := (hVsub hxV).1
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hxcl V hVo hxV
  have hyint : y ∈ interior (U : Set X) := by
    rw [U.isOpen.interior_eq]
    exact hyU
  exact (hVsub hyV).2 hyint
end N9
theorem interior_frontier_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N9.interior_frontier_empty
namespace N11
theorem stalk_cokernel_zero_of_epi : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) := by
  intro X F G f x h
  have hq : Epi (cokernel.π f) := inferInstance
  have hl : TopCat.Presheaf.IsLocallySurjective (cokernel.π f).hom :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} (cokernel.π f)).mpr hq
  have hsurj : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr (((TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp hl) x)
  have hcomp : f.hom ≫ (cokernel.π f).hom = 0 :=
    congrArg (fun g => g.hom) (cokernel.condition f)
  have hmap : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom = 0 := by
    rw [← Functor.map_comp, hcomp, Functor.map_zero]
  have h0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom = 0 :=
    (cancel_epi _).1 (by rw [comp_zero]; exact hmap)
  have hid : 𝟙 _ = 0 :=
    (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom)).1 (by rw [Category.comp_id, comp_zero]; exact h0)
  exact (IsZero.iff_id_eq_zero _).mpr hid
end N11
theorem stalk_cokernel_zero_of_epi : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x)
  := @N11.stalk_cokernel_zero_of_epi
namespace N13
theorem unit_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hxU
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hxW : x ∈ V ⊓ U := ⟨hV, hxU⟩
  have key : ∀ (A B : Opens X) (hle : A ≤ B) (h : A = B) (s : F.1.obj (op A)), ∃ r : F.1.obj (op B), F.1.map (homOfLE hle).op r = s := by
    intro A B hle h s
    subst h
    exact ⟨s, by simp⟩
  have e : (V ⊓ U) ⊓ U = V ⊓ U := inf_eq_left.mpr inf_le_right
  obtain ⟨r, hr⟩ := key ((V ⊓ U) ⊓ U) (V ⊓ U) inf_le_left e ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s)
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW) r, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  have hη : (unitPushRestrict F U).hom.app (op (V ⊓ U)) r = (pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s := hr
  rw [hη]
  exact TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxW s
end N13
theorem unit_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N13.unit_stalk_epi
namespace N14
theorem stalk_zero_of_small_sections_zero : ∀ {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X) (V : Opens X), x ∈ V → (∀ W : Opens X, x ∈ W → W ≤ V → IsZero (P.obj (op W))) → IsZero (TopCat.Presheaf.stalk P x) := by
  intro X P x V hxV hz
  have hgerm : ∀ (W : Opens X) (hxW : x ∈ W), P.germ W x hxW = 0 := by
    intro W hxW
    have hW' : x ∈ W ⊓ V := ⟨hxW, hxV⟩
    rw [← TopCat.Presheaf.germ_res P (homOfLE (inf_le_left : W ⊓ V ≤ W)) x hW']
    rw [(hz (W ⊓ V) hW' inf_le_right).eq_of_src (P.germ (W ⊓ V) x hW') 0, comp_zero]
  refine (IsZero.iff_id_eq_zero _).mpr (TopCat.Presheaf.stalk_hom_ext P ?_)
  intro W hW
  rw [hgerm W hW]
  simp
end N14
theorem stalk_zero_of_small_sections_zero : ∀ {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X) (V : Opens X), x ∈ V → (∀ W : Opens X, x ∈ W → W ≤ V → IsZero (P.obj (op W))) → IsZero (TopCat.Presheaf.stalk P x)
  := @N14.stalk_zero_of_small_sections_zero
namespace N10









theorem stalk_cokernel_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∉ frontier (U : Set X)), IsZero (TopCat.Presheaf.stalk (cokernel (image.ι (unitPushRestrict F U))).1 x) := by
  intro X F U x hx
  by_cases hxU : x ∈ U
  · apply stalk_cokernel_zero_of_epi
    have hη := unit_stalk_epi F U x hxU
    have hfac : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (factorThruImage (unitPushRestrict F U)).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (image.ι (unitPushRestrict F U)).hom := by
      rw [← Functor.map_comp]
      exact congrArg (fun g => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g.hom) (image.fac (unitPushRestrict F U)).symm
    rw [hfac] at hη
    exact epi_of_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (factorThruImage (unitPushRestrict F U)).hom) _
  · have hW : IsOpen ((closure (U : Set X))ᶜ) := isClosed_closure.isOpen_compl
    have hxW : x ∈ (⟨(closure (U : Set X))ᶜ, hW⟩ : Opens X) := fun hcl => hx ⟨hcl, by rw [U.isOpen.interior_eq]; exact hxU⟩
    have hvan : ∀ W : Opens X, x ∈ W → W ≤ (⟨(closure (U : Set X))ᶜ, hW⟩ : Opens X) → IsZero ((pushRestrict F U).1.obj (op W)) := by
      intro W _ hWle
      have hbot : W ⊓ U = ⊥ := by
        refine eq_bot_iff.mpr ?_
        intro y hy
        obtain ⟨hyW, hyU⟩ := hy
        exact (hWle hyW) (subset_closure hyU)
      exact (TopCat.Sheaf.isTerminalOfEqEmpty F hbot).isZero
    have hz := stalk_zero_of_small_sections_zero (pushRestrict F U).1 x _ hxW hvan
    apply stalk_cokernel_zero_of_epi
    constructor
    intro Z g h _
    exact hz.eq_of_src g h
end N10
theorem stalk_cokernel_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∉ frontier (U : Set X)), IsZero (TopCat.Presheaf.stalk (cokernel (image.ι (unitPushRestrict F U))).1 x)
  := @N10.stalk_cokernel_zero
namespace N0






























theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hdim ι 𝔘 hcover κ F hLeray ω
  -- Step 1: the unit kills H^{n+1}(F) (cover contraction on Leray classes)
  have hzero : ∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc (cech_unit_cocycle 𝔘 n F ω c hc)]
    exact cover_contract 𝔘 n κ F ω c hc _
  -- Step 2: factor the unit as F ↠ I ↪ G
  have hfac : factorThruImage (unitPushRestrict F (𝔘 ω)) ≫ image.ι (unitPushRestrict F (𝔘 ω)) = unitPushRestrict F (𝔘 ω) := image.fac _
  -- Step 3: H^{n+1}(I) → H^{n+1}(G) is zero (surjectivity F ↠ I, using H^{n+2}(kernel) = 0)
  have hI : ∀ a : Sheaf.H (image (unitPushRestrict F (𝔘 ω))) (n + 1), Abelian.Ext.comp a (Abelian.Ext.mk₀ (image.ι (unitPushRestrict F (𝔘 ω)))) (add_zero _) = 0 := by
    intro a
    obtain ⟨x, hx⟩ := ext_surj _ (ses_kernel_image (unitPushRestrict F (𝔘 ω))) n (h2 _) a
    have hx' : Abelian.Ext.comp x (Abelian.Ext.mk₀ (factorThruImage (unitPushRestrict F (𝔘 ω)))) (add_zero _) = a := hx
    rw [← hx', ext_comp_assoc, hfac]
    exact hzero x
  -- Step 4: H^{n+1}(Q) is subsingleton for Q = coker(I ↪ G), by the dimension hypothesis on frontier(U)
  have hQ : Subsingleton (Sheaf.H (cokernel (image.ι (unitPushRestrict F (𝔘 ω)))) (n + 1)) :=
    hdim (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (interior_frontier_empty (𝔘 ω)) _
      (fun x hx => stalk_cokernel_zero F (𝔘 ω) x hx)
  -- Step 5: H^{n+1}(G) injects into H^{n+1}(Q), whose kernel is the image of H^{n+1}(I) = 0
  refine ⟨fun x y => ?_⟩
  haveI := hQ
  have hq : Abelian.Ext.comp x (Abelian.Ext.mk₀ (cokernel.π (image.ι (unitPushRestrict F (𝔘 ω))))) (add_zero _) = Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π (image.ι (unitPushRestrict F (𝔘 ω))))) (add_zero _) := Subsingleton.elim _ _
  have hdiff : Abelian.Ext.comp (x - y) (Abelian.Ext.mk₀ (cokernel.π (image.ι (unitPushRestrict F (𝔘 ω))))) (add_zero _) = 0 := by
    rw [ext_comp_sub, hq, sub_self]
  obtain ⟨a, ha⟩ := ext_exact _ (ses_image_coker (unitPushRestrict F (𝔘 ω))) n (x - y) hdiff
  have ha' : Abelian.Ext.comp a (Abelian.Ext.mk₀ (image.ι (unitPushRestrict F (𝔘 ω)))) (add_zero _) = x - y := ha
  have hxy : x - y = 0 := by
    rw [← ha']
    exact hI a
  exact sub_eq_zero.mp hxy
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
