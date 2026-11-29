import Mathlib

/-! Effort round (xhigh effort (inherited) with Anthropic's stop rule, true-record framing), team run ST4: assembled final proof of the full goal from scratch (no pilot lemmas).
    Checked on AXLE (Lean 4.36.0 with Mathlib); AXLE adds only the `import Mathlib` line above. -/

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

namespace N5
theorem ses_kernel_image : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G),
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by apply (cancel_mono (Abelian.image.ι f)).1; simp)).ShortExact := by
  intro X F G f
  have h : CategoryTheory.Limits.kernelSubobject (Abelian.factorThruImage f) =
      CategoryTheory.Limits.kernelSubobject f := by
    have := CategoryTheory.Limits.kernelSubobject_comp_mono (Abelian.factorThruImage f) (Abelian.image.ι f)
    simpa [Abelian.image.fac] using this.symm
  apply ShortComplex.ShortExact.mk'
  · rw [ShortComplex.exact_iff_image_eq_kernel]
    show CategoryTheory.Limits.imageSubobject (kernel.ι f) =
      CategoryTheory.Limits.kernelSubobject (Abelian.factorThruImage f)
    rw [CategoryTheory.Limits.imageSubobject_mono, h]
  · exact inferInstance
  · exact inferInstance
end N5
theorem ses_kernel_image : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G),
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by apply (cancel_mono (Abelian.image.ι f)).1; simp)).ShortExact
  := @N5.ses_kernel_image
namespace N6
theorem ses_image_cokernel : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G),
    (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (by simp)).ShortExact := by
  intro X F G f
  apply ShortComplex.ShortExact.mk'
  · rw [ShortComplex.exact_iff_image_eq_kernel]
    show CategoryTheory.Limits.imageSubobject (Abelian.image.ι f) =
      CategoryTheory.Limits.kernelSubobject (cokernel.π f)
    rw [CategoryTheory.Limits.imageSubobject_mono]
  · exact inferInstance
  · exact inferInstance
end N6
theorem ses_image_cokernel : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G),
    (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (by simp)).ShortExact
  := @N6.ses_image_cokernel
namespace N1









theorem stepA_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G), Subsingleton (Sheaf.H (cokernel f) (n + 1)) → Subsingleton (Sheaf.H (kernel f) (n + 2)) → ∀ y : Sheaf.H G (n + 1), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero (n + 1)) = y := by
  intro X _ n F G f hC hK y
  have z1 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    apply (cancel_mono (Abelian.image.ι f)).1
    simp
  have z2 : Abelian.image.ι f ≫ cokernel.π f = 0 := by simp
  have hS1 := ses_kernel_image f
  have hS2 := ses_image_cokernel f
  obtain ⟨x1, hx1⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 y (@Subsingleton.elim _ hC _ _)
  obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 x1 rfl (@Subsingleton.elim _ hK _ _)
  have hx1' : x1.comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero _) = y := hx1
  have hx2' : x2.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero _) = x1 := hx2
  have hpj : Abelian.Ext.mk₀ f = (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp
      (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  refine ⟨x2, ?_⟩
  rw [hpj, ← Abelian.Ext.comp_assoc, hx2', hx1']
  all_goals rfl
end N1
theorem stepA_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G),
    Subsingleton (Sheaf.H (cokernel f) (n + 1)) → Subsingleton (Sheaf.H (kernel f) (n + 2)) →
    ∀ y : Sheaf.H G (n + 1), ∃ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero (n + 1)) = y
  := @N1.stepA_surj
namespace N2
lemma cechInter_cons_eq {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) (ω : ι) {p : ℕ}
    (τ : Fin (p + 1) → ι) :
    cechInter U (Fin.cons ω τ : Fin (p + 2) → ι) = U ω ⊓ cechInter U τ := by
  unfold cechInter
  apply le_antisymm
  · refine le_inf ((iInf_le _ 0).trans (by simp)) (le_iInf fun k => ?_)
    exact (iInf_le _ k.succ).trans (by simp)
  · refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => exact inf_le_left.trans (by simp)
    | succ j => exact (inf_le_right.trans (iInf_le _ j)).trans (by simp)

lemma le_cons_inf {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) (ω : ι) {p : ℕ}
    (τ : Fin (p + 1) → ι) :
    cechInter U τ ⊓ U ω ≤ cechInter U (Fin.cons ω τ : Fin (p + 2) → ι) :=
  le_of_eq (by rw [cechInter_cons_eq, inf_comm])

lemma cons_comp_succAbove_succ {ι : Type v} {p : ℕ} (ω : ι) (σ : Fin (p + 1) → ι) (j : Fin (p + 1)) :
    (Fin.cons ω σ : Fin (p + 2) → ι) ∘ (Fin.succ j).succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [Fin.succAbove, Fin.lt_def]
  | succ i => simp [Fin.succ_succAbove_succ]

lemma res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x)
      = (F.map (homOfLE (hAB.trans hBC)).op).hom x :=
  (congrArg (fun φ => φ.hom x) (F.map_comp (homOfLE hBC).op (homOfLE hAB).op)).symm

lemma cech_res_congr {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X)
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) {p : ℕ} (c : CechCochain F 𝔘 p) (A : Opens X)
    {f g : Fin (p + 1) → ι} (e : f = g) (hf : A ≤ cechInter 𝔘 f) (hg : A ≤ cechInter 𝔘 g) :
    (F.map (homOfLE hf).op).hom (c f) = (F.map (homOfLE hg).op).hom (c g) := by
  subst e
  rfl

lemma unit_nat {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    {A B : Opens X} (h : A ≤ B) (x : F.1.obj (op B)) :
    ((unitPushRestrict F U).hom.app (op A)).hom ((F.1.map (homOfLE h).op).hom x)
      = ((pushRestrict F U).1.map (homOfLE h).op).hom (((unitPushRestrict F U).hom.app (op B)).hom x) :=
  congrArg (fun φ => φ.hom x) ((unitPushRestrict F U).hom.naturality (homOfLE h).op)

lemma cechMap_zero {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) : cechMap f 𝔘 p 0 = 0 := by
  funext σ
  exact map_zero _
lemma cechD_cechMap_unit {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : Opens X) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 p) :
    cechD (pushRestrict F U).1 𝔘 p (cechMap (unitPushRestrict F U).hom 𝔘 p c)
      = cechMap (unitPushRestrict F U).hom 𝔘 (p + 1) (cechD F.1 𝔘 p c) := by
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (unit_nat F U _ _).symm

lemma cech_expand {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ)
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (c : CechCochain F 𝔘 (n + 1))
    (hc : cechD F 𝔘 (n + 1) c = 0) (σ : Fin (n + 2) → ι) (A : Opens X)
    (hA : A ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι)) (hσ : A ≤ cechInter 𝔘 σ)
    (hj : ∀ j : Fin (n + 2), A ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ j.succAbove) : Fin (n + 2) → ι)) :
    (F.map (homOfLE hσ).op).hom (c σ)
      = ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (F.map (homOfLE (hj j)).op).hom (c (Fin.cons ω (σ ∘ j.succAbove))) := by
  have hk : (∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) k)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ k.succAbove))) = 0 := congrFun hc _
  rw [Fin.sum_univ_succ] at hk
  have hk2 := congrArg (fun x => (F.map (homOfLE hA).op).hom x) hk
  have e0 : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext i
    simp [Fin.succAbove_zero]
  have hT0 : (F.map (homOfLE hA).op).hom
      ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove)))
      = (F.map (homOfLE hσ).op).hom (c σ) := by
    rw [res_comp]
    exact cech_res_congr 𝔘 F c A e0 _ _
  have hTj : ∀ j : Fin (n + 2), (F.map (homOfLE hA).op).hom
      ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) (Fin.succ j))).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ j).succAbove)))
      = (F.map (homOfLE (hj j)).op).hom (c (Fin.cons ω (σ ∘ j.succAbove))) := by
    intro j
    rw [res_comp]
    exact cech_res_congr 𝔘 F c A (cons_comp_succAbove_succ ω σ j) _ _
  simp only [map_add, map_sum, map_zero, map_zsmul] at hk2
  simp only [Fin.val_zero, pow_zero, one_smul, hT0, hTj] at hk2
  have hs : ∀ j : Fin (n + 2), ((-1 : ℤ) ^ ((Fin.succ j : Fin (n + 3)) : ℕ)) = -((-1 : ℤ) ^ (j : ℕ)) :=
    fun j => by rw [Fin.val_succ, pow_succ, mul_neg_one]
  simp only [hs, neg_smul, Finset.sum_neg_distrib] at hk2
  rw [← sub_eq_add_neg, sub_eq_zero] at hk2
  exact hk2
theorem unit_comp_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ ι n 𝔘 κ F hLeray ω x
  obtain ⟨c, hc, rfl⟩ := hLeray x
  have hcc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [cechD_cechMap_unit, hc, cechMap_zero]
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hcc]
  obtain ⟨b, hb⟩ : ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
        = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
    refine ⟨fun τ => (F.1.map (homOfLE (le_cons_inf 𝔘 ω τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
    funext σ
    refine (cech_expand 𝔘 ω n F.1 c hc σ (cechInter 𝔘 σ ⊓ 𝔘 ω) (le_cons_inf 𝔘 ω σ) inf_le_left
      (fun k => (inf_le_inf_right _ (cechInter_le 𝔘 σ k)).trans (le_cons_inf 𝔘 ω _))).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact (res_comp F.1 (inf_le_inf_right _ (cechInter_le 𝔘 σ k)) (le_cons_inf 𝔘 ω _) _).symm
  have gen : ∀ (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0),
      d = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) d hd = 0 := by
    rintro d hd rfl
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b _
  exact gen _ hcc hb
end N2
theorem unit_comp_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v}
    (n : ℕ) (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X),
    (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι) (x : Sheaf.H F (n + 1)),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N2.unit_comp_zero
namespace N3
open CategoryTheory Limits TopologicalSpace Opposite

/-- Membership in an intersection of opens. -/
lemma mem_inf_opens {X : TopCat.{u}} {V U : Opens X} {x : X} (h1 : x ∈ V) (h2 : x ∈ U) :
    x ∈ V ⊓ U :=
  (Set.mem_inter h1 h2 : x ∈ (V : Set X) ∩ (U : Set X))

/-- Sections of a sheaf on the empty open set are zero. -/
lemma sec_bot_eq_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (W : Opens X)
    (hW : W = ⊥) (a : ToType (F.1.obj (op W))) : a = 0 := by
  let φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op W) :=
    AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ULift.{u} ℤ => n.down • a)
      (fun m n => by simp [add_smul]))
  have h := (TopCat.Sheaf.isTerminalOfEqEmpty F hW).hom_ext φ 0
  have h1 := ConcreteCategory.congr_hom h ⟨1⟩
  simpa [φ, AddCommGrpCat.hom_ofHom] using h1

/-- An epimorphism of sheaves is surjective on stalks. -/
lemma stalk_surj_of_epi {X : TopCat.{u}} {G Y : TopCat.Sheaf AddCommGrpCat.{u} X}
    (π : G ⟶ Y) [Epi π] (x : X) :
    Function.Surjective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom)) := by
  intro t
  have hls : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) π.hom :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} π).2 inferInstance
  obtain ⟨V, m, s, hs⟩ := TopCat.Presheaf.exists_germ_eq Y.1 t
  have hmem := hls.imageSieve_mem s
  obtain ⟨W, f, hf, hxW⟩ := (Opens.mem_grothendieckTopology X).1 hmem x m
  obtain ⟨t', ht'⟩ := hf
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ G.1 W x hxW) t', ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, ht', ← hs]
  exact ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res Y.1 f x hxW) s

/-- The unit F -> j_*(F|_U) is surjective on stalks at points of U. -/
lemma unit_stalk_surj {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hx : x ∈ U) :
    Function.Surjective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro g
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 g
  let s' : ToType (F.1.obj (op (V ⊓ U))) := s
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x (mem_inf_opens m hx)) s', ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  have hres := ConcreteCategory.congr_hom
    (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x
      (mem_inf_opens m hx)) s
  simp only [ConcreteCategory.comp_apply] at hres
  have e : ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op (V ⊓ U))) s' =
      ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) s := rfl
  rw [e]
  exact hres

/-- The composite F -> j_*(F|_U) -> cokernel is zero on sections. -/
lemma comp_pi_zero {X : TopCat.{u}} {F : TopCat.Sheaf AddCommGrpCat.{u} X} {U V : Opens X}
    (s : ToType (F.1.obj (op V))) :
    ConcreteCategory.hom ((cokernel.π (unitPushRestrict F U)).hom.app (op V))
      (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op V)) s) = 0 := by
  have h := congrArg (fun φ : F ⟶ cokernel (unitPushRestrict F U) =>
    ConcreteCategory.hom (φ.hom.app (op V)) s) (cokernel.condition (unitPushRestrict F U))
  exact h.trans (by simp)

/-- Stalks of j_*(F|_U) vanish at points outside the closure of U. -/
lemma stalk_pushRestrict_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : Opens X) (x : X) (hxcl : x ∉ closure (U : Set X))
    (g : ToType (TopCat.Presheaf.stalk (pushRestrict F U).1 x)) : g = 0 := by
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 g
  let O : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxO : x ∈ V ⊓ O := mem_inf_opens m hxcl
  have hbot : (V ⊓ O) ⊓ U = ⊥ := by
    ext y
    constructor
    · rintro ⟨⟨_, hyO⟩, hyU⟩
      exact absurd (subset_closure hyU) hyO
    · intro h
      simp at h
  have hz : ConcreteCategory.hom ((pushRestrict F U).1.map
      (homOfLE (inf_le_left : V ⊓ O ≤ V)).op) s = 0 :=
    sec_bot_eq_zero F ((V ⊓ O) ⊓ U) hbot _
  have h2 := ConcreteCategory.congr_hom
    (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ O ≤ V)) x hxO) s
  simp only [ConcreteCategory.comp_apply] at h2
  rw [← h2, hz]
  simp

theorem cokernel_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hsub : ∀ c : ToType (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x), c = 0 := by
    intro c
    obtain ⟨g, rfl⟩ := stalk_surj_of_epi (cokernel.π (unitPushRestrict F U)) x c
    by_cases hxU : x ∈ U
    · obtain ⟨f, rfl⟩ := unit_stalk_surj F U x hxU g
      obtain ⟨W, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 f
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply,
        comp_pi_zero, map_zero]
    · have hxcl : x ∉ closure (U : Set X) :=
        fun h => hx ⟨h, by rw [U.isOpen.interior_eq]; exact hxU⟩
      rw [stalk_pushRestrict_zero F U x hxcl g]
      exact map_zero _
  have : Subsingleton (ToType (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)) :=
    ⟨fun a b => by rw [hsub a, hsub b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N3
theorem cokernel_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N3.cokernel_stalk_zero
namespace N4
theorem frontier_open_interior : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  constructor
  · intro hx
    have hxf : x ∈ frontier (U : Set X) := interior_subset hx
    have hcl : x ∈ closure (U : Set X) := hxf.1
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hcl _ isOpen_interior hx
    have hyf : y ∈ frontier (U : Set X) := interior_subset hyV
    exact hyf.2 (by rw [U.isOpen.interior_eq]; exact hyU)
  · intro h
    simp at h
end N4
theorem frontier_open_interior : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N4.frontier_open_interior
namespace N0




















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hdim ι 𝔘 hcov κ F hLeray ω
  have hC : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hdim (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (frontier_open_interior (𝔘 ω)) _
      (cokernel_stalk_zero F (𝔘 ω))
  have hK : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 2)) := h2 _
  have hsurj := stepA_surj n (unitPushRestrict F (𝔘 ω)) hC hK
  have hzero := unit_comp_zero n 𝔘 κ F hLeray ω
  refine ⟨fun a b => ?_⟩
  obtain ⟨xa, rfl⟩ := hsurj a
  obtain ⟨xb, rfl⟩ := hsurj b
  rw [hzero xa, hzero xb]
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
