import Mathlib

/-! Framing experiment, wave 2, solo run ES2: assembled final proof of the full goal from scratch (no pilot lemmas).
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

namespace N0
open CategoryTheory Limits
open Full

namespace ES2c

universe u' v'

variable {C : Type u'} [Category.{v'} C] [Abelian C] [HasExt C]

theorem comp_eq_zero_of_factor {W A B : C} (f : A ⟶ B) (k : W ⟶ A)
    (hk : k ≫ Abelian.factorThruImage f = 0) : k ≫ f = 0 := by
  rw [← Abelian.image.fac f, ← Category.assoc, hk, zero_comp]

theorem exact_ker_image {A B : C} (f : A ⟶ B) :
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac,
        kernel.condition, zero_comp])).Exact := by
  refine ShortComplex.exact_of_f_is_kernel _
    (Fork.IsLimit.mk _ (fun s => kernel.lift f s.ι (comp_eq_zero_of_factor f s.ι (by simpa using s.condition)))
      (fun s => by simp) (fun s m hm => ?_))
  rw [← cancel_mono (kernel.ι f)]
  simpa using hm

theorem surj_of_sub {A B : C} (f : A ⟶ B) (Z : C) (n : ℕ)
    (hC : Subsingleton (Abelian.Ext Z (cokernel f) n))
    (hK : Subsingleton (Abelian.Ext Z (kernel f) (n + 1)))
    (y : Abelian.Ext Z B n) :
    ∃ x : Abelian.Ext Z A n, x.comp (Abelian.Ext.mk₀ f) (add_zero n) = y := by
  have h1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac,
        kernel.condition, zero_comp])).ShortExact :=
    ShortComplex.ShortExact.mk' (exact_ker_image f) inferInstance inferInstance
  have h2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
      (kernel.condition (cokernel.π f))).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z h2 y (Subsingleton.elim _ _)
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ Z h1 x₁ rfl (Subsingleton.elim _ _)
  refine ⟨x₂, ?_⟩
  have hf : Abelian.Ext.mk₀ f = (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp
      (Abelian.Ext.mk₀ (Abelian.image.ι f)) (Nat.zero_add 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  rw [hf, ← Abelian.Ext.comp_assoc x₂ (Abelian.Ext.mk₀ (Abelian.factorThruImage f))
    (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero n) (Nat.zero_add 0) (by simp), hx₂]
  exact hx₁




variable {X : TopCat.{u}} {ι : Type v}

theorem cechInter_inf_le_cons (𝔘 : ι → Opens X) (ω : ι) {n : ℕ} (σ : Fin (n + 1) → ι) :
    cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (n + 2) → ι) := by
  unfold cechInter
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => simp
  | succ j => simpa using inf_le_left.trans (iInf_le _ j)

theorem cons_comp_succAbove_succ (ω : ι) {n : ℕ} (σ : Fin (n + 1) → ι) (j : Fin (n + 1)) :
    (Fin.cons ω σ : Fin (n + 2) → ι) ∘ (Fin.succ j).succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [Fin.succAbove, Fin.lt_def]
  | succ i => simp [Fin.succ_succAbove_succ]

theorem res_comp (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B D : Opens X} (h1 : A ≤ B)
    (h2 : B ≤ D) (x : F.obj (op D)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) =
      (F.map (homOfLE (h1.trans h2)).op).hom x := by
  show (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x = _
  rw [← F.map_comp]
  rfl

theorem zsmul_neg_one_pow_succ {A : Type*} [AddCommGroup A] (j : ℕ) (Q : A) :
    ((-1 : ℤ) ^ (j + 1)) • Q = -(((-1 : ℤ) ^ j) • Q) := by
  rw [pow_succ, mul_neg_one, neg_zsmul]

theorem cech_transport (F : TopCat.Presheaf AddCommGrpCat.{u} X) {p : ℕ} (𝔘 : ι → Opens X)
    (c : CechCochain F 𝔘 p) {ψ ψ' : Fin (p + 1) → ι} (h : ψ = ψ') {A : Opens X}
    (hA : A ≤ cechInter 𝔘 ψ) (hA' : A ≤ cechInter 𝔘 ψ') :
    (F.map (homOfLE hA).op).hom (c ψ) = (F.map (homOfLE hA').op).hom (c ψ') := by
  subst h
  rfl

theorem cech_term_succ (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (c : CechCochain F 𝔘 (n + 1)) (σ : Fin (n + 2) → ι) (j : Fin (n + 2)) :
    (F.map (homOfLE (cechInter_inf_le_cons 𝔘 ω σ)).op).hom
        ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) (Fin.succ j))).op).hom
          (c (Fin.cons ω σ ∘ (Fin.succ j).succAbove))) =
      (F.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)).trans
          (cechInter_inf_le_cons 𝔘 ω (σ ∘ j.succAbove)))).op).hom
        (c (Fin.cons ω (σ ∘ j.succAbove))) := by
  rw [res_comp]
  exact cech_transport F 𝔘 c (cons_comp_succAbove_succ ω σ j) _ _

theorem cech_term_zero (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (c : CechCochain F 𝔘 (n + 1)) (σ : Fin (n + 2) → ι) :
    (F.map (homOfLE (cechInter_inf_le_cons 𝔘 ω σ)).op).hom
        ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
          (c (Fin.cons ω σ ∘ (0 : Fin (n + 3)).succAbove))) =
      (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
  rw [res_comp]
  have e0 : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext i
    simp [Fin.zero_succAbove]
  exact cech_transport F 𝔘 c e0 _ _

theorem gmap_b (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (c : CechCochain F 𝔘 (n + 1)) (σ : Fin (n + 2) → ι) (j : Fin (n + 2)) :
    ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 σ j)).op).hom
        ((F.map (homOfLE (cechInter_inf_le_cons 𝔘 ω (σ ∘ j.succAbove))).op).hom
          (c (Fin.cons ω (σ ∘ j.succAbove)))) =
      (F.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)).trans
          (cechInter_inf_le_cons 𝔘 ω (σ ∘ j.succAbove)))).op).hom
        (c (Fin.cons ω (σ ∘ j.succAbove))) := by
  exact res_comp F _ _ _

theorem unit_cech_coboundary (𝔘 : ι → Opens X) (ω : ι) (n : ℕ)
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (c : CechCochain F 𝔘 (n + 1))
    (hc : cechD F 𝔘 (n + 1) c = 0) :
    cechMap (unitRestrictPush F (𝔘 ω)) 𝔘 (n + 1) c =
      cechD (restrictPush F (𝔘 ω)) 𝔘 n
        (fun σ => (F.map (homOfLE (cechInter_inf_le_cons 𝔘 ω σ)).op).hom (c (Fin.cons ω σ))) := by
  funext σ
  show (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) = _
  have hc' := congrFun hc (Fin.cons ω σ)
  have hT := congrArg (F.map (homOfLE (cechInter_inf_le_cons 𝔘 ω σ)).op).hom hc'
  unfold cechD at hT ⊢
  rw [Fin.sum_univ_succ] at hT
  have h0 : ((0 : CechCochain F 𝔘 (n + 2)) (Fin.cons ω σ)) = 0 := rfl
  rw [h0, map_zero] at hT
  simp only [map_add, map_sum, map_zsmul, Fin.val_zero, pow_zero, one_zsmul] at hT
  rw [cech_term_zero F 𝔘 ω c σ] at hT
  simp only [cech_term_succ F 𝔘 ω c σ, Fin.val_succ, zsmul_neg_one_pow_succ,
    Finset.sum_neg_distrib] at hT
  simp only [gmap_b F 𝔘 ω c σ]
  have hT' := hT
  rw [← sub_eq_add_neg] at hT'
  exact sub_eq_zero.mp hT'


theorem interior_frontier_of_isOpen' {Y : Type*} [TopologicalSpace Y] {U : Set Y} (hU : IsOpen U) :
    interior (frontier U) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1
    (frontier_subset_closure (interior_subset hx)) (interior (frontier U)) isOpen_interior hx
  have h := hU.inter_frontier_eq
  have hy : y ∈ U ∩ frontier U := ⟨hyU, interior_subset hyV⟩
  rw [h] at hy
  exact hy

theorem cechD_cechMap {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p) :
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  have hnat : ∀ (A B : Opens X) (h : A ≤ B) (x : F.obj (op B)),
      (f.app (op A)).hom ((F.map (homOfLE h).op).hom x) =
        (G.map (homOfLE h).op).hom ((f.app (op B)).hom x) := by
    intro A B h x
    exact congrArg (fun g => AddCommGrpCat.Hom.hom g x) (f.naturality (homOfLE h).op)
  funext σ
  simp only [cechD, cechMap]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, hnat]

theorem stalk_coker_isZero (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (x : X) (hx : x ∉ frontier (U : Set X)) :
    IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  let Gp : TopCat.Presheaf AddCommGrpCat.{u} X := (pushRestrict F U).1
  let Cp : TopCat.Presheaf AddCommGrpCat.{u} X := (cokernel (unitPushRestrict F U)).1
  let Fp : TopCat.Presheaf AddCommGrpCat.{u} X := F.1
  let η : Fp ⟶ Gp := (unitPushRestrict F U).hom
  let π : Gp ⟶ Cp := (cokernel.π (unitPushRestrict F U)).hom
  have hU : IsOpen (U : Set X) := U.isOpen
  have hloc : TopCat.Presheaf.IsLocallySurjective π :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat
      (cokernel.π (unitPushRestrict F U))).2 inferInstance
  have hπs := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks π).1 hloc x
  have hzero : ∀ (V : Opens X) (m : Fp.obj (op V)),
      ConcreteCategory.hom (π.app (op V)) (ConcreteCategory.hom (η.app (op V)) m) = 0 := by
    intro V m
    have h2 := congrArg (fun φ : F ⟶ cokernel (unitPushRestrict F U) => φ.hom)
      (cokernel.condition (unitPushRestrict F U))
    have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app h2 (op V)) m
    exact h3
  have hpig : ∀ (W : Opens X) (hW : x ∈ W) (m : Gp.obj (op W)),
      ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π)
        (ConcreteCategory.hom (TopCat.Presheaf.germ Gp W x hW) m) =
      ConcreteCategory.hom (TopCat.Presheaf.germ Cp W x hW)
        (ConcreteCategory.hom (π.app (op W)) m) := by
    intro W hW m
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans
      ((ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ W x hW π) m).trans
        (ConcreteCategory.comp_apply _ _ _))
  have hsub : ∀ s : (TopCat.Presheaf.stalk Cp x : AddCommGrpCat.{u}), s = 0 := by
    by_cases hxU : x ∈ U
    · intro s
      obtain ⟨g, rfl⟩ := hπs s
      obtain ⟨V, hxV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq Gp g
      have hW : x ∈ V ⊓ U := ⟨hxV, hxU⟩
      have h1 : ConcreteCategory.hom (TopCat.Presheaf.germ Gp V x hxV) m =
          ConcreteCategory.hom (TopCat.Presheaf.germ Gp (V ⊓ U) x hW)
            (ConcreteCategory.hom (η.app (op (V ⊓ U))) (m : Fp.obj (op (V ⊓ U)))) :=
        (TopCat.Presheaf.germ_res_apply Gp
          (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW m).symm
      rw [h1, hpig (V ⊓ U) hW, hzero (V ⊓ U) m, map_zero]
    · have hxcl : x ∉ closure (U : Set X) := by
        intro h
        apply hx
        refine ⟨h, ?_⟩
        rw [hU.interior_eq]
        exact hxU
      let Oc : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
      intro s
      obtain ⟨g, rfl⟩ := hπs s
      obtain ⟨V, hxV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq Gp g
      have hW : x ∈ V ⊓ Oc := ⟨hxV, hxcl⟩
      have hWU : (V ⊓ Oc) ⊓ U = ⊥ := by
        apply SetLike.coe_injective
        ext y
        constructor
        · rintro ⟨⟨_, hyOc⟩, hyU⟩
          exact absurd (subset_closure hyU) hyOc
        · intro hy
          simp at hy
      have hsing : Subsingleton (Gp.obj (op (V ⊓ Oc))) := by
        have hT := TopCat.Sheaf.isTerminalOfEqEmpty F hWU
        constructor
        intro a b
        have e := hT.hom_ext
          (AddCommGrpCat.ofHom ((AddMonoidHom.mk' (fun n : ℤ => n • a)
              (fun m n => add_zsmul a m n) : ℤ →+ F.1.obj (op ((V ⊓ Oc) ⊓ U))).comp
            (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).toAddMonoidHom))
          (AddCommGrpCat.ofHom ((AddMonoidHom.mk' (fun n : ℤ => n • b)
              (fun m n => add_zsmul b m n) : ℤ →+ F.1.obj (op ((V ⊓ Oc) ⊓ U))).comp
            (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).toAddMonoidHom))
        have e1 : (AddMonoidHom.mk' (fun n : ℤ => n • a)
              (fun m n => add_zsmul a m n) : ℤ →+ F.1.obj (op ((V ⊓ Oc) ⊓ U))) 1 =
            (AddMonoidHom.mk' (fun n : ℤ => n • b)
              (fun m n => add_zsmul b m n) : ℤ →+ F.1.obj (op ((V ⊓ Oc) ⊓ U))) 1 :=
          ConcreteCategory.congr_hom e (ULift.up 1)
        change ((1 : ℤ) • a = (1 : ℤ) • b) at e1
        simpa using e1
      have hm0 : ConcreteCategory.hom (Gp.map (homOfLE (inf_le_left : V ⊓ Oc ≤ V)).op) m = 0 :=
        Subsingleton.elim _ _
      have h1 : ConcreteCategory.hom (TopCat.Presheaf.germ Gp V x hxV) m =
          ConcreteCategory.hom (TopCat.Presheaf.germ Gp (V ⊓ Oc) x hW)
            (ConcreteCategory.hom (Gp.map (homOfLE (inf_le_left : V ⊓ Oc ≤ V)).op) m) :=
        (TopCat.Presheaf.germ_res_apply Gp
          (homOfLE (inf_le_left : V ⊓ Oc ≤ V)) x hW m).symm
      rw [h1, hm0, map_zero (ConcreteCategory.hom (TopCat.Presheaf.germ Gp (V ⊓ Oc) x hW))]
      exact map_zero _
  haveI : Subsingleton (TopCat.Presheaf.stalk Cp x : AddCommGrpCat.{u}) :=
    ⟨fun a b => (hsub a).trans (hsub b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

end ES2c

theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hNW ι 𝔘 hcov κ F hL ω
  have hU : IsOpen ((𝔘 ω : Opens X) : Set X) := (𝔘 ω).isOpen
  have hC : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hNW (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier
      (ES2c.interior_frontier_of_isOpen' hU) _
      (fun x hx => ES2c.stalk_coker_isZero (𝔘 ω) F x hx)
  have hK : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 1 + 1)) := hdim _
  have hA : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1),
      ∃ x : Sheaf.H F (n + 1),
        x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = y :=
    fun y => ES2c.surj_of_sub (unitPushRestrict F (𝔘 ω)) _ (n + 1) hC hK y
  have hB : ∀ x : Sheaf.H F (n + 1),
      x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hL x
    have hcm : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [ES2c.cechD_cechMap, hc]
      funext σ
      exact map_zero _
    obtain ⟨b, hb⟩ : ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
        cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c =
          cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b :=
      ⟨_, ES2c.unit_cech_coboundary 𝔘 ω n F.1 c hc⟩
    have hbz : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) = 0 := by
      rw [← hb]
      exact hcm
    have hfin := κ.map_coboundary (pushRestrict F (𝔘 ω)) b hbz
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hcm]
    revert hcm
    rw [hb]
    intro h
    exact hfin
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := hA a
  obtain ⟨x', rfl⟩ := hA b
  rw [hB x, hB x']
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
