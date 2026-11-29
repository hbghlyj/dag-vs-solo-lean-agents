import Mathlib

/-! Platform v7 test (true-record framing, xhigh), solo run VS3 (checkpoints, no automatic re-routing): assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem vs3a_stepA {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] (Z A B : C) (f : A ⟶ B) (n : ℕ)
    (hC : Subsingleton (Abelian.Ext Z (cokernel f) (n + 1)))
    (hK : Subsingleton (Abelian.Ext Z (kernel f) (n + 2)))
    (y : Abelian.Ext Z B (n + 1)) :
    ∃ x : Abelian.Ext Z A (n + 1), x.comp (Abelian.Ext.mk₀ f) (add_zero _) = y := by
  let p : A ⟶ Abelian.image f := Abelian.factorThruImage f
  let ι : Abelian.image f ⟶ B := Abelian.image.ι f
  let π : B ⟶ cokernel f := cokernel.π f
  have hfac : p ≫ ι = f := Abelian.image.fac f
  have hz1 : kernel.ι f ≫ p = 0 := by
    apply (cancel_mono ι).1
    rw [Category.assoc, hfac, kernel.condition, zero_comp]
  have hz2 : ι ≫ π = 0 := by
    apply (cancel_epi p).1
    rw [← Category.assoc, hfac, cokernel.condition, comp_zero]
  have hS1ex : (ShortComplex.mk (kernel.ι f) p hz1).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A' x₂ hx₂
    have hx₂' : x₂ ≫ p = 0 := hx₂
    have hf : x₂ ≫ f = x₂ ≫ p ≫ ι := by rw [hfac]
    have hf0 : x₂ ≫ f = 0 := by rw [hf, ← Category.assoc, hx₂', zero_comp]
    exact ⟨A', 𝟙 _, inferInstance, kernel.lift f x₂ hf0, by simp⟩
  have hS1 : (ShortComplex.mk (kernel.ι f) p hz1).ShortExact :=
    ShortComplex.ShortExact.mk' hS1ex inferInstance inferInstance
  have hS2 : (ShortComplex.mk ι π hz2).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  have h1 : y.comp (Abelian.Ext.mk₀ π) (add_zero _) = 0 := Subsingleton.elim _ _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS2 y h1
  obtain ⟨xA, hxA⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS1 x₁ rfl (Subsingleton.elim _ _)
  refine ⟨xA, ?_⟩
  calc xA.comp (Abelian.Ext.mk₀ f) (add_zero _)
      = (xA.comp (Abelian.Ext.mk₀ p) (add_zero _)).comp (Abelian.Ext.mk₀ ι) (add_zero _) := by
        rw [Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀, hfac]
        all_goals rfl
    _ = y := by rw [hxA]; exact hx₁

theorem vs3b_cechD_cechMap {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p) :
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  have nat : ∀ {V W : Opens X} (g : V ⟶ W) (x : F.obj (op W)),
      (f.app (op V)).hom ((F.map g.op).hom x) = (G.map g.op).hom ((f.app (op W)).hom x) :=
    fun {V W} g x => congrArg (fun φ : F.obj (op W) ⟶ G.obj (op V) => AddCommGrpCat.Hom.hom φ x)
      (f.naturality g.op)
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul, nat]

theorem vs3b_cechMap_zero {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) : cechMap f 𝔘 p 0 = 0 := by
  funext σ
  exact map_zero _

theorem vs3b_le_cons {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) {n : ℕ} (ω : ι)
    (σ : Fin (n + 1) → ι) : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := by
  unfold cechInter
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => exact inf_le_right
  | succ i => exact le_trans inf_le_left (iInf_le (fun j => 𝔘 (σ j)) i)

theorem vs3b_map_map {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h₁ : A ≤ B) (h₂ : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h₁).op).hom ((F.map (homOfLE h₂).op).hom x)
      = (F.map (homOfLE (h₁.trans h₂)).op).hom x := by
  have h := F.map_comp (homOfLE h₂).op (homOfLE h₁).op
  exact (congrArg (fun φ : F.obj (op C) ⟶ F.obj (op A) => AddCommGrpCat.Hom.hom φ x) h).symm

theorem vs3b_congr {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (A : Opens X) {m : ℕ} (c : CechCochain F 𝔘 m) (τ τ' : Fin (m + 1) → ι)
    (hτ : τ = τ') (h : A ≤ cechInter 𝔘 τ) (h' : A ≤ cechInter 𝔘 τ') :
    (F.map (homOfLE h).op).hom (c τ) = (F.map (homOfLE h').op).hom (c τ') := by
  subst hτ
  rfl

theorem vs3b_hB0 {ι : Type v} {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι) :
    Fin.cons ω σ ∘ (0 : Fin (m + 2)).succAbove = σ := by
  funext i
  simp

theorem vs3b_hF1 {ι : Type v} {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι) (k : Fin (m + 1)) :
    Fin.cons ω σ ∘ (Fin.succ k).succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
  funext i
  induction i using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.succ_succAbove_succ]

theorem vs3b_cocycle {X : TopCat.{u}} {ι : Type v} {n : ℕ} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) :
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
  rw [vs3b_cechD_cechMap, hc]
  exact vs3b_cechMap_zero _ _ _

theorem vs3b_cechD_apply {X : TopCat.{u}} {ι : Type v} {F : TopCat.Presheaf AddCommGrpCat.{u} X}
    (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p) (σ : Fin (p + 2) → ι) :
    cechD F 𝔘 p c σ = ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom (c (σ ∘ k.succAbove)) := rfl

theorem vs3b_sign {A : Type*} [AddCommGroup A] (k : ℕ) (y : A) :
    (-1 : ℤ) ^ (k + 1) • y = -((-1 : ℤ) ^ k • y) := by
  simp [pow_succ]

theorem vs3b_sum_neg {A : Type*} [AddCommGroup A] {m : ℕ} (g : Fin m → A) :
    ∑ k, -(g k) = -(∑ k, g k) := Finset.sum_neg_distrib g

theorem vs3b_alt {A : Type*} [AddCommGroup A] {m : ℕ} (Y : Fin m → A) (A0 : A)
    (h : A0 + ∑ x : Fin m, (-1 : ℤ) ^ ((x : ℕ) + 1) • Y x = 0) :
    A0 = ∑ x : Fin m, (-1 : ℤ) ^ (x : ℕ) • Y x := by
  have e : ∑ x : Fin m, (-1 : ℤ) ^ ((x : ℕ) + 1) • Y x = -∑ x : Fin m, (-1 : ℤ) ^ (x : ℕ) • Y x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => vs3b_sign x (Y x)
  rw [e] at h
  exact add_neg_eq_zero.mp h
theorem vs3b_exists_b {X : TopCat.{u}} {ι : Type v} {n : ℕ} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (c : ∀ σ : Fin (n + 2) → ι, F.1.obj (op (cechInter 𝔘 σ)))
    (hc : cechD F.1 𝔘 (n + 1) c = 0) :
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  obtain ⟨b, hb⟩ : ∃ b : ∀ σ' : Fin (n + 1) → ι, (pushRestrict F (𝔘 ω)).1.obj (op (cechInter 𝔘 σ')),
      ∀ σ' : Fin (n + 1) → ι, b σ' = (F.1.map (homOfLE (vs3b_le_cons 𝔘 ω σ')).op).hom (c (Fin.cons ω σ')) :=
    ⟨fun σ' => (F.1.map (homOfLE (vs3b_le_cons 𝔘 ω σ')).op).hom (c (Fin.cons ω σ')), fun _ => rfl⟩
  refine ⟨b, ?_⟩
  funext σ
  have hτ : ∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) j)).op).hom (c (Fin.cons ω σ ∘ j.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω σ)
  have hR := congrArg (fun y => (F.1.map (homOfLE (vs3b_le_cons 𝔘 ω σ)).op).hom y) hτ
  have key0 : (F.1.map (homOfLE (vs3b_le_cons 𝔘 ω σ)).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
        (c (Fin.cons ω σ ∘ (0 : Fin (n + 2 + 1)).succAbove)))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [vs3b_map_map F.1 (vs3b_le_cons 𝔘 ω σ) (cechInter_le 𝔘 (Fin.cons ω σ) 0)]
    exact vs3b_congr F.1 𝔘 _ c _ _ (vs3b_hB0 ω σ) _ _
  have keyk : ∀ k : Fin (n + 2), (F.1.map (homOfLE (vs3b_le_cons 𝔘 ω σ)).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ k))).op).hom
        (c (Fin.cons ω σ ∘ (Fin.succ k).succAbove)))
      = ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom (b (σ ∘ k.succAbove)) := by
    intro k
    rw [hb]
    rw [vs3b_map_map F.1 (vs3b_le_cons 𝔘 ω σ) (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ k))]
    show _ = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
        ((F.1.map (homOfLE (vs3b_le_cons 𝔘 ω (σ ∘ k.succAbove))).op).hom
          (c (Fin.cons ω (σ ∘ k.succAbove))))
    rw [vs3b_map_map F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))
      (vs3b_le_cons 𝔘 ω (σ ∘ k.succAbove))]
    exact vs3b_congr F.1 𝔘 _ c _ _ (vs3b_hF1 ω σ k) _ _
  simp only [map_sum, map_zero] at hR
  rw [Fin.sum_univ_succ] at hR
  simp only [map_add, map_zsmul] at hR
  simp only [keyk, key0] at hR
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ] at hR
  have hgoal := vs3b_cechD_apply (F := (pushRestrict F (𝔘 ω)).1) 𝔘 n b σ
  refine hgoal.trans ?_
  exact (vs3b_alt (fun x => ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ x)).op).hom
    (b (σ ∘ x.succAbove))) _ hR).symm

theorem vs3c_epi_stalk {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (π : F ⟶ G)
    [Epi π] (x : X) :
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom)) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks π.hom).1
    ((TopCat.Sheaf.isLocallySurjective_iff_epi π).2 inferInstance) x

theorem vs3c_coker_stalk {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X)
    (hf : Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom))) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f).1) := by
  have h0 : f.hom ≫ (cokernel.π f).hom = 0 := by
    have := congrArg (fun φ : F ⟶ cokernel f => φ.hom) (cokernel.condition f)
    exact this
  have key : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom = 0 := by
    rw [← Functor.map_comp, h0]
    exact Functor.map_zero _ _ _
  haveI : Epi (cokernel.π f) := inferInstance
  have hz : ∀ y, ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom) y = 0 := by
    intro y
    obtain ⟨z, rfl⟩ := hf y
    have := ConcreteCategory.congr_hom key z
    rw [ConcreteCategory.comp_apply] at this
    exact this.trans rfl
  have : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f).1) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := vs3c_epi_stalk (cokernel.π f) x a
    obtain ⟨b', rfl⟩ := vs3c_epi_stalk (cokernel.π f) x b
    rw [hz, hz]
  exact AddCommGrpCat.isZero_of_subsingleton _

theorem vs3c_unit_surj_mem {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hx : x ∈ U) :
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro t
  obtain ⟨W, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hxW : x ∈ W ⊓ U := ⟨m, hx⟩
  refine ⟨(ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (W ⊓ U) x hxW)) s, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply (W ⊓ U) x hxW (unitPushRestrict F U).hom s]
  rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W ⊓ U ≤ W)) x hxW s]
  rfl

theorem vs3c_stalk_sub {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hcl : x ∉ closure (U : Set X)) :
    Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1) := by
  let V0 : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have zero : ∀ a : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1, a = 0 := by
    intro a
    obtain ⟨W, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
    have hxW : x ∈ W ⊓ V0 := ⟨m, hcl⟩
    have hbot : (W ⊓ V0) ⊓ U = ⊥ := by
      apply SetLike.coe_injective
      ext y
      constructor
      · rintro ⟨⟨_, hV⟩, hU⟩
        exact absurd (subset_closure hU) hV
      · intro hy
        simp at hy
    have hT : IsTerminal (F.1.obj (op ((W ⊓ V0) ⊓ U))) := TopCat.Sheaf.isTerminalOfEqEmpty F hbot
    haveI : Subsingleton ((pushRestrict F U).1.obj (op (W ⊓ V0))) :=
      AddCommGrpCat.subsingleton_of_isZero hT.isZero
    have hs0 : (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ⊓ V0 ≤ W)).op)) s = 0 :=
      Subsingleton.elim _ _
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W ⊓ V0 ≤ W)) x hxW s]
    rw [hs0]
    exact map_zero _
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hNW ι 𝔘 hcov κ F hLeray ω
  have hopen : IsOpen ((𝔘 ω : Opens X) : Set X) := (𝔘 ω).isOpen
  have hZ : IsClosed (frontier ((𝔘 ω : Opens X) : Set X)) := isClosed_frontier
  have hint : interior (frontier ((𝔘 ω : Opens X) : Set X)) = ∅ := by
    rw [← frontier_compl]; exact interior_frontier hopen.isClosed_compl
  have hstalk : ∀ x ∉ frontier ((𝔘 ω : Opens X) : Set X),
      IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F (𝔘 ω))).1 x) := by
    intro y hy
    refine vs3c_coker_stalk (unitPushRestrict F (𝔘 ω)) y ?_
    by_cases hyU : y ∈ ((𝔘 ω : Opens X) : Set X)
    · exact vs3c_unit_surj_mem F (𝔘 ω) y hyU
    · have hcl : y ∉ closure ((𝔘 ω : Opens X) : Set X) :=
        fun hc => hy ⟨hc, fun hi => hyU (interior_subset hi)⟩
      haveI := vs3c_stalk_sub F (𝔘 ω) y hcl
      intro t
      exact ⟨0, Subsingleton.elim _ _⟩
  have hC : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hNW _ hZ hint _ hstalk
  have hK : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 2)) := hdim _
  have hsurj : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1),
      ∃ x : Sheaf.H F (n + 1), x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = y :=
    fun y => vs3a_stepA _ _ _ _ n hC hK y
  have hB : ∀ x : Sheaf.H F (n + 1),
      x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    have hcocyc := vs3b_cocycle F 𝔘 ω c hc
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hcocyc]
    obtain ⟨b, hb⟩ := vs3b_exists_b F 𝔘 ω c hc
    convert κ.map_coboundary (pushRestrict F (𝔘 ω)) b (by rw [hb]; exact hcocyc) using 2
    exact hb.symm
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    exact hB x
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
