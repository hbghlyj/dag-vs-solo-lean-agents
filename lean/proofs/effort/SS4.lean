import Mathlib

/-! Effort round (xhigh effort (inherited) with Anthropic's stop rule, true-record framing), solo run SS4: assembled final proof of the full goal from scratch (no pilot lemmas).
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
open CategoryTheory Limits Abelian

/-! Step A, abstract: composing with mk₀ f is surjective on Ext^{n+1}. -/
theorem ext_surj_of_ses {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
    {Z A I B K P : C} (k : K ⟶ A) (e : A ⟶ I) (m : I ⟶ B) (p : B ⟶ P) (f : A ⟶ B)
    (hf : e ≫ m = f) (hk : k ≫ e = 0) (hm : m ≫ p = 0)
    (hS1 : (ShortComplex.mk k e hk).ShortExact) (hS2 : (ShortComplex.mk m p hm).ShortExact)
    (n : ℕ) (hK : Subsingleton (Abelian.Ext Z K (n + 2)))
    (hP : Subsingleton (Abelian.Ext Z P (n + 1)))
    (y : Abelian.Ext Z B (n + 1)) :
    ∃ x : Abelian.Ext Z A (n + 1), x.comp (Abelian.Ext.mk₀ f) (add_zero _) = y := by
  subst hf
  obtain ⟨y', hy'⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS2 y (Subsingleton.elim _ _)
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS1 y' (n₁ := n + 2) rfl
    (Subsingleton.elim _ _)
  refine ⟨x, ?_⟩
  rw [← hy', ← hx, Abelian.Ext.comp_assoc _ _ _ (add_zero _) (add_zero _) (by simp),
    Abelian.Ext.mk₀_comp_mk₀]

theorem ext_surj_for {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
    {Z A B : C} (f : A ⟶ B) (n : ℕ)
    (hK : Subsingleton (Abelian.Ext Z (kernel f) (n + 2)))
    (hP : Subsingleton (Abelian.Ext Z (cokernel f) (n + 1)))
    (y : Abelian.Ext Z B (n + 1)) :
    ∃ x : Abelian.Ext Z A (n + 1), x.comp (Abelian.Ext.mk₀ f) (add_zero _) = y := by
  have hw1 : kernel.ι f ≫ cokernel.π (kernel.ι f) = 0 := cokernel.condition _
  have hS1 : (ShortComplex.mk (kernel.ι f) (cokernel.π (kernel.ι f)) hw1).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (kernel.ι f)) inferInstance inferInstance
  have hw2 : (Abelian.coimageImageComparison f ≫ Abelian.image.ι f) ≫ cokernel.π f = 0 := by
    simp
  have iso : ShortComplex.mk (Abelian.coimageImageComparison f ≫ Abelian.image.ι f) (cokernel.π f) hw2
      ≅ ShortComplex.mk (kernel.ι (cokernel.π f)) (cokernel.π f) (kernel.condition _) :=
    ShortComplex.isoMk (asIso (Abelian.coimageImageComparison f)) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp)
  have hS2 : (ShortComplex.mk (Abelian.coimageImageComparison f ≫ Abelian.image.ι f) (cokernel.π f) hw2).ShortExact :=
    ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_of_iso iso).mpr (ShortComplex.exact_kernel (cokernel.π f)))
      inferInstance inferInstance
  exact ext_surj_of_ses (kernel.ι f) (cokernel.π (kernel.ι f))
    (Abelian.coimageImageComparison f ≫ Abelian.image.ι f) (cokernel.π f) f
    (Abelian.coimage_image_factorisation f) hw1 hw2 hS1 hS2 n hK hP y

/-! Restriction bookkeeping for Čech cochains. -/
theorem res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h₁ : A ≤ B) (h₂ : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h₁).op).hom ((F.map (homOfLE h₂).op).hom x) =
      (F.map (homOfLE (h₁.trans h₂)).op).hom x := by
  show (F.map (homOfLE h₂).op ≫ F.map (homOfLE h₁).op).hom x = _
  rw [← F.map_comp]
  rfl

theorem Q_congr {ι : Type v} {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (b : CechCochain F 𝔘 p) {A : Opens X} {τ τ' : Fin (p + 1) → ι}
    (h : τ = τ') (h1 : A ≤ cechInter 𝔘 τ) (h2 : A ≤ cechInter 𝔘 τ') :
    (F.map (homOfLE h1).op).hom (b τ) = (F.map (homOfLE h2).op).hom (b τ') := by
  subst h
  rfl

theorem cechInter_cons_eq {ι : Type v} {X : TopCat.{u}} (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (σ : Fin (n + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω σ : Fin (n + 2) → ι) = cechInter 𝔘 σ ⊓ 𝔘 ω := by
  refine le_antisymm (le_inf ?_ ?_) (?_ : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (n + 2) → ι))
  · show (⨅ k, 𝔘 ((Fin.cons ω σ : Fin (n + 2) → ι) k)) ≤ ⨅ k, 𝔘 (σ k)
    exact le_iInf fun k => (iInf_le _ k.succ).trans (le_of_eq (by simp))
  · exact (iInf_le (fun k => 𝔘 ((Fin.cons ω σ : Fin (n + 2) → ι) k)) 0).trans (le_of_eq (by simp))
  · refine le_iInf fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · exact inf_le_right
    · exact inf_le_of_left_le (iInf_le (fun k => 𝔘 (σ k)) j)

theorem le_cechInter_cons {ι : Type v} {X : TopCat.{u}} (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (σ : Fin (n + 1) → ι) :
    cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (n + 2) → ι) := by
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · exact inf_le_right
  · exact inf_le_of_left_le (iInf_le (fun k => 𝔘 (σ k)) j)

/-- The index swap that cancels terms of the double sum in `d ∘ d = 0`. -/
def cechSwap (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) : Fin (p + 3) × Fin (p + 2) :=
  if h : x.2.val < x.1.val then
    (Fin.castSucc x.2, ⟨x.1.val - 1, by have := x.1.isLt; omega⟩)
  else
    (x.2.succ, ⟨x.1.val, by have := x.2.isLt; have := not_lt.mp h; omega⟩)

theorem cechSwap_lt (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) (h : x.2.val < x.1.val) :
    cechSwap p x = (Fin.castSucc x.2, ⟨x.1.val - 1, by have := x.1.isLt; omega⟩) :=
  dif_pos h

theorem cechSwap_ge (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) (h : ¬ x.2.val < x.1.val) :
    cechSwap p x = (x.2.succ, ⟨x.1.val, by have := x.2.isLt; have := not_lt.mp h; omega⟩) :=
  dif_neg h

theorem cechSwap_cechSwap (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    cechSwap p (cechSwap p x) = x := by
  rcases x with ⟨j, k⟩
  by_cases h : k.val < j.val
  · rw [cechSwap_lt p (j, k) h, cechSwap_ge p (Fin.castSucc k, ⟨j.val - 1, by omega⟩) (by simp only; rw [Fin.val_castSucc]; omega)]
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp <;> omega
  · rw [cechSwap_ge p (j, k) h, cechSwap_lt p (k.succ, ⟨j.val, by omega⟩) (by simp only [Fin.val_succ]; omega)]
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp <;> omega

theorem cechSwap_ne (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) : cechSwap p x ≠ x := by
  rcases x with ⟨j, k⟩
  simp only [cechSwap]
  repeat' split_ifs
  all_goals first
    | omega
    | (simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at *; omega)

theorem cechSwap_sign (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    ((-1 : ℤ) ^ (x.1 : ℕ) * (-1) ^ (x.2 : ℕ)) +
      ((-1) ^ ((cechSwap p x).1 : ℕ) * (-1) ^ ((cechSwap p x).2 : ℕ)) = 0 := by
  rcases x with ⟨j, k⟩
  simp only [cechSwap]
  split_ifs with h
  · have h2 : ((-1 : ℤ)) ^ (j : ℕ) = (-1) ^ ((j : ℕ) - 1) * (-1) := by
      rw [← pow_succ]; congr 1; omega
    simp only [Fin.val_castSucc, h2]
    ring
  · simp only [Fin.val_succ, pow_succ]
    ring

theorem succAbove_comp_swap (p : ℕ) (j : Fin (p + 3)) (k : Fin (p + 2)) :
    j.succAbove ∘ k.succAbove = (cechSwap p (j, k)).1.succAbove ∘ (cechSwap p (j, k)).2.succAbove := by
  funext ℓ
  apply Fin.ext
  simp only [cechSwap, Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_succ,
    Fin.val_castSucc]
  split_ifs <;> simp_all <;> omega

theorem cechD_cechD {ι : Type v} {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p) :
    cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0 := by
  funext σ
  simp only [cechD, Pi.zero_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun x _ => cechSwap p x) ?_ ?_ ?_ ?_
  · intro x _
    rcases x with ⟨j, k⟩
    have hs := cechSwap_sign p (j, k)
    dsimp only at hs ⊢
    have hτ : (σ ∘ j.succAbove) ∘ k.succAbove =
        (σ ∘ (cechSwap p (j, k)).1.succAbove) ∘ (cechSwap p (j, k)).2.succAbove := by
      rw [Function.comp_assoc, Function.comp_assoc, succAbove_comp_swap p j k]
    have hQ := Q_congr F 𝔘 b hτ ((cechInter_le 𝔘 σ j).trans (cechInter_le 𝔘 (σ ∘ j.succAbove) k))
      ((cechInter_le 𝔘 σ (cechSwap p (j, k)).1).trans
        (cechInter_le 𝔘 (σ ∘ (cechSwap p (j, k)).1.succAbove) (cechSwap p (j, k)).2))
    rw [res_comp, res_comp, hQ, ← add_smul, hs, zero_smul]
  · intro x _ _; exact cechSwap_ne p x
  · intro x _; exact Finset.mem_univ _
  · intro x _; exact cechSwap_cechSwap p x

theorem cons_comp_succ_succAbove {ι : Type v} {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι)
    (j : Fin (m + 1)) :
    (Fin.cons ω σ : Fin (m + 2) → ι) ∘ j.succ.succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem restrictPush_map_hom {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : Opens X) {A B : Opens X} (h : A ≤ B) (x : F.obj (op (B ⊓ U))) :
    ((restrictPush F U).map (homOfLE h).op).hom x =
      (F.map (homOfLE (inf_le_inf_right U h)).op).hom x :=
  rfl

theorem sum_alt_succ {M : Type*} [AddCommGroup M] {m : ℕ} (g : Fin m → M) :
    ∑ x : Fin m, ((-1 : ℤ) ^ ((x : ℕ) + 1)) • g x = -∑ x : Fin m, ((-1 : ℤ) ^ (x : ℕ)) • g x := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pow_succ, mul_neg_one, neg_smul]

theorem alt_sum_eq {M : Type*} [AddCommGroup M] {m : ℕ} (A : M) (g : Fin m → M)
    (h : A + ∑ x : Fin m, ((-1 : ℤ) ^ ((x : ℕ) + 1)) • g x = 0) :
    A = ∑ x : Fin m, ((-1 : ℤ) ^ (x : ℕ)) • g x := by
  rw [sum_alt_succ g] at h
  exact add_neg_eq_zero.mp h

theorem cechMap_unit_eq_cechD {ι : Type v} {X : TopCat.{u}}
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ)
    (c : CechCochain F 𝔘 (n + 1)) (hc : cechD F 𝔘 (n + 1) c = 0) :
    cechMap (unitRestrictPush F (𝔘 ω)) 𝔘 (n + 1) c =
      cechD (restrictPush F (𝔘 ω)) 𝔘 n
        (fun σ => (F.map (homOfLE (le_cechInter_cons 𝔘 ω σ)).op).hom (c (Fin.cons ω σ))) := by
  funext σ
  have h := congrFun hc (Fin.cons ω σ)
  simp only [cechD, Pi.zero_apply] at h
  rw [Fin.sum_univ_succ] at h
  have hρ := congrArg (F.map (homOfLE (le_cechInter_cons 𝔘 ω σ)).op).hom h
  simp only [map_add, map_sum, map_zsmul, map_zero, pow_zero, one_smul] at hρ
  have hT0 : (F.map (homOfLE (le_cechInter_cons 𝔘 ω σ)).op).hom
      ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove))) =
      (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [res_comp]
    have hτ0 : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
      funext i
      simp [Fin.succAbove_zero]
    exact Q_congr F 𝔘 c hτ0 _ _
  have hTj : ∀ j : Fin (n + 2),
      (F.map (homOfLE (le_cechInter_cons 𝔘 ω σ)).op).hom
        ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j.succ)).op).hom
          (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ j.succ.succAbove))) =
      ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 σ j)).op).hom
        ((F.map (homOfLE (le_cechInter_cons 𝔘 ω (σ ∘ j.succAbove))).op).hom
          (c (Fin.cons ω (σ ∘ j.succAbove)))) := by
    intro j
    rw [res_comp, Q_congr F 𝔘 c (cons_comp_succ_succAbove ω σ j) _ _, restrictPush_map_hom, res_comp]
  simp only [unitRestrictPush, cechMap, cechD]
  simp only [hT0, hTj] at hρ
  simp only [Pi.zero_apply, map_zero, Fin.val_zero, pow_zero, one_smul, Fin.val_succ] at hρ
  exact alt_sum_eq _ _ (hρ.trans (map_zero _))

theorem subsingleton_obj_bot {X : TopCat.{u}} (Fs : TopCat.Sheaf AddCommGrpCat.{u} X)
    (A : Opens X) (hA : A = ⊥) : Subsingleton (Fs.1.obj (op A)) := by
  subst hA
  exact AddCommGrpCat.isZero_iff_subsingleton.mp (TopCat.Sheaf.isTerminalOfEmpty Fs).isZero

theorem germ_pushRestrict_eq {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U V : Opens X) (x : X) (hxU : x ∈ U) (m : x ∈ V) (hW : x ∈ V ⊓ U)
    (s : F.obj (op (V ⊓ U))) :
    (restrictPush F U).germ V x m s =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitRestrictPush F U)
        (F.germ (V ⊓ U) x hW s) := by
  rw [← TopCat.Presheaf.germ_res_apply (restrictPush F U) (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW s,
    TopCat.Presheaf.stalkFunctor_map_germ_apply]
  congr 1

theorem stalk_pushRestrict_zero {X : TopCat.{u}} (Fs : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U W0 : Opens X) (hW0 : W0 ⊓ U = ⊥) (x : X) (hx : x ∈ W0) :
    ∀ t : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (restrictPush Fs.1 U) x, t = 0 := by
  intro t
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
  have hxW : x ∈ V ⊓ W0 := ⟨m, hx⟩
  rw [← TopCat.Presheaf.germ_res_apply (restrictPush Fs.1 U) (homOfLE (inf_le_left : V ⊓ W0 ≤ V)) x hxW s]
  have hbot : (V ⊓ W0) ⊓ U = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right U (inf_le_right : V ⊓ W0 ≤ W0)).trans hW0.le)
  have hsub := subsingleton_obj_bot Fs ((V ⊓ W0) ⊓ U) hbot
  haveI : Subsingleton ((restrictPush Fs.1 U).obj (op (V ⊓ W0)) : AddCommGrpCat.{u}) := hsub
  rw [Subsingleton.elim (ConcreteCategory.hom ((restrictPush Fs.1 U).map
    (homOfLE (inf_le_left : V ⊓ W0 ≤ V)).op) s) 0, map_zero]

theorem stalk_cokernel_isZero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : Opens X) (x : X) (hx : x ∉ frontier (U : Set X)) :
    IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel (unitPushRestrict F U)).1 x) := by
  have hloc : TopCat.Presheaf.IsLocallySurjective (cokernel.π (unitPushRestrict F U)).hom :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
      (cokernel.π (unitPushRestrict F U))).mpr inferInstance
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp hloc x
  have h0 : ∀ (W : Opens X) (s : F.1.obj (op W)),
      ConcreteCategory.hom ((cokernel.π (unitPushRestrict F U)).hom.app (op W))
        (ConcreteCategory.hom ((unitRestrictPush F.1 U).app (op W)) s) = 0 := by
    intro W s
    exact congrArg (fun f : F ⟶ cokernel (unitPushRestrict F U) =>
      ConcreteCategory.hom (f.hom.app (op W)) s) (cokernel.condition (unitPushRestrict F U))
  have hz : ∀ t : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel (unitPushRestrict F U)).1 x, t = 0 := by
    intro t
    obtain ⟨g, rfl⟩ := hsurj t
    by_cases hxU : x ∈ U
    · obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (restrictPush F.1 U) g
      have hW : x ∈ V ⊓ U := ⟨m, hxU⟩
      rw [germ_pushRestrict_eq F.1 U V x hxU m hW s]
      erw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply, h0]
      exact map_zero _
    · have hcl : x ∉ closure (U : Set X) := fun h => hx ⟨h, fun hi => hxU (interior_subset hi)⟩
      let W0 : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
      have hx0 : x ∈ W0 := hcl
      have hW0 : W0 ⊓ U = ⊥ := by
        apply eq_bot_iff.mpr
        intro y hy
        exact ((hy.1 (subset_closure hy.2))).elim
      have h1 : g = 0 := stalk_pushRestrict_zero F U W0 hW0 x hx0 g
      rw [h1]
      exact map_zero _
  exact AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem interior_frontier_of_isOpen {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) : interior (frontier U) = ∅ := by
  have h := interior_frontier hU.isClosed_compl
  rwa [frontier_compl] at h

theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimZ ι 𝔘 hcov κ F hLeray ω
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := ext_surj_for (Z := _) (unitPushRestrict F (𝔘 ω)) n
      (hdim (kernel (unitPushRestrict F (𝔘 ω))))
      (hdimZ _ isClosed_frontier (interior_frontier_of_isOpen (𝔘 ω).isOpen)
        (cokernel (unitPushRestrict F (𝔘 ω)))
        (fun x hx => stalk_cokernel_isZero F (𝔘 ω) x hx))
      y
    obtain ⟨c, hc, rfl⟩ := hLeray x
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      show cechD _ 𝔘 (n + 1) (cechMap (unitRestrictPush F.1 (𝔘 ω)) 𝔘 (n + 1) c) = 0
      rw [cechMap_unit_eq_cechD F.1 𝔘 ω n c hc]
      exact cechD_cechD _ _ _ _
    have gen : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
        (h : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0),
        c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n
          (fun σ => (F.1.map (homOfLE (le_cechInter_cons 𝔘 ω σ)).op).hom (c (Fin.cons ω σ))) →
        κ.map (pushRestrict F (𝔘 ω)) c' h = 0 := by
      rintro c' h rfl
      exact κ.map_coboundary _ _ h
    have hmap := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
    rw [← hx, ← hmap]
    exact gen _ hc' (cechMap_unit_eq_cechD F.1 𝔘 ω n c hc)
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
