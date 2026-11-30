import Mathlib

/-! No-outline target, checked-doubts comparison, run B01, control (v7.4.2: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (G : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain G.1 𝔘 p), cechD G.1 𝔘 (p + 1) (cechD G.1 𝔘 p b) = 0 := by
  intro X ι G 𝔘 p b
  funext σ
  simp only [cechD, map_sum, map_zsmul]
  have comp : ∀ (A B C : Opens X) (hAB : A ≤ B) (hBC : B ≤ C) (y : G.1.obj (op C)),
      (G.1.map (homOfLE hAB).op).hom ((G.1.map (homOfLE hBC).op).hom y) = (G.1.map (homOfLE (hAB.trans hBC)).op).hom y := by
    intro A B C hAB hBC y
    rw [← ConcreteCategory.comp_apply, ← G.1.map_comp]
    rfl
  have fin_eq : ∀ (x x' : Fin (p + 3)) (j j' : Fin (p + 2)), (∀ i : Fin (p + 1), x.succAbove (j.succAbove i) = x'.succAbove (j'.succAbove i)) → ((σ ∘ x.succAbove) ∘ j.succAbove) = ((σ ∘ x'.succAbove) ∘ j'.succAbove) := by
    intro x x' j j' h
    funext i
    exact congrArg σ (h i)
  have tupEq : ∀ (τ1 τ2 : Fin (p + 1) → ι), τ1 = τ2 → ∀ (V : Opens X) (h1 : V ≤ cechInter 𝔘 τ1) (h2 : V ≤ cechInter 𝔘 τ2), (G.1.map (homOfLE h1).op).hom (b τ1) = (G.1.map (homOfLE h2).op).hom (b τ2) := by
    rintro _ _ rfl _ _ _
    rfl
  let E := fun (x : Fin (p + 3)) (j : Fin (p + 2)) => (G.1.map (homOfLE ((cechInter_le 𝔘 σ x).trans (cechInter_le 𝔘 (σ ∘ x.succAbove) j))).op).hom (b ((σ ∘ x.succAbove) ∘ j.succAbove))
  have hterm : ∀ (x : Fin (p + 3)) (j : Fin (p + 2)), (G.1.map (homOfLE (cechInter_le 𝔘 σ x)).op).hom ((G.1.map (homOfLE (cechInter_le 𝔘 (σ ∘ x.succAbove) j)).op).hom (b ((σ ∘ x.succAbove) ∘ j.succAbove))) = E x j := fun x j => comp _ _ _ _ _ _
  have hE : ∀ (x x' : Fin (p + 3)) (j j' : Fin (p + 2)), (∀ i : Fin (p + 1), x.succAbove (j.succAbove i) = x'.succAbove (j'.succAbove i)) → E x j = E x' j' := by
    intro x x' j j' h
    exact tupEq _ _ (fin_eq x x' j j' h) _ _ _
  simp only [Finset.smul_sum, smul_smul, hterm]
  rw [← Fintype.sum_prod_type']
  let gf : Fin (p + 3) × Fin (p + 2) → Fin (p + 3) × Fin (p + 2) := fun q =>
    if h : q.2.val < q.1.val then (⟨q.2.val, by have := q.1.isLt; have := q.2.isLt; omega⟩, ⟨q.1.val - 1, by have := q.1.isLt; have := q.2.isLt; omega⟩)
    else (⟨q.2.val + 1, by have := q.1.isLt; have := q.2.isLt; omega⟩, ⟨q.1.val, by have := q.1.isLt; have := q.2.isLt; omega⟩)
  refine Finset.sum_involution (fun q _ => gf q) ?_ ?_ ?_ ?_
  · rintro ⟨x, j⟩ _
    dsimp only [gf]
    by_cases h1 : j.val < x.val
    · rw [dif_pos h1]
      have hfin : ∀ i : Fin (p + 1), x.succAbove (j.succAbove i) = (⟨j.val, by omega⟩ : Fin (p + 3)).succAbove ((⟨x.val - 1, by omega⟩ : Fin (p + 2)).succAbove i) := by
        intro i
        apply Fin.ext
        unfold Fin.succAbove
        split_ifs <;> simp_all [Fin.lt_def] <;> omega
      rw [hE x _ j _ hfin, ← add_smul]
      have hc : ((-1 : ℤ) ^ (x : ℕ) * (-1) ^ (j : ℕ)) + ((-1) ^ (j : ℕ) * (-1) ^ (x.val - 1)) = 0 := by
        obtain ⟨m, hm⟩ : ∃ m, (x : ℕ) = m + 1 := ⟨x.val - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel]
        ring
      simp only [Fin.val_mk, hc, zero_smul]
    · rw [dif_neg h1]
      have hfin : ∀ i : Fin (p + 1), x.succAbove (j.succAbove i) = (⟨j.val + 1, by omega⟩ : Fin (p + 3)).succAbove ((⟨x.val, by omega⟩ : Fin (p + 2)).succAbove i) := by
        intro i
        apply Fin.ext
        unfold Fin.succAbove
        split_ifs <;> simp_all [Fin.lt_def] <;> omega
      rw [hE x _ j _ hfin, ← add_smul]
      have hc : ((-1 : ℤ) ^ (x : ℕ) * (-1) ^ (j : ℕ)) + ((-1) ^ (j.val + 1) * (-1) ^ (x : ℕ)) = 0 := by
        ring
      simp only [Fin.val_mk, hc, zero_smul]
  · intro q _ _ heq
    obtain ⟨x, j⟩ := q
    simp only [gf] at heq
    split_ifs at heq with h1 <;> simp only [Prod.mk.injEq, Fin.ext_iff] at heq <;> omega
  · intro q _
    exact Finset.mem_univ _
  · rintro ⟨x, j⟩ _
    by_cases h1 : j.val < x.val
    · have h2 : ¬ (x.val - 1 < j.val) := by omega
      simp [gf, h1, h2]
      try (apply Fin.ext; simp only [Fin.val_mk]; omega)
    · have h2 : x.val < j.val + 1 := by omega
      simp [gf, h1, h2]
      try (apply Fin.ext; simp only [Fin.val_mk]; omega)
end N1
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (G : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain G.1 𝔘 p), cechD G.1 𝔘 (p + 1) (cechD G.1 𝔘 p b) = 0
  := @N1.cechD_cechD
namespace N2
theorem cechInter_cons_eq {X : TopCat.{u}} {ι : Type v} {p : ℕ} (U : ι → Opens X) (ω : ι)
    (τ : Fin (p+1) → ι) : cechInter U (Fin.cons ω τ) = cechInter U τ ⊓ U ω := by
  unfold cechInter
  apply le_antisymm
  · refine le_inf (le_iInf fun k => ?_) ?_
    · simpa using iInf_le (fun j => U ((Fin.cons ω τ : Fin (p+2) → ι) j)) k.succ
    · simpa using iInf_le (fun j => U ((Fin.cons ω τ : Fin (p+2) → ι) j)) 0
  · refine le_iInf fun k => ?_
    cases k using Fin.cases with
    | zero => exact inf_le_right
    | succ i => exact inf_le_left.trans (iInf_le (fun j => U (τ j)) i)

theorem cons_comp_succ_succAbove {ι : Type v} {m : ℕ} (ω : ι) (σ : Fin (m+1) → ι) (i : Fin (m+1)) :
    (Fin.cons ω σ : Fin (m+1+1) → ι) ∘ i.succ.succAbove = Fin.cons ω (σ ∘ i.succAbove) := by
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.succ_succAbove_succ]

theorem res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
      = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  have : F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op = F.map (homOfLE (h1.trans h2)).op := by
    rw [← F.map_comp]; rfl
  exact congrArg (fun g => g.hom x) this

/-- restriction along `A ≤ B` of a presheaf section -/
def resMap {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X} (h : A ≤ B) :
    F.obj (op B) →+ F.obj (op A) :=
  (F.map (homOfLE h).op).hom

theorem resMap_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    resMap F h1 (resMap F h2 x) = resMap F (h1.trans h2) x :=
  res_comp F h1 h2 x

theorem cochain_congr {X : TopCat.{u}} {ι : Type v} {p : ℕ} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (c : CechCochain F 𝔘 p) {A : Opens X} {f g : Fin (p+1) → ι}
    (hf : A ≤ cechInter 𝔘 f) (h : f = g) :
    resMap F hf (c f) = resMap F (hf.trans (le_of_eq (congrArg (cechInter 𝔘) h))) (c g) := by
  subst h; rfl

theorem alg_sum {M : Type*} [AddCommGroup M] {m : ℕ} (L : M) (S : Fin m → M)
    (h : L + ∑ x : Fin m, ((-1:ℤ)^((x:ℕ)+1)) • S x = 0) :
    L = ∑ k : Fin m, ((-1:ℤ)^(k:ℕ)) • S k := by
  have e : ∑ x : Fin m, ((-1:ℤ)^((x:ℕ)+1)) • S x = -∑ x : Fin m, ((-1:ℤ)^(x:ℕ)) • S x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_succ, mul_neg_one, neg_smul]
  rw [e] at h
  exact add_neg_eq_zero.mp h

theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0),
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι 𝔘 ω n F c hc
  refine ⟨fun τ => resMap F.1 (le_of_eq (cechInter_cons_eq 𝔘 ω τ).symm) (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hc' : ∑ k : Fin (n+1+1+1), ((-1:ℤ)^(k:ℕ)) •
      resMap F.1 (cechInter_le 𝔘 (Fin.cons ω σ) k) (c (Fin.cons ω σ ∘ k.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω σ)
  have hT : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := le_of_eq (cechInter_cons_eq 𝔘 ω σ).symm
  have H := congrArg (resMap F.1 hT) hc'
  rw [map_zero, map_sum, Fin.sum_univ_succ] at H
  simp only [map_zsmul, resMap_comp, Fin.val_succ] at H
  rw [cochain_congr F.1 𝔘 c (hT.trans (cechInter_le 𝔘 (Fin.cons ω σ) 0))
    (show Fin.cons ω σ ∘ Fin.succAbove 0 = σ by funext j; simp [Fin.succAbove_zero])] at H
  show resMap F.1 (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ) (c σ) = ∑ k : Fin (n+1+1),
    ((-1:ℤ)^(k:ℕ)) • resMap F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))
      (resMap F.1 (le_of_eq (cechInter_cons_eq 𝔘 ω (σ ∘ k.succAbove)).symm)
        (c (Fin.cons ω (σ ∘ k.succAbove))))
  simp only [resMap_comp]
  refine alg_sum _ _ ?_
  simp only [Fin.val_zero, pow_zero, one_smul] at H
  convert H using 3
  rename_i x _
  rw [cochain_congr F.1 𝔘 c (hT.trans (cechInter_le 𝔘 (Fin.cons ω σ) x.succ))
    (cons_comp_succ_succAbove ω σ x)]
end N2
theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N2.cech_unit_coboundary
namespace N7
theorem sheaf_image_ses : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), ∃ (hk : kernel.ι f ≫ Abelian.factorThruImage f = 0) (hi : Abelian.image.ι f ≫ cokernel.π f = 0), (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hk).ShortExact ∧ (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) hi).ShortExact := by
  intro X A B f
  have hk : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (Abelian.image.ι f)]
    simp [Abelian.image.fac]
  have hi : Abelian.image.ι f ≫ cokernel.π f = 0 := kernel.condition (cokernel.π f)
  refine ⟨hk, hi, ?_, ?_⟩
  · have key : ∀ {W' : TopCat.Sheaf AddCommGrpCat.{u} X} (g' : W' ⟶ A), g' ≫ Abelian.factorThruImage f = 0 → g' ≫ f = 0 := by
      intro W' g' h
      rw [← Abelian.image.fac f, ← Category.assoc, h, zero_comp]
    refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι (kernel.ι f) hk (fun g' h' => kernel.lift f g' (key g' h')) (fun g' h' => kernel.lift_ι f g' (key g' h')) ?_)) inferInstance inferInstance
    intro W' g' h' m hm
    rw [← cancel_mono (kernel.ι f), kernel.lift_ι]
    exact hm
  · exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
end N7
theorem sheaf_image_ses : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B),
  ∃ (hk : kernel.ι f ≫ Abelian.factorThruImage f = 0) (hi : Abelian.image.ι f ≫ cokernel.π f = 0),
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hk).ShortExact ∧
    (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) hi).ShortExact
  := @N7.sheaf_image_ses
namespace N10
theorem stalk_unit_epi_inside : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hxU
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨W, mW, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have mV : x ∈ W ⊓ U := ⟨mW, hxU⟩
  let s' : ToType (F.1.obj (op (W ⊓ U))) := s
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (W ⊓ U) x mV) s', ?_⟩
  have key := TopCat.Presheaf.stalkFunctor_map_germ (W ⊓ U) x mV (unitPushRestrict F U).hom
  have hres := ConcreteCategory.congr_hom
    (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : W ⊓ U ≤ W)) x mV) s
  have hmid : ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op (W ⊓ U)) ≫
      TopCat.Presheaf.germ (pushRestrict F U).1 (W ⊓ U) x mV) s' =
      ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op ≫
      TopCat.Presheaf.germ (pushRestrict F U).1 (W ⊓ U) x mV) s := rfl
  exact (ConcreteCategory.congr_hom key s').trans (hmid.trans (hres.trans hs))
end N10
theorem stalk_unit_epi_inside : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U →
  Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N10.stalk_unit_epi_inside
namespace N11
theorem stalk_outside_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  have hbot : ∀ (Y : Opens X), (Y : Set X) = ∅ → ∀ s : F.1.obj (op Y), s = 0 := by
    intro Y hY s
    have hYb : Y = ⊥ := Opens.ext (by rw [hY, Opens.coe_bot])
    subst hYb
    have hbc : (⊥ : Sieve (⊥ : Opens X)) ∈ (Opens.grothendieckTopology X) (⊥ : Opens X) := by
      intro z hz
      simp at hz
    have hT : CategoryTheory.Limits.IsTerminal (F.obj.obj (op (⊥ : Opens X))) :=
      CategoryTheory.Sheaf.isTerminalOfBotCover F (⊥ : Opens X) hbc
    have hz : CategoryTheory.Limits.IsZero (F.obj.obj (op (⊥ : Opens X))) := hT.isZero
    let φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.obj.obj (op (⊥ : Opens X)) :=
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ULift.{u} ℤ => n.down • s) (fun a b => by simp [add_smul]))
    have hφ : φ = 0 := hz.eq_of_tgt _ _
    have h1 := congrArg (fun ψ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.obj.obj (op (⊥ : Opens X)) => ConcreteCategory.hom ψ (ULift.up 1)) hφ
    simpa [φ] using h1
  have hzero : ∀ t : ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x), t = 0 := by
    intro t
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
    let W : Opens X := V ⊓ ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    have hxW : x ∈ W := ⟨hxV, hx⟩
    have hWV : W ≤ V := inf_le_left
    have hY : ((W ⊓ U : Opens X) : Set X) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      have h1 : z ∈ (closure (U : Set X))ᶜ := hz.1.2
      exact h1 (subset_closure hz.2)
    have hr : (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hWV).op)) s = 0 :=
      hbot (W ⊓ U) hY _
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE hWV) x hxW s, hr, map_zero]
  haveI : Subsingleton ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x) := ⟨fun a b => by rw [hzero a, hzero b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N11
theorem stalk_outside_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) →
  IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N11.stalk_outside_zero
namespace N8








theorem stalk_unit_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  by_cases hxU : x ∈ U
  · exact stalk_unit_epi_inside F U x hxU
  · have hc : x ∉ closure (U : Set X) := fun hc => hx ⟨hc, by rw [U.isOpen.interior_eq]; exact hxU⟩
    have hz := stalk_outside_zero F U x hc
    exact ⟨fun g h _ => hz.eq_of_src g h⟩
end N8
theorem stalk_unit_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) →
  Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N8.stalk_unit_epi
namespace N12
theorem sheaf_cokernel_iso : ∀ {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H), Nonempty ((cokernel f).1 ≅ ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel f.hom)).1) := by
  intro X G H f
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let eG := asIso (adj.counit.app G)
  let eH := asIso (adj.counit.app H)
  have nat : eG.hom ≫ f = (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map f.hom ≫ eH.hom := (adj.counit.naturality f).symm
  have hw : f ≫ eH.inv = eG.inv ≫ (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map f.hom := by
    rw [Iso.comp_inv_eq]
    calc f = eG.inv ≫ (eG.hom ≫ f) := by simp
      _ = eG.inv ≫ ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map f.hom ≫ eH.hom) := by rw [nat]
  let e := cokernel.mapIso f ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map f.hom) eG.symm eH.symm hw
  have e2 := e ≪≫ (PreservesCokernel.iso (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) f.hom).symm
  exact ⟨(sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapIso e2⟩
end N12
theorem sheaf_cokernel_iso : ∀ {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H), Nonempty ((cokernel f).1 ≅ ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel f.hom)).1)
  := @N12.sheaf_cokernel_iso
namespace N9



theorem stalk_cokernel_zero : ∀ {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) := by
  intro X G H f x hepi
  have hz : IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f.hom)) := by
    have e := PreservesCokernel.iso (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) f.hom
    exact IsZero.of_iso (isZero_cokernel_of_epi _) e
  obtain ⟨hsh⟩ := sheaf_cokernel_iso f
  have hunit := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} (cokernel f.hom)
  have hs : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f).1 ≅ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f.hom) :=
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso hsh ≪≫ (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (toSheafify (Opens.grothendieckTopology X) (cokernel f.hom)))).symm
  exact IsZero.of_iso hz hs
end N9
theorem stalk_cokernel_zero : ∀ {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H) (x : X),
  Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x)
  := @N9.stalk_cokernel_zero
namespace N4














theorem unit_factorization : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∃ (I K Q : TopCat.Sheaf AddCommGrpCat.{u} X) (p : F ⟶ I) (i : I ⟶ pushRestrict F U) (k : K ⟶ F) (q : pushRestrict F U ⟶ Q), ∃ (hk : k ≫ p = 0) (hi : i ≫ q = 0), p ≫ i = unitPushRestrict F U ∧ (ShortComplex.mk k p hk).ShortExact ∧ (ShortComplex.mk i q hi).ShortExact ∧ ∀ x, x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk Q.1 x) := by
  intro X F U
  obtain ⟨hk, hi, hS1, hS2⟩ := sheaf_image_ses (unitPushRestrict F U)
  have hstalk : ∀ x, x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) :=
    fun x hx => stalk_cokernel_zero (unitPushRestrict F U) x (stalk_unit_epi F U x hx)
  exact ⟨Abelian.image (unitPushRestrict F U), kernel (unitPushRestrict F U), cokernel (unitPushRestrict F U),
    Abelian.factorThruImage (unitPushRestrict F U), Abelian.image.ι (unitPushRestrict F U),
    kernel.ι (unitPushRestrict F U), cokernel.π (unitPushRestrict F U), hk, hi,
    Abelian.image.fac (unitPushRestrict F U), hS1, hS2, hstalk⟩
end N4
theorem unit_factorization : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
  ∃ (I K Q : TopCat.Sheaf AddCommGrpCat.{u} X) (p : F ⟶ I) (i : I ⟶ pushRestrict F U) (k : K ⟶ F) (q : pushRestrict F U ⟶ Q),
    ∃ (hk : k ≫ p = 0) (hi : i ≫ q = 0), p ≫ i = unitPushRestrict F U ∧ (ShortComplex.mk k p hk).ShortExact ∧
      (ShortComplex.mk i q hi).ShortExact ∧ ∀ x, x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk Q.1 x)
  := @N4.unit_factorization
namespace N5
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨W, hWf, hWo, hxW⟩ := mem_interior.mp hx
  have hxf := hWf hxW
  rw [frontier, Set.mem_diff] at hxf
  obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.mp hxf.1 W hWo hxW
  have hyf := hWf hyW
  rw [frontier, Set.mem_diff] at hyf
  exact hyf.2 (interior_maximal (subset_refl _) U.isOpen hyU)
end N5
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N5.frontier_interior_empty
namespace N6
theorem ext_comp_mk0_comp : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B D E : TopCat.Sheaf AddCommGrpCat.{u} X} {a : ℕ} (y : Abelian.Ext A B a) (f : B ⟶ D) (g : D ⟶ E), (y.comp (Abelian.Ext.mk₀ f) (add_zero a)).comp (Abelian.Ext.mk₀ g) (add_zero a) = y.comp (Abelian.Ext.mk₀ (f ≫ g)) (add_zero a) := by
  intro X _ A B D E a y f g
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero y (Abelian.Ext.mk₀ f) (Abelian.Ext.mk₀ g) (add_zero a)]
  rw [Abelian.Ext.mk₀_comp_mk₀]
end N6
theorem ext_comp_mk0_comp : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B D E : TopCat.Sheaf AddCommGrpCat.{u} X} {a : ℕ} (y : Abelian.Ext A B a) (f : B ⟶ D) (g : D ⟶ E),
  (y.comp (Abelian.Ext.mk₀ f) (add_zero a)).comp (Abelian.Ext.mk₀ g) (add_zero a) = y.comp (Abelian.Ext.mk₀ (f ≫ g)) (add_zero a)
  := @N6.ext_comp_mk0_comp
namespace N3













theorem unit_surjective_on_H : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) (h1 : ∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : Sheaf.H (pushRestrict F U) (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) = x := by
  intro X _ n h2 h1 F U x
  obtain ⟨I, K, Q, p, i, k, q, hk, hi, hfac, hS1, hS2, hQ⟩ := unit_factorization F U
  have hQsub : Subsingleton (Sheaf.H Q (n + 1)) :=
    h1 (frontier (U : Set X)) isClosed_frontier (frontier_interior_empty U) Q hQ
  have hKsub : Subsingleton (Sheaf.H K (n + 2)) := h2 K
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 x
    (@Subsingleton.elim (Sheaf.H Q (n + 1)) hQsub _ _)
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 x₁ rfl
    (@Subsingleton.elim (Sheaf.H K (n + 2)) hKsub _ _)
  refine ⟨y, ?_⟩
  rw [← hfac, ← ext_comp_mk0_comp, hy]
  exact hx₁
end N3
theorem unit_surjective_on_H : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) (h1 : ∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : Sheaf.H (pushRestrict F U) (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) = x
  := @N3.unit_surjective_on_H
namespace N0









theorem top_cohomology_pushRestrict_eq_zero {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) (h1 : ∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) {ι : Type v} (𝔘 : ι → Opens X) (hcov : (⨆ i, 𝔘 i) = ⊤) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hLeray : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι) : Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  have key : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := unit_surjective_on_H n h2 h1 F (𝔘 ω) x
    obtain ⟨c, hc, rfl⟩ := hLeray y
    obtain ⟨b, hb⟩ := cech_unit_coboundary 𝔘 ω n F c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [hb]; exact cechD_cechD _ 𝔘 n b
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    have hcb := κ.map_coboundary (pushRestrict F (𝔘 ω)) b (cechD_cechD _ 𝔘 n b)
    convert hcb using 2
  exact ⟨fun a b => (key a).trans (key b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
