import Mathlib

/-! No-outline target, lead-agent comparison, run C05, without a lead (v7.4.1: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof.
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

namespace N1
theorem cc_cons_le {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) {p : ℕ}
    (τ : Fin (p + 1) → ι) (ω : ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι) := by
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => exact inf_le_right
  | succ j => exact le_trans inf_le_left (iInf_le (fun i => 𝔘 (τ i)) j)

theorem cc_restr_congr {X : TopCat.{u}} {ι : Type v} {p : ℕ}
    (G : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X)
    (f : ∀ τ : Fin (p + 1) → ι, G.obj (op (cechInter 𝔘 τ))) (A : Opens X)
    (τ τ' : Fin (p + 1) → ι) (h : τ = τ') (h1 : A ≤ cechInter 𝔘 τ) (h2 : A ≤ cechInter 𝔘 τ') :
    (G.map (homOfLE h1).op).hom (f τ) = (G.map (homOfLE h2).op).hom (f τ') := by
  subst h
  rfl

theorem cc_res_comp {X : TopCat.{u}} (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : G.obj (op C)) :
    (G.map (homOfLE h1).op).hom ((G.map (homOfLE h2).op).hom x)
      = (G.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : G.map (homOfLE (h1.trans h2)).op = G.map (homOfLE h2).op ≫ G.map (homOfLE h1).op := by
    rw [← G.map_comp]
    rfl
  rw [e]
  rfl

def ccG {p : ℕ} (x : Fin (p + 3) × Fin (p + 2)) : Fin (p + 3) × Fin (p + 2) :=
  if h : x.2.val < x.1.val then
    (Fin.castSucc x.2, ⟨x.1.val - 1, by have := x.1.isLt; omega⟩)
  else
    (⟨x.2.val + 1, by have := x.2.isLt; omega⟩, ⟨x.1.val, by have := x.2.isLt; omega⟩)

theorem cc_val_succAbove {n : ℕ} (q : Fin (n + 1)) (i : Fin n) :
    (q.succAbove i).val = if i.val < q.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  split_ifs <;> simp_all [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] <;> omega

theorem ccG_fst_val {p : ℕ} (x : Fin (p + 3) × Fin (p + 2)) :
    (ccG x).1.val = if x.2.val < x.1.val then x.2.val else x.2.val + 1 := by
  unfold ccG
  split_ifs <;> simp

theorem ccG_snd_val {p : ℕ} (x : Fin (p + 3) × Fin (p + 2)) :
    (ccG x).2.val = if x.2.val < x.1.val then x.1.val - 1 else x.1.val := by
  unfold ccG
  split_ifs <;> simp

theorem cc_comp_swap {p : ℕ} (k : Fin (p + 3)) (j : Fin (p + 2)) :
    k.succAbove ∘ j.succAbove = (ccG (k, j)).1.succAbove ∘ (ccG (k, j)).2.succAbove := by
  funext m
  apply Fin.ext
  simp only [Function.comp_apply, cc_val_succAbove, ccG_fst_val, ccG_snd_val]
  split_ifs <;> omega

theorem cc_ccG_ccG {p : ℕ} (x : Fin (p + 3) × Fin (p + 2)) : ccG (ccG x) = x := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [ccG_fst_val, ccG_snd_val] <;> split_ifs <;> omega

theorem cech_d_sq {X : TopCat.{u}} {ι : Type v} (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain G.1 𝔘 p) :
    cechD G.1 𝔘 (p + 1) (cechD G.1 𝔘 p b) = 0 := by
  funext σ
  let T : Fin (p + 3) × Fin (p + 2) → G.1.obj (op (cechInter 𝔘 σ)) := fun x =>
    (((-1 : ℤ) ^ (x.1 : ℕ)) * (-1 : ℤ) ^ (x.2 : ℕ)) •
      (G.1.map (homOfLE ((cechInter_le 𝔘 σ x.1).trans
        (cechInter_le 𝔘 (σ ∘ x.1.succAbove) x.2))).op).hom
        (b ((σ ∘ x.1.succAbove) ∘ x.2.succAbove))
  have hsum : cechD G.1 𝔘 (p + 1) (cechD G.1 𝔘 p b) σ = ∑ x, T x := by
    rw [Fintype.sum_prod_type]
    simp only [cechD, map_sum, map_zsmul, Finset.smul_sum, smul_smul, cc_res_comp, T]
  rw [hsum]
  refine Finset.sum_involution (fun x _ => ccG x) ?_ ?_ ?_ ?_
  · intro x _
    have hcomp : (σ ∘ x.1.succAbove) ∘ x.2.succAbove
        = (σ ∘ (ccG x).1.succAbove) ∘ (ccG x).2.succAbove := by
      rw [Function.comp_assoc, Function.comp_assoc, cc_comp_swap x.1 x.2]
    have hX := cc_restr_congr G.1 𝔘 b (cechInter 𝔘 σ) _ _ hcomp
      ((cechInter_le 𝔘 σ x.1).trans (cechInter_le 𝔘 (σ ∘ x.1.succAbove) x.2))
      ((cechInter_le 𝔘 σ (ccG x).1).trans (cechInter_le 𝔘 (σ ∘ (ccG x).1.succAbove) (ccG x).2))
    have hs : ((-1 : ℤ) ^ (x.1 : ℕ)) * (-1 : ℤ) ^ (x.2 : ℕ)
        = -(((-1 : ℤ) ^ ((ccG x).1 : ℕ)) * (-1 : ℤ) ^ ((ccG x).2 : ℕ)) := by
      by_cases h : x.2.val < x.1.val
      · have e : (x.1 : ℕ) + (x.2 : ℕ) = ((ccG x).1 : ℕ) + ((ccG x).2 : ℕ) + 1 := by
          simp only [ccG, dif_pos h, Fin.val_castSucc]
          have := x.1.isLt
          omega
        rw [← pow_add, ← pow_add, e, pow_succ, mul_neg_one]
      · have e : ((ccG x).1 : ℕ) + ((ccG x).2 : ℕ) = (x.1 : ℕ) + (x.2 : ℕ) + 1 := by
          simp only [ccG, dif_neg h]
          omega
        rw [← pow_add, ← pow_add, e, pow_succ, mul_neg_one, neg_neg]
    simp only [T]
    rw [hs, hX, neg_smul, neg_add_cancel]
  · intro x _ _ heq
    have h1 := congrArg (fun y : Fin (p + 3) × Fin (p + 2) => (y.1 : ℕ)) heq
    have h2 := congrArg (fun y : Fin (p + 3) × Fin (p + 2) => (y.2 : ℕ)) heq
    simp only [ccG_fst_val, ccG_snd_val] at h1 h2
    split_ifs at h1 h2 <;> omega
  · intro x _
    exact Finset.mem_univ _
  · intro x _
    exact cc_ccG_ccG x
end N1
theorem cech_d_sq : ∀ {X : TopCat.{u}} {ι : Type v} (G : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain G.1 𝔘 p), cechD G.1 𝔘 (p + 1) (cechD G.1 𝔘 p b) = 0
  := @N1.cech_d_sq
namespace N2
theorem cc_cons_le {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) {p : ℕ}
    (τ : Fin (p + 1) → ι) (ω : ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι) := by
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => exact inf_le_right
  | succ j => exact le_trans inf_le_left (iInf_le (fun i => 𝔘 (τ i)) j)

theorem cc_restr_congr {X : TopCat.{u}} {ι : Type v} {p : ℕ}
    (G : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X)
    (f : ∀ τ : Fin (p + 1) → ι, G.obj (op (cechInter 𝔘 τ))) (A : Opens X)
    (τ τ' : Fin (p + 1) → ι) (h : τ = τ') (h1 : A ≤ cechInter 𝔘 τ) (h2 : A ≤ cechInter 𝔘 τ') :
    (G.map (homOfLE h1).op).hom (f τ) = (G.map (homOfLE h2).op).hom (f τ') := by
  subst h
  rfl

theorem cc_res_comp {X : TopCat.{u}} (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : G.obj (op C)) :
    (G.map (homOfLE h1).op).hom ((G.map (homOfLE h2).op).hom x)
      = (G.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : G.map (homOfLE (h1.trans h2)).op = G.map (homOfLE h2).op ≫ G.map (homOfLE h1).op := by
    rw [← G.map_comp]
    rfl
  rw [e]
  rfl

theorem cc_cons_succAbove {ι : Type v} {q : ℕ} (ω : ι) (σ : Fin (q + 1) → ι) (j : Fin (q + 1)) :
    (Fin.cons ω σ : Fin (q + 2) → ι) ∘ (Fin.succ j).succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
  funext i
  induction i using Fin.cases with
  | zero =>
    simp [Fin.succAbove_of_castSucc_lt _ _ (show Fin.castSucc (0 : Fin (q + 1)) < Fin.succ j by simp [Fin.lt_def])]
  | succ i' => simp [Fin.succ_succAbove_succ]

theorem cech_contract {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1))
    (hc : cechD F.1 𝔘 (p + 1) c = 0) :
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b := by
  refine ⟨fun τ => (F.1.map (homOfLE (cc_cons_le 𝔘 τ ω)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hc0 : cechD F.1 𝔘 (p + 1) c (Fin.cons ω σ) = 0 := congrFun hc _
  have hR := congrArg (F.1.map (homOfLE (cc_cons_le 𝔘 σ ω)).op).hom hc0
  unfold cechD at hR
  rw [Fin.sum_univ_succ, map_add, map_sum, map_zero] at hR
  have h0 : (F.1.map (homOfLE (cc_cons_le 𝔘 σ ω)).op).hom
      (((-1 : ℤ) ^ ((0 : Fin (p + 1 + 2)) : ℕ)) •
        (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
          (c (Fin.cons ω σ ∘ (0 : Fin (p + 1 + 2)).succAbove)))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [map_zsmul, cc_res_comp]
    simp only [Fin.val_zero, pow_zero, one_zsmul]
    exact cc_restr_congr F.1 𝔘 c _ _ _ (by funext i; simp [Fin.succAbove_zero]) _ _
  have hs : ∀ j : Fin (p + 2),
      (F.1.map (homOfLE (cc_cons_le 𝔘 σ ω)).op).hom
        (((-1 : ℤ) ^ ((Fin.succ j : Fin (p + 1 + 2)) : ℕ)) •
          (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j))).op).hom
            (c (Fin.cons ω σ ∘ (Fin.succ j).succAbove)))
      = -(((-1 : ℤ) ^ (j : ℕ)) •
          (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)).trans
              (cc_cons_le 𝔘 (σ ∘ j.succAbove) ω))).op).hom
            (c (Fin.cons ω (σ ∘ j.succAbove)))) := by
    intro j
    rw [map_zsmul, cc_res_comp, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    exact congrArg (fun z => -(((-1 : ℤ) ^ (j : ℕ)) • z))
      (cc_restr_congr F.1 𝔘 c _ _ _ (cc_cons_succAbove ω σ j) _ _)
  rw [Finset.sum_congr rfl (fun j _ => hs j), h0] at hR
  rw [Finset.sum_neg_distrib] at hR
  refine (add_neg_eq_zero.mp hR).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·)
    (cc_res_comp F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))
      (cc_cons_le 𝔘 (σ ∘ j.succAbove) ω) (c (Fin.cons ω (σ ∘ j.succAbove)))).symm
end N2
theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)) (hc : cechD F.1 𝔘 (p + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b
  := @N2.cech_contract
namespace N4
theorem epi_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) {F I : TopCat.Sheaf AddCommGrpCat.{u} X} (π : F ⟶ I) [Epi π] (z : Sheaf.H I (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ π) (add_zero (n + 1)) = z := by
  intro X _ n h2 F I π _ z
  have hS : (ShortComplex.mk (kernel.ι π) π (kernel.condition π)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel π) inferInstance inferInstance
  haveI := h2 (kernel π)
  obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS z (n₁ := n + 2) rfl (Subsingleton.elim _ _)
  exact ⟨w, hw⟩
end N4
theorem epi_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2)))
    {F I : TopCat.Sheaf AddCommGrpCat.{u} X} (π : F ⟶ I) [Epi π] (z : Sheaf.H I (n + 1)),
    ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ π) (add_zero (n + 1)) = z
  := @N4.epi_ext_surj
namespace N5
theorem mono_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {I G : TopCat.Sheaf AddCommGrpCat.{u} X} (ι : I ⟶ G) [Mono ι] (hQ : Subsingleton (Sheaf.H (cokernel ι) (n + 1))) (z : Sheaf.H G (n + 1)), ∃ t : Sheaf.H I (n + 1), Abelian.Ext.comp t (Abelian.Ext.mk₀ ι) (add_zero (n + 1)) = z := by
  intro X _ n I G ι _ hQ z
  have hS : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel ι) inferInstance inferInstance
  haveI := hQ
  obtain ⟨t, ht⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS z (Subsingleton.elim _ _)
  exact ⟨t, ht⟩
end N5
theorem mono_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    {I G : TopCat.Sheaf AddCommGrpCat.{u} X} (ι : I ⟶ G) [Mono ι]
    (hQ : Subsingleton (Sheaf.H (cokernel ι) (n + 1))) (z : Sheaf.H G (n + 1)),
    ∃ t : Sheaf.H I (n + 1), Abelian.Ext.comp t (Abelian.Ext.mk₀ ι) (add_zero (n + 1)) = z
  := @N5.mono_ext_surj
namespace N11
theorem stalk_map_surjective : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (g : A ⟶ B), Epi g → ∀ x : X, Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g.hom) := by
  intro X A B g hg x
  have hloc := (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} g).mpr hg
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks g.hom).mp hloc x
end N11
theorem stalk_map_surjective : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (g : A ⟶ B), Epi g → ∀ x : X, Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g.hom)
  := @N11.stalk_map_surjective
namespace N8



theorem stalk_cokernel_zero_of_surj : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) := by
  intro X A B f x hE
  have hsf := (AddCommGrpCat.epi_iff_surjective _).mp hE
  have hsπ := stalk_map_surjective (cokernel.π f) inferInstance x
  have hc : f.hom ≫ (cokernel.π f).hom = 0 := congrArg (fun k => k.hom) (cokernel.condition f)
  have h0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom = 0 := by
    rw [← Functor.map_comp, hc]
    exact Functor.map_zero _ _ _
  have hz : ∀ b, ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom) b = 0 := by
    intro b
    obtain ⟨a, rfl⟩ := hsf b
    exact ConcreteCategory.congr_hom h0 a
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun t s => ?_⟩
  obtain ⟨b, rfl⟩ := hsπ t
  obtain ⟨c, rfl⟩ := hsπ s
  rw [hz b, hz c]
end N8
theorem stalk_cokernel_zero_of_surj : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x)
  := @N8.stalk_cokernel_zero_of_surj
namespace N9
theorem stalk_unit_epi {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hx : x ∈ U) :
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  apply ConcreteCategory.epi_of_surjective
  intro t
  obtain ⟨V, m, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hVU : x ∈ V ⊓ U := by
    rw [← SetLike.mem_coe, Opens.coe_inf]
    exact ⟨m, hx⟩
  let r' : F.1.obj (op (V ⊓ U)) := r
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hVU) r', ?_⟩
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hVU (unitPushRestrict F U).hom r').trans
    (TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hVU r)
end N9
theorem stalk_unit_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N9.stalk_unit_epi
namespace N12
theorem sections_empty_subsingleton {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (W : Opens X) (h : W = ⊥) : Subsingleton (F.1.obj (Opposite.op W)) := by
  have hT := TopCat.Sheaf.isTerminalOfEqEmpty F h
  have hz : ∀ x : F.1.obj (Opposite.op W), x = 0 := by
    intro x
    have key := hT.hom_ext (𝟙 (F.1.obj (Opposite.op W))) 0
    have h1 := congrArg (fun f => (ConcreteCategory.hom f) x) key
    simpa using h1
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩
end N12
theorem sections_empty_subsingleton : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (W : Opens X), W = ⊥ → Subsingleton (F.1.obj (Opposite.op W))
  := @N12.sections_empty_subsingleton
namespace N10



theorem stalk_pushRestrict_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  have key : ∀ t : ((TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u})), t = 0 := by
    intro t
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
    let W : Opens X := ⟨(V : Set X) ∩ (closure (U : Set X))ᶜ, V.isOpen.inter isClosed_closure.isOpen_compl⟩
    have hxW : x ∈ W := show x ∈ (V : Set X) ∩ (closure (U : Set X))ᶜ from ⟨hxV, hx⟩
    have hWV : W ≤ V := by
      intro y hy
      exact hy.1
    have hWU : W ⊓ U = ⊥ := by
      refine eq_bot_iff.mpr (fun y hy => ?_)
      exact absurd (subset_closure hy.2 : y ∈ closure (U : Set X)) hy.1.2
    have hsub : Subsingleton ((pushRestrict F U).1.obj (Opposite.op W)) :=
      sections_empty_subsingleton F (W ⊓ U) hWU
    have h0 : (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hWV).op)) s = 0 :=
      Subsingleton.elim _ _
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE hWV) x hxW s, h0]
    simp
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun t s' => ?_⟩
  rw [key t, key s']
end N10
theorem stalk_pushRestrict_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N10.stalk_pushRestrict_zero
namespace N6









theorem cokernel_stalk_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x) := by
  intro X F U x hx
  by_cases hxU : x ∈ U
  · have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom := by
      rw [← Functor.map_comp]
      exact congrArg (fun k => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map k.hom) (Abelian.image.fac (unitPushRestrict F U))
    have hE := stalk_unit_epi F U x hxU
    rw [← hcomp] at hE
    exact stalk_cokernel_zero_of_surj _ x (epi_of_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom) _)
  · have hxc : x ∉ closure (U : Set X) := fun h => hx ⟨h, fun hi => hxU (interior_subset hi)⟩
    have hz := stalk_pushRestrict_zero F U x hxc
    have : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom) := ⟨fun g h _ => hz.eq_of_src g h⟩
    exact stalk_cokernel_zero_of_surj _ x inferInstance
end N6
theorem cokernel_stalk_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ frontier (U : Set X) →
    IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x)
  := @N6.cokernel_stalk_isZero
namespace N7
theorem interior_frontier_open_empty {X : TopCat.{u}} (U : Opens X) :
    interior (frontier (U : Set X)) = ∅ := by
  ext x
  refine ⟨fun hx => ?_, fun hx => False.elim hx⟩
  have hfr : x ∈ frontier (U : Set X) := interior_subset hx
  have hcl : x ∈ closure (U : Set X) := hfr.1
  obtain ⟨y, hyV, hyU⟩ :=
    mem_closure_iff.1 hcl (interior (frontier (U : Set X))) isOpen_interior hx
  have hyfr : y ∈ frontier (U : Set X) := interior_subset hyV
  have hyint : y ∈ interior (U : Set X) := by
    rw [U.isOpen.interior_eq]
    exact hyU
  exact hyfr.2 hyint
end N7
theorem interior_frontier_open_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N7.interior_frontier_open_empty
namespace N3




















theorem ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) (h1 : ∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : Sheaf.H (pushRestrict F U) (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = x := by
  intro X _ n h2 h1 F U x
  have hcok : Subsingleton (Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F U))) (n + 1)) :=
    h1 (frontier (U : Set X)) isClosed_frontier (interior_frontier_open_empty U)
      (cokernel (Abelian.image.ι (unitPushRestrict F U)))
      (fun y hy => cokernel_stalk_isZero F U y hy)
  obtain ⟨t, ht⟩ := mono_ext_surj n (Abelian.image.ι (unitPushRestrict F U)) hcok x
  obtain ⟨w, hw⟩ := epi_ext_surj n h2 (Abelian.factorThruImage (unitPushRestrict F U)) t
  refine ⟨w, ?_⟩
  have key : Abelian.Ext.comp w (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) =
      Abelian.Ext.comp (Abelian.Ext.comp w (Abelian.Ext.mk₀ (Abelian.factorThruImage (unitPushRestrict F U))) (add_zero (n + 1)))
        (Abelian.Ext.mk₀ (Abelian.image.ι (unitPushRestrict F U))) (add_zero (n + 1)) := by
    conv_lhs => rw [← Abelian.image.fac (unitPushRestrict F U), ← Abelian.Ext.mk₀_comp_mk₀]
    exact (Abelian.Ext.comp_assoc _ _ _ (add_zero (n + 1)) (add_zero 0) (by omega)).symm
  rw [key, hw, ht]
end N3
theorem ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) (h1 : ∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : Sheaf.H (pushRestrict F U) (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = x
  := @N3.ext_surj
namespace N0









theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 h1 ι 𝔘 hcov κ F hLeray ω
  have gen : ∀ (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0), (∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, d = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) → κ.map (pushRestrict F (𝔘 ω)) d hd = 0 := by
    rintro d hd ⟨b, rfl⟩
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b _
  have zero : ∀ a : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), a = 0 := by
    intro a
    obtain ⟨y, hy⟩ := ext_surj n h2 h1 F (𝔘 ω) a
    obtain ⟨c, hc, hκ⟩ := hLeray y
    subst hκ
    subst hy
    obtain ⟨b, hb⟩ := cech_contract F 𝔘 ω n c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [hb]
      exact cech_d_sq _ 𝔘 n b
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    exact gen _ hc' ⟨b, hb⟩
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
