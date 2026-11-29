import Mathlib

/-! No-outline target, team run T10 (framing stage, v7.4, xhigh, true record): assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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

namespace N6
theorem unit_succAbove_val {n : ℕ} (k : Fin (n + 1)) (i : Fin n) :
    (k.succAbove i).val = if i.val < k.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 <;> simp_all [Fin.lt_def] <;> omega

theorem unit_neg_one_pow (e e' : ℕ) (h : e' + 1 = e ∨ e + 1 = e') :
    (-1 : ℤ) ^ e' = -((-1 : ℤ) ^ e) := by
  rcases h with h | h
  · subst h; rw [pow_succ]; ring
  · subst h; rw [pow_succ]; ring

theorem unit_restr_comp {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {V W Z : Opens X}
    (h1 : W ≤ V) (h2 : Z ≤ W) (s : P.obj (op V)) :
    (P.map (homOfLE h2).op).hom ((P.map (homOfLE h1).op).hom s) = (P.map (homOfLE (h2.trans h1)).op).hom s :=
  congrArg (fun φ => φ.hom s) (P.map_comp (homOfLE h1).op (homOfLE h2).op).symm

theorem unit_restr_congr {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (A : Opens X) {τ τ' : Fin (p + 1) → ι} (h : τ = τ')
    (hA : A ≤ cechInter 𝔘 τ) (hA' : A ≤ cechInter 𝔘 τ') (c : CechCochain P 𝔘 p) :
    (P.map (homOfLE hA).op).hom (c τ) = (P.map (homOfLE hA').op).hom (c τ') := by
  subst h
  rfl

/-- First coordinate of the pair involution: `k.succAbove l`. -/
def unitI1 (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) : Fin (p + 3) :=
  if h : x.2.val < x.1.val then ⟨x.2.val, by have := x.2.isLt; omega⟩
  else ⟨x.2.val + 1, by have := x.2.isLt; omega⟩

/-- Second coordinate of the pair involution: the position of `k` after removing `k.succAbove l`. -/
def unitI2 (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) : Fin (p + 2) :=
  if h : x.2.val < x.1.val then ⟨x.1.val - 1, by have := x.1.isLt; omega⟩
  else ⟨x.1.val, by have := x.1.isLt; have := x.2.isLt; omega⟩

def unitInv (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) : Fin (p + 3) × Fin (p + 2) :=
  (unitI1 p x, unitI2 p x)

theorem unit_I1_val (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    (unitI1 p x).val = if x.2.val < x.1.val then x.2.val else x.2.val + 1 := by
  unfold unitI1
  split_ifs with h <;> simp [h]

theorem unit_I2_val (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    (unitI2 p x).val = if x.2.val < x.1.val then x.1.val - 1 else x.1.val := by
  unfold unitI2
  split_ifs with h <;> simp [h]

theorem unit_inv_inv (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) : unitInv p (unitInv p x) = x := by
  have := x.1.isLt
  have := x.2.isLt
  apply Prod.ext <;> apply Fin.ext <;> simp only [unitInv, unit_I1_val, unit_I2_val] <;> split_ifs <;> omega

theorem unit_inv_ne (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) : unitInv p x ≠ x := by
  intro h
  have h1 := congrArg (fun y : Fin (p + 3) × Fin (p + 2) => y.1.val) h
  have := x.1.isLt
  have := x.2.isLt
  simp only [unitInv, unit_I1_val] at h1
  split_ifs at h1 <;> omega

theorem unit_sign (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    (-1 : ℤ) ^ ((unitInv p x).1.val + (unitInv p x).2.val) = -((-1 : ℤ) ^ (x.1.val + x.2.val)) := by
  have := x.1.isLt
  have := x.2.isLt
  simp only [unitInv, unit_I1_val, unit_I2_val]
  split_ifs with h <;> exact unit_neg_one_pow _ _ (by omega)

theorem unit_perm (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) (j : Fin (p + 1)) :
    (unitInv p x).1.succAbove ((unitInv p x).2.succAbove j) = x.1.succAbove (x.2.succAbove j) := by
  apply Fin.ext
  have := x.1.isLt
  have := x.2.isLt
  have := j.isLt
  simp only [unit_succAbove_val, unitInv, unit_I1_val, unit_I2_val]
  split_ifs <;> omega

/-- The summand of the double Čech sum, indexed by a pair `x = (k, l)`. -/
def unitR {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X)
    {p : ℕ} (c : CechCochain P 𝔘 p) (σ : Fin (p + 3) → ι) (x : Fin (p + 3) × Fin (p + 2)) :
    P.obj (op (cechInter 𝔘 σ)) :=
  (P.map (homOfLE ((cechInter_le 𝔘 σ x.1).trans (cechInter_le 𝔘 (σ ∘ x.1.succAbove) x.2))).op).hom
    (c (σ ∘ x.1.succAbove ∘ x.2.succAbove))

theorem unit_R_eq {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (c : CechCochain P 𝔘 p) (σ : Fin (p + 3) → ι)
    (x : Fin (p + 3) × Fin (p + 2)) :
    unitR P 𝔘 c σ (unitInv p x) = unitR P 𝔘 c σ x := by
  have hτ : (σ ∘ (unitInv p x).1.succAbove ∘ (unitInv p x).2.succAbove)
      = (σ ∘ x.1.succAbove ∘ x.2.succAbove) :=
    funext fun j => congrArg σ (unit_perm p x j)
  unfold unitR
  exact unit_restr_congr P 𝔘 (cechInter 𝔘 σ) hτ _ _ c

theorem unit_cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain P 𝔘 p), cechD P 𝔘 (p + 1) (cechD P 𝔘 p c) = 0 := by
  intro X ι P 𝔘 p c
  funext σ
  have expand : cechD P 𝔘 (p + 1) (cechD P 𝔘 p c) σ
      = ∑ x : Fin (p + 3) × Fin (p + 2), ((-1 : ℤ) ^ (x.1.val + x.2.val)) • unitR P 𝔘 c σ x := by
    simp only [cechD, map_sum, map_zsmul, Finset.smul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [smul_smul, ← pow_add]
    congr 1
    exact unit_restr_comp P _ _ _
  rw [expand]
  refine Finset.sum_involution (fun x _ => unitInv p x) ?_ ?_ ?_ ?_
  · intro x _
    rw [unit_R_eq P 𝔘 c σ x, unit_sign p x]
    simp [neg_smul]
  · intro x _ _
    exact unit_inv_ne p x
  · intro x _
    exact Finset.mem_univ _
  · intro x _
    exact unit_inv_inv p x
end N6
theorem unit_cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain P 𝔘 p), cechD P 𝔘 (p + 1) (cechD P 𝔘 p c) = 0
  := @N6.unit_cechD_cechD
namespace N7
theorem hz_restr_comp {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {V W Z : Opens X}
    (h1 : W ≤ V) (h2 : Z ≤ W) (s : P.obj (op V)) :
    (P.map (homOfLE h2).op).hom ((P.map (homOfLE h1).op).hom s) = (P.map (homOfLE (h2.trans h1)).op).hom s :=
  congrArg (fun φ => φ.hom s) (P.map_comp (homOfLE h1).op (homOfLE h2).op).symm

theorem hz_restr_congr {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (A : Opens X) {τ τ' : Fin (p + 1) → ι} (h : τ = τ')
    (hA : A ≤ cechInter 𝔘 τ) (hA' : A ≤ cechInter 𝔘 τ') (c : CechCochain P 𝔘 p) :
    (P.map (homOfLE hA).op).hom (c τ) = (P.map (homOfLE hA').op).hom (c τ') := by
  subst h
  rfl

theorem hz_cons_ge {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {m : ℕ} (τ : Fin (m + 1) → ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (m + 2) → ι) := by
  refine le_iInf fun k => ?_
  cases k using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact inf_le_right
  | succ j => simp only [Fin.cons_succ]; exact inf_le_left.trans (iInf_le (fun i => 𝔘 (τ i)) j)

theorem hz_zsmul_succ {M : Type*} [AddCommGroup M] (k : ℕ) (B : M) :
    ((-1 : ℤ) ^ (k + 1)) • B = -(((-1 : ℤ) ^ k) • B) := by
  rw [pow_succ, mul_neg_one]
  exact neg_smul _ _

theorem hz_key {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X)
    (ω : ι) (n : ℕ) (c : CechCochain P 𝔘 (n + 1)) (σ : Fin (n + 2) → ι)
    (hc : cechD P 𝔘 (n + 1) c (Fin.cons ω σ) = 0) :
    (P.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ)
      = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
          ((restrictPush P (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
            ((P.map (homOfLE (hz_cons_ge 𝔘 ω (σ ∘ k.succAbove))).op).hom
              (c (Fin.cons ω (σ ∘ k.succAbove)))) := by
  have e0 : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext i
    simp [Fin.succAbove_zero]
  have ek : ∀ k : Fin (n + 2), (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (k.succ).succAbove
      = Fin.cons ω (σ ∘ k.succAbove) := by
    intro k
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.succ_succAbove_succ]
  have hc1 : ∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      (P.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) j)).op).hom
        (c ((Fin.cons ω σ) ∘ j.succAbove)) = 0 := hc
  rw [Fin.sum_univ_succ] at hc1
  have hc2 := congrArg (fun y => (P.map (homOfLE (hz_cons_ge 𝔘 ω σ)).op).hom y) hc1
  simp only [map_add, map_sum, map_zsmul, map_zero, Fin.val_zero, pow_zero, one_zsmul,
    Fin.val_succ] at hc2
  have t0 : (P.map (homOfLE (hz_cons_ge 𝔘 ω σ)).op).hom
      ((P.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
        (c ((Fin.cons ω σ) ∘ (0 : Fin (n + 3)).succAbove)))
      = (P.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [hz_restr_comp]
    exact hz_restr_congr P 𝔘 _ e0 _ _ c
  have tk : ∀ k : Fin (n + 2), (P.map (homOfLE (hz_cons_ge 𝔘 ω σ)).op).hom
      ((P.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k.succ)).op).hom
        (c ((Fin.cons ω σ) ∘ (k.succ).succAbove)))
      = (P.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)).trans
          (hz_cons_ge 𝔘 ω (σ ∘ k.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    intro k
    rw [hz_restr_comp]
    exact hz_restr_congr P 𝔘 _ (ek k) _ _ c
  have tk2 : ∀ k : Fin (n + 2),
      ((restrictPush P (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
        ((P.map (homOfLE (hz_cons_ge 𝔘 ω (σ ∘ k.succAbove))).op).hom
          (c (Fin.cons ω (σ ∘ k.succAbove))))
      = (P.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)).trans
          (hz_cons_ge 𝔘 ω (σ ∘ k.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    intro k
    exact hz_restr_comp P _ _ _
  simp only [t0, tk] at hc2
  simp only [hz_zsmul_succ, Finset.sum_neg_distrib] at hc2
  simp only [tk2]
  exact add_neg_eq_zero.mp hc2

theorem unit_cechMap_eq_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι F 𝔘 ω n c hc
  refine ⟨fun τ => (F.1.map (homOfLE (hz_cons_ge 𝔘 ω τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  exact hz_key F.1 𝔘 ω n c σ (congrFun hc (Fin.cons ω σ))
end N7
theorem unit_cechMap_eq_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N7.unit_cechMap_eq_coboundary
namespace N1






theorem unit_cech_image_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) (hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0), κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc' = 0 := by
  intro X _ ι 𝔘 ω n κ F c hc hc'
  obtain ⟨b, hb⟩ := unit_cechMap_eq_coboundary F 𝔘 ω n c hc
  revert hc'
  rw [hb]
  intro hc'
  exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b (unit_cechD_cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b)
end N1
theorem unit_cech_image_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) (hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0), κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc' = 0
  := @N1.unit_cech_image_zero
namespace N2
theorem cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)) (hc : cechD F.1 𝔘 (p + 1) c = 0), cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0 := by
  intro X ι F G f 𝔘 p c hc
  have comm : cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = cechMap f.hom 𝔘 (p + 2) (cechD F.1 𝔘 (p + 1) c) := by
    funext σ
    simp only [cechD, cechMap]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_zsmul]
    congr 1
    exact (congrArg (fun φ => φ.hom (c (σ ∘ k.succAbove))) (f.hom.naturality (homOfLE (cechInter_le 𝔘 σ k)).op)).symm
  rw [comm, hc]
  funext σ
  exact map_zero _
end N2
theorem cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)) (hc : cechD F.1 𝔘 (p + 1) c = 0), cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0
  := @N2.cechMap_cocycle
namespace N3
theorem frontier_closed_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (frontier (U : Set X)) ∧ interior (frontier (U : Set X)) = ∅ := by
  intro X U
  refine ⟨isClosed_frontier, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hV : interior (frontier (U : Set X)) ∈ nhds x := isOpen_interior.mem_nhds hx
  have hxcl : x ∈ closure (U : Set X) := frontier_subset_closure (interior_subset hx)
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff_nhds.1 hxcl _ hV
  have hyF : y ∈ frontier (U : Set X) := interior_subset hyV
  exact hyF.2 (by rw [U.isOpen.interior_eq]; exact hyU)
end N3
theorem frontier_closed_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (frontier (U : Set X)) ∧ interior (frontier (U : Set X)) = ∅
  := @N3.frontier_closed_interior_empty
namespace N8
theorem stalk_cokernel_pi_epi : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) := by
  intro X _ F U x
  have hepi : Epi (cokernel.π (unitPushRestrict F U)) := inferInstance
  have hls : CategoryTheory.Sheaf.IsLocallySurjective (cokernel.π (unitPushRestrict F U)) :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} _).2 hepi
  have hpre : TopCat.Presheaf.IsLocallySurjective (cokernel.π (unitPushRestrict F U)).hom := hls
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).1 hpre x
  exact (AddCommGrpCat.epi_iff_surjective _).2 hsurj
end N8
theorem stalk_cokernel_pi_epi : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom)
  := @N8.stalk_cokernel_pi_epi
namespace N9
theorem unit_stalk_epi : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X _ F U x hxU
  refine (AddCommGrpCat.epi_iff_surjective _).2 ?_
  intro y
  obtain ⟨V, hxV, t, ht⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 y
  have hmem : x ∈ V ⊓ U := by
    first
      | exact ⟨hxV, hxU⟩
      | simp [hxV, hxU]
  refine ⟨TopCat.Presheaf.germ (F.1) (V ⊓ U) x hmem t, ?_⟩
  have key := TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hmem (unitPushRestrict F U).hom t
  have key2 := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hmem t
  subst ht
  exact key.trans key2
end N9
theorem unit_stalk_epi : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N9.unit_stalk_epi
namespace N10
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X _ F U x hx
  let C : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hbot : ∀ V : Opens X, V ⊓ C ⊓ U = ⊥ := by
    intro V
    apply SetLike.coe_injective
    rw [TopologicalSpace.Opens.coe_bot]
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨⟨_, hyC⟩, hyU⟩
    exact hyC (subset_closure hyU)
  have hgerm : ∀ (V : Opens X) (hxV : x ∈ V), TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV = 0 := by
    intro V hxV
    have hW : x ∈ V ⊓ C := ⟨hxV, hx⟩
    have hz : IsZero ((pushRestrict F U).1.obj (op (V ⊓ C))) :=
      (TopCat.Sheaf.isTerminalOfEqEmpty F (hbot V)).isZero
    rw [← TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ C ≤ V)) x hW]
    rw [IsZero.eq_of_src hz (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ C) x hW) 0, comp_zero]
  rw [IsZero.iff_id_eq_zero]
  apply TopCat.Presheaf.stalk_hom_ext
  intro V hxV
  rw [Category.comp_id, comp_zero, hgerm V hxV]
end N10
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N10.pushRestrict_stalk_zero
namespace N4









theorem unit_coker_stalk_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X _ F U x hx
  have hxU : x ∈ (U : Set X) ∨ x ∉ closure (U : Set X) := by
    by_cases h : x ∈ (U : Set X)
    · exact Or.inl h
    · right
      intro hcl
      apply hx
      refine ⟨hcl, ?_⟩
      rw [U.isOpen.interior_eq]
      exact h
  have hK := stalk_cokernel_pi_epi F U x
  rcases hxU with hxU | hxcl
  · have hE := unit_stalk_epi F U x hxU
    have h0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 := by
      have hc : unitPushRestrict F U ≫ cokernel.π (unitPushRestrict F U) = 0 := cokernel.condition _
      have hc' : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 := by
        have h := congrArg (fun f => f.hom) hc
        exact h
      rw [← Functor.map_comp, hc', Functor.map_zero]
    rw [(IsZero.iff_id_eq_zero _)]
    have hp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 :=
      (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)).1 (by rw [h0, comp_zero])
    exact (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom)).1 (by rw [hp]; rfl)
  · have hG := pushRestrict_stalk_zero F U x hxcl
    exact @IsZero.of_epi _ _ _ _ _ _ hK hG
end N4
theorem unit_coker_stalk_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N4.unit_coker_stalk_zero
namespace N5
theorem les_injective : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G) (hzero : ∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _) = 0), ∀ x y : Sheaf.H G (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (cokernel.π η)) (add_zero _) = Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π η)) (add_zero _) → x = y := by
  intro X _ n h2 F G η hzero x y hxy
  have hC : (ShortComplex.mk (kernel.ι (cokernel.π η)) (cokernel.π η) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_kernel _)
  have hA : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage η)) (Abelian.factorThruImage η) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_kernel _)
  have hfac : Abelian.factorThruImage η ≫ kernel.ι (cokernel.π η) = η := Abelian.image.fac η
  have h0 : ((x : Abelian.Ext _ _ _) + -(y : Abelian.Ext _ _ _)).comp (Abelian.Ext.mk₀ (cokernel.π η)) (add_zero _) = 0 := by
    rw [Abelian.Ext.add_comp, Abelian.Ext.neg_comp, hxy]
    exact add_neg_cancel _
  obtain ⟨z₁, hz₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hC _ h0
  have hvan : z₁.comp hA.extClass rfl = 0 := @Subsingleton.elim (Sheaf.H _ (n + 2)) (h2 _) _ _
  obtain ⟨z₂, hz₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hA z₁ rfl hvan
  have key : ((x : Abelian.Ext _ _ _) + -(y : Abelian.Ext _ _ _)) = 0 := by
    rw [← hz₁, ← hz₂, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, hfac]
    exact hzero z₂
  exact add_neg_eq_zero.mp key
end N5
theorem les_injective : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G) (hzero : ∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _) = 0), ∀ x y : Sheaf.H G (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (cokernel.π η)) (add_zero _) = Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π η)) (add_zero _) → x = y
  := @N5.les_injective
namespace N0















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hZ ι 𝔘 hcov κ F hLeray ω
  have hA : ∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc (cechMap_cocycle F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) 𝔘 n c hc)]
    exact unit_cech_image_zero 𝔘 ω n κ F c hc _
  have hcl := frontier_closed_interior_empty (𝔘 ω)
  have hcoker : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hZ (frontier ((𝔘 ω : Opens X) : Set X)) hcl.1 hcl.2 _ (unit_coker_stalk_zero F (𝔘 ω))
  haveI := hcoker
  exact ⟨fun x y => les_injective n h2 F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) hA x y (Subsingleton.elim _ _)⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
