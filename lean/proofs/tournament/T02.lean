import Mathlib

/-! No-outline target, team run T02 (platform stage, v7.3, medium effort, LeanSearch, true-record framing): assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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
variable {X : TopCat.{u}}

lemma cddAux_res_comp {F : TopCat.Presheaf AddCommGrpCat.{u} X} {a b c : Opens X}
    (h1 : a ≤ b) (h2 : b ≤ c) (x : F.obj (op c)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
      = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op = F.map (homOfLE (h1.trans h2)).op := by
    rw [← F.map_comp]; rfl
  exact congrArg (fun f => f.hom x) e

lemma cddAux_comp_eq {F : TopCat.Presheaf AddCommGrpCat.{u} X} {A B B' C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (h1' : A ≤ B') (h2' : B' ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
      = (F.map (homOfLE h1').op).hom ((F.map (homOfLE h2').op).hom x) := by
  rw [cddAux_res_comp, cddAux_res_comp]

lemma cddAux_back_forth {F : TopCat.Presheaf AddCommGrpCat.{u} X} {A B : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ A) (x : F.obj (op A)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = x := by
  rw [cddAux_res_comp]
  exact congrArg (fun f => f.hom x) (F.map_id (op A))

lemma cddAux_term_congr {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X)
    {q p : ℕ} (b : CechCochain F U q) (σ : Fin (p + 1) → ι)
    {τ₁ τ₂ : Fin (q + 1) → ι} (h1 : cechInter U σ ≤ cechInter U τ₁)
    (h2 : cechInter U σ ≤ cechInter U τ₂) (hτ : τ₁ = τ₂) :
    (F.map (homOfLE h1).op).hom (b τ₁) = (F.map (homOfLE h2).op).hom (b τ₂) := by
  subst hτ; rfl

theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)),
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c = 0 → ∃ b, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = c := by
  intro X ι 𝔘 n F ω c hc
  have hW : ∀ {m : ℕ} (τ : Fin (m + 1) → ι),
      cechInter 𝔘 (Fin.cons ω τ : Fin (m + 2) → ι) ⊓ 𝔘 ω = cechInter 𝔘 τ ⊓ 𝔘 ω := by
    intro m τ
    apply le_antisymm
    · unfold cechInter
      exact inf_le_inf_right _ (le_iInf fun k => iInf_le (fun j : Fin (m + 2) => 𝔘 ((Fin.cons ω τ : Fin (m + 2) → ι) j)) k.succ)
    · refine le_inf ?_ inf_le_right
      refine le_iInf fun k => ?_
      refine Fin.cases ?_ (fun k' => ?_) k
      · simp only [Fin.cons_zero]
        exact inf_le_right
      · simp only [Fin.cons_succ]
        exact inf_le_left.trans (iInf_le (fun j => 𝔘 (τ j)) k')
  refine ⟨fun τ => (F.1.map (homOfLE (hW τ).symm.le).op).hom (c (Fin.cons ω τ)), ?_⟩
  refine funext fun σ => ?_
  have hc0 : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c (Fin.cons ω σ) = 0 :=
    congrArg (fun f => f (Fin.cons ω σ)) hc
  simp only [cechD] at hc0 ⊢
  have hz : (Fin.cons ω σ : Fin (n + 1 + 2) → ι) ∘ (0 : Fin (n + 1 + 2)).succAbove = σ := by
    funext x
    simp [Fin.succAbove_zero]
  have h2a : cechInter 𝔘 (Fin.cons ω σ : Fin (n + 1 + 2) → ι) ≤ cechInter 𝔘 σ :=
    (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 1 + 2) → ι) 0).trans (le_of_eq (congrArg (cechInter 𝔘) hz))
  have hsumF : ∑ k : Fin (n + 1 + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω)
        (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 1 + 2) → ι) k))).op).hom
        (c ((Fin.cons ω σ : Fin (n + 1 + 2) → ι) ∘ k.succAbove)) = 0 := hc0
  have hA : ((-1 : ℤ) ^ ((0 : Fin (n + 1 + 2)) : ℕ)) •
      (F.1.map (homOfLE (hW σ).symm.le).op).hom
      ((F.1.map (homOfLE (inf_le_inf_right (𝔘 ω)
        (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 1 + 2) → ι) 0))).op).hom
        (c ((Fin.cons ω σ : Fin (n + 1 + 2) → ι) ∘ (0 : Fin (n + 1 + 2)).succAbove)))
      = (c σ : F.1.obj (op (cechInter 𝔘 σ ⊓ 𝔘 ω))) := by
    simp only [Fin.val_zero, pow_zero, one_zsmul]
    have e := cddAux_term_congr (pushRestrict F (𝔘 ω)).1 𝔘 c (Fin.cons ω σ)
      (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 1 + 2) → ι) 0) h2a hz
    refine (congrArg (fun x => (F.1.map (homOfLE (hW σ).symm.le).op).hom x) e).trans ?_
    exact cddAux_back_forth (F := F.1) (hW σ).symm.le (inf_le_inf_right (𝔘 ω) h2a) (c σ)
  have hB : ∀ j : Fin (n + 1 + 1),
      (F.1.map (homOfLE (hW σ).symm.le).op).hom
        ((F.1.map (homOfLE (inf_le_inf_right (𝔘 ω)
          (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 1 + 2) → ι) j.succ))).op).hom
          (c ((Fin.cons ω σ : Fin (n + 1 + 2) → ι) ∘ j.succ.succAbove)))
      = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom
          ((F.1.map (homOfLE (hW (σ ∘ j.succAbove)).symm.le).op).hom
            (c (Fin.cons ω (σ ∘ j.succAbove)))) := by
    intro j
    have htup : (Fin.cons ω σ : Fin (n + 1 + 2) → ι) ∘ j.succ.succAbove
        = Fin.cons ω (σ ∘ j.succAbove) := by
      funext x
      refine Fin.cases ?_ (fun x' => ?_) x
      · simp
      · simp
    have h2 : cechInter 𝔘 (Fin.cons ω σ : Fin (n + 1 + 2) → ι)
        ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ j.succAbove) : Fin (n + 2) → ι) :=
      (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 1 + 2) → ι) j.succ).trans
        (le_of_eq (congrArg (cechInter 𝔘) htup))
    have e := cddAux_term_congr (pushRestrict F (𝔘 ω)).1 𝔘 c (Fin.cons ω σ)
      (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 1 + 2) → ι) j.succ) h2 htup
    refine (congrArg (fun x => (F.1.map (homOfLE (hW σ).symm.le).op).hom x) e).trans ?_
    exact cddAux_comp_eq (F := F.1) (hW σ).symm.le (inf_le_inf_right (𝔘 ω) h2)
      (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)) (hW (σ ∘ j.succAbove)).symm.le
      (c (Fin.cons ω (σ ∘ j.succAbove)))
  have h1 := congrArg (fun x => (F.1.map (homOfLE (hW σ).symm.le).op).hom x) hsumF
  simp only [map_sum, map_zsmul, map_zero] at h1
  rw [Fin.sum_univ_succ] at h1
  simp only [hA, hB, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib] at h1
  have h3 := eq_neg_of_add_eq_zero_left h1
  rw [neg_neg] at h3
  exact h3.symm
end N1
theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)),
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c = 0 → ∃ b, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = c
  := @N1.cech_contract
namespace N2
variable {X : TopCat.{u}}

lemma cddAux_res_comp {F : TopCat.Presheaf AddCommGrpCat.{u} X} {a b c : Opens X}
    (h1 : a ≤ b) (h2 : b ≤ c) (x : F.obj (op c)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
      = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op = F.map (homOfLE (h1.trans h2)).op := by
    rw [← F.map_comp]; rfl
  exact congrArg (fun f => f.hom x) e

lemma cddAux_term_congr {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X)
    {q p : ℕ} (b : CechCochain F U q) (σ : Fin (p + 1) → ι)
    {τ₁ τ₂ : Fin (q + 1) → ι} (h1 : cechInter U σ ≤ cechInter U τ₁)
    (h2 : cechInter U σ ≤ cechInter U τ₂) (hτ : τ₁ = τ₂) :
    (F.map (homOfLE h1).op).hom (b τ₁) = (F.map (homOfLE h2).op).hom (b τ₂) := by
  subst hτ; rfl

/-- partner index pair for the involution on pairs (k, j) -/
def cddAux_g {n : ℕ} (k : Fin (n + 3)) (j : Fin (n + 2)) : Fin (n + 3) × Fin (n + 2) :=
  if h : k.val ≤ j.val then (j.succ, ⟨k.val, by have := j.isLt; omega⟩)
  else (j.castSucc, ⟨k.val - 1, by have := k.isLt; omega⟩)

lemma cddAux_pt {n : ℕ} (k : Fin (n + 3)) (j : Fin (n + 2)) (x : Fin (n + 1)) :
    k.succAbove (j.succAbove x) = (cddAux_g k j).1.succAbove ((cddAux_g k j).2.succAbove x) := by
  unfold cddAux_g
  apply Fin.ext
  unfold Fin.succAbove
  split_ifs <;> simp_all [Fin.ext_iff, Fin.lt_def, Fin.le_def] <;> omega

lemma cddAux_g_ne {n : ℕ} (k : Fin (n + 3)) (j : Fin (n + 2)) : cddAux_g k j ≠ (k, j) := by
  intro h
  unfold cddAux_g at h
  split_ifs at h with hk
  · simp [Fin.ext_iff] at h <;> omega
  · simp [Fin.ext_iff] at h <;> omega

lemma cddAux_g_inv {n : ℕ} (k : Fin (n + 3)) (j : Fin (n + 2)) :
    cddAux_g (cddAux_g k j).1 (cddAux_g k j).2 = (k, j) := by
  by_cases h : k.val ≤ j.val
  · have e : cddAux_g k j = (j.succ, ⟨k.val, lt_of_le_of_lt h j.isLt⟩) := by
      unfold cddAux_g; exact dif_pos h
    rw [e]
    unfold cddAux_g
    split_ifs with h3
    · exfalso; simp at h3; omega
    · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp <;> omega
  · have e : cddAux_g k j = (j.castSucc, ⟨k.val - 1, by have := k.isLt; omega⟩) := by
      unfold cddAux_g; exact dif_neg h
    rw [e]
    unfold cddAux_g
    split_ifs with h3
    · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp <;> omega
    · exfalso; simp at h3; omega

lemma cddAux_sign {n : ℕ} (k : Fin (n + 3)) (j : Fin (n + 2)) :
    (-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (j : ℕ)
      + (-1 : ℤ) ^ ((cddAux_g k j).1 : ℕ) * (-1 : ℤ) ^ ((cddAux_g k j).2 : ℕ) = 0 := by
  unfold cddAux_g
  split_ifs with h
  · simp only [Fin.val_succ, Fin.val_mk]
    rw [pow_succ]; ring
  · obtain ⟨m, hm⟩ : ∃ m, k.val = m + 1 := ⟨k.val - 1, by omega⟩
    simp only [Fin.coe_castSucc, Fin.val_mk]
    rw [show k.val - 1 = m by omega, hm, pow_succ]; ring

lemma cddAux_sum_zero {M : Type*} [AddCommGroup M] {n : ℕ} (f : Fin (n + 3) → Fin (n + 2) → M)
    (hinv : ∀ k j, f k j + f (cddAux_g k j).1 (cddAux_g k j).2 = 0) :
    ∑ k, ∑ j, f k j = 0 := by
  rw [← Fintype.sum_prod_type' f]
  refine Finset.sum_involution (fun p _ => cddAux_g p.1 p.2) ?_ ?_ ?_ ?_
  · intro p _
    exact hinv p.1 p.2
  · intro p _ _ heq
    exact cddAux_g_ne p.1 p.2 heq
  · intro p _
    exact Finset.mem_univ _
  · intro p _
    exact cddAux_g_inv p.1 p.2

/-- the summand of the double sum, indexed by (k, j) -/
def cddAux_R {ι : Type v} (G : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) {n : ℕ}
    (b : CechCochain G 𝔘 n) (σ : Fin (n + 3) → ι) (k : Fin (n + 3)) (j : Fin (n + 2)) :
    G.obj (op (cechInter 𝔘 σ)) :=
  (G.map (homOfLE ((cechInter_le 𝔘 σ k).trans (cechInter_le 𝔘 (σ ∘ k.succAbove) j))).op).hom
    (b (σ ∘ (k.succAbove ∘ j.succAbove)))

theorem cech_dd : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (G : TopCat.Presheaf AddCommGrpCat.{u} X) (b : CechCochain G 𝔘 n),
    cechD G 𝔘 (n + 1) (cechD G 𝔘 n b) = 0 := by
  intro X ι 𝔘 n G b
  refine funext fun σ => ?_
  have hform : ∀ k : Fin (n + 3),
      (G.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom (cechD G 𝔘 n b (σ ∘ k.succAbove))
        = ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • cddAux_R G 𝔘 b σ k j := by
    intro k
    simp only [cechD, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact cddAux_res_comp _ _ _
  change ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) •
      (G.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom (cechD G 𝔘 n b (σ ∘ k.succAbove))
      = (0 : G.obj (op (cechInter 𝔘 σ)))
  simp only [hform, Finset.smul_sum]
  refine cddAux_sum_zero (fun k j => ((-1 : ℤ) ^ (k : ℕ)) • ((-1 : ℤ) ^ (j : ℕ)) •
    cddAux_R G 𝔘 b σ k j) ?_
  intro k j
  try dsimp only
  have htup : σ ∘ (k.succAbove ∘ j.succAbove)
      = σ ∘ ((cddAux_g k j).1.succAbove ∘ (cddAux_g k j).2.succAbove) := by
    funext x
    exact congrArg σ (cddAux_pt k j x)
  have hR : cddAux_R G 𝔘 b σ k j = cddAux_R G 𝔘 b σ (cddAux_g k j).1 (cddAux_g k j).2 := by
    unfold cddAux_R
    exact cddAux_term_congr G 𝔘 b σ _ _ htup
  rw [← hR, smul_smul, smul_smul, ← add_smul, cddAux_sign, zero_smul]
end N2
theorem cech_dd : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (G : TopCat.Presheaf AddCommGrpCat.{u} X) (b : CechCochain G 𝔘 n),
    cechD G 𝔘 (n + 1) (cechD G 𝔘 n b) = 0
  := @N2.cech_dd
namespace N3
theorem cechMap_cechD_aux {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ)
    {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (c : CechCochain F 𝔘 p) :
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (ConcreteCategory.congr_hom (f.naturality (homOfLE (cechInter_le 𝔘 σ k)).op) _).symm

theorem cech_unit_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
  intro X ι 𝔘 n F ω c hc
  rw [cechMap_cechD_aux, hc]
  funext σ
  simp only [cechMap]
  exact map_zero _
end N3
theorem cech_unit_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0
  := @N3.cech_unit_cocycle
namespace N4
theorem unit_ker_fac : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι), kernel.ι (unitPushRestrict F (𝔘 ω)) ≫ Abelian.factorThruImage (unitPushRestrict F (𝔘 ω)) = 0 := by
  intro X ι 𝔘 F ω
  apply (cancel_mono (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))).1
  rw [Category.assoc, Abelian.image.fac, kernel.condition, zero_comp]
end N4
theorem unit_ker_fac : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι),
    kernel.ι (unitPushRestrict F (𝔘 ω)) ≫ Abelian.factorThruImage (unitPushRestrict F (𝔘 ω)) = 0
  := @N4.unit_ker_fac
namespace N5
theorem unit_ses1 : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι), (CategoryTheory.ShortComplex.mk (kernel.ι (unitPushRestrict F (𝔘 ω))) (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))) (unit_ker_fac 𝔘 F ω)).ShortExact := by
  intro X ι 𝔘 F ω
  apply CategoryTheory.ShortComplex.ShortExact.mk'
  · apply CategoryTheory.ShortComplex.exact_of_f_is_kernel
    exact CategoryTheory.Limits.KernelFork.IsLimit.ofι (kernel.ι (unitPushRestrict F (𝔘 ω))) _
      (fun {W'} k hk => kernel.lift (unitPushRestrict F (𝔘 ω)) k (by
        rw [← Abelian.image.fac (unitPushRestrict F (𝔘 ω)), ← Category.assoc, hk, zero_comp]))
      (fun k hk => by simp)
      (fun k hk m hm => (cancel_mono (kernel.ι (unitPushRestrict F (𝔘 ω)))).1 (by rw [kernel.lift_ι]; exact hm))
  · exact inferInstance
  · exact inferInstance
end N5
theorem unit_ses1 : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι),
    (CategoryTheory.ShortComplex.mk (kernel.ι (unitPushRestrict F (𝔘 ω)))
      (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))) (unit_ker_fac 𝔘 F ω)).ShortExact
  := @N5.unit_ses1
namespace N6
theorem unit_ses2 : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι), (CategoryTheory.ShortComplex.mk (Abelian.image.ι (unitPushRestrict F (𝔘 ω))) (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (cokernel.condition _)).ShortExact := by
  intro X ι 𝔘 F ω
  exact CategoryTheory.ShortComplex.ShortExact.mk' (CategoryTheory.ShortComplex.exact_cokernel _) inferInstance inferInstance
end N6
theorem unit_ses2 : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι),
    (CategoryTheory.ShortComplex.mk (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))
      (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω))))
      (cokernel.condition _)).ShortExact
  := @N6.unit_ses2
namespace N7
theorem frontier_open_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_interior.mp hx
  have hxcl : x ∈ closure (U : Set X) := (hVsub hxV).1
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hxcl V hVopen hxV
  have hyint : y ∈ interior (U : Set X) := by
    rw [U.isOpen.interior_eq]
    exact hyU
  exact (hVsub hyV).2 hyint
end N7
theorem frontier_open_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (frontier (U : Set X)) = ∅
  := @N7.frontier_open_interior_empty
namespace N10
theorem stalk_epi_of_epi : ∀ {X : TopCat.{u}} (x : X) {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) [Epi f], Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) := by
  intro X x F G f _
  have hloc : TopCat.Presheaf.IsLocallySurjective f.hom := (TopCat.Sheaf.isLocallySurjective_iff_epi f).2 inferInstance
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks f.hom).1 hloc x
  exact (AddCommGrpCat.epi_iff_surjective _).2 hsurj
end N10
theorem stalk_epi_of_epi : ∀ {X : TopCat.{u}} (x : X) {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) [Epi f],
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)
  := @N10.stalk_epi_of_epi
namespace N11
theorem stalk_unit_epi : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (x : X), x ∈ 𝔘 ω → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F (𝔘 ω)).hom) := by
  intro X ι 𝔘 F ω x hx
  refine (AddCommGrpCat.epi_iff_surjective _).2 ?_
  intro t
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F (𝔘 ω)).1 t
  let hs : F.1.obj (op (V ⊓ 𝔘 ω)) := s
  have hxW : x ∈ V ⊓ 𝔘 ω := by simp [hxV, hx]
  refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ 𝔘 ω) x hxW hs, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, ← TopCat.Presheaf.germ_res_apply (pushRestrict F (𝔘 ω)).1 (homOfLE (inf_le_left : V ⊓ 𝔘 ω ≤ V)) x hxW s]
  rfl
end N11
theorem stalk_unit_epi : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (x : X),
    x ∈ 𝔘 ω → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F (𝔘 ω)).hom)
  := @N11.stalk_unit_epi
namespace N12
theorem stalk_push_zero : ∀ {X : TopCat.{u}} (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X U F x hx
  let V : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxV : x ∈ V := hx
  have hbot : ∀ W : Opens X, (V ⊓ W) ⊓ U = ⊥ := by
    intro W
    apply TopologicalSpace.Opens.ext
    ext y
    constructor
    · intro h
      exact absurd (subset_closure h.2) h.1.1
    · intro h
      exact False.elim h
  have hsubsing : Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x) := by
    have ha : ∀ c : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x, c = 0 := by
      intro c
      obtain ⟨W, hxW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 c
      have hxVW : x ∈ V ⊓ W := by simp [hxV, hxW]
      have hT : Subsingleton (F.1.obj (op ((V ⊓ W) ⊓ U))) :=
        AddCommGrpCat.isZero_iff_subsingleton.1 (TopCat.Sheaf.isTerminalOfEqEmpty F (hbot W)).isZero
      have hT' : Subsingleton ((pushRestrict F U).1.obj (op (V ⊓ W))) := hT
      have hres := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_right : V ⊓ W ≤ W)) x hxVW s
      rw [← hres]
      have hz : (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op)) s = 0 :=
        @Subsingleton.elim _ hT' _ _
      rw [hz, map_zero]
    exact ⟨fun a b => by rw [ha a, ha b]⟩
  exact AddCommGrpCat.isZero_iff_subsingleton.2 hsubsing
end N12
theorem stalk_push_zero : ∀ {X : TopCat.{u}} (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (x : X),
    x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N12.stalk_push_zero
namespace N8












theorem coker_stalk_zero : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι), ∀ x ∉ frontier ((𝔘 ω : Opens X) : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))).1 x) := by
  intro X ι 𝔘 F ω x hx
  have hepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F (𝔘 ω))).hom) := by
    by_cases hU : x ∈ 𝔘 ω
    · have h := stalk_unit_epi 𝔘 F ω x hU
      have hfac : (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))).hom ≫ (Abelian.image.ι (unitPushRestrict F (𝔘 ω))).hom = (unitPushRestrict F (𝔘 ω)).hom :=
        congrArg (fun f => f.hom) (Abelian.image.fac (unitPushRestrict F (𝔘 ω)))
      have hmap : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F (𝔘 ω))).hom = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F (𝔘 ω)).hom := by
        rw [← Functor.map_comp, hfac]
      exact CategoryTheory.epi_of_epi_fac hmap
    · have hcl : x ∉ closure ((𝔘 ω : Opens X) : Set X) := fun hc =>
        hx ⟨hc, fun hi => hU (interior_subset hi)⟩
      have hz := stalk_push_zero (𝔘 ω) F x hcl
      exact ⟨fun g h _ => hz.eq_of_src g h⟩
  have hcomp : (Abelian.image.ι (unitPushRestrict F (𝔘 ω))).hom ≫ (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))).hom = 0 :=
    congrArg (fun f => f.hom) (cokernel.condition (Abelian.image.ι (unitPushRestrict F (𝔘 ω))))
  have hmap0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F (𝔘 ω))).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))).hom = 0 := by
    rw [← Functor.map_comp, hcomp, Functor.map_zero]
  have hπ0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))).hom = 0 :=
    (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F (𝔘 ω))).hom)).1 (by rw [hmap0, comp_zero])
  have hπe : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))).hom) :=
    stalk_epi_of_epi x (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω))))
  exact @CategoryTheory.Limits.IsZero.of_epi_eq_zero _ _ _ _ _ _ hπe hπ0
end N8
theorem coker_stalk_zero : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι),
    ∀ x ∉ frontier ((𝔘 ω : Opens X) : Set X),
      IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))).1 x)
  := @N8.coker_stalk_zero
namespace N9
theorem ext_comp_unit : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (z : Sheaf.H F (n + 1)), Abelian.Ext.comp (Abelian.Ext.comp z (Abelian.Ext.mk₀ (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω)))) (add_zero (n + 1))) (Abelian.Ext.mk₀ (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (add_zero (n + 1)) = Abelian.Ext.comp z (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) := by
  intro X _ ι 𝔘 n F ω z
  rw [Abelian.Ext.comp_assoc z (Abelian.Ext.mk₀ (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω)))) (Abelian.Ext.mk₀ (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (add_zero (n + 1)) (add_zero 0) (by simp)]
  rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
end N9
theorem ext_comp_unit : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v}
    (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (z : Sheaf.H F (n + 1)),
    Abelian.Ext.comp (Abelian.Ext.comp z (Abelian.Ext.mk₀ (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))))
        (add_zero (n + 1)))
      (Abelian.Ext.mk₀ (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (add_zero (n + 1))
      = Abelian.Ext.comp z (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1))
  := @N9.ext_comp_unit
namespace N0




















































theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hH1 ι 𝔘 hcov κ F hLeray ω
  -- step (b): classes of F die in H^{n+1}(j_*(F|U))
  have hzeroF : ∀ (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0),
      κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c)
        (cech_unit_cocycle 𝔘 n F ω c hc) = 0 := by
    intro c hc
    obtain ⟨b, hb⟩ := cech_contract 𝔘 n F ω _ (cech_unit_cocycle 𝔘 n F ω c hc)
    have key : κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c)
        (cech_unit_cocycle 𝔘 n F ω c hc)
        = κ.map (pushRestrict F (𝔘 ω)) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) (cech_dd 𝔘 n _ b) := by
      congr 1
      exact hb.symm
    rw [key]
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b (cech_dd 𝔘 n _ b)
  have hcomp0 : ∀ (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0),
      Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro c hc
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc (cech_unit_cocycle 𝔘 n F ω c hc)]
    exact hzeroF c hc
  haveI hK := h2 (kernel (unitPushRestrict F (𝔘 ω)))
  haveI hQ0 : Subsingleton (Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (n + 1)) :=
    hH1 (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (frontier_open_interior_empty (𝔘 ω))
      (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (coker_stalk_zero 𝔘 F ω)
  -- surjectivity H^{n+1}(F) -> H^{n+1}(im η), using H^{n+2}(ker η) = 0
  have hsurj : ∀ y : Sheaf.H (Abelian.image (unitPushRestrict F (𝔘 ω))) (n + 1), ∃ z : Sheaf.H F (n + 1),
      Abelian.Ext.comp z (Abelian.Ext.mk₀ (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))))
        (add_zero (n + 1)) = y := by
    intro y
    obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₃ _ (unit_ses1 𝔘 F ω) y rfl
      (Subsingleton.elim (α := Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 2)) _ _)
    exact ⟨z, hz⟩
  have hx : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ (unit_ses2 𝔘 F ω) x
      (Subsingleton.elim (α := Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (n + 1)) _ _)
    have hx₁' : Abelian.Ext.comp x₁ (Abelian.Ext.mk₀ (Abelian.image.ι (unitPushRestrict F (𝔘 ω))))
        (add_zero (n + 1)) = x := hx₁
    obtain ⟨z, hz⟩ := hsurj x₁
    obtain ⟨c, hc, hcz⟩ := hLeray z
    rw [← hx₁', ← hz, ext_comp_unit 𝔘 n F ω z, ← hcz]
    exact hcomp0 c hc
  refine ⟨fun a b => ?_⟩
  rw [hx a, hx b]
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
