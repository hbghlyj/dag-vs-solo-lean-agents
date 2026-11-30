import Mathlib

/-! No-outline target, checked-doubts comparison, run D02, with checked doubts (v9: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem pr_cech_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)) (hc : cechD F.1 𝔘 (p + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c := by
  intro X ι 𝔘 ω F p c hc
  -- restrictions compose
  have comp : ∀ {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.1.obj (op C)),
      (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x) = (F.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    have e : F.1.map (homOfLE (h1.trans h2)).op = F.1.map (homOfLE h2).op ≫ F.1.map (homOfLE h1).op := by
      rw [← F.1.map_comp]; rfl
    rw [e]; rfl
  -- transport along an equality of cochain indices
  have tr : ∀ (τ τ' : Fin (p + 1 + 1) → ι) (V : Opens X) (h : τ = τ') (h1 : V ≤ cechInter 𝔘 τ) (h2 : V ≤ cechInter 𝔘 τ'),
      (F.1.map (homOfLE h1).op).hom (c τ) = (F.1.map (homOfLE h2).op).hom (c τ') := by
    intro τ τ' V h h1 h2
    subst h; rfl
  -- the intersection over (ω, τ) lies above U ⊓ (intersection over τ)
  have hge : ∀ {q : ℕ} (τ : Fin (q + 1) → ι), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := by
    intro q τ
    unfold cechInter
    refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => simp
    | succ j => exact inf_le_left.trans (iInf_le (fun k => 𝔘 (τ k)) j)
  refine ⟨fun τ => (F.1.map (homOfLE (hge τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have h0 : cechD F.1 𝔘 (p + 1) c (Fin.cons ω σ) = 0 := by
    rw [hc]; rfl
  dsimp only [cechD] at h0
  rw [Fin.sum_univ_succ] at h0
  have hs0 : (Fin.cons ω σ : Fin (p + 1 + 1 + 1) → ι) ∘ (0 : Fin (p + 1 + 1 + 1)).succAbove = σ := by
    funext i; simp
  have hsa : ∀ k : Fin (p + 1 + 1), (Fin.cons ω σ : Fin (p + 1 + 1 + 1) → ι) ∘ (Fin.succ k).succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
    intro k; funext i
    induction i using Fin.cases with
    | zero => simp [Fin.succ_succAbove_zero]
    | succ j => simp [Fin.succ_succAbove_succ]
  -- apply the restriction from cons ω σ down to σ ⊓ U
  have h1 := congrArg (fun x => (F.1.map (homOfLE (hge σ)).op).hom x) h0
  simp only [map_add, map_zsmul, map_sum, map_zero] at h1
  -- the j = 0 term
  have T0 : (F.1.map (homOfLE (hge σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom (c (Fin.cons ω σ ∘ (0 : Fin (p + 1 + 1 + 1)).succAbove))) = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [comp]
    exact tr _ σ _ hs0 _ _
  -- the j = k+1 terms
  have hE : ∀ k : Fin (p + 1 + 1), cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ k.succAbove)) := fun k =>
    le_trans (inf_le_inf_right _ (cechInter_le 𝔘 σ k)) (hge (σ ∘ k.succAbove))
  have Tk : ∀ k : Fin (p + 1 + 1), (F.1.map (homOfLE (hge σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ k))).op).hom (c (Fin.cons ω σ ∘ (Fin.succ k).succAbove))) = (F.1.map (homOfLE (hE k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    intro k
    rw [comp]
    exact tr _ _ _ (hsa k) _ _
  -- the left side, term by term
  have Gk : ∀ k : Fin (p + 1 + 1), ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom ((F.1.map (homOfLE (hge (σ ∘ k.succAbove))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove)))) = (F.1.map (homOfLE (hE k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    intro k
    show (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom ((F.1.map (homOfLE (hge (σ ∘ k.succAbove))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove)))) = _
    rw [comp]
  have hneg : ∀ k : Fin (p + 1 + 1), ((-1 : ℤ) ^ ((k : ℕ) + 1)) • (F.1.map (homOfLE (hE k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) = -(((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (hE k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove)))) := by
    intro k; rw [pow_succ, mul_neg_one, neg_smul]
  simp only [T0, Tk, Fin.val_succ, Fin.val_zero, pow_zero, one_smul, hneg, Finset.sum_neg_distrib] at h1
  unfold cechD cechMap
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (add_neg_eq_zero.mp h1).symm
  exact congrArg (fun x => ((-1 : ℤ) ^ (k : ℕ)) • x) (Gk k)
end N1
theorem pr_cech_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)) (hc : cechD F.1 𝔘 (p + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c
  := @N1.pr_cech_coboundary
namespace N6
theorem pr_face_cancel : ∀ (p : ℕ) {M : Type*} [AddCommGroup M] (F : Fin (p+3) → Fin (p+2) → M),
  (∀ (k : Fin (p+3)) (j : Fin (p+2)), (j : ℕ) < k → ∀ (j' : Fin (p+3)) (k' : Fin (p+2)),
    (j' : ℕ) = j → (k' : ℕ) = k - 1 → F k j = F j' k') →
  ∑ k : Fin (p+3), ∑ j : Fin (p+2), ((-1:ℤ)^((k:ℕ)+(j:ℕ))) • F k j = 0 := by
  intro p M _ F hF
  have key : ∀ (n : ℕ) (x : M), ((-1:ℤ)^(n+1)) • x + ((-1:ℤ)^n) • x = 0 := by
    intro n x
    rw [pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
  rw [show (∑ k : Fin (p+3), ∑ j : Fin (p+2), ((-1:ℤ)^((k:ℕ)+(j:ℕ))) • F k j)
      = ∑ a : Fin (p+3) × Fin (p+2), ((-1:ℤ)^((a.1:ℕ)+(a.2:ℕ))) • F a.1 a.2 from
      (Fintype.sum_prod_type (fun a : Fin (p+3) × Fin (p+2) => ((-1:ℤ)^((a.1:ℕ)+(a.2:ℕ))) • F a.1 a.2)).symm]
  let g : Fin (p+3) × Fin (p+2) → Fin (p+3) × Fin (p+2) := fun a =>
    if h : (a.2 : ℕ) < (a.1 : ℕ) then
      (⟨(a.2 : ℕ), by have := a.2.isLt; omega⟩, ⟨(a.1 : ℕ) - 1, by have := a.1.isLt; omega⟩)
    else
      (⟨(a.2 : ℕ) + 1, by have := a.2.isLt; omega⟩, ⟨(a.1 : ℕ), by have := a.1.isLt; have := a.2.isLt; omega⟩)
  have hg1 : ∀ (a : Fin (p+3) × Fin (p+2)), (a.2 : ℕ) < (a.1 : ℕ) →
      ((g a).1 : ℕ) = (a.2 : ℕ) ∧ ((g a).2 : ℕ) = (a.1 : ℕ) - 1 := by
    intro a h
    simp [g, h]
  have hg2 : ∀ (a : Fin (p+3) × Fin (p+2)), ¬ (a.2 : ℕ) < (a.1 : ℕ) →
      ((g a).1 : ℕ) = (a.2 : ℕ) + 1 ∧ ((g a).2 : ℕ) = (a.1 : ℕ) := by
    intro a h
    simp [g, h]
  apply Finset.sum_involution (fun a _ => g a)
  · rintro ⟨k, j⟩ _
    dsimp only [g]
    split_ifs with h
    · have h2 := hF k j h ⟨(j:ℕ), by have := j.isLt; omega⟩ ⟨(k:ℕ) - 1, by have := k.isLt; omega⟩ rfl rfl
      rw [h2]
      have e : (k:ℕ) + (j:ℕ) = ((j:ℕ) + ((k:ℕ) - 1)) + 1 := by omega
      rw [e]
      exact key _ _
    · have h2 := hF ⟨(j:ℕ)+1, by have := j.isLt; omega⟩ ⟨(k:ℕ), by have := k.isLt; omega⟩
        (by show (k:ℕ) < (j:ℕ) + 1; omega) ⟨(k:ℕ), by have := k.isLt; omega⟩
        ⟨(j:ℕ), by have := j.isLt; omega⟩ rfl (by show (j:ℕ) = (j:ℕ) + 1 - 1; omega)
      rw [h2]
      show ((-1:ℤ)^((k:ℕ)+(j:ℕ))) • F k j + ((-1:ℤ)^((j:ℕ)+1+(k:ℕ))) • F k j = 0
      rw [show (j:ℕ) + 1 + (k:ℕ) = (k:ℕ) + (j:ℕ) + 1 by omega, add_comm]
      exact key _ _
  · rintro ⟨k, j⟩ _ _ heq
    by_cases h : (j:ℕ) < (k:ℕ)
    · obtain ⟨a1, a2⟩ := hg1 (k, j) h
      dsimp only at a1 a2
      have := congrArg (fun x : Fin (p+3) × Fin (p+2) => ((x.1 : Fin (p+3)) : ℕ)) heq
      dsimp only at this
      omega
    · obtain ⟨a1, a2⟩ := hg2 (k, j) h
      dsimp only at a1 a2
      have := congrArg (fun x : Fin (p+3) × Fin (p+2) => ((x.1 : Fin (p+3)) : ℕ)) heq
      dsimp only at this
      omega
  · intros
    exact Finset.mem_univ _
  · rintro ⟨k, j⟩ _
    by_cases h : (j:ℕ) < (k:ℕ)
    · obtain ⟨a1, a2⟩ := hg1 (k, j) h
      dsimp only at a1 a2
      have hn : ¬ ((g (k, j)).2 : ℕ) < ((g (k, j)).1 : ℕ) := by
        rw [a1, a2]; omega
      obtain ⟨b1, b2⟩ := hg2 (g (k, j)) hn
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · rw [b1]
        show ((g (k, j)).2 : ℕ) + 1 = (k:ℕ)
        omega
      · rw [b2]
        show ((g (k, j)).1 : ℕ) = (j:ℕ)
        omega
    · obtain ⟨a1, a2⟩ := hg2 (k, j) h
      dsimp only at a1 a2
      have hn : ((g (k, j)).2 : ℕ) < ((g (k, j)).1 : ℕ) := by
        rw [a1, a2]; omega
      obtain ⟨b1, b2⟩ := hg1 (g (k, j)) hn
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · rw [b1]
        show ((g (k, j)).2 : ℕ) = (k:ℕ)
        omega
      · rw [b2]
        show ((g (k, j)).1 : ℕ) - 1 = (j:ℕ)
        omega
end N6
theorem pr_face_cancel : ∀ (p : ℕ) {M : Type*} [AddCommGroup M] (F : Fin (p+3) → Fin (p+2) → M),
  (∀ (k : Fin (p+3)) (j : Fin (p+2)), (j : ℕ) < k → ∀ (j' : Fin (p+3)) (k' : Fin (p+2)),
    (j' : ℕ) = j → (k' : ℕ) = k - 1 → F k j = F j' k') →
  ∑ k : Fin (p+3), ∑ j : Fin (p+2), ((-1:ℤ)^((k:ℕ)+(j:ℕ))) • F k j = 0
  := @N6.pr_face_cancel
namespace N7
theorem pr_face_swap : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (G : TopCat.Presheaf AddCommGrpCat.{u} X) (p : ℕ) (b : CechCochain G 𝔘 p) (σ : Fin (p+3) → ι) (k : Fin (p+3)) (j : Fin (p+2)), (j : ℕ) < k → ∀ (j' : Fin (p+3)) (k' : Fin (p+2)), (j' : ℕ) = j → (k' : ℕ) = k - 1 → (G.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom ((G.map (homOfLE (cechInter_le 𝔘 (σ ∘ k.succAbove) j)).op).hom (b (σ ∘ k.succAbove ∘ j.succAbove))) = (G.map (homOfLE (cechInter_le 𝔘 σ j')).op).hom ((G.map (homOfLE (cechInter_le 𝔘 (σ ∘ j'.succAbove) k')).op).hom (b (σ ∘ j'.succAbove ∘ k'.succAbove))) := by
  intro X ι 𝔘 G p b σ k j hjk j' k' hj hk
  have comp : ∀ {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : G.obj (op C)),
      (G.map (homOfLE h1).op).hom ((G.map (homOfLE h2).op).hom x) = (G.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    have e : G.map (homOfLE (h1.trans h2)).op = G.map (homOfLE h2).op ≫ G.map (homOfLE h1).op := by
      rw [← G.map_comp]; rfl
    rw [e]; rfl
  have tr : ∀ (τ τ' : Fin (p + 1) → ι) (V : Opens X) (h : τ = τ') (h1 : V ≤ cechInter 𝔘 τ) (h2 : V ≤ cechInter 𝔘 τ'),
      (G.map (homOfLE h1).op).hom (b τ) = (G.map (homOfLE h2).op).hom (b τ') := by
    intro τ τ' V h h1 h2
    subst h; rfl
  have hfun : σ ∘ k.succAbove ∘ j.succAbove = σ ∘ j'.succAbove ∘ k'.succAbove := by
    funext i
    have e : k.succAbove (j.succAbove i) = j'.succAbove (k'.succAbove i) := by
      apply Fin.ext
      simp only [Fin.succAbove]
      split_ifs <;> simp_all [Fin.lt_def, Fin.le_def] <;> omega
    show σ (k.succAbove (j.succAbove i)) = σ (j'.succAbove (k'.succAbove i))
    rw [e]
  rw [comp, comp]
  exact tr _ _ _ hfun _ _
end N7
theorem pr_face_swap : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (G : TopCat.Presheaf AddCommGrpCat.{u} X)
  (p : ℕ) (b : CechCochain G 𝔘 p) (σ : Fin (p+3) → ι) (k : Fin (p+3)) (j : Fin (p+2)),
  (j : ℕ) < k → ∀ (j' : Fin (p+3)) (k' : Fin (p+2)), (j' : ℕ) = j → (k' : ℕ) = k - 1 →
  (G.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
      ((G.map (homOfLE (cechInter_le 𝔘 (σ ∘ k.succAbove) j)).op).hom (b (σ ∘ k.succAbove ∘ j.succAbove))) =
  (G.map (homOfLE (cechInter_le 𝔘 σ j')).op).hom
      ((G.map (homOfLE (cechInter_le 𝔘 (σ ∘ j'.succAbove) k')).op).hom (b (σ ∘ j'.succAbove ∘ k'.succAbove)))
  := @N7.pr_face_swap
namespace N2















/-- The Čech differential squares to zero on presheaf cochains. -/
theorem pr_cech_dd : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (G : TopCat.Presheaf AddCommGrpCat.{u} X)
    (p : ℕ) (b : CechCochain G 𝔘 p), cechD G 𝔘 (p + 1) (cechD G 𝔘 p b) = 0 := by
  intro X ι 𝔘 G p b
  funext σ
  have hA := pr_face_cancel p (M := G.obj (op (cechInter 𝔘 σ)))
    (fun k j => (G.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
      ((G.map (homOfLE (cechInter_le 𝔘 (σ ∘ k.succAbove) j)).op).hom (b (σ ∘ k.succAbove ∘ j.succAbove))))
    (fun k j hjk j' k' hj hk => pr_face_swap 𝔘 G p b σ k j hjk j' k' hj hk)
  simp only [cechD, map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add]
  exact hA
end N2
theorem pr_cech_dd : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (G : TopCat.Presheaf AddCommGrpCat.{u} X) (p : ℕ) (b : CechCochain G 𝔘 p), cechD G 𝔘 (p + 1) (cechD G 𝔘 p b) = 0
  := @N2.pr_cech_dd
namespace N3
theorem pr_sub_bot_empty {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    Subsingleton (F.1.obj (op (⊥ : Opens X))) := by
  apply AddCommGrpCat.isZero_iff_subsingleton.mp
  apply CategoryTheory.Limits.IsTerminal.isZero
  apply CategoryTheory.Sheaf.isTerminalOfBotCover F ⊥
  intro x hx
  exact hx.elim

theorem pr_stalk_unit_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∉ frontier (U : Set X)), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  rw [AddCommGrpCat.epi_iff_surjective]
  intro y
  obtain ⟨W0, hxW0, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ y
  by_cases hxU : x ∈ U
  · refine ⟨TopCat.Presheaf.germ F.1 (W0 ⊓ U) x ⟨hxW0, hxU⟩ s, ?_⟩
    have h1 := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ (W0 ⊓ U) x ⟨hxW0, hxU⟩ (unitPushRestrict F U).hom) s
    have h2 := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W0 ⊓ U ≤ W0)) x ⟨hxW0, hxU⟩ s
    exact h1.trans h2
  · have hcl : x ∉ closure (U : Set X) := by
      intro hc
      have hint : x ∉ interior (U : Set X) := by
        rw [U.isOpen.interior_eq]; exact hxU
      exact hx ⟨hc, hint⟩
    let V' : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    have hxV' : x ∈ V' := hcl
    have hWU : (W0 ⊓ V') ⊓ U = ⊥ := by
      apply le_antisymm ?_ bot_le
      intro y hy
      exact (hy.1.2 (subset_closure hy.2)).elim
    have hsub : Subsingleton ((pushRestrict F U).1.obj (op (W0 ⊓ V'))) := by
      show Subsingleton (F.1.obj (op ((W0 ⊓ V') ⊓ U)))
      rw [hWU]
      exact pr_sub_bot_empty F
    refine ⟨0, ?_⟩
    have h2 := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W0 ⊓ V' ≤ W0)) x ⟨hxW0, hxV'⟩ s
    have hz := Subsingleton.elim (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : W0 ⊓ V' ≤ W0)).op) s) 0
    rw [map_zero, ← h2, hz, map_zero]
    rfl
end N3
theorem pr_stalk_unit_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∉ frontier (U : Set X)), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N3.pr_stalk_unit_epi
namespace N4
theorem pr_cokernel_stalk_isZero : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X) (hf : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)), IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) := by
  intro X A B f x hf
  have hloc : CategoryTheory.Sheaf.IsLocallySurjective (cokernel.π f) :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi (cokernel.π f)).mpr inferInstance
  have hP := (CategoryTheory.Sheaf.isLocallySurjective_sheafToPresheaf_map_iff (cokernel.π f)).mp hloc
  have hπs := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (cokernel.π f).hom).mp hP x
  have hfs := (AddCommGrpCat.epi_iff_surjective _).mp hf
  have hc : f.hom ≫ (cokernel.π f).hom = 0 := by
    exact congrArg (fun g => g.hom) (cokernel.condition f)
  have h0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom = 0 := by
    rw [← Functor.map_comp, hc, Functor.map_zero]
  refine AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b => ?_⟩
  obtain ⟨a', ha'⟩ := hπs a
  obtain ⟨c, hc'⟩ := hfs a'
  obtain ⟨b', hb'⟩ := hπs b
  obtain ⟨d, hd'⟩ := hfs b'
  have ea : a = 0 := by
    rw [← ha', ← hc']
    exact (ConcreteCategory.congr_hom h0 c).trans rfl
  have eb : b = 0 := by
    rw [← hb', ← hd']
    exact (ConcreteCategory.congr_hom h0 d).trans rfl
  exact ea.trans eb.symm
end N4
theorem pr_cokernel_stalk_isZero : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X) (hf : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)), IsZero (TopCat.Presheaf.stalk (cokernel f).1 x)
  := @N4.pr_cokernel_stalk_isZero
namespace N5
theorem pr_ext_lift : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (y : Sheaf.H B (n + 1)) (hy : Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero _) = 0), ∃ x : Sheaf.H A (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero _) = y := by
  intro X _ n h2 A B f y hy
  have hex1 := (ShortComplex.exact_iff_exact_image_ι _).mp (ShortComplex.exact_cokernel f)
  have hS1 := ShortComplex.ShortExact.mk hex1
  have hex2 := ShortComplex.exact_kernel (Abelian.factorThruImage f)
  have hS2 := ShortComplex.ShortExact.mk hex2
  obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS1 y hy
  have := h2 (kernel (Abelian.factorThruImage f))
  obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS2 z rfl (Subsingleton.elim _ _)
  refine ⟨w, ?_⟩
  have hf : Abelian.Ext.mk₀ f = (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero _) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  rw [← hz, ← hw, hf, Abelian.Ext.comp_assoc]
  all_goals rfl
end N5
theorem pr_ext_lift : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (y : Sheaf.H B (n + 1)) (hy : Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero _) = 0), ∃ x : Sheaf.H A (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero _) = y
  := @N5.pr_ext_lift
namespace N0















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hZ ι 𝔘 _hcov κ F hLeray ω
  -- Step A: the unit kills H^{n+1}(X, F)
  have hA : ∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    obtain ⟨b, hb⟩ := pr_cech_coboundary 𝔘 ω F n c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [← hb]; exact pr_cech_dd 𝔘 _ n b
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    generalize cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = e at hb hc' ⊢
    subst hb
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b _
  -- Step B: the cokernel of the unit has subsingleton H^{n+1}
  have hint : interior (frontier ((𝔘 ω : Opens X) : Set X)) = ∅ := by
    rw [← frontier_compl]
    exact interior_frontier (𝔘 ω).isOpen.isClosed_compl
  have hQ : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hZ (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier hint _
      (fun x hx => pr_cokernel_stalk_isZero (unitPushRestrict F (𝔘 ω)) x (pr_stalk_unit_epi F (𝔘 ω) x hx))
  -- Step C: every class of H^{n+1}(j_*(F|_U)) vanishes
  have key : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    have hy : Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π (unitPushRestrict F (𝔘 ω)))) (add_zero _) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨x, hx⟩ := pr_ext_lift n h2 (unitPushRestrict F (𝔘 ω)) y hy
    rw [← hx, hA x]
  exact ⟨fun a b => (key a).trans (key b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
