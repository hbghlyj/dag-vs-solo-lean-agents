import Mathlib

/-! No-outline target, lead-agent comparison, run L03, with a lead agent (v8: 3 workers + lead); Haiku at medium effort, stop rule + true record: assembled final proof.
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
lemma L03y_map_comp_apply1 {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : P.obj (op C)) :
    (P.map (homOfLE h1).op).hom ((P.map (homOfLE h2).op).hom x) = (P.map (homOfLE (h1.trans h2)).op).hom x := by
  have h : P.map (homOfLE h2).op ≫ P.map (homOfLE h1).op = P.map (homOfLE (h1.trans h2)).op := by
    rw [← Functor.map_comp]; rfl
  exact congrArg (fun φ => φ.hom x) h

lemma L03y_push_map {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) {A B : Opens X}
    (h : A ≤ B) (x : F.1.obj (op (B ⊓ U))) :
    ((pushRestrict F U).1.map (homOfLE h).op).hom x = (F.1.map (homOfLE (inf_le_inf_right U h)).op).hom x := rfl

lemma L03y_hle {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {m : ℕ} (τ : Fin (m + 1) → ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := by
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · exact inf_le_right
  · exact inf_le_left.trans (iInf_le _ j)

lemma L03y_val_congr {ι : Type v} {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {n : ℕ} {A : Opens X} {τ τ' : Fin (n+1) → ι} (h : τ = τ')
    (hA : A ≤ cechInter 𝔘 τ) (hA' : A ≤ cechInter 𝔘 τ') (b : CechCochain P 𝔘 n) :
    (P.map (homOfLE hA).op).hom (b τ) = (P.map (homOfLE hA').op).hom (b τ') := by
  subst h; rfl

theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι F 𝔘 n ω c hc
  refine ⟨fun τ => (F.1.map (homOfLE (L03y_hle 𝔘 ω τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hcs : ∀ j : Fin (n + 1 + 1), (Fin.cons ω σ : Fin (n + 1 + 1 + 1) → ι) ∘ (Fin.succ j).succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
    intro j
    funext i
    refine Fin.cases ?_ (fun m => ?_) i
    · simp
    · simp [Fin.succ_succAbove_succ]
  have hs0 : (Fin.cons ω σ : Fin (n + 1 + 1 + 1) → ι) ∘ (0 : Fin (n + 1 + 1 + 1)).succAbove = σ := by
    funext i
    simp
  have key0 : (F.1.map (homOfLE (L03y_hle 𝔘 ω σ)).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 1 + 1 + 1) → ι) ∘ (0 : Fin (n + 1 + 1 + 1)).succAbove)))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [L03y_map_comp_apply1]
    exact L03y_val_congr F.1 𝔘 hs0 _ _ c
  have keyi : ∀ i : Fin (n + 1 + 1), (F.1.map (homOfLE (L03y_hle 𝔘 ω σ)).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) i.succ)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 1 + 1 + 1) → ι) ∘ (Fin.succ i).succAbove)))
      = (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ i)).trans
          (L03y_hle 𝔘 ω (σ ∘ i.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ i.succAbove))) := by
    intro i
    rw [L03y_map_comp_apply1]
    exact L03y_val_congr F.1 𝔘 (hcs i) _ _ c
  have h : cechD F.1 𝔘 (n + 1) c (Fin.cons ω σ) = 0 := by rw [hc]; rfl
  simp only [cechD] at h
  rw [Fin.sum_univ_succ] at h
  have h2 := congrArg (F.1.map (homOfLE (L03y_hle 𝔘 ω σ)).op).hom h
  simp only [map_add, map_sum, map_zsmul, map_zero, Fin.val_zero, pow_zero, one_smul, key0, keyi, Fin.val_succ] at h2
  show (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) = _
  simp only [cechD, L03y_push_map, L03y_map_comp_apply1]
  rw [eq_neg_of_add_eq_zero_left h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pow_succ, mul_smul, neg_one_smul, smul_neg, neg_neg]
  rfl
end N1
theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N1.cech_unit_coboundary
namespace N8
lemma L03y_succAbove_val {m : ℕ} (j : Fin (m+1)) (k : Fin m) :
    ((j.succAbove k : Fin (m+1)) : ℕ) = if (k : ℕ) < (j : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  unfold Fin.succAbove
  by_cases h : (k : ℕ) < (j : ℕ)
  · have h' : k.castSucc < j := by rw [Fin.lt_def]; simpa using h
    rw [if_pos h', if_pos h]; simp
  · have h' : ¬ k.castSucc < j := by rw [Fin.lt_def]; simpa using h
    rw [if_neg h', if_neg h]; simp

lemma L03y_predAbove_val {m : ℕ} (p : Fin m) (i : Fin (m+1)) :
    ((p.predAbove i : Fin m) : ℕ) = if (p : ℕ) < (i : ℕ) then (i : ℕ) - 1 else (i : ℕ) := by
  unfold Fin.predAbove
  by_cases h : (p : ℕ) < (i : ℕ)
  · have h' : p.castSucc < i := by rw [Fin.lt_def]; simpa using h
    rw [dif_pos h', if_pos h, Fin.val_pred]
  · have h' : ¬ p.castSucc < i := by rw [Fin.lt_def]; simpa using h
    rw [dif_neg h', if_neg h, Fin.coe_castPred]

lemma L03y_pred_pred {m : ℕ} (j : Fin (m+2)) (k : Fin (m+1)) :
    (k.predAbove j).predAbove (j.succAbove k) = k := by
  apply Fin.ext
  simp only [L03y_predAbove_val, L03y_succAbove_val]
  split_ifs <;> omega

lemma L03y_sign_exp {m : ℕ} (j : Fin (m+2)) (k : Fin (m+1)) :
    ((j.succAbove k : Fin (m+2)) : ℕ) + ((k.predAbove j : Fin (m+1)) : ℕ) = (j : ℕ) + (k : ℕ) + 1 ∨
      (j : ℕ) + (k : ℕ) = ((j.succAbove k : Fin (m+2)) : ℕ) + ((k.predAbove j : Fin (m+1)) : ℕ) + 1 := by
  simp only [L03y_predAbove_val, L03y_succAbove_val]
  split_ifs <;> omega

lemma L03y_sign_flip {m : ℕ} (j : Fin (m+2)) (k : Fin (m+1)) :
    (-1 : ℤ) ^ ((j.succAbove k : Fin (m+2)) : ℕ) * (-1 : ℤ) ^ ((k.predAbove j : Fin (m+1)) : ℕ)
      = -((-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (k : ℕ)) := by
  rw [← pow_add, ← pow_add]
  rcases L03y_sign_exp j k with h | h
  · rw [h, pow_succ]; ring
  · rw [h, pow_succ]; ring

lemma L03y_tuple_swap {ι : Type v} {n : ℕ} (σ : Fin (n+3) → ι) (j : Fin (n+3)) (k : Fin (n+2)) :
    (σ ∘ j.succAbove) ∘ k.succAbove = (σ ∘ (j.succAbove k).succAbove) ∘ (k.predAbove j).succAbove := by
  have h := Fin.removeNth_removeNth_eq_swap σ k j
  funext t
  simpa [Fin.removeNth_apply, Function.comp] using congrFun h t

lemma L03y_map_comp_apply {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : P.obj (op C)) :
    (P.map (homOfLE h1).op).hom ((P.map (homOfLE h2).op).hom x) = (P.map (homOfLE (h1.trans h2)).op).hom x := by
  have h : P.map (homOfLE h2).op ≫ P.map (homOfLE h1).op = P.map (homOfLE (h1.trans h2)).op := by
    rw [← Functor.map_comp]; rfl
  exact congrArg (fun φ => φ.hom x) h

lemma L03y_val_congr {ι : Type v} {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {n : ℕ} {A : Opens X} {τ τ' : Fin (n+1) → ι} (h : τ = τ')
    (hA : A ≤ cechInter 𝔘 τ) (hA' : A ≤ cechInter 𝔘 τ') (b : CechCochain P 𝔘 n) :
    (P.map (homOfLE hA).op).hom (b τ) = (P.map (homOfLE hA').op).hom (b τ') := by
  subst h; rfl

lemma L03y_dd_sum {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (n : ℕ) (b : CechCochain P 𝔘 n) (σ : Fin (n+3) → ι) :
    ∑ j : Fin (n+3), ((-1 : ℤ) ^ (j : ℕ)) • (P.map (homOfLE (cechInter_le 𝔘 σ j)).op).hom
      (∑ k : Fin (n+2), ((-1 : ℤ) ^ (k : ℕ)) •
        (P.map (homOfLE (cechInter_le 𝔘 (σ ∘ j.succAbove) k)).op).hom (b ((σ ∘ j.succAbove) ∘ k.succAbove))) = 0 := by
  simp only [map_sum, map_zsmul, Finset.smul_sum, smul_smul, L03y_map_comp_apply]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun x _ => (x.1.succAbove x.2, x.2.predAbove x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ _
    dsimp only
    rw [L03y_val_congr P 𝔘 (L03y_tuple_swap σ j k)
      ((cechInter_le 𝔘 σ j).trans (cechInter_le 𝔘 (σ ∘ j.succAbove) k))
      ((cechInter_le 𝔘 σ (j.succAbove k)).trans (cechInter_le 𝔘 (σ ∘ (j.succAbove k).succAbove) (k.predAbove j))) b,
      L03y_sign_flip j k, neg_smul, add_neg_cancel]
  · rintro ⟨j, k⟩ _ _ h
    exact Fin.succAbove_ne j k (congrArg Prod.fst h)
  · exact fun _ _ => Finset.mem_univ _
  · rintro ⟨j, k⟩ _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove j k) (L03y_pred_pred j k)

theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (G : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (b : CechCochain G.1 𝔘 n), cechD G.1 𝔘 (n + 1) (cechD G.1 𝔘 n b) = 0 := by
  intro X ι G 𝔘 n b
  funext σ
  exact L03y_dd_sum G.1 𝔘 n b σ
end N8
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (G : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (b : CechCochain G.1 𝔘 n), cechD G.1 𝔘 (n + 1) (cechD G.1 𝔘 n b) = 0
  := @N8.cechD_cechD
namespace N2



theorem unit_kills_H : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ ι n 𝔘 κ F ω c hc
  obtain ⟨b, hb⟩ := cech_unit_coboundary F 𝔘 n ω c hc
  have hcG : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [hb]
    exact cechD_cechD (pushRestrict F (𝔘 ω)) 𝔘 n b
  have key : ∀ (x : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hx : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) x = 0), x = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) x hx = 0 := by
    rintro x hx rfl
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b hx
  have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hcG
  exact hnat.symm.trans (key _ hcG hb)
end N2
theorem unit_kills_H : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N2.unit_kills_H
namespace N3
theorem ext_comp_mk0_assoc : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B C D : TopCat.Sheaf AddCommGrpCat.{u} X} (k : ℕ) (x : Abelian.Ext A B k) (f : B ⟶ C) (g : C ⟶ D), Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero k)) (Abelian.Ext.mk₀ g) (add_zero (k + 0)) = Abelian.Ext.comp x (Abelian.Ext.mk₀ (f ≫ g)) (add_zero k) := by
  intro X _ A B C D k x f g
  rw [Abelian.Ext.comp_assoc x (Abelian.Ext.mk₀ f) (Abelian.Ext.mk₀ g) (add_zero k) (add_zero 0) (add_zero k), Abelian.Ext.mk₀_comp_mk₀]
end N3
theorem ext_comp_mk0_assoc : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B C D : TopCat.Sheaf AddCommGrpCat.{u} X} (k : ℕ) (x : Abelian.Ext A B k) (f : B ⟶ C) (g : C ⟶ D), Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero k)) (Abelian.Ext.mk₀ g) (add_zero (k + 0)) = Abelian.Ext.comp x (Abelian.Ext.mk₀ (f ≫ g)) (add_zero k)
  := @N3.ext_comp_mk0_assoc
namespace N14
lemma L03y_stalk_of_inv {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (S : TopCat.Sheaf AddCommGrpCat.{u} X) (φ : P ⟶ S.1)
    (ψ : S.1 ⟶ sheafify (Opens.grothendieckTopology X) P) (x : X)
    (h1 : φ ≫ ψ = toSheafify (Opens.grothendieckTopology X) P)
    (h2 : ψ ≫ sheafifyLift (Opens.grothendieckTopology X) φ S.2 = 𝟙 _) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ) := by
  have hθ : toSheafify (Opens.grothendieckTopology X) P ≫ sheafifyLift (Opens.grothendieckTopology X) φ S.2 = φ :=
    toSheafify_sheafifyLift _ φ S.2
  have hinv1 : sheafifyLift (Opens.grothendieckTopology X) φ S.2 ≫ ψ = 𝟙 _ := by
    refine sheafify_hom_ext (Opens.grothendieckTopology X) _ _
      ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj P).2 ?_
    rw [← Category.assoc, hθ, h1, Category.comp_id]
  have hIso : IsIso (sheafifyLift (Opens.grothendieckTopology X) φ S.2) := ⟨⟨ψ, hinv1, h2⟩⟩
  rw [← hθ, Functor.map_comp]
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
  infer_instance

theorem sheafCoker_stalk_iso : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X) (h : f.hom ≫ (cokernel.π f).hom = 0), IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.desc f.hom (cokernel.π f).hom h)) := by
  intro X A B f x h
  let T : TopCat.Sheaf AddCommGrpCat.{u} X :=
    (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel f.hom)
  let g : B ⟶ T := ⟨cokernel.π f.hom ≫ toSheafify (Opens.grothendieckTopology X) (cokernel f.hom)⟩
  have hg : f ≫ g = 0 := by
    apply Sheaf.hom_ext
    show f.hom ≫ (cokernel.π f.hom ≫ toSheafify (Opens.grothendieckTopology X) (cokernel f.hom)) = 0
    rw [← Category.assoc, cokernel.condition, zero_comp]
  let ψS : cokernel f ⟶ T := cokernel.desc f g hg
  have e1 : cokernel.π f ≫ ψS = g := cokernel.π_desc f g hg
  have e1' : (cokernel.π f).hom ≫ ψS.hom = cokernel.π f.hom ≫ toSheafify (Opens.grothendieckTopology X) (cokernel f.hom) :=
    congrArg (fun k => k.hom) e1
  have h1 : (cokernel.desc f.hom (cokernel.π f).hom h) ≫ ψS.hom
      = toSheafify (Opens.grothendieckTopology X) (cokernel f.hom) := by
    refine coequalizer.hom_ext ?_
    calc cokernel.π f.hom ≫ ((cokernel.desc f.hom (cokernel.π f).hom h) ≫ ψS.hom)
        = (cokernel.π f.hom ≫ cokernel.desc f.hom (cokernel.π f).hom h) ≫ ψS.hom :=
          (Category.assoc _ _ _).symm
      _ = (cokernel.π f).hom ≫ ψS.hom := by rw [cokernel.π_desc]
      _ = cokernel.π f.hom ≫ toSheafify (Opens.grothendieckTopology X) (cokernel f.hom) := e1'
  let θS : T ⟶ cokernel f :=
    ⟨sheafifyLift (Opens.grothendieckTopology X) (cokernel.desc f.hom (cokernel.π f).hom h) (cokernel f).2⟩
  have hid : ψS ≫ θS = 𝟙 (cokernel f) := by
    refine coequalizer.hom_ext ?_
    calc cokernel.π f ≫ (ψS ≫ θS) = (cokernel.π f ≫ ψS) ≫ θS := (Category.assoc _ _ _).symm
      _ = g ≫ θS := by rw [e1]
      _ = cokernel.π f ≫ 𝟙 (cokernel f) := by
        rw [Category.comp_id]
        apply Sheaf.hom_ext
        show cokernel.π f.hom ≫ toSheafify (Opens.grothendieckTopology X) (cokernel f.hom) ≫
          sheafifyLift (Opens.grothendieckTopology X) (cokernel.desc f.hom (cokernel.π f).hom h) (cokernel f).2
          = (cokernel.π f).hom
        rw [toSheafify_sheafifyLift]
        exact cokernel.π_desc _ _ _
  have h2 : ψS.hom ≫ sheafifyLift (Opens.grothendieckTopology X) (cokernel.desc f.hom (cokernel.π f).hom h) (cokernel f).2 = 𝟙 _ :=
    congrArg (fun k => k.hom) hid
  exact L03y_stalk_of_inv (cokernel f.hom) (cokernel f) _ ψS.hom x h1 h2
end N14
theorem sheafCoker_stalk_iso : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X) (h : f.hom ≫ (cokernel.π f).hom = 0), IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.desc f.hom (cokernel.π f).hom h))
  := @N14.sheafCoker_stalk_iso
namespace N9



theorem cokernel_proj_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom) := by
  intro X F U x
  have w : (Abelian.image.ι (unitPushRestrict F U)).hom ≫ (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0 := by
    change (Abelian.image.ι (unitPushRestrict F U) ≫ cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0
    rw [cokernel.condition]
    rfl
  have hiso := sheafCoker_stalk_iso (Abelian.image.ι (unitPushRestrict F U)) x w
  have hfac : cokernel.π (Abelian.image.ι (unitPushRestrict F U)).hom ≫ cokernel.desc (Abelian.image.ι (unitPushRestrict F U)).hom (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom w = (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom :=
    cokernel.π_desc _ _ _
  rw [← hfac, Functor.map_comp]
  exact epi_comp _ _
end N9
theorem cokernel_proj_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom)
  := @N9.cokernel_proj_stalk_epi
namespace N10
theorem cokernel_stalk_comp_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0 := by
  intro X F U x
  rw [← Functor.map_comp]
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U) ≫ cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0
  rw [cokernel.condition]
  exact Functor.map_zero _ _ _
end N10
theorem cokernel_stalk_comp_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0
  := @N10.cokernel_stalk_comp_zero
namespace N11
lemma L03y_unit_app_iso {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U W : Opens X)
    (hW : W ≤ U) : IsIso ((unitPushRestrict F U).hom.app (op W)) := by
  have heq : W ⊓ U = W := inf_eq_left.mpr hW
  have hiso : IsIso (homOfLE (inf_le_left : W ⊓ U ≤ W)) :=
    ⟨⟨homOfLE (le_of_eq heq.symm), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact (inferInstance : IsIso (F.1.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op))

theorem unit_stalk_epi_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨W0, m0, y, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hW : x ∈ W0 ⊓ U := ⟨m0, hx⟩
  have hle : W0 ⊓ U ≤ W0 := inf_le_left
  have key := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE hle) x hW y
  have hiso : IsIso ((unitPushRestrict F U).hom.app (op (W0 ⊓ U))) :=
    L03y_unit_app_iso F U (W0 ⊓ U) inf_le_right
  refine ⟨TopCat.Presheaf.germ F.1 (W0 ⊓ U) x hW
    (ConcreteCategory.hom (inv ((unitPushRestrict F U).hom.app (op (W0 ⊓ U))))
      (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hle).op) y)), ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, ← key]
  congr 1
  simpa using congrArg (fun f => ConcreteCategory.hom f
    (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hle).op) y))
    (IsIso.inv_hom_id ((unitPushRestrict F U).hom.app (op (W0 ⊓ U))))
end N11
theorem unit_stalk_epi_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N11.unit_stalk_epi_of_mem
namespace N12
theorem complement_closure_inf_eq_bot : ∀ {X : TopCat.{u}} (U : Opens X), (⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩ : Opens X) ⊓ U = ⊥ := by
  intro X U
  apply TopologicalSpace.Opens.ext
  simp only [Opens.coe_inf, Opens.coe_bot]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hy hU => hy (subset_closure hU)
end N12
theorem complement_closure_inf_eq_bot : ∀ {X : TopCat.{u}} (U : Opens X), (⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩ : Opens X) ⊓ U = ⊥
  := @N12.complement_closure_inf_eq_bot
namespace N13
theorem stalk_pushRestrict_zero_of_disjoint : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U V : Opens X) (x : X), x ∈ V → V ⊓ U = ⊥ → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U V x hxV hVU
  have hsub : ∀ W : Opens X, ∀ t : (pushRestrict F U).1.obj (op (W ⊓ V)), t = 0 := by
    intro W t
    have hbot : (W ⊓ V) ⊓ U = ⊥ := by
      rw [inf_assoc, hVU, inf_bot_eq]
    have hz : IsZero (F.1.obj (op ((W ⊓ V) ⊓ U))) := (TopCat.Sheaf.isTerminalOfEqEmpty F hbot).isZero
    exact @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero hz) t 0
  rw [IsZero.iff_id_eq_zero]
  apply TopCat.Presheaf.stalk_hom_ext
  intro W hxW
  rw [Category.comp_id, comp_zero]
  apply ConcreteCategory.hom_ext
  intro s
  have hxWV : x ∈ W ⊓ V := ⟨hxW, hxV⟩
  have key := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W ⊓ V ≤ W)) x hxWV s
  rw [← key, hsub W (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op) s)]
  simp
end N13
theorem stalk_pushRestrict_zero_of_disjoint : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U V : Opens X) (x : X), x ∈ V → V ⊓ U = ⊥ → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N13.stalk_pushRestrict_zero_of_disjoint
namespace N4















theorem unit_cokernel_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x) := by
  intro X F U x hx
  have hcase : x ∈ (U : Set X) ∨ x ∉ closure (U : Set X) := by
    by_cases h : x ∈ closure (U : Set X)
    · left
      by_contra hxU
      exact hx ⟨h, by rw [U.isOpen.interior_eq]; exact hxU⟩
    · right
      exact h
  have hπepi := cokernel_proj_stalk_epi F U x
  have hcomp0 := cokernel_stalk_comp_zero F U x
  have hzero_of : ∀ {A B C : AddCommGrpCat.{u}} (f : A ⟶ B) (g : B ⟶ C), Epi f → Epi g → f ≫ g = 0 → IsZero C := by
    intro A B C f g hf hg hfg
    have hg0 : g = 0 := (cancel_epi f).1 (by rw [hfg, comp_zero])
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_epi g).1 (by rw [Category.comp_id, comp_zero]; exact hg0)
  have hepiZ : ∀ {A C : AddCommGrpCat.{u}} (g : A ⟶ C), Epi g → IsZero A → IsZero C := by
    intro A C g hg hA
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_epi g).1 (by rw [Category.comp_id, comp_zero]; exact hA.eq_of_src _ _)
  rcases hcase with hxU | hxc
  · have hunit := unit_stalk_epi_of_mem F U x hxU
    have hfac : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom := by
      have hfac' : (Abelian.factorThruImage (unitPushRestrict F U) ≫ Abelian.image.ι (unitPushRestrict F U)).hom = (unitPushRestrict F U).hom := by
        rw [Abelian.image.fac]
      rw [← Functor.map_comp]
      exact congrArg _ hfac'
    have hιepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom) :=
      epi_of_epi_fac hfac
    exact hzero_of _ _ hιepi hπepi hcomp0
  · have hVU := complement_closure_inf_eq_bot U
    have hGzero := stalk_pushRestrict_zero_of_disjoint F U _ x hxc hVU
    exact hepiZ _ hπepi hGzero
end N4
theorem unit_cokernel_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x)
  := @N4.unit_cokernel_stalk_zero
namespace N5
theorem interior_frontier_open : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  rw [U.isOpen.frontier_eq]
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have hcl : x ∈ closure (U : Set X) := (interior_subset hx).1
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hcl _ isOpen_interior hx
  exact (interior_subset hyV).2 hyU
end N5
theorem interior_frontier_open : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N5.interior_frontier_open
namespace N6
theorem image_cokernel_shortExact : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ShortComplex.ShortExact (ShortComplex.mk (Abelian.image.ι (unitPushRestrict F U)) (cokernel.π (Abelian.image.ι (unitPushRestrict F U))) (cokernel.condition _)) := by
  intro X F U
  exact { exact := ShortComplex.exact_cokernel _, mono_f := inferInstance, epi_g := inferInstance }
end N6
theorem image_cokernel_shortExact : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ShortComplex.ShortExact (ShortComplex.mk (Abelian.image.ι (unitPushRestrict F U)) (cokernel.π (Abelian.image.ι (unitPushRestrict F U))) (cokernel.condition _))
  := @N6.image_cokernel_shortExact
namespace N7
theorem kernel_factor_shortExact : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ShortComplex.ShortExact (ShortComplex.mk (kernel.ι (Abelian.factorThruImage (unitPushRestrict F U))) (Abelian.factorThruImage (unitPushRestrict F U)) (kernel.condition _)) := by
  intro X F U
  exact { exact := ShortComplex.exact_kernel _, mono_f := inferInstance, epi_g := inferInstance }
end N7
theorem kernel_factor_shortExact : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ShortComplex.ShortExact (ShortComplex.mk (kernel.ι (Abelian.factorThruImage (unitPushRestrict F U))) (Abelian.factorThruImage (unitPushRestrict F U)) (kernel.condition _))
  := @N7.kernel_factor_shortExact
namespace N0





















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n H1 H2 J 𝔘 _ κ F hLeray ω
  have hS1 := image_cokernel_shortExact F (𝔘 ω)
  have hS2 := kernel_factor_shortExact F (𝔘 ω)
  have hQ : Subsingleton (Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (n + 1)) :=
    H2 (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (interior_frontier_open (𝔘 ω))
      (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω))))
      (fun x hx => unit_cokernel_stalk_zero F (𝔘 ω) x hx)
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    have h0 := hQ.elim (Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω))))) (add_zero (n + 1))) 0
    obtain ⟨x1, hx1⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS1 y h0
    obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS2 x1 rfl ((H1 _).elim _ _)
    obtain ⟨c, hc, hcx⟩ := hLeray x2
    have hy : y = Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) := by
      rw [← hx1, ← hx2, ext_comp_mk0_assoc, Abelian.image.fac, hcx]
    rw [hy]
    exact unit_kills_H n 𝔘 κ F ω c hc
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
