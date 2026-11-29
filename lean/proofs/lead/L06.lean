import Mathlib

/-! No-outline target, lead-agent comparison, run L06, with a lead agent (v8: 3 workers + lead); Haiku at medium effort, stop rule + true record: assembled final proof.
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
theorem cechInter_cons_le' {X : TopCat.{u}} {ι : Type v} {n : ℕ} (𝔘 : ι → Opens X) (ω : ι) (τ : Fin (n + 1) → ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := by
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [Fin.cons_zero]; exact inf_le_right
  · simp only [Fin.cons_succ]; exact inf_le_left.trans (iInf_le _ i)

theorem cons_succAbove_succ' {ι : Type v} {n : ℕ} (ω : ι) (σ : Fin (n + 2) → ι) (i : Fin (n + 2)) :
    (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ i).succAbove = Fin.cons ω (σ ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun m => ?_) j
  · have h0 : (Fin.succ i).succAbove (0 : Fin (n + 2)) = 0 := by
      simp [Fin.succAbove]
    simp [h0]
  · simp [Fin.succ_succAbove_succ]

theorem transport_restr {X : TopCat.{u}} {ι : Type v} {p : ℕ} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (c : CechCochain F 𝔘 p) (A : Opens X) (f g : Fin (p + 1) → ι) (h : f = g) (h1 : A ≤ cechInter 𝔘 f) (h2 : A ≤ cechInter 𝔘 g) :
    (F.map (homOfLE h1).op).hom (c f) = (F.map (homOfLE h2).op).hom (c g) := by
  subst h
  rfl

theorem map_map_restr {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  rw [← AddCommGrpCat.comp_apply, ← F.map_comp]
  rfl
theorem cech_unit_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X) (ω : ι) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι n 𝔘 ω F c hc
  refine ⟨fun τ => (F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hσ := congrFun hc (Fin.cons ω σ)
  simp only [cechD] at hσ
  rw [Fin.sum_univ_succ] at hσ
  have h2 := congrArg (F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω σ)).op).hom hσ
  simp only [map_add, map_sum, map_zsmul] at h2
  have e0 : (F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom (c (Fin.cons ω σ ∘ Fin.succAbove 0))) = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [map_map_restr]
    exact transport_restr F.1 𝔘 c (cechInter 𝔘 σ ⊓ 𝔘 ω) (Fin.cons ω σ ∘ Fin.succAbove 0) σ (by funext j; simp [Fin.succAbove_zero]) _ _
  have ei : ∀ i : Fin (n + 2), (F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ i))).op).hom (c (Fin.cons ω σ ∘ (Fin.succ i).succAbove))) = (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ i)).trans (cechInter_cons_le' 𝔘 ω (σ ∘ i.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ i.succAbove))) := by
    intro i
    rw [map_map_restr]
    exact transport_restr F.1 𝔘 c _ _ _ (cons_succAbove_succ' ω σ i) _ _
  have hsum : ∑ i : Fin (n + 2), ((-1 : ℤ) ^ ((i : ℕ) + 1)) • (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ i)).trans (cechInter_cons_le' 𝔘 ω (σ ∘ i.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ i.succAbove))) = -∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ i)).trans (cechInter_cons_le' 𝔘 ω (σ ∘ i.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ i.succAbove))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ, mul_neg_one, neg_smul]
  have eR : ∀ k : Fin (n + 2), ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom ((F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω (σ ∘ k.succAbove))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove)))) = (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)).trans (cechInter_cons_le' 𝔘 ω (σ ∘ k.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := fun k =>
    map_map_restr F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)) (cechInter_cons_le' 𝔘 ω (σ ∘ k.succAbove)) (c (Fin.cons ω (σ ∘ k.succAbove)))
  show (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) = _
  unfold cechD
  simp only [eR]
  simp only [pow_zero, one_smul, Fin.val_zero, Fin.val_succ] at h2
  simp only [e0, ei] at h2
  have hz : ((0 : CechCochain F.1 𝔘 (n + 1 + 1)) (Fin.cons ω σ)) = 0 := rfl
  rw [hz, map_zero] at h2
  rw [hsum] at h2
  exact add_neg_eq_zero.mp h2
end N1
theorem cech_unit_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X) (ω : ι) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N1.cech_unit_homotopy
namespace N6
theorem res_comp_aux {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {U V W : Opens X} (h1 : U ≤ V) (h2 : V ≤ W) (x : F.obj (op W)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  show (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x = _
  rw [← F.map_comp]
  rfl

theorem res_tuple_aux {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) {p : ℕ} (A : Opens X) (τ τ' : Fin (p + 1) → ι) (h : τ = τ') (P : A ≤ cechInter 𝔘 τ) (P' : A ≤ cechInter 𝔘 τ') (c : CechCochain F 𝔘 p) :
    (F.map (homOfLE P).op).hom (c τ) = (F.map (homOfLE P').op).hom (c τ') := by
  subst h
  rfl

theorem cech_pow_aux (a b : ℕ) (h : (a + b) % 2 = 1) : (-1 : ℤ) ^ a + (-1) ^ b = 0 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · rw [Even.neg_one_pow (Nat.even_iff.2 ha), Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
    norm_num
  · rw [Odd.neg_one_pow (Nat.odd_iff.2 ha), Even.neg_one_pow (Nat.even_iff.2 (by omega))]
    norm_num

theorem cech_succ_val {p : ℕ} (k : Fin (p + 3)) (j : Fin (p + 2)) :
    ((k.succAbove j : Fin (p + 3)) : ℕ) = if (j : ℕ) < (k : ℕ) then (j : ℕ) else (j : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs <;> simp_all [Fin.lt_def]

theorem cech_pred_val {p : ℕ} (j : Fin (p + 2)) (k : Fin (p + 3)) :
    ((j.predAbove k : Fin (p + 2)) : ℕ) = if (j : ℕ) < (k : ℕ) then (k : ℕ) - 1 else (k : ℕ) := by
  by_cases h : (j : ℕ) < (k : ℕ)
  · have h' : j.castSucc < k := by
      rw [Fin.lt_def, Fin.val_castSucc]; exact h
    simp [Fin.predAbove, h', h]
  · have h' : ¬ j.castSucc < k := by
      rw [Fin.lt_def, Fin.val_castSucc]; exact h
    simp [Fin.predAbove, h', h]

theorem cech_parity_aux {p : ℕ} (k : Fin (p + 3)) (j : Fin (p + 2)) :
    ((k : ℕ) + (j : ℕ) + ((k.succAbove j : Fin (p + 3)) : ℕ) + ((j.predAbove k : Fin (p + 2)) : ℕ)) % 2 = 1 := by
  rw [cech_succ_val, cech_pred_val]
  split_ifs <;> omega

theorem cech_inv1_aux {p : ℕ} (k : Fin (p + 3)) (j : Fin (p + 2)) :
    (k.succAbove j).succAbove (j.predAbove k) = k := by
  ext
  rw [cech_succ_val (k.succAbove j) (j.predAbove k), cech_pred_val j k, cech_succ_val k j]
  split_ifs <;> omega

theorem cech_inv2_aux {p : ℕ} (k : Fin (p + 3)) (j : Fin (p + 2)) :
    (j.predAbove k).predAbove (k.succAbove j) = j := by
  ext
  rw [cech_pred_val (j.predAbove k) (k.succAbove j), cech_pred_val j k, cech_succ_val k j]
  split_ifs <;> omega

theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p c) = 0 := by
  intro X ι F 𝔘 p c
  funext σ
  simp only [cechD, map_sum, map_zsmul, Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun x _ => (x.1.succAbove x.2, x.2.predAbove x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ _
    dsimp only
    rw [res_comp_aux, res_comp_aux]
    have hτ : (σ ∘ k.succAbove) ∘ j.succAbove = (σ ∘ (k.succAbove j).succAbove) ∘ (j.predAbove k).succAbove :=
      Fin.removeNth_removeNth_eq_swap σ j k
    have E := res_tuple_aux F 𝔘 (cechInter 𝔘 σ) ((σ ∘ k.succAbove) ∘ j.succAbove)
      ((σ ∘ (k.succAbove j).succAbove) ∘ (j.predAbove k).succAbove) hτ
      ((cechInter_le 𝔘 σ k).trans (cechInter_le 𝔘 _ j))
      ((cechInter_le 𝔘 σ (k.succAbove j)).trans (cechInter_le 𝔘 _ (j.predAbove k))) c
    rw [E, ← mul_smul, ← mul_smul, ← add_smul, ← pow_add, ← pow_add,
      cech_pow_aux ((k : ℕ) + (j : ℕ)) ((k.succAbove j : ℕ) + (j.predAbove k : ℕ))
        (by have := cech_parity_aux k j; omega), zero_smul]
  · intro x _ _ h
    exact Fin.succAbove_ne x.1 x.2 (congrArg Prod.fst h)
  · intro x _
    exact Finset.mem_univ _
  · intro x _
    exact Prod.ext (cech_inv1_aux x.1 x.2) (cech_inv2_aux x.1 x.2)
end N6
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p c) = 0
  := @N6.cechD_cechD
namespace N2



theorem leray_class_killed : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ n ι 𝔘 κ F ω c hc
  obtain ⟨b, hb⟩ := cech_unit_homotopy n 𝔘 ω F c hc
  have hcc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [hb]
    exact cechD_cechD _ 𝔘 n b
  have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hcc
  have key : ∀ (Y : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hY : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) Y = 0), Y = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) Y hY = 0 := by
    intro Y hY hYb
    subst hYb
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b hY
  rw [← hnat]
  exact key _ hcc hb
end N2
theorem leray_class_killed : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N2.leray_class_killed
namespace N3
theorem ext_factor_through : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ S : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H S (n + 2))) → ∀ {F G K : TopCat.Sheaf AddCommGrpCat.{u} X}, Subsingleton (Sheaf.H K (n + 1)) → ∀ (η : F ⟶ G) (q : G ⟶ K) (h : η ≫ q = 0) (hepi : Epi q), (ShortComplex.mk η q h).Exact → ∀ (x : Sheaf.H G (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ η) (add_zero (n + 1)) = x := by
  intro X _ n hA F G K hK η q h hepi hex x
  let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel q) inferInstance hepi
  have hz : x.comp (Abelian.Ext.mk₀ q) (add_zero (n + 1)) = 0 := hK.elim _ _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS x hz
  have hx₁' : x₁.comp (Abelian.Ext.mk₀ (kernel.ι q)) (add_zero (n + 1)) = x := hx₁
  have hfac : kernel.lift q η h ≫ kernel.ι q = η := kernel.lift_ι q η h
  have hη' : Epi (kernel.lift q η h) := (ShortComplex.exact_iff_epi_kernel_lift (ShortComplex.mk η q h)).mp hex
  let T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) := ShortComplex.mk (kernel.ι (kernel.lift q η h)) (kernel.lift q η h) (kernel.condition _)
  have hT : T.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance hη'
  have hzero : x₁.comp hT.extClass rfl = 0 := (hA T.X₁).elim _ _
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hT x₁ rfl hzero
  have hy' : y.comp (Abelian.Ext.mk₀ (kernel.lift q η h)) (add_zero (n + 1)) = x₁ := hy
  refine ⟨y, ?_⟩
  have key : Abelian.Ext.mk₀ η = (Abelian.Ext.mk₀ (kernel.lift q η h)).comp (Abelian.Ext.mk₀ (kernel.ι q)) (add_zero 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, hfac]
  rw [key, ← Abelian.Ext.comp_assoc y (Abelian.Ext.mk₀ (kernel.lift q η h)) (Abelian.Ext.mk₀ (kernel.ι q)) (add_zero (n + 1)) (add_zero 0) rfl, hy']
  exact hx₁'
end N3
theorem ext_factor_through : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ S : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H S (n + 2))) → ∀ {F G K : TopCat.Sheaf AddCommGrpCat.{u} X}, Subsingleton (Sheaf.H K (n + 1)) → ∀ (η : F ⟶ G) (q : G ⟶ K) (h : η ≫ q = 0) (hepi : Epi q), (ShortComplex.mk η q h).Exact → ∀ (x : Sheaf.H G (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ η) (add_zero (n + 1)) = x
  := @N3.ext_factor_through
namespace N7
theorem stalk_epi_aux : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) [Epi f] (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) := by
  intro X A B f _ x
  rw [AddCommGrpCat.epi_iff_surjective]
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks f.hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr inferInstance) x
end N7
theorem stalk_epi_aux : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B)
    [Epi f] (x : X),
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)
  := @N7.stalk_epi_aux
namespace N4
theorem off_frontier_aux {X : TopCat.{u}} (U : Opens X) (x : X)
    (hx : x ∉ frontier (U : Set X)) : x ∈ U ∨ x ∉ closure (U : Set X) := by
  by_cases h : x ∈ closure (U : Set X)
  · left
    by_contra hU
    exact hx ⟨h, fun hi => hU (by rwa [U.isOpen.interior_eq] at hi)⟩
  · exact Or.inr h

theorem zero_of_epi_eq_zero_aux {C : Type*} [CategoryTheory.Category C]
    [CategoryTheory.Limits.HasZeroMorphisms C] {A B : C} (f : A ⟶ B) (hepi : Epi f) (h : f = 0) :
    CategoryTheory.Limits.IsZero B := by
  haveI := hepi
  have hid : 𝟙 B = 0 := (cancel_epi f).1 (by rw [Category.comp_id, Limits.comp_zero]; exact h)
  exact (IsZero.iff_id_eq_zero B).mpr hid

theorem eq_zero_of_comp_epi_aux {C : Type*} [CategoryTheory.Category C]
    [CategoryTheory.Limits.HasZeroMorphisms C] {A B D : C} (f : A ⟶ B) (hepi : Epi f)
    (g : B ⟶ D) (h : f ≫ g = 0) : g = 0 := by
  haveI := hepi
  exact (cancel_epi f).1 (by rw [h, Limits.comp_zero])

theorem stalk_zero_off_closure_aux {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : Opens X) (x : X) (hx : x ∉ closure (U : Set X)) :
    CategoryTheory.Limits.IsZero ((restrictPush F.1 U).stalk x) := by
  have key : ∀ t : (restrictPush F.1 U).stalk x, t = 0 := by
    intro t
    obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
    let W : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    have hxW : x ∈ V ⊓ W := ⟨m, hx⟩
    have hdisj : (V ⊓ W) ⊓ U = ⊥ := by
      apply TopologicalSpace.Opens.ext
      rw [TopologicalSpace.Opens.coe_bot, Set.eq_empty_iff_forall_notMem]
      intro y hy
      exact hy.1.2 (subset_closure hy.2)
    have hz : CategoryTheory.Limits.IsZero (F.1.obj (op ((V ⊓ W) ⊓ U))) :=
      (TopCat.Sheaf.isTerminalOfEqEmpty F hdisj).isZero
    haveI : Subsingleton ((restrictPush F.1 U).obj (op (V ⊓ W))) :=
      AddCommGrpCat.subsingleton_of_isZero hz
    have hi : V ⊓ W ≤ V := inf_le_left
    have hres := TopCat.Presheaf.germ_res_apply (restrictPush F.1 U) (homOfLE hi) x hxW s
    rw [← hres, Subsingleton.elim ((restrictPush F.1 U).map (homOfLE hi).op s) 0, map_zero]
  haveI : Subsingleton ((restrictPush F.1 U).stalk x) := ⟨fun a b => (key a).trans (key b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _






theorem unit_stalk_epi_aux {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hxU : x ∈ U) :
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
  have hxVU : x ∈ V ⊓ U := ⟨m, hxU⟩
  refine ⟨(TopCat.Presheaf.germ F.1 (V ⊓ U) x hxVU) s, ?_⟩
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hxVU (unitPushRestrict F U).hom s).trans
    (TopCat.Presheaf.germ_res_apply (restrictPush F.1 U) (homOfLE (inf_le_left : V ⊓ U ≤ V))
      x hxVU s)

theorem unit_cokernel_stalks : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∃ (K : TopCat.Sheaf AddCommGrpCat.{u} X) (q : pushRestrict F U ⟶ K) (h : unitPushRestrict F U ≫ q = 0), Epi q ∧ (ShortComplex.mk (unitPushRestrict F U) q h).Exact ∧ ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk K.1 x) := by
  intro X F U
  refine ⟨cokernel (unitPushRestrict F U), cokernel.π _, cokernel.condition _, inferInstance,
    ShortComplex.exact_cokernel _, ?_⟩
  intro x hx
  have hE := stalk_epi_aux (cokernel.π (unitPushRestrict F U)) x
  have hq : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (cokernel.π (unitPushRestrict F U)).hom = 0 := by
    rcases off_frontier_aux U x hx with hxU | hxc
    · have hη := unit_stalk_epi_aux F U x hxU
      have hc : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
        congrArg (fun g => g.hom) (cokernel.condition (unitPushRestrict F U))
      exact eq_zero_of_comp_epi_aux _ hη _ (by rw [← Functor.map_comp, hc, Functor.map_zero])
    · exact (stalk_zero_off_closure_aux F U x hxc).eq_of_src _ 0
  exact zero_of_epi_eq_zero_aux _ hE hq
end N4
theorem unit_cokernel_stalks : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∃ (K : TopCat.Sheaf AddCommGrpCat.{u} X) (q : pushRestrict F U ⟶ K) (h : unitPushRestrict F U ≫ q = 0), Epi q ∧ (ShortComplex.mk (unitPushRestrict F U) q h).Exact ∧ ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk K.1 x)
  := @N4.unit_cokernel_stalks
namespace N5
theorem interior_frontier_open_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  constructor
  · intro hx
    exfalso
    have hV : IsOpen (interior (frontier (U : Set X))) := isOpen_interior
    have hcl : x ∈ closure (U : Set X) := (interior_subset hx).1
    have hdisj : ∀ y ∈ interior (frontier (U : Set X)), y ∉ (U : Set X) := by
      intro y hy hyU
      have h1 : y ∈ frontier (U : Set X) := interior_subset hy
      have h2 : y ∈ interior (U : Set X) := by
        rw [U.isOpen.interior_eq]
        exact hyU
      exact h1.2 h2
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hcl (interior (frontier (U : Set X))) hV hx
    exact hdisj y hyV hyU
  · intro hx
    exact absurd hx (Set.notMem_empty x)
end N5
theorem interior_frontier_open_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N5.interior_frontier_open_empty
namespace N0















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hvan hsupp ι 𝔘 _hcov κ F hLeray ω
  obtain ⟨K, q, h, hepi, hex, hstalk⟩ := unit_cokernel_stalks F (𝔘 ω)
  have hKsub : Subsingleton (Sheaf.H K (n + 1)) :=
    hsupp _ isClosed_frontier (interior_frontier_open_empty (𝔘 ω)) K hstalk
  have hzero : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    obtain ⟨y, hy⟩ := ext_factor_through n hvan hKsub (unitPushRestrict F (𝔘 ω)) q h hepi hex x
    obtain ⟨c, hc, rfl⟩ := hLeray y
    rw [← hy]
    exact leray_class_killed n 𝔘 κ F ω c hc
  exact ⟨fun a b => by rw [hzero a, hzero b]⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
