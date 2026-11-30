import Mathlib

/-! No-outline target, checked-doubts comparison, run D07, with checked doubts (v9: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem D07x_res_comp {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : P.obj (op C)) :
    (P.map (homOfLE h1).op).hom ((P.map (homOfLE h2).op).hom x) = (P.map (homOfLE (h1.trans h2)).op).hom x :=
  (congrArg (fun φ : P.obj (op C) ⟶ P.obj (op A) => φ.hom x) (P.map_comp (homOfLE h2).op (homOfLE h1).op)).symm

theorem D07x_congr {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) {m : ℕ}
    (c : CechCochain P 𝔘 m) {B : Opens X} (f g : Fin (m + 1) → ι) (h : f = g)
    (H1 : B ≤ cechInter 𝔘 f) (H2 : B ≤ cechInter 𝔘 g) :
    (P.map (homOfLE H1).op).hom (c f) = (P.map (homOfLE H2).op).hom (c g) := by
  subst h; rfl

theorem D07x_succ_val {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    ((p.succAbove i : Fin (n + 1)) : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs <;> simp_all [Fin.lt_def, Fin.val_castSucc] <;> omega

theorem D07x_pred_val {n : ℕ} (p : Fin n) (i : Fin (n + 1)) :
    ((p.predAbove i : Fin n) : ℕ) = if (p : ℕ) < (i : ℕ) then (i : ℕ) - 1 else (i : ℕ) := by
  unfold Fin.predAbove
  by_cases h : (p : ℕ) < (i : ℕ)
  · have h' : p.castSucc < i := by rw [Fin.lt_def, Fin.val_castSucc]; exact h
    rw [dif_pos h', if_pos h, Fin.val_pred]
  · have h' : ¬ p.castSucc < i := by rw [Fin.lt_def, Fin.val_castSucc]; exact h
    rw [dif_neg h', if_neg h, Fin.coe_castPred]

theorem D07x_parity (m n : ℕ) (h : m % 2 = (n + 1) % 2) : (-1 : ℤ) ^ m = -((-1 : ℤ) ^ n) := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two, pow_succ, mul_neg_one]

theorem D07x_sign2 {M : Type*} [AddCommGroup M] (a b c d : ℕ) (h : (c + d) % 2 = (a + b + 1) % 2) (x : M) :
    ((-1 : ℤ) ^ c) • ((-1 : ℤ) ^ d) • x = -(((-1 : ℤ) ^ a) • ((-1 : ℤ) ^ b) • x) := by
  have hm : (-1 : ℤ) ^ c * (-1 : ℤ) ^ d = -((-1 : ℤ) ^ a * (-1 : ℤ) ^ b) := by
    rw [← pow_add, ← pow_add]; exact D07x_parity _ _ h
  rw [smul_smul, smul_smul, hm, neg_smul]

theorem D07x_key {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) {p : ℕ}
    (σ : Fin (p + 3) → ι) (b : CechCochain P 𝔘 p) (a c : Fin (p + 3)) (e d : Fin (p + 2))
    (h : σ ∘ (a.succAbove ∘ e.succAbove) = σ ∘ (c.succAbove ∘ d.succAbove)) :
    (P.map (homOfLE ((cechInter_le 𝔘 σ a).trans (cechInter_le 𝔘 (σ ∘ a.succAbove) e))).op).hom (b (σ ∘ a.succAbove ∘ e.succAbove))
      = (P.map (homOfLE ((cechInter_le 𝔘 σ c).trans (cechInter_le 𝔘 (σ ∘ c.succAbove) d))).op).hom (b (σ ∘ c.succAbove ∘ d.succAbove)) :=
  D07x_congr P 𝔘 b _ _ h _ _

theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0 := by
  intro X ι F 𝔘 p b
  funext σ
  show ∑ k : Fin (p + 3), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom (∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • (F.map (homOfLE (cechInter_le 𝔘 (σ ∘ k.succAbove) j)).op).hom (b ((σ ∘ k.succAbove) ∘ j.succAbove))) = 0
  simp only [map_sum, map_zsmul, Finset.smul_sum, D07x_res_comp]
  have key : ∑ x : Fin (p + 3) × Fin (p + 2), ((-1 : ℤ) ^ (x.1 : ℕ)) • ((-1 : ℤ) ^ (x.2 : ℕ)) • (F.map (homOfLE ((cechInter_le 𝔘 σ x.1).trans (cechInter_le 𝔘 (σ ∘ x.1.succAbove) x.2))).op).hom (b (σ ∘ x.1.succAbove ∘ x.2.succAbove)) = 0 := by
    refine Finset.sum_involution (fun x _ => (x.1.succAbove x.2, x.2.predAbove x.1)) ?_ ?_ ?_ ?_
    · rintro ⟨a, e⟩ _
      dsimp only
      have hfun : a.succAbove ∘ e.succAbove = (a.succAbove e).succAbove ∘ (e.predAbove a).succAbove := by
        funext y; apply Fin.ext
        simp only [Function.comp, D07x_succ_val, D07x_pred_val]
        split_ifs <;> omega
      have hpar : (((a.succAbove e : Fin (p + 3)) : ℕ) + ((e.predAbove a : Fin (p + 2)) : ℕ)) % 2 = ((a : ℕ) + (e : ℕ) + 1) % 2 := by
        simp only [D07x_succ_val, D07x_pred_val]
        split_ifs <;> omega
      rw [← D07x_key F 𝔘 σ b a (a.succAbove e) e (e.predAbove a) (by rw [hfun]), D07x_sign2 _ _ _ _ hpar]
      simp
    · rintro ⟨a, e⟩ _ _ h
      exact Fin.succAbove_ne _ _ (congrArg Prod.fst h)
    · intro x _; exact Finset.mem_univ _
    · rintro ⟨a, e⟩ _
      dsimp only
      refine Prod.ext (Fin.succAbove_succAbove_predAbove a e) ?_
      apply Fin.ext
      simp only [D07x_pred_val, D07x_succ_val]
      split_ifs <;> omega
  rw [Fintype.sum_prod_type] at key
  exact key
end N1
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0
  := @N1.cechD_cechD
namespace N2
theorem D07x_cons_le {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) {m : ℕ} (ω : ι) (τ : Fin (m + 1) → ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := by
  unfold cechInter
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · exact inf_le_right
  · exact inf_le_left.trans (iInf_le (fun i => 𝔘 (τ i)) j)

theorem D07x_res_comp {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : P.obj (op C)) :
    (P.map (homOfLE h1).op).hom ((P.map (homOfLE h2).op).hom x) = (P.map (homOfLE (h1.trans h2)).op).hom x :=
  (congrArg (fun φ : P.obj (op C) ⟶ P.obj (op A) => φ.hom x) (P.map_comp (homOfLE h2).op (homOfLE h1).op)).symm

theorem D07x_congr {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) {m : ℕ}
    (c : CechCochain P 𝔘 m) {B : Opens X} (f g : Fin (m + 1) → ι) (h : f = g)
    (H1 : B ≤ cechInter 𝔘 f) (H2 : B ≤ cechInter 𝔘 g) :
    (P.map (homOfLE H1).op).hom (c f) = (P.map (homOfLE H2).op).hom (c g) := by
  subst h; rfl

theorem D07x_sign {M : Type*} [AddCommGroup M] (j : ℕ) (x : M) :
    ((-1 : ℤ) ^ (j + 1)) • x = -(((-1 : ℤ) ^ j) • x) := by
  rw [pow_succ, mul_smul, neg_smul, one_smul, smul_neg]

theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι F 𝔘 ω n c hc
  refine ⟨fun τ => (F.1.map (homOfLE (D07x_cons_le 𝔘 ω τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hc' : ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k)).op).hom (c (Fin.cons ω σ ∘ k.succAbove)) = 0 :=
    congrArg (fun x => x (Fin.cons ω σ)) hc
  rw [Fin.sum_univ_succ] at hc'
  have hBA : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := D07x_cons_le 𝔘 ω σ
  have hΦ := congrArg (fun x => (F.1.map (homOfLE hBA).op).hom x) hc'
  have h0 : (F.1.map (homOfLE hBA).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom (c (Fin.cons ω σ ∘ (0 : Fin (n + 3)).succAbove))) = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [D07x_res_comp]
    have hf : Fin.cons ω σ ∘ (0 : Fin (n + 3)).succAbove = σ := by
      funext i; rw [Fin.succAbove_zero]; rfl
    exact D07x_congr F.1 𝔘 c _ _ hf _ _
  have hjfun : ∀ j : Fin (n + 2), Fin.cons ω σ ∘ j.succ.succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
    intro j; funext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [Fin.succ_succAbove_zero]
    · simp [Fin.succ_succAbove_succ]
  have hj : ∀ j : Fin (n + 2), (F.1.map (homOfLE hBA).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) j.succ)).op).hom (c (Fin.cons ω σ ∘ j.succ.succAbove))) = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom ((F.1.map (homOfLE (D07x_cons_le 𝔘 ω (σ ∘ j.succAbove))).op).hom (c (Fin.cons ω (σ ∘ j.succAbove)))) := by
    intro j
    rw [D07x_res_comp, D07x_res_comp]
    exact D07x_congr F.1 𝔘 c _ _ (hjfun j) _ _
  simp only [map_add, map_sum, map_zsmul, map_zero, Fin.val_zero, pow_zero, one_smul, Fin.val_succ] at hΦ
  simp only [h0, hj] at hΦ
  simp only [D07x_sign, Finset.sum_neg_distrib, map_neg] at hΦ
  exact add_neg_eq_zero.mp hΦ
end N2
theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N2.cech_unit_coboundary
namespace N4
theorem kernel_image_ses : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (hz : kernel.ι f ≫ Abelian.factorThruImage f = 0), (CategoryTheory.ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz).ShortExact := by
  intro X A B f hz
  refine CategoryTheory.ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  refine CategoryTheory.ShortComplex.exact_of_f_is_kernel _ ?_
  have hk : ∀ {W : TopCat.Sheaf AddCommGrpCat.{u} X} (k : W ⟶ A), k ≫ Abelian.factorThruImage f = 0 → k ≫ f = 0 := by
    intro W k h
    rw [← Abelian.image.fac f, ← CategoryTheory.Category.assoc, h, CategoryTheory.Limits.zero_comp]
  refine CategoryTheory.Limits.KernelFork.IsLimit.ofι (kernel.ι f) hz
    (fun {_} k h => kernel.lift f k (hk k h)) (fun {_} k h => by simp) (fun {_} k h m hm => ?_)
  apply (cancel_mono (kernel.ι f)).1
  rw [hm, kernel.lift_ι]
end N4
theorem kernel_image_ses : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B)
    (hz : kernel.ι f ≫ Abelian.factorThruImage f = 0),
    (CategoryTheory.ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz).ShortExact
  := @N4.kernel_image_ses
namespace N7
theorem stalk_cokernel_zero_of_epi : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (m : A ⟶ B) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map m.hom) → IsZero (TopCat.Presheaf.stalk (cokernel m).1 x) := by
  intro X A B m x hE
  let J := Opens.grothendieckTopology X
  let F := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  haveI : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive F
  let P : TopCat.Presheaf AddCommGrpCat.{u} X := cokernel m.hom
  let Y : TopCat.Sheaf AddCommGrpCat.{u} X := cokernel m
  haveI : Epi (F.map m.hom) := hE
  have hP0 : IsZero (F.obj P) :=
    IsZero.of_iso (CategoryTheory.Limits.isZero_cokernel_of_epi (F.map m.hom)) (CategoryTheory.Limits.PreservesCokernel.iso F m.hom)
  let Q : TopCat.Sheaf AddCommGrpCat.{u} X := (presheafToSheaf J AddCommGrpCat.{u}).obj P
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
  have hQ : IsZero (F.obj Q.1) := IsZero.of_iso hP0 (asIso (F.map (toSheafify J P))).symm
  have hcond : m.hom ≫ (cokernel.π m).hom = 0 := congrArg (fun f => f.hom) (cokernel.condition m)
  let η : P ⟶ Y.1 := cokernel.desc m.hom (cokernel.π m).hom hcond
  let R' : Q.1 ⟶ Y.1 := sheafifyLift J η Y.2
  let R : Q ⟶ Y := (sheafToPresheaf J AddCommGrpCat.{u}).preimage R'
  have hR : (sheafToPresheaf J AddCommGrpCat.{u}).map R = R' := (sheafToPresheaf J AddCommGrpCat.{u}).map_preimage R'
  have hg : m.hom ≫ (cokernel.π m.hom ≫ toSheafify J P) = 0 := by
    rw [← Category.assoc, cokernel.condition, zero_comp]
  let gS : B ⟶ Q := (sheafToPresheaf J AddCommGrpCat.{u}).preimage (cokernel.π m.hom ≫ toSheafify J P)
  have hgS' : (sheafToPresheaf J AddCommGrpCat.{u}).map gS = cokernel.π m.hom ≫ toSheafify J P :=
    (sheafToPresheaf J AddCommGrpCat.{u}).map_preimage _
  have hgS : m ≫ gS = 0 := by
    apply Sheaf.hom_ext
    show m.hom ≫ (sheafToPresheaf J AddCommGrpCat.{u}).map gS = 0
    rw [hgS', hg]
  let h : Y ⟶ Q := cokernel.desc m gS hgS
  have hid : h ≫ R = 𝟙 Y := by
    apply (cancel_epi (cokernel.π m)).1
    rw [← Category.assoc, cokernel.π_desc, Category.comp_id]
    apply Sheaf.hom_ext
    show (sheafToPresheaf J AddCommGrpCat.{u}).map gS ≫ (sheafToPresheaf J AddCommGrpCat.{u}).map R = (cokernel.π m).hom
    rw [hgS', hR, Category.assoc, toSheafify_sheafifyLift]
    exact cokernel.π_desc m.hom (cokernel.π m).hom hcond
  have hr : F.map h.hom ≫ F.map R.hom = 𝟙 (F.obj Y.1) := by
    rw [← F.map_comp, ← F.map_id]
    exact congrArg F.map (congrArg (fun f => f.hom) hid)
  rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero]
  calc 𝟙 (F.obj Y.1) = F.map h.hom ≫ F.map R.hom := hr.symm
    _ = 0 := by rw [hQ.eq_of_tgt (F.map h.hom) 0, zero_comp]
end N7
theorem stalk_cokernel_zero_of_epi : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (m : A ⟶ B) (x : X),
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map m.hom) →
    IsZero (TopCat.Presheaf.stalk (cokernel m).1 x)
  := @N7.stalk_cokernel_zero_of_epi
namespace N9
theorem sheaf_bot_subsingleton : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (W : Opens X), W = ⊥ → Subsingleton (F.1.obj (Opposite.op W)) := by
  intro X F W hW
  subst hW
  have hbot : (⊥ : CategoryTheory.Sieve (⊥ : Opens X)) ∈ Opens.grothendieckTopology X ⊥ := by
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    simp at hx
  have hit := CategoryTheory.Sheaf.isTerminalOfBotCover F ⊥ hbot
  constructor
  intro a b
  let f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (Opposite.op (⊥ : Opens X)) :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ a).comp AddEquiv.ulift.toAddMonoidHom)
  let g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (Opposite.op (⊥ : Opens X)) :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ b).comp AddEquiv.ulift.toAddMonoidHom)
  have h := CategoryTheory.Limits.IsTerminal.hom_ext hit f g
  have h1 : f (ULift.up 1) = g (ULift.up 1) := by rw [h]
  have e1 : f (ULift.up 1) = a := one_smul ℤ a
  have e2 : g (ULift.up 1) = b := one_smul ℤ b
  rw [e1, e2] at h1
  exact h1
end N9
theorem sheaf_bot_subsingleton : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (W : Opens X), W = ⊥ → Subsingleton (F.1.obj (Opposite.op W))
  := @N9.sheaf_bot_subsingleton
namespace N8



theorem stalk_unit_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) ∩ (U : Set X)ᶜ → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, mV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  by_cases hxU : x ∈ U
  · have hxW : x ∈ V ⊓ U := Set.mem_inter mV hxU
    let s' : F.1.obj (Opposite.op (V ⊓ U)) := s
    refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW s', ?_⟩
    have hmid : ConcreteCategory.hom ((unitPushRestrict F U).hom.app (Opposite.op (V ⊓ U))) s' =
        ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) s' := rfl
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hxW (unitPushRestrict F U).hom s').trans (by
      rw [hmid]
      exact TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxW s)
  · have hxcl : x ∉ closure (U : Set X) := fun h => hx ⟨h, hxU⟩
    let V' : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    have hbot : V' ⊓ U = ⊥ := by
      apply Opens.ext
      ext y
      simp only [V', Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hy hyU
      exact hy (subset_closure hyU)
    have hbot2 : (V ⊓ V') ⊓ U = ⊥ := le_bot_iff.1 ((inf_le_inf_right U (inf_le_right : V ⊓ V' ≤ V')).trans hbot.le)
    have hx2 : x ∈ V ⊓ V' := Set.mem_inter mV hxcl
    have hsub2 : Subsingleton (F.1.obj (Opposite.op ((V ⊓ V') ⊓ U))) := sheaf_bot_subsingleton F _ hbot2
    refine ⟨0, ?_⟩
    rw [map_zero, ← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ V' ≤ V)) x hx2 s]
    have hz : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ V' ≤ V)).op) s = 0 :=
      @Subsingleton.elim _ hsub2 _ _
    rw [hz]
    exact (map_zero _).symm
end N8
theorem stalk_unit_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) ∩ (U : Set X)ᶜ →
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N8.stalk_unit_epi
namespace N5










theorem stalk_cokernel_unit_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∉ closure (U : Set X) ∩ (U : Set X)ᶜ), IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x) := by
  intro X F U x hx
  apply stalk_cokernel_zero_of_epi
  have := stalk_unit_epi F U x hx
  have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom := by
    rw [← Functor.map_comp]
    congr 1
    have hfac := Abelian.image.fac (unitPushRestrict F U)
    exact congrArg (fun g => g.hom) hfac
  exact epi_of_epi_fac hcomp
end N5
theorem stalk_cokernel_unit_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hx : x ∉ closure (U : Set X) ∩ (U : Set X)ᶜ),
    IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x)
  := @N5.stalk_cokernel_unit_isZero
namespace N6
theorem interior_closure_diff_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (closure (U : Set X) ∩ (U : Set X)ᶜ) = ∅ := by
  intro X U
  ext x
  constructor
  · intro hx
    obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.1 (interior_subset hx).1 _ isOpen_interior hx
    exact ((interior_subset hyW).2 hyU).elim
  · intro hx
    simp at hx
end N6
theorem interior_closure_diff_empty : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (closure (U : Set X) ∩ (U : Set X)ᶜ) = ∅
  := @N6.interior_closure_diff_empty
namespace N3














theorem unit_surjective_on_H : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (a : Sheaf.H (pushRestrict F U) (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) = a := by
  intro X _ n h2 hZ F U a
  have hcl : IsClosed (closure (U : Set X) ∩ (U : Set X)ᶜ) :=
    isClosed_closure.inter U.isOpen.isClosed_compl
  have hC : Subsingleton (Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F U))) (n + 1)) :=
    hZ _ hcl (interior_closure_diff_empty U) _ (fun x hx => stalk_cokernel_unit_isZero F U x hx)
  have hz : kernel.ι (unitPushRestrict F U) ≫ Abelian.factorThruImage (unitPushRestrict F U) = 0 := by
    apply (cancel_mono (Abelian.image.ι (unitPushRestrict F U))).1
    simp [Abelian.image.fac]
  have hS1 := kernel_image_ses (unitPushRestrict F U) hz
  have hS2 : (CategoryTheory.ShortComplex.mk (Abelian.image.ι (unitPushRestrict F U))
      (cokernel.π (Abelian.image.ι (unitPushRestrict F U))) (cokernel.condition _)).ShortExact :=
    CategoryTheory.ShortComplex.ShortExact.mk' (CategoryTheory.ShortComplex.exact_cokernel _) inferInstance inferInstance
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 a
    (@Subsingleton.elim (Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F U))) (n + 1)) hC _ _)
  have hx₁' : Abelian.Ext.comp x₁ (Abelian.Ext.mk₀ (Abelian.image.ι (unitPushRestrict F U))) (add_zero _) = a := hx₁
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 x₁ rfl
    (@Subsingleton.elim (Sheaf.H (kernel (unitPushRestrict F U)) (n + 1 + 1)) (h2 _) _ _)
  have hx₂' : Abelian.Ext.comp x₂ (Abelian.Ext.mk₀ (Abelian.factorThruImage (unitPushRestrict F U))) (add_zero _) = x₁ := hx₂
  have hfac : Abelian.Ext.mk₀ (unitPushRestrict F U) = (Abelian.Ext.mk₀ (Abelian.factorThruImage (unitPushRestrict F U))).comp
      (Abelian.Ext.mk₀ (Abelian.image.ι (unitPushRestrict F U))) (add_zero 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  refine ⟨x₂, ?_⟩
  rw [hfac, ← Abelian.Ext.comp_assoc, hx₂', hx₁']
  all_goals first | rfl | omega
end N3
theorem unit_surjective_on_H : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) (hZ : ∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (a : Sheaf.H (pushRestrict F U) (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) = a
  := @N3.unit_surjective_on_H
namespace N0









theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hZ ι 𝔘 hcov κ F hL ω
  refine ⟨fun a b => ?_⟩
  have hz : ∀ a : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), a = 0 := by
    intro a
    obtain ⟨y, hy⟩ := unit_surjective_on_H n h2 hZ F (𝔘 ω) a
    obtain ⟨c, hc, hκ⟩ := hL y
    obtain ⟨b, hb⟩ := cech_unit_coboundary F 𝔘 ω n c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [hb]; exact cechD_cechD _ 𝔘 n b
    have key : ∀ (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0), d = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) d hd = 0 := by
      rintro d hd rfl
      exact κ.map_coboundary _ b hd
    rw [← hy, ← hκ, ← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    exact key _ hc' hb
  rw [hz a, hz b]
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
