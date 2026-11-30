import Mathlib

/-! No-outline target, checked-doubts comparison, run D05, with checked doubts (v9: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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

namespace N5
theorem cech_fin_pairs_aux (p : ℕ) : ∃ g : Fin (p+3) × Fin (p+2) → Fin (p+3) × Fin (p+2),
    (∀ a, g a ≠ a) ∧ (∀ a, g (g a) = a) ∧
    (∀ a, ((g a).1.val + (g a).2.val) % 2 ≠ (a.1.val + a.2.val) % 2) ∧
    (∀ a i, a.1.succAbove (a.2.succAbove i) = (g a).1.succAbove ((g a).2.succAbove i)) := by
  refine ⟨fun a => (have h1 := a.1.isLt; have h2 := a.2.isLt;
    if h : a.2.val < a.1.val then (⟨a.2.val, by omega⟩, ⟨a.1.val - 1, by omega⟩)
    else (⟨a.2.val + 1, by omega⟩, ⟨a.1.val, by omega⟩)), ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, j⟩
    have hk := k.isLt
    have hj := j.isLt
    dsimp only
    split_ifs with h <;> simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk] <;> omega
  · rintro ⟨k, j⟩
    have hk := k.isLt
    have hj := j.isLt
    dsimp only
    split_ifs <;> simp_all [Prod.ext_iff, Fin.ext_iff] <;> (try split_ifs) <;>
      simp_all [Prod.ext_iff, Fin.ext_iff] <;> omega
  · rintro ⟨k, j⟩
    have hk := k.isLt
    have hj := j.isLt
    dsimp only
    split_ifs <;> simp only [Fin.val_mk] <;> omega
  · rintro ⟨k, j⟩ i
    have hk := k.isLt
    have hj := j.isLt
    dsimp only
    apply Fin.ext
    unfold Fin.succAbove
    split_ifs <;> simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_mk] at * <;> omega

theorem lemma_cech_d_d : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p c) = 0 := by
  intro X ι F 𝔘 p c
  obtain ⟨g, hg1, hg2, hpar, hid⟩ := cech_fin_pairs_aux p
  have hcomp : ∀ (A B C : Opens X) (hAB : A ≤ B) (hBC : B ≤ C) (x : F.obj (op C)),
      (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x)
        = (F.map (homOfLE (hAB.trans hBC)).op).hom x := by
    intro A B C hAB hBC x
    have h : F.map (homOfLE hBC).op ≫ F.map (homOfLE hAB).op
        = F.map (homOfLE (hAB.trans hBC)).op := by
      rw [← F.map_comp]
      try rfl
    exact congrArg (fun q => q.hom x) h
  have hVeq : ∀ (A : Opens X) (τ τ' : Fin (p+1) → ι) (h : A ≤ cechInter 𝔘 τ) (h' : A ≤ cechInter 𝔘 τ'),
      τ = τ' → (F.map (homOfLE h).op).hom (c τ) = (F.map (homOfLE h').op).hom (c τ') := by
    intro A τ τ' h h' e
    subst e
    rfl
  have hsign : ∀ n m : ℕ, n % 2 ≠ m % 2 → (-1:ℤ)^n + (-1)^m = 0 := by
    intro n m h
    have e1 : (-1:ℤ)^n = (-1)^(n % 2) := neg_one_pow_eq_pow_mod_two n
    have e2 : (-1:ℤ)^m = (-1)^(m % 2) := neg_one_pow_eq_pow_mod_two m
    rw [e1, e2]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · exact absurd (hn.trans hm.symm) h
    · rw [hn, hm]; norm_num
    · rw [hn, hm]; norm_num
    · exact absurd (hn.trans hm.symm) h
  funext σ
  simp only [cechD, map_sum, map_zsmul, Finset.smul_sum, Pi.zero_apply]
  simp only [hcomp]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun a _ => g a) ?_ ?_ ?_ ?_
  · intro a _
    obtain ⟨k, j⟩ := a
    dsimp only
    have htau : (σ ∘ k.succAbove) ∘ j.succAbove = (σ ∘ (g (k, j)).1.succAbove) ∘ (g (k, j)).2.succAbove :=
      funext fun i => congrArg σ (hid (k, j) i)
    have e1 := hVeq (cechInter 𝔘 σ) _ _
      ((cechInter_le 𝔘 σ k).trans (cechInter_le 𝔘 (σ ∘ k.succAbove) j))
      ((cechInter_le 𝔘 σ (g (k, j)).1).trans (cechInter_le 𝔘 (σ ∘ (g (k, j)).1.succAbove) (g (k, j)).2))
      htau
    rw [smul_smul, smul_smul, e1, ← add_smul]
    have hs := hsign ((k : ℕ) + (j : ℕ)) ((g (k, j)).1.val + (g (k, j)).2.val) (hpar (k, j)).symm
    rw [← pow_add, ← pow_add, hs, zero_smul]
  · intro a _ _
    exact hg1 a
  · intro a _
    exact Finset.mem_univ _
  · intro a _
    exact hg2 a
end N5
theorem lemma_cech_d_d : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p c) = 0
  := @N5.lemma_cech_d_d
namespace N7
theorem lemma_cech_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  intro X ι 𝔘 n F ω c hc
  have hle : ∀ {p : ℕ} (τ : Fin (p + 1) → ι), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := by
    intro p τ
    unfold cechInter
    refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact inf_le_right
    | succ k' => simp only [Fin.cons_succ]; exact le_trans inf_le_left (iInf_le (fun j => 𝔘 (τ j)) k')
  have hres : ∀ {A B D : Opens X} (hAB : A ≤ B) (hBD : B ≤ D) (x : F.1.obj (op D)),
      (F.1.map (homOfLE hAB).op).hom ((F.1.map (homOfLE hBD).op).hom x)
        = (F.1.map (homOfLE (hAB.trans hBD)).op).hom x := by
    intro A B D hAB hBD x
    have e : F.1.map (homOfLE hBD).op ≫ F.1.map (homOfLE hAB).op
        = F.1.map (homOfLE (hAB.trans hBD)).op := by
      rw [← Functor.map_comp]; rfl
    exact congrArg (fun φ => φ.hom x) e
  have hcongr : ∀ {V : Opens X} (g g' : Fin (n + 1 + 1) → ι), g = g' →
      ∀ (h : V ≤ cechInter 𝔘 g) (h' : V ≤ cechInter 𝔘 g'),
        (F.1.map (homOfLE h).op).hom (c g) = (F.1.map (homOfLE h').op).hom (c g') := by
    intro V g g' hg h h'
    subst hg
    rfl
  refine ⟨fun τ => (F.1.map (homOfLE (hle τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hsa0 : Fin.cons ω σ ∘ Fin.succAbove (0 : Fin (n + 1 + 1 + 1)) = σ := by
    funext i
    simp [Fin.succAbove_zero]
  have hsa : ∀ k : Fin (n + 1 + 1), Fin.cons ω σ ∘ Fin.succAbove k.succ
      = Fin.cons ω (σ ∘ Fin.succAbove k) := by
    intro k
    funext i
    induction i using Fin.cases with
    | zero => simp [Fin.succAbove, Fin.lt_def]
    | succ i' => simp [Fin.succ_succAbove_succ]
  have h0 : cechD F.1 𝔘 (n + 1) c (Fin.cons ω σ) = 0 := congrFun hc _
  simp only [cechD] at h0
  rw [Fin.sum_univ_succ] at h0
  have h1 := congrArg (F.1.map (homOfLE (hle σ)).op).hom h0
  rw [map_add, map_sum, map_zero] at h1
  simp only [Fin.val_succ, Fin.val_zero, pow_succ, pow_zero, one_smul, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, map_zsmul, map_neg, hres] at h1
  rw [add_neg_eq_zero] at h1
  simp only [cechD, cechMap, unitPushRestrict, unitRestrictPush, pushRestrict, restrictPush, hres]
  refine Eq.trans ?_ (Eq.trans h1.symm ?_)
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    exact (hres _ _ _).trans (hcongr _ _ (hsa k).symm _ _)
  · exact hcongr _ _ hsa0 _ _
end N7
theorem lemma_cech_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
  := @N7.lemma_cech_homotopy
namespace N1









theorem lemma_unit_kills : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) (ω : ι), Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
  intro X hX ι 𝔘 n κ F c hc ω
  obtain ⟨b, hb⟩ := lemma_cech_homotopy 𝔘 n F ω c hc
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [← hb]; exact lemma_cech_d_d _ 𝔘 n b
  have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
  have hcob := κ.map_coboundary (pushRestrict F (𝔘 ω)) b (lemma_cech_d_d _ 𝔘 n b)
  have heq : ∀ (x y : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hx : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) x = 0) (hy : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) y = 0), x = y → κ.map (pushRestrict F (𝔘 ω)) x hx = κ.map (pushRestrict F (𝔘 ω)) y hy := by
    rintro x y hx hy rfl; rfl
  have h3 := heq _ _ hc' (lemma_cech_d_d _ 𝔘 n b) hb.symm
  rw [← hnat, h3]
  exact hcob
end N1
theorem lemma_unit_kills : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) (ω : ι), Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0
  := @N1.lemma_unit_kills
namespace N2
theorem lemma_image_kills : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (hF : ∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero _) = 0) (y : Sheaf.H (Abelian.image f) (n + 1)), Abelian.Ext.comp y (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero _) = 0 := by
  intro X _ n h2 F G f hF y
  have hS : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage f)) (Abelian.factorThruImage f)
      (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  have hK := h2 (kernel (Abelian.factorThruImage f))
  obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS y (n₁ := n + 2) rfl
    (by haveI := hK; exact Subsingleton.elim _ _)
  rw [← hx2, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  exact hF x2
end N2
theorem lemma_image_kills : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (hF : ∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero _) = 0) (y : Sheaf.H (Abelian.image f) (n + 1)), Abelian.Ext.comp y (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero _) = 0
  := @N2.lemma_image_kills
namespace N3
theorem lemma_les_injective : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (hI : ∀ y : Sheaf.H (Abelian.image f) (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero _) = 0) (a b : Sheaf.H G (n + 1)) (hab : Abelian.Ext.comp a (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero _) = Abelian.Ext.comp b (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero _)), a = b := by
  intro X _ n F G f hI a b hab
  have hz : Abelian.image.ι f ≫ cokernel.π f = 0 := by
    apply (cancel_epi (Abelian.factorThruImage f)).1
    rw [comp_zero, ← Category.assoc, Abelian.image.fac, cokernel.condition]
  let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) :=
    ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) hz
  have hex : S.Exact :=
    (ShortComplex.exact_iff_exact_image_ι (ShortComplex.mk f (cokernel.π f) (cokernel.condition f))).1
      (ShortComplex.exact_cokernel f)
  have hSE : S.ShortExact :=
    ShortComplex.ShortExact.mk' hex (inferInstanceAs (Mono (Abelian.image.ι f)))
      (inferInstanceAs (Epi (cokernel.π f)))
  have hcomp : Abelian.Ext.comp (a - b) (Abelian.Ext.mk₀ S.g) (add_zero _) = 0 := by
    rw [sub_eq_add_neg, Abelian.Ext.add_comp, Abelian.Ext.neg_comp, hab]
    exact add_neg_cancel _
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hSE (x₂ := a - b) hcomp
  have h0 : a - b = 0 := by
    rw [← hy]
    exact hI y
  exact sub_eq_zero.1 h0
end N3
theorem lemma_les_injective : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (hI : ∀ y : Sheaf.H (Abelian.image f) (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero _) = 0) (a b : Sheaf.H G (n + 1)) (hab : Abelian.Ext.comp a (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero _) = Abelian.Ext.comp b (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero _)), a = b
  := @N3.lemma_les_injective
namespace N12
theorem cokernel_sheaf_presheafToSheaf : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (φ : F ⟶ G), Nonempty ((cokernel φ).1 ≅ ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel φ.hom)).1) := by
  intro X F G φ
  let adj := CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let L := CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  have key : L.map φ.hom ≫ adj.counit.app G = adj.counit.app F ≫ φ := adj.counit_naturality φ
  let eF : F ≅ L.obj F.1 := (asIso (adj.counit.app F)).symm
  let eG : G ≅ L.obj G.1 := (asIso (adj.counit.app G)).symm
  have hcomm : φ ≫ eG.hom = eF.hom ≫ L.map φ.hom := by
    show φ ≫ inv (adj.counit.app G) = inv (adj.counit.app F) ≫ L.map φ.hom
    rw [IsIso.comp_inv_eq, Category.assoc, key, IsIso.inv_hom_id_assoc]
  have e1 : cokernel φ ≅ cokernel (L.map φ.hom) := cokernel.mapIso φ (L.map φ.hom) eF eG hcomm
  have e2 : cokernel (L.map φ.hom) ≅ L.obj (cokernel φ.hom) := (PreservesCokernel.iso L φ.hom).symm
  exact ⟨(CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapIso (e1 ≪≫ e2)⟩
end N12
theorem cokernel_sheaf_presheafToSheaf : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (φ : F ⟶ G),
  Nonempty ((cokernel φ).1 ≅ ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel φ.hom)).1)
  := @N12.cokernel_sheaf_presheafToSheaf
namespace N11




theorem sheaf_cokernel_stalk_iso : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (φ : F ⟶ G) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel φ).1 x ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom)) := by
  intro X F G φ x
  obtain ⟨e⟩ := cokernel_sheaf_presheafToSheaf F G φ
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} (cokernel φ.hom)
  exact ⟨((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso e).trans
    ((asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (cokernel φ.hom)))).symm.trans
      (CategoryTheory.Limits.PreservesCokernel.iso (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) φ.hom))⟩
end N11
theorem sheaf_cokernel_stalk_iso : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (φ : F ⟶ G) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel φ).1 x ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom))
  := @N11.sheaf_cokernel_stalk_iso
namespace N8



theorem stalk_cokernel_isZero_of_epi : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (φ : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom) → IsZero (TopCat.Presheaf.stalk (cokernel φ).1 x) := by
  intro X F G φ x h
  obtain ⟨e⟩ := sheaf_cokernel_stalk_iso F G φ x
  haveI := h
  exact IsZero.of_iso (CategoryTheory.Limits.isZero_cokernel_of_epi _) e
end N8
theorem stalk_cokernel_isZero_of_epi : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (φ : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom) → IsZero (TopCat.Presheaf.stalk (cokernel φ).1 x)
  := @N8.stalk_cokernel_isZero_of_epi
namespace N9
theorem unit_stalk_epi_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (restrictPush F.1 U) t
  have hxVU : x ∈ V ⊓ U := by
    rw [← SetLike.mem_coe, Opens.coe_inf]
    exact ⟨m, hx⟩
  let s' : F.1.obj (op (V ⊓ U)) := s
  refine ⟨(TopCat.Presheaf.germ F.1 (V ⊓ U) x hxVU s'), ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact TopCat.Presheaf.germ_res_apply (restrictPush F.1 U) (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxVU s
end N9
theorem unit_stalk_epi_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N9.unit_stalk_epi_of_mem
namespace N10
theorem unit_stalk_epi_of_not_mem_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  let C : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hzero : ∀ (V : Opens X) (m : x ∈ V) (s : (restrictPush F.1 U).obj (op V)), TopCat.Presheaf.germ (restrictPush F.1 U) V x m s = 0 := by
    intro V m s
    have hxW : x ∈ V ⊓ C := by
      rw [← SetLike.mem_coe, Opens.coe_inf]
      exact ⟨m, hx⟩
    have hWU : (V ⊓ C) ⊓ U = ⊥ := by
      apply Opens.ext
      rw [Opens.coe_inf, Opens.coe_inf, Opens.coe_bot]
      ext y
      constructor
      · rintro ⟨⟨_, hyC⟩, hyU⟩
        exact absurd (subset_closure hyU) hyC
      · intro h
        exact (h : False).elim
    haveI : Subsingleton ((restrictPush F.1 U).obj (op (V ⊓ C))) :=
      AddCommGrpCat.subsingleton_of_isZero (IsTerminal.isZero (TopCat.Sheaf.isTerminalOfEqEmpty F hWU))
    rw [← TopCat.Presheaf.germ_res_apply (restrictPush F.1 U) (homOfLE (inf_le_left : V ⊓ C ≤ V)) x hxW s]
    rw [Subsingleton.elim (ConcreteCategory.hom ((restrictPush F.1 U).map (homOfLE (inf_le_left : V ⊓ C ≤ V)).op) s) 0]
    exact map_zero _
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (restrictPush F.1 U) t
  exact ⟨0, (map_zero _).trans (hzero V m s).symm⟩
end N10
theorem unit_stalk_epi_of_not_mem_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N10.unit_stalk_epi_of_not_mem_closure
namespace N4









theorem lemma_frontier : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h1 : ∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1)) := by
  intro X _ n h1 F U
  refine h1 (frontier (U : Set X)) isClosed_frontier ?_ (cokernel (unitPushRestrict F U)) ?_
  · rw [← frontier_compl]
    exact interior_frontier U.isOpen.isClosed_compl
  · intro x hx
    by_cases hU : x ∈ U
    · exact stalk_cokernel_isZero_of_epi F (pushRestrict F U) (unitPushRestrict F U) x
        (unit_stalk_epi_of_mem F U x hU)
    · have hcl : x ∉ closure (U : Set X) := by
        intro hc
        apply hx
        exact ⟨hc, by rw [U.isOpen.interior_eq]; exact hU⟩
      exact stalk_cokernel_isZero_of_epi F (pushRestrict F U) (unitPushRestrict F U) x
        (unit_stalk_epi_of_not_mem_closure F U x hcl)
end N4
theorem lemma_frontier : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h1 : ∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1))
  := @N4.lemma_frontier
namespace N0












theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X hX n h2 h1 ι 𝔘 hcov κ F hLeray ω
  have hF : ∀ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    exact lemma_unit_kills 𝔘 n κ F c hc ω
  have hI := lemma_image_kills n h2 (unitPushRestrict F (𝔘 ω)) hF
  haveI := lemma_frontier n h1 F (𝔘 ω)
  exact ⟨fun a b => lemma_les_injective n _ hI a b (Subsingleton.elim _ _)⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
