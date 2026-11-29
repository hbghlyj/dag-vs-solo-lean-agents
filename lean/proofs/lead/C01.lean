import Mathlib

/-! No-outline target, lead-agent comparison, run C01, without a lead (v7.4.1: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof.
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

namespace N4
theorem cechD_cechD_zero : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p c) = 0 := by
  intro X ι F 𝔘 p c
  have hcomp : ∀ {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)),
      (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
        = (F.map (homOfLE (le_trans h1 h2)).op).hom x :=
    fun h1 h2 x => congrArg (fun φ => φ.hom x) (F.map_comp (homOfLE h2).op (homOfLE h1).op).symm
  have hle : ∀ (τ : Fin (p + 3) → ι) (g : Fin (p + 1) → Fin (p + 3)),
      cechInter 𝔘 τ ≤ cechInter 𝔘 (τ ∘ g) :=
    fun τ g => le_iInf fun i => iInf_le (fun l => 𝔘 (τ l)) (g i)
  have hcongr : ∀ (τ : Fin (p + 3) → ι) (g g' : Fin (p + 1) → Fin (p + 3)), g = g' →
      (F.map (homOfLE (hle τ g)).op).hom (c (τ ∘ g))
        = (F.map (homOfLE (hle τ g')).op).hom (c (τ ∘ g')) := by
    intro τ g g' h
    subst h
    rfl
  have hsuc : ∀ {m : ℕ} (q : Fin (m + 1)) (i : Fin m),
      (q.succAbove i).val = if i.val < q.val then i.val else i.val + 1 := by
    intro m q i
    rw [Fin.succAbove]
    split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega
  have key : ∀ n m : ℕ, (m = n + 1 ∨ n = m + 1) → (-1 : ℤ) ^ n + (-1 : ℤ) ^ m = 0 := by
    intro n m h
    rcases h with rfl | rfl <;> rw [pow_succ] <;> ring
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ : ∃ G : Fin (p + 3) × Fin (p + 2) → Fin (p + 3) × Fin (p + 2),
      (∀ x, G (G x) = x) ∧ (∀ x, G x ≠ x) ∧
      (∀ x, (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) + (-1 : ℤ) ^ (((G x).1 : ℕ) + ((G x).2 : ℕ)) = 0) ∧
      (∀ x, (G x).1.succAbove ∘ (G x).2.succAbove = x.1.succAbove ∘ x.2.succAbove) := by
    refine ⟨fun x => (⟨if x.2.val < x.1.val then x.2.val else x.2.val + 1,
        by have := x.1.isLt; have := x.2.isLt; split_ifs <;> omega⟩,
      ⟨if x.2.val < x.1.val then x.1.val - 1 else x.1.val,
        by have := x.1.isLt; have := x.2.isLt; split_ifs <;> omega⟩), ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_mk]
      split_ifs <;> omega
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ h
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_mk] at h
      split_ifs at h <;> omega
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      simp only [Fin.val_mk]
      split_ifs <;> apply key <;> omega
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      funext i
      apply Fin.ext
      simp only [Function.comp, hsuc, Fin.val_mk]
      split_ifs <;> omega
  refine funext fun τ => ?_
  show ∑ j : Fin (p + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      (F.map (homOfLE (cechInter_le 𝔘 τ j)).op).hom (cechD F 𝔘 p c (τ ∘ j.succAbove)) = 0
  have expand : ∀ j : Fin (p + 3),
      (F.map (homOfLE (cechInter_le 𝔘 τ j)).op).hom (cechD F 𝔘 p c (τ ∘ j.succAbove))
      = ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
        (F.map (homOfLE (cechInter_le 𝔘 τ j)).op).hom
          ((F.map (homOfLE (cechInter_le 𝔘 (τ ∘ j.succAbove) k)).op).hom (c (τ ∘ j.succAbove ∘ k.succAbove))) := by
    intro j
    simp only [cechD, map_sum, map_zsmul]
    rfl
  have hterm : ∀ (j : Fin (p + 3)) (k : Fin (p + 2)),
      ((-1 : ℤ) ^ (j : ℕ)) • (((-1 : ℤ) ^ (k : ℕ)) •
        (F.map (homOfLE (cechInter_le 𝔘 τ j)).op).hom
          ((F.map (homOfLE (cechInter_le 𝔘 (τ ∘ j.succAbove) k)).op).hom (c (τ ∘ j.succAbove ∘ k.succAbove))))
      = ((-1 : ℤ) ^ ((j : ℕ) + (k : ℕ))) •
        (F.map (homOfLE (hle τ (j.succAbove ∘ k.succAbove))).op).hom (c (τ ∘ (j.succAbove ∘ k.succAbove))) := by
    intro j k
    rw [smul_smul, hcomp, pow_add]
  simp only [expand, Finset.smul_sum]
  simp only [hterm]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun x _ => G x) ?_ ?_ ?_ ?_
  · intro x _
    (try dsimp only)
    rw [hcongr τ _ _ (hG4 x), ← add_smul, hG3 x, zero_smul]
  · intro x _ _
    exact hG2 x
  · intro x _
    exact Finset.mem_univ _
  · intro x _
    exact hG1 x
end N4
theorem cechD_cechD_zero : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p c) = 0
  := @N4.cechD_cechD_zero
namespace N5
theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b := by
  intro X ι F 𝔘 ω p c hc
  have keyEq : ∀ {q : ℕ} (σ : Fin (q + 1) → ι),
      cechInter 𝔘 (Fin.cons ω σ : Fin (q + 2) → ι) = cechInter 𝔘 σ ⊓ 𝔘 ω := by
    intro q σ
    refine le_antisymm ?_ ?_
    · refine le_inf ?_ ?_
      · simpa using cechInter_le 𝔘 (Fin.cons ω σ : Fin (q + 2) → ι) 0
      · exact iInf_le _ 0
    · refine le_iInf fun k => ?_
      induction k using Fin.cases with
      | zero => exact inf_le_right
      | succ i => exact inf_le_left.trans (iInf_le (fun j => 𝔘 (σ j)) i)
  have res_comp : ∀ {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.1.obj (op C)),
      (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x)
        = (F.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    exact (congrArg (fun q => AddCommGrpCat.Hom.hom q x)
      (F.1.map_comp (homOfLE h2).op (homOfLE h1).op)).symm
  have hcomp : ∀ (σ : Fin (p + 2) → ι) (k : Fin (p + 2)),
      (Fin.cons ω σ : Fin (p + 3) → ι) ∘ (Fin.succ k).succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
    intro σ k
    funext i
    induction i using Fin.cases with
    | zero => simp [Fin.succ_succAbove_zero]
    | succ i => simp [Fin.succ_succAbove_succ]
  have transp : ∀ {x y : Fin (p + 2) → ι} (h : x = y) (V : Opens X)
      (ht : V ≤ cechInter 𝔘 x) (ht' : V ≤ cechInter 𝔘 y),
      (F.1.map (homOfLE ht).op).hom (c x) = (F.1.map (homOfLE ht').op).hom (c y) := by
    intro x y h V ht ht'
    subst h
    rfl
  refine ⟨fun τ => (F.1.map (homOfLE (le_of_eq (keyEq τ).symm)).op).hom
    (c (Fin.cons ω τ : Fin (p + 2) → ι)), ?_⟩
  funext σ
  have hσ : cechD F.1 𝔘 (p + 1) c (Fin.cons ω σ : Fin (p + 3) → ι) = 0 := congrFun hc _
  simp only [cechD] at hσ
  rw [Fin.sum_univ_succ] at hσ
  have h0 : (Fin.cons ω σ : Fin (p + 3) → ι) ∘ (0 : Fin (p + 3)).succAbove = σ := by
    funext i
    simp
  have h2 := congrArg (⇑(AddCommGrpCat.Hom.hom
    (F.1.map (homOfLE (le_of_eq (keyEq σ).symm)).op))) hσ
  simp only [Pi.zero_apply, map_add, map_sum, map_zsmul, map_zero, res_comp, Fin.val_zero,
    pow_zero, one_smul] at h2
  simp only [cechD, cechMap, unitPushRestrict, unitRestrictPush, pushRestrict, restrictPush,
    res_comp]
  refine (transp h0.symm _ inf_le_left
    (le_trans inf_le_left (le_of_eq (congrArg (cechInter 𝔘) h0.symm)))).trans ?_
  refine (eq_neg_of_add_eq_zero_left h2).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_neg]
  congr 1
  exact (transp (hcomp σ k) _ _ _).trans (res_comp _ _ _).symm
end N5
theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b
  := @N5.cech_unit_coboundary
namespace N1






theorem leray_unit_kills : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hF : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
  intro X _ n ι 𝔘 κ F hF ω x
  obtain ⟨c, hc, rfl⟩ := hF x
  obtain ⟨b, hb⟩ := cech_unit_coboundary F 𝔘 ω n c hc
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [hb]
    exact cechD_cechD_zero _ 𝔘 n b
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
  revert hc'
  rw [hb]
  intro h
  exact κ.map_coboundary _ b h
end N1
theorem leray_unit_kills : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hF : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0
  := @N1.leray_unit_kills
namespace N2
theorem ext_unit_surjective : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → Subsingleton (Sheaf.H (cokernel f) (n + 1)) → ∀ (y : Sheaf.H B (n + 1)), ∃ x : Sheaf.H A (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero _) = y := by
  intro X _ n A B f hK hC y
  have hS1 := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (Abelian.factorThruImage f)) inferInstance inferInstance
  have hS2 := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 y
    (Subsingleton.elim (α := Sheaf.H (cokernel f) (n + 1)) _ _)
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 x₁ (by omega)
    (Subsingleton.elim (α := Sheaf.H (kernel (Abelian.factorThruImage f)) (n + 2)) _ _)
  refine ⟨x₂, ?_⟩
  have key : Abelian.Ext.mk₀ f = (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) rfl := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  rw [key, ← Abelian.Ext.comp_assoc, hx₂]
  all_goals first | exact hx₁ | rfl | simp
end N2
theorem ext_unit_surjective : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → Subsingleton (Sheaf.H (cokernel f) (n + 1)) → ∀ (y : Sheaf.H B (n + 1)), ∃ x : Sheaf.H A (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero _) = y
  := @N2.ext_unit_surjective
namespace N12
theorem sheaf_cokernel_val : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), Nonempty ((cokernel f).1 ≅ ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel f.hom)).1) := by
  intro X _ A B f
  let S := CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let C₀ := colimit.cocone (parallelPair f.hom 0)
  have hd : IsColimit (S.mapCocone C₀) := isColimitOfPreserves S (colimit.isColimit _)
  have natL : f ≫ (CategoryTheory.sheafificationIso B).hom = (CategoryTheory.sheafificationIso A).hom ≫ S.map f.hom := by
    have key := toSheafify_naturality (Opens.grothendieckTopology X) f.hom
    ext U x
    exact congrArg (fun φ => AddCommGrpCat.Hom.hom (φ.app U) x) key
  have natR : (0 : A ⟶ B) ≫ (CategoryTheory.sheafificationIso B).hom = (CategoryTheory.sheafificationIso A).hom ≫ S.map (0 : A.obj ⟶ B.obj) := by
    rw [zero_comp, Functor.map_zero, comp_zero]
  let α : parallelPair f 0 ≅ parallelPair f.hom 0 ⋙ S :=
    NatIso.ofComponents (fun j => match j with
      | WalkingParallelPair.zero => CategoryTheory.sheafificationIso A
      | WalkingParallelPair.one => CategoryTheory.sheafificationIso B)
      (by
        intro i j g
        change WalkingParallelPairHom i j at g
        cases g <;> simp [natL, natR])
  have hd' : IsColimit ((Cocone.precompose α.hom).obj (S.mapCocone C₀)) :=
    (IsColimit.precomposeHomEquiv α _).symm hd
  let e := IsColimit.coconePointUniqueUpToIso (colimit.isColimit (parallelPair f 0)) hd'
  exact ⟨(CategoryTheory.sheafToPresheaf _ _).mapIso e⟩
end N12
theorem sheaf_cokernel_val : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), Nonempty ((cokernel f).1 ≅ ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel f.hom)).1)
  := @N12.sheaf_cokernel_val
namespace N13
theorem stalk_sheafify_iso : ∀ {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X), Nonempty ((TopCat.Presheaf.stalk ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj P).1 x) ≅ TopCat.Presheaf.stalk P x) := by
  intro X P x
  have h : CategoryTheory.IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
  exact ⟨(CategoryTheory.asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P))).symm⟩
end N13
theorem stalk_sheafify_iso : ∀ {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X), Nonempty ((TopCat.Presheaf.stalk ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj P).1 x) ≅ TopCat.Presheaf.stalk P x)
  := @N13.stalk_sheafify_iso
namespace N10






theorem stalk_sheaf_cokernel_presheaf : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel f).1 x ≅ TopCat.Presheaf.stalk (cokernel f.hom) x) := by
  intro X _ A B f x
  obtain ⟨e1⟩ := sheaf_cokernel_val f
  obtain ⟨e2⟩ := stalk_sheafify_iso (cokernel f.hom) x
  exact ⟨(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso e1 ≪≫ e2⟩
end N10
theorem stalk_sheaf_cokernel_presheaf : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel f).1 x ≅ TopCat.Presheaf.stalk (cokernel f.hom) x)
  := @N10.stalk_sheaf_cokernel_presheaf
namespace N11
open CategoryTheory Limits TopologicalSpace Opposite
theorem stalk_cokernel_presheaf : ∀ {X : TopCat.{u}} {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (g : P ⟶ Q) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel g) x ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g)) := by
  intro X P Q g x
  exact ⟨(asIso (cokernelComparison g (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x))).symm⟩
end N11
theorem stalk_cokernel_presheaf : ∀ {X : TopCat.{u}} {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (g : P ⟶ Q) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel g) x ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g))
  := @N11.stalk_cokernel_presheaf
namespace N9






theorem stalk_cokernel_iso : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel f).1 x ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)) := by
  intro X _ A B f x
  obtain ⟨e1⟩ := stalk_sheaf_cokernel_presheaf f x
  obtain ⟨e2⟩ := stalk_cokernel_presheaf f.hom x
  exact ⟨e1 ≪≫ e2⟩
end N9
theorem stalk_cokernel_iso : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel f).1 x ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom))
  := @N9.stalk_cokernel_iso
namespace N6



theorem stalk_cokernel_isZero_of_epi : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) := by
  intro X _ A B f x hep
  obtain ⟨e⟩ := stalk_cokernel_iso f x
  have := hep
  exact IsZero.of_iso (isZero_cokernel_of_epi _) e
end N6
theorem stalk_cokernel_isZero_of_epi : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x)
  := @N6.stalk_cokernel_isZero_of_epi
namespace N8
theorem stalk_unit_epi_of_not_frontier : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ (closure (U : Set X)) \ (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  by_cases hxU : x ∈ U
  · rw [AddCommGrpCat.epi_iff_surjective]
    intro t
    obtain ⟨V, m, s, hs⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 t
    have hW : x ∈ V ⊓ U := by
      rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_inf]
      exact ⟨m, hxU⟩
    refine ⟨(ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hW)) s, ?_⟩
    have e1 := TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hW (unitPushRestrict F U).hom s
    have e2 := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1
      (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW s
    rw [← hs]
    exact e1.trans e2
  · have hxc : x ∉ closure (U : Set X) := fun h => hx ⟨h, hxU⟩
    obtain ⟨W, hW⟩ : ∃ W : Opens X, (W : Set X) = (closure (U : Set X))ᶜ :=
      ⟨⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩, rfl⟩
    have hxW : x ∈ W := by
      rw [← SetLike.mem_coe, hW]
      exact hxc
    have hNU : ∀ V : Opens X, (V ⊓ W) ⊓ U = ⊥ := by
      intro V
      apply TopologicalSpace.Opens.ext
      rw [TopologicalSpace.Opens.coe_bot]
      have h : ∀ y, y ∉ (((V ⊓ W) ⊓ U : Opens X) : Set X) := by
        intro y hy
        rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_inf] at hy
        have hyW : y ∈ (W : Set X) := hy.1.2
        rw [hW] at hyW
        exact hyW (subset_closure hy.2)
      first
        | exact Set.eq_empty_iff_forall_notMem.mpr h
        | exact Set.eq_empty_iff_forall_not_mem.mpr h
    have hsub : ∀ a : ↑((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1), a = 0 := by
      intro a
      obtain ⟨V, m, s, hs⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 a
      have hN : x ∈ V ⊓ W := by
        rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_inf]
        exact ⟨m, hxW⟩
      have hsubN : Subsingleton ↑(F.1.obj (op ((V ⊓ W) ⊓ U))) := by
        rw [hNU V]
        exact AddCommGrpCat.subsingleton_of_isZero
          (TopCat.Sheaf.isTerminalOfEqEmpty (U := (⊥ : Opens X)) F rfl).isZero
      have hz0 : (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) s)
        = (0 : ↑((pushRestrict F U).1.obj (op (V ⊓ W)))) :=
      @Subsingleton.elim _ hsubN _ _
      have key := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1
        (homOfLE (inf_le_left : V ⊓ W ≤ V)) x hN s
      rw [← hs, ← key, hz0]
      exact map_zero _
    have hsub2 : Subsingleton ↑((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1) :=
      ⟨fun a b => (hsub a).trans (hsub b).symm⟩
    exact ⟨fun g h _ => (AddCommGrpCat.isZero_of_subsingleton
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1)).eq_of_src g h⟩
end N8
theorem stalk_unit_epi_of_not_frontier : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ (closure (U : Set X)) \ (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N8.stalk_unit_epi_of_not_frontier
namespace N3









theorem cokernel_unit_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1)) := by
  intro X _ n hZ F U
  have hint : interior ((closure (U : Set X)) \ (U : Set X)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hyc : y ∈ closure (U : Set X) := (interior_subset hy).1
    obtain ⟨p, hpS, hpU⟩ := mem_closure_iff.1 hyc (interior ((closure (U : Set X)) \ (U : Set X))) isOpen_interior hy
    exact (interior_subset hpS).2 hpU
  refine hZ ((closure (U : Set X)) \ (U : Set X)) (isClosed_closure.sdiff U.isOpen) hint (cokernel (unitPushRestrict F U)) ?_
  intro x hx
  exact stalk_cokernel_isZero_of_epi (unitPushRestrict F U) x (stalk_unit_epi_of_not_frontier F U x hx)
end N3
theorem cokernel_unit_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1))
  := @N3.cokernel_unit_subsingleton
namespace N0









theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hA hB ι 𝔘 _ κ F hF ω
  refine ⟨fun y1 y2 => ?_⟩
  obtain ⟨x1, e1⟩ := ext_unit_surjective n (unitPushRestrict F (𝔘 ω)) hA
    (cokernel_unit_subsingleton n hB F (𝔘 ω)) y1
  obtain ⟨x2, e2⟩ := ext_unit_surjective n (unitPushRestrict F (𝔘 ω)) hA
    (cokernel_unit_subsingleton n hB F (𝔘 ω)) y2
  rw [← e1, ← e2, leray_unit_kills n 𝔘 κ F hF ω x1, leray_unit_kills n 𝔘 κ F hF ω x2]
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
