import Mathlib

/-! No-outline target, lead-agent comparison, run L07, with a lead agent (v8: 3 workers + lead); Haiku at medium effort, stop rule + true record: assembled final proof.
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
theorem cechD_cechMap : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  intro X ι F G f 𝔘 p c
  funext σ
  simp only [cechD, cechMap]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  exact (ConcreteCategory.congr_hom (f.naturality (homOfLE (cechInter_le 𝔘 σ k)).op) (c (σ ∘ k.succAbove))).symm
end N6
theorem cechD_cechMap : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p),
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c)
  := @N6.cechD_cechMap
namespace N10
theorem cechInter_cons : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (τ : Fin (n + 1) → ι), cechInter 𝔘 (Fin.cons ω τ : Fin (n + 2) → ι) = 𝔘 ω ⊓ cechInter 𝔘 τ := by
  intro X ι 𝔘 n ω τ
  apply le_antisymm
  · have h1 : cechInter 𝔘 (Fin.cons ω τ : Fin (n + 2) → ι) ≤ 𝔘 ((Fin.cons ω τ : Fin (n + 2) → ι) 0) :=
      iInf_le (fun k => 𝔘 ((Fin.cons ω τ : Fin (n + 2) → ι) k)) 0
    have h2 : 𝔘 ((Fin.cons ω τ : Fin (n + 2) → ι) 0) = 𝔘 ω := by rw [Fin.cons_zero]
    have h3 : cechInter 𝔘 (Fin.cons ω τ : Fin (n + 2) → ι) ≤ cechInter 𝔘 τ := by
      simpa using cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 2) → ι) 0
    exact le_inf (h1.trans h2.le) h3
  · unfold cechInter
    refine le_iInf fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero]
      exact inf_le_left
    · simp only [Fin.cons_succ]
      exact inf_le_right.trans (iInf_le (fun j => 𝔘 (τ j)) j)
end N10
theorem cechInter_cons : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (τ : Fin (n + 1) → ι),
    cechInter 𝔘 (Fin.cons ω τ : Fin (n + 2) → ι) = 𝔘 ω ⊓ cechInter 𝔘 τ
  := @N10.cechInter_cons
namespace N11
theorem cech_unit_sum : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) (hle : ∀ τ : Fin (n + 1) → ι, cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (n + 2) → ι)) (σ : Fin (n + 2) → ι),
    (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) =
      ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
        (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
          ((F.1.map (homOfLE (hle (σ ∘ k.succAbove))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove) : Fin (n + 2) → ι))) := by
  intro X ι F 𝔘 n ω c hc hle σ
  have comp : ∀ (A B C : Opens X) (hAB : A ≤ B) (hBC : B ≤ C) (x : F.1.obj (Opposite.op C)),
      (F.1.map (homOfLE hAB).op).hom ((F.1.map (homOfLE hBC).op).hom x)
        = (F.1.map (homOfLE (hAB.trans hBC)).op).hom x := by
    intro A B C hAB hBC x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have tup : ∀ (A : Opens X) (α β : Fin (n + 2) → ι) (h : α = β) (hα : A ≤ cechInter 𝔘 α)
      (hβ : A ≤ cechInter 𝔘 β), (F.1.map (homOfLE hα).op).hom (c α) = (F.1.map (homOfLE hβ).op).hom (c β) := by
    intro A α β h hα hβ
    subst h
    rfl
  have hT : ∀ x : Fin (n + 2), (Fin.cons ω σ : Fin (n + 3) → ι) ∘ x.succ.succAbove
      = (Fin.cons ω (σ ∘ x.succAbove) : Fin (n + 2) → ι) := by
    intro x
    funext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [Fin.succ_succAbove_zero]
    · simp [Fin.succ_succAbove_succ]
  have hβ : ∀ x : Fin (n + 2), cechInter 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) ≤
      cechInter 𝔘 (Fin.cons ω (σ ∘ x.succAbove) : Fin (n + 2) → ι) := fun x =>
    (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) x.succ).trans (le_of_eq (congrArg (cechInter 𝔘) (hT x)))
  have hterm : ∀ x : Fin (n + 2), (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) x.succ)).op).hom
      (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ x.succ.succAbove))
        = (F.1.map (homOfLE (hβ x)).op).hom (c (Fin.cons ω (σ ∘ x.succAbove) : Fin (n + 2) → ι)) := by
    intro x
    exact tup _ _ _ (hT x) _ _
  have h0 : (∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) k)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ k.succAbove))) = 0 := congrFun hc (Fin.cons ω σ : Fin (n + 3) → ι)
  rw [Fin.sum_univ_succ] at h0
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ] at h0
  simp only [hterm] at h0
  have hsuc0 : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext i
    simp
  have hleσ : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) := by
    rw [cechInter_cons 𝔘 (n + 1) ω σ]
    exact (inf_comm _ _).le
  have hB0 : cechInter 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) ≤ cechInter 𝔘 σ := by
    have h := cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0
    rw [hsuc0] at h
    exact h
  have hA : (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
      (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove))
        = (F.1.map (homOfLE hB0).op).hom (c σ) :=
    tup _ _ _ hsuc0 _ _
  have hRB : ∀ x : Fin (n + 2), (F.1.map (homOfLE hleσ).op).hom
      ((F.1.map (homOfLE (hβ x)).op).hom (c (Fin.cons ω (σ ∘ x.succAbove) : Fin (n + 2) → ι)))
        = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ x))).op).hom
          ((F.1.map (homOfLE (hle (σ ∘ x.succAbove))).op).hom (c (Fin.cons ω (σ ∘ x.succAbove) : Fin (n + 2) → ι))) := by
    intro x
    rw [comp _ _ _ hleσ (hβ x), comp _ _ _ (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ x)) (hle _)]
  have hL : (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ)
      = (F.1.map (homOfLE hleσ).op).hom ((F.1.map (homOfLE hB0).op).hom (c σ)) :=
    (comp _ _ _ hleσ hB0 (c σ)).symm
  rw [hA] at h0
  have hT0 := eq_neg_of_add_eq_zero_left h0
  rw [hL, hT0, map_neg, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_zsmul, hRB x, pow_succ, mul_neg_one, neg_smul, neg_neg]
end N11
theorem cech_unit_sum : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) (hle : ∀ τ : Fin (n + 1) → ι, cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (n + 2) → ι)) (σ : Fin (n + 2) → ι),
    (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) =
      ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
        (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
          ((F.1.map (homOfLE (hle (σ ∘ k.succAbove))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove) : Fin (n + 2) → ι)))
  := @N11.cech_unit_sum
namespace N7











theorem cechMap_unit_isCoboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι F 𝔘 n ω c hc
  have hle : ∀ τ : Fin (n + 1) → ι, cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (n + 2) → ι) := fun τ => by
    rw [cechInter_cons 𝔘 n ω τ]
    exact (inf_comm _ _).le
  refine ⟨fun τ => (F.1.map (homOfLE (hle τ)).op).hom (c (Fin.cons ω τ : Fin (n + 2) → ι)), ?_⟩
  funext σ
  exact cech_unit_sum F 𝔘 n ω c hc hle σ
end N7
theorem cechMap_unit_isCoboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1))
    (hc : cechD F.1 𝔘 (n + 1) c = 0),
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N7.cechMap_unit_isCoboundary
namespace N1












theorem eta_kills_leray : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hLeray : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ ι 𝔘 n κ F hLeray ω x
  obtain ⟨c, hc, rfl⟩ := hLeray x
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [cechD_cechMap, hc]
    funext σ
    exact map_zero _
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
  obtain ⟨b, hb⟩ := cechMap_unit_isCoboundary F 𝔘 n ω c hc
  have key : ∀ (e : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (h : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) e = 0),
      e = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) e h = 0 := by
    rintro e h rfl
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b h
  exact key _ hc' hb
end N1
theorem eta_kills_leray : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hLeray : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι) (x : Sheaf.H F (n + 1)),
    Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N1.eta_kills_leray
namespace N8
theorem sheaf_epi_topLocallySurjective : ∀ {X : TopCat.{u}} (G Q : TopCat.Sheaf AddCommGrpCat.{u} X) (p : G ⟶ Q), Epi p → TopCat.Presheaf.IsLocallySurjective p.hom := by
  intro X G Q p hp
  exact (TopCat.Sheaf.isLocallySurjective_iff_epi p).mpr hp
end N8
theorem sheaf_epi_topLocallySurjective : ∀ {X : TopCat.{u}} (G Q : TopCat.Sheaf AddCommGrpCat.{u} X) (p : G ⟶ Q), Epi p → TopCat.Presheaf.IsLocallySurjective p.hom
  := @N8.sheaf_epi_topLocallySurjective
namespace N3



/-- An epimorphism of sheaves is an epimorphism on every stalk. -/
theorem sheaf_epi_stalk_epi : ∀ {X : TopCat.{u}} (G Q : TopCat.Sheaf AddCommGrpCat.{u} X) (p : G ⟶ Q), Epi p → ∀ x : X, Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p.hom) := by
  intro X G Q p hp x
  exact ConcreteCategory.epi_of_surjective _ ((TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks p.hom).mp (sheaf_epi_topLocallySurjective G Q p hp) x)
end N3
theorem sheaf_epi_stalk_epi : ∀ {X : TopCat.{u}} (G Q : TopCat.Sheaf AddCommGrpCat.{u} X) (p : G ⟶ Q), Epi p → ∀ x : X, Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p.hom)
  := @N3.sheaf_epi_stalk_epi
namespace N4
theorem pushRestrict_stalk_zero_off_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure ((U : Opens X) : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  refine ⟨fun a b => ?_⟩
  have hz : ∀ t : ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x), t = 0 := by
    intro t
    obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
    let W : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    let W' : Opens X := V ⊓ W
    have hW' : x ∈ W' := ⟨m, hx⟩
    have hbot : W' ⊓ U = ⊥ := by
      apply le_bot_iff.mp
      intro y hy
      exact (hy.1.2 (subset_closure hy.2)).elim
    have hzero : IsZero ((pushRestrict F U).1.obj (Opposite.op W')) :=
      (TopCat.Sheaf.isTerminalOfEqEmpty F hbot).isZero
    have hsub : Subsingleton ↑((pushRestrict F U).1.obj (Opposite.op W')) :=
      AddCommGrpCat.isZero_iff_subsingleton.mp hzero
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W' ≤ V)) x hW' s]
    rw [Subsingleton.elim (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : W' ≤ V)).op) s) 0]
    exact map_zero _
  exact (hz a).trans (hz b).symm
end N4
theorem pushRestrict_stalk_zero_off_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure ((U : Opens X) : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N4.pushRestrict_stalk_zero_off_closure
namespace N12
theorem stalk_iso_of_app_iso_nbhd : ∀ {X : TopCat.{u}} (A B : TopCat.Presheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (U : Opens X) (x : X), x ∈ U → (∀ V : Opens X, x ∈ V → V ≤ U → IsIso (f.app (op V))) → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f) := by
  intro X A B f U x hxU hiso
  rw [ConcreteCategory.isIso_iff_bijective]
  have hbij : ∀ W : Opens X, x ∈ W → W ≤ U → Function.Bijective (ConcreteCategory.hom (f.app (op W))) :=
    fun W hW hWU => (ConcreteCategory.isIso_iff_bijective (f.app (op W))).1 (hiso W hW hWU)
  constructor
  · -- injective: compare two germs on a common open inside U
    intro t₁ t₂ h
    obtain ⟨V₁, hx₁, s₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq A t₁
    obtain ⟨V₂, hx₂, s₂, rfl⟩ := TopCat.Presheaf.exists_germ_eq A t₂
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply] at h
    obtain ⟨W, hxW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq B x hx₁ hx₂ _ _ h
    have hxY : x ∈ W ⊓ U := ⟨hxW, hxU⟩
    have hinj := (hbij (W ⊓ U) hxY inf_le_right).1
    have key : ConcreteCategory.hom (f.app (op (W ⊓ U))) (ConcreteCategory.hom (A.map (homOfLE (inf_le_left : W ⊓ U ≤ W) ≫ iU).op) s₁) = ConcreteCategory.hom (f.app (op (W ⊓ U))) (ConcreteCategory.hom (A.map (homOfLE (inf_le_left : W ⊓ U ≤ W) ≫ iV).op) s₂) := by
      have e1 := ConcreteCategory.congr_hom (f.naturality (homOfLE (inf_le_left : W ⊓ U ≤ W) ≫ iU).op) s₁
      have e2 := ConcreteCategory.congr_hom (f.naturality (homOfLE (inf_le_left : W ⊓ U ≤ W) ≫ iV).op) s₂
      simp only [ConcreteCategory.comp_apply, op_comp, Functor.map_comp] at e1 e2
      simp only [ConcreteCategory.comp_apply, op_comp, Functor.map_comp]
      rw [e1, e2, hW]
    have hA := hinj key
    rw [← TopCat.Presheaf.germ_res_apply A (homOfLE (inf_le_left : W ⊓ U ≤ W) ≫ iU) x hxY s₁,
      ← TopCat.Presheaf.germ_res_apply A (homOfLE (inf_le_left : W ⊓ U ≤ W) ≫ iV) x hxY s₂, hA]
  · -- surjective: lift a germ of B to a germ of A on an open inside U
    intro t
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq B t
    have hxY : x ∈ V ⊓ U := ⟨hxV, hxU⟩
    obtain ⟨a, ha⟩ := (hbij (V ⊓ U) hxY inf_le_right).2 (ConcreteCategory.hom (B.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) s)
    refine ⟨ConcreteCategory.hom (A.germ (V ⊓ U) x hxY) a, ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, ha]
    exact TopCat.Presheaf.germ_res_apply B (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxY s
end N12
theorem stalk_iso_of_app_iso_nbhd : ∀ {X : TopCat.{u}} (A B : TopCat.Presheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (U : Opens X) (x : X), x ∈ U → (∀ V : Opens X, x ∈ V → V ≤ U → IsIso (f.app (op V))) → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f)
  := @N12.stalk_iso_of_app_iso_nbhd
namespace N13
theorem unit_app_iso_of_le : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U V : Opens X), V ≤ U → IsIso ((unitPushRestrict F U).hom.app (op V)) := by
  intro X F U V hVU
  have hj : V ≤ V ⊓ U := le_inf le_rfl hVU
  show IsIso (F.1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op)
  refine ⟨⟨F.1.map (homOfLE hj).op, ?_, ?_⟩⟩
  · rw [← Functor.map_comp, Subsingleton.elim ((homOfLE (inf_le_left : V ⊓ U ≤ V)).op ≫ (homOfLE hj).op) (𝟙 _)]
    exact F.1.map_id _
  · rw [← Functor.map_comp, Subsingleton.elim ((homOfLE hj).op ≫ (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) (𝟙 _)]
    exact F.1.map_id _
end N13
theorem unit_app_iso_of_le : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U V : Opens X), V ≤ U → IsIso ((unitPushRestrict F U).hom.app (op V))
  := @N13.unit_app_iso_of_le
namespace N9






theorem unit_stalk_iso_on_U : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∈ U), IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  exact stalk_iso_of_app_iso_nbhd _ _ (unitPushRestrict F U).hom U x hx (fun V _ hVU => unit_app_iso_of_le F U V hVU)
end N9
theorem unit_stalk_iso_on_U : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∈ U), IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N9.unit_stalk_iso_on_U
namespace N5



theorem cokernel_image_stalk_zero_on_U : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x) := by
  intro X F U x hx
  have hηiso : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) :=
    unit_stalk_iso_on_U F U x hx
  have hfac : Abelian.factorThruImage (unitPushRestrict F U) ≫ Abelian.image.ι (unitPushRestrict F U) = unitPushRestrict F U := Abelian.image.fac _
  have h0 : (Abelian.factorThruImage (unitPushRestrict F U)).hom ≫ (Abelian.image.ι (unitPushRestrict F U)).hom = (unitPushRestrict F U).hom := congrArg (fun f => f.hom) hfac
  have h1 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom := by
    rw [← Functor.map_comp, h0]
  have hE : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom) := by
    rw [h1]
    infer_instance
  have hιepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom) :=
    epi_of_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom) ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom)
  have hzm : (Abelian.image.ι (unitPushRestrict F U)).hom ≫ (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0 :=
    congrArg (fun f => f.hom) (cokernel.condition (Abelian.image.ι (unitPushRestrict F U)))
  have hzero : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0 := by
    rw [← Functor.map_comp, hzm]
    exact Functor.map_zero _ _ _
  have hq0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0 :=
    (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom)).1 (by rw [hzero, comp_zero])
  have hqepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom) :=
    sheaf_epi_stalk_epi _ _ _ inferInstance x
  change IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel (Abelian.image.ι (unitPushRestrict F U))).1)
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom)).1
  rw [Category.comp_id, comp_zero]
  exact hq0
end N5
theorem cokernel_image_stalk_zero_on_U : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x)
  := @N5.cokernel_image_stalk_zero_on_U
namespace N2









/-- The factorization `F ↠ I ↣ j_*(F|_U) ↠ Q` and `K ↣ F ↠ I` of the unit, with `Q` having zero stalks off the frontier of `U`. -/
theorem unit_factor_frontier : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∃ (I K Q : TopCat.Sheaf AddCommGrpCat.{u} X) (e : F ⟶ I) (a : I ⟶ pushRestrict F U) (b : pushRestrict F U ⟶ Q) (k : K ⟶ F) (h₁ : a ≫ b = 0) (h₂ : k ≫ e = 0), e ≫ a = unitPushRestrict F U ∧ (ShortComplex.mk a b h₁).ShortExact ∧ (ShortComplex.mk k e h₂).ShortExact ∧ ∀ x, x ∉ frontier ((U : Opens X) : Set X) → IsZero (TopCat.Presheaf.stalk Q.1 x) := by
  intro X F U
  refine ⟨Abelian.image (unitPushRestrict F U), kernel (Abelian.factorThruImage (unitPushRestrict F U)), cokernel (Abelian.image.ι (unitPushRestrict F U)), Abelian.factorThruImage (unitPushRestrict F U), Abelian.image.ι (unitPushRestrict F U), cokernel.π (Abelian.image.ι (unitPushRestrict F U)), kernel.ι (Abelian.factorThruImage (unitPushRestrict F U)), cokernel.condition _, kernel.condition _, Abelian.image.fac _, ?_, ?_, ?_⟩
  · exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  · exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  · intro x hx
    by_cases hxU : x ∈ U
    · exact cokernel_image_stalk_zero_on_U F U x hxU
    · have hcl : x ∉ closure ((U : Opens X) : Set X) := fun hc => hx ⟨hc, by rw [U.isOpen.interior_eq]; exact hxU⟩
      have hp := sheaf_epi_stalk_epi _ _ (cokernel.π (Abelian.image.ι (unitPushRestrict F U))) inferInstance x
      have hp' : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom) := hp
      exact @IsZero.of_epi _ _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom) hp' (pushRestrict_stalk_zero_off_closure F U x hcl)
end N2
theorem unit_factor_frontier : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∃ (I K Q : TopCat.Sheaf AddCommGrpCat.{u} X) (e : F ⟶ I) (a : I ⟶ pushRestrict F U) (b : pushRestrict F U ⟶ Q) (k : K ⟶ F) (h₁ : a ≫ b = 0) (h₂ : k ≫ e = 0),
      e ≫ a = unitPushRestrict F U ∧ (ShortComplex.mk a b h₁).ShortExact ∧ (ShortComplex.mk k e h₂).ShortExact ∧
      ∀ x, x ∉ frontier ((U : Opens X) : Set X) → IsZero (TopCat.Presheaf.stalk Q.1 x)
  := @N2.unit_factor_frontier
namespace N0










/-- Assembly: a class of `H^{n+1}(j_*(F|_U))` maps to zero in `H^{n+1}(Q)` (hyp 2 applies to `Z = frontier U`, which is closed with empty interior), so it lifts to `H^{n+1}(I)`, which lifts to `H^{n+1}(F)` (since `H^{n+2}(K) = 0` by hyp 1), and then the lift pushes to zero along `η`. -/
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hyp1 hyp2 ι 𝔘 hcov κ F hLeray ω
  obtain ⟨I, K, Q, e, a, b, k, h₁, h₂, he, hSI, hSK, hstalk⟩ := unit_factor_frontier F (𝔘 ω)
  have hint : interior (frontier ((𝔘 ω : Opens X) : Set X)) = ∅ := by
    rw [← frontier_compl]
    exact interior_frontier (isClosed_compl_iff.mpr (𝔘 ω).isOpen)
  have hQ : Subsingleton (Sheaf.H Q (n + 1)) :=
    hyp2 (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier hint Q hstalk
  have hK : Subsingleton (Sheaf.H K (n + 1 + 1)) := hyp1 K
  have key : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    have h0 : x.comp (Abelian.Ext.mk₀ b) (add_zero (n + 1)) = 0 := Subsingleton.elim _ _
    obtain ⟨x1, hx1⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hSI x h0
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSK x1 rfl (Subsingleton.elim _ _)
    rw [← hx1, ← hy, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, he]
    exact eta_kills_leray 𝔘 n κ F hLeray ω y
  exact ⟨fun x y => (key x).trans (key y).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
