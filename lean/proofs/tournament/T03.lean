import Mathlib

/-! No-outline target, team run T03 (platform stage, v7.3, xhigh, three search engines, true-record framing): assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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
/-- Presheaf morphisms commute with the Čech differential. -/
theorem cechMap_cechD_T03z {X : TopCat.{u}} {ι : Type*} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p) :
    cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) = cechD G 𝔘 p (cechMap f 𝔘 p c) := by
  funext σ
  simp only [cechMap, cechD]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  have h := congrArg (fun g => g.hom) (f.naturality (homOfLE (cechInter_le 𝔘 σ k)).op)
  exact DFunLike.congr_fun h (c (σ ∘ k.succAbove))

theorem cocycle_unit_ax : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
  intro X ι n 𝔘 F ω c hc
  rw [← cechMap_cechD_T03z, hc]
  funext σ
  exact map_zero _
end N1
theorem cocycle_unit_ax : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0
  := @N1.cocycle_unit_ax
namespace N2
theorem unit_cob_ax : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι n 𝔘 F ω c hc
  have hge : ∀ (p : ℕ) (τ : Fin (p + 1) → ι), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := by
    intro p τ
    refine le_iInf fun k => ?_
    cases k using Fin.cases with
    | zero => exact inf_le_right
    | succ i => exact inf_le_left.trans (iInf_le _ i)
  have comp_map : ∀ {A B C : Opens X} (h₁ : A ≤ B) (h₂ : B ≤ C) (x : F.1.obj (op C)),
      (F.1.map (homOfLE h₁).op).hom ((F.1.map (homOfLE h₂).op).hom x) =
        (F.1.map (homOfLE (h₁.trans h₂)).op).hom x := by
    intro A B C h₁ h₂ x
    rw [← ConcreteCategory.comp_apply, ← F.1.map_comp]
    rfl
  have hcons : ∀ (σ : Fin (n + 2) → ι) (i : Fin (n + 2)),
      (Fin.cons ω σ ∘ (Fin.succ i).succAbove) = Fin.cons ω (σ ∘ i.succAbove) := by
    intro σ i
    funext j
    cases j using Fin.cases with
    | zero => simp [Fin.succAbove_of_castSucc_lt]
    | succ j => simp [Fin.succ_succAbove_succ]
  have hhead : ∀ (σ : Fin (n + 2) → ι), (Fin.cons ω σ ∘ (0 : Fin (n + 3)).succAbove) = σ := by
    intro σ
    funext j
    simp
  have hR : ∀ {V W Z : Opens X} (h₁ : V ≤ W) (h₂ : W ≤ Z) (x : F.1.obj (op Z)),
      (F.1.map (homOfLE h₁).op).hom ((F.1.map (homOfLE h₂).op).hom x) =
        (F.1.map (homOfLE (h₁.trans h₂)).op).hom x := by
    intro V W Z h₁ h₂ x
    rw [← ConcreteCategory.comp_apply, ← F.1.map_comp]
    rfl
  have transp : ∀ (τ τ' : Fin (n + 2) → ι) (h : τ = τ') (K : Opens X)
      (h1 : K ≤ cechInter 𝔘 τ) (h2 : K ≤ cechInter 𝔘 τ'),
      (F.1.map (homOfLE h1).op).hom (c τ) = (F.1.map (homOfLE h2).op).hom (c τ') := by
    intro τ τ' h K h1 h2
    subst h
    rfl
  refine ⟨fun τ => (F.1.map (homOfLE (hge n τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hcons' : ∀ (σ : Fin (n + 2) → ι) (k : Fin (n + 2)),
      Fin.cons ω σ ∘ k.succ.succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
    intro σ k
    funext j
    cases j using Fin.cases with
    | zero => simp [Fin.succAbove_of_castSucc_lt]
    | succ j => simp [Fin.succ_succAbove_succ]
  have hsucc : Fin.cons ω σ ∘ (Fin.succ : Fin (n + 2) → Fin (n + 3)) = σ := rfl
  have hcσ := congrFun hc (Fin.cons ω σ)
  simp only [cechD] at hcσ
  rw [Fin.sum_univ_succ] at hcσ
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_smul] at hcσ
  have hH := congrArg (F.1.map (homOfLE (hge (n + 1) σ)).op).hom hcσ
  simp only [map_add, map_sum] at hH
  have hH' := hH.trans (map_zero _)
  have hK0 : cechInter 𝔘 (Fin.cons ω σ) ≤ cechInter 𝔘 σ := by
    have h := cechInter_le 𝔘 (Fin.cons ω σ) 0
    rw [hhead σ] at h
    exact h
  have e0 := transp (Fin.cons ω σ ∘ (0 : Fin (n + 3)).succAbove) σ (hhead σ)
    (cechInter 𝔘 (Fin.cons ω σ)) (cechInter_le 𝔘 (Fin.cons ω σ) 0) hK0
  have E0 : (F.1.map (homOfLE (hge (n + 1) σ)).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
        (c (Fin.cons ω σ ∘ (0 : Fin (n + 3)).succAbove))) =
      (F.1.map (homOfLE (inf_le_left : Full.cechInter 𝔘 σ ⊓ 𝔘 ω ≤ Full.cechInter 𝔘 σ)).op).hom (c σ) :=
    (congrArg (fun y => (F.1.map (homOfLE (hge (n + 1) σ)).op).hom y) e0).trans (hR _ _ _)
  show (F.1.map (homOfLE (inf_le_left : Full.cechInter 𝔘 σ ⊓ 𝔘 ω ≤ Full.cechInter 𝔘 σ)).op).hom (c σ) = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom ((F.1.map (homOfLE (hge n (σ ∘ k.succAbove))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))))
  have hterm : ∀ k : Fin (n + 2), (F.1.map (homOfLE (hge (n + 1) σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k.succ)).op).hom (c (Fin.cons ω σ ∘ k.succ.succAbove))) = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom ((F.1.map (homOfLE (hge n (σ ∘ k.succAbove))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove)))) := by
    intro k
    have e1 := transp (Fin.cons ω σ ∘ k.succ.succAbove) (Fin.cons ω (σ ∘ k.succAbove)) (hcons' σ k)
      (cechInter 𝔘 (Fin.cons ω σ)) (cechInter_le 𝔘 (Fin.cons ω σ) k.succ)
      (by rw [← hcons' σ k]; exact cechInter_le 𝔘 _ _)
    rw [e1]
    exact (hR _ _ _).trans (hR _ _ _).symm
  rw [← E0]
  refine (eq_neg_of_add_eq_zero_left hH').trans ?_
  simp only [map_neg, map_zsmul, hterm, pow_succ, mul_neg, mul_one, neg_smul, smul_neg, Finset.sum_neg_distrib, neg_neg]
end N2
theorem unit_cob_ax : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N2.unit_cob_ax
namespace N4
theorem surj_ext : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) → ∀ {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G), Subsingleton (Sheaf.H (cokernel f) (n + 1)) → ∀ a : Sheaf.H G (n + 1), ∃ b : Sheaf.H F (n + 1), Abelian.Ext.comp b (Abelian.Ext.mk₀ f) (add_zero (n + 1)) = a := by
  intro X _ n hK F G f hQ a
  have hz : Abelian.image.ι f ≫ cokernel.π f = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage f)]
    simp [cokernel.condition]
  have hS₁ : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) hz).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (cokernel.π f)))
  have hS₂ : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage f)) (Abelian.factorThruImage f)
      (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_kernel _)
  obtain ⟨c, hc⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS₁ a (@Subsingleton.elim _ hQ _ _)
  obtain ⟨b, hb⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS₂ c rfl
    (@Subsingleton.elim _ (hK _) _ _)
  refine ⟨b, ?_⟩
  rw [← hc, ← hb, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
end N4
theorem surj_ext : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) → ∀ {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G), Subsingleton (Sheaf.H (cokernel f) (n + 1)) → ∀ a : Sheaf.H G (n + 1), ∃ b : Sheaf.H F (n + 1), Abelian.Ext.comp b (Abelian.Ext.mk₀ f) (add_zero (n + 1)) = a
  := @N4.surj_ext
namespace N5
theorem stalk_cok_ax : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), (x ∈ (U : Set X) ∨ x ∉ closure (U : Set X)) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  -- Gap 1 (now proved): the cokernel projection is an epi of sheaves, hence locally surjective, hence surjective on stalks.
  have hsurj : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (cokernel.π (unitPushRestrict F U)).hom) :=
    (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (cokernel.π (unitPushRestrict F U)).hom).mp
      ((CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat (cokernel.π (unitPushRestrict F U))).mpr inferInstance) x
  -- Gap 2: the unit is surjective on stalks at points of U (it is an iso on a neighbourhood of x).
  have hunit : x ∈ (U : Set X) → Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).hom) := by
    intro hxU g
    obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 g
    have hxW : x ∈ V ⊓ U := ⟨m, hxU⟩
    let s' : F.1.obj (op (V ⊓ U)) := s
    refine ⟨(TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW) s', ?_⟩
    have h2 : (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).hom))
        ((ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW)) s') =
        (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hxW))
          ((ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op (V ⊓ U)))) s') :=
      ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hxW (unitPushRestrict F U).hom) s'
    rw [h2, ← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxW s]
    rfl
  -- Gap 3 (now proved): the stalk of j_*(F|_U) vanishes outside the closure of U.
  have hzero : x ∉ (closure (U : Set X)) → ∀ g : ↑((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).obj (pushRestrict F U).1), g = 0 := by
    intro hxc g
    obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 g
    let O : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    have hxO : x ∈ O := hxc
    let W : Opens X := V ⊓ O
    have hxW : x ∈ W := ⟨m, hxO⟩
    have hWU : W ⊓ U = ⊥ := by
      apply TopologicalSpace.Opens.ext
      ext y
      constructor
      · rintro ⟨hW, hU⟩
        exact absurd (subset_closure hU) hW.2
      · intro hy
        exact hy.elim
    have hsub : Subsingleton ((pushRestrict F U).1.obj (op W)) :=
      AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEqEmpty F hWU).isZero
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W ≤ V)) x hxW s]
    have hel := Subsingleton.elim ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ≤ V)).op s) 0
    exact (congrArg (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 W x hxW)) hel).trans (map_zero _)
  -- Gap 4: the composite unit then projection is zero on stalks.
  have hz0 : ∀ h, ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (cokernel.π (unitPushRestrict F U)).hom) (((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).hom) h) = 0 := by
    intro h
    have h0 : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
      congrArg (fun φ => φ.hom) (cokernel.condition (unitPushRestrict F U))
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, h0, Functor.map_zero]
    first
      | exact AddCommGrpCat.zero_apply _ _ h
      | exact AddCommGrpCat.zero_apply _
      | simp [AddCommGrpCat.zero_apply]
      | exact AddMonoidHom.zero_apply h
      | rfl
      | exact AddMonoidHom.zero_apply _
      | (show (0 : _ →+ _) h = 0; rfl)
      | (simp; done)
  -- Main argument: every element of the stalk of the cokernel is the image of an element of the stalk of j_*(F|_U).
  refine @AddCommGrpCat.isZero_of_subsingleton _ (Subsingleton.intro fun a b => ?_)
  obtain ⟨g, hg⟩ := hsurj a
  obtain ⟨g', hg'⟩ := hsurj b
  by_cases hU : x ∈ (U : Set X)
  · obtain ⟨h, hh⟩ := hunit hU g
    obtain ⟨h', hh'⟩ := hunit hU g'
    rw [← hg, ← hg', ← hh, ← hh', hz0 h, hz0 h']
  · have hz := hzero (hx.resolve_left hU)
    rw [← hg, ← hg', hz g, hz g', map_zero]
end N5
theorem stalk_cok_ax : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), (x ∈ (U : Set X) ∨ x ∉ closure (U : Set X)) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N5.stalk_cok_ax
namespace N6
theorem bdry_int_ax : ∀ {X : TopCat.{u}} (U : Opens X), interior (closure (U : Set X) \ (U : Set X)) = ∅ := by
  intro X U
  ext x
  constructor
  · intro hx
    obtain ⟨hcl, _⟩ := interior_subset hx
    obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.1 hcl (interior (closure (U : Set X) \ (U : Set X))) isOpen_interior hx
    exact absurd hyU (interior_subset hyW).2
  · intro h
    simp at h
end N6
theorem bdry_int_ax : ∀ {X : TopCat.{u}} (U : Opens X), interior (closure (U : Set X) \ (U : Set X)) = ∅
  := @N6.bdry_int_ax
namespace N0









theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hK hyp2 ι 𝔘 _hcov κ F hLeray ω
  -- the cokernel of the unit is supported on the boundary of U, which is closed with empty interior
  have hQ : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) := by
    apply hyp2 (closure ((𝔘 ω : Opens X) : Set X) \ ((𝔘 ω : Opens X) : Set X))
      (isClosed_closure.sdiff (𝔘 ω).isOpen) (bdry_int_ax (𝔘 ω))
      (cokernel (unitPushRestrict F (𝔘 ω)))
    intro x hx
    apply stalk_cok_ax F (𝔘 ω) x
    by_cases h : x ∈ ((𝔘 ω : Opens X) : Set X)
    · exact Or.inl h
    · exact Or.inr (fun hc => hx ⟨hc, h⟩)
  have key : ∀ a : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), a = 0 := by
    intro a
    obtain ⟨y, hy⟩ := surj_ext n hK (unitPushRestrict F (𝔘 ω)) hQ a
    obtain ⟨c, hc, hyc⟩ := hLeray y
    subst hyc
    have hc' := cocycle_unit_ax n 𝔘 F ω c hc
    have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
    obtain ⟨b, hb⟩ := unit_cob_ax n 𝔘 F ω c hc
    -- the class of a cochain depends only on the cochain
    have hcongr : ∀ (c1 c2 : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
        (h1 : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c1 = 0)
        (h2 : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c2 = 0),
        c1 = c2 → κ.map (pushRestrict F (𝔘 ω)) c1 h1 = κ.map (pushRestrict F (𝔘 ω)) c2 h2 := by
      intro c1 c2 h1 h2 e
      subst e
      rfl
    have h2 : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) = 0 := by
      rw [← hb]
      exact hc'
    have hz := κ.map_coboundary (pushRestrict F (𝔘 ω)) b h2
    have hcc := hcongr _ _ hc' h2 hb
    rw [← hy, ← hnat]
    exact hcc.trans hz
  exact ⟨fun a b => (key a).trans (key b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
