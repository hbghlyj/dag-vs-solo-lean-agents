import Mathlib

/-! v3 run FG1: assembled final proof of the full goal (pilot lemmas given).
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

/-! ## Pilot lemmas, proved in the pilot and given to both arms -/

namespace PilotA
theorem cech_exact_of_mem_top {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{w} X) (U : ι → Opens X) (ω : ι) (hω : U ω = ⊤) (p : ℕ) (c : CechCochain F U (p + 1)) (hc : cechD F U (p + 1) c = 0) : ∃ b : CechCochain F U p, cechD F U p b = c := by
  have hEq : ∀ (n : ℕ) (σ : Fin (n + 1) → ι), cechInter U (Fin.cons ω σ : Fin (n + 1 + 1) → ι) = cechInter U σ := by
    intro n σ
    apply le_antisymm
    · exact (cechInter_le U (Fin.cons ω σ) 0).trans (le_of_eq (congrArg (cechInter U) (funext fun k => by simp)))
    · refine le_iInf fun k => ?_
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [hω]
      · unfold cechInter; exact iInf_le (fun j => U (σ j)) j
  have restr_comp : ∀ (A B C : Opens X) (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)),
      (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = (F.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    have e : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op := Subsingleton.elim _ _
    calc (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
        = (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x := rfl
      _ = (F.map ((homOfLE h2).op ≫ (homOfLE h1).op)).hom x := by rw [F.map_comp]
      _ = (F.map (homOfLE (h1.trans h2)).op).hom x := by rw [e]
  have restr_self : ∀ (A : Opens X) (h : A ≤ A) (x : F.obj (op A)), (F.map (homOfLE h).op).hom x = x := by
    intro A h x
    rw [show (homOfLE h).op = 𝟙 (op A) from Subsingleton.elim _ _, F.map_id]; rfl
  have hgen : ∀ (A : Opens X) (σ σ' : Fin (p + 1 + 1) → ι) (h : σ = σ') (h1 : A ≤ cechInter U σ) (h2 : A ≤ cechInter U σ'),
      (F.map (homOfLE h1).op).hom (c σ) = (F.map (homOfLE h2).op).hom (c σ') := by
    intro A σ σ' h h1 h2; subst h; rfl
  refine ⟨fun σ => (F.map (homOfLE (le_of_eq (hEq p σ).symm)).op).hom (c (Fin.cons ω σ)), ?_⟩
  funext τ
  have h0 : ∑ k : Fin (p + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (cechInter_le U (Fin.cons ω τ) k)).op).hom (c (Fin.cons ω τ ∘ k.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω τ)
  have h1 := congrArg (F.map (homOfLE (le_of_eq (hEq (p + 1) τ).symm)).op).hom h0
  rw [map_zero, map_sum] at h1
  simp only [map_zsmul, restr_comp] at h1
  rw [Fin.sum_univ_succ] at h1
  have hz0 : (Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) ∘ Fin.succAbove 0 = τ := by funext i; simp
  have hs : ∀ k : Fin (p + 1 + 1), (Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) ∘ Fin.succAbove k.succ = Fin.cons ω (τ ∘ Fin.succAbove k) := by
    intro k; funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.succ_succAbove_zero]
    · simp [Fin.succ_succAbove_succ]
  have e0 : (F.map (homOfLE ((le_of_eq (hEq (p + 1) τ).symm).trans (cechInter_le U (Fin.cons ω τ) 0))).op).hom (c (Fin.cons ω τ ∘ Fin.succAbove 0)) = c τ := by
    rw [hgen _ _ _ hz0 _ (le_refl _), restr_self]
  have hk : ∀ k : Fin (p + 1 + 1), (F.map (homOfLE ((le_of_eq (hEq (p + 1) τ).symm).trans (cechInter_le U (Fin.cons ω τ) k.succ))).op).hom (c (Fin.cons ω τ ∘ Fin.succAbove k.succ))
      = (F.map (homOfLE ((cechInter_le U τ k).trans (le_of_eq (hEq p (τ ∘ Fin.succAbove k)).symm))).op).hom (c (Fin.cons ω (τ ∘ Fin.succAbove k))) :=
    fun k => hgen _ _ _ (hs k) _ _
  simp only [e0, hk] at h1
  have hgoal : ∑ k : Fin (p + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (cechInter_le U τ k)).op).hom ((F.map (homOfLE (le_of_eq (hEq p (τ ∘ Fin.succAbove k)).symm)).op).hom (c (Fin.cons ω (τ ∘ Fin.succAbove k)))) = c τ := by
    simp only [restr_comp]
    simp only [Fin.val_zero, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, pow_zero, one_smul] at h1 ⊢
    rw [add_neg_eq_zero] at h1
    exact h1.symm
  exact hgoal
end PilotA
/-- Proved in the pilot (run QG1); re-checked on every compile. -/
theorem pilot_cech_exact_of_mem_top : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{w} X) (U : ι → Opens X) (ω : ι), U ω = ⊤ → ∀ (p : ℕ) (c : CechCochain F U (p + 1)), cechD F U (p + 1) c = 0 → ∃ b : CechCochain F U p, cechD F U p b = c
  := @PilotA.cech_exact_of_mem_top
namespace PilotB
theorem ext_comp_surjective : ∀ {C : Type v} [Category.{w} C] [Abelian C] [HasExt.{x} C] {A B : C} (f : A ⟶ B) (Z : C) (n : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) n) → Subsingleton (Abelian.Ext Z (kernel f) (n + 1)) → Function.Surjective (fun y : Abelian.Ext Z A n => y.comp (Abelian.Ext.mk₀ f) (add_zero n)) := by
  intro C _ _ _ A B f Z n h1 h2 z
  have hS1 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  have h0 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    apply (cancel_mono (Abelian.image.ι f)).1
    simp
  have hS2 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) h0).ShortExact := by
    refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ ?_) inferInstance inferInstance
    exact KernelFork.IsLimit.ofι (kernel.ι f) h0
      (fun g' eq' => kernel.lift f g' (by rw [← Abelian.image.fac f, ← Category.assoc, eq', zero_comp]))
      (fun g' eq' => kernel.lift_ι _ _ _)
      (fun g' eq' m hm => (cancel_mono (kernel.ι f)).1 (by rw [hm, kernel.lift_ι]))
  obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS1 z (Subsingleton.elim _ _)
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS2 w rfl (Subsingleton.elim _ _)
  refine ⟨y, ?_⟩
  dsimp only
  rw [← hw, ← hy, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
end PilotB
/-- Proved in the pilot (run QG1); re-checked on every compile. -/
theorem pilot_ext_comp_surjective : ∀ {C : Type v} [Category.{w} C] [Abelian C] [HasExt.{x} C] {A B : C} (f : A ⟶ B) (Z : C) (n : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) n) → Subsingleton (Abelian.Ext Z (kernel f) (n + 1)) → Function.Surjective (fun y : Abelian.Ext Z A n => y.comp (Abelian.Ext.mk₀ f) (add_zero n))
  := @PilotB.ext_comp_surjective
namespace PilotC
theorem cokernel_unit_stalk_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), (x ∈ U ∨ x ∈ interior ((U : Set X)ᶜ)) → IsZero ((cokernel (unitRestrictPush F.1 U)).stalk x) := by
  intro X F U x hx
  have crit : ∀ (G : TopCat.Presheaf AddCommGrpCat.{u} X) (y : X),
      (∀ W : Opens X, y ∈ W → ∃ W' : Opens X, W' ≤ W ∧ y ∈ W' ∧ Subsingleton (G.obj (op W'))) →
      Subsingleton (G.stalk y) := by
    intro G y h
    have key : ∀ a : G.stalk y, a = 0 := by
      intro a
      obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G a
      obtain ⟨W', hW'V, hyW', hsub⟩ := h V m
      have h0 : G.map (homOfLE hW'V).op s = 0 := Subsingleton.elim _ _
      rw [← TopCat.Presheaf.germ_res_apply G (homOfLE hW'V) y hyW' s, h0]
      simp
    exact ⟨fun a b => (key a).trans (key b).symm⟩
  have isoEq : ∀ (V W : Opens X) (h : V ≤ W) (h' : W ≤ V), IsIso (F.1.map (homOfLE h).op) := by
    intro V W h h'
    have hVW : V = W := le_antisymm h h'
    subst hVW
    rw [show (homOfLE h : V ⟶ V) = 𝟙 V from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
    infer_instance
  have isoW : ∀ W : Opens X, W ≤ U → IsIso ((unitRestrictPush F.1 U).app (op W)) := by
    intro W hWU
    exact isoEq (W ⊓ U) W inf_le_left (le_inf le_rfl hWU)
  have surjW : ∀ W : Opens X, W ≤ U → Function.Surjective (ConcreteCategory.hom ((unitRestrictPush F.1 U).app (op W))) := by
    intro W hWU
    have hi := isoW W hWU
    first
      | exact ((ConcreteCategory.isIso_iff_bijective _).mp hi).2
      | exact ((isIso_iff_bijective _).mp hi).2
  have hbot : ∀ V : Opens X, V = ⊥ → Subsingleton (F.1.obj (op V)) := by
    intro V hV
    subst hV
    have hT : IsTerminal (F.1.obj (op (⊥ : Opens X))) := F.isTerminalOfEmpty
    have hZ : IsZero (F.1.obj (op (⊥ : Opens X))) := IsTerminal.isZero hT
    exact AddCommGrpCat.subsingleton_of_isZero hZ
  have hepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitRestrictPush F.1 U)) := by
    by_cases hxU : x ∈ U
    · apply ConcreteCategory.epi_of_surjective
      intro a
      obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (restrictPush F.1 U) a
      obtain ⟨t, ht⟩ := surjW (V ⊓ U) inf_le_right ((restrictPush F.1 U).map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s)
      have hxW : x ∈ V ⊓ U := by
        first
          | exact ⟨m, hxU⟩
          | simp [m, hxU]
      refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW t, ?_⟩
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, ht]
      exact TopCat.Presheaf.germ_res_apply (restrictPush F.1 U) (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxW s
    · have hO : x ∈ interior ((U : Set X)ᶜ) := hx.resolve_left hxU
      have hsub : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (restrictPush F.1 U)) := by
        apply crit
        intro W hxW
        refine ⟨W ⊓ ⟨interior ((U : Set X)ᶜ), isOpen_interior⟩, inf_le_left, ⟨hxW, hO⟩, ?_⟩
        apply hbot
        refine eq_bot_iff.mpr (fun y hy => ?_)
        have h1 : y ∈ interior ((U : Set X)ᶜ) := hy.1.2
        have h2 : y ∈ (U : Set X) := hy.2
        exact absurd h2 (interior_subset h1)
      apply ConcreteCategory.epi_of_surjective
      intro a
      exact ⟨0, Subsingleton.elim _ _⟩
  exact IsZero.of_iso (isZero_cokernel_of_epi _) (Limits.PreservesCokernel.iso _ _)
end PilotC
/-- Proved in the pilot (run QG1); re-checked on every compile. -/
theorem pilot_cokernel_unit_stalk_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), (x ∈ U ∨ x ∈ interior ((U : Set X)ᶜ)) → IsZero ((cokernel (unitRestrictPush F.1 U)).stalk x)
  := @PilotC.cokernel_unit_stalk_isZero

namespace N1
theorem frontier_closed_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
  IsClosed (frontier (U : Set X)) ∧ interior (frontier (U : Set X)) = ∅ := by
  intro X U
  refine ⟨isClosed_frontier, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨V, hVsub, hVo, hyV⟩ := mem_interior.mp hy
    have hyc : y ∈ closure (U : Set X) := (hVsub hyV).1
    obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp hyc V hVo hyV
    have hzn := (hVsub hzV).2
    rw [U.isOpen.interior_eq] at hzn
    exact absurd hzU hzn
  · intro h
    exact absurd h (by simp)
end N1
theorem frontier_closed_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
  IsClosed (frontier (U : Set X)) ∧ interior (frontier (U : Set X)) = ∅
  := @N1.frontier_closed_interior_empty
namespace N5
theorem frontier_complement : ∀ {X : TopCat.{u}} (U : Opens X) (x : X), x ∉ frontier (U : Set X) →
  x ∈ (U : Set X) ∨ x ∈ interior ((U : Set X)ᶜ) := by
  intro X U x hx
  by_cases hxU : x ∈ (U : Set X)
  · exact Or.inl hxU
  · right
    rw [interior_compl]
    intro hxc
    exact hx ⟨hxc, fun hi => hxU (interior_subset hi)⟩
end N5
theorem frontier_complement : ∀ {X : TopCat.{u}} (U : Opens X) (x : X), x ∉ frontier (U : Set X) →
  x ∈ (U : Set X) ∨ x ∈ interior ((U : Set X)ᶜ)
  := @N5.frontier_complement
namespace N6
theorem stalk_unit_surjective : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
  (U : Opens X) (x : X), (x ∈ (U : Set X) ∨ x ∈ interior ((U : Set X)ᶜ)) →
  Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    (unitRestrictPush F.1 U))) := by
  intro X F U x hx
  have crit : ∀ (G : TopCat.Presheaf AddCommGrpCat.{u} X) (y : X),
      (∀ W : Opens X, y ∈ W → ∃ W' : Opens X, W' ≤ W ∧ y ∈ W' ∧ Subsingleton (G.obj (op W'))) →
      Subsingleton (G.stalk y) := by
    intro G y h
    have key : ∀ a : G.stalk y, a = 0 := by
      intro a
      obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G a
      obtain ⟨W', hW'V, hyW', hsub⟩ := h V m
      have h0 : G.map (homOfLE hW'V).op s = 0 := Subsingleton.elim _ _
      rw [← TopCat.Presheaf.germ_res_apply G (homOfLE hW'V) y hyW' s, h0]
      simp
    exact ⟨fun a b => (key a).trans (key b).symm⟩
  have isoEq : ∀ (V W : Opens X) (h : V ≤ W) (h' : W ≤ V), IsIso (F.1.map (homOfLE h).op) := by
    intro V W h h'
    have hVW : V = W := le_antisymm h h'
    subst hVW
    rw [show (homOfLE h : V ⟶ V) = 𝟙 V from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
    infer_instance
  have isoW : ∀ W : Opens X, W ≤ U → IsIso ((unitRestrictPush F.1 U).app (op W)) := by
    intro W hWU
    exact isoEq (W ⊓ U) W inf_le_left (le_inf le_rfl hWU)
  have surjW : ∀ W : Opens X, W ≤ U → Function.Surjective (ConcreteCategory.hom ((unitRestrictPush F.1 U).app (op W))) := by
    intro W hWU
    have hi := isoW W hWU
    first
      | exact ((ConcreteCategory.isIso_iff_bijective _).mp hi).2
      | exact ((isIso_iff_bijective _).mp hi).2
  have hbot : ∀ V : Opens X, V = ⊥ → Subsingleton (F.1.obj (op V)) := by
    intro V hV
    subst hV
    have hT : IsTerminal (F.1.obj (op (⊥ : Opens X))) := F.isTerminalOfEmpty
    have hZ : IsZero (F.1.obj (op (⊥ : Opens X))) := IsTerminal.isZero hT
    exact AddCommGrpCat.subsingleton_of_isZero hZ
  by_cases hxU : x ∈ U
  · intro a
    obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (restrictPush F.1 U) a
    obtain ⟨t, ht⟩ := surjW (V ⊓ U) inf_le_right ((restrictPush F.1 U).map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s)
    have hxW : x ∈ V ⊓ U := by
      first
        | exact ⟨m, hxU⟩
        | simp [m, hxU]
    refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW t, ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, ht]
    exact TopCat.Presheaf.germ_res_apply (restrictPush F.1 U) (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxW s
  · have hO : x ∈ interior ((U : Set X)ᶜ) := hx.resolve_left hxU
    have hsub : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (restrictPush F.1 U)) := by
      apply crit
      intro W hxW
      refine ⟨W ⊓ ⟨interior ((U : Set X)ᶜ), isOpen_interior⟩, inf_le_left, ⟨hxW, hO⟩, ?_⟩
      apply hbot
      refine eq_bot_iff.mpr (fun y hy => ?_)
      have h1 : y ∈ interior ((U : Set X)ᶜ) := hy.1.2
      have h2 : y ∈ (U : Set X) := hy.2
      exact absurd h2 (interior_subset h1)
    intro a
    exact ⟨0, Subsingleton.elim _ _⟩
end N6
theorem stalk_unit_surjective : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
  (U : Opens X) (x : X), (x ∈ (U : Set X) ∨ x ∈ interior ((U : Set X)ᶜ)) →
  Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    (unitRestrictPush F.1 U)))
  := @N6.stalk_unit_surjective
namespace N9
theorem presheaf_cokernel_stalk_surjective : ∀ {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f))) := by
  intro X F G f x
  have hE : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f)) := inferInstance
  exact (AddCommGrpCat.epi_iff_surjective _).mp hE
end N9
theorem presheaf_cokernel_stalk_surjective : ∀ {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f)))
  := @N9.presheaf_cokernel_stalk_surjective
namespace N11
theorem sheaf_cokernel_stalk_iso_presheaf : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X), ∃ e : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f).1 ≅ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f.hom), (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom ≫ e.hom = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f.hom) := by
  intro X F G f x
  let J := Opens.grothendieckTopology X
  let Φ := presheafToSheaf J AddCommGrpCat.{u}
  have homExt : ∀ {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (a b : A ⟶ B), a.hom = b.hom → a = b := by
    intro A B a b h
    exact (show a = ⟨a.hom⟩ from rfl).trans ((congrArg (fun y : A.1 ⟶ B.1 => (⟨y⟩ : A ⟶ B)) h).trans (show (⟨b.hom⟩ : A ⟶ B) = b from rfl))
  have hπf : f.hom ≫ (cokernel.π f).hom = 0 := by
    have h := cokernel.condition f
    first
      | exact congrArg (fun φ : F ⟶ cokernel f => φ.hom) h
      | simpa using congrArg (fun φ : F ⟶ cokernel f => φ.hom) h
  let δ : cokernel f.hom ⟶ (cokernel f).1 := cokernel.desc f.hom (cokernel.π f).hom hπf
  have hδπ : cokernel.π f.hom ≫ δ = (cokernel.π f).hom := cokernel.π_desc _ _ _
  let g : G ⟶ Φ.obj (cokernel f.hom) := ⟨cokernel.π f.hom ≫ toSheafify J (cokernel f.hom)⟩
  have hfg : f ≫ g = 0 := homExt _ _ (by
    show f.hom ≫ (cokernel.π f.hom ≫ toSheafify J (cokernel f.hom)) = 0
    rw [← Category.assoc, cokernel.condition, zero_comp])
  let τ : cokernel f ⟶ Φ.obj (cokernel f.hom) := cokernel.desc f g hfg
  have hτπ : cokernel.π f ≫ τ = g := cokernel.π_desc _ _ _
  let σ : sheafify J (cokernel f.hom) ⟶ (cokernel f).1 := sheafifyLift J δ (cokernel f).2
  have hσ : toSheafify J (cokernel f.hom) ≫ σ = δ := by
    apply toSheafify_sheafifyLift
  have hQ : Presheaf.IsSheaf J (Φ.obj (cokernel f.hom)).1 := (Φ.obj (cokernel f.hom)).2
  have hδτ : δ ≫ τ.hom = toSheafify J (cokernel f.hom) := by
    apply (cancel_epi (cokernel.π f.hom)).1
    rw [← Category.assoc, hδπ]
    exact congrArg (fun φ : G ⟶ Φ.obj (cokernel f.hom) => φ.hom) hτπ
  have hστ : σ ≫ τ.hom = 𝟙 (sheafify J (cokernel f.hom)) := by
    have hA : toSheafify J (cokernel f.hom) ≫ (σ ≫ τ.hom) = toSheafify J (cokernel f.hom) := by
      rw [← Category.assoc, hσ, hδτ]
    have e1 : σ ≫ τ.hom = sheafifyLift J (toSheafify J (cokernel f.hom)) hQ := by
      apply sheafifyLift_unique
      exact hA
    have e2 : 𝟙 (sheafify J (cokernel f.hom)) = sheafifyLift J (toSheafify J (cokernel f.hom)) hQ := by
      apply sheafifyLift_unique
      exact Category.comp_id _
    exact e1.trans e2.symm
  let σs : Φ.obj (cokernel f.hom) ⟶ cokernel f := ⟨σ⟩
  have hτσs : τ ≫ σs = 𝟙 (cokernel f) := by
    apply (cancel_epi (cokernel.π f)).1
    rw [← Category.assoc, hτπ, Category.comp_id]
    apply homExt
    show (cokernel.π f.hom ≫ toSheafify J (cokernel f.hom)) ≫ σ = (cokernel.π f).hom
    rw [Category.assoc, hσ]
    exact hδπ
  have hτσ : τ.hom ≫ σ = 𝟙 (cokernel f).1 := congrArg (fun φ : cokernel f ⟶ cokernel f => φ.hom) hτσs
  haveI : IsIso σ := ⟨⟨τ.hom, hστ, hτσ⟩⟩
  have hstalk : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map δ) := by
    have hδs : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map δ = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (toSheafify J (cokernel f.hom)) ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map σ := by
      rw [← CategoryTheory.Functor.map_comp, hσ]
    rw [hδs]
    haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} (cokernel f.hom)
    infer_instance
  refine ⟨(asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map δ)).symm, ?_⟩
  rw [Iso.symm_hom, asIso_inv, ← hδπ, CategoryTheory.Functor.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
end N11
theorem sheaf_cokernel_stalk_iso_presheaf : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X), ∃ e : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f).1 ≅ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f.hom), (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom ≫ e.hom = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f.hom)
  := @N11.sheaf_cokernel_stalk_iso_presheaf
namespace N10



theorem sheaf_pi_surj_of_presheaf_pi_surj : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f.hom))) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom)) := by
  intro X F G f x hs b
  obtain ⟨e, he⟩ := sheaf_cokernel_stalk_iso_presheaf f x
  obtain ⟨a, ha⟩ := hs ((ConcreteCategory.hom e.hom) b)
  refine ⟨a, ?_⟩
  have key : (ConcreteCategory.hom e.hom) ((ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom)) a) = (ConcreteCategory.hom e.hom) b := by
    rw [← ConcreteCategory.comp_apply, he]
    exact ha
  calc (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom)) a
      = (ConcreteCategory.hom e.inv) ((ConcreteCategory.hom e.hom) ((ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom)) a)) := by
        rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
    _ = (ConcreteCategory.hom e.inv) ((ConcreteCategory.hom e.hom) b) := by rw [key]
    _ = b := by
        rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
end N10
theorem sheaf_pi_surj_of_presheaf_pi_surj : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f.hom))) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom))
  := @N10.sheaf_pi_surj_of_presheaf_pi_surj
namespace N7






theorem sheaf_cokernel_stalk_surjective : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom)) := by
  intro X F G f x
  exact sheaf_pi_surj_of_presheaf_pi_surj f x (presheaf_cokernel_stalk_surjective f.hom x)
end N7
theorem sheaf_cokernel_stalk_surjective : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
  (f : F ⟶ G) (x : X), Function.Surjective (ConcreteCategory.hom
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom))
  := @N7.sheaf_cokernel_stalk_surjective
namespace N8
theorem stalk_cokernel_kills_image : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
  (U : Opens X) (x : X) (t : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj F.1),
  ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom)
    (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitRestrictPush F.1 U)) t) = 0 := by
  intro X F U x t
  have hc : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
    congrArg (fun g => g.hom) (cokernel.condition (unitPushRestrict F U))
  have h3 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 := by
    rw [← Functor.map_comp, hc, Functor.map_zero]
  have h4 : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) t = 0 := by
    first
      | (rw [h3]; done)
      | (rw [h3]; rfl)
      | (rw [h3]; simp)
  rw [ConcreteCategory.comp_apply] at h4
  exact h4
end N8
theorem stalk_cokernel_kills_image : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
  (U : Opens X) (x : X) (t : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj F.1),
  ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom)
    (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitRestrictPush F.1 U)) t) = 0
  := @N8.stalk_cokernel_kills_image
namespace N2





















/-- The sheaf cokernel of the unit has zero stalks off the frontier of U. -/
theorem cokernel_unit_stalk_isZero_of_not_frontier : ∀ {X : TopCat.{u}}
  (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) →
  IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hU := frontier_complement U x hx
  refine @AddCommGrpCat.isZero_of_subsingleton _ (Subsingleton.intro fun a b => ?_)
  obtain ⟨g, hg⟩ := sheaf_cokernel_stalk_surjective (unitPushRestrict F U) x a
  obtain ⟨t, ht⟩ := stalk_unit_surjective F U x hU g
  obtain ⟨g', hg'⟩ := sheaf_cokernel_stalk_surjective (unitPushRestrict F U) x b
  obtain ⟨t', ht'⟩ := stalk_unit_surjective F U x hU g'
  rw [← hg, ← ht, ← hg', ← ht', stalk_cokernel_kills_image F U x t,
    stalk_cokernel_kills_image F U x t']
end N2
theorem cokernel_unit_stalk_isZero_of_not_frontier : ∀ {X : TopCat.{u}}
  (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) →
  IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.cokernel_unit_stalk_isZero_of_not_frontier
namespace N3
theorem fg1z_hE {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (q : ℕ) (σ : Fin (q + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω σ : Fin (q + 1 + 1) → ι) ⊓ 𝔘 ω = cechInter 𝔘 σ ⊓ 𝔘 ω := by
  apply le_antisymm
  · exact inf_le_inf_right _ ((cechInter_le 𝔘 (Fin.cons ω σ) 0).trans (le_of_eq (congrArg (cechInter 𝔘) (funext fun k => by simp))))
  · refine le_inf (le_iInf fun k => ?_) inf_le_right
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero]; exact inf_le_right
    · simp only [Fin.cons_succ]; exact inf_le_left.trans (by unfold cechInter; exact iInf_le (fun i => 𝔘 (σ i)) j)

theorem fg1z_gen {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ)
    (c : ∀ σ : Fin (p + 1 + 1) → ι, F.obj (op (cechInter 𝔘 σ ⊓ 𝔘 ω)))
    (hc : ∀ τ : Fin (p + 1 + 1 + 1) → ι, ∑ k : Fin (p + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))).op).hom (c (τ ∘ k.succAbove)) = 0) :
    ∃ b : (∀ σ : Fin (p + 1) → ι, F.obj (op (cechInter 𝔘 σ ⊓ 𝔘 ω))), ∀ τ : Fin (p + 1 + 1) → ι, ∑ k : Fin (p + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))).op).hom (b (τ ∘ k.succAbove)) = c τ := by
  have restr_comp : ∀ (A B C : Opens X) (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)),
      (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = (F.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    have e : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op := Subsingleton.elim _ _
    calc (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
        = (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x := rfl
      _ = (F.map ((homOfLE h2).op ≫ (homOfLE h1).op)).hom x := by rw [F.map_comp]
      _ = (F.map (homOfLE (h1.trans h2)).op).hom x := by rw [e]
  have restr_self : ∀ (A : Opens X) (h : A ≤ A) (x : F.obj (op A)), (F.map (homOfLE h).op).hom x = x := by
    intro A h x
    rw [show (homOfLE h).op = 𝟙 (op A) from Subsingleton.elim _ _, F.map_id]; rfl
  have hgen : ∀ (A : Opens X) (σ σ' : Fin (p + 1 + 1) → ι) (h : σ = σ') (h1 : A ≤ cechInter 𝔘 σ ⊓ 𝔘 ω) (h2 : A ≤ cechInter 𝔘 σ' ⊓ 𝔘 ω),
      (F.map (homOfLE h1).op).hom (c σ) = (F.map (homOfLE h2).op).hom (c σ') := by
    intro A σ σ' h h1 h2; subst h; rfl
  refine ⟨fun σ => (F.map (homOfLE (le_of_eq (fg1z_hE 𝔘 ω p σ).symm)).op).hom (c (Fin.cons ω σ)), ?_⟩
  intro τ
  have h0 := hc (Fin.cons ω τ)
  have h1 := congrArg (F.map (homOfLE (le_of_eq (fg1z_hE 𝔘 ω (p + 1) τ).symm)).op).hom h0
  rw [map_zero, map_sum] at h1
  simp only [map_zsmul, restr_comp] at h1
  rw [Fin.sum_univ_succ] at h1
  have hz0 : (Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) ∘ Fin.succAbove 0 = τ := by funext i; simp
  have hs : ∀ k : Fin (p + 1 + 1), (Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) ∘ Fin.succAbove k.succ = Fin.cons ω (τ ∘ Fin.succAbove k) := by
    intro k; funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.succ_succAbove_zero]
    · simp [Fin.succ_succAbove_succ]
  have e0 : (F.map (homOfLE ((le_of_eq (fg1z_hE 𝔘 ω (p + 1) τ).symm).trans (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) 0)))).op).hom (c (Fin.cons ω τ ∘ Fin.succAbove 0)) = c τ := by
    rw [hgen _ _ _ hz0 _ (le_refl _), restr_self]
  have hk : ∀ k : Fin (p + 1 + 1), (F.map (homOfLE ((le_of_eq (fg1z_hE 𝔘 ω (p + 1) τ).symm).trans (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) k.succ)))).op).hom (c (Fin.cons ω τ ∘ Fin.succAbove k.succ))
      = (F.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k)).trans (le_of_eq (fg1z_hE 𝔘 ω p (τ ∘ Fin.succAbove k)).symm))).op).hom (c (Fin.cons ω (τ ∘ Fin.succAbove k))) :=
    fun k => hgen _ _ _ (hs k) _ _
  simp only [e0, hk] at h1
  have hgoal : ∑ k : Fin (p + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))).op).hom ((F.map (homOfLE (le_of_eq (fg1z_hE 𝔘 ω p (τ ∘ Fin.succAbove k)).symm)).op).hom (c (Fin.cons ω (τ ∘ Fin.succAbove k)))) = c τ := by
    simp only [restr_comp]
    simp only [Fin.val_zero, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, pow_zero, one_smul] at h1 ⊢
    rw [add_neg_eq_zero] at h1
    exact h1.symm
  exact hgoal

theorem cech_coboundary_pushRestrict : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1)), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = c := by
  intro X ι F 𝔘 ω p c hc
  obtain ⟨b, hb⟩ := fg1z_gen F.1 𝔘 ω p c (fun τ => congrFun hc τ)
  refine ⟨b, ?_⟩
  funext τ
  exact hb τ
end N3
theorem cech_coboundary_pushRestrict : ∀ {X : TopCat.{u}} {ι : Type v}
  (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ)
  (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1)),
  cechD (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1) c = 0 →
  ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = c
  := @N3.cech_coboundary_pushRestrict
namespace N4
theorem cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0 := by
  intro X ι F G f 𝔘 p c hc
  have key : ∀ (V W : Opens X) (h : V ≤ W) (x : F.1.obj (op W)),
      (f.hom.app (op V)).hom ((F.1.map (homOfLE h).op).hom x)
        = (G.1.map (homOfLE h).op).hom ((f.hom.app (op W)).hom x) := by
    intro V W h x
    exact ConcreteCategory.congr_hom (f.hom.naturality (homOfLE h).op) x
  funext σ
  have hsum : cechD F.1 𝔘 (p + 1) c σ = 0 := congrFun hc σ
  have h3 := congrArg (f.hom.app (op (cechInter 𝔘 σ))).hom hsum
  simp only [cechD, map_sum, map_zsmul, map_zero, key] at h3
  simp only [cechD, cechMap]
  exact h3
end N4
theorem cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
  (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)),
  cechD F.1 𝔘 (p + 1) c = 0 → cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0
  := @N4.cechMap_cocycle
namespace N0





















/-- Goal: H^{n+1}(X, j_*(F|_U)) is a subsingleton for a Leray member U of the cover. -/
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hLer ι 𝔘 _hcov κ F hF ω
  have hcok : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hLer (frontier ((𝔘 ω : Opens X) : Set X)) (frontier_closed_interior_empty (𝔘 ω)).1
      (frontier_closed_interior_empty (𝔘 ω)).2 (cokernel (unitPushRestrict F (𝔘 ω)))
      (fun x hx => cokernel_unit_stalk_isZero_of_not_frontier F (𝔘 ω) x hx)
  -- Step A: η_* is onto on H^{n+1}
  have hsurj : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1),
      ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = y := by
    intro y
    obtain ⟨x, hx⟩ := pilot_ext_comp_surjective (unitPushRestrict F (𝔘 ω)) _ (n + 1) hcok (hdim _) y
    exact ⟨x, hx⟩
  -- the coboundary transfer used in Step B
  have key : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} X) (d : CechCochain G.1 𝔘 (n + 1))
      (hd : cechD G.1 𝔘 (n + 1) d = 0) (b : CechCochain G.1 𝔘 n),
      cechD G.1 𝔘 n b = d → κ.map G d hd = 0 := by
    rintro G d hd b rfl
    exact κ.map_coboundary G b _
  -- Step B: η_* is zero on H^{n+1}
  have hzero : ∀ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hF x
    have hc' := cechMap_cocycle (unitPushRestrict F (𝔘 ω)) 𝔘 n c hc
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    obtain ⟨b, hb⟩ := cech_coboundary_pushRestrict F 𝔘 ω n (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc'
    exact key _ _ hc' b hb
  -- Step C
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx⟩ := hsurj a
  obtain ⟨x', hx'⟩ := hsurj b
  rw [← hx, ← hx', hzero x, hzero x']
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
