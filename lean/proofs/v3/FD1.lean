import Mathlib

/-! v3 run FD1: assembled final proof of the full goal (pilot lemmas given).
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

namespace N0
theorem fd_interior_frontier {X : TopCat.{u}} (U : Opens X) :
    interior (frontier (U : Set X)) = ∅ := by
  ext x
  constructor
  · intro hx
    exfalso
    have hxc : x ∈ closure (U : Set X) := frontier_subset_closure (interior_subset hx)
    obtain ⟨y, hyW, hyU⟩ := (mem_closure_iff.mp hxc) _ isOpen_interior hx
    have hyF : y ∈ frontier (U : Set X) := interior_subset hyW
    have hyF' : y ∈ closure (U : Set X) \ interior (U : Set X) := hyF
    exact hyF'.2 (by rw [U.isOpen.interior_eq]; exact hyU)
  · intro h
    simp at h

theorem fd_not_frontier {X : TopCat.{u}} (U : Opens X) (x : X) (hx : x ∉ frontier (U : Set X)) :
    x ∈ U ∨ x ∈ interior ((U : Set X)ᶜ) := by
  by_cases h : x ∈ (U : Set X)
  · exact Or.inl h
  · refine Or.inr ?_
    rw [interior_compl]
    intro hc
    exact hx (show x ∈ closure (U : Set X) \ interior (U : Set X) from
      ⟨hc, fun hi => h (by rw [U.isOpen.interior_eq] at hi; exact hi)⟩)

theorem fd_cechInter_cons {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {m : ℕ}
    (τ : Fin (m + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω τ : Fin (m + 2) → ι) = cechInter 𝔘 τ ⊓ 𝔘 ω := by
  unfold cechInter
  apply le_antisymm
  · refine le_inf ?_ ?_
    · exact le_iInf fun j => iInf_le (fun k => 𝔘 ((Fin.cons ω τ : Fin (m + 2) → ι) k)) j.succ
    · exact iInf_le (fun k => 𝔘 ((Fin.cons ω τ : Fin (m + 2) → ι) k)) 0
  · refine le_iInf fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · exact inf_le_right
    · exact inf_le_left.trans (iInf_le (fun i => 𝔘 (τ i)) j)

theorem fd_nat_apply {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G)
    {A B : Opens X} (h : A ≤ B) (x : F.obj (op B)) :
    (G.map (homOfLE h).op).hom ((f.app (op B)).hom x) = (f.app (op A)).hom ((F.map (homOfLE h).op).hom x) :=
  (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) x).symm

theorem fd_cechMap_cechD {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p) :
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fd_nat_apply f (cechInter_le 𝔘 σ k)]

theorem fd_cechMap_zero {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) :
    cechMap f 𝔘 p (0 : CechCochain F 𝔘 p) = 0 := by
  funext σ
  exact map_zero _

theorem fd_stalk_surj {X : TopCat.{u}} {G C : TopCat.Sheaf AddCommGrpCat.{u} X} (π : G ⟶ C) [Epi π]
    (x : X) :
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom)) := by
  intro a
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq C.1 a
  have hJ := ((TopCat.Sheaf.isLocallySurjective_iff_epi π).mpr inferInstance).imageSieve_mem s
  obtain ⟨W, i, ⟨t, ht⟩, hxW⟩ := hJ x m
  refine ⟨TopCat.Presheaf.germ G.1 W x hxW t, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, ht]
  exact TopCat.Presheaf.germ_res_apply C.1 i x hxW s

theorem fd_eta_stalk_surj {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hxU : x ∈ U) :
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (unitRestrictPush F U))) := by
  have isoEq : ∀ (V W : Opens X) (h : V ≤ W) (h' : W ≤ V), IsIso (F.map (homOfLE h).op) := by
    intro V W h h'
    have hVW : V = W := le_antisymm h h'
    subst hVW
    rw [show (homOfLE h : V ⟶ V) = 𝟙 V from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
    infer_instance
  have surjW : ∀ W : Opens X, W ≤ U →
      Function.Surjective (ConcreteCategory.hom ((unitRestrictPush F U).app (op W))) := by
    intro W hWU
    have hi : IsIso ((unitRestrictPush F U).app (op W)) :=
      isoEq (W ⊓ U) W inf_le_left (le_inf le_rfl hWU)
    first
      | exact ((ConcreteCategory.isIso_iff_bijective _).mp hi).2
      | exact ((isIso_iff_bijective _).mp hi).2
  intro a
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (restrictPush F U) a
  obtain ⟨t, ht⟩ := surjW (V ⊓ U) inf_le_right
    ((restrictPush F U).map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op s)
  have hxW : x ∈ V ⊓ U := ⟨m, hxU⟩
  refine ⟨TopCat.Presheaf.germ F (V ⊓ U) x hxW t, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, ht]
  exact TopCat.Presheaf.germ_res_apply (restrictPush F U) (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxW s

theorem fd_G_stalk_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hx : x ∈ interior ((U : Set X)ᶜ)) (b : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (restrictPush F.1 U)) : b = 0 := by
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (restrictPush F.1 U) b
  have hbot : ∀ W : Opens X, W = ⊥ → Subsingleton (F.1.obj (op W)) := by
    intro W hW
    subst hW
    have hT : IsTerminal (F.1.obj (op (⊥ : Opens X))) := F.isTerminalOfEmpty
    exact AddCommGrpCat.subsingleton_of_isZero (IsTerminal.isZero hT)
  let W : Opens X := V ⊓ ⟨interior ((U : Set X)ᶜ), isOpen_interior⟩
  have hxW : x ∈ W := ⟨m, hx⟩
  have hWU : W ⊓ U = ⊥ := by
    refine eq_bot_iff.mpr (fun y hy => ?_)
    have h1 : y ∈ interior ((U : Set X)ᶜ) := hy.1.2
    have h2 : y ∈ (U : Set X) := hy.2
    exact absurd h2 (interior_subset h1)
  have hsub : Subsingleton ((restrictPush F.1 U).obj (op W)) := hbot (W ⊓ U) hWU
  have h0 : (restrictPush F.1 U).map (homOfLE (inf_le_left : W ≤ V)).op s = 0 :=
    Subsingleton.elim _ _
  rw [← TopCat.Presheaf.germ_res_apply (restrictPush F.1 U) (homOfLE (inf_le_left : W ≤ V)) x hxW s, h0]
  exact map_zero (ConcreteCategory.hom (TopCat.Presheaf.germ (restrictPush F.1 U) W x hxW))

theorem fd_coker_stalk_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hx : x ∈ U ∨ x ∈ interior ((U : Set X)ᶜ)) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel (unitPushRestrict F U)).1) := by
  have hcomp : ∀ c : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj F.1,
      ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (cokernel.π (unitPushRestrict F U)).hom)
        (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          (unitRestrictPush F.1 U)) c) = 0 := by
    intro c
    have hz : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
      congrArg (fun φ => φ.hom) (cokernel.condition (unitPushRestrict F U))
    have h2 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 := by
      rw [← Functor.map_comp, hz, Functor.map_zero]
    exact ConcreteCategory.congr_hom h2 c
  have key : ∀ a : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel (unitPushRestrict F U)).1, a = 0 := by
    intro a
    obtain ⟨b, hb⟩ := fd_stalk_surj (cokernel.π (unitPushRestrict F U)) x a
    rw [← hb]
    rcases hx with hxU | hxI
    · obtain ⟨c, hc⟩ := fd_eta_stalk_surj F.1 U x hxU b
      rw [← hc]
      exact hcomp c
    · rw [fd_G_stalk_zero F U x hxI b]
      exact map_zero _
  haveI : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel (unitPushRestrict F U)).1) :=
    ⟨fun a b => (key a).trans (key b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

theorem fd_zero_of_eq {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v}
    {𝔘 : ι → Opens X} {n : ℕ} (κ : CechComparison 𝔘 n) (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (c : CechCochain G.1 𝔘 (n + 1)) (hc : cechD G.1 𝔘 (n + 1) c = 0)
    (b : CechCochain G.1 𝔘 n) (e : c = cechD G.1 𝔘 n b) :
    κ.map G c hc = 0 := by
  subst e
  exact κ.map_coboundary G b hc

theorem fd_stepB {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F 𝔘 (n + 1))
    (hc : cechD F 𝔘 (n + 1) c = 0) :
    ∃ b : CechCochain (restrictPush F (𝔘 ω)) 𝔘 n,
      cechD (restrictPush F (𝔘 ω)) 𝔘 n b = cechMap (unitRestrictPush F (𝔘 ω)) 𝔘 (n + 1) c := by
  have restr_comp : ∀ (A B C : Opens X) (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)),
      (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
        = (F.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    have e : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op := Subsingleton.elim _ _
    calc (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
        = (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x := rfl
      _ = (F.map ((homOfLE h2).op ≫ (homOfLE h1).op)).hom x := by rw [F.map_comp]
      _ = (F.map (homOfLE (h1.trans h2)).op).hom x := by rw [e]
  have restr_self : ∀ (A : Opens X) (h : A ≤ A) (x : F.obj (op A)),
      (F.map (homOfLE h).op).hom x = x := by
    intro A h x
    rw [show (homOfLE h).op = 𝟙 (op A) from Subsingleton.elim _ _, F.map_id]; rfl
  have hgen : ∀ (A : Opens X) (σ σ' : Fin (n + 1 + 1) → ι) (h : σ = σ')
      (h1 : A ≤ cechInter 𝔘 σ) (h2 : A ≤ cechInter 𝔘 σ'),
      (F.map (homOfLE h1).op).hom (c σ) = (F.map (homOfLE h2).op).hom (c σ') := by
    intro A σ σ' h h1 h2; subst h; rfl
  let b : CechCochain (restrictPush F (𝔘 ω)) 𝔘 n := fun τ =>
    (F.map (homOfLE (le_of_eq (fd_cechInter_cons 𝔘 ω τ).symm)).op).hom (c (Fin.cons ω τ))
  refine ⟨b, ?_⟩
  funext σ
  have h0 : ∑ k : Fin (n + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k)).op).hom
        (c (Fin.cons ω σ ∘ k.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω σ)
  have h1 := congrArg (F.map (homOfLE (le_of_eq (fd_cechInter_cons 𝔘 ω σ).symm)).op).hom h0
  rw [map_zero, map_sum] at h1
  simp only [map_zsmul, restr_comp] at h1
  rw [Fin.sum_univ_succ] at h1
  have hz0 : (Fin.cons ω σ : Fin (n + 1 + 1 + 1) → ι) ∘ Fin.succAbove 0 = σ := by
    funext i; simp
  have hs : ∀ k : Fin (n + 1 + 1), (Fin.cons ω σ : Fin (n + 1 + 1 + 1) → ι) ∘ Fin.succAbove k.succ
      = Fin.cons ω (σ ∘ Fin.succAbove k) := by
    intro k; funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  have e0 : (F.map (homOfLE ((le_of_eq (fd_cechInter_cons 𝔘 ω σ).symm).trans
      (cechInter_le 𝔘 (Fin.cons ω σ) 0))).op).hom (c (Fin.cons ω σ ∘ Fin.succAbove 0))
      = (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) :=
    hgen _ _ _ hz0 _ _
  have hk : ∀ k : Fin (n + 1 + 1), (F.map (homOfLE ((le_of_eq (fd_cechInter_cons 𝔘 ω σ).symm).trans
      (cechInter_le 𝔘 (Fin.cons ω σ) k.succ))).op).hom (c (Fin.cons ω σ ∘ Fin.succAbove k.succ))
      = (F.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)).trans
          (le_of_eq (fd_cechInter_cons 𝔘 ω (σ ∘ Fin.succAbove k)).symm))).op).hom
          (c (Fin.cons ω (σ ∘ Fin.succAbove k))) :=
    fun k => hgen _ _ _ (hs k) _ _
  show ∑ k : Fin (n + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
        ((F.map (homOfLE (le_of_eq (fd_cechInter_cons 𝔘 ω (σ ∘ Fin.succAbove k)).symm)).op).hom
          (c (Fin.cons ω (σ ∘ Fin.succAbove k))))
      = (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ)
  simp only [restr_comp]
  simp only [e0, hk] at h1
  simp only [Fin.val_zero, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    pow_zero, one_smul] at h1 ⊢
  rw [add_neg_eq_zero] at h1
  exact h1.symm

theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimNW ι 𝔘 _hcov κ F hLeray ω
  have hker : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 2)) := hdim _
  have hcok : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hdimNW (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (fd_interior_frontier (𝔘 ω)) _
      (fun x hx => fd_coker_stalk_zero F (𝔘 ω) x (fd_not_frontier (𝔘 ω) x hx))
  have hA := pilot_ext_comp_surjective (unitPushRestrict F (𝔘 ω)) _ (n + 1) hcok hker
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := hA y
    obtain ⟨c, hc, hcx⟩ := hLeray x
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [fd_cechMap_cechD, hc, fd_cechMap_zero]
    obtain ⟨b, hb⟩ := fd_stepB F.1 𝔘 ω n c hc
    have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
    have hmap0 := fd_zero_of_eq κ (pushRestrict F (𝔘 ω))
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc' b hb.symm
    dsimp only at hx
    rw [← hx, ← hcx, ← hnat]
    exact hmap0
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
