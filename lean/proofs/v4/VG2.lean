import Mathlib

/-! v4 run VG2: assembled final proof of the full goal (pilot lemmas given).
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
theorem frontier_open_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext y
  constructor
  · intro hy
    exfalso
    have hf : y ∈ frontier (U : Set X) := interior_subset hy
    have hcl : y ∈ closure (U : Set X) := hf.1
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hcl (interior (frontier (U : Set X))) isOpen_interior hy
    have hzf : z ∈ frontier (U : Set X) := interior_subset hz1
    have hzU : z ∈ interior (U : Set X) := by
      rw [U.isOpen.interior_eq]
      exact hz2
    exact hzf.2 hzU
  · intro h
    exact False.elim h
end N1
theorem frontier_open_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (frontier (U : Set X)) = ∅
  := @N1.frontier_open_interior_empty
namespace N6
theorem sheafEpi_stalk_surjective : ∀ {X : TopCat.{u}} (G C : TopCat.Sheaf AddCommGrpCat.{u} X) (π : G ⟶ C) [Epi π] (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom)) := by
  intro X G C π hπ x
  have hls := (TopCat.Sheaf.isLocallySurjective_iff_epi π).mpr hπ
  rw [TopCat.Presheaf.isLocallySurjective_iff] at hls
  intro a
  obtain ⟨V, m, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq C.1 a
  obtain ⟨W, hWV, ⟨s, hs⟩, hxW⟩ := hls V t x m
  refine ⟨TopCat.Presheaf.germ G.1 W x hxW s, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hs]
  exact TopCat.Presheaf.germ_res_apply C.1 (homOfLE hWV) x hxW t
end N6
theorem sheafEpi_stalk_surjective : ∀ {X : TopCat.{u}} (G C : TopCat.Sheaf AddCommGrpCat.{u} X) (π : G ⟶ C) [Epi π] (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom))
  := @N6.sheafEpi_stalk_surjective
namespace N7
theorem unit_stalk_surjective_off_frontier : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro X F U x hx
  have hx' : x ∈ U ∨ x ∈ interior ((U : Set X)ᶜ) := by
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · right
      rw [U.isOpen.frontier_eq] at hx
      have hncl : x ∉ closure (U : Set X) := fun h => hx ⟨h, hxU⟩
      rw [interior_compl]
      exact hncl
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
  show Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitRestrictPush F.1 U)))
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
  · have hO : x ∈ interior ((U : Set X)ᶜ) := hx'.resolve_left hxU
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
end N7
theorem unit_stalk_surjective_off_frontier : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
  := @N7.unit_stalk_surjective_off_frontier
namespace N2






theorem cokernel_unit_stalk_zero_off_frontier : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hη := unit_stalk_surjective_off_frontier F U x hx
  have h0 : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
    congrArg (fun f => f.hom) (cokernel.condition (unitPushRestrict F U))
  have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 := by
    rw [← Functor.map_comp, h0, Functor.map_zero]
  refine @AddCommGrpCat.isZero_of_subsingleton _ (Subsingleton.intro (fun a b => ?_))
  obtain ⟨g, rfl⟩ := sheafEpi_stalk_surjective _ _ (cokernel.π (unitPushRestrict F U)) x a
  obtain ⟨f, rfl⟩ := hη g
  obtain ⟨g', rfl⟩ := sheafEpi_stalk_surjective _ _ (cokernel.π (unitPushRestrict F U)) x b
  obtain ⟨f', rfl⟩ := hη g'
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hcomp]
  rfl
end N2
theorem cokernel_unit_stalk_zero_off_frontier : ∀ {X : TopCat.{u}}
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.cokernel_unit_stalk_zero_off_frontier
namespace N3
theorem stepA_ext_unit_surjective : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (n : ℕ),
    Subsingleton (Sheaf.H (kernel (unitPushRestrict F U)) (n + 2)) →
    Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1)) →
    ∀ y : Sheaf.H (pushRestrict F U) (n + 1),
      ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = y := by
  intro X _ F U n hk hc y
  have hsurj := pilot_ext_comp_surjective (unitPushRestrict F U) _ (n + 1) hc hk
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨x, hx⟩
end N3
theorem stepA_ext_unit_surjective : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (n : ℕ),
    Subsingleton (Sheaf.H (kernel (unitPushRestrict F U)) (n + 2)) →
    Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1)) →
    ∀ y : Sheaf.H (pushRestrict F U) (n + 1),
      ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = y
  := @N3.stepA_ext_unit_surjective
namespace N4
theorem stepB_cochain_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c := by
  intro X ι 𝔘 ω F p c hc
  have hEq : ∀ (n : ℕ) (τ : Fin (n + 1) → ι), cechInter 𝔘 (Fin.cons ω τ : Fin (n + 1 + 1) → ι) = cechInter 𝔘 τ ⊓ 𝔘 ω := by
    intro n τ
    apply le_antisymm
    · unfold cechInter
      refine le_inf (le_iInf fun k => ?_) ?_
      · exact iInf_le (fun i => 𝔘 ((Fin.cons ω τ : Fin (n + 1 + 1) → ι) i)) k.succ
      · exact iInf_le (fun i => 𝔘 ((Fin.cons ω τ : Fin (n + 1 + 1) → ι) i)) 0
    · unfold cechInter
      refine le_iInf fun k => ?_
      refine Fin.cases ?_ (fun j => ?_) k
      · first | exact inf_le_right | simp
      · exact inf_le_left.trans (iInf_le (fun i => 𝔘 (τ i)) j)
  refine ⟨fun σ => (F.1.map (homOfLE (le_of_eq (hEq p σ).symm)).op).hom (c (Fin.cons ω σ)), ?_⟩
  have restr_comp : ∀ (A B C : Opens X) (h1 : A ≤ B) (h2 : B ≤ C) (x : F.1.obj (op C)),
      (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x) = (F.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    have e : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op := Subsingleton.elim _ _
    calc (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x)
        = (F.1.map (homOfLE h2).op ≫ F.1.map (homOfLE h1).op).hom x := rfl
      _ = (F.1.map ((homOfLE h2).op ≫ (homOfLE h1).op)).hom x := by rw [F.1.map_comp]
      _ = (F.1.map (homOfLE (h1.trans h2)).op).hom x := by rw [e]
  have hgen : ∀ (A : Opens X) (σ σ' : Fin (p + 1 + 1) → ι) (h : σ = σ') (h1 : A ≤ cechInter 𝔘 σ) (h2 : A ≤ cechInter 𝔘 σ'),
      (F.1.map (homOfLE h1).op).hom (c σ) = (F.1.map (homOfLE h2).op).hom (c σ') := by
    intro A σ σ' h h1 h2; subst h; rfl
  funext τ
  have hz0 : (Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) ∘ Fin.succAbove 0 = τ := by
    funext i; simp
  have hs : ∀ k : Fin (p + 1 + 1), (Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) ∘ Fin.succAbove k.succ = Fin.cons ω (τ ∘ Fin.succAbove k) := by
    intro k; funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.succ_succAbove_zero]
    · simp [Fin.succ_succAbove_succ]
  have e0 : (F.1.map (homOfLE ((le_of_eq (hEq (p + 1) τ).symm).trans (cechInter_le 𝔘 (Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) 0))).op).hom (c ((Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) ∘ Fin.succAbove 0)) = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ) :=
    hgen _ _ _ hz0 _ _
  have hk : ∀ k : Fin (p + 1 + 1), (F.1.map (homOfLE ((le_of_eq (hEq (p + 1) τ).symm).trans (cechInter_le 𝔘 (Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) k.succ))).op).hom (c ((Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) ∘ Fin.succAbove k.succ)) = (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k)).trans (le_of_eq (hEq p (τ ∘ Fin.succAbove k)).symm))).op).hom (c (Fin.cons ω (τ ∘ Fin.succAbove k))) :=
    fun k => hgen _ _ _ (hs k) _ _
  have h0 : ∑ k : Fin (p + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) k)).op).hom (c ((Fin.cons ω τ : Fin (p + 1 + 1 + 1) → ι) ∘ k.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω τ)
  have h1 := congrArg (F.1.map (homOfLE (le_of_eq (hEq (p + 1) τ).symm)).op).hom h0
  rw [map_zero, map_sum] at h1
  simp only [map_zsmul, restr_comp] at h1
  rw [Fin.sum_univ_succ] at h1
  simp only [e0, hk] at h1
  have hgoal : ∑ k : Fin (p + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))).op).hom ((F.1.map (homOfLE (le_of_eq (hEq p (τ ∘ Fin.succAbove k)).symm)).op).hom (c (Fin.cons ω (τ ∘ Fin.succAbove k)))) = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ) := by
    simp only [restr_comp]
    simp only [Fin.val_zero, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, pow_zero, one_smul] at h1 ⊢
    rw [add_neg_eq_zero] at h1
    exact h1.symm
  exact hgoal
end N4
theorem stepB_cochain_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)),
    cechD F.1 𝔘 (p + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p,
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c
  := @N4.stepB_cochain_coboundary
namespace N5
theorem vg2x_succAbove_val {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    (j.succAbove i).val = if i.val < j.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 <;> simp_all [Fin.lt_def] <;> omega

theorem vg2x_simplicial {n : ℕ} (j a : Fin (n + 2)) (k c : Fin (n + 1)) (i : Fin n)
    (h : (k.val < j.val ∧ a.val = k.val ∧ c.val + 1 = j.val) ∨
      (j.val ≤ k.val ∧ a.val = k.val + 1 ∧ c.val = j.val)) :
    j.succAbove (k.succAbove i) = a.succAbove (c.succAbove i) := by
  apply Fin.ext
  simp only [vg2x_succAbove_val]
  split_ifs <;> omega

theorem vg2x_restr_comp {X : TopCat.{u}} {F : TopCat.Presheaf AddCommGrpCat.{u} X}
    {Y1 Y2 Y3 : Opens X} (h1 : Y1 ≤ Y2) (h2 : Y2 ≤ Y3) (x : F.obj (op Y3)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
      = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op :=
    Subsingleton.elim _ _
  calc (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
      = (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x := rfl
    _ = (F.map ((homOfLE h2).op ≫ (homOfLE h1).op)).hom x := by rw [F.map_comp]
    _ = (F.map (homOfLE (h1.trans h2)).op).hom x := by rw [e]

theorem vg2x_key {X : TopCat.{u}} {ι : Type v} {F : TopCat.Presheaf AddCommGrpCat.{u} X}
    {𝔘 : ι → Opens X} {p : ℕ} (b : CechCochain F 𝔘 p) {Y : Opens X} {ψ ψ' : Fin (p + 1) → ι}
    (e : ψ = ψ') (h : Y ≤ cechInter 𝔘 ψ) (h' : Y ≤ cechInter 𝔘 ψ') :
    (F.map (homOfLE h).op).hom (b ψ) = (F.map (homOfLE h').op).hom (b ψ') := by
  subst e
  rfl

theorem vg2x_involution_sum {M : Type*} [AddCommGroup M] {n m : ℕ}
    (T : Fin (n + 1) × Fin m → M) (g : Fin (n + 1) × Fin m → Fin (n + 1) × Fin m)
    (hg : ∀ a, g (g a) = a) (hne : ∀ a, g a ≠ a) (hT : ∀ a, T a + T (g a) = 0) :
    ∑ a, T a = 0 :=
  Finset.sum_involution (fun a _ => g a) (fun a _ => hT a) (fun a _ _ => hne a)
    (fun a _ => Finset.mem_univ _) (fun a _ => hg a)

theorem vg2x_pair {X : TopCat.{u}} {ι : Type v} {F : TopCat.Presheaf AddCommGrpCat.{u} X}
    {𝔘 : ι → Opens X} {p : ℕ} (b : CechCochain F 𝔘 p) (τ : Fin (p + 1 + 1 + 1) → ι)
    (j j' : Fin (p + 1 + 1 + 1)) (k k' : Fin (p + 1 + 1))
    (h : (k.val < j.val ∧ j'.val = k.val ∧ k'.val + 1 = j.val) ∨
      (j.val ≤ k.val ∧ j'.val = k.val + 1 ∧ k'.val = j.val)) :
    ((-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (k : ℕ)) •
        (F.map (homOfLE (cechInter_le 𝔘 τ j)).op).hom
          ((F.map (homOfLE (cechInter_le 𝔘 (τ ∘ j.succAbove) k)).op).hom
            (b ((τ ∘ j.succAbove) ∘ k.succAbove)))
      + ((-1 : ℤ) ^ (j' : ℕ) * (-1 : ℤ) ^ (k' : ℕ)) •
        (F.map (homOfLE (cechInter_le 𝔘 τ j')).op).hom
          ((F.map (homOfLE (cechInter_le 𝔘 (τ ∘ j'.succAbove) k')).op).hom
            (b ((τ ∘ j'.succAbove) ∘ k'.succAbove))) = 0 := by
  have e : (τ ∘ j.succAbove) ∘ k.succAbove = (τ ∘ j'.succAbove) ∘ k'.succAbove := by
    funext i
    exact congrArg τ (vg2x_simplicial (n := p + 1) j j' k k' i h)
  have hX : (F.map (homOfLE ((cechInter_le 𝔘 τ j).trans
      (cechInter_le 𝔘 (τ ∘ j.succAbove) k))).op).hom (b ((τ ∘ j.succAbove) ∘ k.succAbove))
      = (F.map (homOfLE ((cechInter_le 𝔘 τ j').trans
      (cechInter_le 𝔘 (τ ∘ j'.succAbove) k'))).op).hom (b ((τ ∘ j'.succAbove) ∘ k'.succAbove)) :=
    vg2x_key b e _ _
  have hs : ((-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (k : ℕ))
      + ((-1 : ℤ) ^ (j' : ℕ) * (-1 : ℤ) ^ (k' : ℕ)) = 0 := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [h2, show (j : ℕ) = (k' : ℕ) + 1 by omega, pow_succ]
      ring
    · rw [h2, h3, pow_succ]
      ring
  rw [vg2x_restr_comp, vg2x_restr_comp, hX, ← add_smul, hs, zero_smul]

theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p),
    cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0 := by
  intro X ι F 𝔘 p b
  funext τ
  show ∑ j : Fin (p + 1 + 1 + 1), ((-1 : ℤ) ^ (j : ℕ)) •
      (F.map (homOfLE (cechInter_le 𝔘 τ j)).op).hom
        (∑ k : Fin (p + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
          (F.map (homOfLE (cechInter_le 𝔘 (τ ∘ j.succAbove) k)).op).hom
            (b ((τ ∘ j.succAbove) ∘ k.succAbove))) = 0
  simp only [map_sum, map_zsmul, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type']
  refine vg2x_involution_sum _
    (fun a => if h : a.2.val < a.1.val then
      ((⟨a.2.val, by have := a.2.isLt; omega⟩ : Fin (p + 1 + 1 + 1)),
        (⟨a.1.val - 1, by have := a.1.isLt; omega⟩ : Fin (p + 1 + 1)))
    else
      ((⟨a.2.val + 1, by have := a.2.isLt; omega⟩ : Fin (p + 1 + 1 + 1)),
        (⟨a.1.val, by have := a.1.isLt; have := a.2.isLt; omega⟩ : Fin (p + 1 + 1)))) ?_ ?_ ?_
  · rintro ⟨j, k⟩
    dsimp only
    by_cases h : k.val < j.val
    · rw [dif_pos h]
      dsimp only
      split_ifs with h2
      · exact absurd h2 (not_lt.mpr (by omega))
      · exact Prod.ext (Fin.ext (Nat.sub_add_cancel (by omega))) rfl
    · rw [dif_neg h]
      dsimp only
      rw [dif_pos (show (j : ℕ) < (k : ℕ) + 1 by omega)]
      exact Prod.ext (Fin.ext rfl) (Fin.ext (Nat.add_sub_cancel (k : ℕ) 1))
  · rintro ⟨j, k⟩
    dsimp only
    by_cases h : k.val < j.val
    · rw [dif_pos h]
      intro hc
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_mk] at hc
      omega
    · rw [dif_neg h]
      intro hc
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_mk] at hc
      omega
  · rintro ⟨j, k⟩
    dsimp only
    by_cases h : k.val < j.val
    · rw [dif_pos h]
      dsimp only
      exact vg2x_pair b τ j ⟨k.val, by have := k.isLt; omega⟩ k
        ⟨j.val - 1, by have := j.isLt; omega⟩
        (Or.inl ⟨h, rfl, by simp only [Fin.val_mk]; omega⟩)
    · rw [dif_neg h]
      dsimp only
      exact vg2x_pair b τ j ⟨k.val + 1, by have := k.isLt; omega⟩ k
        ⟨j.val, by have := k.isLt; have := j.isLt; omega⟩
        (Or.inr ⟨by omega, rfl, rfl⟩)
end N5
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p),
    cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0
  := @N5.cechD_cechD
namespace N0






























theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimNW ι 𝔘 hcov κ F hLeray ω
  have stepB_key : ∀ (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0),
      Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro c hc
    obtain ⟨b, hb⟩ := stepB_cochain_coboundary 𝔘 ω F n c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [← hb]; exact cechD_cechD _ 𝔘 n b
    have hz : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
        (h' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0),
        cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = c' → κ.map (pushRestrict F (𝔘 ω)) c' h' = 0 := by
      intro c' h' e
      subst e
      exact κ.map_coboundary _ b _
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    exact hz _ _ hb
  have hcok : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hdimNW (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (frontier_open_interior_empty _)
      (cokernel (unitPushRestrict F (𝔘 ω)))
      (fun x hx => cokernel_unit_stalk_zero_off_frontier F (𝔘 ω) x hx)
  refine ⟨fun y₁ y₂ => ?_⟩
  obtain ⟨x₁, rfl⟩ := stepA_ext_unit_surjective F (𝔘 ω) n (hdim _) hcok y₁
  obtain ⟨x₂, rfl⟩ := stepA_ext_unit_surjective F (𝔘 ω) n (hdim _) hcok y₂
  obtain ⟨c₁, hc₁, rfl⟩ := hLeray x₁
  obtain ⟨c₂, hc₂, rfl⟩ := hLeray x₂
  rw [stepB_key c₁ hc₁, stepB_key c₂ hc₂]
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
