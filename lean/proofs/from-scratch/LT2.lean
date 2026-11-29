import Mathlib

/-! Framing experiment, wave 2, team run LT2: assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem surj_aux : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G), Subsingleton (Sheaf.H (cokernel f) (n + 1)) → Subsingleton (Sheaf.H (kernel f) (n + 2)) → ∀ (y : Sheaf.H G (n + 1)), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero (n + 1)) = y := by
  intro X _ n F G f hQ hK y
  have hz1 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (Abelian.image.ι f)]
    simp [Abelian.image.fac, kernel.condition]
  have key : ∀ {W' : TopCat.Sheaf AddCommGrpCat.{u} X} (g' : W' ⟶ F),
      g' ≫ Abelian.factorThruImage f = 0 → g' ≫ f = 0 := by
    intro W' g' h
    have e : g' ≫ f = (g' ≫ Abelian.factorThruImage f) ≫ Abelian.image.ι f := by
      rw [Category.assoc, Abelian.image.fac]
    rw [e, h, zero_comp]
  have hlim : IsLimit (KernelFork.ofι (kernel.ι f) hz1) :=
    KernelFork.IsLimit.ofι (kernel.ι f) hz1 (fun g' h => kernel.lift f g' (key g' h))
      (fun g' h => kernel.lift_ι _ _ _) (by
        intro W' g' h m hm
        apply (cancel_mono (kernel.ι f)).1
        simp [hm])
  have hS1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz1).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz1) hlim) inferInstance inferInstance
  have hS2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  obtain ⟨x1, hx1⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 y (Subsingleton.elim _ _)
  obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 x1 (by omega : n + 1 + 1 = n + 2) (Subsingleton.elim _ _)
  dsimp only at hx1 hx2
  refine ⟨x2, ?_⟩
  rw [← hx1, ← hx2, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
end N1
theorem surj_aux : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G), Subsingleton (Sheaf.H (cokernel f) (n + 1)) → Subsingleton (Sheaf.H (kernel f) (n + 2)) → ∀ (y : Sheaf.H G (n + 1)), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero (n + 1)) = y
  := @N1.surj_aux
namespace N2
theorem aux_zero_of_terminal_addcommgrp (A : AddCommGrpCat.{u}) (h : Limits.IsTerminal A) (a : A) : a = 0 := by
  let f : ULift.{u} ℤ →+ (A : Type u) :=
    { toFun := fun x => x.down • a, map_zero' := by simp, map_add' := fun x y => by simp [add_smul] }
  let g : ULift.{u} ℤ →+ (A : Type u) :=
    { toFun := fun _ => 0, map_zero' := rfl, map_add' := fun _ _ => by simp }
  have h1 : (ConcreteCategory.ofHom f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A) = ConcreteCategory.ofHom g :=
    h.hom_ext _ _
  have h2 := congrArg (fun φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A => ConcreteCategory.hom φ (ULift.up 1)) h1
  simpa [f, g] using h2

theorem cokernel_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hepi : Epi (cokernel.π (unitPushRestrict F U)) := inferInstance
  have hloc : TopCat.Presheaf.IsLocallySurjective (cokernel.π (unitPushRestrict F U)).hom := by
    first
    | exact (TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr hepi
    | exact (TopCat.Sheaf.isLocallySurjective_iff_epi).mpr hepi
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp hloc x
  have hcomp : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
    congrArg (fun φ => φ.hom) (cokernel.condition (unitPushRestrict F U))
  have hcomp_stalk : (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (cokernel.π (unitPushRestrict F U)).hom = 0 := by
    rw [← Functor.map_comp, hcomp, Functor.map_zero]
  -- at points of U, the unit is surjective on stalks
  have hηsurj : x ∈ U → Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).hom) := by
    intro hxU g
    obtain ⟨V, m, t, ht⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 g
    have hxW : x ∈ V ⊓ U := ⟨m, hxU⟩
    let t' : F.1.obj (op (V ⊓ U)) := t
    refine ⟨(TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW) t', ?_⟩
    rw [← ht, TopCat.Presheaf.stalkFunctor_map_germ_apply]
    have key := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxW t
    first
    | exact key
    | (convert key using 3 <;> rfl)
  -- at points outside the closure of U, the stalk of j_* is zero
  have hGzero : x ∉ U → ∀ g : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x, g = 0 := by
    intro hxU g
    have hxC : x ∉ closure (U : Set X) := fun hcl => hx ⟨hcl, by rw [U.isOpen.interior_eq]; exact hxU⟩
    obtain ⟨V, m, t, ht⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 g
    have hCo : IsOpen ((closure (U : Set X))ᶜ) := isClosed_closure.isOpen_compl
    have hxW : x ∈ V ⊓ ⟨(closure (U : Set X))ᶜ, hCo⟩ := ⟨m, hxC⟩
    have hbot : (V ⊓ ⟨(closure (U : Set X))ᶜ, hCo⟩) ⊓ U = ⊥ := by
      ext y
      constructor
      · rintro ⟨⟨_, hC⟩, hyU⟩
        exact absurd (subset_closure hyU) hC
      · intro h
        exact absurd h (by simp)
    have hWV : V ⊓ ⟨(closure (U : Set X))ᶜ, hCo⟩ ≤ V := inf_le_left
    have hz : (pushRestrict F U).1.map (homOfLE hWV).op t = 0 :=
      aux_zero_of_terminal_addcommgrp _ (TopCat.Sheaf.isTerminalOfEqEmpty F hbot) _
    rw [← ht, ← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE hWV) x hxW t, hz, map_zero]
  have hz : ∀ a : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel (unitPushRestrict F U)).1 x, a = 0 := by
    intro a
    obtain ⟨g, rfl⟩ := hsurj a
    by_cases hxU : x ∈ U
    · obtain ⟨e, rfl⟩ := hηsurj hxU g
      have h := ConcreteCategory.congr_hom hcomp_stalk e
      rw [ConcreteCategory.comp_apply] at h
      first
      | exact h
      | simpa using h
    · rw [hGzero hxU g]
      exact map_zero _
  haveI : Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel (unitPushRestrict F U)).1 x) :=
    ⟨fun a b => (hz a).trans (hz b).symm⟩
  first
  | exact AddCommGrpCat.isZero_of_subsingleton _
  | exact isZero_of_subsingleton _
end N2
theorem cokernel_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.cokernel_unit_stalk_zero
namespace N3
theorem interior_frontier_open : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  apply Set.eq_empty_of_subset_empty
  intro x hx
  have hfr : frontier (U : Set X) ⊆ (U : Set X)ᶜ := by
    intro y hy hU
    exact hy.2 (by rw [U.isOpen.interior_eq]; exact hU)
  have h1 : x ∈ interior ((U : Set X)ᶜ) := interior_mono hfr hx
  rw [interior_compl] at h1
  exact h1 (frontier_subset_closure (interior_subset hx))
end N3
theorem interior_frontier_open : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N3.interior_frontier_open
namespace N4
theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι 𝔘 n F ω c hc
  have hle : ∀ {p : ℕ} (σ : Fin (p + 1) → ι), cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := by
    intro p σ
    unfold cechInter
    refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact inf_le_right
    | succ j => simp only [Fin.cons_succ]; exact inf_le_left.trans (iInf_le _ j)
  have Rcomp : ∀ {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.1.obj (op C)),
      (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x)
        = (F.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    show ((F.1.map (homOfLE h2).op ≫ F.1.map (homOfLE h1).op).hom) x = _
    rw [← F.1.map_comp]
    rfl
  have LemG : ∀ (s t : Fin (n + 2) → ι) (A : Opens X) (hA : A ≤ cechInter 𝔘 s) (hB : A ≤ cechInter 𝔘 t),
      s = t → (F.1.map (homOfLE hA).op).hom (c s) = (F.1.map (homOfLE hB).op).hom (c t) := by
    intro s t A hA hB h
    subst h
    rfl
  refine ⟨fun σ => (F.1.map (homOfLE (hle σ)).op).hom (c (Fin.cons ω σ)), ?_⟩
  funext τ
  have h0 : cechD F.1 𝔘 (n + 1) c (Fin.cons ω τ) = 0 := by rw [hc]; rfl
  simp only [cechD] at h0
  rw [Fin.sum_univ_succ] at h0
  have h1 := congrArg (fun x => (F.1.map (homOfLE (hle τ)).op).hom x) h0
  have e0 : Fin.cons ω τ ∘ Fin.succAbove 0 = τ := by
    funext j
    simp
  have eS : ∀ k : Fin (n + 2), Fin.cons ω τ ∘ (Fin.succ k).succAbove = Fin.cons ω (τ ∘ k.succAbove) := by
    intro k
    funext j
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp
  have hT0 : (F.1.map (homOfLE (hle τ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ) 0)).op).hom (c (Fin.cons ω τ ∘ Fin.succAbove 0)))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ) := by
    rw [Rcomp]
    exact LemG _ _ _ _ _ e0
  have hTk : ∀ k : Fin (n + 2), (F.1.map (homOfLE (hle τ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ) (Fin.succ k))).op).hom (c (Fin.cons ω τ ∘ (Fin.succ k).succAbove)))
      = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))).op).hom ((F.1.map (homOfLE (hle (τ ∘ k.succAbove))).op).hom (c (Fin.cons ω (τ ∘ k.succAbove)))) := by
    intro k
    rw [Rcomp, Rcomp]
    exact LemG _ _ _ _ _ (eS k)
  simp only [map_add, map_sum, map_zsmul, map_zero] at h1
  simp only [hT0, hTk] at h1
  show (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ) = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))).op).hom ((F.1.map (homOfLE (hle (τ ∘ k.succAbove))).op).hom (c (Fin.cons ω (τ ∘ k.succAbove))))
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib] at h1
  exact add_neg_eq_zero.mp h1
end N4
theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N4.cech_unit_coboundary
namespace N5
theorem succ_comm_aux {p : ℕ} (a : Fin (p + 3)) (b : Fin (p + 2)) (hab : (a : ℕ) ≤ (b : ℕ)) :
    (a.succAbove ∘ b.succAbove) =
      (b.succ.succAbove ∘ (⟨(a : ℕ), by have := b.isLt; omega⟩ : Fin (p + 2)).succAbove) := by
  funext i
  apply Fin.ext
  simp only [Function.comp, Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> simp_all <;> omega

theorem invol_sum_zero {A : Type*} [AddCommGroup A] (p : ℕ) (T : Fin (p + 3) → Fin (p + 2) → A)
    (hT : ∀ (a : Fin (p + 3)) (b : Fin (p + 2)) (hab : (a : ℕ) ≤ (b : ℕ)),
      T a b + T b.succ ⟨(a : ℕ), by have := b.isLt; omega⟩ = 0) :
    ∑ k, ∑ j, T k j = 0 := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution
    (fun q _ => if h : (q.1 : ℕ) ≤ (q.2 : ℕ)
      then (q.2.succ, (⟨(q.1 : ℕ), by have := q.2.isLt; omega⟩ : Fin (p + 2)))
      else (q.2.castSucc, (⟨(q.1 : ℕ) - 1, by have := q.1.isLt; omega⟩ : Fin (p + 2)))) ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ _
    by_cases h : (k : ℕ) ≤ (j : ℕ)
    · simp only [dif_pos h]
      exact hT k j h
    · simp only [dif_neg h]
      have hab : ((j.castSucc : Fin (p + 3)) : ℕ) ≤ ((⟨(k : ℕ) - 1, by have := k.isLt; omega⟩ : Fin (p + 2)) : ℕ) := by
        simp only [Fin.val_castSucc, Fin.val_mk]
        omega
      have h3 := hT j.castSucc ⟨(k : ℕ) - 1, by have := k.isLt; omega⟩ hab
      have e1 : (⟨(k : ℕ) - 1, by have := k.isLt; omega⟩ : Fin (p + 2)).succ = k :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_mk]; omega)
      have e2 : (⟨((j.castSucc : Fin (p + 3)) : ℕ), by have := j.isLt; omega⟩ : Fin (p + 2)) = j :=
        Fin.ext (by simp only [Fin.val_mk, Fin.val_castSucc])
      rw [e1, e2] at h3
      rw [add_comm]
      exact h3
  · rintro ⟨k, j⟩ _ _ heq
    by_cases h : (k : ℕ) ≤ (j : ℕ)
    · simp only [dif_pos h] at heq
      have h1 := congrArg (fun x : Fin (p + 3) × Fin (p + 2) => (x.1 : ℕ)) heq
      simp only [Fin.val_succ] at h1
      omega
    · simp only [dif_neg h] at heq
      have h1 := congrArg (fun x : Fin (p + 3) × Fin (p + 2) => (x.1 : ℕ)) heq
      simp only [Fin.val_castSucc] at h1
      omega
  · intro q _
    exact Finset.mem_univ _
  · rintro ⟨k, j⟩ _
    dsimp only
    split_ifs with h1 h2 h3 h4
    · exfalso
      have h5 : (j : ℕ) + 1 ≤ (k : ℕ) := h2
      omega
    · exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    · exact Prod.ext (Fin.ext (by simp only [Fin.val_succ, Fin.val_mk]; omega)) (Fin.ext (by simp))
    · exfalso
      have h5 : ¬ ((j : ℕ) ≤ (k : ℕ) - 1) := by assumption
      omega
theorem cechInter_le_comp' {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {m n : ℕ}
    (σ : Fin (n + 1) → ι) (φ : Fin (m + 1) → Fin (n + 1)) :
    cechInter U σ ≤ cechInter U (σ ∘ φ) := by
  unfold cechInter
  exact le_iInf fun i => iInf_le (fun j => U (σ j)) (φ i)

theorem res_res_aux {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (x : F.obj (op C)) :
    (F.map f.op).hom ((F.map g.op).hom x) = (F.map h.op).hom x := by
  have h1 : F.map (g.op ≫ f.op) = F.map g.op ≫ F.map f.op := F.map_comp g.op f.op
  have h2 : g.op ≫ f.op = h.op := Subsingleton.elim _ _
  rw [← h2, h1]
  rfl

theorem cechE_congr {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) {m n : ℕ} (σ : Fin (n + 1) → ι) (b : CechCochain F U m)
    (φ ψ : Fin (m + 1) → Fin (n + 1)) (h : φ = ψ) :
    (F.map (homOfLE (cechInter_le_comp' U σ φ)).op).hom (b (σ ∘ φ)) =
      (F.map (homOfLE (cechInter_le_comp' U σ ψ)).op).hom (b (σ ∘ ψ)) := by
  subst h
  rfl

theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0 := by
  intro X ι F 𝔘 p b
  funext σ
  rw [show ((0 : CechCochain F 𝔘 (p + 1 + 1)) σ) = 0 from rfl]
  have term : ∀ (k : Fin (p + 3)) (j : Fin (p + 2)),
      (F.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
          ((F.map (homOfLE (cechInter_le 𝔘 (σ ∘ k.succAbove) j)).op).hom
            (b ((σ ∘ k.succAbove) ∘ j.succAbove))) =
        (F.map (homOfLE (cechInter_le_comp' 𝔘 σ (k.succAbove ∘ j.succAbove))).op).hom
          (b (σ ∘ (k.succAbove ∘ j.succAbove))) :=
    fun k j => res_res_aux F _ _ _ _
  unfold cechD
  simp only [map_sum, map_zsmul, Finset.smul_sum, term]
  refine invol_sum_zero p _ ?_
  intro a b' hab
  dsimp only
  rw [← cechE_congr F 𝔘 σ b _ _ (succ_comm_aux a b' hab)]
  simp only [Fin.val_succ, Fin.val_mk]
  rw [smul_smul, smul_smul, ← add_smul]
  have hz : (-1 : ℤ) ^ (a : ℕ) * (-1) ^ (b' : ℕ) + (-1) ^ ((b' : ℕ) + 1) * (-1) ^ (a : ℕ) = 0 := by
    ring
  rw [hz, zero_smul]
end N5
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0
  := @N5.cechD_cechD
namespace N0















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimNW ι 𝔘 _ κ F hLeray ω
  have gen : ∀ (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0),
      (∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, d = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) →
      κ.map (pushRestrict F (𝔘 ω)) d hd = 0 := by
    rintro d hd ⟨b, rfl⟩
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b hd
  have hzero : ∀ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    obtain ⟨b, hb⟩ := cech_unit_coboundary 𝔘 n F ω c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [hb]
      exact cechD_cechD _ 𝔘 n b
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    exact gen _ hc' ⟨b, hb⟩
  have hsub : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := surj_aux n (unitPushRestrict F (𝔘 ω))
      (hdimNW (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier
        (interior_frontier_open (𝔘 ω)) _ (cokernel_unit_stalk_zero F (𝔘 ω)))
      (hdim (kernel (unitPushRestrict F (𝔘 ω)))) y
    rw [← hx]
    exact hzero x
  exact ⟨fun a b => (hsub a).trans (hsub b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
