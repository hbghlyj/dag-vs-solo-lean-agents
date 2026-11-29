import Mathlib

/-! Framing experiment, wave 2, solo run RS2: assembled final proof of the full goal from scratch (no pilot lemmas).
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

namespace N0
open CategoryTheory Limits Opposite

theorem stepA_surj {C : Type u} [Category.{v} C] [Abelian C] [HasExt C] (Z A B : C) (f : A ⟶ B) (n : ℕ)
    (hcoker : Subsingleton (Abelian.Ext Z (cokernel f) n))
    (hker : Subsingleton (Abelian.Ext Z (kernel f) (n + 1))) :
    ∀ x : Abelian.Ext Z B n, ∃ y : Abelian.Ext Z A n, y.comp (Abelian.Ext.mk₀ f) (add_zero n) = x := by
  intro x
  let S2 : ShortComplex C := ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
    (kernel.condition (cokernel.π f))
  have hS2 : S2.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  let S1 : ShortComplex C := ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
    (by rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, kernel.condition, zero_comp])
  have hlim : IsLimit (KernelFork.ofι (kernel.ι f) S1.zero) :=
    KernelFork.IsLimit.ofι _ _
      (fun {W'} g' eq' => kernel.lift f g'
        (by rw [← Abelian.image.fac f, ← Category.assoc, eq', zero_comp]))
      (fun g' eq' => kernel.lift_ι _ _ _)
      (fun g' eq' m hm => by
        rw [← cancel_mono (kernel.ι f), hm, kernel.lift_ι])
  have hS1ex : S1.Exact := ShortComplex.exact_of_f_is_kernel S1 hlim
  have hS1 : S1.ShortExact := ShortComplex.ShortExact.mk' hS1ex inferInstance inferInstance
  have hf : S1.g ≫ S2.f = f := Abelian.image.fac f
  have h0 : x.comp (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero n) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS2 x h0
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS1 x₁ rfl (Subsingleton.elim _ _)
  refine ⟨x₂, ?_⟩
  rw [← hx₁, ← hx₂]
  simp [hf]

theorem stepA_H {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G)
    (hcoker : Subsingleton (Sheaf.H (cokernel η) n))
    (hker : Subsingleton (Sheaf.H (kernel η) (n + 1))) :
    ∀ x : Sheaf.H G n, ∃ y : Sheaf.H F n, Abelian.Ext.comp y (Abelian.Ext.mk₀ η) (add_zero n) = x :=
  stepA_surj _ _ _ η n hcoker hker

theorem stalk_unit_surj {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hxU : x ∈ U)
    (g : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x) :
    ∃ f : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj F.1,
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom f = g := by
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.germ_exist _ g
  have hx' : x ∈ V ⊓ U := ⟨hxV, hxU⟩
  refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x hx' (s : F.1.obj (op (V ⊓ U))), ?_⟩
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hx' (unitPushRestrict F U).hom
    (s : F.1.obj (op (V ⊓ U)))).trans ?_
  exact TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hx' s

theorem stalk_push_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hx : x ∉ closure (U : Set X))
    (g : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x) : g = 0 := by
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.germ_exist _ g
  let N : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxN : x ∈ N := hx
  let W : Opens X := V ⊓ N
  have hxW : x ∈ W := ⟨hxV, hxN⟩
  have hWU : W ⊓ U = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro y hy
    exact absurd (subset_closure hy.2) hy.1.2
  have hterm : IsTerminal (F.1.obj (op (W ⊓ U))) := TopCat.Sheaf.isTerminalOfEqEmpty F hWU
  have hsub : Subsingleton (F.1.obj (op (W ⊓ U))) := AddCommGrpCat.subsingleton_of_isZero hterm.isZero
  have hsub' : Subsingleton ((pushRestrict F U).1.obj (op W)) := hsub
  have hzero : ∀ t : (pushRestrict F U).1.obj (op W), t = 0 := fun t => Subsingleton.elim t 0
  have hW := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W ≤ V)) x hxW s
  rw [← hW]
  rw [hzero ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ≤ V)).op s)]
  exact map_zero _

theorem stalk_quot_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (Q : TopCat.Sheaf AddCommGrpCat.{u} X) (p : pushRestrict F U ⟶ Q)
    (hcond : unitPushRestrict F U ≫ p = 0) (x : X)
    (hs : Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p.hom)))
    (hxU : x ∈ U ∨ x ∉ closure (U : Set X)) :
    Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) Q.1 x) := by
  have hc : (unitPushRestrict F U).hom ≫ p.hom = 0 := congrArg (fun φ => φ.hom) hcond
  have hz : ∀ q : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) Q.1 x, q = 0 := by
    intro q
    obtain ⟨g, rfl⟩ := hs q
    rcases hxU with hxU | hxc
    · obtain ⟨f, rfl⟩ := stalk_unit_surj F U x hxU g
      have h2 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p.hom = 0 := by
        rw [← Functor.map_comp, hc, Functor.map_zero]
      rw [← ConcreteCategory.comp_apply, h2]
      rfl
    · rw [stalk_push_zero F U x hxc g]
      exact map_zero _
  exact ⟨fun a b => by rw [hz a, hz b]⟩

theorem coker_stalk_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (Q : TopCat.Sheaf AddCommGrpCat.{u} X) (hQ : Q = cokernel (unitPushRestrict F U)) :
    ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) Q.1 x) := by
  subst hQ
  intro x hx
  have hpl := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
    (φ := cokernel.π (unitPushRestrict F U))).2 inferInstance
  have hs := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks
    (cokernel.π (unitPushRestrict F U)).hom).1 hpl x
  have hcases : x ∈ U ∨ x ∉ closure (U : Set X) := by
    by_cases h : x ∈ (U : Set X)
    · exact Or.inl h
    · exact Or.inr fun hc => hx (by rw [frontier]; exact ⟨hc, fun hi => h (interior_subset hi)⟩)
  haveI := stalk_quot_zero F U (cokernel (unitPushRestrict F U)) (cokernel.π (unitPushRestrict F U))
    (cokernel.condition (unitPushRestrict F U)) x hs hcases
  exact AddCommGrpCat.isZero_of_subsingleton _

theorem frontier_interior_empty {X : TopCat.{u}} (U : Opens X) :
    interior (frontier (U : Set X)) = ∅ := by
  rw [← frontier_compl]
  exact interior_frontier U.isOpen.isClosed_compl

theorem cechMap_zero {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) : cechMap f 𝔘 p 0 = 0 := by
  funext σ
  simp only [cechMap, Pi.zero_apply]
  exact map_zero _

theorem cechInter_cons {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {p : ℕ}
    (σ : Fin (p + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω σ : Fin (p + 2) → ι) = cechInter 𝔘 σ ⊓ 𝔘 ω := by
  unfold cechInter
  apply le_antisymm
  · exact le_inf (le_iInf fun k => iInf_le _ k.succ) (iInf_le _ 0)
  · refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => exact inf_le_right
    | succ j => exact inf_le_left.trans (iInf_le _ j)

theorem res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h : A ≤ B) (h' : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h).op).hom ((F.map (homOfLE h').op).hom x) =
      (F.map (homOfLE (h.trans h')).op).hom x := by
  rw [← AddCommGrpCat.comp_apply, ← F.map_comp]
  rfl

theorem nat_res {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G)
    {A B : Opens X} (h : A ≤ B) (x : F.obj (op B)) :
    (G.map (homOfLE h).op).hom ((f.app (op B)).hom x) =
      (f.app (op A)).hom ((F.map (homOfLE h).op).hom x) := by
  have := congrArg (fun φ => AddCommGrpCat.Hom.hom φ x) (f.naturality (homOfLE h).op)
  simpa using this.symm

theorem cechD_cechMap {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p) :
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  funext σ
  simp only [cechD, cechMap]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, nat_res]

theorem cochain_congr {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    {p : ℕ} (𝔘 : ι → Opens X) (c : CechCochain F 𝔘 p) {τ τ' : Fin (p + 1) → ι} (h : τ = τ')
    {A : Opens X} (hA : A ≤ cechInter 𝔘 τ) (hA' : A ≤ cechInter 𝔘 τ') :
    (F.map (homOfLE hA).op).hom (c τ) = (F.map (homOfLE hA').op).hom (c τ') := by
  subst h
  rfl

theorem fin_cons_comp_succ {ι : Type v} {n : ℕ} (ω : ι) (σ : Fin (n + 2) → ι) (j : Fin (n + 2)) :
    (Fin.cons ω σ : Fin (n + 3) → ι) ∘ j.succ.succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.succAbove_zero]
  · simp [Fin.succ_succAbove_succ]

theorem fin_cons_comp_zero {ι : Type v} {n : ℕ} (ω : ι) (σ : Fin (n + 2) → ι) :
    (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
  funext i
  simp [Fin.succAbove_zero]

theorem cech_homotopy {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X) (ω : ι)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1))
    (hc : cechD F.1 𝔘 (n + 1) c = 0) :
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  refine ⟨fun τ => (F.1.map (homOfLE (le_of_eq (cechInter_cons 𝔘 ω τ).symm)).op).hom
    (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hcoc := congrFun hc (Fin.cons ω σ)
  simp only [cechD, Pi.zero_apply] at hcoc
  rw [Fin.sum_univ_succ] at hcoc
  have hT := congrArg
    (fun x => (F.1.map (homOfLE (le_of_eq (cechInter_cons 𝔘 ω σ).symm)).op).hom x) hcoc
  simp only [map_add, map_sum, map_zsmul, map_zero] at hT
  have T0 : (F.1.map (homOfLE (le_of_eq (cechInter_cons 𝔘 ω σ).symm)).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove))) =
      (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [res_comp]
    exact cochain_congr F.1 𝔘 c (fin_cons_comp_zero ω σ) _ _
  have Tj : ∀ j : Fin (n + 2),
      (F.1.map (homOfLE (le_of_eq (cechInter_cons 𝔘 ω σ).symm)).op).hom
        ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j.succ)).op).hom
          (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ j.succ.succAbove))) =
      (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)).trans
          (le_of_eq (cechInter_cons 𝔘 ω (σ ∘ j.succAbove)).symm))).op).hom
        (c (Fin.cons ω (σ ∘ j.succAbove))) := by
    intro j
    rw [res_comp]
    exact cochain_congr F.1 𝔘 c (fin_cons_comp_succ ω σ j) _ _
  have hterm : ∀ k : Fin (n + 2),
      ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
        ((F.1.map (homOfLE (le_of_eq (cechInter_cons 𝔘 ω (σ ∘ k.succAbove)).symm)).op).hom
          (c (Fin.cons ω (σ ∘ k.succAbove)))) =
      (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)).trans
          (le_of_eq (cechInter_cons 𝔘 ω (σ ∘ k.succAbove)).symm))).op).hom
        (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    intro k
    show (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom _ = _
    rw [res_comp]
  have hz0 : (0 : CechCochain F.1 𝔘 (n + 2)) (Fin.cons ω σ) = 0 := rfl
  simp only [cechD, cechMap, unitPushRestrict, unitRestrictPush]
  simp only [hterm]
  simp only [T0, Tj, hz0, map_zero, Fin.val_succ, Fin.val_zero, pow_zero, one_smul, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib] at hT
  exact add_neg_eq_zero.mp hT

theorem map_congr {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v}
    {𝔘 : ι → Opens X} {n : ℕ} (κ : CechComparison 𝔘 n) (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (c1 c2 : CechCochain G.1 𝔘 (n + 1)) (h1 : cechD G.1 𝔘 (n + 1) c1 = 0)
    (h2 : cechD G.1 𝔘 (n + 1) c2 = 0) (e : c1 = c2) : κ.map G c1 h1 = κ.map G c2 h2 := by
  subst e
  rfl

theorem stepB {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v}
    (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι)
    (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) :
    Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [cechD_cechMap, hc, cechMap_zero]
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
  obtain ⟨b, hb⟩ := cech_homotopy n 𝔘 ω F c hc
  have hb' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) = 0 := by
    rw [← hb]
    exact hc'
  rw [map_congr κ (pushRestrict F (𝔘 ω)) _ _ hc' hb' hb]
  exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b hb'

theorem top_cohomology_pushRestrict_eq_zero :
    ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
    ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X),
    (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) →
    ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimNW ι 𝔘 hcov κ F hLeray ω
  have hcoker := hdimNW (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier
    (frontier_interior_empty (𝔘 ω)) (cokernel (unitPushRestrict F (𝔘 ω)))
    (coker_stalk_zero F (𝔘 ω) _ rfl)
  have hker := hdim (kernel (unitPushRestrict F (𝔘 ω)))
  have hsurj := stepA_H (n + 1) F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) hcoker hker
  have hz : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    obtain ⟨y, hy⟩ := hsurj x
    obtain ⟨c, hc, hκ⟩ := hLeray y
    rw [← hy, ← hκ]
    exact stepB n 𝔘 κ F ω c hc
  exact ⟨fun a b => by rw [hz a, hz b]⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
