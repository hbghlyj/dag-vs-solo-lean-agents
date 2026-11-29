import Mathlib

/-! Effort round (high effort, true-record framing), team run HT4: assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem frontier_open_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  constructor
  · intro hx
    obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_interior.mp hx
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp (hVsub hxV).1 V hVopen hxV
    have hy := hVsub hyV
    have hyint : y ∈ interior (U : Set X) := by
      rw [U.isOpen.interior_eq]
      exact hyU
    exact absurd hyint hy.2
  · intro hx
    simp at hx
end N1
theorem frontier_open_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N1.frontier_open_interior_empty
namespace N2

theorem ext_surj_zero {C : Type u} [Category.{v} C] [Abelian C] {A B : C} (f : A ⟶ B) :
    kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
  rw [← cancel_mono (Abelian.image.ι f)]
  simp

theorem ext_surj_S1 {C : Type u} [Category.{v} C] [Abelian C] {A B : C} (f : A ⟶ B) :
    (ShortComplex.mk (kernel.ι (cokernel.π f)) (cokernel.π f) (kernel.condition _)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance

noncomputable def ext_surj_isLimit {C : Type u} [Category.{v} C] [Abelian C] {A B : C} (f : A ⟶ B) :
    IsLimit (KernelFork.ofι (kernel.ι f) (ext_surj_zero f)) :=
  Fork.IsLimit.mk _ (fun s => kernel.lift f s.ι (by
      calc s.ι ≫ f = s.ι ≫ Abelian.factorThruImage f ≫ Abelian.image.ι f := by rw [Abelian.image.fac]
        _ = 0 := by rw [← Category.assoc, KernelFork.condition, zero_comp]))
    (fun s => by simp)
    (fun s m hm => (cancel_mono (kernel.ι f)).1 (by rw [kernel.lift_ι]; exact hm))

theorem ext_surj_S2 {C : Type u} [Category.{v} C] [Abelian C] {A B : C} (f : A ⟶ B) :
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) (ext_surj_zero f)).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) (ext_surj_zero f)) (ext_surj_isLimit f))
    inferInstance inferInstance

theorem ext_comp_mk0_surjective : ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (Z A B : C) (f : A ⟶ B) (m : ℕ), (∀ y : Abelian.Ext Z (cokernel f) m, y = 0) → (∀ y : Abelian.Ext Z (kernel f) (m + 1), y = 0) → ∀ y : Abelian.Ext Z B m, ∃ x : Abelian.Ext Z A m, x.comp (Abelian.Ext.mk₀ f) (add_zero m) = y := by
  intro C _ _ _ Z A B f m hC hK y
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z (ext_surj_S1 f) y (hC _)
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ Z (ext_surj_S2 f) x₁ rfl (hK _)
  have key : Abelian.Ext.mk₀ f = (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  refine ⟨x₂, ?_⟩
  rw [key, ← Abelian.Ext.comp_assoc x₂ (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) (add_zero 0) ((add_zero (m + 0)).trans (add_zero m)), hx₂, hx₁]
end N2
theorem ext_comp_mk0_surjective : ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (Z A B : C) (f : A ⟶ B) (m : ℕ), (∀ y : Abelian.Ext Z (cokernel f) m, y = 0) → (∀ y : Abelian.Ext Z (kernel f) (m + 1), y = 0) → ∀ y : Abelian.Ext Z B m, ∃ x : Abelian.Ext Z A m, x.comp (Abelian.Ext.mk₀ f) (add_zero m) = y
  := @N2.ext_comp_mk0_surjective
namespace N3
theorem aux_restr_surj {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {a b : Opens X}
    (hab : a ≤ b) (hba : b ≤ a) (s : F.obj (op a)) :
    ∃ f : F.obj (op b), ConcreteCategory.hom (F.map (homOfLE hab).op) f = s := by
  have h : a = b := le_antisymm hab hba
  subst h
  refine ⟨s, ?_⟩
  rw [Subsingleton.elim (homOfLE hab) (𝟙 a)]
  simp

theorem aux_bot_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) {a : Opens X}
    (ha : a = ⊥) (s : F.1.obj (op a)) : s = 0 := by
  subst ha
  have hz : IsZero (F.1.obj (op ⊥)) := (TopCat.Sheaf.isTerminalOfEqEmpty F (U := ⊥) rfl).isZero
  let φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op ⊥) :=
    AddCommGrpCat.ofHom ((zmultiplesHom (F.1.obj (op ⊥)) s).comp AddEquiv.ulift.toAddMonoidHom)
  have h1 : φ = 0 := hz.eq_of_tgt _ _
  have h2 := ConcreteCategory.congr_hom h1 (ULift.up (1 : ℤ))
  have h4 : ConcreteCategory.hom φ (ULift.up (1 : ℤ)) = s := by
    show (1 : ℤ) • s = s
    exact one_zsmul s
  have h5 : ConcreteCategory.hom (0 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op ⊥))
      (ULift.up (1 : ℤ)) = 0 := rfl
  exact h4.symm.trans (h2.trans h5)

theorem germ_push_aux {X : TopCat.{u}} {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (φ : P ⟶ Q)
    (W : Opens X) (x : X) (hx : x ∈ W) (y : P.obj (op W)) :
    ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ)
        (ConcreteCategory.hom (P.germ W x hx) y)
      = ConcreteCategory.hom (Q.germ W x hx) (ConcreteCategory.hom (φ.app (op W)) y) := by
  have h := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ W x hx φ) y
  exact h

theorem stalk_cokernel_unitPushRestrict_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hcomp : unitPushRestrict F U ≫ cokernel.π (unitPushRestrict F U) = 0 := cokernel.condition _
  have hloc : CategoryTheory.Sheaf.IsLocallySurjective (cokernel.π (unitPushRestrict F U)) :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' (J := Opens.grothendieckTopology X) AddCommGrpCat _).2 inferInstance
  have hsurj : ∀ y : X, Function.Surjective
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map (cokernel.π (unitPushRestrict F U)).1)) :=
    fun y => (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).1 hloc y
  have hz : ∀ (W : Opens X) (f : F.1.obj (op W)),
      ConcreteCategory.hom ((cokernel.π (unitPushRestrict F U)).1.app (op W))
        (ConcreteCategory.hom ((unitPushRestrict F U).1.app (op W)) f) = 0 := by
    intro W f
    have h1 := congrArg (fun φ : F ⟶ cokernel (unitPushRestrict F U) =>
      ConcreteCategory.hom (φ.1.app (op W)) f) hcomp
    exact h1
  have hsub : ∀ t : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel (unitPushRestrict F U)).1 x,
      t = 0 := by
    intro t
    obtain ⟨g, hg⟩ := hsurj x t
    obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 g
    have hres : ∀ (W : Opens X) (hW : x ∈ W) (hWV : W ≤ V),
        ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 W x hW)
          (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hWV).op) s) = g := by
      intro W hW hWV
      rw [← hs]
      have h := ConcreteCategory.congr_hom
        (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE hWV) x hW) s
      rw [ConcreteCategory.comp_apply] at h
      exact h
    by_cases hxU : x ∈ U
    · have hW1 : x ∈ V ⊓ U := ⟨hxV, hxU⟩
      obtain ⟨f, hf⟩ := aux_restr_surj F.1 (a := (V ⊓ U) ⊓ U) (b := V ⊓ U) inf_le_left
        (le_inf le_rfl inf_le_right)
        (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) s)
      have hf' : ConcreteCategory.hom ((unitPushRestrict F U).1.app (op (V ⊓ U))) f
          = ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) s := hf
      rw [← hg, ← hres (V ⊓ U) hW1 inf_le_left, ← hf', germ_push_aux, hz, map_zero]
    · have hcl : x ∉ closure (U : Set X) := fun hc => hx ⟨hc, fun hi => hxU (interior_subset hi)⟩
      let W0 : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
      have hxW0 : x ∈ V ⊓ W0 := ⟨hxV, hcl⟩
      have hbot : (V ⊓ W0) ⊓ U = ⊥ := by
        ext y
        constructor
        · rintro ⟨⟨_, hyW0⟩, hyU⟩
          exact hyW0 (subset_closure hyU)
        · intro h
          simp at h
      have hsW : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ W0 ≤ V)).op) s
          = 0 :=
        aux_bot_zero F hbot _
      rw [← hg, ← hres (V ⊓ W0) hxW0 inf_le_left, hsW, map_zero]
      exact map_zero _
  have hsing : Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel (unitPushRestrict F U)).1 x) :=
    ⟨fun a b => (hsub a).trans (hsub b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N3
theorem stalk_cokernel_unitPushRestrict_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N3.stalk_cokernel_unitPushRestrict_isZero
namespace N4
theorem cechD_cechMap : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 (p + 1)), cechD G 𝔘 (p + 1) (cechMap f 𝔘 (p + 1) c) = cechMap f 𝔘 (p + 2) (cechD F 𝔘 (p + 1) c) := by
  intro X ι F G f 𝔘 p c
  funext σ
  simp only [cechD, cechMap]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul]
  congr 1
  exact (congrArg (fun φ => φ.hom (c (σ ∘ k.succAbove))) (f.naturality (homOfLE (cechInter_le 𝔘 σ k)).op)).symm
end N4
theorem cechD_cechMap : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 (p + 1)), cechD G 𝔘 (p + 1) (cechMap f 𝔘 (p + 1) c) = cechMap f 𝔘 (p + 2) (cechD F 𝔘 (p + 1) c)
  := @N4.cechD_cechMap
namespace N5
theorem cechD_eq_cechMap_unitPushRestrict : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  intro X ι F 𝔘 n ω c hc
  have hEq : ∀ {m : ℕ} (σ : Fin (m + 1) → ι), cechInter 𝔘 (Fin.cons ω σ) = cechInter 𝔘 σ ⊓ 𝔘 ω := by
    intro m σ
    apply le_antisymm
    · refine le_inf (le_iInf fun k => ?_) ?_
      · exact (iInf_le (fun j : Fin (m + 2) => 𝔘 ((Fin.cons ω σ : Fin (m + 2) → ι) j)) k.succ).trans (le_of_eq (by simp))
      · exact (iInf_le (fun j : Fin (m + 2) => 𝔘 ((Fin.cons ω σ : Fin (m + 2) → ι) j)) 0).trans (le_of_eq (by simp))
    · refine le_iInf fun j => ?_
      refine Fin.cases ?_ (fun k => ?_) j
      · exact inf_le_right.trans (le_of_eq (by simp))
      · exact inf_le_left.trans ((iInf_le (fun i : Fin (m + 1) => 𝔘 (σ i)) k).trans (le_of_eq (by simp)))
  have tr : ∀ (P : TopCat.Presheaf AddCommGrpCat.{u} X) {m : ℕ} (τ₁ τ₂ : Fin (m + 1) → ι) (h : τ₁ = τ₂) (c' : CechCochain P 𝔘 m) (A : Opens X) (hA₁ : A ≤ cechInter 𝔘 τ₁) (hA₂ : A ≤ cechInter 𝔘 τ₂), (P.map (homOfLE hA₁).op).hom (c' τ₁) = (P.map (homOfLE hA₂).op).hom (c' τ₂) := by
    intro P m τ₁ τ₂ h c' A hA₁ hA₂
    subst h
    rfl
  have res : ∀ (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X} (hAB : A ≤ B) (hBC : B ≤ C) (x : P.obj (op C)), (P.map (homOfLE hAB).op).hom ((P.map (homOfLE hBC).op).hom x) = (P.map (homOfLE (hAB.trans hBC)).op).hom x := by
    intro P A B C hAB hBC x
    change (P.map (homOfLE hBC).op ≫ P.map (homOfLE hAB).op).hom x = _
    rw [← P.map_comp]
    rfl
  have alg : ∀ {A : Type u} [AddCommGroup A] {m : ℕ} (T : A) (f : Fin m → A), T + ∑ i : Fin m, ((-1 : ℤ) ^ ((i : ℕ) + 1)) • f i = 0 → ∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ)) • f i = T := by
    intro A _ m T f h
    have hs : ∑ i : Fin m, ((-1 : ℤ) ^ ((i : ℕ) + 1)) • f i = -∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ)) • f i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [pow_succ, mul_neg_one, neg_smul]
    rw [hs, add_neg_eq_zero] at h
    exact h.symm
  have e0 : ∀ (σ : Fin (n + 2) → ι), (Fin.cons ω σ ∘ (0 : Fin (n + 1 + 2)).succAbove) = σ := by
    intro σ
    funext i
    simp [Fin.succAbove_zero]
  have e1 : ∀ (σ : Fin (n + 2) → ι) (k : Fin (n + 2)), (Fin.cons ω σ ∘ (Fin.succ k).succAbove) = Fin.cons ω (σ ∘ k.succAbove) := by
    intro σ k
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp [Fin.succ_succAbove_succ]
  refine ⟨fun σ => (F.1.map (homOfLE (hEq σ).ge).op).hom (c (Fin.cons ω σ)), ?_⟩
  funext σ
  have Hc : ∑ j : Fin (n + 1 + 2), ((-1 : ℤ) ^ (j : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) j)).op).hom (c (Fin.cons ω σ ∘ j.succAbove)) = 0 := congrFun hc (Fin.cons ω σ)
  rw [Fin.sum_univ_succ] at Hc
  have Hc2 := congrArg (fun y => (F.1.map (homOfLE (hEq σ).ge).op).hom y) Hc
  simp only [map_add, map_sum, map_zsmul, map_zero, Fin.val_zero, pow_zero, one_smul] at Hc2
  have key0 : (F.1.map (homOfLE (hEq σ).ge).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom (c (Fin.cons ω σ ∘ (0 : Fin (n + 1 + 2)).succAbove))) = ((unitPushRestrict F (𝔘 ω)).hom.app (op (cechInter 𝔘 σ))).hom (c σ) := by
    rw [tr F.1 (Fin.cons ω σ ∘ (0 : Fin (n + 1 + 2)).succAbove) σ (e0 σ) c (cechInter 𝔘 (Fin.cons ω σ)) (cechInter_le 𝔘 (Fin.cons ω σ) 0) ((hEq σ).le.trans inf_le_left)]
    rw [res F.1 (hEq σ).ge ((hEq σ).le.trans inf_le_left)]
    rfl
  have key : ∀ k : Fin (n + 2), ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom ((F.1.map (homOfLE (hEq (σ ∘ k.succAbove)).ge).op).hom (c (Fin.cons ω (σ ∘ k.succAbove)))) = (F.1.map (homOfLE (hEq σ).ge).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k.succ)).op).hom (c (Fin.cons ω σ ∘ k.succ.succAbove))) := by
    intro k
    have hA2 : cechInter 𝔘 (Fin.cons ω σ) ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ k.succAbove)) := by
      rw [hEq σ, hEq (σ ∘ k.succAbove)]
      exact inf_le_inf_right _ (cechInter_le 𝔘 σ k)
    rw [tr F.1 (Fin.cons ω σ ∘ k.succ.succAbove) (Fin.cons ω (σ ∘ k.succAbove)) (e1 σ k) c (cechInter 𝔘 (Fin.cons ω σ)) (cechInter_le 𝔘 (Fin.cons ω σ) k.succ) hA2]
    show (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom _ = _
    rw [res F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)) (hEq (σ ∘ k.succAbove)).ge, res F.1 (hEq σ).ge hA2]
  rw [key0] at Hc2
  have hfin := alg _ _ Hc2
  refine (Finset.sum_congr rfl (fun k _ => ?_)).trans hfin
  exact congrArg (fun y => ((-1 : ℤ) ^ (k : ℕ)) • y) (key k)
end N5
theorem cechD_eq_cechMap_unitPushRestrict : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
  := @N5.cechD_eq_cechMap_unitPushRestrict
namespace N0















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimNW ι 𝔘 hcov κ F hLeray ω
  have hC : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), ∃ x : Sheaf.H F (n + 1),
      x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = y := by
    intro y
    refine ext_comp_mk0_surjective _ F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) (n + 1) ?_ ?_ y
    · intro z
      have hsub := hdimNW (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier
        (frontier_open_interior_empty (𝔘 ω)) (cokernel (unitPushRestrict F (𝔘 ω)))
        (fun x hx => stalk_cokernel_unitPushRestrict_isZero F (𝔘 ω) x hx)
      exact Subsingleton.elim z 0
    · intro z
      have hsub := hdim (kernel (unitPushRestrict F (𝔘 ω)))
      exact Subsingleton.elim z 0
  have hB : ∀ x : Sheaf.H F (n + 1),
      x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [cechD_cechMap, hc]
      funext σ
      exact map_zero _
    obtain ⟨b, hb⟩ := cechD_eq_cechMap_unitPushRestrict F 𝔘 n ω c hc
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    revert hc'
    rw [← hb]
    intro hc''
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b hc''
  exact ⟨fun a b => by
    obtain ⟨x, rfl⟩ := hC a
    obtain ⟨x', rfl⟩ := hC b
    rw [hB x, hB x']⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
