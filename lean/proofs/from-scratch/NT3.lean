import Mathlib

/-! Framing experiment, wave 3 (no-framing framing), team run NT3: assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem abstract_surj : ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (Z A B : C) (f : A ⟶ B) (n : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) (n + 1)) → Subsingleton (Abelian.Ext Z (kernel f) (n + 2)) → ∀ (y : Abelian.Ext Z B (n + 1)), ∃ x : Abelian.Ext Z A (n + 1), x.comp (Abelian.Ext.mk₀ f) (add_zero (n + 1)) = y := by
  intro C _ _ _ Z A B f n h1 h2 y
  have hw1 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (Abelian.image.ι f)]
    simp [kernel.condition]
  have e : ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hw1 ≅
      ShortComplex.mk (kernel.ι f) (cokernel.π (kernel.ι f)) (cokernel.condition (kernel.ι f)) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso (Abelian.coimageImageComparison f)).symm
      (by simp) (by simp; apply (cancel_mono (Abelian.image.ι f)).1; simpa using Abelian.coimage_image_factorisation f)
  have hexS1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hw1).Exact :=
    ShortComplex.exact_of_iso e.symm (ShortComplex.exact_cokernel (kernel.ι f))
  have hS1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hw1).ShortExact :=
    ShortComplex.ShortExact.mk' hexS1 inferInstance inferInstance
  have hS2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition (cokernel.π f))).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  have hz : y.comp (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero (n + 1)) = 0 :=
    @Subsingleton.elim _ h1 _ _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS2 y hz
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS1 x₁ rfl (@Subsingleton.elim _ h2 _ _)
  refine ⟨x₂, ?_⟩
  have e2 : (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero 0) = Abelian.Ext.mk₀ f := by
    rw [Abelian.Ext.mk₀_comp_mk₀]
    exact congrArg Abelian.Ext.mk₀ (Abelian.image.fac f)
  calc x₂.comp (Abelian.Ext.mk₀ f) (add_zero (n + 1))
      = x₂.comp ((Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero 0)) (add_zero (n + 1)) :=
        congrArg (fun z => x₂.comp z (add_zero (n + 1))) e2.symm
    _ = (x₂.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero (n + 1))).comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero (n + 1)) := by rw [Abelian.Ext.comp_assoc] <;> simp
    _ = x₁.comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero (n + 1)) := by rw [hx₂]
    _ = y := hx₁
end N1
theorem abstract_surj : ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (Z A B : C) (f : A ⟶ B) (n : ℕ),
    Subsingleton (Abelian.Ext Z (cokernel f) (n + 1)) →
    Subsingleton (Abelian.Ext Z (kernel f) (n + 2)) →
    ∀ (y : Abelian.Ext Z B (n + 1)), ∃ x : Abelian.Ext Z A (n + 1), x.comp (Abelian.Ext.mk₀ f) (add_zero (n + 1)) = y
  := @N1.abstract_surj
namespace N2
theorem coker_stalk_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∉ frontier (U : Set X)) : IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  have aux : ∀ (A B : Opens X) (h1 : A ≤ B) (h2 : B ≤ A) (t : ToType (F.1.obj (op A))), ∃ f : ToType (F.1.obj (op B)), ConcreteCategory.hom (F.1.map (homOfLE h1).op) f = t := by
    intro A B h1 h2 t
    obtain rfl : B = A := le_antisymm h2 h1
    exact ⟨t, by simp⟩
  have hzeroF : ∀ A : Opens X, A = ⊥ → ∀ t : ToType (F.1.obj (op A)), t = 0 := by
    intro A hA t
    subst hA
    have hbot : (⊥ : Sieve (⊥ : Opens X)) ∈ (Opens.grothendieckTopology X) ⊥ :=
      (Opens.mem_grothendieckTopology X).2 (fun x hx => by simp at hx)
    have hT : IsTerminal (F.1.obj (op (⊥ : Opens X))) := Sheaf.isTerminalOfBotCover F ⊥ hbot
    have hsub := AddCommGrpCat.subsingleton_of_isZero hT.isZero
    exact Subsingleton.elim t 0
  have hloc : TopCat.Presheaf.IsLocallySurjective (cokernel.π (unitPushRestrict F U)).hom :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} (φ := cokernel.π (unitPushRestrict F U))).2 inferInstance
  have hqs := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (cokernel.π (unitPushRestrict F U)).hom).1 hloc x
  have hη0 : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 := by
    exact congrArg (fun φ => φ.hom) (cokernel.condition (unitPushRestrict F U))
  have hcomp0 : ∀ f : ToType (TopCat.Presheaf.stalk F.1 x), ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) f) = 0 := by
    intro f
    have h2 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 := by
      rw [← Functor.map_comp, hη0, Functor.map_zero]
    exact (ConcreteCategory.congr_hom h2 f).trans (by first | rfl | simp)
  have key : ∀ g : ToType (TopCat.Presheaf.stalk (pushRestrict F U).1 x), ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) g = 0 := by
    intro g
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 g
    by_cases hxU : x ∈ U
    · let Y : Opens X := V ⊓ U
      have hxY : x ∈ Y := ⟨hxV, hxU⟩
      obtain ⟨f, hf⟩ := aux (Y ⊓ U) Y inf_le_left (le_inf le_rfl inf_le_right) (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : Y ≤ V)).op) s)
      have e1 : ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV) s = ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 Y x hxY) f) := by
        rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : Y ≤ V)) x hxY s]
        have hk : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 Y x hxY) f) = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 Y x hxY) (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op Y)) f) :=
          ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ Y x hxY (unitPushRestrict F U).hom) f
        rw [hk, ← hf]
        rfl
      rw [e1]
      exact hcomp0 _
    · let W0 : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
      have hxW0 : x ∈ W0 := fun h => hx ⟨h, fun hi => hxU (interior_subset hi)⟩
      let W : Opens X := V ⊓ W0
      have hxW : x ∈ W := ⟨hxV, hxW0⟩
      have hWU : W ⊓ U = ⊥ := by
        refine le_antisymm (fun y hy => ?_) bot_le
        exact absurd (subset_closure hy.2) hy.1.2
      have hz : ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV) s = 0 := by
        rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W ≤ V)) x hxW s]
        have hW0 : ∀ t : ToType ((pushRestrict F U).1.obj (op W)), t = 0 := fun t => hzeroF (W ⊓ U) hWU t
        exact (congrArg (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 W x hxW)) (hW0 _)).trans (map_zero _)
      rw [hz]
      first | exact map_zero _ | exact AddMonoidHom.map_zero _ | simp
  have hsub : Subsingleton (ToType ((TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x))) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨g, hg⟩ := hqs a
    obtain ⟨g', hg'⟩ := hqs b
    rw [← hg, ← hg', key g, key g']
  haveI := hsub
  exact AddCommGrpCat.isZero_of_subsingleton _
end N2
theorem coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.coker_stalk_zero
namespace N3
theorem surj_sheaf : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (y : Sheaf.H (pushRestrict F U) (n + 1)), ∃ x : Sheaf.H F (n + 1), x.comp (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = y := by
  intro X _ n hdim hdimNW F U y
  have hint : interior (frontier (U : Set X)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hfr : x ∈ frontier (U : Set X) := interior_subset hx
    have hxcl : x ∈ closure (U : Set X) :=
      (show x ∈ closure (U : Set X) \ interior (U : Set X) from hfr).1
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hxcl _ isOpen_interior hx
    have hfy : y ∈ frontier (U : Set X) := interior_subset hy1
    apply (show y ∈ closure (U : Set X) \ interior (U : Set X) from hfy).2
    rw [U.isOpen.interior_eq]
    exact hy2
  have h1 := hdimNW (frontier (U : Set X)) isClosed_frontier hint (cokernel (unitPushRestrict F U)) (coker_stalk_zero F U)
  have h2 := hdim (kernel (unitPushRestrict F U))
  obtain ⟨x, hx⟩ := abstract_surj _ _ _ (unitPushRestrict F U) n h1 h2 y
  exact ⟨x, hx⟩
end N3
theorem surj_sheaf : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
    ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (y : Sheaf.H (pushRestrict F U) (n + 1)),
    ∃ x : Sheaf.H F (n + 1), x.comp (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = y
  := @N3.surj_sheaf
namespace N4
theorem cechMap_cocycle {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)) (hc : cechD F.1 𝔘 (p + 1) c = 0) : cechD (pushRestrict F U).1 𝔘 (p + 1) (cechMap (unitPushRestrict F U).hom 𝔘 (p + 1) c) = 0 := by
  have hcomp : ∀ (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X} (f : A ≤ B) (g : B ≤ C) (y : G.obj (op C)), (G.map (homOfLE f).op).hom ((G.map (homOfLE g).op).hom y) = (G.map (homOfLE (f.trans g)).op).hom y := by
    intro G A B C f g y
    have e : G.map (homOfLE (f.trans g)).op = G.map (homOfLE g).op ≫ G.map (homOfLE f).op := by
      rw [← G.map_comp]; rfl
    rw [e]; rfl
  have key : ∀ σ : Fin (p + 1 + 1 + 1) → ι, cechD (pushRestrict F U).1 𝔘 (p + 1) (cechMap (unitPushRestrict F U).hom 𝔘 (p + 1) c) σ = ((unitRestrictPush F.1 U).app (op (cechInter 𝔘 σ))).hom (cechD F.1 𝔘 (p + 1) c σ) := by
    intro σ
    simp only [cechD, cechMap, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [pushRestrict, restrictPush, unitPushRestrict, unitRestrictPush]
    erw [hcomp F.1]
    erw [hcomp F.1]
  funext σ
  rw [key σ, congrFun hc σ]
  exact map_zero _
end N4
theorem cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)),
    cechD F.1 𝔘 (p + 1) c = 0 →
    cechD (pushRestrict F U).1 𝔘 (p + 1) (cechMap (unitPushRestrict F U).hom 𝔘 (p + 1) c) = 0
  := @N4.cechMap_cocycle
namespace N5
lemma cn_res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) =
      (F.map (homOfLE (h1.trans h2)).op).hom x :=
  (congrArg (fun φ : F.obj (op C) ⟶ F.obj (op A) => φ.hom x)
    (F.map_comp (homOfLE h2).op (homOfLE h1).op)).symm

lemma cn_inj {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {S T : Opens X}
    (hST : S = T) (x y : F.obj (op T))
    (h : (F.map (homOfLE hST.le).op).hom x = (F.map (homOfLE hST.le).op).hom y) : x = y := by
  subst hST
  simpa using h

lemma cn_cons_eq {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) {p : ℕ} (ω : ι)
    (τ : Fin (p+1) → ι) :
    cechInter 𝔘 (Fin.cons ω τ : Fin (p+2) → ι) = cechInter 𝔘 τ ⊓ 𝔘 ω := by
  apply le_antisymm
  · refine le_inf (le_iInf fun i => iInf_le (fun k => 𝔘 ((Fin.cons ω τ : Fin (p+2) → ι) k)) i.succ) ?_
    exact iInf_le (fun k => 𝔘 ((Fin.cons ω τ : Fin (p+2) → ι) k)) 0
  · refine le_iInf fun k => ?_
    cases k using Fin.cases with
    | zero => exact inf_le_right
    | succ i => exact inf_le_left.trans (iInf_le (fun j => 𝔘 (τ j)) i)

lemma cn_cochain_eq {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {q : ℕ} {A : Opens X} {g g' : Fin (q+1) → ι} (hg : g = g')
    (h : A ≤ cechInter 𝔘 g) (h' : A ≤ cechInter 𝔘 g') (c : CechCochain F 𝔘 q) :
    (F.map (homOfLE h).op).hom (c g) = (F.map (homOfLE h').op).hom (c g') := by
  subst hg
  rfl

lemma cn_zero_of_cob {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ) (κ : CechComparison 𝔘 p)
    (G : TopCat.Sheaf AddCommGrpCat.{u} X) (x : CechCochain G.1 𝔘 (p+1))
    (hx : cechD G.1 𝔘 (p+1) x = 0) (b : CechCochain G.1 𝔘 p) (hb : x = cechD G.1 𝔘 p b) :
    κ.map G x hx = 0 := by
  subst hb
  exact κ.map_coboundary G b hx

def cn_b {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X)
    {p : ℕ} (ω : ι) (c : CechCochain F 𝔘 (p+1)) : CechCochain (restrictPush F (𝔘 ω)) 𝔘 p :=
  fun τ => (F.map (homOfLE (cn_cons_eq 𝔘 ω τ).symm.le).op).hom (c (Fin.cons ω τ : Fin (p+2) → ι))

lemma cn_cob {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (ω : ι) (c : CechCochain F 𝔘 (p+1))
    (hc : cechD F 𝔘 (p+1) c = 0) :
    cechD (restrictPush F (𝔘 ω)) 𝔘 p (cn_b F 𝔘 ω c) =
      cechMap (unitRestrictPush F (𝔘 ω)) 𝔘 (p+1) c := by
  funext σ
  refine cn_inj F (cn_cons_eq 𝔘 ω σ) _ _ ?_
  have hE : (∑ k : Fin (p+3), ((-1:ℤ)^(k:ℕ)) •
      (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (p+3) → ι) k)).op).hom
        (c ((Fin.cons ω σ : Fin (p+3) → ι) ∘ k.succAbove))) = 0 :=
    congrFun hc _
  rw [Fin.sum_univ_succ] at hE
  have hA : (Fin.cons ω σ : Fin (p+3) → ι) ∘ (0 : Fin (p+3)).succAbove = σ := by
    funext i
    simp
  have hB : ∀ i : Fin (p+2), (Fin.cons ω σ : Fin (p+3) → ι) ∘ (Fin.succ i : Fin (p+3)).succAbove =
      (Fin.cons ω (σ ∘ i.succAbove) : Fin (p+2) → ι) := by
    intro i
    funext k
    cases k using Fin.cases with
    | zero => simp
    | succ k' => simp [Fin.succ_succAbove_succ]
  have hA' : cechInter 𝔘 (Fin.cons ω σ : Fin (p+3) → ι) ≤ cechInter 𝔘 σ :=
    (cechInter_le 𝔘 (Fin.cons ω σ : Fin (p+3) → ι) 0).trans
      (le_of_eq (congrArg (cechInter 𝔘) hA))
  have hI : ∀ i : Fin (p+2), cechInter 𝔘 (Fin.cons ω σ : Fin (p+3) → ι) ≤
      cechInter 𝔘 (Fin.cons ω (σ ∘ i.succAbove) : Fin (p+2) → ι) :=
    fun i => (cechInter_le 𝔘 (Fin.cons ω σ : Fin (p+3) → ι) (Fin.succ i)).trans
      (le_of_eq (congrArg (cechInter 𝔘) (hB i)))
  have e0 := cn_cochain_eq F 𝔘 hA (cechInter_le 𝔘 (Fin.cons ω σ : Fin (p+3) → ι) 0) hA' c
  have eI := fun i : Fin (p+2) => cn_cochain_eq F 𝔘 (hB i)
    (cechInter_le 𝔘 (Fin.cons ω σ : Fin (p+3) → ι) (Fin.succ i)) (hI i) c
  simp only [e0, eI] at hE
  have LHSeq : (cechD (restrictPush F (𝔘 ω)) 𝔘 p (cn_b F 𝔘 ω c)) σ =
      ∑ j : Fin (p+2), ((-1:ℤ)^(j:ℕ)) •
        (F.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom
          ((F.map (homOfLE (cn_cons_eq 𝔘 ω (σ ∘ j.succAbove)).symm.le).op).hom
            (c (Fin.cons ω (σ ∘ j.succAbove) : Fin (p+2) → ι))) := rfl
  have RHSeq : cechMap (unitRestrictPush F (𝔘 ω)) 𝔘 (p+1) c σ =
      (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := rfl
  rw [LHSeq, RHSeq, map_sum]
  simp only [map_zsmul, cn_res_comp]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
    neg_smul, Finset.sum_neg_distrib] at hE
  exact (add_neg_eq_zero.mp hE).symm

theorem cech_null : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ) (κ : CechComparison 𝔘 p) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), (∃ ω, 𝔘 ω = U) → ∀ (c : CechCochain F.1 𝔘 (p + 1)) (hc : cechD F.1 𝔘 (p + 1) c = 0) (hc' : cechD (pushRestrict F U).1 𝔘 (p + 1) (cechMap (unitPushRestrict F U).hom 𝔘 (p + 1) c) = 0), κ.map (pushRestrict F U) (cechMap (unitPushRestrict F U).hom 𝔘 (p + 1) c) hc' = 0 := by
  intro X _ ι 𝔘 p κ F U hU c hc hc'
  obtain ⟨ω, rfl⟩ := hU
  exact cn_zero_of_cob 𝔘 p κ (pushRestrict F (𝔘 ω)) _ hc' (cn_b F.1 𝔘 ω c)
    (cn_cob F.1 𝔘 ω c hc).symm
end N5
theorem cech_null : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ) (κ : CechComparison 𝔘 p) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), (∃ ω, 𝔘 ω = U) →
    ∀ (c : CechCochain F.1 𝔘 (p + 1)) (hc : cechD F.1 𝔘 (p + 1) c = 0)
    (hc' : cechD (pushRestrict F U).1 𝔘 (p + 1) (cechMap (unitPushRestrict F U).hom 𝔘 (p + 1) c) = 0),
    κ.map (pushRestrict F U) (cechMap (unitPushRestrict F U).hom 𝔘 (p + 1) c) hc' = 0
  := @N5.cech_null
namespace N0




























theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimNW ι 𝔘 hcov κ F hLeray ω
  have key : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := surj_sheaf n hdim hdimNW F (𝔘 ω) y
    obtain ⟨c, hc, rfl⟩ := hLeray x
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc (cechMap_cocycle F (𝔘 ω) 𝔘 n c hc)]
    exact cech_null 𝔘 n κ F (𝔘 ω) ⟨ω, rfl⟩ c hc _
  exact ⟨fun a b => (key a).trans (key b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
