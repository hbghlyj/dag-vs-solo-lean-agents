import Mathlib

/-! Framing experiment, wave 2, team run FT2: assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem ft2x_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), Subsingleton (Sheaf.H (cokernel f) (n + 1)) → Subsingleton (Sheaf.H (kernel f) (n + 2)) → ∀ y : Sheaf.H B (n + 1), ∃ x : Sheaf.H A (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero (n + 1)) = y := by
  intro X _ n A B f hC hK y
  have hfm : Abelian.factorThruImage f ≫ Abelian.image.ι f = f := Abelian.image.fac f
  have hz1 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (Abelian.image.ι f), Category.assoc, hfm]
    simp
  have hz2 : Abelian.image.ι f ≫ cokernel.π f = 0 := kernel.condition (cokernel.π f)
  have ex1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz1).Exact := by
    apply ShortComplex.exact_of_f_is_kernel
    exact KernelFork.IsLimit.ofι (kernel.ι f) hz1
      (fun g' h' => kernel.lift f g' (by rw [← hfm, ← Category.assoc, h', zero_comp]))
      (fun g' h' => kernel.lift_ι f g' _)
      (fun g' h' m hm => (cancel_mono (kernel.ι f)).1 (by rw [kernel.lift_ι]; exact hm))
  have ex2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) hz2).Exact :=
    ShortComplex.exact_kernel (cokernel.π f)
  have hS1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz1).ShortExact :=
    ShortComplex.ShortExact.mk' ex1 inferInstance inferInstance
  have hS2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) hz2).ShortExact :=
    ShortComplex.ShortExact.mk' ex2 inferInstance inferInstance
  have h0 : Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero (n + 1)) = 0 :=
    Subsingleton.elim (α := Sheaf.H (cokernel f) (n + 1)) _ _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 y h0
  obtain ⟨x₀, hx₀⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 x₁ rfl
    (Subsingleton.elim (α := Sheaf.H (kernel f) (n + 2)) _ _)
  refine ⟨x₀, ?_⟩
  have hmk : (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero 0) = Abelian.Ext.mk₀ f := by
    rw [Abelian.Ext.mk₀_comp_mk₀, hfm]
  rw [← hx₀] at hx₁
  rw [← hx₁, Abelian.Ext.comp_assoc (a := n + 1) x₀ (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero (n + 1)) (add_zero 0) (by simp), hmk]
end N1
theorem ft2x_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B),
    Subsingleton (Sheaf.H (cokernel f) (n + 1)) → Subsingleton (Sheaf.H (kernel f) (n + 2)) →
    ∀ y : Sheaf.H B (n + 1), ∃ x : Sheaf.H A (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero (n + 1)) = y
  := @N1.ft2x_ext_surj
namespace N5
theorem ft2w_epi_stalk : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (π : F ⟶ G), Epi π → ∀ x : X, Function.Surjective ⇑(ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom)) := by
  intro X F G π hπ x
  have _hl : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) π.hom :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} π).2 hπ
  intro c
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.germ_exist G.1 c
  have hmem := CategoryTheory.Presheaf.IsLocallySurjective.imageSieve_mem (J := Opens.grothendieckTopology X) (f := π.hom) s
  obtain ⟨V, f, ⟨t', ht'⟩, hxV⟩ := (Opens.mem_grothendieckTopology X).1 hmem x hxU
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 V x hxV) t', ?_⟩
  have key : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom) (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 V x hxV) t')
      = ConcreteCategory.hom (TopCat.Presheaf.germ G.1 V x hxV) (ConcreteCategory.hom (π.hom.app (Opposite.op V)) t') :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ V x hxV π.hom) t'
  have key2 : ConcreteCategory.hom (TopCat.Presheaf.germ G.1 V x hxV) (ConcreteCategory.hom (G.1.map f.op) s)
      = ConcreteCategory.hom (TopCat.Presheaf.germ G.1 U x hxU) s :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res G.1 f x hxV) s
  rw [key, ht']
  exact key2
end N5
theorem ft2w_epi_stalk : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (π : F ⟶ G), Epi π → ∀ x : X, Function.Surjective ⇑(ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom))
  := @N5.ft2w_epi_stalk
namespace N6
theorem ft2w_unit_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective ⇑(ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro X F U x hxU g
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 g
  have hW : x ∈ V ⊓ U := ⟨hxV, hxU⟩
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hW) s, ?_⟩
  have key : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hW) s)
      = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hW) (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (Opposite.op (V ⊓ U))) s) :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hW (unitPushRestrict F U).hom) s
  have key2 : ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hW) (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) s)
      = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV) s :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW) s
  rw [key, ← key2]
  rfl
end N6
theorem ft2w_unit_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective ⇑(ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
  := @N6.ft2w_unit_stalk
namespace N7
theorem ft2w_push_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ interior (U : Set X)ᶜ → Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1) := by
  intro X F U x hx
  let O : Opens X := ⟨interior (U : Set X)ᶜ, isOpen_interior⟩
  have hOU : O ⊓ U = ⊥ := by
    apply TopologicalSpace.Opens.ext
    show interior (U : Set X)ᶜ ∩ (U : Set X) = ∅
    ext y
    constructor
    · intro hy
      exact absurd hy.2 (interior_subset hy.1)
    · intro h
      exact ((Set.mem_empty_iff_false y).mp h).elim
  have hbot : ∀ A : Opens X, A = ⊥ → Subsingleton (F.1.obj (Opposite.op A)) := fun A hA =>
    AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEqEmpty F hA).isZero
  have hW : ∀ W : Opens X, W ≤ O → Subsingleton ((pushRestrict F U).1.obj (Opposite.op W)) := by
    intro W hWO
    have h1 : W ⊓ U ≤ O ⊓ U := inf_le_inf_right U hWO
    rw [hOU] at h1
    exact hbot (W ⊓ U) (le_bot_iff.mp h1)
  constructor
  intro a b
  obtain ⟨V1, hV1, s1, rfl⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 a
  obtain ⟨V2, hV2, s2, rfl⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 b
  have hxW : x ∈ V1 ⊓ V2 ⊓ O := ⟨⟨hV1, hV2⟩, hx⟩
  have hWO : V1 ⊓ V2 ⊓ O ≤ O := inf_le_right
  have hWV1 : V1 ⊓ V2 ⊓ O ≤ V1 := le_trans inf_le_left inf_le_left
  have hWV2 : V1 ⊓ V2 ⊓ O ≤ V2 := le_trans inf_le_left inf_le_right
  have hsub := hW (V1 ⊓ V2 ⊓ O) hWO
  have e1 : ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V1 ⊓ V2 ⊓ O) x hxW) (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hWV1).op) s1)
      = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V1 x hV1) s1 :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE hWV1) x hxW) s1
  have e2 : ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V1 ⊓ V2 ⊓ O) x hxW) (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hWV2).op) s2)
      = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V2 x hV2) s2 :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE hWV2) x hxW) s2
  have hs : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hWV1).op) s1 = ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hWV2).op) s2 :=
    Subsingleton.elim _ _
  rw [← e1, ← e2, hs]
end N7
theorem ft2w_push_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ interior (U : Set X)ᶜ → Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1)
  := @N7.ft2w_push_stalk
namespace N2









theorem ft2x_stalk_cokernel : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hepi : Epi (cokernel.π (unitPushRestrict F U)) := inferInstance
  have hπ := ft2w_epi_stalk _ hepi x
  have hsub : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel (unitPushRestrict F U)).1) := by
    by_cases hxU : x ∈ (U : Set X)
    · have hη := ft2w_unit_stalk F U x hxU
      have h0' : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
        congrArg (fun f => f.hom) (cokernel.condition (unitPushRestrict F U))
      have hF : ∀ g, ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) g = 0 := by
        intro g
        obtain ⟨g', rfl⟩ := hη g
        have h3 : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) g' = 0 := by
          rw [← Functor.map_comp, h0', Functor.map_zero]
          rfl
        exact h3
      refine ⟨fun a b => ?_⟩
      obtain ⟨g, rfl⟩ := hπ a
      obtain ⟨h, rfl⟩ := hπ b
      rw [hF g, hF h]
    · have hx2 : x ∈ interior (U : Set X)ᶜ := by
        rw [interior_compl]
        intro hc
        exact hx (show x ∈ closure (U : Set X) \ interior (U : Set X) from ⟨hc, fun hi => hxU (interior_subset hi)⟩)
      have := ft2w_push_stalk F U x hx2
      exact Function.Surjective.subsingleton hπ
  show IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel (unitPushRestrict F U)).1)
  exact AddCommGrpCat.isZero_of_subsingleton _
end N2
theorem ft2x_stalk_cokernel : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.ft2x_stalk_cokernel
namespace N3
theorem ft2x_interior_frontier : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hcl : x ∈ closure (U : Set X) := frontier_subset_closure (interior_subset hx)
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hcl _ isOpen_interior hx
  have hy := interior_subset hyV
  rw [frontier, U.isOpen.interior_eq] at hy
  exact hy.2 hyU
end N3
theorem ft2x_interior_frontier : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N3.ft2x_interior_frontier
namespace N4
section Aux4
variable {X : TopCat.{u}} {ι : Type v}

theorem ft2x_nat {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (f : P ⟶ Q) {V W : (Opens X)ᵒᵖ}
    (g : V ⟶ W) (x : P.obj V) :
    (f.app W).hom ((P.map g).hom x) = (Q.map g).hom ((f.app V).hom x) :=
  congrArg (fun h => h.hom x) (f.naturality g)

theorem ft2x_res_comp (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (x : P.obj (op C)) :
    (P.map (homOfLE hAB).op).hom ((P.map (homOfLE hBC).op).hom x)
      = (P.map (homOfLE (hAB.trans hBC)).op).hom x := by
  show (P.map (homOfLE hAB).op).hom ((P.map (homOfLE hBC).op).hom x)
      = (P.map ((homOfLE hBC).op ≫ (homOfLE hAB).op)).hom x
  rw [P.map_comp]
  rfl

theorem ft2x_transport (P : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) {p : ℕ}
    (c : CechCochain P 𝔘 p) (A : Opens X) {τ₁ τ₂ : Fin (p + 1) → ι} (e : τ₁ = τ₂)
    (h₁ : A ≤ cechInter 𝔘 τ₁) (h₂ : A ≤ cechInter 𝔘 τ₂) :
    (P.map (homOfLE h₁).op).hom (c τ₁) = (P.map (homOfLE h₂).op).hom (c τ₂) := by
  subst e
  rfl

theorem ft2x_cechD_map {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (f : P ⟶ Q) (𝔘 : ι → Opens X)
    (p : ℕ) (c : CechCochain P 𝔘 p) :
    cechD Q 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD P 𝔘 p c) := by
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ft2x_nat]

theorem ft2x_cons_le_tail (𝔘 : ι → Opens X) (ω : ι) {n : ℕ} (σ : Fin (n + 2) → ι) :
    cechInter 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) ≤ cechInter 𝔘 σ := by
  unfold cechInter
  refine le_iInf fun k => ?_
  exact iInf_le (fun l : Fin (n + 3) => 𝔘 ((Fin.cons ω σ : Fin (n + 3) → ι) l)) k.succ

theorem ft2x_cons_sub (𝔘 : ι → Opens X) (ω : ι) {n : ℕ} (σ : Fin (n + 2) → ι) (j : Fin (n + 2)) :
    cechInter 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι)
      ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ j.succAbove) : Fin (n + 2) → ι) := by
  unfold cechInter
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => exact iInf_le (fun l : Fin (n + 3) => 𝔘 ((Fin.cons ω σ : Fin (n + 3) → ι) l)) 0
  | succ i =>
    exact iInf_le (fun l : Fin (n + 3) => 𝔘 ((Fin.cons ω σ : Fin (n + 3) → ι) l)) (j.succAbove i).succ

theorem ft2x_inf_le_cons (𝔘 : ι → Opens X) (ω : ι) {m : ℕ} (σ : Fin (m + 1) → ι) :
    cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (m + 2) → ι) := by
  unfold cechInter
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => exact inf_le_right
  | succ i => exact inf_le_left.trans (iInf_le (fun l : Fin (m + 1) => 𝔘 (σ l)) i)

theorem ft2x_succ_comp {n : ℕ} (σ : Fin (n + 2) → ι) (ω : ι) (i : Fin (n + 2)) :
    (Fin.cons ω σ : Fin (n + 3) → ι) ∘ i.succ.succAbove
      = (Fin.cons ω (σ ∘ i.succAbove) : Fin (n + 2) → ι) := by
  funext k
  induction k using Fin.cases with
  | zero => simp [Fin.succ_succAbove_zero]
  | succ k' => simp [Fin.succ_succAbove_succ]

theorem ft2x_expand (P : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ)
    (c : CechCochain P 𝔘 (n + 1)) (hc : cechD P 𝔘 (n + 1) c = 0) (ω : ι) (σ : Fin (n + 2) → ι) :
    (P.map (homOfLE (ft2x_cons_le_tail 𝔘 ω σ)).op).hom (c σ)
      = ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ))
          • (P.map (homOfLE (ft2x_cons_sub 𝔘 ω σ j)).op).hom
              (c (Fin.cons ω (σ ∘ j.succAbove) : Fin (n + 2) → ι)) := by
  have h0 : cechD P 𝔘 (n + 1) c (Fin.cons ω σ : Fin (n + 3) → ι) = 0 := by
    rw [hc]
    rfl
  have hc' : ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ))
      • (P.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) k)).op).hom
          (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ k.succAbove)) = 0 := h0
  rw [Fin.sum_univ_succ] at hc'
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib] at hc'
  have hT0 : (P.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
      (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove))
      = (P.map (homOfLE (ft2x_cons_le_tail 𝔘 ω σ)).op).hom (c σ) :=
    ft2x_transport P 𝔘 c _ (by funext i; first | rfl | simp) _ _
  have hS : ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ))
      • (P.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) i.succ)).op).hom
          (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ i.succ.succAbove))
      = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ))
          • (P.map (homOfLE (ft2x_cons_sub 𝔘 ω σ i)).op).hom
              (c (Fin.cons ω (σ ∘ i.succAbove) : Fin (n + 2) → ι)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun x => ((-1 : ℤ) ^ (i : ℕ)) • x) (ft2x_transport P 𝔘 c _ (ft2x_succ_comp σ ω i) _ _)
  rw [hT0, hS] at hc'
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hc')

end Aux4

theorem ft2x_cech_unit : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 ∧ ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι 𝔘 n F ω c hc
  refine ⟨?_, ?_⟩
  · rw [ft2x_cechD_map, hc]
    funext σ
    exact map_zero _
  · refine ⟨fun τ => (F.1.map (homOfLE (ft2x_inf_le_cons 𝔘 ω τ)).op).hom
        (c (Fin.cons ω τ : Fin (n + 2) → ι)), ?_⟩
    funext σ
    have E := ft2x_expand F.1 𝔘 n c hc ω σ
    have E2 := congrArg (fun x => (F.1.map (homOfLE (ft2x_inf_le_cons 𝔘 ω σ)).op).hom x) E
    simp only [map_sum, map_zsmul, ft2x_res_comp] at E2
    show (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ)
        = ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ))
            • (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom
                ((F.1.map (homOfLE (ft2x_inf_le_cons 𝔘 ω (σ ∘ j.succAbove))).op).hom
                  (c (Fin.cons ω (σ ∘ j.succAbove) : Fin (n + 2) → ι)))
    simp only [ft2x_res_comp]
    exact E2
end N4
theorem ft2x_cech_unit : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 ∧ ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N4.ft2x_cech_unit
namespace N0
















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hND ι 𝔘 _hcov κ F hLeray ω
  have hzero : ∀ (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0)
      (b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n),
      d = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) d hd = 0 := by
    intro d hd b e
    subst e
    exact κ.map_coboundary _ b hd
  have key : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    have hCo : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
      hND (frontier (𝔘 ω : Set X)) isClosed_frontier (ft2x_interior_frontier (𝔘 ω))
        (cokernel (unitPushRestrict F (𝔘 ω))) (ft2x_stalk_cokernel F (𝔘 ω))
    obtain ⟨x, hx⟩ := ft2x_ext_surj n (unitPushRestrict F (𝔘 ω)) hCo (hdim _) y
    obtain ⟨c, hc, hxc⟩ := hLeray x
    obtain ⟨hcoc, b, hb⟩ := ft2x_cech_unit 𝔘 n F ω c hc
    have hmn := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hcoc
    have hy : y = κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hcoc := by
      rw [← hx, hmn, hxc]
    rw [hy]
    exact hzero _ hcoc b hb
  exact ⟨fun a b => (key a).trans (key b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
