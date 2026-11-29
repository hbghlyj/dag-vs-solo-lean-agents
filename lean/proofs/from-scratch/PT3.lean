import Mathlib

/-! Framing experiment, wave 3 (true-record + emotional-stimuli framing), team run PT3: assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem ext_mk0_surj_of_vanishing : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (Z : TopCat.Sheaf AddCommGrpCat.{u} X) (m : ℕ) {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), Subsingleton (Abelian.Ext Z (cokernel f) m) → Subsingleton (Abelian.Ext Z (kernel f) (m + 1)) → ∀ (y : Abelian.Ext Z B m), ∃ x : Abelian.Ext Z A m, x.comp (Abelian.Ext.mk₀ f) (add_zero m) = y := by
  intro X _ Z m A B f hcok hker y
  have key : ∀ (I : TopCat.Sheaf AddCommGrpCat.{u} X) (p : A ⟶ I) (i : I ⟶ B) [Epi p] [Mono i],
      p ≫ i = f → ∃ x : Abelian.Ext Z A m, x.comp (Abelian.Ext.mk₀ f) (add_zero m) = y := by
    intro I p i _ _ hpi
    subst hpi
    have hz1 : kernel.ι (p ≫ i) ≫ p = 0 := by
      apply (cancel_mono i).1
      rw [Category.assoc, kernel.condition, zero_comp]
    have hS1 : (ShortComplex.mk (kernel.ι (p ≫ i)) p hz1).ShortExact := by
      apply ShortComplex.ShortExact.mk'
      · rw [ShortComplex.exact_iff_image_eq_kernel, imageSubobject_mono]
        exact kernelSubobject_comp_mono p i
      · infer_instance
      · infer_instance
    have hz2 : i ≫ cokernel.π (p ≫ i) = 0 := by
      apply (cancel_epi p).1
      rw [← Category.assoc, cokernel.condition, comp_zero]
    have hcolim : IsColimit (CokernelCofork.ofπ (cokernel.π (p ≫ i)) hz2) :=
      CokernelCofork.IsColimit.ofπ (cokernel.π (p ≫ i)) hz2
        (fun g' eq' => cokernel.desc (p ≫ i) g' (by rw [Category.assoc, eq', comp_zero]))
        (fun g' eq' => cokernel.π_desc _ _ _)
        (fun g' eq' m hm => (cancel_epi (cokernel.π (p ≫ i))).1 (by rw [hm, cokernel.π_desc]))
    have hS2 : (ShortComplex.mk i (cokernel.π (p ≫ i)) hz2).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk i (cokernel.π (p ≫ i)) hz2) hcolim) inferInstance inferInstance
    have h1 : ∀ y' : Abelian.Ext Z I m, ∃ x₂ : Abelian.Ext Z A m,
        x₂.comp (Abelian.Ext.mk₀ p) (add_zero m) = y' := by
      intro y'
      obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS1 y' (rfl : m + 1 = m + 1) (hker.elim _ _)
      exact ⟨x₂, hx₂⟩
    have h2 : ∃ y₁ : Abelian.Ext Z I m, y₁.comp (Abelian.Ext.mk₀ i) (add_zero m) = y := by
      obtain ⟨y₁, hy₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS2 y (hcok.elim _ _)
      exact ⟨y₁, hy₁⟩
    obtain ⟨y₁, hy₁⟩ := h2
    obtain ⟨x, hx⟩ := h1 y₁
    refine ⟨x, ?_⟩
    rw [← hy₁, ← hx, Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀]
    all_goals rfl
  exact key (Abelian.image f) (Abelian.factorThruImage f) (Abelian.image.ι f) (Abelian.image.fac f)
end N1
theorem ext_mk0_surj_of_vanishing : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (Z : TopCat.Sheaf AddCommGrpCat.{u} X) (m : ℕ) {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), Subsingleton (Abelian.Ext Z (cokernel f) m) → Subsingleton (Abelian.Ext Z (kernel f) (m + 1)) → ∀ (y : Abelian.Ext Z B m), ∃ x : Abelian.Ext Z A m, x.comp (Abelian.Ext.mk₀ f) (add_zero m) = y
  := @N1.ext_mk0_surj_of_vanishing
namespace N2
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  constructor
  · intro hx
    obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_interior.1 hx
    have hF : x ∈ closure (U : Set X) ∧ x ∉ interior (U : Set X) := hVsub hxV
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hF.1 V hVopen hxV
    have hyF : y ∈ closure (U : Set X) ∧ y ∉ interior (U : Set X) := hVsub hyV
    exact hyF.2 (interior_maximal (subset_refl _) U.isOpen hyU)
  · intro hx
    simp at hx
end N2
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N2.frontier_interior_empty
namespace N11
theorem stalk_isZero_of_isZero_sheaf : ∀ {X : TopCat.{u}} (S : TopCat.Sheaf AddCommGrpCat.{u} X),
    IsZero S → ∀ x : X, IsZero (TopCat.Presheaf.stalk S.1 x) := by
  intro X S hS x
  exact CategoryTheory.Functor.map_isZero (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)
    (CategoryTheory.Functor.map_isZero (CategoryTheory.sheafToPresheaf _ _) hS)
end N11
theorem stalk_isZero_of_isZero_sheaf : ∀ {X : TopCat.{u}} (S : TopCat.Sheaf AddCommGrpCat.{u} X), IsZero S → ∀ x : X, IsZero (TopCat.Presheaf.stalk S.1 x)
  := @N11.stalk_isZero_of_isZero_sheaf
namespace N14
theorem sheaf_iso_toSheafify_aux {X : TopCat.{u}} (H : TopCat.Sheaf AddCommGrpCat.{u} X) :
    IsIso (CategoryTheory.toSheafify (Opens.grothendieckTopology X) H.1) :=
  CategoryTheory.isIso_toSheafify (Opens.grothendieckTopology X) H.2

theorem sheaf_cokernel_eq_sheafify : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G),
    Nonempty (((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (cokernel η.hom)) ≅ cokernel η) := by
  intro X _ F G η
  let e1 : ∀ H : TopCat.Sheaf AddCommGrpCat.{u} X,
      (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj H) ≅ H :=
    fun H => by
      haveI := sheaf_iso_toSheafify_aux H
      exact (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).preimageIso
        (asIso (CategoryTheory.toSheafify (Opens.grothendieckTopology X) H.1)).symm
  have hS : ∀ H : TopCat.Sheaf AddCommGrpCat.{u} X,
      (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map (e1 H).hom
        = @CategoryTheory.inv _ _ _ _ _ (sheaf_iso_toSheafify_aux H) := by
    intro H
    exact (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map_preimage _
  have hw : (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map η.hom
      ≫ (e1 G).hom = (e1 F).hom ≫ η := by
    apply (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map_injective
    rw [Functor.map_comp, Functor.map_comp, hS F, hS G]
    haveI := sheaf_iso_toSheafify_aux F
    haveI := sheaf_iso_toSheafify_aux G
    have hn : (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map η
        ≫ CategoryTheory.toSheafify (Opens.grothendieckTopology X) G.1
        = CategoryTheory.toSheafify (Opens.grothendieckTopology X) F.1
          ≫ CategoryTheory.sheafifyMap (Opens.grothendieckTopology X)
            ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map η) :=
      CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology X) _
    rw [IsIso.comp_inv_eq, Category.assoc, hn, IsIso.inv_hom_id_assoc]
    rfl
  have hcok : (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (cokernel η.hom) ≅ cokernel ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map η.hom) :=
    CategoryTheory.Limits.PreservesCokernel.iso _ η.hom
  have harrow : cokernel ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map η.hom)
      ≅ cokernel η :=
    CategoryTheory.Limits.cokernel.mapIso _ _ (e1 F) (e1 G) hw
  exact ⟨hcok ≪≫ harrow⟩
end N14
theorem sheaf_cokernel_eq_sheafify : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G),
    Nonempty (((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (cokernel η.hom)) ≅ cokernel η)
  := @N14.sheaf_cokernel_eq_sheafify
namespace N13






theorem stalk_cokernel_iso : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G) (x : X),
    Nonempty ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel η).1 ≅
      cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)) := by
  intro X _ F G η x
  obtain ⟨e⟩ := sheaf_cokernel_eq_sheafify F G η
  have hpres : (cokernel η).1 ≅ CategoryTheory.sheafify (Opens.grothendieckTopology X) (cokernel η.hom) :=
    ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapIso e).symm
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} (cokernel η.hom)
  exact ⟨((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso hpres).trans
    ((asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (cokernel η.hom)))).symm.trans
      (CategoryTheory.Limits.PreservesCokernel.iso (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) η.hom))⟩
end N13
theorem stalk_cokernel_iso : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G) (x : X), Nonempty ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel η).1 ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom))
  := @N13.stalk_cokernel_iso
namespace N12



theorem stalk_surj_of_isZero_stalk_cokernel : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G) (x : X), IsZero (TopCat.Presheaf.stalk (cokernel η).1 x) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)) := by
  intro X _ F G η x hz
  obtain ⟨e⟩ := stalk_cokernel_iso F G η x
  have hz' : IsZero (cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)) :=
    IsZero.of_iso hz e.symm
  have hepi := CategoryTheory.Preadditive.epi_of_isZero_cokernel _ hz'
  exact (AddCommGrpCat.epi_iff_surjective _).1 hepi
end N12
theorem stalk_surj_of_isZero_stalk_cokernel : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G) (x : X), IsZero (TopCat.Presheaf.stalk (cokernel η).1 x) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom))
  := @N12.stalk_surj_of_isZero_stalk_cokernel
namespace N9






theorem stalk_map_surjective_of_epi : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G), Epi η → ∀ x : X, Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)) := by
  intro X _ F G η hη x
  exact stalk_surj_of_isZero_stalk_cokernel F G η x (stalk_isZero_of_isZero_sheaf (cokernel η) (CategoryTheory.Limits.isZero_cokernel_of_epi η) x)
end N9
theorem stalk_map_surjective_of_epi : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G), Epi η → ∀ x : X, Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom))
  := @N9.stalk_map_surjective_of_epi
namespace N10
theorem stalk_map_zero_hom : ∀ {X : TopCat.{u}} (F G : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X),
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (0 : F ⟶ G) = 0 := by
  intro X F G x
  exact CategoryTheory.Functor.map_zero _ _ _
end N10
theorem stalk_map_zero_hom : ∀ {X : TopCat.{u}} (F G : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X), (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (0 : F ⟶ G) = 0
  := @N10.stalk_map_zero_hom
namespace N6






theorem cokernel_stalk_isZero_of_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G) (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)) → IsZero (TopCat.Presheaf.stalk (cokernel η).1 x) := by
  intro X _ F G η x hη
  have hπ := stalk_map_surjective_of_epi G (cokernel η) (cokernel.π η) inferInstance x
  have h0 : η.hom ≫ (cokernel.π η).hom = 0 :=
    congrArg (fun φ => φ.hom) (cokernel.condition η)
  have hcomp : ∀ f : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj F.1,
      ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).hom)
        (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom) f) = 0 := by
    intro f
    have hmap := congrArg (fun φ => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ) h0
    rw [Functor.map_comp, stalk_map_zero_hom] at hmap
    exact ConcreteCategory.congr_hom hmap f
  have key : ∀ a : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel η).1, a = 0 := by
    intro a
    obtain ⟨g, rfl⟩ := hπ a
    obtain ⟨f, rfl⟩ := hη g
    exact hcomp f
  exact @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => (key a).trans (key b).symm⟩
end N6
theorem cokernel_stalk_isZero_of_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G) (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)) → IsZero (TopCat.Presheaf.stalk (cokernel η).1 x)
  := @N6.cokernel_stalk_isZero_of_surj
namespace N7
theorem unit_stalk_surj_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro X F U x hxU y
  obtain ⟨V, m, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (x := x) (pushRestrict F U).1 y
  let W : Opens X := V ⊓ U
  have hxW : x ∈ W := ⟨m, hxU⟩
  refine ⟨(ConcreteCategory.hom (TopCat.Presheaf.germ F.1 W x hxW)) s, ?_⟩
  rw [← hs]
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW (unitPushRestrict F U).hom s]
  rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W ≤ V)) x hxW s]
  all_goals rfl
end N7
theorem unit_stalk_surj_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
  := @N7.unit_stalk_surj_of_mem
namespace N8
theorem unit_stalk_surj_of_not_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro X F U x hx y
  have hsub : ∀ W : Opens X, W ⊓ U = ⊥ → Subsingleton ((pushRestrict F U).1.obj (Opposite.op W)) := by
    intro W hW
    show Subsingleton (F.1.obj (Opposite.op (W ⊓ U)))
    rw [hW]
    exact AddCommGrpCat.subsingleton_of_isZero (IsTerminal.isZero F.isTerminalOfEmpty)
  obtain ⟨V, m, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (x := x) (pushRestrict F U).1 y
  let V' : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxW : x ∈ V' ⊓ V := ⟨hx, m⟩
  have hW : (V' ⊓ V) ⊓ U = ⊥ := by
    apply Opens.ext
    ext z
    constructor
    · rintro ⟨⟨hz1, _⟩, hz3⟩
      exact absurd (subset_closure hz3) hz1
    · intro hz
      simp at hz
  have hrestr := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_right : V' ⊓ V ≤ V)) x hxW s
  have hz0 : (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V' ⊓ V) x hxW))
      ((pushRestrict F U).1.map (homOfLE (inf_le_right : V' ⊓ V ≤ V)).op s) = 0 := by
    haveI := hsub (V' ⊓ V) hW
    have h' := Subsingleton.elim ((pushRestrict F U).1.map (homOfLE (inf_le_right : V' ⊓ V ≤ V)).op s)
      (0 : (pushRestrict F U).1.obj (Opposite.op (V' ⊓ V)))
    rw [h']
    exact map_zero _
  have hy0 : y = 0 := by
    rw [← hs, ← hrestr]
    exact hz0
  refine ⟨0, ?_⟩
  rw [map_zero]
  exact hy0.symm
end N8
theorem unit_stalk_surj_of_not_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
  := @N8.unit_stalk_surj_of_not_closure
namespace N3









theorem cokernel_unit_stalk_isZero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X _ F U x hx
  apply cokernel_stalk_isZero_of_surj
  by_cases hU : x ∈ U
  · exact unit_stalk_surj_of_mem F U x hU
  · apply unit_stalk_surj_of_not_closure F U x
    intro hc
    apply hx
    rw [frontier]
    refine ⟨hc, fun hi => hU ?_⟩
    rw [IsOpen.interior_eq U.isOpen] at hi
    exact hi
end N3
theorem cokernel_unit_stalk_isZero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N3.cokernel_unit_stalk_isZero
namespace N4
theorem cech_fin_id {p : ℕ} (a : Fin (p+3)) (b : Fin (p+2)) (k' : Fin (p+3)) (j' : Fin (p+2))
    (h : (a : ℕ) ≤ (b : ℕ)) (hk : (k' : ℕ) = (b : ℕ) + 1) (hj : (j' : ℕ) = (a : ℕ)) (x : Fin (p+1)) :
    a.succAbove (b.succAbove x) = k'.succAbove (j'.succAbove x) := by
  have := x.isLt
  apply Fin.ext
  unfold Fin.succAbove
  split_ifs with h1 h2 h3 h4 <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

theorem restr_comp_aux {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (y : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom y)
      = (F.map (homOfLE (h1.trans h2)).op).hom y := by
  show (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom y = _
  rw [← F.map_comp]
  rfl

theorem tr_restr {X : TopCat.{u}} {ι : Type*} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X)
    {p : ℕ} (b : CechCochain F 𝔘 p) (A : Opens X) (τ τ' : Fin (p+1) → ι) (hτ : τ = τ')
    (h : A ≤ cechInter 𝔘 τ) (h' : A ≤ cechInter 𝔘 τ') :
    (F.map (homOfLE h).op).hom (b τ) = (F.map (homOfLE h').op).hom (b τ') := by
  subst hτ
  rfl

theorem alt_sum_zero {V : Type*} [AddCommGroup V] (p : ℕ) (g : Fin (p+3) → Fin (p+2) → V)
    (hg : ∀ (a : Fin (p+3)) (b : Fin (p+2)) (k' : Fin (p+3)) (j' : Fin (p+2)),
      (a : ℕ) ≤ (b : ℕ) → (k' : ℕ) = (b : ℕ) + 1 → (j' : ℕ) = (a : ℕ) → g a b = g k' j') :
    ∑ k : Fin (p+3), ∑ j : Fin (p+2), ((-1 : ℤ) ^ (k : ℕ) * (-1) ^ (j : ℕ)) • g k j = 0 := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution
    (fun a _ => if h : (a.1 : ℕ) ≤ (a.2 : ℕ) then
        ((⟨(a.2 : ℕ) + 1, by have := a.2.isLt; omega⟩ : Fin (p+3)),
          (⟨(a.1 : ℕ), by have := a.2.isLt; omega⟩ : Fin (p+2)))
      else
        ((⟨(a.2 : ℕ), by have := a.2.isLt; omega⟩ : Fin (p+3)),
          (⟨(a.1 : ℕ) - 1, by have := a.1.isLt; omega⟩ : Fin (p+2)))) ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ _
    have hk := k.isLt
    have hj := j.isLt
    dsimp only
    by_cases h : (k : ℕ) ≤ (j : ℕ)
    · rw [dif_pos h]
      dsimp only
      rw [hg k j ⟨(j : ℕ) + 1, by omega⟩ ⟨(k : ℕ), by omega⟩ h rfl rfl]
      have hc : ((-1 : ℤ) ^ (k : ℕ) * (-1) ^ (j : ℕ)) + ((-1 : ℤ) ^ ((j : ℕ) + 1) * (-1) ^ (k : ℕ)) = 0 := by
        ring
      rw [← add_smul, hc, zero_smul]
    · rw [dif_neg h]
      dsimp only
      have e := hg ⟨(j : ℕ), by omega⟩ ⟨(k : ℕ) - 1, by omega⟩ k j (by simp only [Fin.val_mk]; omega)
        (by simp only [Fin.val_mk]; omega) rfl
      rw [← e]
      have hc : ((-1 : ℤ) ^ (k : ℕ) * (-1) ^ (j : ℕ)) + ((-1 : ℤ) ^ (j : ℕ) * (-1) ^ ((k : ℕ) - 1)) = 0 := by
        obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 1 := ⟨(k : ℕ) - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel]
        ring
      rw [← add_smul, hc, zero_smul]
  · rintro ⟨k, j⟩ _ _ hq
    have hk := k.isLt
    have hj := j.isLt
    dsimp only at hq
    by_cases h : (k : ℕ) ≤ (j : ℕ)
    · rw [dif_pos h] at hq
      simp only [Prod.mk.injEq] at hq
      obtain ⟨h1, _⟩ := hq
      have e1 := congrArg Fin.val h1
      dsimp only at e1
      omega
    · rw [dif_neg h] at hq
      simp only [Prod.mk.injEq] at hq
      obtain ⟨h1, _⟩ := hq
      have e1 := congrArg Fin.val h1
      dsimp only at e1
      omega
  · intro _ _
    exact Finset.mem_univ _
  · rintro ⟨k, j⟩ _
    have hk := k.isLt
    have hj := j.isLt
    dsimp only
    by_cases h : (k : ℕ) ≤ (j : ℕ)
    · have h2 : ¬ ((j : ℕ) + 1 ≤ (k : ℕ)) := by omega
      rw [dif_pos h]
      dsimp only
      rw [dif_neg h2]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;> omega
    · have h2 : (j : ℕ) ≤ (k : ℕ) - 1 := by omega
      rw [dif_neg h]
      dsimp only
      rw [dif_pos h2]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;> omega

theorem cechD_comp_cechD {X : TopCat.{u}} {ι : Type*} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p) :
    cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0 := by
  funext σ
  unfold cechD
  simp only [map_sum, map_zsmul, Finset.smul_sum, smul_smul, Pi.zero_apply, restr_comp_aux]
  refine alt_sum_zero (V := F.obj (op (cechInter 𝔘 σ))) p
    (fun k j => (F.map (homOfLE ((cechInter_le 𝔘 σ k).trans (cechInter_le 𝔘 (σ ∘ k.succAbove) j))).op).hom
      (b (σ ∘ k.succAbove ∘ j.succAbove))) ?_
  intro a bb k' j' h hk hj
  exact tr_restr F 𝔘 b (cechInter 𝔘 σ) (σ ∘ a.succAbove ∘ bb.succAbove) (σ ∘ k'.succAbove ∘ j'.succAbove)
    (funext fun x => congrArg σ (cech_fin_id a bb k' j' h hk hj x)) _ _
end N4
theorem cechD_comp_cechD : ∀ {X : TopCat.{u}} {ι : Type*} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0
  := @N4.cechD_comp_cechD
namespace N5
theorem cechInter_cons_eq' {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {p : ℕ} (ω : ι)
    (σ : Fin (p + 1) → ι) :
    cechInter U (Fin.cons ω σ : Fin (p + 2) → ι) = cechInter U σ ⊓ U ω := by
  unfold cechInter
  apply le_antisymm
  · exact le_inf (le_iInf fun k => iInf_le _ k.succ) (iInf_le _ 0)
  · refine le_iInf fun k => ?_
    refine Fin.cases ?_ (fun i => ?_) k
    · exact inf_le_right
    · exact inf_le_left.trans (iInf_le _ i)

theorem cons_comp_succAbove_succ' {ι : Type v} {p : ℕ} (ω : ι) (τ : Fin (p + 2) → ι)
    (k : Fin (p + 2)) :
    (Fin.cons ω τ : Fin (p + 3) → ι) ∘ k.succ.succAbove = Fin.cons ω (τ ∘ k.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem cons_comp_succAbove_zero' {ι : Type v} {p : ℕ} (ω : ι) (τ : Fin (p + 2) → ι) :
    (Fin.cons ω τ : Fin (p + 3) → ι) ∘ (0 : Fin (p + 3)).succAbove = τ := by
  funext i
  simp

theorem presheaf_map_cast' {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {q : ℕ} (T : Opens X) (c : CechCochain F 𝔘 q) (σ σ' : Fin (q + 1) → ι)
    (hσ : σ = σ') (h1 : T ≤ cechInter 𝔘 σ) (h2 : T ≤ cechInter 𝔘 σ') :
    (F.map (homOfLE h1).op).hom (c σ) = (F.map (homOfLE h2).op).hom (c σ') := by
  subst hσ
  rfl

theorem presheaf_res_comp' {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    {A B C : Opens X} (f : A ≤ B) (g : B ≤ C) (h : A ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE f).op).hom ((F.map (homOfLE g).op).hom x) = (F.map (homOfLE h).op).hom x := by
  have : F.map (homOfLE g).op ≫ F.map (homOfLE f).op = F.map (homOfLE h).op := by
    rw [← F.map_comp]
    rfl
  exact congrArg (fun φ => φ.hom x) this

theorem alg_final' {M : Type*} [AddCommGroup M] {n : ℕ} (x0 : M) (x : Fin n → M)
    (h : x0 + ∑ k : Fin n, ((-1 : ℤ) ^ ((k : ℕ) + 1)) • x k = 0) :
    ∑ k : Fin n, ((-1 : ℤ) ^ (k : ℕ)) • x k = x0 := by
  have hneg : ∑ k : Fin n, ((-1 : ℤ) ^ ((k : ℕ) + 1)) • x k
      = -∑ k : Fin n, ((-1 : ℤ) ^ (k : ℕ)) • x k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ, mul_neg_one, neg_smul]
  rw [hneg, add_neg_eq_zero] at h
  exact h.symm

theorem cech_cocycle_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c := by
  intro X ι F 𝔘 ω p c hc
  refine ⟨fun σ => (F.1.map (homOfLE (le_of_eq (cechInter_cons_eq' 𝔘 ω σ).symm)).op).hom (c (Fin.cons ω σ)), ?_⟩
  funext τ
  have hcyc : ∑ j : Fin (p + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ : Fin (p + 3) → ι) j)).op).hom
        (c ((Fin.cons ω τ : Fin (p + 3) → ι) ∘ j.succAbove)) = 0 := congrFun hc (Fin.cons ω τ)
  have hTle : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (p + 3) → ι) :=
    le_of_eq (cechInter_cons_eq' 𝔘 ω τ).symm
  have hrho : ∀ j : Fin (p + 3),
      (F.1.map (homOfLE hTle).op).hom
        ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ : Fin (p + 3) → ι) j)).op).hom
          (c ((Fin.cons ω τ : Fin (p + 3) → ι) ∘ j.succAbove)))
      = (F.1.map (homOfLE (hTle.trans (cechInter_le 𝔘 (Fin.cons ω τ : Fin (p + 3) → ι) j))).op).hom
          (c ((Fin.cons ω τ : Fin (p + 3) → ι) ∘ j.succAbove)) :=
    fun j => presheaf_res_comp' F.1 hTle _ _ _
  have hTk : ∀ k : Fin (p + 2), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (τ ∘ k.succAbove) : Fin (p + 2) → ι) := by
    intro k
    rw [cechInter_cons_eq']
    exact inf_le_inf_right _ (cechInter_le 𝔘 τ k)
  have hcanon_succ : ∀ k : Fin (p + 2),
      (F.1.map (homOfLE (hTle.trans (cechInter_le 𝔘 (Fin.cons ω τ : Fin (p + 3) → ι) k.succ))).op).hom
          (c ((Fin.cons ω τ : Fin (p + 3) → ι) ∘ k.succ.succAbove))
      = (F.1.map (homOfLE (hTk k)).op).hom (c (Fin.cons ω (τ ∘ k.succAbove))) :=
    fun k => presheaf_map_cast' F.1 𝔘 _ c _ _ (cons_comp_succAbove_succ' ω τ k) _ _
  have hcanon_zero :
      (F.1.map (homOfLE (hTle.trans (cechInter_le 𝔘 (Fin.cons ω τ : Fin (p + 3) → ι) 0))).op).hom
          (c ((Fin.cons ω τ : Fin (p + 3) → ι) ∘ (0 : Fin (p + 3)).succAbove))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ) :=
    presheaf_map_cast' F.1 𝔘 _ c _ _ (cons_comp_succAbove_zero' ω τ) _ inf_le_left
  have hgoal_term : ∀ k : Fin (p + 2),
      (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))).op).hom
        ((F.1.map (homOfLE (le_of_eq (cechInter_cons_eq' 𝔘 ω (τ ∘ k.succAbove)).symm)).op).hom
          (c (Fin.cons ω (τ ∘ k.succAbove))))
      = (F.1.map (homOfLE (hTk k)).op).hom (c (Fin.cons ω (τ ∘ k.succAbove))) :=
    fun k => presheaf_res_comp' F.1 _ _ _ _
  -- transport the cocycle identity down to the target cechInter τ ⊓ 𝔘 ω
  rw [Fin.sum_univ_succ] at hcyc
  have hρ := congrArg (fun y => (F.1.map (homOfLE hTle).op).hom y) hcyc
  simp only [map_add, map_sum, map_zsmul, map_zero] at hρ
  rw [hrho 0, hcanon_zero] at hρ
  simp only [hrho, hcanon_succ, Fin.val_succ] at hρ
  show ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))).op).hom
        ((F.1.map (homOfLE (le_of_eq (cechInter_cons_eq' 𝔘 ω (τ ∘ k.succAbove)).symm)).op).hom
          (c (Fin.cons ω (τ ∘ k.succAbove))))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ)
  simp only [hgoal_term]
  simp only [Fin.val_zero, pow_zero, one_smul] at hρ
  exact alg_final' _ _ hρ
end N5
theorem cech_cocycle_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c
  := @N5.cech_cocycle_unit_coboundary
namespace N0















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimNZ ι 𝔘 hcov κ F hLeray ω
  -- Step A: the unit is onto on H^{n+1}
  have cok : Subsingleton (Abelian.Ext _ (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hdimNZ (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (frontier_interior_empty _)
      (cokernel (unitPushRestrict F (𝔘 ω))) (cokernel_unit_stalk_isZero F (𝔘 ω))
  have ker : Subsingleton (Abelian.Ext _ (kernel (unitPushRestrict F (𝔘 ω))) (n + 1 + 1)) :=
    hdim (kernel (unitPushRestrict F (𝔘 ω)))
  have hsurj : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), ∃ x : Sheaf.H F (n + 1),
      x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = y :=
    fun y => ext_mk0_surj_of_vanishing _ (n + 1) (unitPushRestrict F (𝔘 ω)) cok ker y
  -- Step B: the unit kills every class of H^{n+1}(X, F)
  have hB : ∀ (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0),
      (κ.map F c hc).comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
    intro c hc
    obtain ⟨b, hb⟩ := cech_cocycle_unit_coboundary F 𝔘 ω n c hc
    have key : ∀ (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
        (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0),
        d = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) d hd = 0 := by
      rintro d hd rfl
      exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b (cechD_comp_cechD _ 𝔘 n b)
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [← hb]; exact cechD_comp_cechD _ 𝔘 n b
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    exact key _ hc' hb.symm
  -- Step C: every class of H^{n+1}(X, j_*(F|_U)) is zero
  have hz : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨c, hc, rfl⟩ := hLeray x
    exact hB c hc
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
