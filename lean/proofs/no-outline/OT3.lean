import Mathlib

/-! No-outline round (platform v7.1, true-record framing, xhigh), team run OT3: assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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

namespace N5
theorem frontier_interior_empty :
    ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hV : IsOpen (interior (frontier (U : Set X))) := isOpen_interior
  have hsub : interior (frontier (U : Set X)) ⊆ (U : Set X)ᶜ := by
    intro y hy
    have hfr := interior_subset hy
    rw [U.isOpen.frontier_eq] at hfr
    exact hfr.2
  have hcl : x ∈ closure (U : Set X) := frontier_subset_closure (interior_subset hx)
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hcl (interior (frontier (U : Set X))) hV hx
  exact hsub hyV hyU
end N5
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N5.frontier_interior_empty
namespace N13
lemma OT3w_pres_comp {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (x : P.obj (op C)) :
    (P.map (homOfLE hAB).op).hom ((P.map (homOfLE hBC).op).hom x)
      = (P.map (homOfLE (hAB.trans hBC)).op).hom x := by
  have h : P.map (homOfLE hBC).op ≫ P.map (homOfLE hAB).op = P.map (homOfLE (hAB.trans hBC)).op := by
    rw [← P.map_comp]; rfl
  simpa using congrArg (fun φ => φ.hom x) h

theorem unit_stalk_injective : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Injective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro X F U x hx
  have hη : ∀ (V : Opens X) (mV : x ∈ V) (a : F.1.obj (op V)),
      ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
        (TopCat.Presheaf.germ F.1 V x mV a)
        = TopCat.Presheaf.germ (pushRestrict F U).1 V x mV ((unitPushRestrict F U).hom.app (op V) a) := by
    intro V mV a
    exact ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ V x mV (unitPushRestrict F U).hom) a
  intro s t hst
  obtain ⟨V, mV, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 s
  obtain ⟨W, mW, b, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 t
  rw [hη, hη] at hst
  obtain ⟨N, mN, iN, iN', e⟩ := TopCat.Presheaf.germ_eq (pushRestrict F U).1 x mV mW _ _ hst
  have mK : x ∈ N ⊓ U := ⟨mN, hx⟩
  let i1 : N ⊓ U ⟶ V := homOfLE (inf_le_left.trans (leOfHom iN))
  let i2 : N ⊓ U ⟶ W := homOfLE (inf_le_left.trans (leOfHom iN'))
  have e2 : (F.1.map i1.op).hom a = (F.1.map i2.op).hom b := by
    calc (F.1.map i1.op).hom a
        = (F.1.map (homOfLE (inf_le_inf_right U (leOfHom iN))).op).hom
            ((F.1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op).hom a) :=
          (OT3w_pres_comp F.1 _ _ a).symm
      _ = (F.1.map (homOfLE (inf_le_inf_right U (leOfHom iN'))).op).hom
            ((F.1.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op).hom b) := e
      _ = (F.1.map i2.op).hom b := OT3w_pres_comp F.1 _ _ b
  rw [← TopCat.Presheaf.germ_res_apply F.1 i1 x mK a, ← TopCat.Presheaf.germ_res_apply F.1 i2 x mK b, e2]
end N13
theorem unit_stalk_injective : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∈ U → Function.Injective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
  := @N13.unit_stalk_injective
namespace N14
theorem unit_stalk_surjective : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro X F U x hxU t
  obtain ⟨V, m, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hxW : x ∈ V ⊓ U := ⟨m, hxU⟩
  let s' : ↑(F.1.obj (Opposite.op (V ⊓ U))) := s
  refine ⟨(ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW)) s', ?_⟩
  have e : (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
      (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW) s')
      = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hxW)
          (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (Opposite.op (V ⊓ U))) s') :=
    ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hxW (unitPushRestrict F U).hom) s'
  rw [e, ← hs]
  exact TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE inf_le_left) x hxW s
end N14
theorem unit_stalk_surjective : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∈ U → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
  := @N14.unit_stalk_surjective
namespace N10








theorem stalk_unit_iso_on_U :
    ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
      x ∈ U → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨unit_stalk_injective F U x hx, unit_stalk_surjective F U x hx⟩
end N10
theorem stalk_unit_iso_on_U : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∈ U → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N10.stalk_unit_iso_on_U
namespace N11
theorem stalk_pushRestrict_zero_off_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  let W : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have key : ∀ t : ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x), t = 0 := by
    intro t
    obtain ⟨U0, m, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
    have hW0 : x ∈ U0 ⊓ W := ⟨m, hx⟩
    have hbot : (U0 ⊓ W) ⊓ U = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨⟨_, hW⟩, hU⟩ := hy
      exact (hW (subset_closure hU)).elim
    have hsubT : Subsingleton ↑(F.1.obj (Opposite.op ((U0 ⊓ W) ⊓ U))) :=
      AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEqEmpty F hbot).isZero
    have i : U0 ⊓ W ⟶ U0 := homOfLE inf_le_left
    have hres := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 i x hW0 s
    have hz : (ConcreteCategory.hom ((pushRestrict F U).1.map i.op)) s = 0 :=
      @Subsingleton.elim _ hsubT _ _
    rw [← hs, ← hres, hz, map_zero]
  haveI : Subsingleton ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x) :=
    ⟨fun a b => (key a).trans (key b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N11
theorem stalk_pushRestrict_zero_off_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N11.stalk_pushRestrict_zero_off_closure
namespace N16
theorem sheaf_cokernel_is_sheafified : ∀ {X : TopCat.{u}} {I G : TopCat.Sheaf AddCommGrpCat.{u} X} (b : I ⟶ G), Nonempty ((cokernel b).1 ≅ ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel b.hom)).1) := by
  intro X I G b
  have hw : b ≫ (CategoryTheory.sheafificationIso G).hom
      = (CategoryTheory.sheafificationIso I).hom ≫
          (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map b.hom := by
    apply CategoryTheory.Sheaf.hom_ext
    exact CategoryTheory.toSheafify_naturality _ b.hom
  let e1 := cokernel.mapIso b _ (CategoryTheory.sheafificationIso I) (CategoryTheory.sheafificationIso G) hw
  let e2 := (CategoryTheory.Limits.PreservesCokernel.iso
    (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) b.hom).symm
  exact ⟨(CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapIso (e1.trans e2)⟩
end N16
theorem sheaf_cokernel_is_sheafified : ∀ {X : TopCat.{u}} {I G : TopCat.Sheaf AddCommGrpCat.{u} X} (b : I ⟶ G),
    Nonempty ((cokernel b).1 ≅
      ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel b.hom)).1)
  := @N16.sheaf_cokernel_is_sheafified
namespace N19
theorem toSheafify_stalk_bijective : ∀ {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X), Function.Bijective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P))) := by
  intro X P x
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
  first
    | exact (ConcreteCategory.isIso_iff_bijective _).mp this
    | exact (CategoryTheory.isIso_iff_bijective _).mp this
end N19
theorem toSheafify_stalk_bijective : ∀ {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X),
    Function.Bijective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)))
  := @N19.toSheafify_stalk_bijective
namespace N17





theorem sheafify_stalk_iso :
    ∀ {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X),
      Nonempty ((TopCat.Presheaf.stalk
        ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj P).1 x) ≅
        TopCat.Presheaf.stalk P x) := by
  intro X P x
  have h : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (toSheafify_stalk_bijective P x)
  exact ⟨(asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P))).symm⟩
end N17
theorem sheafify_stalk_iso : ∀ {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X),
    Nonempty ((TopCat.Presheaf.stalk
      ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj P).1 x) ≅
      TopCat.Presheaf.stalk P x)
  := @N17.sheafify_stalk_iso
namespace N18
theorem presheaf_cokernel_stalk : ∀ {X : TopCat.{u}} {I G : TopCat.Presheaf AddCommGrpCat.{u} X} (b : I ⟶ G) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel b) x ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map b)) := by
  intro X I G b x
  exact ⟨CategoryTheory.Limits.PreservesCokernel.iso (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) b⟩
end N18
theorem presheaf_cokernel_stalk : ∀ {X : TopCat.{u}} {I G : TopCat.Presheaf AddCommGrpCat.{u} X} (b : I ⟶ G) (x : X),
    Nonempty (TopCat.Presheaf.stalk (cokernel b) x ≅
      cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map b))
  := @N18.presheaf_cokernel_stalk
namespace N15
















theorem stalk_sheaf_cokernel_iso :
    ∀ {X : TopCat.{u}} {I G : TopCat.Sheaf AddCommGrpCat.{u} X} (b : I ⟶ G) (x : X),
      Nonempty (TopCat.Presheaf.stalk (cokernel b).1 x ≅
        cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map b.hom)) := by
  intro X I G b x
  obtain ⟨e1⟩ := sheaf_cokernel_is_sheafified b
  obtain ⟨e2⟩ := sheafify_stalk_iso (cokernel b.hom) x
  obtain ⟨e3⟩ := presheaf_cokernel_stalk b.hom x
  exact ⟨((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso e1).trans (e2.trans e3)⟩
end N15
theorem stalk_sheaf_cokernel_iso : ∀ {X : TopCat.{u}} {I G : TopCat.Sheaf AddCommGrpCat.{u} X} (b : I ⟶ G) (x : X),
    Nonempty (TopCat.Presheaf.stalk (cokernel b).1 x ≅
      cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map b.hom))
  := @N15.stalk_sheaf_cokernel_iso
namespace N12





theorem stalk_cokernel_zero :
    ∀ {X : TopCat.{u}} {I G : TopCat.Sheaf AddCommGrpCat.{u} X} (b : I ⟶ G) (x : X),
      Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map b.hom) →
      IsZero (TopCat.Presheaf.stalk (cokernel b).1 x) := by
  intro X I G b x hepi
  obtain ⟨e⟩ := stalk_sheaf_cokernel_iso b x
  exact IsZero.of_iso (isZero_cokernel_of_epi _) e
end N12
theorem stalk_cokernel_zero : ∀ {X : TopCat.{u}} {I G : TopCat.Sheaf AddCommGrpCat.{u} X} (b : I ⟶ G) (x : X),
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map b.hom) →
    IsZero (TopCat.Presheaf.stalk (cokernel b).1 x)
  := @N12.stalk_cokernel_zero
namespace N6













theorem unit_factor :
    ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
      ∃ (I : TopCat.Sheaf AddCommGrpCat.{u} X) (a : F ⟶ I) (b : I ⟶ pushRestrict F U)
        (Q : TopCat.Sheaf AddCommGrpCat.{u} X) (d : pushRestrict F U ⟶ Q) (hw : b ≫ d = 0),
        a ≫ b = unitPushRestrict F U ∧ Epi a ∧ Mono b ∧ Epi d ∧ (ShortComplex.mk b d hw).Exact ∧
        ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk Q.1 x) := by
  intro X F U
  refine ⟨image (unitPushRestrict F U), factorThruImage (unitPushRestrict F U),
    image.ι (unitPushRestrict F U), cokernel (image.ι (unitPushRestrict F U)),
    cokernel.π (image.ι (unitPushRestrict F U)), cokernel.condition _, image.fac _,
    inferInstance, inferInstance, inferInstance, ShortComplex.exact_cokernel _, ?_⟩
  intro x hx
  rw [U.isOpen.frontier_eq] at hx
  by_cases hxU : x ∈ U
  · apply stalk_cokernel_zero
    have hiso := stalk_unit_iso_on_U F U x hxU
    have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (factorThruImage (unitPushRestrict F U)).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (image.ι (unitPushRestrict F U)).hom =
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom := by
      rw [← Functor.map_comp]
      show (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (factorThruImage (unitPushRestrict F U) ≫ image.ι (unitPushRestrict F U)).hom = _
      rw [image.fac]
    exact epi_of_epi_fac hcomp
  · have hcl : x ∉ closure (U : Set X) := fun h => hx ⟨h, hxU⟩
    have hG := stalk_pushRestrict_zero_off_closure F U x hcl
    apply stalk_cokernel_zero
    exact ⟨fun g h _ => hG.eq_of_src g h⟩
end N6
theorem unit_factor : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∃ (I : TopCat.Sheaf AddCommGrpCat.{u} X) (a : F ⟶ I) (b : I ⟶ pushRestrict F U)
      (Q : TopCat.Sheaf AddCommGrpCat.{u} X) (d : pushRestrict F U ⟶ Q) (hw : b ≫ d = 0),
      a ≫ b = unitPushRestrict F U ∧ Epi a ∧ Mono b ∧ Epi d ∧ (ShortComplex.mk b d hw).Exact ∧
      ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk Q.1 x)
  := @N6.unit_factor
namespace N7
theorem ext_epi_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (k : ℕ) {F I : TopCat.Sheaf AddCommGrpCat.{u} X} (a : F ⟶ I), Epi a → Subsingleton (Sheaf.H (kernel a) (k + 1)) → ∀ y : Sheaf.H I k, ∃ x : Sheaf.H F k, x.comp (Abelian.Ext.mk₀ a) (add_zero k) = y := by
  intro X _ k F I a ha hsub y
  have hS : (ShortComplex.mk (kernel.ι a) a (kernel.condition a)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel a) inferInstance ha
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS y rfl
    (by haveI := hsub; exact Subsingleton.elim _ _)
  exact ⟨x, hx⟩
end N7
theorem ext_epi_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (k : ℕ)
    {F I : TopCat.Sheaf AddCommGrpCat.{u} X} (a : F ⟶ I), Epi a →
    Subsingleton (Sheaf.H (kernel a) (k + 1)) →
    ∀ y : Sheaf.H I k, ∃ x : Sheaf.H F k, x.comp (Abelian.Ext.mk₀ a) (add_zero k) = y
  := @N7.ext_epi_surj
namespace N8
theorem ext_mono_mid :
    ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (k : ℕ)
      {I G Q : TopCat.Sheaf AddCommGrpCat.{u} X} (b : I ⟶ G) (d : G ⟶ Q) (hw : b ≫ d = 0),
      Mono b → Epi d → (ShortComplex.mk b d hw).Exact →
      ∀ y : Sheaf.H G k, y.comp (Abelian.Ext.mk₀ d) (add_zero k) = 0 →
      ∃ x : Sheaf.H I k, x.comp (Abelian.Ext.mk₀ b) (add_zero k) = y := by
  intro X _ k I G Q b d hw hmb hed hex y hy
  have hS : (ShortComplex.mk b d hw).ShortExact := ShortComplex.ShortExact.mk' hex hmb hed
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS y hy
  exact ⟨x, hx⟩
end N8
theorem ext_mono_mid : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (k : ℕ)
    {I G Q : TopCat.Sheaf AddCommGrpCat.{u} X} (b : I ⟶ G) (d : G ⟶ Q) (hw : b ≫ d = 0),
    Mono b → Epi d → (ShortComplex.mk b d hw).Exact →
    ∀ y : Sheaf.H G k, y.comp (Abelian.Ext.mk₀ d) (add_zero k) = 0 →
    ∃ x : Sheaf.H I k, x.comp (Abelian.Ext.mk₀ b) (add_zero k) = y
  := @N8.ext_mono_mid
namespace N9
theorem ext_comp_mk0_assoc : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (k : ℕ) {F I G : TopCat.Sheaf AddCommGrpCat.{u} X} (a : F ⟶ I) (b : I ⟶ G) (x : Sheaf.H F k), (x.comp (Abelian.Ext.mk₀ a) (add_zero k)).comp (Abelian.Ext.mk₀ b) (add_zero k) = x.comp (Abelian.Ext.mk₀ (a ≫ b)) (add_zero k) := by
  intro X _ k F I G a b x
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero x (Abelian.Ext.mk₀ a) (Abelian.Ext.mk₀ b) (add_zero k),
    Abelian.Ext.mk₀_comp_mk₀]
end N9
theorem ext_comp_mk0_assoc : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (k : ℕ)
    {F I G : TopCat.Sheaf AddCommGrpCat.{u} X} (a : F ⟶ I) (b : I ⟶ G) (x : Sheaf.H F k),
    (x.comp (Abelian.Ext.mk₀ a) (add_zero k)).comp (Abelian.Ext.mk₀ b) (add_zero k) =
      x.comp (Abelian.Ext.mk₀ (a ≫ b)) (add_zero k)
  := @N9.ext_comp_mk0_assoc
namespace N1





























theorem unit_H_surjective :
    ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
      (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
      (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
        (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
      ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
        ∀ y : Sheaf.H (pushRestrict F U) (n + 1),
          ∃ x : Sheaf.H F (n + 1), x.comp (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = y := by
  intro X _ n h2 hZ F U y
  obtain ⟨I, a, b, Q, d, hw, hab, hea, hmb, hed, hex, hst⟩ := unit_factor F U
  have hQ : Subsingleton (Sheaf.H Q (n + 1)) :=
    hZ (frontier (U : Set X)) isClosed_frontier (frontier_interior_empty U) Q hst
  obtain ⟨x₁, hx₁⟩ := ext_mono_mid (n + 1) b d hw hmb hed hex y (@Subsingleton.elim _ hQ _ _)
  obtain ⟨x₀, hx₀⟩ := ext_epi_surj (n + 1) a hea (h2 (kernel a)) x₁
  refine ⟨x₀, ?_⟩
  rw [← hab, ← ext_comp_mk0_assoc (n + 1) a b x₀, hx₀, hx₁]
end N1
theorem unit_H_surjective : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
    ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
      ∀ y : Sheaf.H (pushRestrict F U) (n + 1),
        ∃ x : Sheaf.H F (n + 1), x.comp (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = y
  := @N1.unit_H_surjective
namespace N2
lemma OT3w_cechInter_cons_le {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) {p : ℕ} (ω : ι)
    (τ : Fin (p + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι) ≤ cechInter 𝔘 τ := by
  unfold cechInter
  refine le_iInf fun i => ?_
  exact (iInf_le _ i.succ).trans (le_of_eq (by simp))

lemma OT3w_cechInter_inf {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) {p : ℕ} (ω : ι)
    (τ : Fin (p + 1) → ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι) ⊓ 𝔘 ω := by
  refine le_inf ?_ inf_le_right
  unfold cechInter
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [Fin.cons_zero]
    exact inf_le_right
  · simp only [Fin.cons_succ]
    exact inf_le_left.trans (iInf_le (fun j => 𝔘 (τ j)) i)

lemma OT3w_restr_inj {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X}
    (h : A ≤ B) (h' : B ≤ A) :
    Function.Injective (F.map (homOfLE h).op).hom := by
  have e0 : (homOfLE h).op ≫ (homOfLE h').op = 𝟙 (op B) := rfl
  have e : F.map (homOfLE h).op ≫ F.map (homOfLE h').op = 𝟙 (F.obj (op B)) := by
    rw [← F.map_comp, e0, F.map_id]
  have hid : ∀ x, (F.map (homOfLE h').op).hom ((F.map (homOfLE h).op).hom x) = x := by
    intro x
    simpa using congrArg (fun φ => φ.hom x) e
  intro x y hxy
  have := congrArg (F.map (homOfLE h').op).hom hxy
  rwa [hid x, hid y] at this

lemma OT3_cons_succAbove {ι : Type v} {p : ℕ} (ω : ι) (σ : Fin (p + 1) → ι) (k : Fin (p + 1)) :
    Fin.cons ω σ ∘ k.succ.succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
  funext m
  refine Fin.cases ?_ (fun m' => ?_) m
  · have h0 : k.succ.succAbove 0 = 0 := by
      first
        | simp [Fin.succAbove, Fin.lt_def]
        | (unfold Fin.succAbove; split <;> simp_all [Fin.lt_def])
    simp [h0]
  · simp [Fin.succ_succAbove_succ]

lemma OT3_comp_restr {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
      = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  show (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x = _
  rw [← F.map_comp]
  rfl

lemma OT3_G_map {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) {A B : Opens X}
    (h : A ≤ B) :
    (pushRestrict F U).1.map (homOfLE h).op = F.1.map (homOfLE (inf_le_inf_right U h)).op := rfl

theorem pushRestrict_cech_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} {𝔘 : ι → Opens X} {n : ℕ}
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)),
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c = 0 →
      ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = c := by
  intro X ι 𝔘 n F ω c hc
  refine ⟨fun τ => (F.1.map (homOfLE (OT3w_cechInter_inf 𝔘 ω τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hσ := congrFun hc (Fin.cons ω σ)
  unfold cechD at hσ ⊢
  rw [Fin.sum_univ_succ] at hσ
  have hBA : cechInter 𝔘 (Fin.cons ω σ) ⊓ 𝔘 ω ≤ cechInter 𝔘 σ ⊓ 𝔘 ω :=
    inf_le_inf_right _ (OT3w_cechInter_cons_le 𝔘 ω σ)
  have hAB : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) ⊓ 𝔘 ω :=
    OT3w_cechInter_inf 𝔘 ω σ
  have hk : ∀ (k : Fin (n + 2)) (q : Fin (n + 2) → ι), q = Fin.cons ω (σ ∘ k.succAbove) →
      ∀ (hle : cechInter 𝔘 (Fin.cons ω σ) ≤ cechInter 𝔘 q),
      (F.1.map (homOfLE hBA).op).hom
          (((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
            ((F.1.map (homOfLE (OT3w_cechInter_inf 𝔘 ω (σ ∘ k.succAbove))).op).hom
              (c (Fin.cons ω (σ ∘ k.succAbove)))))
        = ((pushRestrict F (𝔘 ω)).1.map (homOfLE hle).op).hom (c q) := by
    intro k q hq hle
    subst hq
    show (F.1.map (homOfLE hBA).op).hom
        ((F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
          ((F.1.map (homOfLE (OT3w_cechInter_inf 𝔘 ω (σ ∘ k.succAbove))).op).hom
            (c (Fin.cons ω (σ ∘ k.succAbove)))))
        = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) hle)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove)))
    simp only [OT3_comp_restr]
    exact OT3_comp_restr F.1 _ _ _
  apply OT3w_restr_inj F.1 hBA hAB
  show (F.1.map (homOfLE hBA).op).hom
      (∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
        (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
          ((F.1.map (homOfLE (OT3w_cechInter_inf 𝔘 ω (σ ∘ k.succAbove))).op).hom
            (c (Fin.cons ω (σ ∘ k.succAbove)))))
      = (F.1.map (homOfLE hBA).op).hom (c σ)
  rw [map_sum]
  have hterm : ∀ k : Fin (n + 2),
      (F.1.map (homOfLE hBA).op).hom
          (((-1 : ℤ) ^ (k : ℕ)) •
            (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
              ((F.1.map (homOfLE (OT3w_cechInter_inf 𝔘 ω (σ ∘ k.succAbove))).op).hom
                (c (Fin.cons ω (σ ∘ k.succAbove)))))
        = ((-1 : ℤ) ^ (k : ℕ)) •
            ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k.succ)).op).hom
              (c (Fin.cons ω σ ∘ k.succ.succAbove)) := by
    intro k
    rw [map_zsmul]
    congr 1
    exact hk k _ (OT3_cons_succAbove ω σ k) _
  refine (Finset.sum_congr rfl fun k _ => hterm k).trans ?_
  have hS : ∑ k : Fin (n + 2),
      ((-1 : ℤ) ^ ((k.succ : Fin (n + 3)) : ℕ)) •
        ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k.succ)).op).hom
          (c (Fin.cons ω σ ∘ k.succ.succAbove))
      = -∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
          ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k.succ)).op).hom
            (c (Fin.cons ω σ ∘ k.succ.succAbove)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  have hj0 : ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
      (c (Fin.cons ω σ ∘ Fin.succAbove 0)) = (F.1.map (homOfLE hBA).op).hom (c σ) := rfl
  rw [hS] at hσ
  simp only [Fin.val_zero, pow_zero, one_smul] at hσ
  rw [hj0] at hσ
  exact (add_neg_eq_zero.mp hσ).symm
end N2
theorem pushRestrict_cech_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} {𝔘 : ι → Opens X} {n : ℕ}
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι)
    (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)),
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = c
  := @N2.pushRestrict_cech_coboundary
namespace N3
theorem cechMap_cechD : ∀ {X : TopCat.{u}} {ι : Type v} {𝔘 : ι → Opens X} {p : ℕ} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (c : CechCochain F 𝔘 p), cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  intro X ι 𝔘 p F G f c
  funext σ
  simp only [cechD, cechMap]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  have hn := f.naturality (homOfLE (cechInter_le 𝔘 σ k)).op
  exact (ConcreteCategory.congr_hom hn _).symm
end N3
theorem cechMap_cechD : ∀ {X : TopCat.{u}} {ι : Type v} {𝔘 : ι → Opens X} {p : ℕ}
    {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (c : CechCochain F 𝔘 p),
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c)
  := @N3.cechMap_cechD
namespace N4
theorem unit_kills_leray : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} {𝔘 : ι → Opens X} {n : ℕ} (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), (κ.map F c hc).comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ ι 𝔘 n κ F ω c hc
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [cechMap_cechD (unitPushRestrict F (𝔘 ω)).hom c, hc]
    funext σ
    exact map_zero _
  have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
  obtain ⟨b, hb⟩ := pushRestrict_cech_coboundary F ω (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc'
  rw [← hnat]
  generalize hx : cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = x at hc' hb ⊢
  subst hb
  exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b hc'
end N4
theorem unit_kills_leray : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v}
    {𝔘 : ι → Opens X} {n : ℕ} (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι)
    (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0),
    (κ.map F c hc).comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N4.unit_kills_leray
namespace N0



























theorem top_cohomology_pushRestrict_eq_zero :
    ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
      (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
      (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
        (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
      ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) →
      ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X),
        (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) →
        ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hZ ι 𝔘 hcov κ F hLeray ω
  have hzero : ∀ a : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), a = 0 := by
    intro a
    obtain ⟨x, hx⟩ := unit_H_surjective n h2 hZ F (𝔘 ω) a
    obtain ⟨c, hc, hκ⟩ := hLeray x
    rw [← hx, ← hκ]
    exact unit_kills_leray κ F ω c hc
  exact ⟨fun a b => by rw [hzero a, hzero b]⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
