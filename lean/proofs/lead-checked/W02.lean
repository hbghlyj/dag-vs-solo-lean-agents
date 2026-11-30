import Mathlib

/-! No-outline target, lead-with-checked-doubts comparison, run W02, without a lead (v9.1: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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

namespace N2
theorem cechD_cechMap_nat {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 (p + 1)) :
    cechD G 𝔘 (p + 1) (cechMap f 𝔘 (p + 1) c) = cechMap f 𝔘 (p + 2) (cechD F 𝔘 (p + 1) c) := by
  have key : ∀ (V W : (Opens X)ᵒᵖ) (i : V ⟶ W) (x : F.obj V),
      (G.map i).hom ((f.app V).hom x) = (f.app W).hom ((F.map i).hom x) := by
    intro V W i x
    exact (ConcreteCategory.congr_hom (f.naturality i) x).symm
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [key]

theorem cechMap_unit_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
  intro X ι 𝔘 F ω n c hc
  rw [cechD_cechMap_nat, hc]
  funext σ
  exact map_zero _
end N2
theorem cechMap_unit_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0
  := @N2.cechMap_unit_cocycle
namespace N6
theorem unit_stalk_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hxU
  let c : Limits.Cocone ((OpenNhds.inclusion x).op ⋙ (pushRestrict F U).1) :=
    { pt := TopCat.Presheaf.stalk F.1 x
      ι := { app := fun V => TopCat.Presheaf.germ F.1 (V.unop.1 ⊓ U) x ⟨V.unop.2, hxU⟩
             naturality := by
               intro V W f
               simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.comp_map, Functor.op_map, Functor.const_map_app, Category.comp_id, Category.id_comp]
               show F.1.map _ ≫ TopCat.Presheaf.germ F.1 _ x _ = TopCat.Presheaf.germ F.1 _ x _
               exact TopCat.Presheaf.germ_res F.1 _ x _ } }
  let inv : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1 ⟶ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj F.1 := colimit.desc _ c
  have hg : ∀ (V : Opens X) (hV : x ∈ V), TopCat.Presheaf.germ (pushRestrict F U).1 V x hV ≫ inv = TopCat.Presheaf.germ F.1 (V ⊓ U) x ⟨hV, hxU⟩ :=
    fun V hV => colimit.ι_desc c _
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply TopCat.Presheaf.stalk_hom_ext
    intro V hV
    erw [Category.comp_id, ← Category.assoc, TopCat.Presheaf.stalkFunctor_map_germ, Category.assoc, hg]
    exact TopCat.Presheaf.germ_res F.1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x ⟨hV, hxU⟩
  · apply TopCat.Presheaf.stalk_hom_ext
    intro V hV
    erw [Category.comp_id, ← Category.assoc, hg, TopCat.Presheaf.stalkFunctor_map_germ]
    exact TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x ⟨hV, hxU⟩
end N6
theorem unit_stalk_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N6.unit_stalk_iso
namespace N7
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  -- the open set N of points outside the closure of U
  let N : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hsub : ∀ V : Opens X, Disjoint (V : Set X) (U : Set X) → Subsingleton ((pushRestrict F U).1.obj (op V)) := by
    intro V hV
    have hbot : V ⊓ U = ⊥ := by
      apply TopologicalSpace.Opens.ext
      simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot]
      exact Set.disjoint_iff_inter_eq_empty.mp hV
    have hterm := CategoryTheory.Sheaf.isTerminalOfBotCover F (⊥ : Opens X)
      ((Opens.mem_grothendieckTopology X).2 (fun y hy => absurd hy (by simp)))
    show Subsingleton (F.1.obj (op (V ⊓ U)))
    rw [hbot]
    exact AddCommGrpCat.subsingleton_of_isZero hterm.isZero
  have hz : ∀ t : ToType (TopCat.Presheaf.stalk (pushRestrict F U).1 x), t = 0 := by
    intro t
    obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
    have hxW : x ∈ V ⊓ N := ⟨m, hx⟩
    have hdisj : Disjoint ((V ⊓ N : Opens X) : Set X) (U : Set X) := by
      refine Set.disjoint_left.mpr fun y hyW hyU => ?_
      exact hyW.2 (subset_closure hyU)
    haveI := hsub (V ⊓ N) hdisj
    have key := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1
      (homOfLE (inf_le_left : V ⊓ N ≤ V)) x hxW s
    rw [← key, Subsingleton.elim ((ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ N ≤ V)).op)) s) 0, map_zero]
  haveI : Subsingleton ((TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u})) :=
    ⟨fun a b => by rw [hz a, hz b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N7
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N7.pushRestrict_stalk_zero
namespace N8
/-- Presheaf level: the stalk of a presheaf cokernel is zero when the stalk map is an iso. -/
theorem presheaf_cokernel_stalk_zero {X : TopCat.{u}} {G H : TopCat.Presheaf AddCommGrpCat.{u} X} (f : G ⟶ H) (x : X)
    [IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f)] :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f)) :=
  IsZero.of_iso (CategoryTheory.Limits.isZero_cokernel_of_epi _)
    (CategoryTheory.Limits.PreservesCokernel.iso _ f)

theorem sheaf_cokernel_stalk_iso {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H) (x : X) :
    Nonempty (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f).1) ≅
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f.hom)) := by
  let J := Opens.grothendieckTopology X
  let L := presheafToSheaf J AddCommGrpCat.{u}
  let P : TopCat.Presheaf AddCommGrpCat.{u} X := cokernel f.hom
  let p : H.1 ⟶ P := cokernel.π f.hom
  let θ : H ⟶ L.obj P := ObjectProperty.homMk (p ≫ toSheafify J P)
  have w : f ≫ θ = 0 := by
    apply Sheaf.hom_ext
    change f.hom ≫ (p ≫ toSheafify J P) = 0
    rw [← Category.assoc, cokernel.condition, zero_comp]
  let c : CokernelCofork f := CokernelCofork.ofπ θ w
  let dOf : ∀ s : CokernelCofork f, P ⟶ s.pt.1 := fun s =>
    cokernel.desc f.hom s.π.hom (congrArg (fun g => g.hom) (CokernelCofork.condition s))
  have hc : IsColimit c := by
    refine Cofork.IsColimit.mk c (fun s => ObjectProperty.homMk (sheafifyLift J (dOf s) s.pt.2)) ?_ ?_
    · intro s
      apply Sheaf.hom_ext
      change (p ≫ toSheafify J P) ≫ sheafifyLift J (dOf s) s.pt.2 = s.π.hom
      rw [Category.assoc, toSheafify_sheafifyLift, cokernel.π_desc]
    · intro s m hm
      apply Sheaf.hom_ext
      change m.hom = sheafifyLift J (dOf s) s.pt.2
      refine sheafifyLift_unique J (dOf s) s.pt.2 m.hom ?_
      apply (cancel_epi p).1
      have hm' : (p ≫ toSheafify J P) ≫ m.hom = s.π.hom := congrArg (fun g => g.hom) hm
      calc p ≫ (toSheafify J P ≫ m.hom) = (p ≫ toSheafify J P) ≫ m.hom := (Category.assoc _ _ _).symm
        _ = s.π.hom := hm'
        _ = p ≫ dOf s := (cokernel.π_desc _ _ _).symm
  let eIso := IsColimit.coconePointUniqueUpToIso (colimit.isColimit (parallelPair f 0)) hc
  let eP : (cokernel f).1 ≅ (L.obj P).1 := (ObjectProperty.ι _).mapIso eIso
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
  exact ⟨(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso eP ≪≫
    (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (toSheafify J P))).symm⟩

theorem cokernel_stalk_zero_of_iso : ∀ {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H) (x : X), IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) := by
  intro X G H f x hi
  haveI := hi
  obtain ⟨e⟩ := sheaf_cokernel_stalk_iso f x
  exact IsZero.of_iso (presheaf_cokernel_stalk_zero f.hom x) e
end N8
theorem cokernel_stalk_zero_of_iso : ∀ {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H) (x : X), IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x)
  := @N8.cokernel_stalk_zero_of_iso
namespace N9
theorem cokernel_stalk_zero_of_target_zero : ∀ {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H) (x : X), IsZero (TopCat.Presheaf.stalk H.1 x) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) := by
  intro X G H f x hH
  -- the sheaf sequence H → cokernel f → 0 is exact, since the projection is an epimorphism
  let T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) :=
    ShortComplex.mk (cokernel.π f) (0 : cokernel f ⟶ cokernel f) (by simp)
  have hT : T.Exact := (ShortComplex.exact_iff_epi T rfl).2 inferInstance
  -- exactness can be checked on stalks
  have hTx := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact T).1 hT x
  have hg : (T.map (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)).g = 0 := by
    simp only [T, ShortComplex.map_g]
    exact Functor.map_zero _ _ _
  have hepi : Epi ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f)) := hTx.epi_f hg
  exact @IsZero.of_epi _ _ _ _ _ _ hepi hH
end N9
theorem cokernel_stalk_zero_of_target_zero : ∀ {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H) (x : X), IsZero (TopCat.Presheaf.stalk H.1 x) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x)
  := @N9.cokernel_stalk_zero_of_target_zero
namespace N10
theorem closure_diff_closed_empty_interior : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) ∩ (U : Set X)ᶜ) ∧ interior (closure (U : Set X) ∩ (U : Set X)ᶜ) = ∅ := by
  intro X U
  refine ⟨isClosed_closure.inter U.isOpen.isClosed_compl, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.mp (interior_subset hx).1 _ isOpen_interior hx
    exact ((interior_subset hyW).2 hyU).elim
  · intro h
    exact h.elim
end N10
theorem closure_diff_closed_empty_interior : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) ∩ (U : Set X)ᶜ) ∧ interior (closure (U : Set X) ∩ (U : Set X)ᶜ) = ∅
  := @N10.closure_diff_closed_empty_interior
namespace N3















theorem coker_unit_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1)) := by
  intro X _ n hB F U
  refine hB (closure (U : Set X) ∩ (U : Set X)ᶜ) (closure_diff_closed_empty_interior U).1 (closure_diff_closed_empty_interior U).2 _ ?_
  intro x hx
  by_cases hxU : x ∈ U
  · exact cokernel_stalk_zero_of_iso _ x (unit_stalk_iso F U x hxU)
  · have hcl : x ∉ closure (U : Set X) := fun h => hx ⟨h, hxU⟩
    exact cokernel_stalk_zero_of_target_zero _ x (pushRestrict_stalk_zero F U x hcl)
end N3
theorem coker_unit_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1))
  := @N3.coker_unit_subsingleton
namespace N4

theorem pushRestrict_lift : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : Sheaf.H (pushRestrict F U) (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = x := by
  intro X _ n hyp1 hyp2 F U x
  have hSA : (ShortComplex.mk (Abelian.image.ι (unitPushRestrict F U)) (cokernel.π (unitPushRestrict F U)) (by simp)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π (unitPushRestrict F U))) inferInstance inferInstance
  have hSB : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage (unitPushRestrict F U))) (Abelian.factorThruImage (unitPushRestrict F U)) (by simp)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (Abelian.factorThruImage (unitPushRestrict F U))) inferInstance inferInstance
  haveI := coker_unit_subsingleton n hyp2 F U
  have h0 : ∀ z : Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1), z = 0 := fun z => Subsingleton.elim z 0
  have h1 : ∀ z : Sheaf.H (kernel (Abelian.factorThruImage (unitPushRestrict F U))) (n + 2), z = 0 :=
    fun z => Subsingleton.elim z 0
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hSA x (h0 _)
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSB x₁ rfl (h1 _)
  refine ⟨y, ?_⟩
  rw [← hx₁, ← hy, Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  all_goals rfl
end N4
theorem pushRestrict_lift : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : Sheaf.H (pushRestrict F U) (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = x
  := @N4.pushRestrict_lift
namespace N1
namespace W02zH

variable {X : TopCat.{u}} {ι : Type v}

lemma cons_le' (U : ι → Opens X) (ω : ι) {n : ℕ} (τ : Fin (n + 1) → ι) :
    cechInter U (Fin.cons ω τ : Fin (n + 2) → ι) ≤ cechInter U τ := by
  have h := cechInter_le U (Fin.cons ω τ : Fin (n + 2) → ι) 0
  have e : (Fin.cons ω τ : Fin (n + 2) → ι) ∘ (0 : Fin (n + 2)).succAbove = τ := by
    funext j; simp
  rw [e] at h
  exact h

lemma le_cons' (U : ι → Opens X) (ω : ι) {n : ℕ} (τ : Fin (n + 1) → ι) :
    cechInter U τ ⊓ U ω ≤ cechInter U (Fin.cons ω τ : Fin (n + 2) → ι) := by
  show _ ≤ ⨅ k, U ((Fin.cons ω τ : Fin (n + 2) → ι) k)
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.cons_zero]; exact inf_le_right
  · simp only [Fin.cons_succ]; exact inf_le_left.trans (iInf_le (fun j => U (τ j)) j)

lemma inf_eq' (U : ι → Opens X) (ω : ι) {n : ℕ} (τ : Fin (n + 1) → ι) :
    cechInter U (Fin.cons ω τ : Fin (n + 2) → ι) ⊓ U ω = cechInter U τ ⊓ U ω :=
  le_antisymm (inf_le_inf_right _ (cons_le' U ω τ)) (le_inf (le_cons' U ω τ) inf_le_right)

/-- restriction of a presheaf along `A ≤ B` -/
def wres (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X} (h : A ≤ B) :
    G.obj (op B) ⟶ G.obj (op A) :=
  G.map (homOfLE h).op

lemma wres_apply (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : G.obj (op C)) :
    (wres G h1).hom ((wres G h2).hom x) = (wres G (h1.trans h2)).hom x := by
  have e : G.map (homOfLE h2).op ≫ G.map (homOfLE h1).op = G.map (homOfLE (h1.trans h2)).op := by
    rw [← G.map_comp]; rfl
  exact congrArg (fun f : G.obj (op C) ⟶ G.obj (op A) => f.hom x) e

lemma wres_self (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A : Opens X} (h : A ≤ A)
    (x : G.obj (op A)) : (wres G h).hom x = x := by
  unfold wres
  have := congrArg (fun f : G.obj (op A) ⟶ G.obj (op A) => f.hom x) (G.map_id (op A))
  exact this

/-- the restriction of `pushRestrict F U` along an inequality of `inf`s with `U` -/
def wresP (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι)
    {A B : Opens X} (h : A ⊓ 𝔘 ω ≤ B ⊓ 𝔘 ω) :
    (pushRestrict F (𝔘 ω)).1.obj (op B) ⟶ (pushRestrict F (𝔘 ω)).1.obj (op A) :=
  wres F.1 h

lemma map_eq_wres (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι)
    {A B : Opens X} (h : A ≤ B) :
    (pushRestrict F (𝔘 ω)).1.map (homOfLE h).op = wres F.1 (inf_le_inf_right (𝔘 ω) h) :=
  rfl

lemma term_eq (Q : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) {m : ℕ}
    (d : ∀ τ : Fin (m + 1) → ι, Q.obj (op (cechInter U τ)))
    (s : Fin (m + 2) → ι) (k : Fin (m + 2)) (τ : Fin (m + 1) → ι)
    (e : s ∘ k.succAbove = τ) (hle : cechInter U s ≤ cechInter U τ) :
    (Q.map (homOfLE (cechInter_le U s k)).op).hom (d (s ∘ k.succAbove)) =
      (Q.map (homOfLE hle).op).hom (d τ) := by
  subst e; rfl

lemma wres_roundtrip (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ A) (x : G.obj (op A)) :
    (wres G h1).hom ((wres G h2).hom x) = x := by
  rw [wres_apply]
  exact wres_self _ _ _

lemma sum_term (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (σ : Fin (n + 2) → ι) (k : Fin (n + 2))
    (hle : cechInter 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) ≤
      cechInter 𝔘 (Fin.cons ω (σ ∘ k.succAbove) : Fin (n + 2) → ι))
    (x : (pushRestrict F (𝔘 ω)).1.obj (op (cechInter 𝔘 (Fin.cons ω (σ ∘ k.succAbove) : Fin (n + 2) → ι)))) :
    (wresP F 𝔘 ω (le_of_eq (inf_eq' 𝔘 ω σ).symm)).hom
        (((pushRestrict F (𝔘 ω)).1.map (homOfLE hle).op).hom x) =
      ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
        ((wresP F 𝔘 ω (le_of_eq (inf_eq' 𝔘 ω (σ ∘ k.succAbove)).symm)).hom x) := by
  exact (wres_apply F.1 (le_of_eq (inf_eq' 𝔘 ω σ).symm) (inf_le_inf_right (𝔘 ω) hle) x).trans
    (wres_apply F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))
      (le_of_eq (inf_eq' 𝔘 ω (σ ∘ k.succAbove)).symm) x).symm

end W02zH

theorem pushRestrict_cocycle_cobdry : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (n : ℕ) (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = d := by
  intro X ι 𝔘 F ω n d hd
  refine ⟨fun τ => (W02zH.wresP F 𝔘 ω (le_of_eq (W02zH.inf_eq' 𝔘 ω τ).symm)).hom (d (Fin.cons ω τ)), ?_⟩
  funext σ
  have h0 : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d (Fin.cons ω σ) = 0 := by
    rw [hd]; rfl
  dsimp only [cechD] at h0 ⊢
  rw [Fin.sum_univ_succ] at h0
  have hS := congrArg (W02zH.wresP F 𝔘 ω (le_of_eq (W02zH.inf_eq' 𝔘 ω σ).symm)).hom h0
  simp only [map_add, map_sum, map_zsmul, map_zero] at hS
  have ek0 : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext j; simp
  have T0 : (W02zH.wresP F 𝔘 ω (le_of_eq (W02zH.inf_eq' 𝔘 ω σ).symm)).hom
      (((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
        (d ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove))) = d σ := by
    rw [W02zH.term_eq (pushRestrict F (𝔘 ω)).1 𝔘 d (Fin.cons ω σ) 0 σ ek0 (W02zH.cons_le' 𝔘 ω σ)]
    rw [W02zH.map_eq_wres]
    exact W02zH.wres_roundtrip F.1 (le_of_eq (W02zH.inf_eq' 𝔘 ω σ).symm)
      (inf_le_inf_right (𝔘 ω) (W02zH.cons_le' 𝔘 ω σ)) (d σ)
  have key : ∀ k' : Fin (n + 2),
      (-1 : ℤ) ^ ((k'.succ : Fin (n + 3)) : ℕ) •
        (W02zH.wresP F 𝔘 ω (le_of_eq (W02zH.inf_eq' 𝔘 ω σ).symm)).hom
          (((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) k'.succ)).op).hom
            (d ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ k'.succ.succAbove)))
      = -((-1 : ℤ) ^ (k' : ℕ) •
          ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ k')).op).hom
            ((W02zH.wresP F 𝔘 ω (le_of_eq (W02zH.inf_eq' 𝔘 ω (σ ∘ k'.succAbove)).symm)).hom
              (d (Fin.cons ω (σ ∘ k'.succAbove) : Fin (n + 2) → ι)))) := by
    intro k'
    have ek : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ k'.succ.succAbove
        = (Fin.cons ω (σ ∘ k'.succAbove) : Fin (n + 2) → ι) := by
      funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · simp [Fin.succ_succAbove_succ]
    have hle : cechInter 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) ≤
        cechInter 𝔘 (Fin.cons ω (σ ∘ k'.succAbove) : Fin (n + 2) → ι) :=
      le_of_le_of_eq (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) k'.succ)
        (congrArg (cechInter 𝔘) ek)
    rw [W02zH.term_eq (pushRestrict F (𝔘 ω)).1 𝔘 d (Fin.cons ω σ) k'.succ _ ek hle]
    rw [W02zH.sum_term F 𝔘 ω σ k' hle, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  rw [Finset.sum_congr rfl (fun k' _ => key k')] at hS
  rw [T0, Finset.sum_neg_distrib] at hS
  have hfin := add_neg_eq_zero.mp hS
  simp only [Fin.val_zero, pow_zero, one_smul] at hfin
  exact hfin.symm
end N1
theorem pushRestrict_cocycle_cobdry : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (n : ℕ) (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = d
  := @N1.pushRestrict_cocycle_cobdry
namespace N5
theorem pushRestrict_map_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0), κ.map (pushRestrict F (𝔘 ω)) d hd = 0 := by
  intro X _ ι 𝔘 n κ F ω d hd
  obtain ⟨b, hb⟩ := pushRestrict_cocycle_cobdry 𝔘 F ω n d hd
  subst hb
  exact κ.map_coboundary _ b hd
end N5
theorem pushRestrict_map_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0), κ.map (pushRestrict F (𝔘 ω)) d hd = 0
  := @N5.pushRestrict_map_zero
namespace N0















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hyp1 hyp2 ι 𝔘 _hcov κ F hLeray ω
  have key : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    obtain ⟨y, hy⟩ := pushRestrict_lift n hyp1 hyp2 F (𝔘 ω) x
    obtain ⟨c, hc, rfl⟩ := hLeray y
    rw [← hy, ← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc (cechMap_unit_cocycle 𝔘 F ω n c hc)]
    exact pushRestrict_map_zero 𝔘 n κ F ω _ _
  exact ⟨fun a b => by rw [key a, key b]⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
