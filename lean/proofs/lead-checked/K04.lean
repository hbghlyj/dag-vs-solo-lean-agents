import Mathlib

/-! No-outline target, lead-with-checked-doubts comparison, run K04, with a lead (v10: lead + 3 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem boundary_closed_empty_interior : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) \ (U : Set X)) ∧ interior (closure (U : Set X) \ (U : Set X)) = ∅ := by
  intro X U
  refine ⟨?_, ?_⟩
  · rw [Set.diff_eq]
    exact isClosed_closure.inter U.isOpen.isClosed_compl
  · ext x
    constructor
    · intro hx
      have hsub : interior (closure (U : Set X) \ (U : Set X)) ⊆ closure (U : Set X) \ (U : Set X) := interior_subset
      have hxU : x ∈ closure (U : Set X) := (hsub hx).1
      obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hxU _ isOpen_interior hx
      exact absurd hyU (hsub hyV).2
    · intro hx
      simp at hx
end N1
theorem boundary_closed_empty_interior : ∀ {X : TopCat.{u}} (U : Opens X),
    IsClosed (closure (U : Set X) \ (U : Set X)) ∧ interior (closure (U : Set X) \ (U : Set X)) = ∅
  := @N1.boundary_closed_empty_interior
namespace N7
theorem coker_proj_stalk_surj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) := by
  intro X F U x
  have hLS : TopCat.Presheaf.IsLocallySurjective (cokernel.π (unitPushRestrict F U)).hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi (cokernel.π (unitPushRestrict F U))).2 inferInstance
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).1 hLS x
end N7
theorem coker_proj_stalk_surj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom)
  := @N7.coker_proj_stalk_surj
namespace N8
theorem unit_stalk_surj_of_mem {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hxU : x ∈ U) :
    Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro t
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hm : x ∈ V ⊓ U := by simp [hxV, hxU]
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hm) s, ?_⟩
  have key0 := TopCat.Presheaf.stalkFunctor_map_germ (C := AddCommGrpCat.{u}) (V ⊓ U) x hm
    (unitPushRestrict F U).hom
  have key : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (unitPushRestrict F U).hom) (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hm) s)
      = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hm)
          (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op (V ⊓ U))) s) :=
    ConcreteCategory.congr_hom key0 s
  rw [key]
  have h2 := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x
    hm s
  exact h2
end N8
theorem unit_stalk_surj_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N8.unit_stalk_surj_of_mem
namespace N9
theorem pushRestrict_stalk_subsingleton : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1) := by
  intro X F U x hx
  let W : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxW : x ∈ W := hx
  have hdisj : ∀ V : Opens X, V ≤ W → V ⊓ U = ⊥ := by
    intro V hVW
    apply le_bot_iff.mp
    intro y hy
    exact absurd (subset_closure hy.2 : y ∈ closure (U : Set X)) (hVW hy.1)
  have hzero : ∀ a : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1, a = 0 := by
    intro a
    obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
    let V' : Opens X := V ⊓ W
    have hV'x : x ∈ V' := ⟨hV, hxW⟩
    have hle : V' ≤ V := inf_le_left
    have hVW : V' ≤ W := inf_le_right
    have hT : IsTerminal (F.1.obj (op (V' ⊓ U))) := TopCat.Sheaf.isTerminalOfEqEmpty F (hdisj V' hVW)
    have hsub0 : ∀ t : (pushRestrict F U).1.obj (op V'), t = 0 := by
      intro t
      have hz : Subsingleton (F.1.obj (op (V' ⊓ U))) := AddCommGrpCat.subsingleton_of_isZero (IsTerminal.isZero hT)
      exact @Subsingleton.elim _ hz t 0
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE hle) x hV'x s]
    rw [hsub0 ((pushRestrict F U).1.map (homOfLE hle).op s)]
    exact map_zero _
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N9
theorem pushRestrict_stalk_subsingleton : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1)
  := @N9.pushRestrict_stalk_subsingleton
namespace N2









theorem coker_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) \ (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  let S := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hcomp : ∀ a : S.obj F.1, (S.map (cokernel.π (unitPushRestrict F U)).hom) ((S.map (unitPushRestrict F U).hom) a) = 0 := by
    intro a
    have h0 : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 := by
      exact congrArg (fun φ => φ.hom) (cokernel.condition (unitPushRestrict F U))
    have h1 : S.map (unitPushRestrict F U).hom ≫ S.map (cokernel.π (unitPushRestrict F U)).hom = 0 := by
      rw [← S.map_comp, h0]
      exact S.map_zero _ _
    have h2 := congrArg (fun φ : S.obj F.1 ⟶ S.obj (cokernel (unitPushRestrict F U)).1 => (ConcreteCategory.hom φ) a) h1
    simpa [ConcreteCategory.comp_apply] using h2
  have hall : ∀ c : S.obj (cokernel (unitPushRestrict F U)).1, c = 0 := by
    by_cases hxU : x ∈ U
    · intro c
      obtain ⟨b, rfl⟩ := coker_proj_stalk_surj F U x c
      obtain ⟨a, ha⟩ := unit_stalk_surj_of_mem F U x hxU b
      rw [← ha]
      exact hcomp a
    · have hJ := pushRestrict_stalk_subsingleton F U x (fun h => hx ⟨h, hxU⟩)
      intro c
      obtain ⟨b, rfl⟩ := coker_proj_stalk_surj F U x c
      rw [@Subsingleton.elim _ hJ b 0, map_zero]
  have hsub : Subsingleton (S.obj (cokernel (unitPushRestrict F U)).1) := ⟨fun a b => by rw [hall a, hall b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton (S.obj (cokernel (unitPushRestrict F U)).1)
end N2
theorem coker_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) \ (U : Set X) →
    IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.coker_unit_stalk_zero
namespace N3
theorem coker_unit_Hn1_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1)) := by
  intro X hE n hZ F U
  exact hZ (closure (U : Set X) \ (U : Set X)) (boundary_closed_empty_interior U).1 (boundary_closed_empty_interior U).2 (cokernel (unitPushRestrict F U)) (fun x hx => coker_unit_stalk_zero F U x hx)
end N3
theorem coker_unit_Hn1_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
    ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1))
  := @N3.coker_unit_Hn1_subsingleton
namespace N4
theorem unit_surj_Hn1 : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : Sheaf.H (pushRestrict F U) (n + 1)), ∃ z : Sheaf.H F (n + 1), Abelian.Ext.comp z (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) = x := by
  intro X hE n h2 hZ F U x
  have hsub := coker_unit_Hn1_subsingleton n hZ F U
  have hS2 : (ShortComplex.mk (kernel.ι (cokernel.π (unitPushRestrict F U))) (cokernel.π (unitPushRestrict F U)) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  have hS1 : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage (unitPushRestrict F U))) (Abelian.factorThruImage (unitPushRestrict F U)) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  have hx0 : Abelian.Ext.comp x (Abelian.Ext.mk₀ (cokernel.π (unitPushRestrict F U))) (add_zero _) = 0 :=
    @Subsingleton.elim (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1)) hsub _ _
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 x hx0
  have hK : Subsingleton (Sheaf.H (kernel (Abelian.factorThruImage (unitPushRestrict F U))) (n + 2)) :=
    h2 (kernel (Abelian.factorThruImage (unitPushRestrict F U)))
  obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 y rfl
    (@Subsingleton.elim (Sheaf.H (kernel (Abelian.factorThruImage (unitPushRestrict F U))) (n + 2)) hK _ _)
  refine ⟨z, ?_⟩
  have A1 : Abelian.Ext.comp z (Abelian.Ext.mk₀ (Abelian.factorThruImage (unitPushRestrict F U))) (add_zero _) = y := hz
  have A2 : Abelian.Ext.comp y (Abelian.Ext.mk₀ (Abelian.image.ι (unitPushRestrict F U))) (add_zero _) = x := hy
  have A3 : Abelian.Ext.mk₀ (unitPushRestrict F U) = Abelian.Ext.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage (unitPushRestrict F U))) (Abelian.Ext.mk₀ (Abelian.image.ι (unitPushRestrict F U))) (add_zero _) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  rw [A3, ← Abelian.Ext.comp_assoc, A1]
  all_goals first | exact A2 | omega
end N4
theorem unit_surj_Hn1 : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
    ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : Sheaf.H (pushRestrict F U) (n + 1)),
    ∃ z : Sheaf.H F (n + 1), Abelian.Ext.comp z (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) = x
  := @N4.unit_surj_Hn1
namespace N5
theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b := by
  intro X ι 𝔘 ω p F c hc
  have hcons : ∀ {n : ℕ} (τ : Fin (n + 1) → ι), cechInter 𝔘 (Fin.cons ω τ) = cechInter 𝔘 τ ⊓ 𝔘 ω := by
    intro n τ
    unfold cechInter
    apply le_antisymm
    · exact le_inf (le_iInf fun k : Fin (n + 1) => (iInf_le _ k.succ).trans_eq (by simp)) ((iInf_le _ 0).trans_eq (by simp))
    · refine le_iInf fun k : Fin (n + 2) => ?_
      refine Fin.cases ?_ (fun j => ?_) k
      · exact (inf_le_right).trans_eq (by simp)
      · exact (inf_le_left.trans (iInf_le _ j)).trans_eq (by simp)
  have hcomp : ∀ {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.1.obj (op C)),
      (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x)
        = (F.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    show (F.1.map (homOfLE h2).op ≫ F.1.map (homOfLE h1).op).hom x = _
    rw [← Functor.map_comp]
    rfl
  have hGmap : ∀ {V W : Opens X} (h : V ≤ W) (x : (pushRestrict F (𝔘 ω)).1.obj (op W)),
      ((pushRestrict F (𝔘 ω)).1.map (homOfLE h).op).hom x
        = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) h)).op).hom x := fun _ _ => rfl
  have hGmap2 : ∀ {V W : Opens X} (h : V ≤ W) (x : F.1.obj (op (W ⊓ 𝔘 ω))),
      ((pushRestrict F (𝔘 ω)).1.map (homOfLE h).op).hom x
        = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) h)).op).hom x := fun _ _ => rfl
  have hη : ∀ {V : Opens X} (x : F.1.obj (op V)),
      ((unitPushRestrict F (𝔘 ω)).hom.app (op V)).hom x
        = (F.1.map (homOfLE (inf_le_left : V ⊓ 𝔘 ω ≤ V)).op).hom x := fun _ => rfl
  have hfun : ∀ {C : Opens X} (f1 f2 : Fin (p + 2) → ι) (h : f1 = f2)
      (h1 : C ≤ cechInter 𝔘 f1) (h2 : C ≤ cechInter 𝔘 f2),
      (F.1.map (homOfLE h1).op).hom (c f1) = (F.1.map (homOfLE h2).op).hom (c f2) := by
    intro C f1 f2 h h1 h2
    subst h
    rfl
  refine ⟨fun τ => (F.1.map (homOfLE (le_of_eq (hcons τ).symm)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hz : (0 : CechCochain F.1 𝔘 (p + 2)) (Fin.cons ω σ) = 0 := rfl
  have hL := congrFun hc (Fin.cons ω σ)
  simp only [cechD] at hL
  rw [hz, Fin.sum_univ_succ] at hL
  have hA := congrArg (fun x => (F.1.map (homOfLE (le_of_eq (hcons σ).symm)).op).hom x) hL
  simp only [map_add, map_sum, map_zsmul, map_zero] at hA
  have e0 : (Fin.cons ω σ ∘ Fin.succAbove 0) = σ := by
    funext i
    simp
  have ek : ∀ i : Fin (p + 2), (Fin.cons ω σ ∘ i.succ.succAbove) = Fin.cons ω (σ ∘ i.succAbove) := by
    intro i
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp
  have hsumA : ∀ (i : Fin (p + 2)) (h1 : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ ∘ i.succ.succAbove)),
      (F.1.map (homOfLE h1).op).hom (c (Fin.cons ω σ ∘ i.succ.succAbove))
        = (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ i)).trans
            (le_of_eq (hcons (σ ∘ i.succAbove)).symm))).op).hom (c (Fin.cons ω (σ ∘ i.succAbove))) :=
    fun i h1 => hfun _ _ (ek i) h1 _
  simp only [cechMap, cechD, hη, hGmap] at hA ⊢
  simp only [hcomp] at hA ⊢
  rw [hfun _ σ e0 _ inf_le_left] at hA
  simp only [hsumA] at hA
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib] at hA
  simp only [hGmap2]
  simp only [hcomp]
  exact add_neg_eq_zero.mp hA
end N5
theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (p : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (p + 1)),
    cechD F.1 𝔘 (p + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b
  := @N5.cech_unit_coboundary
namespace N6
theorem zfin_id1 {n : ℕ} (j : Fin (n+3)) (k : Fin (n+2)) (h : k.val < j.val) (i : Fin (n+1)) :
    j.succAbove (k.succAbove i) = (k.castSucc).succAbove ((⟨j.val - 1, by omega⟩ : Fin (n+2)).succAbove i) := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp_all <;> omega

theorem zfin_id2 {n : ℕ} (j : Fin (n+3)) (k : Fin (n+2)) (h : ¬ k.val < j.val) (i : Fin (n+1)) :
    j.succAbove (k.succAbove i) = (k.succ).succAbove ((⟨j.val, by omega⟩ : Fin (n+2)).succAbove i) := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp_all <;> omega

theorem zres_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x) = (F.map (homOfLE (hAB.trans hBC)).op).hom x := by
  have key : F.map (homOfLE hBC).op ≫ F.map (homOfLE hAB).op = F.map (homOfLE (hAB.trans hBC)).op := by
    rw [← F.map_comp]; rfl
  exact congrArg (fun φ => φ.hom x) key

theorem zterm_congr {X : TopCat.{u}} {ι : Type v} (G : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) {q r : ℕ}
    (σ : Fin (q+1) → ι) (b : CechCochain G U r) (τ τ' : Fin (r+1) → ι) (h1 : cechInter U σ ≤ cechInter U τ)
    (h2 : cechInter U σ ≤ cechInter U τ') (h : τ = τ') :
    (G.map (homOfLE h1).op).hom (b τ) = (G.map (homOfLE h2).op).hom (b τ') := by
  subst h; rfl

theorem zsgn_pair1 (j k : ℕ) (h : k < j) :
    (-1:ℤ)^j * (-1:ℤ)^k + (-1:ℤ)^k * (-1:ℤ)^(j-1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]; ring

theorem zsgn_pair2 (j k : ℕ) :
    (-1:ℤ)^j * (-1:ℤ)^k + (-1:ℤ)^(k+1) * (-1:ℤ)^j = 0 := by
  rw [pow_succ]; ring

theorem zsign_cancel2 {M : Type u} [AddCommGroup M] (a b c d : ℕ) (x y : M) (hxy : x = y)
    (hs : (-1:ℤ)^a * (-1:ℤ)^c + (-1:ℤ)^b * (-1:ℤ)^d = 0) :
    (-1:ℤ)^a • (-1:ℤ)^c • x + (-1:ℤ)^b • (-1:ℤ)^d • y = 0 := by
  subst hxy
  rw [smul_smul, smul_smul, ← add_zsmul, hs, zero_zsmul]

theorem zpair_sum_zero {M : Type u} [AddCommGroup M] {n : ℕ} (T : Fin (n+3) → Fin (n+2) → M)
    (h1 : ∀ (j : Fin (n+3)) (k : Fin (n+2)) (h : k.val < j.val),
      T j k + T k.castSucc ⟨j.val - 1, by have := j.isLt; omega⟩ = 0)
    (h2 : ∀ (j : Fin (n+3)) (k : Fin (n+2)) (h : ¬ k.val < j.val),
      T j k + T k.succ ⟨j.val, by have := k.isLt; omega⟩ = 0) :
    ∑ j, ∑ k, T j k = 0 := by
  rw [show ∑ j, ∑ k, T j k = ∑ x : Fin (n+3) × Fin (n+2), T x.1 x.2 from
    (Fintype.sum_prod_type' T).symm]
  refine Finset.sum_involution
    (fun a _ => if h : a.2.val < a.1.val then
        (a.2.castSucc, ⟨a.1.val - 1, by have := a.1.isLt; omega⟩)
      else (a.2.succ, ⟨a.1.val, by have := a.2.isLt; omega⟩)) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ _
    dsimp only
    split_ifs with h
    · exact h1 j k h
    · exact h2 j k h
  · rintro ⟨j, k⟩ _ _
    dsimp only
    split_ifs with h <;> intro heq <;>
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at heq <;> omega
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨j, k⟩ _
    by_cases h : k.val < j.val
    · have hc : ¬ (j.val - 1 < k.val) := by omega
      simp [h, hc, Fin.ext_iff] <;> omega
    · have hc : j.val < k.val + 1 := by omega
      simp [h, hc, Fin.ext_iff] <;> omega

theorem cechD_cechD {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ) (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (b : CechCochain G.1 𝔘 p) :
    cechD G.1 𝔘 (p + 1) (cechD G.1 𝔘 p b) = 0 := by
  funext σ
  simp only [cechD, Pi.zero_apply, map_sum, map_zsmul, Finset.smul_sum]
  refine zpair_sum_zero (n := p) (fun j k => (-1:ℤ)^(j:ℕ) • (-1:ℤ)^(k:ℕ) •
    (G.1.map (homOfLE (cechInter_le 𝔘 σ j)).op).hom
      ((G.1.map (homOfLE (cechInter_le 𝔘 (σ ∘ j.succAbove) k)).op).hom
        (b (σ ∘ j.succAbove ∘ k.succAbove)))) ?_ ?_
  · intro j k h
    dsimp only
    rw [zres_comp, zres_comp]
    refine zsign_cancel2 _ _ _ _ _ _ (zterm_congr G.1 𝔘 σ b _ _ _ _ ?_) (zsgn_pair1 _ _ h)
    funext i
    exact congrArg σ (zfin_id1 j k h i)
  · intro j k h
    dsimp only
    rw [zres_comp, zres_comp]
    refine zsign_cancel2 _ _ _ _ _ _ (zterm_congr G.1 𝔘 σ b _ _ _ _ ?_) (zsgn_pair2 _ _)
    funext i
    exact congrArg σ (zfin_id2 j k h i)
end N6
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ)
    (G : TopCat.Sheaf AddCommGrpCat.{u} X) (b : CechCochain G.1 𝔘 p),
    cechD G.1 𝔘 (p + 1) (cechD G.1 𝔘 p b) = 0
  := @N6.cechD_cechD
namespace N0



































theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h1 h2 ι 𝔘 _ κ F hLeray ω
  -- a class κ.map G c' hc' vanishes when c' is a Čech coboundary
  have key : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} X) (c' : CechCochain G.1 𝔘 (n + 1))
      (hc' : cechD G.1 𝔘 (n + 1) c' = 0) (b : CechCochain G.1 𝔘 n),
      c' = cechD G.1 𝔘 n b → κ.map G c' hc' = 0 := by
    rintro G c' hc' b rfl
    exact κ.map_coboundary G b (cechD_cechD 𝔘 n G b)
  have hsub : ∀ a : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), a = 0 := by
    intro a
    obtain ⟨z, hz⟩ := unit_surj_Hn1 n h1 h2 F (𝔘 ω) a
    obtain ⟨c, hc, hzc⟩ := hLeray z
    obtain ⟨b, hb⟩ := cech_unit_coboundary 𝔘 ω n F c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [hb]; exact cechD_cechD 𝔘 n (pushRestrict F (𝔘 ω)) b
    have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
    rw [← hz, ← hzc, ← hnat]
    exact key _ _ _ b hb
  exact ⟨fun a b' => by rw [hsub a, hsub b']⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
