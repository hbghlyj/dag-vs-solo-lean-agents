import Mathlib

/-! No-outline round (platform v7.1, true-record framing, xhigh), team run OT1: assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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
theorem frontier_facts : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (frontier (U : Set X)) ∧ interior (frontier (U : Set X)) = ∅ := by
  intro X U
  refine ⟨isClosed_frontier, ?_⟩
  have hc : IsClosed (U : Set X)ᶜ := U.isOpen.isClosed_compl
  rw [← frontier_compl]
  exact interior_frontier hc
end N1
theorem frontier_facts : ∀ {X : TopCat.{u}} (U : Opens X),
      IsClosed (frontier (U : Set X)) ∧ interior (frontier (U : Set X)) = ∅
  := @N1.frontier_facts
namespace N4
theorem ext_exact_at_middle : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    ∀ {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : Sheaf.H G (n + 1)),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (Limits.cokernel.π η)) (add_zero (n + 1)) = 0 →
        ∃ z : Sheaf.H F (n + 1), Abelian.Ext.comp z (Abelian.Ext.mk₀ η) (add_zero (n + 1)) = x := by
  intro X _ n h2 F G η x hx
  -- short exact 0 -> image η -> G -> cokernel η -> 0 (image η is the kernel of the cokernel projection)
  have hA := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (Limits.cokernel.π η)) inferInstance inferInstance
  -- kernel.ι η ≫ factorThruImage η = 0, since image.ι is mono
  have hz : Limits.kernel.ι η ≫ Abelian.factorThruImage η = 0 := by
    rw [← cancel_mono (Abelian.image.ι η)]
    simp
  -- kernel.ι η is the kernel of the epi factorThruImage η
  have hlim : IsLimit (KernelFork.ofι (Limits.kernel.ι η) hz) := by
    refine Fork.IsLimit.mk _ (fun s => Limits.kernel.lift η s.ι ?_) ?_ ?_
    · have hs := s.condition
      have h3 : s.ι ≫ Abelian.factorThruImage η ≫ Abelian.image.ι η = 0 := by
        rw [← Category.assoc, hs]; simp
      rw [Abelian.image.fac] at h3
      exact h3
    · intro s; simp
    · intro s m hm
      apply (cancel_mono (Limits.kernel.ι η)).1
      simp
      exact hm
  -- short exact 0 -> kernel η -> F -> image η -> 0
  let S := ShortComplex.mk (Limits.kernel.ι η) (Abelian.factorThruImage η) hz
  have hB := ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel S hlim) inferInstance inferInstance
  obtain ⟨xI, hxI⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hA x hx
  obtain ⟨xF, hxF⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hB xI rfl
    (Subsingleton.elim (α := Sheaf.H (Limits.kernel η) (n + 2)) _ 0)
  refine ⟨xF, ?_⟩
  have hfac : Abelian.factorThruImage η ≫ Limits.kernel.ι (Limits.cokernel.π η) = η :=
    Abelian.image.fac η
  rw [← hxI, ← hxF, Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀, hfac]
  all_goals rfl
end N4
theorem ext_exact_at_middle : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    ∀ {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : Sheaf.H G (n + 1)),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (Limits.cokernel.π η)) (add_zero (n + 1)) = 0 →
        ∃ z : Sheaf.H F (n + 1), Abelian.Ext.comp z (Abelian.Ext.mk₀ η) (add_zero (n + 1)) = x
  := @N4.ext_exact_at_middle
namespace N6
theorem stalk_unit_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ (U : Set X) → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1) := by
  intro X F U x hxU
  have hxU' : x ∈ U := hxU
  have hcomp : ∀ (A B C : Opens X) (hAB : A ≤ B) (hBC : B ≤ C) (r : F.1.obj (op C)),
      ConcreteCategory.hom (F.1.map (homOfLE (hAB.trans hBC)).op) r = ConcreteCategory.hom (F.1.map (homOfLE hAB).op) (ConcreteCategory.hom (F.1.map (homOfLE hBC).op) r) := by
    intro A B C hAB hBC r
    rw [← ConcreteCategory.comp_apply, ← F.1.map_comp]
    rfl
  have hb : Function.Bijective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1)) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨O, hxO, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 a
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at ha
      have ha' : ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 O x hxO) (ConcreteCategory.hom ((unitPushRestrict F U).1.app (op O)) s) = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 O x hxO) 0 := by
        rw [ha]
        exact (map_zero _).symm
      obtain ⟨W, hxW, iU, iV, h⟩ := TopCat.Presheaf.germ_eq (pushRestrict F U).1 x hxO hxO _ _ ha'
      rw [map_zero] at h
      have hAB : W ⊓ U ≤ O ⊓ U := inf_le_inf_right U iU.le
      have hBC : O ⊓ U ≤ O := inf_le_left
      have hres : ConcreteCategory.hom (F.1.map (homOfLE (hAB.trans hBC)).op) s = 0 := by
        rw [hcomp (W ⊓ U) (O ⊓ U) O hAB hBC s]
        exact h
      rw [← TopCat.Presheaf.germ_res_apply F.1 (homOfLE (hAB.trans hBC)) x (by simp [hxW, hxU']) s, hres]
      exact map_zero _
    · intro t
      obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
      let s' : F.1.obj (op (V ⊓ U)) := s
      refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x (by simp [hV, hxU']) s', ?_⟩
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
      rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x (by simp [hV, hxU']) s]
      rfl
  have hI : IsIso ((CategoryTheory.forget AddCommGrpCat.{u}).map ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1)) := (isIso_iff_bijective _).mpr hb
  exact isIso_of_reflects_iso _ (CategoryTheory.forget AddCommGrpCat.{u})
end N6
theorem stalk_unit_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
      x ∈ (U : Set X) →
        IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1)
  := @N6.stalk_unit_iso
namespace N7
theorem stalk_pushRestrict_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  let W : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxW : x ∈ W := hx
  have hWU : W ⊓ U = ⊥ := by
    ext y
    exact ⟨fun h => absurd (subset_closure h.2) (show y ∉ closure (U : Set X) from h.1),
      fun h => absurd h (by simp)⟩
  have hsub : ∀ V0 : Opens X, V0 ⊓ U = ⊥ → ∀ t : (pushRestrict F U).1.obj (op V0), t = 0 := by
    intro V0 hV0 t
    have hT : IsTerminal (F.1.obj (op (V0 ⊓ U))) := by
      rw [hV0]
      exact TopCat.Sheaf.isTerminalOfEmpty F
    have hS : Subsingleton ((pushRestrict F U).1.obj (op V0)) :=
      AddCommGrpCat.subsingleton_of_isZero hT.isZero
    exact Subsingleton.elim _ _
  have gz : ∀ (V : Opens X) (hV : x ∈ V) (s : (pushRestrict F U).1.obj (op V)),
      (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hV)) s = 0 := by
    intro V hV s
    have hVWU : (V ⊓ W) ⊓ U = ⊥ := by
      rw [inf_assoc, hWU, inf_bot_eq]
    have h1 := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ W ≤ V)) x ⟨hV, hxW⟩ s
    have h2 := hsub (V ⊓ W) hVWU ((ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)) s)
    rw [← h1, h2, map_zero]
  apply AddCommGrpCat.isZero_iff_subsingleton.mpr
  refine ⟨fun a b => ?_⟩
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ a
  obtain ⟨V', hV', s', rfl⟩ := TopCat.Presheaf.exists_germ_eq _ b
  rw [gz V hV s, gz V' hV' s']
end N7
theorem stalk_pushRestrict_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
      x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N7.stalk_pushRestrict_zero
namespace N10
theorem stalk_epi_of_epi : ∀ {X : TopCat.{u}} {B C : TopCat.Sheaf AddCommGrpCat.{u} X} (π : B ⟶ C) [Epi π] (x : X),
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.1) := by
  intro X B C π _ x
  -- an epi of sheaves is locally surjective, which is the same as locally surjective on presheaves
  have h1 : CategoryTheory.Sheaf.IsLocallySurjective π :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} (J := Opens.grothendieckTopology X) π).2 inferInstance
  have h2 : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) π.1 :=
    (CategoryTheory.Sheaf.isLocallySurjective_sheafToPresheaf_map_iff π).1 h1
  -- local surjectivity of presheaves is surjectivity on all stalks
  have h4 := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks π.1).1 h2 x
  exact (AddCommGrpCat.epi_iff_surjective _).2 h4
end N10
theorem stalk_epi_of_epi : ∀ {X : TopCat.{u}} {B C : TopCat.Sheaf AddCommGrpCat.{u} X} (π : B ⟶ C) [Epi π] (x : X),
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.1)
  := @N10.stalk_epi_of_epi
namespace N8




theorem stalk_cokernel_of_iso : ∀ {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (x : X),
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.1) →
      IsZero (TopCat.Presheaf.stalk (Limits.cokernel f).1 x) := by
  intro X A B f x hf
  have hE : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.cokernel.π f).1) :=
    stalk_epi_of_epi (Limits.cokernel.π f) x
  have h0 : f.1 ≫ (Limits.cokernel.π f).1 = 0 := congrArg (fun g : A ⟶ _ => g.1) (cokernel.condition f)
  have hc : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.1) ≫
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.cokernel.π f).1) = 0 := by
    rw [← Functor.map_comp, h0, Functor.map_zero]
  have hz : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.cokernel.π f).1 = 0 := by
    apply (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.1)).1
    rw [comp_zero]
    exact hc
  show IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (Limits.cokernel f).1)
  exact IsZero.of_epi_eq_zero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.cokernel.π f).1) hz
end N8
theorem stalk_cokernel_of_iso : ∀ {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (x : X),
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.1) →
        IsZero (TopCat.Presheaf.stalk (Limits.cokernel f).1 x)
  := @N8.stalk_cokernel_of_iso
namespace N9
theorem stalk_cokernel_of_zero : ∀ {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (x : X), IsZero (TopCat.Presheaf.stalk B.1 x) → IsZero (TopCat.Presheaf.stalk (Limits.cokernel f).1 x) := by
  intro X A B f x hB
  have hepi : Epi (Limits.cokernel.π f) := inferInstance
  have hloc : CategoryTheory.Sheaf.IsLocallySurjective (Limits.cokernel.π f) :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} (Limits.cokernel.π f)).2 hepi
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (Limits.cokernel.π f).hom).1 hloc x
  have hep : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.cokernel.π f).hom) :=
    (AddCommGrpCat.epi_iff_surjective _).2 hsurj
  exact @CategoryTheory.Limits.IsZero.of_epi _ _ _ _ _ _ hep hB
end N9
theorem stalk_cokernel_of_zero : ∀ {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (x : X),
      IsZero (TopCat.Presheaf.stalk B.1 x) →
        IsZero (TopCat.Presheaf.stalk (Limits.cokernel f).1 x)
  := @N9.stalk_cokernel_of_zero
namespace N5
























theorem cokernel_unit_stalk_zero :
    ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
      x ∉ frontier (U : Set X) →
        IsZero (TopCat.Presheaf.stalk (Limits.cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  by_cases hxU : x ∈ (U : Set X)
  · exact stalk_cokernel_of_iso F (pushRestrict F U) (unitPushRestrict F U) x
      (stalk_unit_iso F U x hxU)
  · have hxc : x ∉ closure (U : Set X) :=
      fun hc => hx ⟨hc, by rw [U.isOpen.interior_eq]; exact hxU⟩
    exact stalk_cokernel_of_zero F (pushRestrict F U) (unitPushRestrict F U) x
      (stalk_pushRestrict_zero F U x hxc)
end N5
theorem cokernel_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (Limits.cokernel (unitPushRestrict F U)).1 x)
  := @N5.cokernel_unit_stalk_zero
namespace N2











theorem unit_exact : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
      ∃ (C : TopCat.Sheaf AddCommGrpCat.{u} X) (q : pushRestrict F U ⟶ C),
        (∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk C.1 x)) ∧
        ∀ x : Sheaf.H (pushRestrict F U) (n + 1),
          Abelian.Ext.comp x (Abelian.Ext.mk₀ q) (add_zero (n + 1)) = 0 →
            ∃ z : Sheaf.H F (n + 1),
              Abelian.Ext.comp z (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = x := by
  intro X _ n h2 F U
  exact ⟨Limits.cokernel (unitPushRestrict F U), Limits.cokernel.π (unitPushRestrict F U),
    fun x hx => cokernel_unit_stalk_zero F U x hx,
    fun x hx => ext_exact_at_middle n h2 (unitPushRestrict F U) x hx⟩
end N2
theorem unit_exact : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∃ (C : TopCat.Sheaf AddCommGrpCat.{u} X) (q : pushRestrict F U ⟶ C),
      (∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk C.1 x)) ∧
      ∀ x : Sheaf.H (pushRestrict F U) (n + 1),
        Abelian.Ext.comp x (Abelian.Ext.mk₀ q) (add_zero (n + 1)) = 0 →
          ∃ z : Sheaf.H F (n + 1),
            Abelian.Ext.comp z (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = x
  := @N2.unit_exact
namespace N11
theorem cechInter_cons : ∀ {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {p : ℕ} (ω : ι) (σ : Fin (p + 1) → ι),
    cechInter U (Fin.cons ω σ) = U ω ⊓ cechInter U σ := by
  intro X ι U p ω σ
  unfold cechInter
  refine le_antisymm (le_inf (iInf_le_of_le 0 (by simp)) (le_iInf fun k => iInf_le_of_le k.succ (by simp))) ?_
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => simp
  | succ j =>
    simp only [Fin.cons_succ]
    exact inf_le_right.trans (iInf_le (fun i => U (σ i)) j)
end N11
theorem cechInter_cons : ∀ {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {p : ℕ} (ω : ι) (σ : Fin (p + 1) → ι),
    cechInter U (Fin.cons ω σ) = U ω ⊓ cechInter U σ
  := @N11.cechInter_cons
namespace N12
theorem cechD_cechMap : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p),
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  intro X ι F G f 𝔘 p c
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have h := congrArg (fun φ => φ.hom (c (σ ∘ k.succAbove))) (f.naturality (homOfLE (cechInter_le 𝔘 σ k)).op)
  exact h.symm
end N12
theorem cechD_cechMap : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p),
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c)
  := @N12.cechD_cechMap
namespace N13
theorem cech_unit_identity : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (fun σ => (F.1.map (homOfLE (show cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) from le_of_eq (by rw [cechInter_cons, inf_comm]))).op).hom (c (Fin.cons ω σ))) := by
  intro X ι 𝔘 n F ω c hc
  have hD : ∀ {p : ℕ} (G : TopCat.Presheaf AddCommGrpCat.{u} X) (b : CechCochain G 𝔘 p) (σ : Fin (p + 2) → ι),
      cechD G 𝔘 p b σ = ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) • (G.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom (b (σ ∘ k.succAbove)) :=
    fun _ _ _ => rfl
  have tr : ∀ {m : ℕ} (P' : TopCat.Presheaf AddCommGrpCat.{u} X) (A : Opens X) (d : CechCochain P' 𝔘 m)
      (t t' : Fin (m + 1) → ι) (h : t = t') (hA : A ≤ cechInter 𝔘 t) (hA' : A ≤ cechInter 𝔘 t'),
      (P'.map (homOfLE hA).op).hom (d t) = (P'.map (homOfLE hA').op).hom (d t') := by
    intro m P' A d t t' h hA hA'
    subst h
    rfl
  have comp2 : ∀ {V W Z : Opens X} (h1 : V ≤ W) (h2 : W ≤ Z) (x : F.1.obj (op Z)),
      (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x) = (F.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro V W Z h1 h2 x
    exact (congrArg (fun g => g.hom x) (F.1.map_comp (homOfLE h2).op (homOfLE h1).op)).symm
  funext σ
  have hk := congrFun hc (Fin.cons ω σ)
  rw [hD, Fin.sum_univ_succ] at hk
  refine Eq.trans ?_ (hD _ _ σ).symm
  have hBA : cechInter 𝔘 (Fin.cons ω σ) = cechInter 𝔘 σ ⊓ 𝔘 ω := by
    rw [cechInter_cons, inf_comm]
  have hle2 : cechInter 𝔘 (Fin.cons ω σ) ≤ cechInter 𝔘 σ ⊓ 𝔘 ω := le_of_eq hBA
  have hle1 : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := le_of_eq hBA.symm
  have hAσ : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ := inf_le_left
  have hτσ : cechInter 𝔘 (Fin.cons ω σ) ≤ cechInter 𝔘 σ := hle2.trans hAσ
  have hψφ : ∀ x : F.1.obj (op (cechInter 𝔘 σ ⊓ 𝔘 ω)),
      (F.1.map (homOfLE hle1).op).hom ((F.1.map (homOfLE hle2).op).hom x) = x := by
    intro x
    have h1 : F.1.map (homOfLE hle2).op ≫ F.1.map (homOfLE hle1).op = 𝟙 _ := by
      rw [← F.1.map_comp]; exact F.1.map_id _
    exact congrArg (fun g => g.hom x) h1
  -- tuple identities
  have h0 : (Fin.cons ω σ : Fin (n + 1 + 1 + 1) → ι) ∘ Fin.succAbove 0 = σ := by
    funext i; simp
  have hj : ∀ j : Fin (n + 1 + 1), (Fin.cons ω σ : Fin (n + 1 + 1 + 1) → ι) ∘ (Fin.succ j).succAbove = Fin.cons ω (σ ∘ Fin.succAbove j) := by
    intro j
    funext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp
    · simp [Fin.succ_succAbove_succ]
  have hτ : ∀ j : Fin (n + 1 + 1), cechInter 𝔘 (Fin.cons ω σ) ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ Fin.succAbove j)) :=
    fun j => hle2.trans ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)).trans (le_of_eq (by rw [cechInter_cons, inf_comm])))
  -- transports of the terms of hk
  have e0 := tr F.1 (cechInter 𝔘 (Fin.cons ω σ)) c _ _ h0 (cechInter_le 𝔘 (Fin.cons ω σ) 0) hτσ
  have ej : ∀ j : Fin (n + 1 + 1), (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j))).op).hom (c (Fin.cons ω σ ∘ (Fin.succ j).succAbove)) = (F.1.map (homOfLE (hτ j)).op).hom (c (Fin.cons ω (σ ∘ Fin.succAbove j))) :=
    fun j => tr F.1 (cechInter 𝔘 (Fin.cons ω σ)) c _ _ (hj j) _ _
  simp only [e0, ej, pow_zero, one_smul, Pi.zero_apply] at hk
  have hsum : ∑ i : Fin (n + 1 + 1), ((-1 : ℤ) ^ ((Fin.succ i : Fin (n + 1 + 1 + 1)) : ℕ)) • (F.1.map (homOfLE (hτ i)).op).hom (c (Fin.cons ω (σ ∘ Fin.succAbove i)))
      = -∑ i : Fin (n + 1 + 1), ((-1 : ℤ) ^ (i : ℕ)) • (F.1.map (homOfLE (hτ i)).op).hom (c (Fin.cons ω (σ ∘ Fin.succAbove i))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  have hT0 : (F.1.map (homOfLE hτσ).op).hom (c σ) = ∑ i : Fin (n + 1 + 1), ((-1 : ℤ) ^ (i : ℕ)) • (F.1.map (homOfLE (hτ i)).op).hom (c (Fin.cons ω (σ ∘ Fin.succAbove i))) := by
    have h' := eq_neg_of_add_eq_zero_left hk
    simp only [Fin.val_zero, pow_zero, one_smul] at h'
    rw [h', hsum, neg_neg]
  refine (hψφ _).symm.trans ((congrArg (fun y => (F.1.map (homOfLE hle1).op).hom y) ?_).trans (hψφ _))
  show (F.1.map (homOfLE hle2).op).hom ((F.1.map (homOfLE hAσ).op).hom (c σ)) = _
  rw [comp2 hle2 hAσ, hT0]
  refine Eq.trans ?_ (map_sum (AddCommGrpCat.Hom.hom (F.1.map (homOfLE hle2).op)) _ _).symm
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Eq.trans ?_ (map_zsmul (AddCommGrpCat.Hom.hom (F.1.map (homOfLE hle2).op)) _ _).symm
  congr 1
  have hRk : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (σ ∘ Fin.succAbove k) ⊓ 𝔘 ω := inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)
  have hBk : cechInter 𝔘 (σ ∘ Fin.succAbove k) ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ Fin.succAbove k)) := le_of_eq (by rw [cechInter_cons, inf_comm])
  exact ((congrArg (fun y => (F.1.map (homOfLE hle2).op).hom y) (comp2 hRk hBk _)).trans (comp2 hle2 (hRk.trans hBk) _)).symm
end N13
theorem cech_unit_identity : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (fun σ => (F.1.map (homOfLE (show cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) from le_of_eq (by rw [cechInter_cons, inf_comm]))).op).hom (c (Fin.cons ω σ)))
  := @N13.cech_unit_identity
namespace N3













theorem cech_null : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ ι 𝔘 n κ F ω c hc
  have aux : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} X) (x : CechCochain G.1 𝔘 (n + 1)) (h : cechD G.1 𝔘 (n + 1) x = 0) (b : CechCochain G.1 𝔘 n), x = cechD G.1 𝔘 n b → κ.map G x h = 0 := by
    intro G x h b hx
    subst hx
    exact κ.map_coboundary G b h
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [cechD_cechMap, hc]
    funext σ
    exact map_zero _
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
  apply aux (pushRestrict F (𝔘 ω)) _ hc' (fun σ => (F.1.map (homOfLE (show cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) from le_of_eq (by rw [cechInter_cons, inf_comm]))).op).hom (c (Fin.cons ω σ)))
  exact cech_unit_identity 𝔘 n F ω c hc
end N3
theorem cech_null : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v}
    (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0),
    Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N3.cech_null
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
  intro X _ n h2 hZ ι 𝔘 _hcov κ F hLeray ω
  obtain ⟨C, q, hC, hex⟩ := unit_exact n h2 F (𝔘 ω)
  have hsub : Subsingleton (Sheaf.H C (n + 1)) :=
    hZ (frontier (𝔘 ω : Set X)) (frontier_facts (𝔘 ω)).1 (frontier_facts (𝔘 ω)).2 C hC
  have key : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    obtain ⟨z, hz⟩ := hex x (Subsingleton.elim _ 0)
    obtain ⟨c, hc, hcz⟩ := hLeray z
    rw [← hz, ← hcz]
    exact cech_null 𝔘 n κ F ω c hc
  constructor
  intro a b
  exact (key a).trans (key b).symm
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
