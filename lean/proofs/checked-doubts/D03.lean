import Mathlib

/-! No-outline target, checked-doubts comparison, run D03, with checked doubts (v9: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem H_surj_of_epi : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → ∀ (F I : TopCat.Sheaf AddCommGrpCat.{u} X) (e : F ⟶ I), Epi e → ∀ (y : Sheaf.H I (n + 1)), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ e) (add_zero _) = y := by
  intro X _ n hvan F I e he y
  let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) := ShortComplex.mk (kernel.ι e) e (kernel.condition e)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel e) inferInstance he
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS y (n₁ := n + 2) rfl (Subsingleton.elim _ _)
  exact ⟨x, hx⟩
end N1
theorem H_surj_of_epi : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    ∀ (F I : TopCat.Sheaf AddCommGrpCat.{u} X) (e : F ⟶ I), Epi e → ∀ (y : Sheaf.H I (n + 1)),
    ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ e) (add_zero _) = y
  := @N1.H_surj_of_epi
namespace N2
theorem exact_middle_H : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (I G C : TopCat.Sheaf AddCommGrpCat.{u} X) (i : I ⟶ G) (p : G ⟶ C) (hw : i ≫ p = 0), ShortComplex.ShortExact (ShortComplex.mk i p hw) → Subsingleton (Sheaf.H C (n + 1)) → ∀ (x : Sheaf.H G (n + 1)), ∃ y : Sheaf.H I (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ i) (add_zero _) = x := by
  intro X _ n I G C i p hw hS hC x
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS x (Subsingleton.elim (α := Sheaf.H C (n + 1)) _ _)
  exact ⟨y, hy⟩
end N2
theorem exact_middle_H : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (I G C : TopCat.Sheaf AddCommGrpCat.{u} X) (i : I ⟶ G) (p : G ⟶ C) (hw : i ≫ p = 0),
    ShortComplex.ShortExact (ShortComplex.mk i p hw) →
    Subsingleton (Sheaf.H C (n + 1)) → ∀ (x : Sheaf.H G (n + 1)),
    ∃ y : Sheaf.H I (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ i) (add_zero _) = x
  := @N2.exact_middle_H
namespace N11
theorem stalk_surjective_of_epi : ∀ {X : TopCat.{u}} {A C : TopCat.Sheaf AddCommGrpCat.{u} X} (p : A ⟶ C) [Epi p] (x : X), Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p.hom).hom := by
  intro X A C p _ x
  have h : CategoryTheory.Sheaf.IsLocallySurjective p := (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} (J := Opens.grothendieckTopology X) p).mpr inferInstance
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks p.hom).mp h x
end N11
theorem stalk_surjective_of_epi : ∀ {X : TopCat.{u}} {A C : TopCat.Sheaf AddCommGrpCat.{u} X} (p : A ⟶ C) [Epi p] (x : X),
    Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p.hom).hom
  := @N11.stalk_surjective_of_epi
namespace N14
theorem sheaf_bot_subsingleton : ∀ {X : TopCat.{u}} (G : TopCat.Sheaf AddCommGrpCat.{u} X),
    Subsingleton ((G.1.obj (Opposite.op (⊥ : Opens X)) : AddCommGrpCat.{u})) := by
  intro X G
  have hcov : (⊥ : Sieve (⊥ : Opens X)) ∈ (Opens.grothendieckTopology X) ⊥ := by
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    exact absurd hx (by simp)
  have key : ∀ (E : AddCommGrpCat.{u}) (t₁ t₂ : E ⟶ G.1.obj (Opposite.op (⊥ : Opens X))), t₁ = t₂ := by
    intro E t₁ t₂
    have hS := (G.2 E) (⊥ : Sieve (⊥ : Opens X)) hcov
    let fam : Presieve.FamilyOfElements (G.1 ⋙ coyoneda.obj (Opposite.op E)) (⊥ : Sieve (⊥ : Opens X)).arrows :=
      fun Y f hf => False.elim hf
    have hcompat : fam.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ H₁
      exact False.elim H₁
    obtain ⟨t, _, hu⟩ := hS fam hcompat
    have h₁ : fam.IsAmalgamation t₁ := fun Y f hf => False.elim hf
    have h₂ : fam.IsAmalgamation t₂ := fun Y f hf => False.elim hf
    exact (hu t₁ h₁).trans (hu t₂ h₂).symm
  have h0 : 𝟙 (G.1.obj (Opposite.op (⊥ : Opens X))) = 0 := key _ _ _
  refine ⟨fun a b => ?_⟩
  have ha : a = 0 := by simpa using congrArg (fun f => AddCommGrpCat.Hom.hom f a) h0
  have hb : b = 0 := by simpa using congrArg (fun f => AddCommGrpCat.Hom.hom f b) h0
  rw [ha, hb]
end N14
theorem sheaf_bot_subsingleton : ∀ {X : TopCat.{u}} (G : TopCat.Sheaf AddCommGrpCat.{u} X),
    Subsingleton ((G.1.obj (Opposite.op (⊥ : Opens X)) : AddCommGrpCat.{u}))
  := @N14.sheaf_bot_subsingleton
namespace N12




theorem stalk_pushRestrict_subsingleton : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) → Subsingleton ((TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u})) := by
  intro X F U x hx
  let V : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxV : x ∈ V := hx
  have hzero_obj : ∀ W : Opens X, W ≤ V → Subsingleton ((pushRestrict F U).1.obj (Opposite.op W) : AddCommGrpCat.{u}) := by
    intro W hWV
    have hbot : W ⊓ U = ⊥ := by
      apply Opens.ext
      rw [Opens.coe_bot, Set.eq_empty_iff_forall_notMem]
      rintro y ⟨hyW, hyU⟩
      exact (hWV hyW) (subset_closure hyU)
    show Subsingleton ((F.1.obj (Opposite.op (W ⊓ U)) : AddCommGrpCat.{u}))
    rw [hbot]
    exact sheaf_bot_subsingleton F
  have hid : 𝟙 (TopCat.Presheaf.stalk (pushRestrict F U).1 x) = 0 := by
    refine TopCat.Presheaf.stalk_hom_ext (pushRestrict F U).1 (fun W hxW => ?_)
    have hxW' : x ∈ W ⊓ V := ⟨hxW, hxV⟩
    have hsub : Subsingleton ((pushRestrict F U).1.obj (Opposite.op (W ⊓ V)) : AddCommGrpCat.{u}) :=
      hzero_obj (W ⊓ V) inf_le_right
    have hz : TopCat.Presheaf.germ (pushRestrict F U).1 (W ⊓ V) x hxW' = 0 := by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro a
      rw [Subsingleton.elim a 0]
      simp
    have hW0 : TopCat.Presheaf.germ (pushRestrict F U).1 W x hxW = 0 := by
      rw [← TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE inf_le_left : W ⊓ V ⟶ W) x hxW', hz, comp_zero]
    simp [hW0]
  refine ⟨fun a b => ?_⟩
  have ha : a = 0 := by simpa using congrArg (fun f => AddCommGrpCat.Hom.hom f a) hid
  have hb : b = 0 := by simpa using congrArg (fun f => AddCommGrpCat.Hom.hom f b) hid
  rw [ha, hb]
end N12
theorem stalk_pushRestrict_subsingleton : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) → Subsingleton ((TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u}))
  := @N12.stalk_pushRestrict_subsingleton
namespace N13
theorem stalk_unit_surjective : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom).hom := by
  intro X F U x hx t
  obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hxVU : x ∈ V ⊓ U := ⟨hxV, hx⟩
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hxVU) s, ?_⟩
  rw [← hs]
  have key := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxVU s
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hxVU (unitPushRestrict F U).hom s).trans key
end N13
theorem stalk_unit_surjective : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∈ U → Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom).hom
  := @N13.stalk_unit_surjective
namespace N3












theorem factor_unit_sequence : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∃ (I C : TopCat.Sheaf AddCommGrpCat.{u} X) (e : F ⟶ I) (i : I ⟶ pushRestrict F U) (p : pushRestrict F U ⟶ C) (hw : i ≫ p = 0), Epi e ∧ ShortComplex.ShortExact (ShortComplex.mk i p hw) ∧ e ≫ i = unitPushRestrict F U ∧ ∀ x ∉ closure (U : Set X) \ (U : Set X), IsZero (TopCat.Presheaf.stalk C.1 x) := by
  intro X _ F U
  set η := unitPushRestrict F U with hηdef
  set e := Abelian.factorThruImage η with hedef
  set i := Abelian.image.ι η with hidef
  set p := cokernel.π i with hpdef
  refine ⟨Abelian.image η, cokernel i, e, i, p, cokernel.condition i, inferInstance,
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance,
    Abelian.image.fac η, ?_⟩
  intro x hx
  have hsurjp : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p.hom).hom :=
    stalk_surjective_of_epi p x
  have hei : e.hom ≫ i.hom = η.hom := congrArg (fun g => g.hom) (Abelian.image.fac η)
  have hfun : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map i.hom).hom ∘
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map e.hom).hom =
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom).hom := by
    rw [← hei, Functor.map_comp]; rfl
  have hip : i.hom ≫ p.hom = 0 := congrArg (fun g => g.hom) (cokernel.condition i)
  by_cases hxU : x ∈ U
  · have hsurjη : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom).hom :=
      stalk_unit_surjective F U x hxU
    have hsurji : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map i.hom).hom := by
      intro y
      obtain ⟨a, ha⟩ := hsurjη y
      refine ⟨((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map e.hom).hom a, ?_⟩
      rw [← ha]
      exact congrFun hfun a
    have hs0 : ∀ a, ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p.hom).hom a = 0 := by
      intro a
      obtain ⟨b, rfl⟩ := hsurji a
      have hcomp : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p.hom).hom
          (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map i.hom).hom b) =
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (i.hom ≫ p.hom)).hom b := by
        rw [Functor.map_comp]; rfl
      rw [hcomp, hip, Functor.map_zero]; rfl
    have hsub : Subsingleton ((TopCat.Presheaf.stalk (cokernel i).1 x : AddCommGrpCat.{u})) := ⟨fun c d => by
      obtain ⟨a, rfl⟩ := hsurjp c
      obtain ⟨b, rfl⟩ := hsurjp d
      rw [hs0 a, hs0 b]⟩
    haveI := hsub
    exact AddCommGrpCat.isZero_of_subsingleton _
  · have hcl : x ∉ closure (U : Set X) := fun h => hx ⟨h, hxU⟩
    haveI := stalk_pushRestrict_subsingleton F U x hcl
    have hsub : Subsingleton ((TopCat.Presheaf.stalk (cokernel i).1 x : AddCommGrpCat.{u})) := ⟨fun c d => by
      obtain ⟨a, rfl⟩ := hsurjp c
      obtain ⟨b, rfl⟩ := hsurjp d
      have hab : a = b := @Subsingleton.elim _ this a b
      rw [hab]⟩
    haveI := hsub
    exact AddCommGrpCat.isZero_of_subsingleton _
end N3
theorem factor_unit_sequence : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∃ (I C : TopCat.Sheaf AddCommGrpCat.{u} X) (e : F ⟶ I) (i : I ⟶ pushRestrict F U)
      (p : pushRestrict F U ⟶ C) (hw : i ≫ p = 0), Epi e ∧
      ShortComplex.ShortExact (ShortComplex.mk i p hw) ∧ e ≫ i = unitPushRestrict F U ∧
      ∀ x ∉ closure (U : Set X) \ (U : Set X), IsZero (TopCat.Presheaf.stalk C.1 x)
  := @N3.factor_unit_sequence
namespace N4
theorem boundary_closed : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) \ (U : Set X)) := by
  intro X U
  rw [Set.diff_eq]
  exact isClosed_closure.inter U.isOpen.isClosed_compl
end N4
theorem boundary_closed : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) \ (U : Set X))
  := @N4.boundary_closed
namespace N5
theorem boundary_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (closure (U : Set X) \ (U : Set X)) = ∅ := by
  intro X U
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hopen : IsOpen (interior (closure (U : Set X) \ (U : Set X))) := isOpen_interior
  have hxU : x ∈ closure (U : Set X) := (interior_subset hx).1
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hxU _ hopen hx
  exact (interior_subset hyV).2 hyU
end N5
theorem boundary_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (closure (U : Set X) \ (U : Set X)) = ∅
  := @N5.boundary_interior_empty
namespace N6
theorem ext_comp_mk0_comp : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {F I G : TopCat.Sheaf AddCommGrpCat.{u} X} (e : F ⟶ I) (i : I ⟶ G) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ e) (add_zero _)) (Abelian.Ext.mk₀ i) (add_zero _) = Abelian.Ext.comp x (Abelian.Ext.mk₀ (e ≫ i)) (add_zero _) := by
  intro X _ n F I G e i x
  rw [← Abelian.Ext.mk₀_comp_mk₀ e i]
  exact Abelian.Ext.comp_assoc x (Abelian.Ext.mk₀ e) (Abelian.Ext.mk₀ i) (add_zero (n + 1)) (add_zero 0) rfl
end N6
theorem ext_comp_mk0_comp : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    {F I G : TopCat.Sheaf AddCommGrpCat.{u} X} (e : F ⟶ I) (i : I ⟶ G) (x : Sheaf.H F (n + 1)),
    Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ e) (add_zero _)) (Abelian.Ext.mk₀ i) (add_zero _)
      = Abelian.Ext.comp x (Abelian.Ext.mk₀ (e ≫ i)) (add_zero _)
  := @N6.ext_comp_mk0_comp
namespace N7
theorem cech_res_trans {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (z : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom z)
      = (F.map (homOfLE (hAB.trans hBC)).op).hom z :=
  congrArg (fun m : F.obj (op C) ⟶ F.obj (op A) => m.hom z) (F.map_comp (homOfLE hBC).op (homOfLE hAB).op).symm

theorem cech_transport {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) {p : ℕ} (b : CechCochain F U p) (A : Opens X) (τ₁ τ₂ : Fin (p + 1) → ι)
    (h : τ₁ = τ₂) (h₁ : A ≤ cechInter U τ₁) (h₂ : A ≤ cechInter U τ₂) :
    (F.map (homOfLE h₁).op).hom (b τ₁) = (F.map (homOfLE h₂).op).hom (b τ₂) := by
  subst h
  rfl

theorem fin_comp_caseA {p : ℕ} (x : Fin (p + 3)) (y : Fin (p + 2)) (x' : Fin (p + 3)) (y' : Fin (p + 2))
    (hx : x'.val = y.val) (hy : y'.val + 1 = x.val) (h : y.val < x.val) :
    x.succAbove ∘ y.succAbove = x'.succAbove ∘ y'.succAbove := by
  funext i
  apply Fin.ext
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> (try simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def, Fin.val_mk] at *) <;> omega

theorem fin_comp_caseB {p : ℕ} (x : Fin (p + 3)) (y : Fin (p + 2)) (x' : Fin (p + 3)) (y' : Fin (p + 2))
    (hx : x'.val = y.val + 1) (hy : y'.val = x.val) (h : x.val ≤ y.val) :
    x.succAbove ∘ y.succAbove = x'.succAbove ∘ y'.succAbove := by
  funext i
  apply Fin.ext
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> (try simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def, Fin.val_mk] at *) <;> omega

theorem cech_pair_sum_zero {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) {p : ℕ} (b : CechCochain F U p) (σ : Fin (p + 3) → ι)
    (x x' : Fin (p + 3)) (y y' : Fin (p + 2))
    (hfin : x.succAbove ∘ y.succAbove = x'.succAbove ∘ y'.succAbove)
    (hpar : (x'.val + y'.val) % 2 ≠ (x.val + y.val) % 2) :
    (-1 : ℤ) ^ x.val • (-1 : ℤ) ^ y.val •
        (F.map (homOfLE (cechInter_le U σ x)).op).hom
          ((F.map (homOfLE (cechInter_le U (σ ∘ x.succAbove) y)).op).hom
            (b ((σ ∘ x.succAbove) ∘ y.succAbove)))
      + (-1 : ℤ) ^ x'.val • (-1 : ℤ) ^ y'.val •
        (F.map (homOfLE (cechInter_le U σ x')).op).hom
          ((F.map (homOfLE (cechInter_le U (σ ∘ x'.succAbove) y')).op).hom
            (b ((σ ∘ x'.succAbove) ∘ y'.succAbove)))
      = 0 := by
  have hfun : (σ ∘ x.succAbove) ∘ y.succAbove = (σ ∘ x'.succAbove) ∘ y'.succAbove := by
    rw [Function.comp_assoc, Function.comp_assoc, hfin]
  have hA : (F.map (homOfLE (cechInter_le U σ x)).op).hom
          ((F.map (homOfLE (cechInter_le U (σ ∘ x.succAbove) y)).op).hom
            (b ((σ ∘ x.succAbove) ∘ y.succAbove)))
      = (F.map (homOfLE (cechInter_le U σ x')).op).hom
          ((F.map (homOfLE (cechInter_le U (σ ∘ x'.succAbove) y')).op).hom
            (b ((σ ∘ x'.succAbove) ∘ y'.succAbove))) := by
    rw [cech_res_trans, cech_res_trans]
    exact cech_transport F U b _ _ _ hfun _ _
  have hs : (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val + (-1 : ℤ) ^ x'.val * (-1 : ℤ) ^ y'.val = 0 := by
    rw [← pow_add, ← pow_add]
    rcases Nat.mod_two_eq_zero_or_one (x.val + y.val) with h1 | h1
    · rw [(Nat.even_iff.2 h1).neg_one_pow,
        (Nat.odd_iff.2 (show (x'.val + y'.val) % 2 = 1 by omega)).neg_one_pow]
      norm_num
    · rw [(Nat.odd_iff.2 h1).neg_one_pow,
        (Nat.even_iff.2 (show (x'.val + y'.val) % 2 = 0 by omega)).neg_one_pow]
      norm_num
  rw [hA, smul_smul, smul_smul, ← add_smul, hs, zero_smul]

theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0 := by
  intro X ι F U p b
  funext σ
  simp only [cechD, map_sum, map_zsmul, Finset.smul_sum]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun xy _ => if h : xy.2.val < xy.1.val then
      ((⟨xy.2.val, by have := xy.1.isLt; omega⟩ : Fin (p + 3)), (⟨xy.1.val - 1, by have := xy.1.isLt; omega⟩ : Fin (p + 2)))
    else
      ((⟨xy.2.val + 1, by have := xy.2.isLt; omega⟩ : Fin (p + 3)), (⟨xy.1.val, by have := xy.2.isLt; omega⟩ : Fin (p + 2)))) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ -
    by_cases h1 : y.val < x.val
    · dsimp only
      rw [dif_pos h1]
      dsimp only
      exact cech_pair_sum_zero F U b σ x (⟨y.val, by have := y.isLt; omega⟩) y (⟨x.val - 1, by have := x.isLt; omega⟩)
        (fin_comp_caseA x y _ _ rfl (by show x.val - 1 + 1 = x.val; omega) h1)
        (by show (y.val + (x.val - 1)) % 2 ≠ (x.val + y.val) % 2; omega)
    · dsimp only
      rw [dif_neg h1]
      dsimp only
      exact cech_pair_sum_zero F U b σ x (⟨y.val + 1, by have := y.isLt; omega⟩) y (⟨x.val, by have := y.isLt; omega⟩)
        (fin_comp_caseB x y _ _ rfl rfl (by omega))
        (by show ((y.val + 1) + x.val) % 2 ≠ (x.val + y.val) % 2; omega)
  · rintro ⟨x, y⟩ - -
    dsimp only
    split_ifs <;> simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk] <;> omega
  · intro _ _
    exact Finset.mem_univ _
  · rintro ⟨x, y⟩ -
    dsimp only
    (try split_ifs) <;> (try split_ifs) <;> (try split_ifs)
    all_goals (try simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_mk, and_true, true_and] at *)
    all_goals (try dsimp only at *)
    all_goals omega
end N7
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X)
    (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0
  := @N7.cechD_cechD
namespace N8
theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι n F 𝔘 ω c hc
  have restrict_comp : ∀ (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : P.obj (op C)), (P.map (homOfLE h1).op).hom ((P.map (homOfLE h2).op).hom x) = (P.map (homOfLE (h1.trans h2)).op).hom x :=
    fun P {A B C} h1 h2 x => (congrArg (fun f : P.obj (op C) ⟶ P.obj (op A) => f.hom x) (P.map_comp (homOfLE h2).op (homOfLE h1).op)).symm
  have transport : ∀ (τ τ' : Fin (n + 2) → ι), τ = τ' → ∀ {V : Opens X} (h : V ≤ cechInter 𝔘 τ) (h' : V ≤ cechInter 𝔘 τ'), (F.1.map (homOfLE h).op).hom (c τ) = (F.1.map (homOfLE h').op).hom (c τ') := by
    intro τ τ' hτ V h h'
    subst hτ
    rfl
  have hA : ∀ {m : ℕ} (τ : Fin (m + 1) → ι), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := by
    intro m τ
    unfold cechInter
    refine le_iInf fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · exact inf_le_right
    · exact inf_le_left.trans (iInf_le _ j)
  have hsuc : ∀ {m : ℕ} (τ : Fin (m + 1) → ι), cechInter 𝔘 (Fin.cons ω τ) ≤ cechInter 𝔘 τ := by
    intro m τ
    unfold cechInter
    exact le_iInf fun i => iInf_le _ i.succ
  refine ⟨fun τ => (F.1.map (homOfLE (hA τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hσ : ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k)).op).hom (c (Fin.cons ω σ ∘ k.succAbove)) = 0 := congrFun hc (Fin.cons ω σ)
  have cons_succ_eq : ∀ j : Fin (n + 2), Fin.cons ω σ ∘ (Fin.succ j).succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
    intro j
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [Fin.succ_succAbove_succ]
  have e0 := transport (Fin.cons ω σ ∘ (0 : Fin (n + 3)).succAbove) σ (by funext i; simp [Fin.succAbove_zero]) (cechInter_le 𝔘 (Fin.cons ω σ) 0) (hsuc σ)
  have ej : ∀ j : Fin (n + 2), (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j))).op).hom (c (Fin.cons ω σ ∘ (Fin.succ j).succAbove)) = (F.1.map (homOfLE ((cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j)).trans (le_of_eq (congrArg (cechInter 𝔘) (cons_succ_eq j))))).op).hom (c (Fin.cons ω (σ ∘ j.succAbove))) := fun j =>
    transport _ _ (cons_succ_eq j) _ _
  have h1 := congrArg (F.1.map (homOfLE (hA σ)).op).hom hσ
  rw [map_sum, map_zero, Fin.sum_univ_succ] at h1
  simp only [map_zsmul, e0, ej, restrict_comp] at h1
  show (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom ((F.1.map (homOfLE (hA (σ ∘ k.succAbove))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))))
  simp only [restrict_comp] at ⊢
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, pow_succ, one_smul, mul_smul, neg_smul, smul_neg, Finset.sum_neg_distrib] at h1 ⊢
  rw [← sub_eq_zero, sub_eq_add_neg]
  exact h1
end N8
theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N8.cech_contract
namespace N0












































theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hvan hyp2 ι 𝔘 hcov κ F hLeray ω
  obtain ⟨I, C, e, i, p, hw, hepi, hS, hcomp, hsupp⟩ := factor_unit_sequence F (𝔘 ω)
  have hC : Subsingleton (Sheaf.H C (n + 1)) :=
    hyp2 (closure ((𝔘 ω : Opens X) : Set X) \ ((𝔘 ω : Opens X) : Set X)) (boundary_closed (𝔘 ω))
      (boundary_interior_empty (𝔘 ω)) C hsupp
  have hall : ∀ a : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), a = 0 := by
    intro a
    obtain ⟨y, hy⟩ := exact_middle_H n I _ C i p hw hS hC a
    obtain ⟨z, hz⟩ := H_surj_of_epi n hvan F I e hepi y
    obtain ⟨c, hc, hzc⟩ := hLeray z
    obtain ⟨b, hb⟩ := cech_contract n F 𝔘 ω c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [hb]; exact cechD_cechD _ 𝔘 n b
    have hn := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
    have hzero : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (h1 : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0)
        (b' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n), c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b' →
        κ.map (pushRestrict F (𝔘 ω)) c' h1 = 0 := by
      intro c' h1 b' hb'
      subst hb'
      exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b' _
    rw [← hy, ← hz, ext_comp_mk0_comp, hcomp, ← hzc, ← hn]
    exact hzero _ hc' b hb
  exact ⟨fun a b => (hall a).trans (hall b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
