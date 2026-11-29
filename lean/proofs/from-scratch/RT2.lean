import Mathlib

/-! Framing experiment, wave 2, team run RT2: assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem ext_surj_of_vanish : ∀ {C : Type*} [Category C] [Abelian C] [HasExt C] {A B Z : C} (f : A ⟶ B) (m : ℕ) (hC : Subsingleton (Abelian.Ext Z (cokernel f) m)) (hK : Subsingleton (Abelian.Ext Z (kernel f) (m + 1))) (y : Abelian.Ext Z B m), ∃ x : Abelian.Ext Z A m, Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero m) = y := by
  intro C _ _ _ A B Z f m hC hK y
  have hz1 : kernel.ι f ≫ Limits.factorThruImage f = 0 := by
    rw [← cancel_mono (Limits.image.ι f), Category.assoc, Limits.image.fac, kernel.condition, zero_comp]
  have hz2 : Limits.image.ι f ≫ cokernel.π f = 0 := by
    apply (cancel_epi (Limits.factorThruImage f)).1
    rw [← Category.assoc, Limits.image.fac, cokernel.condition, comp_zero]
  let S1 : ShortComplex C := ShortComplex.mk (kernel.ι f) (Limits.factorThruImage f) hz1
  let S2 : ShortComplex C := ShortComplex.mk (Limits.image.ι f) (cokernel.π f) hz2
  have ex1 : S1.Exact := ShortComplex.exact_of_g_is_cokernel S1 (ShortComplex.exact_kernel f).isColimitImage
  have ex2 : S2.Exact := ShortComplex.exact_of_f_is_kernel S2 (ShortComplex.exact_cokernel f).isLimitImage'
  have hS1 : S1.ShortExact := ShortComplex.ShortExact.mk' ex1 inferInstance inferInstance
  have hS2 : S2.ShortExact := ShortComplex.ShortExact.mk' ex2 inferInstance inferInstance
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS2 y (Subsingleton.elim _ _)
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS1 x₁ rfl (Subsingleton.elim _ _)
  dsimp only [S1, S2] at hx₁ hx₂
  refine ⟨x₂, ?_⟩
  rw [← hx₁, ← hx₂, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Limits.image.fac]
end N1
theorem ext_surj_of_vanish : ∀ {C : Type*} [Category C] [Abelian C] [HasExt C] {A B Z : C} (f : A ⟶ B) (m : ℕ) (hC : Subsingleton (Abelian.Ext Z (cokernel f) m)) (hK : Subsingleton (Abelian.Ext Z (kernel f) (m + 1))) (y : Abelian.Ext Z B m), ∃ x : Abelian.Ext Z A m, Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero m) = y
  := @N1.ext_surj_of_vanish
namespace N8
theorem epi_locally_surjective : ∀ {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H) [Epi f], CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f.hom := by
  intro X G H f _
  exact (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} f).mpr inferInstance
end N8
theorem epi_locally_surjective : ∀ {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H) [Epi f],
    CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f.hom
  := @N8.epi_locally_surjective
namespace N9
theorem loc_surj_stalk_surj : ∀ {X : TopCat.{u}} {F G : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}} (f : F ⟶ G), CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f → ∀ x : X, Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f)) := by
  intro X F G f hf x
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks f).mp hf x
end N9
theorem loc_surj_stalk_surj : ∀ {X : TopCat.{u}} {F G : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}} (f : F ⟶ G),
    CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f → ∀ x : X,
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f))
  := @N9.loc_surj_stalk_surj
namespace N5









theorem epi_stalk_surj : ∀ {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H) [Epi f] (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)) := by
  intro X G H f _ x
  exact loc_surj_stalk_surj f.hom (epi_locally_surjective f) x
end N5
theorem epi_stalk_surj : ∀ {X : TopCat.{u}} {G H : TopCat.Sheaf AddCommGrpCat.{u} X} (f : G ⟶ H) [Epi f] (x : X),
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom))
  := @N5.epi_stalk_surj
namespace N6
theorem unit_stalk_surj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro X F U x hxU t
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x ⟨hxV, hxU⟩) s, ?_⟩
  have h := TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x ⟨hxV, hxU⟩ (unitPushRestrict F U).hom
  have h2 := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x ⟨hxV, hxU⟩ s
  have h3 := ConcreteCategory.congr_hom h s
  exact h3.trans h2
end N6
theorem unit_stalk_surj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U →
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
  := @N6.unit_stalk_surj
namespace N7
theorem zero_of_isTerminal_aux (Y : AddCommGrpCat.{u}) (hT : CategoryTheory.Limits.IsTerminal Y) (a : Y) : a = 0 := by
  let f : ULift.{u} ℤ →+ Y :=
    { toFun := fun n => n.down • a
      map_zero' := by simp
      map_add' := fun m n => add_smul m.down n.down a }
  let φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ Y := AddCommGrpCat.ofHom f
  have h1 : φ = 0 := hT.hom_ext φ 0
  have h2 := ConcreteCategory.congr_hom h1 ⟨1⟩
  simpa [φ, f] using h2

theorem pushRestrict_stalk_sub : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → ∀ a b : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1 : AddCommGrpCat.{u}), a = b := by
  intro X F U x hx a b
  have key : ∀ c : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1 : AddCommGrpCat.{u}), c = 0 := by
    intro c
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 c
    let O : Opens X := V ⊓ ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    have hxO : x ∈ O := ⟨hxV, hx⟩
    have hbot : O ⊓ U = ⊥ := by
      apply le_bot_iff.mp
      intro y hy
      exact absurd (subset_closure hy.2) hy.1.2
    have hres := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : O ≤ V)) x hxO s
    rw [← hres]
    have hg : ∀ e : ((pushRestrict F U).1.obj (op O) : AddCommGrpCat.{u}),
        ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 O x hxO) e = 0 := by
      intro e
      have hz : e = 0 := zero_of_isTerminal_aux _ (TopCat.Sheaf.isTerminalOfEqEmpty F hbot) e
      show ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 O x hxO) e = 0
      rw [show e = (0 : ((pushRestrict F U).1.obj (op O) : AddCommGrpCat.{u})) from hz, map_zero]
    exact hg _
  exact (key a).trans (key b).symm
end N7
theorem pushRestrict_stalk_sub : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) → ∀ a b : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1 : AddCommGrpCat.{u}), a = b
  := @N7.pushRestrict_stalk_sub
namespace N2












theorem coker_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hval : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
    congrArg (fun f => f.hom) (cokernel.condition (unitPushRestrict F U))
  have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 := by
    rw [← Functor.map_comp, hval, Functor.map_zero]
  have key : ∀ y : (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x : AddCommGrpCat.{u}), y = 0 := by
    intro y
    obtain ⟨g, hg⟩ := epi_stalk_surj (cokernel.π (unitPushRestrict F U)) x y
    rw [← hg]
    by_cases hU : x ∈ U
    · obtain ⟨f, hf⟩ := unit_stalk_surj F U x hU g
      rw [← hf]
      have h : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom)
          (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) f) = 0 := by
        rw [← ConcreteCategory.comp_apply, hcomp]
        first | rfl | simp | exact AddMonoidHom.zero_apply _
      exact h
    · have hcl : x ∉ closure (U : Set X) := by
        intro h
        apply hx
        exact ⟨h, fun hi => hU (interior_subset hi)⟩
      rw [pushRestrict_stalk_sub F U x hcl g 0]
      exact map_zero _
  have hsub : Subsingleton (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x : AddCommGrpCat.{u}) :=
    ⟨fun a b => by rw [key a, key b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N2
theorem coker_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.coker_unit_stalk_zero
namespace N3
theorem rt2z_rs_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (s : F.obj (op C)) :
    ConcreteCategory.hom (F.map (homOfLE h1).op) (ConcreteCategory.hom (F.map (homOfLE h2).op) s) = ConcreteCategory.hom (F.map (homOfLE (h1.trans h2)).op) s := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  rfl

theorem rt2z_cong {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {m : ℕ} (𝔘 : ι → Opens X) (c : CechCochain F 𝔘 m) {f g : Fin (m+1) → ι} (h : f = g) (W : Opens X) (hf : W ≤ cechInter 𝔘 f) (hg : W ≤ cechInter 𝔘 g) :
    ConcreteCategory.hom (F.map (homOfLE hf).op) (c f) = ConcreteCategory.hom (F.map (homOfLE hg).op) (c g) := by
  subst h
  rfl

theorem rt2z_zsign (A : AddCommGrpCat.{u}) (a : A) (k : ℕ) : ((-1 : ℤ) ^ (k + 1)) • a = -(((-1 : ℤ) ^ k) • a) := by
  rw [pow_succ, mul_neg_one, neg_zsmul]

theorem cech_unit_coboundary : ∀ {ι : Type v} {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro ι X F 𝔘 n ω c hc
  have hgen : ∀ (m : ℕ) (σ : Fin (m+1) → ι), cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := by
    intro m σ
    refine le_iInf fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa using (inf_le_right : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ 𝔘 ω)
    · simpa using (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ).trans (iInf_le (fun k => 𝔘 (σ k)) j)
  refine ⟨fun σ => ConcreteCategory.hom (F.1.map (homOfLE (hgen n σ)).op) (c (Fin.cons ω σ)), ?_⟩
  funext τ
  show ConcreteCategory.hom (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op) (c τ) = ∑ x : Fin (n+2), ((-1 : ℤ) ^ (x : ℕ)) • ConcreteCategory.hom (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ x))).op) (ConcreteCategory.hom (F.1.map (homOfLE (hgen n (τ ∘ x.succAbove))).op) (c (Fin.cons ω (τ ∘ x.succAbove))))
  have key := congrFun hc (Fin.cons ω τ)
  simp only [cechD] at key
  rw [Fin.sum_univ_succ] at key
  have h0 : (Fin.cons ω τ : Fin (n+3) → ι) ∘ Fin.succAbove 0 = τ := by
    funext i
    simp
  have hfun : ∀ i : Fin (n+2), (Fin.cons ω τ : Fin (n+3) → ι) ∘ i.succ.succAbove = Fin.cons ω (τ ∘ i.succAbove) := by
    intro i
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp [Fin.succ_succAbove_succ]
  have hW : ∀ i : Fin (n+2), cechInter 𝔘 (Fin.cons ω τ : Fin (n+3) → ι) ≤ cechInter 𝔘 (Fin.cons ω (τ ∘ i.succAbove)) := by
    intro i
    rw [← hfun i]
    exact cechInter_le 𝔘 (Fin.cons ω τ : Fin (n+3) → ι) i.succ
  have e0 := rt2z_cong F.1 𝔘 c h0 (cechInter 𝔘 (Fin.cons ω τ : Fin (n+3) → ι)) (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n+3) → ι) 0) ((cechInter_le 𝔘 (Fin.cons ω τ : Fin (n+3) → ι) 0).trans (le_of_eq (congrArg (cechInter 𝔘) h0)))
  have ei : ∀ i : Fin (n+2), ConcreteCategory.hom (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n+3) → ι) i.succ)).op) (c ((Fin.cons ω τ : Fin (n+3) → ι) ∘ i.succ.succAbove)) = ConcreteCategory.hom (F.1.map (homOfLE (hW i)).op) (c (Fin.cons ω (τ ∘ i.succAbove))) :=
    fun i => rt2z_cong F.1 𝔘 c (hfun i) _ _ _
  have key2 := congrArg (ConcreteCategory.hom (F.1.map (homOfLE (hgen (n+1) τ)).op)) key
  simp only [map_add, map_sum, map_zsmul, map_zero, Pi.zero_apply] at key2
  simp only [e0, ei, rt2z_rs_comp] at key2
  simp only [rt2z_rs_comp]
  simp only [Fin.val_succ, Fin.val_zero, pow_zero, one_zsmul, rt2z_zsign, Finset.sum_neg_distrib] at key2
  exact add_neg_eq_zero.mp (key2.trans (map_zero _))
end N3
theorem cech_unit_coboundary : ∀ {ι : Type v} {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N3.cech_unit_coboundary
namespace N4
theorem rt2y_nat_hom {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) {V W : Opens X} (i : V ⟶ W) (x : F.obj (op W)) :
    (G.map i.op).hom ((f.app (op W)).hom x) = (f.app (op V)).hom ((F.map i.op).hom x) := by
  have h := f.naturality i.op
  have h2 := congrArg (fun φ => (φ : F.obj (op W) ⟶ G.obj (op V)).hom x) h
  simpa using h2.symm

theorem rt2y_cechD_cechMap {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p) :
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro k _
  rw [rt2y_nat_hom f (homOfLE (cechInter_le 𝔘 σ k))]

theorem rt2y_cechMap_zero {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) :
    cechMap f 𝔘 p 0 = 0 := by
  funext σ
  simp only [cechMap]
  exact map_zero _

theorem cech_unit_cocycle : ∀ {ι : Type v} {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
  intro ι X F 𝔘 n ω c hc
  rw [rt2y_cechD_cechMap, hc, rt2y_cechMap_zero]
end N4
theorem cech_unit_cocycle : ∀ {ι : Type v} {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0
  := @N4.cech_unit_cocycle
namespace N0












theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hdim ι 𝔘 hcov κ F hLeray ω
  have hopen : interior (frontier ((𝔘 ω : Opens X) : Set X)) = ∅ := by
    rw [← frontier_compl]
    exact interior_frontier (isClosed_compl_iff.mpr (𝔘 ω).isOpen)
  have hC : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hdim (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier hopen _ (coker_unit_stalk_zero F (𝔘 ω))
  have hK : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 1 + 1)) := h2 _
  have hsurj := ext_surj_of_vanish (unitPushRestrict F (𝔘 ω)) (n + 1) hC hK
  have hzero : ∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    have key : ∀ (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (h : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0), (∃ b, d = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) → κ.map (pushRestrict F (𝔘 ω)) d h = 0 := by
      rintro d h ⟨b, rfl⟩
      exact κ.map_coboundary _ b h
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc (cech_unit_cocycle F 𝔘 n ω c hc)]
    exact key _ _ (cech_unit_coboundary F 𝔘 n ω c hc)
  refine ⟨fun a b => ?_⟩
  obtain ⟨xa, hxa⟩ := hsurj a
  obtain ⟨xb, hxb⟩ := hsurj b
  rw [← hxa, ← hxb, hzero xa, hzero xb]
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
