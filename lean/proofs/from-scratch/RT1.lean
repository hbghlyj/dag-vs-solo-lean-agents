import Mathlib

/-! Framing experiment, wave 1, team run RT1: assembled final proof of the full goal from scratch (no pilot lemmas).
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

namespace N8
theorem stepA_short1 : ∀ {C : Type*} [CategoryTheory.Category C] [CategoryTheory.Abelian C] {A B : C}
    (f : A ⟶ B) (w : kernel.ι f ≫ CategoryTheory.Abelian.factorThruImage f = 0),
    (CategoryTheory.ShortComplex.mk (kernel.ι f) (CategoryTheory.Abelian.factorThruImage f) w).ShortExact := by
  intro C _ _ A B f w
  have hfac : ∀ {W : C} (k : W ⟶ A), k ≫ CategoryTheory.Abelian.factorThruImage f = 0 → k ≫ f = 0 := by
    intro W k h
    rw [← CategoryTheory.Abelian.image.fac f, ← Category.assoc, h, zero_comp]
  have hS : CategoryTheory.Limits.IsLimit
      (CategoryTheory.Limits.KernelFork.ofι (kernel.ι f) w) :=
    CategoryTheory.Limits.KernelFork.IsLimit.ofι (kernel.ι f) w
      (fun {W'} k h => kernel.lift f k (hfac k h))
      (fun {W'} k h => kernel.lift_ι f k (hfac k h))
      (fun {W'} k h m hm => (cancel_mono (kernel.ι f)).1 (hm.trans (kernel.lift_ι f k (hfac k h)).symm))
  refine CategoryTheory.ShortComplex.ShortExact.mk' (CategoryTheory.ShortComplex.exact_of_f_is_kernel _ hS) ?_ ?_
  · show CategoryTheory.Mono (kernel.ι f)
    infer_instance
  · show CategoryTheory.Epi (CategoryTheory.Abelian.factorThruImage f)
    infer_instance
end N8
theorem stepA_short1 : ∀ {C : Type*} [CategoryTheory.Category C] [CategoryTheory.Abelian C] {A B : C} (f : A ⟶ B) (w : kernel.ι f ≫ CategoryTheory.Abelian.factorThruImage f = 0), (ShortComplex.mk (kernel.ι f) (CategoryTheory.Abelian.factorThruImage f) w).ShortExact
  := @N8.stepA_short1
namespace N5



theorem stepA_alg : ∀ {C : Type*} [CategoryTheory.Category C] [CategoryTheory.Abelian C] [HasExt C] (Z A B : C) (f : A ⟶ B) (d : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) d) → Subsingleton (Abelian.Ext Z (kernel f) (d + 1)) → ∀ (y : Abelian.Ext Z B d), ∃ x : Abelian.Ext Z A d, x.comp (Abelian.Ext.mk₀ f) (add_zero d) = y := by
  intro C _ _ _ Z A B f d hC hK y
  have w1 : kernel.ι f ≫ CategoryTheory.Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (CategoryTheory.Abelian.image.ι f), CategoryTheory.Category.assoc,
      CategoryTheory.Abelian.image.fac, kernel.condition]
    simp
  have h1 := stepA_short1 f w1
  have h2 : (ShortComplex.mk (CategoryTheory.Abelian.image.ι f) (cokernel.π f) (kernel.condition (cokernel.π f))).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  obtain ⟨x1, hx1⟩ := Abelian.Ext.covariant_sequence_exact₂ Z h2 y
    (Subsingleton.elim (α := Abelian.Ext Z (cokernel f) d) _ 0)
  have hx1' : x1.comp (Abelian.Ext.mk₀ (CategoryTheory.Abelian.image.ι f)) (add_zero d) = y := hx1
  obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ Z h1 x1 (rfl : d + 1 = d + 1)
    (Subsingleton.elim (α := Abelian.Ext Z (kernel f) (d + 1)) _ 0)
  have hx2' : x2.comp (Abelian.Ext.mk₀ (CategoryTheory.Abelian.factorThruImage f)) (add_zero d) = x1 := hx2
  refine ⟨x2, ?_⟩
  rw [← hx1', ← hx2', Abelian.Ext.comp_assoc x2 (Abelian.Ext.mk₀ (CategoryTheory.Abelian.factorThruImage f))
    (Abelian.Ext.mk₀ (CategoryTheory.Abelian.image.ι f)) (add_zero d) (add_zero 0) (show d + 0 + 0 = d by omega),
    Abelian.Ext.mk₀_comp_mk₀, CategoryTheory.Abelian.image.fac]
end N5
theorem stepA_alg : ∀ {C : Type*} [CategoryTheory.Category C] [CategoryTheory.Abelian C] [HasExt C] (Z A B : C) (f : A ⟶ B) (d : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) d) → Subsingleton (Abelian.Ext Z (kernel f) (d + 1)) → ∀ (y : Abelian.Ext Z B d), ∃ x : Abelian.Ext Z A d, x.comp (Abelian.Ext.mk₀ f) (add_zero d) = y
  := @N5.stepA_alg
namespace N9
theorem stepA_epi_stalk : ∀ {X : TopCat.{u}} (G H : TopCat.Sheaf AddCommGrpCat.{u} X) (π : G ⟶ H), Epi π → ∀ (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom)) := by
  intro X G H π hπ x
  have hls : CategoryTheory.Sheaf.IsLocallySurjective π :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} π).2 hπ
  have hp : TopCat.Presheaf.IsLocallySurjective π.hom := hls
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks π.hom).1 hp x
end N9
theorem stepA_epi_stalk : ∀ {X : TopCat.{u}} (G H : TopCat.Sheaf AddCommGrpCat.{u} X) (π : G ⟶ H), Epi π → ∀ (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom))
  := @N9.stepA_epi_stalk
namespace N10
theorem stepA_eta_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro X F U x hx t
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x ⟨hxV, hx⟩) (s : F.1.obj (op (V ⊓ U))), ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x ⟨hxV, hx⟩ (unitPushRestrict F U).hom s]
  rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE inf_le_left : V ⊓ U ⟶ V) x ⟨hxV, hx⟩ s]
  rfl
end N10
theorem stepA_eta_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
  := @N10.stepA_eta_stalk
namespace N11
theorem stepA_G_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) →
    Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1) := by
  intro X F U x hx
  have hbot : ∀ W : Opens X, W = ⊥ → Subsingleton ↑(F.1.obj (op W)) := by
    rintro W rfl
    exact AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEmpty F).isZero
  have hbot' : ∀ W : Opens X, W ⊓ U = ⊥ → Subsingleton ↑((pushRestrict F U).1.obj (op W)) :=
    fun W hW => hbot (W ⊓ U) hW
  let Vc : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxVc : x ∈ Vc := hx
  have key : ∀ a : ↑((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1),
      a = 0 := by
    intro a
    obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
    have hWU : (V ⊓ Vc) ⊓ U = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      exact absurd (subset_closure (show y ∈ (U : Set X) from hy.2))
        (show y ∉ closure (U : Set X) from hy.1.2)
    have hxW : x ∈ V ⊓ Vc := ⟨m, hxVc⟩
    haveI := hbot' (V ⊓ Vc) hWU
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE inf_le_left : V ⊓ Vc ⟶ V) x hxW s]
    rw [Subsingleton.elim ((ConcreteCategory.hom ((pushRestrict F U).1.map
      (homOfLE inf_le_left : V ⊓ Vc ⟶ V).op)) s) 0, map_zero]
    rfl
  exact ⟨fun a b => (key a).trans (key b).symm⟩
end N11
theorem stepA_G_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1)
  := @N11.stepA_G_stalk
namespace N6









theorem stepA_cok_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel (unitPushRestrict F U)).1) := by
  intro X F U x hx
  rw [U.isOpen.frontier_eq] at hx
  have hz : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
    congrArg (fun m => m.hom) (cokernel.condition (unitPushRestrict F U))
  have key : ∀ a : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel (unitPushRestrict F U)).1, a = 0 := by
    intro a
    by_cases hU : x ∈ U
    · obtain ⟨t, rfl⟩ := stepA_epi_stalk _ _ (cokernel.π (unitPushRestrict F U)) inferInstance x a
      obtain ⟨r, rfl⟩ := stepA_eta_stalk F U x hU t
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hz, Functor.map_zero]
      rfl
    · have hxc : x ∉ closure (U : Set X) := fun h => hx ⟨h, hU⟩
      haveI := stepA_G_stalk F U x hxc
      obtain ⟨t, rfl⟩ := stepA_epi_stalk _ _ (cokernel.π (unitPushRestrict F U)) inferInstance x a
      rw [Subsingleton.elim t 0]
      exact map_zero _
  haveI : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel (unitPushRestrict F U)).1) :=
    ⟨fun a b => (key a).trans (key b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N6
theorem stepA_cok_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N6.stepA_cok_stalk
namespace N7
theorem stepA_int_frontier : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨t, hts, ht, hxt⟩ := mem_interior.mp hx
  have hxc : x ∈ closure (U : Set X) := (hts hxt).1
  obtain ⟨y, hyt, hyU⟩ := mem_closure_iff.mp hxc t ht hxt
  have hy := hts hyt
  exact hy.2 (by rw [U.isOpen.interior_eq]; exact hyU)
end N7
theorem stepA_int_frontier : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N7.stepA_int_frontier
namespace N1









theorem stepA : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (y : Sheaf.H (pushRestrict F U) (n + 1)), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) = y := by
  intro X _ n hdim hcok F U y
  exact stepA_alg _ _ _ (unitPushRestrict F U) (n + 1)
    (hcok (frontier (U : Set X)) isClosed_frontier (stepA_int_frontier U) (cokernel (unitPushRestrict F U))
      (fun x hx => stepA_cok_stalk F U x hx))
    (hdim (kernel (unitPushRestrict F U))) y
end N1
theorem stepA : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
    ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (y : Sheaf.H (pushRestrict F U) (n + 1)),
    ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) = y
  := @N1.stepA
namespace N2
theorem cechInter_cons_eq {ι : Type*} {X : TopCat.{u}} (U : ι → Opens X) {n : ℕ} (ω : ι)
    (τ : Fin (n + 1) → ι) :
    cechInter U (Fin.cons ω τ : Fin (n + 2) → ι) = cechInter U τ ⊓ U ω := by
  apply le_antisymm
  · refine le_inf ?_ ?_
    · have h := cechInter_le U (Fin.cons ω τ : Fin (n + 2) → ι) 0
      have e : (Fin.cons ω τ : Fin (n + 2) → ι) ∘ (0 : Fin (n + 2)).succAbove = τ := by
        funext k; simp
      rw [e] at h; exact h
    · exact (iInf_le (fun k => U ((Fin.cons ω τ : Fin (n + 2) → ι) k)) 0)
  · refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => exact inf_le_right
    | succ j => exact inf_le_left.trans (iInf_le (fun j => U (τ j)) j)

theorem restrict_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  rfl

theorem cech_reidx {X : TopCat.{u}} {ι : Type*} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (A : Opens X) (c : CechCochain F 𝔘 p) (τ τ' : Fin (p + 1) → ι)
    (e : τ = τ') (h : A ≤ cechInter 𝔘 τ) (h' : A ≤ cechInter 𝔘 τ') :
    (F.map (homOfLE h).op).hom (c τ) = (F.map (homOfLE h').op).hom (c τ') := by
  subst e; rfl

theorem cons_succAbove_succ {ι : Type*} {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι) (i : Fin (m + 1)) :
    (Fin.cons ω σ : Fin (m + 2) → ι) ∘ i.succ.succAbove = Fin.cons ω (σ ∘ i.succAbove) := by
  funext j
  induction j using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.succ_succAbove_succ]

theorem cons_succAbove_zero {ι : Type*} {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι) :
    (Fin.cons ω σ : Fin (m + 2) → ι) ∘ (0 : Fin (m + 2)).succAbove = σ := by
  funext j
  simp [Fin.succAbove_zero]

theorem alg_sum {M : Type*} [AddCommGroup M] {m : ℕ} (L : M) (y : Fin m → M)
    (h : L + ∑ i : Fin m, ((-1 : ℤ) ^ ((i : ℕ) + 1)) • y i = 0) :
    L = ∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ)) • y i := by
  have h2 : ∀ i : Fin m, ((-1 : ℤ) ^ ((i : ℕ) + 1)) • y i = -(((-1 : ℤ) ^ (i : ℕ)) • y i) := by
    intro i
    rw [pow_succ, mul_smul, neg_one_smul, smul_neg]
  rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_neg_distrib] at h
  rw [← sub_eq_add_neg, sub_eq_zero] at h
  exact h

theorem stepB_cobdry : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι)
    (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι 𝔘 n F ω c hc
  refine ⟨fun τ => (F.1.map (homOfLE (cechInter_cons_eq 𝔘 ω τ).ge).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hc' : ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k)).op).hom (c (Fin.cons ω σ ∘ k.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω σ)
  rw [Fin.sum_univ_succ] at hc'
  have hE := congrArg (fun y => (F.1.map (homOfLE (cechInter_cons_eq 𝔘 ω σ).ge).op).hom y) hc'
  simp only [map_add, map_sum, map_zsmul, map_zero] at hE
  have hT0 : (F.1.map (homOfLE (cechInter_cons_eq 𝔘 ω σ).ge).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
        (c (Fin.cons ω σ ∘ (0 : Fin (n + 3)).succAbove)))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [restrict_comp]
    exact cech_reidx F.1 𝔘 (cechInter 𝔘 σ ⊓ 𝔘 ω) c _ σ (cons_succAbove_zero ω σ) _ _
  have hTi : ∀ i : Fin (n + 2), (F.1.map (homOfLE (cechInter_cons_eq 𝔘 ω σ).ge).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) i.succ)).op).hom
        (c (Fin.cons ω σ ∘ i.succ.succAbove)))
      = (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ i)).trans
          (cechInter_cons_eq 𝔘 ω (σ ∘ i.succAbove)).ge)).op).hom (c (Fin.cons ω (σ ∘ i.succAbove))) := by
    intro i
    rw [restrict_comp]
    exact cech_reidx F.1 𝔘 (cechInter 𝔘 σ ⊓ 𝔘 ω) c _ _ (cons_succAbove_succ ω σ i) _ _
  have hL := alg_sum ((F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ))
    (fun i : Fin (n + 2) => (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ i)).trans
          (cechInter_cons_eq 𝔘 ω (σ ∘ i.succAbove)).ge)).op).hom (c (Fin.cons ω (σ ∘ i.succAbove))))
    (by
      simp only [hT0, hTi, Fin.val_succ, Fin.val_zero, pow_zero, one_smul] at hE
      exact hE)
  show _ = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
        ((F.1.map (homOfLE (cechInter_cons_eq 𝔘 ω (σ ∘ k.succAbove)).ge).op).hom
          (c (Fin.cons ω (σ ∘ k.succAbove))))
  simp only [restrict_comp]
  exact hL
end N2
theorem stepB_cobdry : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι)
    (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N2.stepB_cobdry
namespace N4
/-- Restriction of a Čech section along a containment of intersections. -/
def cR {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X} (h : A ≤ B) :
    F.obj (op B) →+ F.obj (op A) :=
  (F.map (homOfLE h).op).hom

theorem cR_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (x : F.obj (op C)) :
    cR F hAB (cR F hBC x) = cR F (le_trans hAB hBC) x := by
  have h := F.map_comp (homOfLE hBC).op (homOfLE hAB).op
  exact congrArg (fun g => g.hom x) h.symm

theorem cechD_apply {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) (p : ℕ) (c : CechCochain F U p) (σ : Fin (p + 2) → ι) :
    cechD F U p c σ = ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) • cR F (cechInter_le U σ k) (c (σ ∘ k.succAbove)) :=
  rfl

theorem sa_val {m : ℕ} (k : Fin (m + 1)) (i : Fin m) :
    ((k.succAbove i : Fin (m + 1)) : ℕ) = if (i : ℕ) < (k : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 <;> simp_all [Fin.lt_def]

theorem negpow_key (a b : ℕ) : (-1 : ℤ) ^ a * (-1 : ℤ) ^ (b + 1) = -((-1 : ℤ) ^ a * (-1 : ℤ) ^ b) := by
  rw [pow_succ]; ring

theorem cech_term_cancel {X : TopCat.{u}} {ι : Type v} {p : ℕ} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) (c : CechCochain F U p) {τ τ' : Fin (p + 1) → ι} (A : Opens X)
    (h : τ = τ') (h1 : A ≤ cechInter U τ) (h2 : A ≤ cechInter U τ') (s s' : ℤ) (hs : s' = -s) :
    s • cR F h1 (c τ) + s' • cR F h2 (c τ') = 0 := by
  subst h
  subst hs
  rw [neg_smul]
  exact add_neg_cancel _

theorem cechD_sq : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (c : CechCochain F U p), cechD F U (p + 1) (cechD F U p c) = 0 := by
  intro X ι F U p c
  funext σ
  show _ = (0 : F.obj (op (cechInter U σ)))
  simp only [cechD_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul, cR_comp]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun (q : Fin (p + 1 + 2) × Fin (p + 2)) _ =>
    if h : (q.2 : ℕ) < (q.1 : ℕ) then
      ((⟨(q.2 : ℕ), by have := q.2.isLt; omega⟩ : Fin (p + 1 + 2)), (⟨(q.1 : ℕ) - 1, by have := q.1.isLt; omega⟩ : Fin (p + 2)))
    else
      ((⟨(q.2 : ℕ) + 1, by have := q.2.isLt; omega⟩ : Fin (p + 1 + 2)), (⟨(q.1 : ℕ), by have := q.1.isLt; have := q.2.isLt; omega⟩ : Fin (p + 2)))) ?_ ?_ ?_ ?_
  · intro q _
    refine cech_term_cancel F U c _ ?_ _ _ _ _ ?_
    · funext i
      simp only [Function.comp_apply]
      split_ifs with h <;> congr 1 <;> apply Fin.ext <;>
        simp only [sa_val, Fin.val_mk] <;> (try dsimp only) <;>
        (try split_ifs) <;> (try dsimp only) <;> (try split_ifs) <;> omega
    · split_ifs with h
      · have e := negpow_key (q.2 : ℕ) ((q.1 : ℕ) - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ (q.1 : ℕ))] at e
        simp only [Fin.val_mk]
        linear_combination e
      · simp only [Fin.val_mk]
        rw [pow_succ]; ring
  · intro q _ _ heq
    split_ifs at heq with h <;>
      simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_mk] at heq <;> omega
  · intro q _
    exact Finset.mem_univ _
  · intro q _
    split_ifs with h1 h2 <;> (try dsimp only at *) <;>
      simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_mk] at * <;>
      (try dsimp only at *) <;> (try split_ifs at *) <;>
      (try simp only [and_true, true_and] at *) <;> (try constructor) <;> omega
end N4
theorem cechD_sq : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (c : CechCochain F U p), cechD F U (p + 1) (cechD F U p c) = 0
  := @N4.cechD_sq
namespace N3



theorem stepB_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
  intro X _ ι 𝔘 n κ F ω hLeray x
  obtain ⟨c, hc, rfl⟩ := hLeray x
  obtain ⟨b, hb⟩ := stepB_cobdry 𝔘 n F ω c hc
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [hb]
    exact cechD_sq _ _ _ _
  have key : ∀ (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0),
      d = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) d hd = 0 := by
    rintro d hd rfl
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b _
  exact (κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc').symm.trans (key _ hc' hb)
end N3
theorem stepB_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v}
    (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι),
    (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) →
    ∀ (x : Sheaf.H F (n + 1)),
    Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0
  := @N3.stepB_zero
namespace N0






















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hND ι 𝔘 hcov κ F hLeray ω
  refine ⟨fun y₁ y₂ => ?_⟩
  obtain ⟨x₁, rfl⟩ := stepA n hdim hND F (𝔘 ω) y₁
  obtain ⟨x₂, rfl⟩ := stepA n hdim hND F (𝔘 ω) y₂
  rw [stepB_zero 𝔘 n κ F ω hLeray x₁, stepB_zero 𝔘 n κ F ω hLeray x₂]
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
