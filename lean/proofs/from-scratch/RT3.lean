import Mathlib

/-! Framing experiment, wave 3 (true-record framing), team run RT3: assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem image_ses_left : ∀ {C : Type*} [Category C] [Abelian C] {A B : C} (f : A ⟶ B),
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, kernel.condition, zero_comp])).ShortExact := by
  intro C _ _ A B f
  have hs : ∀ s : KernelFork (Abelian.factorThruImage f), s.ι ≫ f = 0 := fun s => by
    have h1 : Fork.ι s ≫ Abelian.factorThruImage f ≫ Abelian.image.ι f = 0 := by
      rw [← Category.assoc, KernelFork.condition, zero_comp]
    rwa [Abelian.image.fac] at h1
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  apply ShortComplex.exact_of_f_is_kernel
  exact Fork.IsLimit.mk _ (fun s => kernel.lift f s.ι (hs s))
    (fun s => kernel.lift_ι f s.ι (hs s))
    (fun s m hm => (cancel_mono (kernel.ι f)).1 (hm.trans (kernel.lift_ι f s.ι (hs s)).symm))
end N1
theorem image_ses_left : ∀ {C : Type*} [Category C] [Abelian C] {A B : C} (f : A ⟶ B),
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, kernel.condition, zero_comp])).ShortExact
  := @N1.image_ses_left
namespace N2
open CategoryTheory Limits Abelian

theorem image_ses_right : ∀ {C : Type*} [Category C] [Abelian C] {A B : C} (f : A ⟶ B),
    (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (by simp)).ShortExact := by
  intro C _ _ A B f
  have hcof : ∀ t : CokernelCofork (Abelian.image.ι f), f ≫ t.π = 0 := fun t => by
    have h2 : Abelian.factorThruImage f ≫ Abelian.image.ι f ≫ t.π = 0 := by
      rw [CokernelCofork.condition, comp_zero]
    rw [← Category.assoc, Abelian.image.fac] at h2
    exact h2
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  apply ShortComplex.exact_of_g_is_cokernel
  exact Cofork.IsColimit.mk _ (fun s => cokernel.desc f s.π (hcof s))
    (fun s => cokernel.π_desc f s.π (hcof s))
    (fun s m hm => (cancel_epi (cokernel.π f)).1 (hm.trans (cokernel.π_desc f s.π (hcof s)).symm))
end N2
theorem image_ses_right : ∀ {C : Type*} [Category C] [Abelian C] {A B : C} (f : A ⟶ B),
    (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (by simp)).ShortExact
  := @N2.image_ses_right
namespace N3
theorem ext_surj_of_subsing : ∀ {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] (Z : C) {A B : C}
    (f : A ⟶ B) (m : ℕ) (hC : Subsingleton (Abelian.Ext Z (cokernel f) m))
    (hK : Subsingleton (Abelian.Ext Z (kernel f) (m + 1))) (y : Abelian.Ext Z B m),
    ∃ x : Abelian.Ext Z A m, x.comp (Abelian.Ext.mk₀ f) (add_zero m) = y := by
  intro C _ _ _ Z A B f m hC hK y
  obtain ⟨xI, hxI⟩ := Abelian.Ext.covariant_sequence_exact₂ Z (image_ses_right f) y
    (@Subsingleton.elim _ hC _ _)
  obtain ⟨xA, hxA⟩ := Abelian.Ext.covariant_sequence_exact₃ Z (image_ses_left f) xI rfl
    (@Subsingleton.elim _ hK _ _)
  refine ⟨xA, ?_⟩
  have hA : xA.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero m) = xI := hxA
  have hB : xI.comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) = y := hxI
  rw [← hB, ← hA, Abelian.Ext.comp_assoc (a₁ := m) (a₂ := 0) (a₃ := 0) (a₁₂ := m) (a₂₃ := 0)
    (a := m) _ _ _ (add_zero m) (add_zero 0) (by simp), Abelian.Ext.mk₀_comp_mk₀]
  exact congrArg (fun g => xA.comp (Abelian.Ext.mk₀ g) (add_zero m)) (Abelian.image.fac f).symm
end N3
theorem ext_surj_of_subsing : ∀ {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] (Z : C) {A B : C}
    (f : A ⟶ B) (m : ℕ) (hC : Subsingleton (Abelian.Ext Z (cokernel f) m))
    (hK : Subsingleton (Abelian.Ext Z (kernel f) (m + 1))) (y : Abelian.Ext Z B m),
    ∃ x : Abelian.Ext Z A m, x.comp (Abelian.Ext.mk₀ f) (add_zero m) = y
  := @N3.ext_surj_of_subsing
namespace N4
def rt3z_O {X : TopCat.{u}} (U : Opens X) : Opens X :=
  ⟨(closure (U : Set X))ᶜ, isOpen_compl_iff.mpr isClosed_closure⟩

noncomputable abbrev rt3z_Q {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) :
    TopCat.Presheaf AddCommGrpCat.{u} X :=
  (cokernel (unitPushRestrict F U)).1

abbrev rt3z_P {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) :
    TopCat.Presheaf AddCommGrpCat.{u} X :=
  (pushRestrict F U).1

theorem rt3z_stalk_epi {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : F ⟶ G) [Epi φ] (x : X) :
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.1)) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks φ.1).mp
    ((CategoryTheory.Sheaf.isLocallySurjective_iff_epi' (J := Opens.grothendieckTopology X) AddCommGrpCat.{u} φ).mpr inferInstance) x

theorem rt3z_eta_surj {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∈ U) :
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1)) := by
  intro t
  obtain ⟨V, m, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (rt3z_P F U) t
  have hxW : x ∈ V ⊓ U := (show x ∈ V ∧ x ∈ U from ⟨m, hx⟩)
  let s' : F.1.obj (op (V ⊓ U)) := s
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW) s', ?_⟩
  rw [← hs, ← TopCat.Presheaf.germ_res_apply' (rt3z_P F U)
    (homOfLE (inf_le_left : V ⊓ U ≤ V)).op x hxW s]
  simp only [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  congr 1
  all_goals first | rfl | simp [rt3z_P, unitPushRestrict, unitRestrictPush, restrictPush]

theorem rt3z_bot_isZero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    IsZero (F.1.obj (op (⊥ : Opens X))) :=
  (TopCat.Sheaf.isTerminalOfEqEmpty F (U := ⊥) rfl).isZero

theorem rt3z_zero_of_isZero {Z : AddCommGrpCat.{u}} (h : IsZero Z) (a : Z) : a = 0 := by
  let f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ Z :=
    AddCommGrpCat.ofHom
      { toFun := fun n => n.down • a
        map_zero' := by simp
        map_add' := fun m n => by simp [add_zsmul] }
  have h1 : f = 0 := h.eq_of_tgt f 0
  have h2 := congrArg (fun g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ Z => ConcreteCategory.hom g (ULift.up 1)) h1
  simpa [f] using h2

theorem rt3z_subsing {Z : AddCommGrpCat.{u}} (h : IsZero Z) (a b : Z) : a = b :=
  (rt3z_zero_of_isZero h a).trans (rt3z_zero_of_isZero h b).symm

theorem cokernel_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hz : ∀ t : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (rt3z_Q F U), t = 0 := by
    intro t
    obtain ⟨s, hs⟩ := rt3z_stalk_epi (cokernel.π (unitPushRestrict F U)) x t
    by_cases hU : x ∈ U
    · obtain ⟨r, hr⟩ := rt3z_eta_surj F U x hU s
      obtain ⟨W, hW, r0, hr0⟩ := TopCat.Presheaf.exists_germ_eq F.1 r
      have hz0 : ConcreteCategory.hom ((cokernel.π (unitPushRestrict F U)).1.app (op W))
          (ConcreteCategory.hom ((unitPushRestrict F U).1.app (op W)) r0) = 0 := by
        have h := congrArg (fun f : F ⟶ cokernel (unitPushRestrict F U) =>
          ConcreteCategory.hom (f.1.app (op W)) r0) (cokernel.condition (unitPushRestrict F U))
        exact h
      rw [← hs, ← hr, ← hr0]
      simp only [TopCat.Presheaf.stalkFunctor_map_germ_apply]
      rw [hz0]
      exact map_zero _
    · have hcl : x ∉ closure (U : Set X) := fun h =>
        hx (by unfold frontier; exact (Set.mem_diff x).mpr ⟨h, fun hi => hU (interior_subset hi)⟩)
      have hxO : x ∈ rt3z_O U := hcl
      have hsG : ∀ s0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (rt3z_P F U), s0 = 0 := by
        intro s0
        obtain ⟨V, m, g, hg⟩ := TopCat.Presheaf.exists_germ_eq (rt3z_P F U) s0
        have hxW : x ∈ V ⊓ rt3z_O U := (show x ∈ V ∧ x ∈ rt3z_O U from ⟨m, hxO⟩)
        have hWU : (V ⊓ rt3z_O U) ⊓ U = ⊥ := by
          ext y
          constructor
          · rintro ⟨⟨_, hyO⟩, hyU⟩
            exact hyO (subset_closure (show y ∈ (U : Set X) from hyU))
          · intro hy
            exact absurd hy (by simp)
        have hz1 : IsZero ((rt3z_P F U).obj (op (V ⊓ rt3z_O U))) := by
          show IsZero (F.1.obj (op ((V ⊓ rt3z_O U) ⊓ U)))
          rw [hWU]
          exact rt3z_bot_isZero F
        have key := TopCat.Presheaf.germ_res_apply' (rt3z_P F U)
          (homOfLE (inf_le_left : V ⊓ rt3z_O U ≤ V)).op x hxW g
        have e0 : ConcreteCategory.hom ((rt3z_P F U).map (homOfLE (inf_le_left : V ⊓ rt3z_O U ≤ V)).op) g = 0 :=
          rt3z_subsing hz1 _ _
        rw [← hg, ← key, e0]
        exact map_zero _
      rw [← hs, hsG s]
      exact map_zero _
  have hsub : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (rt3z_Q F U)) :=
    ⟨fun a b => by rw [hz a, hz b]⟩
  exact @AddCommGrpCat.isZero_of_subsingleton _ hsub
end N4
theorem cokernel_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N4.cokernel_stalk_zero
namespace N5
open Opposite CategoryTheory

lemma cons_le_aux {ι : Type v} {X : TopCat.{u}} (𝔘 : ι → Opens X) {p : ℕ} (ω : ι) (τ : Fin (p + 1) → ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := by
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · exact inf_le_right
  · exact le_trans inf_le_left (iInf_le (fun k => 𝔘 (τ k)) j)

lemma nat_apply {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G)
    {A B : (Opens X)ᵒᵖ} (g : A ⟶ B) (x : F.obj A) :
    (G.map g).hom ((f.app A).hom x) = (f.app B).hom ((F.map g).hom x) := by
  have h := ConcreteCategory.congr_hom (f.naturality g) x
  simp only [ConcreteCategory.comp_apply] at h
  exact h.symm

lemma cechD_cechMap_aux {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) {p : ℕ} (c : CechCochain F 𝔘 p) :
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  funext σ
  simp only [cechD, cechMap]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, nat_apply]

/-- contracting homotopy: `b τ = c (ω, τ)` restricted to `U` -/
def homB {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (c : CechCochain F.1 𝔘 (n + 1)) : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n :=
  fun τ => (F.1.map (homOfLE (cons_le_aux 𝔘 ω τ)).op).hom (c (Fin.cons ω τ))

lemma map_map_aux {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) =
      (F.map (homOfLE (h1.trans h2)).op).hom x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma cochain_transport {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (c : CechCochain F 𝔘 p) {τ τ' : Fin (p+1) → ι} (h : τ = τ')
    {A : Opens X} (hA : A ≤ cechInter 𝔘 τ) (hA' : A ≤ cechInter 𝔘 τ') :
    (F.map (homOfLE hA).op).hom (c τ) = (F.map (homOfLE hA').op).hom (c τ') := by
  subst h
  rfl

lemma hsk_aux {ι : Type v} {p : ℕ} (ω : ι) (σ : Fin (p+1) → ι) (k : Fin (p+1)) :
    (Fin.cons ω σ : Fin (p+2) → ι) ∘ (Fin.succ k).succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
  funext j
  induction j using Fin.cases with
  | zero => simp
  | succ i => simp [Fin.succ_succAbove_succ]

lemma hs0_aux {ι : Type v} {p : ℕ} (ω : ι) (σ : Fin (p+1) → ι) :
    (Fin.cons ω σ : Fin (p+2) → ι) ∘ (0 : Fin (p+2)).succAbove = σ := by
  funext j
  simp

lemma alt_sum_aux {M : Type*} [AddCommGroup M] {m : ℕ} (a : M) (t : Fin m → M)
    (h : a + ∑ k : Fin m, ((-1:ℤ)^((k:ℕ)+1)) • t k = 0) :
    a = ∑ k : Fin m, ((-1:ℤ)^(k:ℕ)) • t k := by
  have e : ∀ k : Fin m, ((-1:ℤ)^((k:ℕ)+1)) • t k = -(((-1:ℤ)^(k:ℕ)) • t k) := fun k => by
    rw [pow_succ, mul_neg_one, neg_zsmul]
  simp only [e, Finset.sum_neg_distrib] at h
  exact add_neg_eq_zero.mp h

lemma hb_core {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) {m : ℕ} (c : CechCochain F.1 𝔘 (m + 1))
    (σ : Fin (m + 1 + 1) → ι) (hc : cechD F.1 𝔘 (m + 1) c = 0) :
    (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) =
      ∑ k : Fin (m + 1 + 1), ((-1:ℤ)^(k:ℕ)) •
        (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)).trans
          (cons_le_aux 𝔘 ω (σ ∘ k.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
  have hc' : (cechD F.1 𝔘 (m + 1) c) (Fin.cons ω σ) = 0 := by
    rw [hc]
    rfl
  simp only [cechD] at hc'
  rw [Fin.sum_univ_succ] at hc'
  have hVW : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := cons_le_aux 𝔘 ω σ
  have h2 := congrArg (F.1.map (homOfLE hVW).op).hom hc'
  simp only [map_add, map_sum, map_zsmul, map_zero, map_map_aux] at h2
  have E0 : (F.1.map (homOfLE (hVW.trans (cechInter_le 𝔘 (Fin.cons ω σ) 0))).op).hom
      (c (Fin.cons ω σ ∘ (0 : Fin (m + 1 + 1 + 1)).succAbove)) =
      (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) :=
    cochain_transport F.1 𝔘 c (hs0_aux ω σ) _ _
  have Ek : ∀ k : Fin (m + 1 + 1),
      (F.1.map (homOfLE (hVW.trans (cechInter_le 𝔘 (Fin.cons ω σ) k.succ))).op).hom
        (c (Fin.cons ω σ ∘ (Fin.succ k).succAbove)) =
      (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)).trans
        (cons_le_aux 𝔘 ω (σ ∘ k.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) :=
    fun k => cochain_transport F.1 𝔘 c (hsk_aux ω σ k) _ _
  simp only [E0, Ek, Fin.val_succ, Fin.val_zero, pow_zero, one_zsmul] at h2
  exact alt_sum_aux _ _ h2

lemma hb_eq_aux {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) {n : ℕ} (c : CechCochain F.1 𝔘 (n + 1))
    (hc : cechD F.1 𝔘 (n + 1) c = 0) :
    cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c =
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (homB F 𝔘 ω c) := by
  funext σ
  have hR : ∀ k : Fin (n + 1 + 1),
      ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
        (homB F 𝔘 ω c (σ ∘ k.succAbove)) =
      (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)).trans
        (cons_le_aux 𝔘 ω (σ ∘ k.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    intro k
    exact map_map_aux F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))
      (cons_le_aux 𝔘 ω (σ ∘ k.succAbove)) _
  simp only [cechMap, cechD, unitPushRestrict, unitRestrictPush]
  simp only [hR]
  exact hb_core F 𝔘 ω c σ hc

theorem eta_comp_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hLeray : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ ι 𝔘 n κ F hLeray ω x
  obtain ⟨c, hc, rfl⟩ := hLeray x
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [cechD_cechMap_aux, hc]
    funext σ
    exact map_zero ((unitPushRestrict F (𝔘 ω)).hom.app (op (cechInter 𝔘 σ))).hom
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
  have hb := hb_eq_aux F 𝔘 ω c hc
  have hcb : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (homB F 𝔘 ω c)) = 0 := by
    rw [← hb]
    exact hc'
  have key := κ.map_coboundary (pushRestrict F (𝔘 ω)) (homB F 𝔘 ω c) hcb
  convert key using 2
end N5
theorem eta_comp_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v}
    (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (hLeray : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι)
    (x : Sheaf.H F (n + 1)),
    Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N5.eta_comp_zero
namespace N0
open CategoryTheory Limits Abelian TopologicalSpace Opposite



























theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hZ ι 𝔘 _hcov κ F hLeray ω
  have hint : interior (frontier ((𝔘 ω : Opens X) : Set X)) = ∅ := by
    rw [← frontier_compl]
    exact interior_frontier (𝔘 ω).isOpen.isClosed_compl
  have hC := hZ (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier hint
    (cokernel (unitPushRestrict F (𝔘 ω))) (cokernel_stalk_zero F (𝔘 ω))
  have hK := hdim (kernel (unitPushRestrict F (𝔘 ω)))
  have hsub : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := ext_surj_of_subsing _ (unitPushRestrict F (𝔘 ω)) (n + 1) hC hK y
    rw [← hx]
    exact eta_comp_zero 𝔘 n κ F hLeray ω x
  exact ⟨fun a b => (hsub a).trans (hsub b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
