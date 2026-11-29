import Mathlib

/-! Platform v7 test (true-record framing, xhigh), team run VT5 on v7.1 (checkpoints; the goal must be sketched before it is checkpointed): assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem ses_kernel_image : ∀ {C : Type u} [Category.{v} C] [Abelian C] {A B : C} (f : A ⟶ B)
    (h : kernel.ι f ≫ Limits.factorThruImage f = 0),
    (ShortComplex.mk (kernel.ι f) (Limits.factorThruImage f) h).ShortExact := by
  intro C _ _ A B f h
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  rw [ShortComplex.exact_iff_image_eq_kernel]
  dsimp only
  have h2 := Limits.kernelSubobject_comp_mono (Limits.factorThruImage f) (Limits.image.ι f)
  simp only [Limits.image.fac] at h2
  rw [← h2, Limits.imageSubobject_mono]
end N5
theorem ses_kernel_image : ∀ {C : Type u} [Category.{v} C] [Abelian C] {A B : C} (f : A ⟶ B)
    (h : kernel.ι f ≫ Limits.factorThruImage f = 0),
    (ShortComplex.mk (kernel.ι f) (Limits.factorThruImage f) h).ShortExact
  := @N5.ses_kernel_image
namespace N6
theorem ses_image_cokernel : ∀ {C : Type u} [Category.{v} C] [Abelian C] {A B : C} (f : A ⟶ B)
    (h : Limits.image.ι f ≫ cokernel.π f = 0),
    (ShortComplex.mk (Limits.image.ι f) (cokernel.π f) h).ShortExact := by
  intro C _ _ A B f h
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  rw [ShortComplex.exact_iff_image_eq_kernel]
  dsimp only
  rw [Limits.imageSubobject_mono]
  refine Subobject.mk_eq_mk_of_comm (Limits.image.ι f) (Limits.kernel.ι (cokernel.π f))
    (Abelian.imageIsoImage f).symm ?_
  simp only [Iso.symm_hom]
  exact Limits.image.lift_fac _
end N6
theorem ses_image_cokernel : ∀ {C : Type u} [Category.{v} C] [Abelian C] {A B : C} (f : A ⟶ B)
    (h : Limits.image.ι f ≫ cokernel.π f = 0),
    (ShortComplex.mk (Limits.image.ι f) (cokernel.π f) h).ShortExact
  := @N6.ses_image_cokernel
namespace N7
theorem ext_comp_mk0_comp : ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {X A B D : C} {n : ℕ} (x : Abelian.Ext X A n) (g : A ⟶ B) (h : B ⟶ D),
    (x.comp (Abelian.Ext.mk₀ g) (add_zero n)).comp (Abelian.Ext.mk₀ h) (add_zero n) =
      x.comp (Abelian.Ext.mk₀ (g ≫ h)) (add_zero n) := by
  intro C _ _ _ X A B D n x g h
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
end N7
theorem ext_comp_mk0_comp : ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {X A B D : C} {n : ℕ} (x : Abelian.Ext X A n) (g : A ⟶ B) (h : B ⟶ D),
    (x.comp (Abelian.Ext.mk₀ g) (add_zero n)).comp (Abelian.Ext.mk₀ h) (add_zero n) =
      x.comp (Abelian.Ext.mk₀ (g ≫ h)) (add_zero n)
  := @N7.ext_comp_mk0_comp
namespace N1


















theorem ext_surj_of_vanish : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (n : ℕ),
    Subsingleton (Sheaf.H (cokernel f) (n + 1)) →
    Subsingleton (Sheaf.H (kernel f) (n + 2)) →
    Function.Surjective (fun x : Sheaf.H A (n + 1) => Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero (n + 1))) := by
  intro X _ A B f n hcok hker
  have hz1 : kernel.ι f ≫ Limits.factorThruImage f = 0 := by
    rw [← cancel_mono (Limits.image.ι f)]
    simp [Limits.image.fac, kernel.condition]
  have hz2 : Limits.image.ι f ≫ cokernel.π f = 0 := by
    rw [← cancel_epi (Limits.factorThruImage f)]
    simp [← Category.assoc, Limits.image.fac, cokernel.condition]
  have hS1 := ses_kernel_image f hz1
  have hS2 := ses_image_cokernel f hz2
  intro y
  -- Step 1: the sequence 0 → im f → B → coker f → 0 lifts y to im f
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 y (Subsingleton.elim _ _)
  have hx₁' : x₁.comp (Abelian.Ext.mk₀ (Limits.image.ι f)) (add_zero (n + 1)) = y := hx₁
  -- Step 2: the sequence 0 → ker f → A → im f → 0 lifts x₁ to A (the kernel term vanishes)
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 x₁ rfl (Subsingleton.elim _ _)
  have hx₂' : x₂.comp (Abelian.Ext.mk₀ (Limits.factorThruImage f)) (add_zero (n + 1)) = x₁ := hx₂
  refine ⟨x₂, ?_⟩
  -- Step 3: f = factorThruImage f ≫ image.ι f, so the two lifts compose to y
  have hf : f = Limits.factorThruImage f ≫ Limits.image.ι f := (Limits.image.fac f).symm
  dsimp only
  rw [hf, ← ext_comp_mk0_comp, hx₂', hx₁']
end N1
theorem ext_surj_of_vanish : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (n : ℕ),
    Subsingleton (Sheaf.H (cokernel f) (n + 1)) →
    Subsingleton (Sheaf.H (kernel f) (n + 2)) →
    Function.Surjective (fun x : Sheaf.H A (n + 1) => Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero (n + 1)))
  := @N1.ext_surj_of_vanish
namespace N2
variable {X : TopCat.{u}}

lemma vt5z_cok_stalk_surj (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) :
    Function.Surjective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom)) := by
  have hloc := (TopCat.Sheaf.isLocallySurjective_iff_epi (cokernel.π (unitPushRestrict F U))).mpr inferInstance
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp hloc x

lemma vt5z_eta_stalk_surj (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hxU : x ∈ U) :
    Function.Surjective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro t
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hW : x ∈ V ⊓ U := ⟨m, hxU⟩
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hW) (s : F.1.obj (op (V ⊓ U))), ?_⟩
  have key := TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hW (unitPushRestrict F U).hom
  refine (ConcreteCategory.comp_apply (TopCat.Presheaf.germ F.1 (V ⊓ U) x hW)
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).hom)
    (s : F.1.obj (op (V ⊓ U)))).symm.trans ?_
  rw [key]
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW s]
  try congr 1

lemma vt5z_G_stalk_zero (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hx : x ∉ closure (U : Set X)) : IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  refine AddCommGrpCat.isZero_iff_subsingleton.mpr (subsingleton_of_forall_eq 0 ?_)
  intro a
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
  let C : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxC : x ∈ V ⊓ C := ⟨m, hx⟩
  have hbot : (V ⊓ C) ⊓ U = ⊥ := by
    ext y
    constructor
    · intro h
      exact absurd (subset_closure h.2) h.1.2
    · intro h
      simp at h
  have hT : IsTerminal (F.1.obj (op ((V ⊓ C) ⊓ U))) := TopCat.Sheaf.isTerminalOfEqEmpty F hbot
  haveI : Subsingleton ((pushRestrict F U).1.obj (op (V ⊓ C))) :=
    AddCommGrpCat.subsingleton_of_isZero hT.isZero
  rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ C ≤ V)) x hxC s]
  rw [Subsingleton.elim ((ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ C ≤ V)).op)) s) 0, map_zero]

lemma vt5z_cok_stalk_zero (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hx : x ∉ frontier (U : Set X)) :
    IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  have hc : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
    congrArg (fun f => f.hom) (cokernel.condition (unitPushRestrict F U))
  by_cases hxU : x ∈ U
  · have hη := vt5z_eta_stalk_surj F U x hxU
    have hπ := vt5z_cok_stalk_surj F U x
    have hmap : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 := by
      rw [← Functor.map_comp, hc, Functor.map_zero]
    refine @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_of_forall_eq 0 ?_)
    intro a
    obtain ⟨g, rfl⟩ := hπ a
    obtain ⟨h, rfl⟩ := hη g
    rw [← ConcreteCategory.comp_apply, hmap]
    rfl
  · have hxc : x ∉ closure (U : Set X) := fun hc' => hx ⟨hc', fun hi => hxU (interior_subset hi)⟩
    have hG := vt5z_G_stalk_zero F U x hxc
    have hπ := vt5z_cok_stalk_surj F U x
    refine @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_of_forall_eq 0 ?_)
    intro a
    obtain ⟨g, rfl⟩ := hπ a
    have hg : g = 0 := @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero hG) g 0
    rw [hg, map_zero]
    rfl

lemma vt5z_frontier_interior (U : Opens X) : interior (frontier (U : Set X)) = ∅ := by
  rw [← frontier_compl]
  exact interior_frontier U.isOpen.isClosed_compl

theorem cok_eta_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1)) := by
  intro X _ n hdim F U
  exact hdim (frontier (U : Set X)) isClosed_frontier (vt5z_frontier_interior U) (cokernel (unitPushRestrict F U))
    (fun x hx => vt5z_cok_stalk_zero F U x hx)
end N2
theorem cok_eta_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
    ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1))
  := @N2.cok_eta_subsingleton
namespace N3
theorem cech_eta_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι 𝔘 n ω F c hc
  have hR : ∀ {A B C : Opens X} (hAB : A ≤ B) (hBC : B ≤ C) (x : F.1.obj (op C)),
      (F.1.map (homOfLE hAB).op).hom ((F.1.map (homOfLE hBC).op).hom x)
        = (F.1.map (homOfLE (hAB.trans hBC)).op).hom x := by
    intro A B C hAB hBC x
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
    try rfl
  have hgen : ∀ (ρ ρ' : Fin (n + 2) → ι) (h : ρ = ρ') {A : Opens X}
      (h1 : A ≤ cechInter 𝔘 ρ) (h2 : A ≤ cechInter 𝔘 ρ'),
      (F.1.map (homOfLE h1).op).hom (c ρ) = (F.1.map (homOfLE h2).op).hom (c ρ') := by
    intro ρ ρ' h A h1 h2
    subst h
    rfl
  have hconsle : ∀ {m : ℕ} (τ : Fin (m + 1) → ι),
      cechInter 𝔘 (Fin.cons (α := fun _ => ι) ω τ) ≤ cechInter 𝔘 τ := by
    intro m τ
    unfold cechInter
    refine le_iInf fun i => ?_
    refine (iInf_le (fun k => 𝔘 (Fin.cons (α := fun _ => ι) ω τ k)) i.succ).trans ?_
    simp only [Fin.cons_succ, le_refl]
  have hcons0 : ∀ {m : ℕ} (τ : Fin (m + 1) → ι),
      cechInter 𝔘 (Fin.cons (α := fun _ => ι) ω τ) ≤ 𝔘 ω := by
    intro m τ
    unfold cechInter
    refine (iInf_le (fun k => 𝔘 (Fin.cons (α := fun _ => ι) ω τ k)) 0).trans ?_
    simp only [Fin.cons_zero, le_refl]
  have hge : ∀ {m : ℕ} (τ : Fin (m + 1) → ι),
      cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons (α := fun _ => ι) ω τ) := by
    intro m τ
    unfold cechInter
    refine le_iInf fun k => ?_
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [Fin.cons_zero]
      exact inf_le_right
    · rw [Fin.cons_succ]
      exact inf_le_left.trans (iInf_le (fun j => 𝔘 (τ j)) i)
  have hEq : ∀ {m : ℕ} (τ : Fin (m + 1) → ι),
      cechInter 𝔘 (Fin.cons (α := fun _ => ι) ω τ) = cechInter 𝔘 τ ⊓ 𝔘 ω :=
    fun τ => le_antisymm (le_inf (hconsle τ) (hcons0 τ)) (hge τ)
  refine ⟨fun τ => (F.1.map (homOfLE (le_of_eq (hEq τ).symm)).op).hom (c (Fin.cons ω τ)), ?_⟩
  refine funext fun σ => ?_
  have hc' : cechD F.1 𝔘 (n + 1) c (Fin.cons ω σ) = 0 := congrFun hc (Fin.cons ω σ)
  have hcs0 : Fin.cons ω σ ∘ Fin.succAbove 0 = σ := by
    funext i
    simp [Fin.succAbove_zero]
  have hkj : ∀ j : Fin (n + 2), Fin.cons ω σ ∘ (Fin.succ j).succAbove
      = Fin.cons ω (σ ∘ j.succAbove) := by
    intro j
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [Fin.succ_succAbove_succ]
  have hexp : cechD F.1 𝔘 (n + 1) c (Fin.cons ω σ)
      = (-1 : ℤ) ^ ((0 : Fin (n + 3)) : ℕ)
          • (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (0 : Fin (n + 3)))).op).hom
              (c (Fin.cons ω σ ∘ Fin.succAbove (0 : Fin (n + 3))))
        + ∑ j : Fin (n + 2), (-1 : ℤ) ^ ((Fin.succ j : Fin (n + 3)) : ℕ)
          • (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j))).op).hom
              (c (Fin.cons ω σ ∘ (Fin.succ j).succAbove)) :=
    Fin.sum_univ_succ _
  rw [hexp] at hc'
  have hT : ∀ j : Fin (n + 2),
      cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ j.succAbove)) :=
    fun j => (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)).trans
      (le_of_eq (hEq (σ ∘ j.succAbove)).symm)
  have hSC : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := le_of_eq (hEq σ).symm
  have hA0 : (F.1.map (homOfLE hSC).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (0 : Fin (n + 3)))).op).hom
        (c (Fin.cons ω σ ∘ Fin.succAbove (0 : Fin (n + 3)))))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [hR]
    exact hgen _ _ hcs0 _ _
  have hAj : ∀ j : Fin (n + 2), (F.1.map (homOfLE hSC).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j))).op).hom
        (c (Fin.cons ω σ ∘ (Fin.succ j).succAbove)))
      = (F.1.map (homOfLE (hT j)).op).hom (c (Fin.cons ω (σ ∘ j.succAbove))) := by
    intro j
    rw [hR]
    exact hgen _ _ (hkj j) _ _
  have hφ := congrArg (fun x => (F.1.map (homOfLE hSC).op).hom x) hc'
  simp only [map_add, map_zsmul, map_sum, map_neg, map_zero, hA0, hAj] at hφ
  simp only [Fin.val_succ, Fin.val_zero, pow_succ, pow_zero, one_smul, mul_neg, mul_one,
    neg_smul, Finset.sum_neg_distrib, add_neg_eq_zero] at hφ
  have hRHS : cechD (pushRestrict F (𝔘 ω)).1 𝔘 n
      (fun τ => (F.1.map (homOfLE (le_of_eq (hEq τ).symm)).op).hom (c (Fin.cons ω τ))) σ
      = ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ)
          • (F.1.map (homOfLE (hT k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    show ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ)
          • (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
              ((F.1.map (homOfLE (le_of_eq (hEq (σ ∘ k.succAbove)).symm)).op).hom
                (c (Fin.cons ω (σ ∘ k.succAbove))))
        = _
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hR]
    try rfl
  rw [hRHS]
  show (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) = _
  exact hφ
end N3
theorem cech_eta_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (ω : ι)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N3.cech_eta_coboundary
namespace N4
theorem succAbove_comp_aux (n : ℕ) (k : Fin (n + 3)) (j : Fin (n + 2)) (hjk : j.castSucc < k) (i : Fin (n + 1)) :
    k.succAbove (j.succAbove i)
      = j.castSucc.succAbove ((⟨k.val - 1, by have := k.isLt; omega⟩ : Fin (n + 2)).succAbove i) := by
  have hk : ((j.castSucc : Fin (n + 3)) : ℕ) < k := hjk
  apply Fin.ext
  unfold Fin.succAbove
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_mk] at * <;> omega

theorem sign_succ_aux (a b : ℕ) (ha : 1 ≤ a) :
    (-1 : ℤ) ^ (a + b) = -((-1 : ℤ) ^ ((a - 1) + b)) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega, show m + 1 + b = (m + b) + 1 by omega, pow_succ]
  ring

theorem succAbove_sign_sum_aux (n : ℕ) {M : Type*} [AddCommGroup M]
    (Φ : (Fin (n + 1) → Fin (n + 3)) → M) :
    ∑ k : Fin (n + 3), ∑ j : Fin (n + 2), ((-1 : ℤ) ^ ((k : ℕ) + (j : ℕ)))
      • Φ (fun i => k.succAbove (j.succAbove i)) = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (n + 3) × Fin (n + 2) → M,
      ∀ p, f p = ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ)))
        • Φ (fun i => p.1.succAbove (p.2.succAbove i)) :=
    ⟨fun p => ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ)))
        • Φ (fun i => p.1.succAbove (p.2.succAbove i)), fun p => rfl⟩
  have hsum : ∑ k : Fin (n + 3), ∑ j : Fin (n + 2), ((-1 : ℤ) ^ ((k : ℕ) + (j : ℕ)))
      • Φ (fun i => k.succAbove (j.succAbove i)) = ∑ p : Fin (n + 3) × Fin (n + 2), f p := by
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun p _ => (hf p).symm
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (n + 3) × Fin (n + 2) => p.2.castSucc < p.1) f]
  have hA : ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => p.2.castSucc < p.1), f p
      = ∑ q ∈ Finset.univ.filter (fun p : Fin (n + 3) × Fin (n + 2) => ¬ (p.2.castSucc < p.1)),
          -f q := by
    refine Finset.sum_nbij'
      (fun p => (p.2.castSucc, (⟨p.1.val - 1, by have := p.1.isLt; omega⟩ : Fin (n + 2))))
      (fun q => (q.2.succ, (⟨min q.1.val (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩ :
        Fin (n + 2)))) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc,
        Fin.val_mk] at hp ⊢
      omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc,
        Fin.val_succ] at hq ⊢
      first
        | omega
        | (rw [min_def]; split_ifs <;> omega)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp
      have hmin : min (p.2 : ℕ) (n + 1) = p.2 := min_eq_left (Nat.le_of_lt_succ p.2.isLt)
      ext <;> simp only [Fin.val_succ, Fin.val_mk, Fin.val_castSucc, hmin] <;> omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq
      have hqle : (q.1 : ℕ) ≤ q.2 := by
        have h := hq
        rw [Fin.val_castSucc] at h
        omega
      have hmin : min (q.1 : ℕ) (n + 1) = q.1 :=
        min_eq_left (le_trans hqle (Nat.le_of_lt_succ q.2.isLt))
      ext <;> simp only [Fin.val_castSucc, Fin.val_mk, Fin.val_succ, hmin] <;> omega
    · intro p hp
      have hp' : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      have h1 : 1 ≤ (p.1 : ℕ) := by
        have h := hp'
        rw [Fin.lt_def, Fin.val_castSucc] at h
        omega
      have hΦ : (fun i => p.1.succAbove (p.2.succAbove i)) = (fun i => p.2.castSucc.succAbove
          ((⟨p.1.val - 1, by have := p.1.isLt; omega⟩ : Fin (n + 2)).succAbove i)) :=
        funext fun i => succAbove_comp_aux n p.1 p.2 hp' i
      rw [hf p]
      rw [hf]
      try dsimp only
      rw [hΦ]
      simp only [Fin.val_castSucc, Fin.val_mk]
      rw [add_comm (p.2 : ℕ), sign_succ_aux (p.1 : ℕ) (p.2 : ℕ) h1, neg_smul]
  rw [hA, Finset.sum_neg_distrib, neg_add_cancel]

theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (G : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ) (b : CechCochain G.1 𝔘 n), cechD G.1 𝔘 (n + 1) (cechD G.1 𝔘 n b) = 0 := by
  intro X ι G 𝔘 n b
  have hR : ∀ {A B C : Opens X} (hAB : A ≤ B) (hBC : B ≤ C) (x : G.1.obj (op C)),
      (G.1.map (homOfLE hAB).op).hom ((G.1.map (homOfLE hBC).op).hom x)
        = (G.1.map (homOfLE (hAB.trans hBC)).op).hom x := by
    intro A B C hAB hBC x
    rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
    try rfl
  have hsub : ∀ (σ : Fin (n + 3) → ι) (τ : Fin (n + 1) → Fin (n + 3)),
      cechInter 𝔘 σ ≤ cechInter 𝔘 (σ ∘ τ) := by
    intro σ τ
    unfold cechInter
    exact le_iInf fun i => iInf_le (fun k => 𝔘 (σ k)) (τ i)
  refine funext fun σ => ?_
  have key := succAbove_sign_sum_aux n (M := G.1.obj (op (cechInter 𝔘 σ)))
    (fun τ => (G.1.map (homOfLE (hsub σ τ)).op).hom (b (σ ∘ τ)))
  have hterm : ∀ (k : Fin (n + 3)) (j : Fin (n + 2)),
      (G.1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
          ((G.1.map (homOfLE (cechInter_le 𝔘 (σ ∘ k.succAbove) j)).op).hom
            (b ((σ ∘ k.succAbove) ∘ j.succAbove)))
        = (G.1.map (homOfLE (hsub σ (fun i => k.succAbove (j.succAbove i)))).op).hom
            (b (σ ∘ fun i => k.succAbove (j.succAbove i))) :=
    fun k j => hR _ _ _
  simp only [cechD, map_sum, map_zsmul, hterm, Finset.smul_sum, smul_smul, ← pow_add]
  exact key
end N4
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (n : ℕ) (b : CechCochain G.1 𝔘 n),
    cechD G.1 𝔘 (n + 1) (cechD G.1 𝔘 n b) = 0
  := @N4.cechD_cechD
namespace N0





























theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim2 hNW ι 𝔘 _hcov κ F hLeray ω
  -- Step A: the unit is onto on degree n + 1
  have hsurj := ext_surj_of_vanish (unitPushRestrict F (𝔘 ω)) n
    (cok_eta_subsingleton n hNW F (𝔘 ω)) (hdim2 _)
  -- Step B: the unit kills every class coming from a Čech cocycle
  have hzero : ∀ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    obtain ⟨b, hb⟩ := cech_eta_coboundary 𝔘 n ω F c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [hb]
      exact cechD_cechD _ 𝔘 n b
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    have key : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
        (h1 : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0),
        c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b →
        κ.map (pushRestrict F (𝔘 ω)) c' h1 = 0 := by
      rintro c' h1 rfl
      exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b _
    exact key _ hc' hb
  -- Step C: every class of the target is in the image of the unit, hence zero
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj a
  obtain ⟨y, rfl⟩ := hsurj b
  dsimp only
  rw [hzero x, hzero y]
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
