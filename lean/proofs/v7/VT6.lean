import Mathlib

/-! Platform v7 test (true-record framing, xhigh), team run VT6 on v7.1 (checkpoints; the goal must be sketched before it is checkpointed): assembled final proof of the full goal from scratch (no pilot lemmas).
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
section VT6zHelpers

variable {C : Type*} [Category C] [Abelian C]

theorem VT6z_ker_image_zero {A B : C} (f : A ⟶ B) :
    kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
  rw [← cancel_mono (Abelian.image.ι f)]
  simp [Abelian.image.fac]

theorem VT6z_ker_image_exact {A B : C} (f : A ⟶ B) :
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) (VT6z_ker_image_zero f)).Exact := by
  apply ShortComplex.exact_of_f_is_kernel
  refine KernelFork.IsLimit.ofι _ _ (fun {W'} g' hg' => kernel.lift f g' ?_) ?_ ?_
  · rw [← Abelian.image.fac f, ← Category.assoc, hg', zero_comp]
  · intro W' g' hg'
    simp
  · intro W' g' hg' m hm
    rw [← cancel_mono (kernel.ι f)]
    simp [hm]

variable [HasExt.{w} C]

theorem VT6z_ext_surj_gen {A B : C} (f : A ⟶ B) (Z : C) (n : ℕ)
    (hc : Subsingleton (Abelian.Ext Z (cokernel f) n))
    (hk : Subsingleton (Abelian.Ext Z (kernel f) (n + 1))) (y : Abelian.Ext Z B n) :
    ∃ x : Abelian.Ext Z A n, x.comp (Abelian.Ext.mk₀ f) (add_zero n) = y := by
  have hS1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (VT6z_ker_image_zero f)).ShortExact :=
    ShortComplex.ShortExact.mk' (VT6z_ker_image_exact f) inferInstance inferInstance
  have hS2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
      (kernel.condition (cokernel.π f))).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS2 y (Subsingleton.elim _ _)
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS1 z rfl (Subsingleton.elim _ _)
  have hmk : Abelian.Ext.mk₀ f = (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp
      (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  have h1 := Abelian.Ext.comp_assoc x (Abelian.Ext.mk₀ (Abelian.factorThruImage f))
    (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero n) (add_zero 0)
    (show n + 0 + 0 = n by simp)
  refine ⟨x, ?_⟩
  rw [hmk, ← h1, hx, hz]

end VT6zHelpers

theorem ext_surj_of_vanishing : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (Z : TopCat.Sheaf AddCommGrpCat.{u} X) (n : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) n) → Subsingleton (Abelian.Ext Z (kernel f) (n + 1)) → ∀ (y : Abelian.Ext Z B n), ∃ x : Abelian.Ext Z A n, x.comp (Abelian.Ext.mk₀ f) (add_zero n) = y := by
  intro X _ A B f Z n hc hk y
  exact VT6z_ext_surj_gen f Z n hc hk y
end N1
theorem ext_surj_of_vanishing : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (Z : TopCat.Sheaf AddCommGrpCat.{u} X) (n : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) n) → Subsingleton (Abelian.Ext Z (kernel f) (n + 1)) → ∀ (y : Abelian.Ext Z B n), ∃ x : Abelian.Ext Z A n, x.comp (Abelian.Ext.mk₀ f) (add_zero n) = y
  := @N1.ext_surj_of_vanishing
namespace N2
theorem stalk_cokernel_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hloc : TopCat.Presheaf.IsLocallySurjective (cokernel.π (unitPushRestrict F U)).hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi (cokernel.π (unitPushRestrict F U))).mpr inferInstance
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp hloc x
  have hcomp : ∀ (W : Opens X) (t : F.1.obj (op W)),
      (cokernel.π (unitPushRestrict F U)).hom.app (op W) ((unitPushRestrict F U).hom.app (op W) t) = 0 := by
    intro W t
    have h : (unitPushRestrict F U ≫ cokernel.π (unitPushRestrict F U)).hom.app (op W) t = 0 := by
      rw [cokernel.condition]
      rfl
    exact h
  have hkill : ∀ g : (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).obj (pushRestrict F U).1,
      ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        (cokernel.π (unitPushRestrict F U)).hom) g = 0 := by
    by_cases hxU : x ∈ U
    · intro g
      obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ g
      have hW : x ∈ V ⊓ U := ⟨hxV, hxU⟩
      have e : TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV s =
          TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hW
            ((unitPushRestrict F U).hom.app (op (V ⊓ U)) s) :=
        (TopCat.Presheaf.germ_res_apply _ (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW s).symm
      have key := hcomp (V ⊓ U) s
      rw [e, TopCat.Presheaf.stalkFunctor_map_germ_apply]
      exact (congrArg (ConcreteCategory.hom (TopCat.Presheaf.germ (cokernel (unitPushRestrict F U)).1 (V ⊓ U) x hW)) key).trans (map_zero _)
    · intro g
      have hxc : x ∉ closure (U : Set X) := fun h => hx ⟨h, fun hi => hxU (interior_subset hi)⟩
      have hV0 : IsOpen ((closure (U : Set X))ᶜ) := isClosed_closure.isOpen_compl
      obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ g
      let W : Opens X := V ⊓ ⟨(closure (U : Set X))ᶜ, hV0⟩
      have hxW : x ∈ W := ⟨hxV, hxc⟩
      have hWU : W ⊓ U = ⊥ := by
        apply TopologicalSpace.Opens.ext
        ext y
        constructor
        · rintro ⟨⟨_, hyc⟩, hyU⟩
          exact absurd (subset_closure hyU) hyc
        · intro hy
          exact absurd hy (by simp)
      have hsW : Subsingleton ((pushRestrict F U).1.obj (op W)) := by
        have hF0 : Subsingleton (F.1.obj (op (⊥ : Opens X))) :=
          AddCommGrpCat.subsingleton_of_isZero
            (CategoryTheory.Limits.IsTerminal.isZero (TopCat.Sheaf.isTerminalOfEqEmpty F rfl))
        show Subsingleton (F.1.obj (op (W ⊓ U)))
        rw [hWU]
        exact hF0
      have hres := TopCat.Presheaf.germ_res_apply _ (homOfLE (inf_le_left : W ≤ V)) x hxW s
      rw [← hres]
      have h0 : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ≤ V)).op) s = 0 :=
        Subsingleton.elim _ _
      rw [h0, map_zero]
      exact map_zero _
  have hsub : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).obj (cokernel (unitPushRestrict F U)).1) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨g, rfl⟩ := hsurj a
    obtain ⟨g', rfl⟩ := hsurj b
    rw [hkill g, hkill g']
  exact @AddCommGrpCat.isZero_of_subsingleton _ hsub
end N2
theorem stalk_cokernel_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.stalk_cokernel_zero
namespace N3
theorem cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechD G.1 𝔘 (n + 1) (cechMap f.hom 𝔘 (n + 1) c) = 0 := by
  intro X ι 𝔘 n F G f c hc
  have hnat : ∀ {V W : Opens X} (h : V ≤ W) (x : F.1.obj (op W)),
      (G.1.map (homOfLE h).op).hom ((f.hom.app (op W)).hom x)
        = (f.hom.app (op V)).hom ((F.1.map (homOfLE h).op).hom x) := by
    intro V W h x
    exact ConcreteCategory.congr_hom (f.hom.naturality (homOfLE h).op).symm x
  have hsum : ∀ σ : Fin (n + 1 + 1 + 1) → ι,
      cechD G.1 𝔘 (n + 1) (cechMap f.hom 𝔘 (n + 1) c) σ
        = (f.hom.app (op (cechInter 𝔘 σ))).hom (cechD F.1 𝔘 (n + 1) c σ) := by
    intro σ
    simp only [cechD, cechMap, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro k _
    rw [hnat]
  funext σ
  rw [hsum σ, hc]
  exact map_zero _
end N3
theorem cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechD G.1 𝔘 (n + 1) (cechMap f.hom 𝔘 (n + 1) c) = 0
  := @N3.cechMap_cocycle
namespace N5
theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  intro X ι 𝔘 n F ω c hc
  have hgen : ∀ (g g' : Fin (n + 2) → ι), g = g' → ∀ (W : Opens X) (h : W ≤ cechInter 𝔘 g) (h' : W ≤ cechInter 𝔘 g'),
      (F.1.map (homOfLE h).op).hom (c g) = (F.1.map (homOfLE h').op).hom (c g') := by
    intro g g' e W h h'
    subst e
    rfl
  have hcomp : ∀ {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.1.obj (op C)),
      (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x)
        = (F.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    exact ConcreteCategory.congr_hom (F.1.map_comp (homOfLE h2).op (homOfLE h1).op).symm x
  have hle : ∀ {m : ℕ} (σ : Fin (m + 1) → ι), cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := by
    intro m σ
    unfold cechInter
    apply le_iInf
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero]
      exact inf_le_right
    · simp only [Fin.cons_succ]
      exact inf_le_left.trans (iInf_le _ j)
  have hsgn : ∀ (W : Opens X) (k : ℕ) (x : F.1.obj (op W)), ((-1 : ℤ) ^ (k + 1)) • x = -(((-1 : ℤ) ^ k) • x) := by
    intro W k x
    rw [pow_succ, mul_neg_one, neg_smul]
  refine ⟨fun σ => (F.1.map (homOfLE (hle σ)).op).hom (c (Fin.cons ω σ)), ?_⟩
  funext τ
  have e0 : Fin.cons ω τ ∘ (0 : Fin (n + 3)).succAbove = τ := by
    funext i
    simp
  have es : ∀ k : Fin (n + 2), Fin.cons ω τ ∘ (Fin.succ k).succAbove = Fin.cons ω (τ ∘ k.succAbove) := by
    intro k
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.succ_succAbove_zero]
    · simp [Fin.succ_succAbove_succ]
  have hcz2 : ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ) k)).op).hom (c (Fin.cons ω τ ∘ k.succAbove)) = 0 := by
    have hcz : (cechD F.1 𝔘 (n + 1) c) (Fin.cons ω τ) = 0 := by
      rw [hc]; rfl
    exact hcz
  have hA : ∀ k : Fin (n + 2), (F.1.map (homOfLE ((hle τ).trans (cechInter_le 𝔘 (Fin.cons ω τ) (Fin.succ k)))).op).hom (c (Fin.cons ω τ ∘ (Fin.succ k).succAbove))
      = (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k)).trans (hle (τ ∘ k.succAbove)))).op).hom (c (Fin.cons ω (τ ∘ k.succAbove))) :=
    fun k => hgen _ _ (es k) _ _ _
  have hB : (F.1.map (homOfLE ((hle τ).trans (cechInter_le 𝔘 (Fin.cons ω τ) 0))).op).hom (c (Fin.cons ω τ ∘ (0 : Fin (n + 3)).succAbove))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ) :=
    hgen _ _ e0 _ _ _
  rw [Fin.sum_univ_succ] at hcz2
  have hres := congrArg (fun x => (F.1.map (homOfLE (hle τ)).op).hom x) hcz2
  simp only [map_add, map_sum, map_zsmul, map_zero] at hres
  simp only [hcomp] at hres
  simp only [hA, hB, pow_zero, one_smul, Fin.val_succ, Fin.val_zero, hsgn, Finset.sum_neg_distrib] at hres
  show (∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))).op).hom ((F.1.map (homOfLE (hle (τ ∘ k.succAbove))).op).hom (c (Fin.cons ω (τ ∘ k.succAbove)))))
    = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ)
  simp only [hcomp]
  exact (add_neg_eq_zero.mp hres).symm
end N5
theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
  := @N5.cech_contract
namespace N4



theorem cech_natural_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) (hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0), κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc' = 0 := by
  intro X _ ι 𝔘 n κ F ω c hc hc'
  obtain ⟨b, hb⟩ := cech_contract 𝔘 n F ω c hc
  have key : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hc'' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0) (b' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n), cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b' = c' → κ.map (pushRestrict F (𝔘 ω)) c' hc'' = 0 := by
    rintro c' hc'' b' rfl
    exact κ.map_coboundary _ b' hc''
  exact key _ hc' b hb
end N4
theorem cech_natural_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) (hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0), κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc' = 0
  := @N4.cech_natural_zero
namespace N0












theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hZ ι 𝔘 hcov κ F hLeray ω
  have hfr : interior (frontier ((𝔘 ω : Opens X) : Set X)) = ∅ := by
    rw [← frontier_compl]
    exact interior_frontier (𝔘 ω).isOpen.isClosed_compl
  have hcok : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hZ _ isClosed_frontier hfr _ (fun x hx => stalk_cokernel_zero F (𝔘 ω) x hx)
  have hker : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 2)) :=
    hdim (kernel (unitPushRestrict F (𝔘 ω)))
  have hall : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := ext_surj_of_vanishing (unitPushRestrict F (𝔘 ω)) _ (n + 1) hcok hker y
    obtain ⟨c, hc, hxc⟩ := hLeray x
    have hc' := cechMap_cocycle 𝔘 n F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) c hc
    rw [← hx, ← hxc, ← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    exact cech_natural_zero 𝔘 n κ F ω c hc hc'
  exact subsingleton_of_forall_eq 0 hall
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
