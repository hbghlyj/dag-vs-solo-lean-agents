import Mathlib

/-! Effort round (medium effort, true-record framing), team run MT4: assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem surj_sheaf : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G),
    Subsingleton (Sheaf.H (cokernel f) (n + 1)) → Subsingleton (Sheaf.H (kernel f) (n + 2)) →
    ∀ y : Sheaf.H G (n + 1), ∃ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero (n + 1)) = y := by
  intro X _ n F G f hC hK y
  have h2 : ∀ {W' : TopCat.Sheaf AddCommGrpCat.{u} X} (g' : W' ⟶ F),
      g' ≫ Abelian.factorThruImage f = 0 → g' ≫ f = 0 := by
    intro W' g' h
    rw [← Abelian.image.fac f, ← Category.assoc, h, zero_comp]
  have hw1 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, kernel.condition,
      zero_comp]
  have hex1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hw1).Exact :=
    ShortComplex.exact_of_f_is_kernel _
      (KernelFork.IsLimit.ofι _ hw1 (fun g' h => kernel.lift f g' (h2 g' h))
        (fun g' h => kernel.lift_ι _ _ _)
        (fun g' h m hm => by
          rw [← cancel_mono (kernel.ι f), kernel.lift_ι]
          exact hm))
  have hS1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hw1).ShortExact :=
    ShortComplex.ShortExact.mk' hex1 inferInstance inferInstance
  have hex2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
      (kernel.condition (cokernel.π f))).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (cokernel.π f))
  have hS2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
      (kernel.condition (cokernel.π f))).ShortExact :=
    ShortComplex.ShortExact.mk' hex2 inferInstance inferInstance
  have hy1 : Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero (n + 1)) = 0 :=
    @Subsingleton.elim _ hC _ _
  obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 y hy1
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 w rfl
    (@Subsingleton.elim _ hK _ _)
  refine ⟨x, ?_⟩
  have hf : Abelian.Ext.mk₀ f
      = (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp (Abelian.Ext.mk₀ (Abelian.image.ι f))
          (add_zero 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  rw [hf, ← Abelian.Ext.comp_assoc, hx]
  exact hw
  all_goals rfl
end N1
theorem surj_sheaf : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G),
    Subsingleton (Sheaf.H (cokernel f) (n + 1)) → Subsingleton (Sheaf.H (kernel f) (n + 2)) →
    ∀ y : Sheaf.H G (n + 1), ∃ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero (n + 1)) = y
  := @N1.surj_sheaf
namespace N2
theorem coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  set η := unitPushRestrict F U with hηdef
  set π := cokernel.π η with hπdef
  set φ := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom with hφdef
  set ψ := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom with hψdef
  -- the stalk of the cokernel projection is surjective
  have hψs : Function.Surjective (ConcreteCategory.hom ψ) := by
    have hloc : TopCat.Presheaf.IsLocallySurjective π.hom :=
      (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} π).2 inferInstance
    exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks π.hom).1 hloc x
  -- composite of the two stalk maps is zero
  have h1 : η.hom ≫ π.hom = 0 := congrArg (fun f => f.hom) (cokernel.condition η)
  have h2 : φ ≫ ψ = 0 := by
    rw [hφdef, hψdef, ← Functor.map_comp, h1, Functor.map_zero]
  have hcomp : ∀ b, ConcreteCategory.hom ψ (ConcreteCategory.hom φ b) = 0 := by
    intro b
    exact ConcreteCategory.congr_hom h2 b
  by_cases hxU : x ∈ (U : Set X)
  · -- the stalk map of the unit is surjective at x in U
    have hφs : Function.Surjective (ConcreteCategory.hom φ) := by
      intro t
      obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
      have hW : x ∈ V ⊓ U := by simpa using And.intro hxV hxU
      refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hW) s, ?_⟩
      rw [← hs]
      refine Eq.trans (ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hW η.hom) s) ?_
      rw [← TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW]
      rfl
    have hall : ∀ t : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel η).1, t = 0 := by
      intro t
      obtain ⟨a, rfl⟩ := hψs t
      obtain ⟨b, rfl⟩ := hφs a
      exact hcomp b
    have hsubs : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel η).1) :=
      ⟨fun a b => (hall a).trans (hall b).symm⟩
    exact AddCommGrpCat.isZero_of_subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel η).1)
  · -- x lies in the interior of the complement of U, where the stalk of j_*(F|_U) vanishes
    have hxcl : x ∈ (closure (U : Set X))ᶜ := fun hcl => hx ⟨hcl, fun hi => hxU (interior_subset hi)⟩
    have hsub : (closure (U : Set X))ᶜ ⊆ (U : Set X)ᶜ := fun y hy hU => hy (subset_closure hU)
    have hxint : x ∈ interior (U : Set X)ᶜ :=
      interior_maximal hsub isClosed_closure.isOpen_compl hxcl
    have hbot : ∀ (W : Opens X), W ⊓ U = ⊥ → ∀ t : F.1.obj (op (W ⊓ U)), t = 0 := by
      intro W hW
      have hbotmem : (⊥ : Sieve (⊥ : Opens X)) ∈ (Opens.grothendieckTopology X) (⊥ : Opens X) := by
        show ∀ y ∈ (⊥ : Opens X), _
        intro y hy
        simp at hy
      have hT : IsTerminal (F.1.obj (op (⊥ : Opens X))) :=
        CategoryTheory.Sheaf.isTerminalOfBotCover F ⊥ hbotmem
      have hsub0 := AddCommGrpCat.subsingleton_of_isZero hT.isZero
      intro t
      revert t
      rw [hW]
      intro t
      exact Subsingleton.elim t 0
    obtain ⟨Z, hZ⟩ : ∃ Z : Opens X, (Z : Set X) = interior (U : Set X)ᶜ :=
      ⟨⟨interior (U : Set X)ᶜ, isOpen_interior⟩, rfl⟩
    have hG : ∀ a : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1, a = 0 := by
      intro a
      obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
      have hxZ : x ∈ Z := by
        rw [← SetLike.mem_coe, hZ]
        exact hxint
      have hxW : x ∈ V ⊓ Z := by simpa using And.intro hxV hxZ
      have hWU : (V ⊓ Z) ⊓ U = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        have hyZ : y ∈ (Z : Set X) := hy.1.2
        rw [hZ] at hyZ
        exact absurd hy.2 (interior_subset hyZ)
      have h0 : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ Z ≤ V)).op) s = 0 :=
        hbot (V ⊓ Z) hWU _
      rw [← hs, ← TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ Z ≤ V)) x hxW,
        ConcreteCategory.comp_apply, h0, map_zero]
      rfl
    have hall : ∀ t : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel η).1, t = 0 := by
      intro t
      obtain ⟨a, rfl⟩ := hψs t
      rw [hG a, map_zero]
    have hsubs : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel η).1) :=
      ⟨fun a b => (hall a).trans (hall b).symm⟩
    exact AddCommGrpCat.isZero_of_subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel η).1)
end N2
theorem coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.coker_stalk_zero
namespace N3
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  rw [← frontier_compl]
  exact interior_frontier (isClosed_compl_iff.mpr U.isOpen)
end N3
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N3.frontier_interior_empty
namespace N4
theorem mt4y_nat {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G)
    {A B : Opens X} (h : A ≤ B) (x : F.obj (op B)) :
    (G.map (homOfLE h).op).hom ((f.app (op B)).hom x) = (f.app (op A)).hom ((F.map (homOfLE h).op).hom x) := by
  have := congrArg (fun φ => φ.hom x) (f.naturality (homOfLE h).op)
  exact this.symm

theorem mt4y_cechD_cechMap {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p) :
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mt4y_nat f (cechInter_le 𝔘 σ k)]

theorem mt4y_cechMap_zero {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) : cechMap f 𝔘 p 0 = 0 := by
  funext σ
  exact map_zero (f.app (op (cechInter 𝔘 σ))).hom

theorem mt4y_inf_le_cons {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (σ : Fin (n + 1) → ι) :
    cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (n + 2) → ι) := by
  unfold cechInter
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => exact inf_le_right
  | succ i => exact inf_le_left.trans (iInf_le (fun j => 𝔘 (σ j)) i)

theorem mt4y_dep {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (c : CechCochain F 𝔘 p) {σ₁ σ₂ : Fin (p + 1) → ι} (h : σ₁ = σ₂)
    {A : Opens X} (h1 : A ≤ cechInter 𝔘 σ₁) (h2 : A ≤ cechInter 𝔘 σ₂) :
    (F.map (homOfLE h1).op).hom (c σ₁) = (F.map (homOfLE h2).op).hom (c σ₂) := by
  subst h
  rfl

theorem mt4y_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {X1 X2 X3 : Opens X}
    (h2 : X2 ≤ X1) (h3 : X3 ≤ X2) (x : F.obj (op X1)) :
    (F.map (homOfLE h3).op).hom ((F.map (homOfLE h2).op).hom x) = (F.map (homOfLE (h3.trans h2)).op).hom x :=
  (congrArg (fun φ => φ.hom x) (F.map_comp (homOfLE h2).op (homOfLE h3).op)).symm

theorem mt4y_cob {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ)
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (c : CechCochain F 𝔘 (n + 1))
    (hc : cechD F 𝔘 (n + 1) c = 0) :
    cechMap (unitRestrictPush F (𝔘 ω)) 𝔘 (n + 1) c =
      cechD (restrictPush F (𝔘 ω)) 𝔘 n
        (fun σ => (F.map (homOfLE (mt4y_inf_le_cons 𝔘 ω σ)).op).hom (c (Fin.cons ω σ))) := by
  funext τ
  have hWc : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) :=
    mt4y_inf_le_cons 𝔘 ω τ
  have hWj : ∀ j : Fin (n + 2), cechInter 𝔘 τ ⊓ 𝔘 ω ≤
      cechInter 𝔘 (Fin.cons ω (τ ∘ Fin.succAbove j) : Fin (n + 2) → ι) :=
    fun j => (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ j)).trans (mt4y_inf_le_cons 𝔘 ω (τ ∘ Fin.succAbove j))
  have hcτ : ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) k)).op).hom
        (c ((Fin.cons ω τ : Fin (n + 3) → ι) ∘ Fin.succAbove k)) = 0 :=
    congrFun hc (Fin.cons ω τ)
  rw [Fin.sum_univ_succ] at hcτ
  have hR := congrArg (F.map (homOfLE hWc).op).hom hcτ
  simp only [map_add, map_sum, map_zsmul, map_zero] at hR
  have hs0 : (Fin.cons ω τ : Fin (n + 3) → ι) ∘ Fin.succAbove 0 = τ := by
    funext i
    simp
  have hsj : ∀ j : Fin (n + 2), (Fin.cons ω τ : Fin (n + 3) → ι) ∘ Fin.succAbove j.succ =
      Fin.cons ω (τ ∘ Fin.succAbove j) := by
    intro j
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp [Fin.succ_succAbove_succ]
  have T0 : (F.map (homOfLE hWc).op).hom
      ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) 0)).op).hom
        (c ((Fin.cons ω τ : Fin (n + 3) → ι) ∘ Fin.succAbove 0)))
      = (F.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ) :=
    (mt4y_comp F (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) 0) hWc _).trans
      (mt4y_dep F 𝔘 c hs0 _ _)
  have Tj : ∀ j : Fin (n + 2), (F.map (homOfLE hWc).op).hom
      ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) j.succ)).op).hom
        (c ((Fin.cons ω τ : Fin (n + 3) → ι) ∘ Fin.succAbove j.succ)))
      = (F.map (homOfLE (hWj j)).op).hom (c (Fin.cons ω (τ ∘ Fin.succAbove j))) :=
    fun j => (mt4y_comp F (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) j.succ) hWc _).trans
      (mt4y_dep F 𝔘 c (hsj j) _ _)
  have RT : ∀ j : Fin (n + 2), ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 τ j)).op).hom
      ((fun σ => (F.map (homOfLE (mt4y_inf_le_cons 𝔘 ω σ)).op).hom (c (Fin.cons ω σ))) (τ ∘ Fin.succAbove j))
      = (F.map (homOfLE (hWj j)).op).hom (c (Fin.cons ω (τ ∘ Fin.succAbove j))) :=
    fun j => mt4y_comp F (mt4y_inf_le_cons 𝔘 ω (τ ∘ Fin.succAbove j)) (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ j)) _
  have hE : ∀ j : Fin (n + 2), ((-1 : ℤ) ^ ((Fin.succ j : Fin (n + 3)) : ℕ)) •
      (F.map (homOfLE (hWj j)).op).hom (c (Fin.cons ω (τ ∘ Fin.succAbove j)))
      = -(((-1 : ℤ) ^ (j : ℕ)) • (F.map (homOfLE (hWj j)).op).hom (c (Fin.cons ω (τ ∘ Fin.succAbove j)))) := by
    intro j
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  simp only [T0, Tj] at hR
  rw [Finset.sum_congr rfl (fun j _ => hE j), Finset.sum_neg_distrib] at hR
  have hL : cechMap (unitRestrictPush F (𝔘 ω)) 𝔘 (n + 1) c τ =
      (F.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ) := rfl
  have hRS : cechD (restrictPush F (𝔘 ω)) 𝔘 n
      (fun σ => (F.map (homOfLE (mt4y_inf_le_cons 𝔘 ω σ)).op).hom (c (Fin.cons ω σ))) τ =
      ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        (F.map (homOfLE (hWj j)).op).hom (c (Fin.cons ω (τ ∘ Fin.succAbove j))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun y => ((-1 : ℤ) ^ (j : ℕ)) • y) (RT j)
  rw [hL, hRS]
  simp only [Fin.val_zero, pow_zero, one_zsmul] at hR
  exact add_neg_eq_zero.mp hR

theorem unit_comp_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ ω : ι, ∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ n ι 𝔘 κ F hL ω x
  obtain ⟨c, hc, rfl⟩ := hL x
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [mt4y_cechD_cechMap, hc, mt4y_cechMap_zero]
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
  have key : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (h : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0),
      (∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) →
      κ.map (pushRestrict F (𝔘 ω)) c' h = 0 := by
    rintro c' h ⟨b, rfl⟩
    exact κ.map_coboundary _ b h
  exact key _ _ ⟨_, mt4y_cob 𝔘 ω n F.1 c hc⟩
end N4
theorem unit_comp_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X),
    (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ ω : ι, ∀ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N4.unit_comp_zero
namespace N0




















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hNW ι 𝔘 _ κ F hLeray ω
  have hcok : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hNW (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (frontier_interior_empty (𝔘 ω))
      (cokernel (unitPushRestrict F (𝔘 ω))) (fun x hx => coker_stalk_zero F (𝔘 ω) x hx)
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx⟩ := surj_sheaf n F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) hcok
    (hdim (kernel (unitPushRestrict F (𝔘 ω)))) a
  obtain ⟨x', hx'⟩ := surj_sheaf n F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) hcok
    (hdim (kernel (unitPushRestrict F (𝔘 ω)))) b
  rw [← hx, ← hx', unit_comp_zero n 𝔘 κ F hLeray ω x, unit_comp_zero n 𝔘 κ F hLeray ω x']
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
