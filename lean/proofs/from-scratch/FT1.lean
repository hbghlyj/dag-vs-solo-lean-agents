import Mathlib

/-! Framing experiment, wave 1, team run FT1: assembled final proof of the full goal from scratch (no pilot lemmas).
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

namespace N4
theorem eta_ker_exact : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B)
    (w : kernel.ι f ≫ Abelian.factorThruImage f = 0),
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) w).Exact := by
  intro X A B f w
  apply ShortComplex.exact_of_f_is_kernel
  let e1 : kernel (Abelian.factorThruImage f) ≅ kernel f :=
    (kernelCompMono (Abelian.factorThruImage f) (Abelian.image.ι f)).symm ≪≫
      kernelIsoOfEq (Abelian.image.fac f)
  have he : e1.hom ≫ kernel.ι f = kernel.ι (Abelian.factorThruImage f) := by
    simp [e1]
  exact IsLimit.ofIsoLimit (kernelIsKernel (Abelian.factorThruImage f)) (Fork.ext e1 he)
end N4
theorem eta_ker_exact : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B)
    (w : kernel.ι f ≫ Abelian.factorThruImage f = 0),
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) w).Exact
  := @N4.eta_ker_exact
namespace N5
theorem eta_stalk_push_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (G : TopCat.Sheaf AddCommGrpCat.{u} X) (x : X), G = pushRestrict F U → x ∈ interior (U : Set X)ᶜ → Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) G.1 x) := by
  intro X F U G x hG hx
  subst hG
  let W : Opens X := ⟨interior (U : Set X)ᶜ, isOpen_interior⟩
  have hWU : W ⊓ U = ⊥ := by
    refine le_bot_iff.mp ?_
    rintro y ⟨hW1, hU1⟩
    exact (interior_subset hW1 hU1).elim
  have hsub : ∀ V0 : Opens X, V0 ⊓ U = ⊥ →
      Subsingleton ((pushRestrict F U).1.obj (op V0)) := fun V0 h =>
    AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEqEmpty F h).isZero
  have key : ∀ (V : Opens X) (hV : x ∈ V) (s : (pushRestrict F U).1.obj (op V)),
      ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hV) s = 0 := by
    intro V hV s
    have hxV0 : x ∈ V ⊓ W := ⟨hV, hx⟩
    have h1 : (V ⊓ W) ⊓ U = ⊥ :=
      le_antisymm (le_trans (inf_le_inf_right U inf_le_right) hWU.le) bot_le
    haveI := hsub (V ⊓ W) h1
    have hres := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1
      (homOfLE (inf_le_left : V ⊓ W ≤ V)) x hxV0 s
    have hz : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) s = 0 :=
      Subsingleton.elim _ _
    rw [← hres, hz, map_zero]
  refine ⟨fun a b => ?_⟩
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
  obtain ⟨V', hV', t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 b
  rw [key V hV s, key V' hV' t]
end N5
theorem eta_stalk_push_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (G : TopCat.Sheaf AddCommGrpCat.{u} X) (x : X), G = pushRestrict F U →
    x ∈ interior (U : Set X)ᶜ → Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) G.1 x)
  := @N5.eta_stalk_push_zero
namespace N6
theorem eta_stalk_surj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∈ (U : Set X) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1)) := by
  intro X F U x hx t
  obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hxW : x ∈ V ⊓ U := ⟨hxV, hx⟩
  let s' : F.1.obj (op (V ⊓ U)) := s
  refine ⟨(ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW)) s', ?_⟩
  have h2 : (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1))
      ((ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW)) s') =
      (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hxW))
      ((ConcreteCategory.hom ((unitPushRestrict F U).1.app (op (V ⊓ U)))) s') :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hxW (unitPushRestrict F U).1) s'
  rw [← hs]
  refine h2.trans ?_
  exact TopCat.Presheaf.germ_res_apply (pushRestrict F U).1
    (homOfLE (inf_le_left : V ⊓ U ≤ V) : V ⊓ U ⟶ V) x hxW s
end N6
theorem eta_stalk_surj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∈ (U : Set X) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1))
  := @N6.eta_stalk_surj
namespace N7
theorem eta_stalk_cokernel_zero : ∀ {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (i : A ⟶ B) (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map i.1)) → IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel i).1 x) := by
  intro X A B i x hi
  have hloc : CategoryTheory.Sheaf.IsLocallySurjective (CategoryTheory.Limits.cokernel.π i) := by
    rw [CategoryTheory.Sheaf.isLocallySurjective_iff_epi']
    infer_instance
  have hπ : Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (CategoryTheory.Limits.cokernel.π i).1)) := by
    intro q
    obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (cokernel i).1 q
    have hmem := (hloc : CategoryTheory.Presheaf.IsLocallySurjective _ (CategoryTheory.Limits.cokernel.π i).1).imageSieve_mem s
    obtain ⟨W, j, hS, hxW⟩ := hmem x hV
    rw [CategoryTheory.Presheaf.imageSieve_apply] at hS
    obtain ⟨t, ht⟩ := hS
    refine ⟨TopCat.Presheaf.germ B.1 W x hxW t, ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, ht, TopCat.Presheaf.germ_res_apply]
  have hzero : ∀ q : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel i).1 x, q = 0 := by
    intro q
    obtain ⟨b, rfl⟩ := hπ q
    obtain ⟨a, rfl⟩ := hi b
    obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq A.1 a
    have hz : ConcreteCategory.hom ((CategoryTheory.Limits.cokernel.π i).1.app (op V))
        (ConcreteCategory.hom (i.1.app (op V)) s) = 0 := by
      have h0 : (i ≫ CategoryTheory.Limits.cokernel.π i) = 0 :=
        CategoryTheory.Limits.cokernel.condition i
      have h1 : ConcreteCategory.hom ((i ≫ CategoryTheory.Limits.cokernel.π i).1.app (op V)) s
          = ConcreteCategory.hom ((CategoryTheory.Limits.cokernel.π i).1.app (op V))
              (ConcreteCategory.hom (i.1.app (op V)) s) := rfl
      rw [← h1, h0]
      simp
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply, hz, map_zero]
  exact AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N7
theorem eta_stalk_cokernel_zero : ∀ {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (i : A ⟶ B) (x : X),
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map i.1)) →
    IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel i).1 x)
  := @N7.eta_stalk_cokernel_zero
namespace N8
theorem eta_mem_or_interior : ∀ {X : TopCat.{u}} (U : Opens X) (x : X),
    x ∉ frontier (U : Set X) → x ∈ (U : Set X) ∨ x ∈ interior (U : Set X)ᶜ := by
  intro X U x hx
  by_cases h : x ∈ closure (U : Set X)
  · left
    apply interior_subset
    apply not_not.mp
    intro hi
    exact hx ⟨h, hi⟩
  · right
    rw [interior_compl]
    exact h
end N8
theorem eta_mem_or_interior : ∀ {X : TopCat.{u}} (U : Opens X) (x : X), x ∉ frontier (U : Set X) →
    x ∈ (U : Set X) ∨ x ∈ interior (U : Set X)ᶜ
  := @N8.eta_mem_or_interior
namespace N1























theorem eta_factor : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∃ (K I Q : TopCat.Sheaf AddCommGrpCat.{u} X) (k : K ⟶ F) (p : F ⟶ I) (i : I ⟶ pushRestrict F U) (q : pushRestrict F U ⟶ Q) (w1 : k ≫ p = 0) (w2 : i ≫ q = 0), unitPushRestrict F U = p ≫ i ∧ (ShortComplex.mk k p w1).ShortExact ∧ (ShortComplex.mk i q w2).ShortExact ∧ ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk Q.1 x) := by
  intro X F U
  have hw1 : kernel.ι (unitPushRestrict F U) ≫ Abelian.factorThruImage (unitPushRestrict F U) = 0 := by
    rw [← cancel_mono (Abelian.image.ι (unitPushRestrict F U)), Category.assoc, Abelian.image.fac,
      kernel.condition, zero_comp]
  have hw2 : Abelian.image.ι (unitPushRestrict F U) ≫ cokernel.π (Abelian.image.ι (unitPushRestrict F U)) = 0 :=
    cokernel.condition _
  refine ⟨kernel (unitPushRestrict F U), Abelian.image (unitPushRestrict F U),
    cokernel (Abelian.image.ι (unitPushRestrict F U)), kernel.ι (unitPushRestrict F U),
    Abelian.factorThruImage (unitPushRestrict F U), Abelian.image.ι (unitPushRestrict F U),
    cokernel.π (Abelian.image.ι (unitPushRestrict F U)), hw1, hw2, ?_, ?_, ?_, ?_⟩
  · exact (Abelian.image.fac _).symm
  · exact ShortComplex.ShortExact.mk' (eta_ker_exact _ hw1) inferInstance inferInstance
  · exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  · intro x hx
    refine eta_stalk_cokernel_zero _ _ (Abelian.image.ι (unitPushRestrict F U)) x ?_
    rcases eta_mem_or_interior U x hx with h | h
    · have e : (unitPushRestrict F U).1 =
          (Abelian.factorThruImage (unitPushRestrict F U)).1 ≫ (Abelian.image.ι (unitPushRestrict F U)).1 := by
        conv_lhs => rw [← Abelian.image.fac (unitPushRestrict F U)]
        rfl
      have h1 := eta_stalk_surj F U x h
      rw [e, Functor.map_comp] at h1
      exact Function.Surjective.of_comp h1
    · have hs := eta_stalk_push_zero F U (pushRestrict F U) x rfl h
      exact fun y => ⟨0, hs.elim _ _⟩
end N1
theorem eta_factor : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∃ (K I Q : TopCat.Sheaf AddCommGrpCat.{u} X) (k : K ⟶ F) (p : F ⟶ I) (i : I ⟶ pushRestrict F U)
      (q : pushRestrict F U ⟶ Q) (w1 : k ≫ p = 0) (w2 : i ≫ q = 0),
      unitPushRestrict F U = p ≫ i ∧ (ShortComplex.mk k p w1).ShortExact ∧
      (ShortComplex.mk i q w2).ShortExact ∧
      ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk Q.1 x)
  := @N1.eta_factor
namespace N3
theorem cechInter_cons_le' {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {p : ℕ}
    (σ : Fin (p + 1) → ι) :
    cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (p + 2) → ι) := by
  show _ ≤ ⨅ k, 𝔘 ((Fin.cons ω σ : Fin (p + 2) → ι) k)
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => simpa using (inf_le_right : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ 𝔘 ω)
  | succ j =>
    simpa using (le_trans (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)
      (iInf_le (fun i => 𝔘 (σ i)) j))

theorem res_comp' {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) =
      (F.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op := rfl
  rw [← e, F.map_comp]
  rfl

theorem term_congr' {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    {p : ℕ} (𝔘 : ι → Opens X) (c : CechCochain F 𝔘 p) {σ₁ σ₂ : Fin (p + 1) → ι} (h : σ₁ = σ₂)
    {V : Opens X} (h1 : V ≤ cechInter 𝔘 σ₁) (h2 : V ≤ cechInter 𝔘 σ₂) :
    (F.map (homOfLE h1).op).hom (c σ₁) = (F.map (homOfLE h2).op).hom (c σ₂) := by
  subst h
  rfl

theorem cons_succAbove_eq {ι : Type v} {p : ℕ} (ω : ι) (τ : Fin (p + 2) → ι) (j : Fin (p + 2)) :
    (Fin.cons ω τ : Fin (p + 3) → ι) ∘ (Fin.succ j).succAbove = Fin.cons ω (τ ∘ j.succAbove) := by
  funext i
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp [Fin.succ_succAbove_succ]

theorem cons_zero_succAbove_eq {ι : Type v} {p : ℕ} (ω : ι) (τ : Fin (p + 2) → ι) :
    (Fin.cons ω τ : Fin (p + 3) → ι) ∘ (0 : Fin (p + 3)).succAbove = τ := by
  funext i
  simp

theorem cech_id_aux {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (n : ℕ) (𝔘 : ι → Opens X) (ω : ι) (c : CechCochain F 𝔘 (n + 1))
    (hc : cechD F 𝔘 (n + 1) c = 0) (τ : Fin (n + 2) → ι) :
    ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
        (F.map (homOfLE (le_trans (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))
          (cechInter_cons_le' 𝔘 ω (τ ∘ k.succAbove)))).op).hom
          (c (Fin.cons ω (τ ∘ k.succAbove) : Fin (n + 2) → ι)) =
      (F.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ) := by
  have hV : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) :=
    cechInter_cons_le' 𝔘 ω τ
  have h0 : cechD F 𝔘 (n + 1) c (Fin.cons ω τ : Fin (n + 3) → ι) = 0 := by
    rw [hc]; rfl
  unfold cechD at h0
  have h1 := congrArg (F.map (homOfLE hV).op).hom h0
  simp only [map_sum, map_zsmul, map_zero] at h1
  rw [Fin.sum_univ_succ] at h1
  have F0 : (F.map (homOfLE hV).op).hom
      ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) 0)).op).hom
        (c ((Fin.cons ω τ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove))) =
      (F.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ) := by
    rw [res_comp']
    exact term_congr' F 𝔘 c (cons_zero_succAbove_eq ω τ) _ _
  have F1 : ∀ k : Fin (n + 2),
      (F.map (homOfLE hV).op).hom
        ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) k.succ)).op).hom
          (c ((Fin.cons ω τ : Fin (n + 3) → ι) ∘ k.succ.succAbove))) =
      (F.map (homOfLE (le_trans (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))
          (cechInter_cons_le' 𝔘 ω (τ ∘ k.succAbove)))).op).hom
          (c (Fin.cons ω (τ ∘ k.succAbove) : Fin (n + 2) → ι)) := by
    intro k
    rw [res_comp']
    exact term_congr' F 𝔘 c (cons_succAbove_eq ω τ k) _ _
  simp only [F1] at h1
  rw [F0] at h1
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul,
    Finset.sum_neg_distrib] at h1
  rw [← sub_eq_add_neg, sub_eq_zero] at h1
  exact h1.symm

theorem cechD_cechMap {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (φ : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p) (σ : Fin (p + 2) → ι) :
    cechD G 𝔘 p (cechMap φ 𝔘 p c) σ = (φ.app (op (cechInter 𝔘 σ))).hom (cechD F 𝔘 p c σ) := by
  have hnat : ∀ {A B : Opens X} (h : A ≤ B) (x : F.obj (op B)),
      (φ.app (op A)).hom ((F.map (homOfLE h).op).hom x) =
        (G.map (homOfLE h).op).hom ((φ.app (op B)).hom x) := by
    intro A B h x
    exact ConcreteCategory.congr_hom (φ.naturality (homOfLE h).op) x
  unfold cechD cechMap
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, hnat]

theorem cech_eta_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c ∧
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) = 0 := by
  intro X ι n 𝔘 F ω c hc
  obtain ⟨b, hb⟩ : ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, ∀ σ : Fin (n + 1) → ι,
      b σ = (F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω σ)).op).hom
        (c (Fin.cons ω σ : Fin (n + 2) → ι)) :=
    ⟨fun σ => (F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω σ)).op).hom
        (c (Fin.cons ω σ : Fin (n + 2) → ι)), fun σ => rfl⟩
  have hb_eq : cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b =
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
    funext τ
    unfold cechD
    simp only [hb]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (cech_id_aux F.1 n 𝔘 ω c hc τ)
    congr 1
    exact res_comp' F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))
      (cechInter_cons_le' 𝔘 ω (τ ∘ k.succAbove)) _
  refine ⟨b, hb_eq, ?_⟩
  rw [hb_eq]
  funext σ
  rw [cechD_cechMap, hc]
  exact map_zero _
end N3
theorem cech_eta_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
      ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
        cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c ∧
        cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) = 0
  := @N3.cech_eta_homotopy
namespace N2










theorem eta_comp_const : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v}
    (n : ℕ) (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (hLeray : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι)
    (x x' : Sheaf.H F (n + 1)),
    Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) =
      Abelian.Ext.comp x' (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) := by
  intro X _ ι n 𝔘 κ F hLeray ω x x'
  have hz : ∀ y : Sheaf.H F (n + 1),
      Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro y
    obtain ⟨c, hc, rfl⟩ := hLeray y
    obtain ⟨b, hb1, hb2⟩ := cech_eta_homotopy n 𝔘 F ω c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [← hb1]; exact hb2
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    generalize hzdef : cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = z at hc' ⊢
    rw [hzdef] at hb1
    subst hb1
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b hb2
  rw [hz x, hz x']
end N2
theorem eta_comp_const : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v}
    (n : ℕ) (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (hLeray : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι)
    (x x' : Sheaf.H F (n + 1)),
    Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) =
      Abelian.Ext.comp x' (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1))
  := @N2.eta_comp_const
namespace N0
/-- The interior of the frontier of an open set is empty. -/
theorem frontier_interior_open {Y : Type*} [TopologicalSpace Y] (U : Set Y) (hU : IsOpen U) :
    interior (frontier U) = ∅ := by
  apply Set.eq_empty_of_subset_empty
  intro x hx
  have hsub : frontier U ⊆ Uᶜ := by
    intro y hy hyU
    exact hy.2 (by rw [hU.interior_eq]; exact hyU)
  have h1 : x ∈ interior Uᶜ := interior_mono hsub hx
  have h2 : x ∈ closure U := (interior_subset hx).1
  rw [interior_compl] at h1
  exact h1 h2

/-- Surjectivity of `Ext(Z, A) → Ext(Z, B)` for `A → B` factoring as an epi onto the image followed by a mono,
when `Ext^{m+1}(Z, kernel)` and `Ext^m(Z, cokernel)` vanish. -/
theorem ext_surj_ses {C : Type*} [Category C] [Abelian C] [HasExt C] {Z K A I B Q : C}
    (k : K ⟶ A) (p : A ⟶ I) (i : I ⟶ B) (q : B ⟶ Q) (w1 : k ≫ p = 0) (w2 : i ≫ q = 0)
    (hS1 : (ShortComplex.mk k p w1).ShortExact) (hS2 : (ShortComplex.mk i q w2).ShortExact)
    {m : ℕ} (h1 : Subsingleton (Abelian.Ext Z K (m + 1))) (h2 : Subsingleton (Abelian.Ext Z Q m))
    (y : Abelian.Ext Z B m) :
    ∃ x : Abelian.Ext Z A m, Abelian.Ext.comp x (Abelian.Ext.mk₀ (p ≫ i)) (add_zero m) = y := by
  obtain ⟨xI, hxI⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS2 y
    (Subsingleton.elim (α := Abelian.Ext Z Q m) _ _)
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS1 xI rfl
    (Subsingleton.elim (α := Abelian.Ext Z K (m + 1)) _ _)
  have hxI' : Abelian.Ext.comp xI (Abelian.Ext.mk₀ i) (add_zero m) = y := hxI
  have hx' : Abelian.Ext.comp x (Abelian.Ext.mk₀ p) (add_zero m) = xI := hx
  exact ⟨x, by rw [← hxI', ← hx', Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]⟩


















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hnd ι 𝔘 hcov κ F hLeray ω
  obtain ⟨K, I, Q, k, p, i, q, w1, w2, hfac, hS1, hS2, hstalk⟩ := eta_factor F (𝔘 ω)
  have hint : interior (frontier ((𝔘 ω : Opens X) : Set X)) = ∅ :=
    frontier_interior_open _ (𝔘 ω).isOpen
  have hQ : Subsingleton (Sheaf.H Q (n + 1)) :=
    hnd (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier hint Q hstalk
  have hK : Subsingleton (Sheaf.H K (n + 1 + 1)) := hdim K
  have hsurj : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), ∃ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = y := by
    intro y
    rw [hfac]
    exact ext_surj_ses k p i q w1 w2 hS1 hS2 hK hQ y
  refine ⟨fun y1 y2 => ?_⟩
  obtain ⟨x1, hx1⟩ := hsurj y1
  obtain ⟨x2, hx2⟩ := hsurj y2
  rw [← hx1, ← hx2]
  exact eta_comp_const n 𝔘 κ F hLeray ω x1 x2
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
