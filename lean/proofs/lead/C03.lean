import Mathlib

/-! No-outline target, lead-agent comparison, run C03, without a lead (v7.4.1: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof.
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
theorem frontier_open_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨hcl, _⟩ := interior_subset hx
  obtain ⟨y, hyV, hyU⟩ := (mem_closure_iff.1 hcl) _ isOpen_interior hx
  obtain ⟨_, hnint⟩ := interior_subset hyV
  rw [U.isOpen.interior_eq] at hnint
  exact hnint hyU
end N1
theorem frontier_open_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (frontier (U : Set X)) = ∅
  := @N1.frontier_open_interior_empty
namespace N5
noncomputable def factor_kernel_isLimit {C : Type*} [Category C] [Abelian C] {F G : C} (η : F ⟶ G)
    (hk : kernel.ι η ≫ Abelian.factorThruImage η = 0) :
    IsLimit (KernelFork.ofι (kernel.ι η) hk) := by
  refine Fork.IsLimit.mk _ (fun s => kernel.lift η (Fork.ι s) ?_) (fun s => ?_) (fun s m hm => ?_)
  · have h1 : Fork.ι s ≫ Abelian.factorThruImage η = 0 := by simp
    have h2 : Fork.ι s ≫ Abelian.factorThruImage η ≫ Abelian.image.ι η = 0 := by
      rw [← Category.assoc, h1, zero_comp]
    simpa [Abelian.image.fac] using h2
  · simp
  · exact (cancel_mono (kernel.ι η)).1 (by rw [kernel.lift_ι]; exact hm)

theorem factor_exact {C : Type*} [Category C] [Abelian C] {F G : C} (η : F ⟶ G)
    (hk : kernel.ι η ≫ Abelian.factorThruImage η = 0) :
    (ShortComplex.mk (kernel.ι η) (Abelian.factorThruImage η) hk).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (factor_kernel_isLimit η hk)

theorem abelian_factor_aux {C : Type*} [Category C] [Abelian C] {F G : C} (η : F ⟶ G) :
    ∃ (K I Q : C) (k : K ⟶ F) (p : F ⟶ I) (hk : k ≫ p = 0) (q : I ⟶ G) (r : G ⟶ Q) (hq : q ≫ r = 0),
      (ShortComplex.mk k p hk).ShortExact ∧ (ShortComplex.mk q r hq).ShortExact ∧ p ≫ q = η := by
  have hk : kernel.ι η ≫ Abelian.factorThruImage η = 0 := by
    rw [← cancel_mono (Abelian.image.ι η), Category.assoc, Abelian.image.fac, kernel.condition, zero_comp]
  have hq : Abelian.image.ι η ≫ cokernel.π η = 0 := kernel.condition (cokernel.π η)
  refine ⟨kernel η, Abelian.image η, cokernel η, kernel.ι η, Abelian.factorThruImage η, hk,
    Abelian.image.ι η, cokernel.π η, hq, ?_, ?_, Abelian.image.fac η⟩
  · exact ShortComplex.ShortExact.mk' (factor_exact η hk) inferInstance inferInstance
  · exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π η)) inferInstance inferInstance

theorem sheaf_factor_abelian : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), ∃ (K I Q : TopCat.Sheaf AddCommGrpCat.{u} X) (k : K ⟶ F) (p : F ⟶ I) (hk : k ≫ p = 0) (q : I ⟶ G) (r : G ⟶ Q) (hq : q ≫ r = 0), (ShortComplex.mk k p hk).ShortExact ∧ (ShortComplex.mk q r hq).ShortExact ∧ p ≫ q = η := by
  intro X F G η
  exact abelian_factor_aux η
end N5
theorem sheaf_factor_abelian : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G),
    ∃ (K I Q : TopCat.Sheaf AddCommGrpCat.{u} X) (k : K ⟶ F) (p : F ⟶ I) (hk : k ≫ p = 0)
      (q : I ⟶ G) (r : G ⟶ Q) (hq : q ≫ r = 0),
      (ShortComplex.mk k p hk).ShortExact ∧ (ShortComplex.mk q r hq).ShortExact ∧ p ≫ q = η
  := @N5.sheaf_factor_abelian
namespace N6
theorem stalk_surjective_of_shortExact : ∀ {X : TopCat.{u}} (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)),
    S.ShortExact → ∀ x : X,
      Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map S.g.hom).hom := by
  intro X S hS x
  have hls : CategoryTheory.Sheaf.IsLocallySurjective S.g :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} S.g).2 hS.epi_g
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks S.g.hom).1 hls x
end N6
theorem stalk_surjective_of_shortExact : ∀ {X : TopCat.{u}} (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)),
    S.ShortExact → ∀ x : X,
      Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map S.g.hom).hom
  := @N6.stalk_surjective_of_shortExact
namespace N7
theorem unit_stalk_bijective : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∈ U → Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom).hom := by
  intro X F U x hx
  constructor
  · intro a b hab
    obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 a
    obtain ⟨V', hV', t', rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 b
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply] at hab
    obtain ⟨W, hW, iU, iV, h⟩ := TopCat.Presheaf.germ_eq (pushRestrict F U).1 x _ _ _ _ hab
    have key : ∀ (W' : Opens X) (hW' : x ∈ W') (i : W' ⟶ V) (i' : W' ⟶ V'),
        ConcreteCategory.hom (F.1.map i.op) t = ConcreteCategory.hom (F.1.map i'.op) t' →
          ConcreteCategory.hom (TopCat.Presheaf.germ F.1 V x hV) t =
            ConcreteCategory.hom (TopCat.Presheaf.germ F.1 V' x hV') t' := by
      intro W' hW' i i' e
      rw [← TopCat.Presheaf.germ_res_apply F.1 i x hW' t, ← TopCat.Presheaf.germ_res_apply F.1 i' x hW' t', e]
    have comp_app : ∀ (A B C : Opens X) (f : A ⟶ B) (g : B ⟶ C) (s : F.1.obj (op C)),
        ConcreteCategory.hom (F.1.map f.op) (ConcreteCategory.hom (F.1.map g.op) s) =
          ConcreteCategory.hom (F.1.map (f ≫ g).op) s := by
      intro A B C f g s
      rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
      rfl
    have h2 : ConcreteCategory.hom (F.1.map (homOfLE (inf_le_inf_right U (leOfHom iU))).op)
        (ConcreteCategory.hom (F.1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) t) =
        ConcreteCategory.hom (F.1.map (homOfLE (inf_le_inf_right U (leOfHom iV))).op)
        (ConcreteCategory.hom (F.1.map (homOfLE (inf_le_left : V' ⊓ U ≤ V')).op) t') := h
    rw [comp_app, comp_app] at h2
    have hWU : x ∈ W ⊓ U := by simp [hW, hx]
    exact key (W ⊓ U) hWU _ _ h2
  · intro y
    obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 y
    have hVU : x ∈ V ⊓ U := by simp [hV, hx]
    refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hVU) s, ?_⟩
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE inf_le_left) x _ s]
    rfl
end N7
theorem unit_stalk_bijective : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∈ U → Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom).hom
  := @N7.unit_stalk_bijective
namespace N8
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  let W : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxW : x ∈ W := hx
  have hWU : W ⊓ U = ⊥ := by
    apply SetLike.coe_injective
    simp only [Opens.coe_inf, Opens.coe_bot]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hyW hyU
    exact hyW (subset_closure hyU)
  have hsub : ∀ V' : Opens X, V' ≤ W → Subsingleton ((pushRestrict F U).1.obj (op V')) := by
    intro V' hV'
    have h2 : V' ⊓ U = ⊥ := le_antisymm ((inf_le_inf_right U hV').trans hWU.le) bot_le
    have hT : IsTerminal (F.1.obj (op (⊥ : Opens X))) := TopCat.Sheaf.isTerminalOfEmpty F
    show Subsingleton (F.1.obj (op (V' ⊓ U)))
    rw [h2]
    exact AddCommGrpCat.subsingleton_of_isZero hT.isZero
  have hzero : ∀ a : (TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u}), a = 0 := by
    intro a
    obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
    have hWV : x ∈ W ⊓ V := ⟨hxW, hV⟩
    have key := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_right : W ⊓ V ≤ V)) x hWV s
    haveI := hsub (W ⊓ V) inf_le_left
    rw [← key]
    have h0 := Subsingleton.elim ((pushRestrict F U).1.map (homOfLE (inf_le_right : W ⊓ V ≤ V)).op s) 0
    rw [h0]
    simp
  haveI : Subsingleton (TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u}) := ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N8
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N8.pushRestrict_stalk_zero
namespace N2



















theorem unit_factor : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∃ (K I Q : TopCat.Sheaf AddCommGrpCat.{u} X) (k : K ⟶ F) (p : F ⟶ I) (hk : k ≫ p = 0) (q : I ⟶ pushRestrict F U) (r : pushRestrict F U ⟶ Q) (hq : q ≫ r = 0), (ShortComplex.mk k p hk).ShortExact ∧ (ShortComplex.mk q r hq).ShortExact ∧ p ≫ q = unitPushRestrict F U ∧ ∀ x : X, x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk Q.1 x) := by
  intro X F U
  obtain ⟨K, I, Q, k, p, hk, q, r, hq, hS1, hS2, hpq⟩ := sheaf_factor_abelian (unitPushRestrict F U)
  refine ⟨K, I, Q, k, p, hk, q, r, hq, hS1, hS2, hpq, ?_⟩
  intro x hx
  have hpq' : p.hom ≫ q.hom = (unitPushRestrict F U).hom := by
    rw [← hpq]
    rfl
  have hsurj : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map r.hom).hom :=
    stalk_surjective_of_shortExact (ShortComplex.mk q r hq) hS2 x
  have hqr : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map q.hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map r.hom = 0 := by
    rw [← Functor.map_comp]
    have h0 : q.hom ≫ r.hom = 0 := by
      show (q ≫ r).hom = 0
      simp [hq]
    rw [h0]
    exact Functor.map_zero _ _ _
  have hall : ∀ a : ↑(TopCat.Presheaf.stalk Q.1 x), a = 0 := by
    by_cases hU : x ∈ (U : Set X)
    · have hbij := unit_stalk_bijective F U x hU
      rw [← hpq', Functor.map_comp] at hbij
      have hqs : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map q.hom).hom := by
        intro y
        obtain ⟨a, ha⟩ := hbij.2 y
        exact ⟨((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p.hom).hom a, ha⟩
      intro a
      obtain ⟨z, rfl⟩ := hsurj a
      obtain ⟨w, rfl⟩ := hqs z
      rw [← AddCommGrpCat.comp_apply, hqr]
      rfl
    · have hcl : x ∉ closure (U : Set X) := by
        intro h
        apply hx
        rw [frontier, Set.mem_sdiff, U.isOpen.interior_eq]
        exact ⟨h, hU⟩
      have hG := pushRestrict_stalk_zero F U x hcl
      have hsubG : Subsingleton ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x) :=
        AddCommGrpCat.subsingleton_of_isZero hG
      intro a
      obtain ⟨z, rfl⟩ := hsurj a
      rw [@Subsingleton.elim _ hsubG z 0]
      exact map_zero _
  have hsub : Subsingleton ↑(TopCat.Presheaf.stalk Q.1 x) :=
    ⟨fun a b => by rw [hall a, hall b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton (TopCat.Presheaf.stalk Q.1 x)
end N2
theorem unit_factor : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∃ (K I Q : TopCat.Sheaf AddCommGrpCat.{u} X) (k : K ⟶ F) (p : F ⟶ I) (hk : k ≫ p = 0)
      (q : I ⟶ pushRestrict F U) (r : pushRestrict F U ⟶ Q) (hq : q ≫ r = 0),
      (ShortComplex.mk k p hk).ShortExact ∧ (ShortComplex.mk q r hq).ShortExact ∧
      p ≫ q = unitPushRestrict F U ∧
      ∀ x : X, x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk Q.1 x)
  := @N2.unit_factor
namespace N3
theorem cechD_aux_naturality {X : TopCat.{u}} {A B : TopCat.Presheaf AddCommGrpCat.{u} X} (f : A ⟶ B) {U V : (Opens X)ᵒᵖ} (g : U ⟶ V) (x : A.obj U) :
    (f.app V).hom ((A.map g).hom x) = (B.map g).hom ((f.app U).hom x) :=
  congrArg (fun φ : A.obj U ⟶ B.obj V => φ.hom x) (f.naturality g)

theorem cechD_cechMap : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 (p + 1)), cechD G 𝔘 (p + 1) (cechMap f 𝔘 (p + 1) c) = cechMap f 𝔘 (p + 2) (cechD F 𝔘 (p + 1) c) := by
  intro X ι F G f 𝔘 p c
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cechD_aux_naturality]
end N3
theorem cechD_cechMap : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 (p + 1)),
    cechD G 𝔘 (p + 1) (cechMap f 𝔘 (p + 1) c) = cechMap f 𝔘 (p + 2) (cechD F 𝔘 (p + 1) c)
  := @N3.cechD_cechMap
namespace N4
theorem cone_cobound : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι n F 𝔘 ω c hc
  have hle : ∀ {m : ℕ} (ρ : Fin (m + 1) → ι), cechInter 𝔘 ρ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω ρ) := by
    intro m ρ
    unfold cechInter
    refine le_iInf fun k => ?_
    cases k using Fin.cases with
    | zero => exact inf_le_right
    | succ j => exact inf_le_left.trans (iInf_le (fun i => 𝔘 (ρ i)) j)
  have hcomp : ∀ {A B C : Opens X} (f : A ⟶ B) (g : B ⟶ C) (x : F.1.obj (op C)),
      (F.1.map f.op).hom ((F.1.map g.op).hom x) = (F.1.map (f ≫ g).op).hom x := by
    intro A B C f g x
    rw [op_comp, Functor.map_comp]
    rfl
  have hT : ∀ {A : Opens X} {ψ ψ' : Fin (n + 1 + 1) → ι} (h : ψ = ψ') (f : A ⟶ cechInter 𝔘 ψ)
      (f' : A ⟶ cechInter 𝔘 ψ'), (F.1.map f.op).hom (c ψ) = (F.1.map f'.op).hom (c ψ') := by
    intro A ψ ψ' h f f'
    subst h
    rw [Subsingleton.elim f f']
  have hT2 : ∀ {A B : Opens X} {ψ ψ' : Fin (n + 1 + 1) → ι} (h : ψ = ψ') (f : A ⟶ cechInter 𝔘 ψ)
      (f2 : A ⟶ B) (g2 : B ⟶ cechInter 𝔘 ψ'),
      (F.1.map f.op).hom (c ψ) = (F.1.map f2.op).hom ((F.1.map g2.op).hom (c ψ')) := by
    intro A B ψ ψ' h f f2 g2
    subst h
    rw [hcomp]
    exact congrArg (fun φ => (F.1.map φ.op).hom (c ψ)) (Subsingleton.elim f (f2 ≫ g2))
  have hshift : ∀ (τ : Fin (n + 1 + 1) → ι) (j : Fin (n + 1 + 1)),
      (Fin.cons ω τ ∘ j.succ.succAbove) = Fin.cons ω (τ ∘ j.succAbove) := by
    intro τ j
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp
  have hzero : ∀ τ : Fin (n + 1 + 1) → ι, (Fin.cons ω τ ∘ (0 : Fin (n + 1 + 1 + 1)).succAbove) = τ := by
    intro τ
    funext i
    simp
  refine ⟨fun ρ => (F.1.map (homOfLE (hle ρ)).op).hom (c (Fin.cons ω ρ)), ?_⟩
  funext τ
  have hσ : cechD F.1 𝔘 (n + 1) c (Fin.cons ω τ) = 0 := congrFun hc (Fin.cons ω τ)
  have h1 := congrArg (fun x => (F.1.map (homOfLE (hle τ)).op).hom x) hσ
  simp only [cechD] at h1
  rw [Fin.sum_univ_succ] at h1
  simp only [map_add, map_sum, map_zsmul, map_zero, hcomp] at h1
  simp only [cechMap, cechD, unitPushRestrict, unitRestrictPush, pushRestrict, restrictPush, hcomp]
  rw [hT (hzero τ) _ (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ))] at h1
  simp only [Fin.val_zero, pow_zero, one_smul] at h1
  refine (eq_neg_of_add_eq_zero_left h1).trans ?_
  simp only [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, neg_neg]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  exact hT2 (hshift τ x) _ _ _
end N4
theorem cone_cobound : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0),
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N4.cone_cobound
namespace N0























theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hH2 hH1 ι 𝔘 _ κ F hLeray ω
  obtain ⟨K, I, Q, k, p, hk, q, r, hq, hS1, hS2, hpq, hstalk⟩ := unit_factor F (𝔘 ω)
  have hQ : Subsingleton (Sheaf.H Q (n + 1)) :=
    hH1 (frontier (𝔘 ω : Set X)) isClosed_frontier (frontier_open_interior_empty (𝔘 ω)) Q hstalk
  have hK : Subsingleton (Sheaf.H K (n + 2)) := hH2 K
  have hzero : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    have hr : x.comp (Abelian.Ext.mk₀ r) (add_zero (n + 1)) = 0 := Subsingleton.elim _ _
    obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 x hr
    have h3 : x₁.comp hS1.extClass (rfl : n + 1 + 1 = n + 2) = 0 := Subsingleton.elim _ _
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 x₁ (rfl : n + 1 + 1 = n + 2) h3
    have hx_eq : x = x₂.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) := by
      rw [← hx₁, ← hx₂, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, hpq]
    obtain ⟨c, hc, hcx⟩ := hLeray x₂
    obtain ⟨b, hb⟩ := cone_cobound n F 𝔘 ω c hc
    have hcomm : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [cechD_cechMap, hc]
      funext σ
      exact map_zero _
    have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hcomm
    have key : ∀ (y : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
        (hy : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) y = 0),
        y = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) y hy = 0 := by
      intro y hy e
      subst e
      exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b hy
    rw [hx_eq, ← hcx, ← hnat]
    exact key _ hcomm hb
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
