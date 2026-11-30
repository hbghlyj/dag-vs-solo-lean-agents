import Mathlib

/-! No-outline target, checked-doubts comparison, run B04, control (v7.4.2: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem interior_frontier_open_B04 : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  constructor
  · intro hx
    have hW : IsOpen (interior (frontier (U : Set X))) := isOpen_interior
    have hxc : x ∈ closure (U : Set X) := by
      have h1 : x ∈ frontier (U : Set X) := interior_subset hx
      exact frontier_subset_closure h1
    obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.1 hxc _ hW hx
    have hyF : y ∈ frontier (U : Set X) := interior_subset hyW
    rw [U.isOpen.frontier_eq] at hyF
    exact hyF.2 hyU
  · intro hx
    simp at hx
end N1
theorem interior_frontier_open_B04 : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N1.interior_frontier_open_B04
namespace N11
theorem sheaf_epi_locally_surjective_B04 : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G), Epi f → TopCat.Presheaf.IsLocallySurjective f.1 := by
  intro X F G f hf
  exact (TopCat.Sheaf.isLocallySurjective_iff_epi f).2 hf
end N11
theorem sheaf_epi_locally_surjective_B04 : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G), Epi f → TopCat.Presheaf.IsLocallySurjective f.1
  := @N11.sheaf_epi_locally_surjective_B04
namespace N9



theorem sheaf_cokernel_pi_stalk_epi_B04 : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).1) := by
  intro X F G η x
  have hE : Epi (cokernel.π η) := inferInstance
  have hloc := sheaf_epi_locally_surjective_B04 (cokernel.π η) hE
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).1 hloc x
  exact ConcreteCategory.epi_of_surjective _ hsurj
end N9
theorem sheaf_cokernel_pi_stalk_epi_B04 : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).1)
  := @N9.sheaf_cokernel_pi_stalk_epi_B04
namespace N6



theorem stalk_cokernel_isZero_B04 : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.1) → IsZero (TopCat.Presheaf.stalk (cokernel η).1 x) := by
  intro X F G η x hη
  haveI := hη
  haveI := sheaf_cokernel_pi_stalk_epi_B04 η x
  have h0 : η.1 ≫ (cokernel.π η).1 = 0 := congrArg (fun f => f.1) (cokernel.condition η)
  have hf : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).1 = 0 := by
    apply (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.1)).1
    rw [comp_zero, ← Functor.map_comp, h0, Functor.map_zero]
  have hid : 𝟙 (TopCat.Presheaf.stalk (cokernel η).1 x) = 0 := by
    apply (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).1)).1
    rw [hf]
    rfl
  exact (IsZero.iff_id_eq_zero _).2 hid
end N6
theorem stalk_cokernel_isZero_B04 : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.1) → IsZero (TopCat.Presheaf.stalk (cokernel η).1 x)
  := @N6.stalk_cokernel_isZero_B04
namespace N7
theorem unit_stalk_epi_B04 : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1) := by
  intro X F U x hxU
  apply ConcreteCategory.epi_of_surjective
  intro t
  obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hW : x ∈ V ⊓ U := ⟨hxV, hxU⟩
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hW) s, ?_⟩
  have e1 := ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hW (unitPushRestrict F U).1) s
  have e2 := ConcreteCategory.congr_hom
    (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW) s
  simp only [ConcreteCategory.comp_apply] at e1 e2
  rw [← hs, ← e2]
  exact e1
end N7
theorem unit_stalk_epi_B04 : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1)
  := @N7.unit_stalk_epi_B04
namespace N12
theorem sheaf_bot_subsingleton_B04 : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X), Subsingleton (F.1.obj (op (⊥ : Opens X))) := by
  intro X F
  have hbot : (⊥ : Sieve (⊥ : Opens X)) ∈ (Opens.grothendieckTopology X) (⊥ : Opens X) := by
    intro x hx
    exact absurd hx (by simp)
  have hT := CategoryTheory.Sheaf.isTerminalOfBotCover F (⊥ : Opens X) hbot
  have hz : ∀ a : ToType (F.1.obj (op (⊥ : Opens X))), a = 0 := by
    intro a
    let f1 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op (⊥ : Opens X)) :=
      AddCommGrpCat.ofHom ((zmultiplesHom _ a).comp (AddEquiv.ulift.toAddMonoidHom))
    let f0 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op (⊥ : Opens X)) :=
      AddCommGrpCat.ofHom 0
    have h := hT.hom_ext f1 f0
    have h1 := ConcreteCategory.congr_hom h (ULift.up 1)
    have e1 : ConcreteCategory.hom f1 (ULift.up 1) = a := by
      show (1 : ℤ) • a = a
      exact one_zsmul a
    have e0 : ConcreteCategory.hom f0 (ULift.up 1) = 0 := rfl
    rw [e1, e0] at h1
    exact h1
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩
end N12
theorem sheaf_bot_subsingleton_B04 : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X), Subsingleton (F.1.obj (op (⊥ : Opens X)))
  := @N12.sheaf_bot_subsingleton_B04
namespace N10



theorem sheaf_empty_subsingleton_B04 : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (W U : Opens X), (∀ y, y ∈ W → y ∉ U) → Subsingleton (F.1.obj (op (W ⊓ U))) := by
  intro X F W U hdisj
  have h : W ⊓ U = ⊥ := by
    apply SetLike.coe_injective
    rw [TopologicalSpace.Opens.coe_bot]
    ext y
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hyW hyU => hdisj y hyW hyU
  rw [h]
  exact sheaf_bot_subsingleton_B04 F
end N10
theorem sheaf_empty_subsingleton_B04 : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (W U : Opens X), (∀ y, y ∈ W → y ∉ U) → Subsingleton (F.1.obj (op (W ⊓ U)))
  := @N10.sheaf_empty_subsingleton_B04
namespace N8



theorem pushRestrict_stalk_zero_B04 : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  have hVc : IsOpen ((closure (U : Set X))ᶜ) := isClosed_closure.isOpen_compl
  let Vc : Opens X := ⟨(closure (U : Set X))ᶜ, hVc⟩
  have hxV : x ∈ Vc := hx
  have hzero : ∀ t : ToType ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1), t = 0 := by
    intro t
    obtain ⟨W, hW, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
    rw [← hs]
    have hW' : x ∈ W ⊓ Vc := ⟨hW, hxV⟩
    have e := ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : W ⊓ Vc ≤ W)) x hW') s
    simp only [ConcreteCategory.comp_apply] at e
    have hdisj : ∀ y, y ∈ W ⊓ Vc → y ∉ U := fun y hy hyU => hy.2 (subset_closure hyU)
    have hsub : Subsingleton ((pushRestrict F U).1.obj (op (W ⊓ Vc))) :=
      sheaf_empty_subsingleton_B04 F (W ⊓ Vc) U hdisj
    have hs0 : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ⊓ Vc ≤ W)).op) s = 0 :=
      Subsingleton.elim _ _
    rw [← e, hs0]
    exact map_zero _
  haveI : Subsingleton (ToType ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1)) :=
    ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1)
end N8
theorem pushRestrict_stalk_zero_B04 : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N8.pushRestrict_stalk_zero_B04
namespace N2









theorem coker_unit_stalk_zero_B04 : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  apply stalk_cokernel_isZero_B04
  by_cases hxU : x ∈ U
  · exact unit_stalk_epi_B04 F U x hxU
  · have hnc : x ∉ closure (U : Set X) := by
      intro hc
      apply hx
      rw [U.isOpen.frontier_eq]
      exact ⟨hc, hxU⟩
    have hz := pushRestrict_stalk_zero_B04 F U x hnc
    exact ⟨fun g h _ => hz.eq_of_src g h⟩
end N2
theorem coker_unit_stalk_zero_B04 : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.coker_unit_stalk_zero_B04
namespace N3
section B3
variable {X : TopCat.{u}}

theorem L1_B04 (Q : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (h3 : A ≤ C) (x : Q.obj (op C)) :
    (Q.map (homOfLE h1).op).hom ((Q.map (homOfLE h2).op).hom x) = (Q.map (homOfLE h3).op).hom x := by
  have h := Q.map_comp (homOfLE h2).op (homOfLE h1).op
  rw [show (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE h3).op from rfl] at h
  exact (congrArg (fun φ => φ.hom x) h).symm

theorem L2_B04 (Q : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X} (h1 : A ≤ B) (h2 : B ≤ A) (x : Q.obj (op B)) :
    (Q.map (homOfLE h2).op).hom ((Q.map (homOfLE h1).op).hom x) = x := by
  rw [L1_B04 Q h2 h1 le_rfl x]
  exact congrArg (fun φ => φ.hom x) (Q.map_id (op B))

theorem congr_term_B04 (Q : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type v} (𝔘 : ι → Opens X) {m : ℕ}
    (c : CechCochain Q 𝔘 m) {C : Opens X} (f f' : Fin (m + 1) → ι) (hf : f = f')
    (h : C ≤ cechInter 𝔘 f) (h' : C ≤ cechInter 𝔘 f') :
    (Q.map (homOfLE h).op).hom (c f) = (Q.map (homOfLE h').op).hom (c f') := by
  subst hf; rfl

theorem alg_B04 {M : Type*} [AddCommGroup M] {m : ℕ} (a : M) (Y : Fin m → M)
    (h : a + ∑ k : Fin m, ((-1 : ℤ) ^ ((k.succ : Fin (m + 1)) : ℕ)) • Y k = 0) :
    a = ∑ k : Fin m, ((-1 : ℤ) ^ (k : ℕ)) • Y k := by
  have hneg : ∀ k : Fin m, ((-1 : ℤ) ^ ((k.succ : Fin (m + 1)) : ℕ)) • Y k = -(((-1 : ℤ) ^ (k : ℕ)) • Y k) := by
    intro k
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  simp only [hneg, Finset.sum_neg_distrib] at h
  have h2 := eq_neg_of_add_eq_zero_left h
  rw [neg_neg] at h2
  exact h2

theorem cechInter_cons_B04 {ι : Type v} (𝔘 : ι → Opens X) {p : ℕ} (ω : ι) (σ : Fin (p + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω σ : Fin (p + 2) → ι) = 𝔘 ω ⊓ cechInter 𝔘 σ := by
  apply le_antisymm
  · exact le_inf (iInf_le _ 0) (le_iInf fun k => iInf_le _ k.succ)
  · refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => exact inf_le_left
    | succ j => exact inf_le_right.trans (iInf_le _ j)

theorem cech_le_B04 {ι : Type v} (𝔘 : ι → Opens X) {p : ℕ} (ω : ι) (σ : Fin (p + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω σ : Fin (p + 2) → ι) ≤ cechInter 𝔘 σ := by
  rw [cechInter_cons_B04]; exact inf_le_right

theorem ineqA_B04 {ι : Type v} (𝔘 : ι → Opens X) {p : ℕ} (ω : ι) (τ : Fin (p + 1) → ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι) ⊓ 𝔘 ω := by
  rw [cechInter_cons_B04]; exact le_inf (le_inf inf_le_right inf_le_left) inf_le_right

theorem ineqB_B04 {ι : Type v} (𝔘 : ι → Opens X) {p : ℕ} (ω : ι) (τ : Fin (p + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι) ⊓ 𝔘 ω ≤ cechInter 𝔘 τ ⊓ 𝔘 ω := by
  rw [cechInter_cons_B04]; exact le_inf (inf_le_left.trans inf_le_right) inf_le_right

theorem TK_B04 (F : TopCat.Sheaf AddCommGrpCat.{u} X) {ι : Type v} (𝔘 : ι → Opens X) {p : ℕ} (ω : ι)
    (τ : Fin (p + 1) → ι) {D : Opens X} (h1 : D ≤ cechInter 𝔘 τ)
    (h2 : D ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι))
    (x : (restrictPush F.1 (𝔘 ω)).obj (op (cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι)))) :
    ((restrictPush F.1 (𝔘 ω)).map (homOfLE h1).op).hom ((F.1.map (homOfLE (ineqA_B04 𝔘 ω τ)).op).hom x)
      = ((restrictPush F.1 (𝔘 ω)).map (homOfLE h2).op).hom x := by
  symm
  calc ((restrictPush F.1 (𝔘 ω)).map (homOfLE h2).op).hom x
      = ((restrictPush F.1 (𝔘 ω)).map (homOfLE h2).op).hom
          (((restrictPush F.1 (𝔘 ω)).map (homOfLE (cech_le_B04 𝔘 ω τ)).op).hom
            ((F.1.map (homOfLE (ineqA_B04 𝔘 ω τ)).op).hom x)) :=
        congrArg (fun z => ((restrictPush F.1 (𝔘 ω)).map (homOfLE h2).op).hom z)
          (L2_B04 F.1 (ineqA_B04 𝔘 ω τ) (ineqB_B04 𝔘 ω τ) x).symm
    _ = ((restrictPush F.1 (𝔘 ω)).map (homOfLE h1).op).hom ((F.1.map (homOfLE (ineqA_B04 𝔘 ω τ)).op).hom x) :=
        L1_B04 (restrictPush F.1 (𝔘 ω)) h2 (cech_le_B04 𝔘 ω τ) h1 _

theorem G_inj_B04 (F : TopCat.Sheaf AddCommGrpCat.{u} X) {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {p : ℕ}
    (σ : Fin (p + 1) → ι) (x y : (restrictPush F.1 (𝔘 ω)).obj (op (cechInter 𝔘 σ)))
    (h : ((restrictPush F.1 (𝔘 ω)).map (homOfLE (cech_le_B04 𝔘 ω σ)).op).hom x
        = ((restrictPush F.1 (𝔘 ω)).map (homOfLE (cech_le_B04 𝔘 ω σ)).op).hom y) : x = y := by
  have hx := L2_B04 F.1 (ineqB_B04 𝔘 ω σ) (ineqA_B04 𝔘 ω σ) x
  have hy := L2_B04 F.1 (ineqB_B04 𝔘 ω σ) (ineqA_B04 𝔘 ω σ) y
  exact hx.symm.trans ((congrArg (fun z => (F.1.map (homOfLE (ineqA_B04 𝔘 ω σ)).op).hom z) h).trans hy)

end B3
theorem cech_pushRestrict_class_zero_B04 : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c = 0), κ.map (pushRestrict F (𝔘 ω)) c hc = 0 := by
  intro X _ ι 𝔘 n κ F ω c hc
  have hex : ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = c := by
    refine ⟨fun τ => (F.1.map (homOfLE (ineqA_B04 𝔘 ω τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
    funext σ
    refine G_inj_B04 F 𝔘 ω σ _ _ ?_
    have hE0 : ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ Fin.succAbove 0) = σ := by
      funext i
      rw [Function.comp_apply, Fin.succAbove_zero]
      rfl
    have hX0 := congr_term_B04 (pushRestrict F (𝔘 ω)).1 𝔘 c _ σ hE0
      (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0) (cech_le_B04 𝔘 ω σ)
    have hEk : ∀ k : Fin (n + 2), ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ Fin.succAbove k.succ)
        = (Fin.cons ω (σ ∘ Fin.succAbove k) : Fin (n + 2) → ι) := by
      intro k
      funext i
      induction i using Fin.cases with
      | zero => simp
      | succ j => simp [Fin.succ_succAbove_succ]
    have hD : ∀ k : Fin (n + 2), cechInter 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι)
        ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ Fin.succAbove k) : Fin (n + 2) → ι) := fun k => by
      rw [cechInter_cons_B04, cechInter_cons_B04]
      exact inf_le_inf_left _ (cechInter_le 𝔘 σ k)
    have hXk : ∀ k : Fin (n + 2),
        ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) k.succ)).op).hom
          (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ Fin.succAbove k.succ))
        = ((pushRestrict F (𝔘 ω)).1.map (homOfLE (hD k)).op).hom (c (Fin.cons ω (σ ∘ Fin.succAbove k))) :=
      fun k => congr_term_B04 (pushRestrict F (𝔘 ω)).1 𝔘 c _ _ (hEk k) _ _
    have hcσ : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c (Fin.cons ω σ) = 0 := congrFun hc (Fin.cons ω σ)
    simp only [cechD] at hcσ
    rw [Fin.sum_univ_succ] at hcσ
    simp only [Fin.val_zero, pow_zero, one_smul] at hcσ
    rw [hX0] at hcσ
    simp only [hXk] at hcσ
    have hgoal := alg_B04 (((restrictPush F.1 (𝔘 ω)).map (homOfLE (cech_le_B04 𝔘 ω σ)).op).hom (c σ))
      (fun k => ((pushRestrict F (𝔘 ω)).1.map (homOfLE (hD k)).op).hom (c (Fin.cons ω (σ ∘ Fin.succAbove k)))) hcσ
    show _ = _
    refine (map_sum _ _ _).trans ?_
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hgoal.symm
    refine (map_zsmul _ _ _).trans ?_
    congr 1
    exact (L1_B04 (restrictPush F.1 (𝔘 ω)) (cech_le_B04 𝔘 ω σ) (cechInter_le 𝔘 σ k)
      ((cech_le_B04 𝔘 ω σ).trans (cechInter_le 𝔘 σ k)) _).trans
      (TK_B04 F 𝔘 ω (σ ∘ Fin.succAbove k) ((cech_le_B04 𝔘 ω σ).trans (cechInter_le 𝔘 σ k)) (hD k) _)
  obtain ⟨b, hb⟩ := hex
  subst hb
  exact κ.map_coboundary _ b hc
end N3
theorem cech_pushRestrict_class_zero_B04 : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c = 0), κ.map (pushRestrict F (𝔘 ω)) c hc = 0
  := @N3.cech_pushRestrict_class_zero_B04
namespace N4
theorem cechMap_cocycle_B04 {X : TopCat.{u}} {ι : Type v} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)) (hc : cechD F.1 𝔘 (p + 1) c = 0) : cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0 := by
  have nat : ∀ {A B : Opens X} (h : A ≤ B) (x : F.1.obj (op B)), (f.hom.app (op A)).hom ((F.1.map (homOfLE h).op).hom x) = (G.1.map (homOfLE h).op).hom ((f.hom.app (op B)).hom x) := by
    intro A B h x
    exact congrArg (fun φ => φ.hom x) (f.hom.naturality (homOfLE h).op)
  funext σ
  have key : cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) σ = (f.hom.app (op (cechInter 𝔘 σ))).hom (cechD F.1 𝔘 (p + 1) c σ) := by
    simp only [cechD, cechMap]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, nat (cechInter_le 𝔘 σ k)]
  rw [key, hc]
  exact map_zero _

theorem unit_kills_H_B04 : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
  intro X _ ι 𝔘 n κ F hLeray ω x
  obtain ⟨c, hc, rfl⟩ := hLeray x
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc (cechMap_cocycle_B04 F _ (unitPushRestrict F (𝔘 ω)) (𝔘) n c hc)]
  exact cech_pushRestrict_class_zero_B04 𝔘 n κ F ω _ _
end N4
theorem unit_kills_H_B04 : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0
  := @N4.unit_kills_H_B04
namespace N5
theorem exact_mid_injective_B04 : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → ∀ (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G), (∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _) = 0) → ∀ (y : Sheaf.H G (n + 1)), Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π η)) (add_zero _) = 0 → y = 0 := by
  intro X _ n hH2 F G η hη y hy
  have hfac : Abelian.factorThruImage η ≫ Abelian.image.ι η = η := Abelian.image.fac η
  have hz : Abelian.image.ι η ≫ cokernel.π η = 0 := by
    apply (cancel_epi (Abelian.factorThruImage η)).1
    rw [comp_zero, ← Category.assoc, hfac]
    exact cokernel.condition η
  have hB : (ShortComplex.mk (Abelian.image.ι η) (cokernel.π η) hz).Exact :=
    (ShortComplex.exact_iff_exact_image_ι _).1 (ShortComplex.exact_cokernel η)
  have hBS : (ShortComplex.mk (Abelian.image.ι η) (cokernel.π η) hz).ShortExact :=
    ShortComplex.ShortExact.mk' hB inferInstance inferInstance
  have hA : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage η)) (Abelian.factorThruImage η) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hBS y hy
  have hsub := hH2 (kernel (Abelian.factorThruImage η))
  have hzero : Abelian.Ext.comp x₁ hA.extClass rfl = 0 := Subsingleton.elim _ _
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hA x₁ rfl hzero
  have hy' : y = x₁.comp (Abelian.Ext.mk₀ (Abelian.image.ι η)) rfl := hx₁.symm
  have hx₂' : x₁ = x₂.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage η)) rfl := hx₂.symm
  rw [hy', hx₂', Abelian.Ext.comp_assoc _ _ _ rfl rfl rfl, Abelian.Ext.mk₀_comp_mk₀, hfac]
  exact hη x₂
end N5
theorem exact_mid_injective_B04 : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → ∀ (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G), (∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _) = 0) → ∀ (y : Sheaf.H G (n + 1)), Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π η)) (add_zero _) = 0 → y = 0
  := @N5.exact_mid_injective_B04
namespace N0















/-- Node proof from the lemmas above: H^{n+1}(coker) is subsingleton by the frontier hypothesis, and the injectivity step then forces H^{n+1}(G) to be zero. -/
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hnd ι 𝔘 hcov κ F hL ω
  have hQ : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hnd (frontier (𝔘 ω : Set X)) isClosed_frontier (interior_frontier_open_B04 (𝔘 ω))
      (cokernel (unitPushRestrict F (𝔘 ω))) (fun x hx => coker_unit_stalk_zero_B04 F (𝔘 ω) x hx)
  have key : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := fun y =>
    exact_mid_injective_B04 n h2 F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω))
      (unit_kills_H_B04 𝔘 n κ F hL ω) y (@Subsingleton.elim _ hQ _ 0)
  exact ⟨fun a b => by rw [key a, key b]⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
