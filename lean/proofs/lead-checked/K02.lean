import Mathlib

/-! No-outline target, lead-with-checked-doubts comparison, run K02, with a lead (v10: lead + 3 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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

namespace N2
/-- Restriction maps commute with a presheaf morphism applied to sections. -/
theorem k02z_app_map_comm {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) {V W : Opens X} (h : V ≤ W) (x : F.obj (op W)) :
    (f.app (op V)).hom ((F.map (homOfLE h).op).hom x) = (G.map (homOfLE h).op).hom ((f.app (op W)).hom x) :=
  congrArg (fun φ => φ.hom x) (f.naturality (homOfLE h).op)

/-- Čech differential commutes with the componentwise map of a presheaf morphism. -/
theorem k02z_cechD_cechMap {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 (p + 1)) :
    cechD G 𝔘 (p + 1) (cechMap f 𝔘 (p + 1) c) = cechMap f 𝔘 (p + 2) (cechD F 𝔘 (p + 1) c) := by
  funext σ
  simp only [cechD, cechMap]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul, k02z_app_map_comm]

/-- The componentwise map of a presheaf morphism sends the zero cochain to zero. -/
theorem k02z_cechMap_zero {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) :
    cechMap f 𝔘 p (0 : CechCochain F 𝔘 p) = (0 : CechCochain G 𝔘 p) := by
  funext σ
  exact map_zero _

theorem cech_unit_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechD (pushRestrict F U).1 𝔘 (n + 1) (cechMap (unitPushRestrict F U).hom 𝔘 (n + 1) c) = 0 := by
  intro X ι 𝔘 n F U c hc
  rw [k02z_cechD_cechMap, hc, k02z_cechMap_zero]
end N2
theorem cech_unit_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 → cechD (pushRestrict F U).1 𝔘 (n + 1) (cechMap (unitPushRestrict F U).hom 𝔘 (n + 1) c) = 0
  := @N2.cech_unit_cocycle
namespace N8
theorem k02z_stalk_surj_of_epi : ∀ {X : TopCat.{u}} (G Q : TopCat.Sheaf AddCommGrpCat.{u} X) (π : G ⟶ Q), Epi π → ∀ x : X, Function.Surjective (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom).hom) := by
  intro X G Q π hE x
  haveI := hE
  have h1 : CategoryTheory.Sheaf.IsLocallySurjective π :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} (φ := π)).mpr inferInstance
  have h2 := (CategoryTheory.Sheaf.isLocallySurjective_sheafToPresheaf_map_iff π).mp h1
  have h3 : TopCat.Presheaf.IsLocallySurjective π.hom := h2
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks π.hom).mp h3 x
end N8
theorem k02z_stalk_surj_of_epi : ∀ {X : TopCat.{u}} (G Q : TopCat.Sheaf AddCommGrpCat.{u} X) (π : G ⟶ Q), Epi π → ∀ x : X, Function.Surjective (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom).hom)
  := @N8.k02z_stalk_surj_of_epi
namespace N9
theorem k02z_stalk_unit_surj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom).hom) := by
  intro X F U x hxU t
  obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 t
  change F.1.obj (op (V ⊓ U)) at s
  have hW : x ∈ V ⊓ U := ⟨hxV, hxU⟩
  refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x hW s, ?_⟩
  rw [← hs, TopCat.Presheaf.stalkFunctor_map_germ_apply]
  have h := TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW
  exact ConcreteCategory.congr_hom h s
end N9
theorem k02z_stalk_unit_surj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom).hom)
  := @N9.k02z_stalk_unit_surj
namespace N10
theorem k02z_stalk_pushRestrict_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  let O : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxO : x ∈ O := hx
  have hbot : O ⊓ U = ⊥ := by
    apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_bot, Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hyO, hyU⟩
    exact hyO (subset_closure hyU)
  have hIsZero : ∀ A : AddCommGrpCat.{u}, (∀ a : A, a = 0) → IsZero A := fun A h => by
    haveI : Subsingleton A := ⟨fun a b => by rw [h a, h b]⟩
    exact AddCommGrpCat.isZero_of_subsingleton A
  have hzeroF : ∀ W : Opens X, W = ⊥ → ∀ a : F.1.obj (op W), a = 0 := by
    intro W hW a
    have hZ : IsZero (F.1.obj (op W)) := (TopCat.Sheaf.isTerminalOfEqEmpty F hW).isZero
    have h1 := hZ.eq_of_src (𝟙 _) 0
    have := congrArg (fun φ => AddCommGrpCat.Hom.hom φ a) h1
    exact this
  apply hIsZero
  intro t
  obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 t
  change F.1.obj (op (V ⊓ U)) at s
  have hxW : x ∈ V ⊓ O := ⟨hxV, hxO⟩
  have hWU : (V ⊓ O) ⊓ U = ⊥ := le_bot_iff.mp ((inf_le_inf_right U (inf_le_right : V ⊓ O ≤ O)).trans hbot.le)
  have key := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res (pushRestrict F U).1
    (homOfLE (inf_le_left : V ⊓ O ≤ V)) x hxW) s
  have hG0 : (AddCommGrpCat.Hom.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ O ≤ V)).op)) s = 0 :=
    hzeroF ((V ⊓ O) ⊓ U) hWU _
  rw [← hs, ← key]
  exact (congrArg (fun a => AddCommGrpCat.Hom.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ O) x hxW) a) hG0).trans (map_zero _)
end N10
theorem k02z_stalk_pushRestrict_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N10.k02z_stalk_pushRestrict_zero
namespace N7









theorem unit_quot_stalk_frontier : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x) := by
  intro X F U x hx
  have hfac : Abelian.factorThruImage (unitPushRestrict F U) ≫ Abelian.image.ι (unitPushRestrict F U) = unitPushRestrict F U :=
    Abelian.image.fac _
  have hsurj := k02z_stalk_surj_of_epi (pushRestrict F U) (cokernel (Abelian.image.ι (unitPushRestrict F U)))
    (cokernel.π (Abelian.image.ι (unitPushRestrict F U))) inferInstance x
  have h0 : (Abelian.image.ι (unitPushRestrict F U)).hom ≫ (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0 := by
    have hc0 := cokernel.condition (Abelian.image.ι (unitPushRestrict F U))
    exact congrArg (fun φ : Abelian.image (unitPushRestrict F U) ⟶ cokernel (Abelian.image.ι (unitPushRestrict F U)) => φ.hom) hc0
  have hstalk : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0 := by
    rw [← Functor.map_comp, h0, Functor.map_zero]
  have hIsZero : ∀ A : AddCommGrpCat.{u}, (∀ a : A, a = 0) → IsZero A := fun A h => by
    haveI : Subsingleton A := ⟨fun a b => by rw [h a, h b]⟩
    exact AddCommGrpCat.isZero_of_subsingleton A
  by_cases hU : x ∈ U
  · have hsurjι : Function.Surjective (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (Abelian.image.ι (unitPushRestrict F U)).hom).hom) := by
      have hf := k02z_stalk_unit_surj F U x hU
      have hc : (unitPushRestrict F U).hom = (Abelian.factorThruImage (unitPushRestrict F U)).hom ≫
          (Abelian.image.ι (unitPushRestrict F U)).hom :=
        congrArg (fun φ : F ⟶ pushRestrict F U => φ.hom) hfac.symm
      rw [hc, Functor.map_comp] at hf
      intro y
      obtain ⟨z, hz⟩ := hf y
      exact ⟨_, hz⟩
    apply hIsZero
    intro a
    obtain ⟨g, rfl⟩ := hsurj a
    obtain ⟨h, rfl⟩ := hsurjι g
    have key := congrArg (fun φ => AddCommGrpCat.Hom.hom φ h) hstalk
    exact key
  · have hcl : x ∉ closure (U : Set X) := fun h =>
      hx ⟨h, fun hi => hU (by rw [U.isOpen.interior_eq] at hi; exact hi)⟩
    have hG := k02z_stalk_pushRestrict_zero F U x hcl
    apply hIsZero
    intro a
    obtain ⟨g, rfl⟩ := hsurj a
    have h1 := hG.eq_of_src (𝟙 _) 0
    have hg : g = 0 := by
      have := congrArg (fun φ => AddCommGrpCat.Hom.hom φ g) h1
      exact this
    rw [hg]
    exact map_zero _
end N7
theorem unit_quot_stalk_frontier : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x)
  := @N7.unit_quot_stalk_frontier
namespace N4



set_option maxHeartbeats 1000000 in
theorem unit_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Q : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk Q.1 x)) → Subsingleton (Sheaf.H Q (n + 1))) → ∀ y : Sheaf.H (pushRestrict F U) (n + 1), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) = y := by
  intro X _ n F U h2 hQ y
  have hfac : Abelian.factorThruImage (unitPushRestrict F U) ≫ Abelian.image.ι (unitPushRestrict F U) = unitPushRestrict F U :=
    Abelian.image.fac _
  have hS1 : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage (unitPushRestrict F U)))
      (Abelian.factorThruImage (unitPushRestrict F U)) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  have hS2 : (ShortComplex.mk (Abelian.image.ι (unitPushRestrict F U))
      (cokernel.π (Abelian.image.ι (unitPushRestrict F U))) (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  have hQz : Subsingleton (Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F U))) (n + 1)) :=
    hQ _ (fun x hx => unit_quot_stalk_frontier F U x hx)
  -- Step 1: the class y lifts to the image sheaf I, since H^{n+1} of the cokernel vanishes.
  have h0 : Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π (Abelian.image.ι (unitPushRestrict F U)))) (add_zero (n + 1)) = 0 := by
    haveI := hQz
    exact Subsingleton.elim _ _
  obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 y h0
  -- Step 2: z lifts to F, since H^{n+2} of the kernel vanishes.
  have h1 : Abelian.Ext.comp z hS1.extClass (rfl : n + 1 + 1 = n + 2) = 0 := by
    haveI := h2 (kernel (Abelian.factorThruImage (unitPushRestrict F U)))
    exact Subsingleton.elim _ _
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 z (rfl : n + 1 + 1 = n + 2) h1
  -- Step 3: compose the two lifts; the composite of the factorisation is the unit.
  refine ⟨x, ?_⟩
  have key : Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) =
      Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ (Abelian.factorThruImage (unitPushRestrict F U))) (add_zero _))
        (Abelian.Ext.mk₀ (Abelian.image.ι (unitPushRestrict F U))) (add_zero _) := by
    conv_lhs => rw [← hfac]
    rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc]
    all_goals rfl
  rw [key, hx, hz]
end N4
theorem unit_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    (∀ Q : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk Q.1 x)) → Subsingleton (Sheaf.H Q (n + 1))) →
    ∀ y : Sheaf.H (pushRestrict F U) (n + 1), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) = y
  := @N4.unit_surj
namespace N6
/-- Restriction of a presheaf along an inequality of opens (from the bigger to the smaller one). -/
def k02z_res {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X} (h : A ≤ B) :
    P.obj (op B) ⟶ P.obj (op A) :=
  P.map (homOfLE h).op

theorem k02z_res_comp {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (x : P.obj (op C)) :
    (k02z_res P hAB).hom ((k02z_res P hBC).hom x) = (k02z_res P (hAB.trans hBC)).hom x := by
  have e : (P.map (homOfLE hAB).op).hom ((P.map (homOfLE hBC).op).hom x) =
      ((P.map (homOfLE hBC).op ≫ P.map (homOfLE hAB).op)).hom x := rfl
  unfold k02z_res
  rw [e, ← P.map_comp]
  rfl

theorem k02z_res_self {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A : Opens X}
    (h : A ≤ A) (x : P.obj (op A)) : (k02z_res P h).hom x = x := by
  have e : k02z_res P h = 𝟙 (P.obj (op A)) := by
    unfold k02z_res
    rw [show (homOfLE h).op = 𝟙 (op A) from rfl]
    exact P.map_id _
  rw [e]
  rfl

theorem k02z_round {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X}
    (h : A ≤ B) (h' : B ≤ A) (x : P.obj (op B)) :
    (k02z_res P h').hom ((k02z_res P h).hom x) = x := by
  rw [k02z_res_comp P h' h x]
  exact k02z_res_self P _ x

theorem k02z_cons_le {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (m : ℕ) (ω : ι)
    (σ : Fin (m + 1) → ι) :
    cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (m + 2) → ι) := by
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · exact inf_le_right
  · exact inf_le_left.trans (iInf_le (fun j => 𝔘 (σ j)) i)

theorem k02z_tail_le {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (m : ℕ) (ω : ι)
    (τ : Fin (m + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω τ : Fin (m + 2) → ι) ≤ cechInter 𝔘 τ := by
  have h := cechInter_le 𝔘 (Fin.cons ω τ : Fin (m + 2) → ι) 0
  have e : ((Fin.cons ω τ : Fin (m + 2) → ι) ∘ (0 : Fin (m + 2)).succAbove) = τ := by
    funext i
    simp
  rw [e] at h
  exact h

theorem k02z_cons_succ {ι : Type v} (ω : ι) (q : ℕ) (τ : Fin (q + 1) → ι)
    (i : Fin (q + 1)) :
    (Fin.cons ω τ : Fin (q + 2) → ι) ∘ (Fin.succ i).succAbove = Fin.cons ω (τ ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp
  · simp

theorem cech_prepend_contract : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = c' := by
  intro X ι 𝔘 n F ω c' hc
  unfold CechCochain at c' hc ⊢
  change ∀ σ : Fin (n + 1 + 1) → ι, F.1.obj (op (cechInter 𝔘 σ ⊓ 𝔘 ω)) at c'
  refine ⟨fun σ => (k02z_res F.1 (le_inf (k02z_cons_le 𝔘 n ω σ) inf_le_right)).hom
      (c' (Fin.cons ω σ : Fin (n + 2) → ι)), ?_⟩
  funext τ
  have hL : cechInter 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) ⊓ 𝔘 ω ≤ cechInter 𝔘 τ ⊓ 𝔘 ω :=
    le_inf (inf_le_left.trans (k02z_tail_le 𝔘 (n + 1) ω τ)) inf_le_right
  have hR : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) ⊓ 𝔘 ω :=
    le_inf (k02z_cons_le 𝔘 (n + 1) ω τ) inf_le_right
  have hinj : Function.Injective (k02z_res F.1 hL).hom := fun x y hxy => by
    rw [← k02z_round F.1 hL hR x, ← k02z_round F.1 hL hR y, hxy]
  apply hinj
  -- the cocycle identity at the tuple (ω, τ)
  have hcoc : (∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      (k02z_res F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) j))).hom
        (c' ((Fin.cons ω τ : Fin (n + 3) → ι) ∘ j.succAbove))) = 0 :=
    congrFun hc (Fin.cons ω τ : Fin (n + 3) → ι)
  rw [Fin.sum_univ_succ] at hcoc
  have h0 : ((-1 : ℤ) ^ ((0 : Fin (n + 3)) : ℕ)) •
      (k02z_res F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) 0))).hom
        (c' ((Fin.cons ω τ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove)) =
      (k02z_res F.1 hL).hom (c' τ) := by
    rw [Fin.val_zero, pow_zero, one_zsmul]
    rfl
  -- the remaining terms, reindexed to the tuples (τ ∘ i) prefixed by ω
  have hRi : ∀ i : Fin (n + 2), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (τ ∘ i.succAbove) ⊓ 𝔘 ω := by
    intro i
    exact inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ i)
  have hbi : ∀ i : Fin (n + 2), cechInter 𝔘 (τ ∘ i.succAbove) ⊓ 𝔘 ω ≤
      cechInter 𝔘 (Fin.cons ω (τ ∘ i.succAbove) : Fin (n + 2) → ι) ⊓ 𝔘 ω := by
    intro i
    exact le_inf (k02z_cons_le 𝔘 n ω (τ ∘ i.succAbove)) inf_le_right
  have reidx : ∀ (ρ ρ' : Fin (n + 2) → ι), ρ = ρ' →
      ∀ (hA : cechInter 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) ⊓ 𝔘 ω ≤ cechInter 𝔘 ρ ⊓ 𝔘 ω)
        (hA' : cechInter 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) ⊓ 𝔘 ω ≤ cechInter 𝔘 ρ' ⊓ 𝔘 ω),
      (k02z_res F.1 hA).hom (c' ρ) = (k02z_res F.1 hA').hom (c' ρ') := by
    intro ρ ρ' h hA hA'
    subst h
    rfl
  have hsucc : ∀ i : Fin (n + 2),
      ((-1 : ℤ) ^ ((Fin.succ i : Fin (n + 3)) : ℕ)) •
        (k02z_res F.1 (inf_le_inf_right (𝔘 ω)
          (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 3) → ι) (Fin.succ i)))).hom
          (c' ((Fin.cons ω τ : Fin (n + 3) → ι) ∘ (Fin.succ i).succAbove)) =
      -(((-1 : ℤ) ^ (i : ℕ)) •
        (k02z_res F.1 (hL.trans ((hRi i).trans (hbi i)))).hom
          (c' (Fin.cons ω (τ ∘ i.succAbove) : Fin (n + 2) → ι))) := by
    intro i
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul]
    exact congrArg (fun z => -(((-1 : ℤ) ^ (i : ℕ)) • z))
      (reidx _ _ (k02z_cons_succ ω (n + 1) τ i) _ _)
  simp only [hsucc] at hcoc
  rw [h0] at hcoc
  -- the left side, pushed to the level of `U_ω ∩ U_{(ω,τ)}`
  have hcoc' : (k02z_res F.1 hL).hom (c' τ) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        (k02z_res F.1 (hL.trans ((hRi i).trans (hbi i)))).hom
          (c' (Fin.cons ω (τ ∘ i.succAbove) : Fin (n + 2) → ι)) := by
    rw [Finset.sum_neg_distrib] at hcoc
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hcoc)
  show (k02z_res F.1 hL).hom (∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (k02z_res F.1 (hRi k)).hom ((k02z_res F.1 (le_inf (k02z_cons_le 𝔘 n ω (τ ∘ k.succAbove))
        inf_le_right)).hom (c' (Fin.cons ω (τ ∘ k.succAbove) : Fin (n + 2) → ι)))) =
      (k02z_res F.1 hL).hom (c' τ)
  rw [hcoc', map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_zsmul, k02z_res_comp F.1 (hRi i) (hbi i), k02z_res_comp F.1 hL ((hRi i).trans (hbi i))]
end N6
theorem cech_prepend_contract : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)),
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0 →
      ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = c'
  := @N6.cech_prepend_contract
namespace N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hH hZ ι 𝔘 _hcov κ F hLeray ω
  have hint : interior (frontier ((𝔘 ω : Opens X) : Set X)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨V, hVsub, hVopen, hyV⟩ := mem_interior.mp hy
    obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp (hVsub hyV).1 V hVopen hyV
    have hzF := hVsub hzV
    exact hzF.2 (by rw [(𝔘 ω).isOpen.interior_eq]; exact hzU)
  have hQ : ∀ Q : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ frontier ((𝔘 ω : Opens X) : Set X), IsZero (TopCat.Presheaf.stalk Q.1 x)) → Subsingleton (Sheaf.H Q (n + 1)) :=
    fun Q hQ' => hZ (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier hint Q hQ'
  have hsub := unit_surj n F (𝔘 ω) hH hQ
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := hsub y
    obtain ⟨c, hc, rfl⟩ := hLeray x
    have hc' := cech_unit_cocycle 𝔘 n F (𝔘 ω) c hc
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    obtain ⟨b, hb⟩ := cech_prepend_contract 𝔘 n F ω (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc'
    have key : ∀ (c'' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
        (hc'' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c'' = 0),
        c'' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) c'' hc'' = 0 := by
      intro c'' hc'' heq
      subst heq
      exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b _
    exact key _ hc' hb.symm
  exact ⟨fun a b => by rw [hzero a, hzero b]⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
