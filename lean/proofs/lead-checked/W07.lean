import Mathlib

/-! No-outline target, lead-with-checked-doubts comparison, run W07, without a lead (v9.1: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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

namespace N3
theorem cechMap_cechD : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 (p + 1)),
    cechD G 𝔘 (p + 1) (cechMap f 𝔘 (p + 1) c) = cechMap f 𝔘 (p + 2) (cechD F 𝔘 (p + 1) c) := by
  intro X ι F G f 𝔘 p c
  have nat : ∀ {A B : (Opens X)ᵒᵖ} (g : A ⟶ B) (x : F.obj A),
      (f.app B).hom ((F.map g).hom x) = (G.map g).hom ((f.app A).hom x) := by
    intro A B g x
    exact congrArg (fun φ : F.obj A ⟶ G.obj B => φ.hom x) (f.naturality g)
  funext σ
  simp only [cechD, cechMap]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, nat]
end N3
theorem cechMap_cechD : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 (p + 1)),
    cechD G 𝔘 (p + 1) (cechMap f 𝔘 (p + 1) c) = cechMap f 𝔘 (p + 2) (cechD F 𝔘 (p + 1) c)
  := @N3.cechMap_cechD
namespace N4
theorem cech_unit_cone : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F 𝔘 (n + 1))
    (hc : cechD F 𝔘 (n + 1) c = 0),
    ∃ b : CechCochain (restrictPush F (𝔘 ω)) 𝔘 n,
      cechMap (unitRestrictPush F (𝔘 ω)) 𝔘 (n + 1) c = cechD (restrictPush F (𝔘 ω)) 𝔘 n b := by
  intro X ι 𝔘 n F ω c hc
  have eqV : ∀ {m : ℕ} (σ : Fin (m + 1) → ι), cechInter 𝔘 (Fin.cons ω σ) = cechInter 𝔘 σ ⊓ 𝔘 ω := by
    intro m σ
    unfold cechInter
    apply le_antisymm
    · refine le_inf ?_ ?_
      · exact le_iInf fun j => (iInf_le _ j.succ).trans (le_of_eq (by simp))
      · exact (iInf_le _ 0).trans (le_of_eq (by simp))
    · refine le_iInf fun k => ?_
      induction k using Fin.cases with
      | zero => exact inf_le_right.trans (le_of_eq (by simp))
      | succ j => exact inf_le_left.trans ((iInf_le _ j).trans (le_of_eq (by simp)))
  let b : CechCochain (restrictPush F (𝔘 ω)) 𝔘 n := fun τ =>
    (F.map (homOfLE (le_of_eq (eqV τ).symm)).op).hom (c (Fin.cons ω τ))
  refine ⟨b, ?_⟩
  funext σ
  -- values of c at equal index tuples agree, for any restriction
  have transp : ∀ (P Q : Fin (n + 2) → ι), P = Q → ∀ (Y : Opens X) (α : Y ≤ cechInter 𝔘 P)
      (β : Y ≤ cechInter 𝔘 Q), (F.map (homOfLE α).op).hom (c P) = (F.map (homOfLE β).op).hom (c Q) := by
    intro P Q hPQ Y α β
    subst hPQ
    rfl
  -- composing two restrictions is one restriction
  have hcomp : ∀ (Y Z W : Opens X) (h1 : Y ≤ Z) (h2 : Z ≤ W) (x : F.obj (op W)),
      (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = (F.map (homOfLE (h1.trans h2)).op).hom x := by
    intro Y Z W h1 h2 x
    have hE : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op := rfl
    have := congrArg (fun φ => AddCommGrpCat.Hom.hom φ x) (F.map_comp (homOfLE h2).op (homOfLE h1).op)
    rw [hE] at this
    simpa using this.symm
  have sgn : ∀ (M : Type u) [AddCommGroup M] (a : M) (k : ℕ), ((-1 : ℤ) ^ (k + 1)) • a = -(((-1 : ℤ) ^ k) • a) := by
    intro M _ a k
    rw [pow_succ, mul_neg_one, neg_zsmul]
  -- push the cocycle identity into the sections over cechInter σ ⊓ U
  let e := (F.map (homOfLE (le_of_eq (eqV σ).symm)).op).hom
  have h := congrArg e (congrFun hc (Fin.cons ω σ))
  simp only [cechD, Pi.zero_apply, map_sum, map_zsmul, map_zero] at h
  rw [Fin.sum_univ_succ] at h
  have hPQ : ∀ j : Fin (n + 2), (Fin.cons ω σ ∘ j.succ.succAbove) = Fin.cons ω (σ ∘ j.succAbove) := by
    intro j
    funext t
    refine Fin.cases ?_ (fun t' => ?_) t
    · simp
    · simp [Fin.succ_succAbove_succ]
  have hj : ∀ j : Fin (n + 2),
      e ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) j.succ)).op).hom (c (Fin.cons ω σ ∘ j.succ.succAbove)))
        = ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 σ j)).op).hom (b (σ ∘ j.succAbove)) := by
    intro j
    have key := transp (Fin.cons ω σ ∘ j.succ.succAbove) (Fin.cons ω (σ ∘ j.succAbove)) (hPQ j)
      (cechInter 𝔘 σ ⊓ 𝔘 ω)
      (le_trans (le_of_eq (eqV σ).symm) (cechInter_le 𝔘 (Fin.cons ω σ) j.succ))
      ((inf_le_inf_right _ (cechInter_le 𝔘 σ j)).trans (le_of_eq (eqV (σ ∘ j.succAbove)).symm))
    exact (hcomp _ _ _ _ _ (c (Fin.cons ω σ ∘ j.succ.succAbove))).trans
      (key.trans (hcomp _ _ _ _ _ (c (Fin.cons ω (σ ∘ j.succAbove)))).symm)
  have h0 : e ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom (c (Fin.cons ω σ ∘ (0 : Fin (n + 2 + 1)).succAbove)))
      = (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    dsimp only [e]
    rw [hcomp]
    rfl
  have hsum : ∑ j : Fin (n + 2), (-1 : ℤ) ^ ((j.succ : Fin (n + 1 + 2)) : ℕ) • e ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) j.succ)).op).hom (c (Fin.cons ω σ ∘ j.succ.succAbove)))
      = -∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 σ j)).op).hom (b (σ ∘ j.succAbove)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hj j, Fin.val_succ]
    exact sgn _ _ _
  simp only [Fin.val_zero, pow_zero, one_smul, Pi.zero_apply, map_zero] at h
  rw [h0, hsum] at h
  simp only [cechMap, cechD]
  exact add_neg_eq_zero.mp (h.trans (map_zero e))
end N4
theorem cech_unit_cone : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F 𝔘 (n + 1))
    (hc : cechD F 𝔘 (n + 1) c = 0),
    ∃ b : CechCochain (restrictPush F (𝔘 ω)) 𝔘 n,
      cechMap (unitRestrictPush F (𝔘 ω)) 𝔘 (n + 1) c = cechD (restrictPush F (𝔘 ω)) 𝔘 n b
  := @N4.cech_unit_cone
namespace N1












theorem cech_unit_kills_classes : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ n ι 𝔘 κ F ω c hc
  obtain ⟨b, hb⟩ := cech_unit_cone 𝔘 n F.1 ω c hc
  have hcyc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [cechMap_cechD, hc]
    funext σ
    exact map_zero _
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hcyc]
  have key : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (h : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0),
      c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) c' h = 0 := by
    intro c' h e
    subst e
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b h
  exact key _ hcyc hb
end N1
theorem cech_unit_kills_classes : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N1.cech_unit_kills_classes
namespace N6
theorem sheaf_epi_stalk_surj : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : F ⟶ G) [Epi φ] (x : X), Function.Surjective (CategoryTheory.ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom)) := by
  intro X F G φ hφ x
  have hloc : CategoryTheory.Sheaf.IsLocallySurjective φ :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} φ).2 hφ
  have hpre : TopCat.Presheaf.IsLocallySurjective φ.hom := hloc
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks φ.hom).1 hpre x
end N6
theorem sheaf_epi_stalk_surj : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : F ⟶ G) [Epi φ] (x : X), Function.Surjective (CategoryTheory.ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom))
  := @N6.sheaf_epi_stalk_surj
namespace N7
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  have hV : IsOpen ((closure (U : Set X))ᶜ) := isClosed_closure.isOpen_compl
  let V : Opens X := ⟨(closure (U : Set X))ᶜ, hV⟩
  have hxV : x ∈ V := hx
  -- sections of j_*(F|_U) over an open inside V live over the empty open set, hence vanish
  have hsub : ∀ W : Opens X, W ≤ V → Subsingleton ((pushRestrict F U).1.obj (op W)) := by
    intro W hW
    have hinf : W ⊓ U = ⊥ := by
      ext y
      constructor
      · rintro ⟨hW1, hU1⟩
        exact absurd (subset_closure hU1) (hW hW1)
      · intro hy
        exact hy.elim
    show Subsingleton (F.1.obj (op (W ⊓ U)))
    rw [hinf]
    have hbot : (⊥ : Sieve (⊥ : Opens X)) ∈ Opens.grothendieckTopology X ⊥ := by
      rw [Opens.mem_grothendieckTopology]
      simp
    exact AddCommGrpCat.subsingleton_of_isZero (CategoryTheory.Sheaf.isTerminalOfBotCover F ⊥ hbot).isZero
  have key : ∀ a : (TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u}), a = 0 := by
    intro a
    obtain ⟨W, m, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
    have hres := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W ⊓ V ≤ W)) x ⟨m, hxV⟩ s
    rw [← hs, ← hres]
    haveI := hsub (W ⊓ V) inf_le_right
    rw [Subsingleton.elim ((ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op)) s) 0]
    exact map_zero _
  haveI : Subsingleton (TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u}) := ⟨fun a b => (key a).trans (key b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N7
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N7.pushRestrict_stalk_zero
namespace N8
theorem unit_stalk_surj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective (CategoryTheory.ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro X F U x hx t
  obtain ⟨W, m, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hxV : x ∈ W ⊓ U := ⟨m, hx⟩
  let s' : F.1.obj (op (W ⊓ U)) := s
  refine ⟨TopCat.Presheaf.germ F.1 (W ⊓ U) x hxV s', ?_⟩
  rw [← hs]
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W ⊓ U ≤ W)) x hxV s
end N8
theorem unit_stalk_surj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective (CategoryTheory.ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
  := @N8.unit_stalk_surj
namespace N5









theorem cokernel_unit_H_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), Subsingleton (Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F U))) (n + 1)) := by
  intro X _ n hz F U
  have hzeroB : ∀ (A B : AddCommGrpCat.{u}) (g : A ⟶ B), Function.Surjective (CategoryTheory.ConcreteCategory.hom g) → (∀ q, CategoryTheory.ConcreteCategory.hom g q = 0) → IsZero B := by
    intro A B g hs h0
    have : Subsingleton B := ⟨fun a b => by
      obtain ⟨a', rfl⟩ := hs a
      obtain ⟨b', rfl⟩ := hs b
      rw [h0, h0]⟩
    exact AddCommGrpCat.isZero_of_subsingleton B
  have hcl : IsClosed (closure (U : Set X) \ (U : Set X)) := isClosed_closure.sdiff U.isOpen
  have hint : interior (closure (U : Set X) \ (U : Set X)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have hy1 := interior_subset hy
    obtain ⟨u, hu_int, hu_U⟩ := (mem_closure_iff.1 hy1.1) (interior (closure (U : Set X) \ (U : Set X))) isOpen_interior hy
    exact (interior_subset hu_int).2 hu_U
  refine hz _ hcl hint (cokernel (Abelian.image.ι (unitPushRestrict F U))) ?_
  intro x hx
  have hπ : Function.Surjective (CategoryTheory.ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom)) :=
    sheaf_epi_stalk_surj _ x
  by_cases hxU : x ∈ U
  · have hf := unit_stalk_surj F U x hxU
    have hfac : (unitPushRestrict F U).hom = (Abelian.factorThruImage (unitPushRestrict F U)).hom ≫ (Abelian.image.ι (unitPushRestrict F U)).hom :=
      (congrArg (fun φ => φ.hom) (Abelian.image.fac (unitPushRestrict F U))).symm
    have hι : Function.Surjective (CategoryTheory.ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom)) := by
      intro g
      obtain ⟨a, ha⟩ := hf g
      refine ⟨CategoryTheory.ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom) a, ?_⟩
      rw [← ha, hfac, Functor.map_comp, CategoryTheory.ConcreteCategory.comp_apply]
    have h0 : (Abelian.image.ι (unitPushRestrict F U)).hom ≫ (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0 :=
      congrArg (fun φ : Abelian.image (unitPushRestrict F U) ⟶ cokernel (Abelian.image.ι (unitPushRestrict F U)) => φ.hom) (cokernel.condition (Abelian.image.ι (unitPushRestrict F U)))
    have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0 := by
      rw [← Functor.map_comp, h0, Functor.map_zero]
    have hzero : ∀ q, CategoryTheory.ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom) q = 0 := by
      intro q
      obtain ⟨g, rfl⟩ := hι q
      have key : CategoryTheory.ConcreteCategory.hom (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom) ≫ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom)) g = 0 := by
        rw [hcomp]
        rfl
      rw [CategoryTheory.ConcreteCategory.comp_apply] at key
      exact key
    exact hzeroB _ _ _ hπ hzero
  · have hxc : x ∉ closure (U : Set X) := fun h => hx ⟨h, hxU⟩
    have hG := pushRestrict_stalk_zero F U x hxc
    have hsub : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1) := AddCommGrpCat.subsingleton_of_isZero hG
    exact hzeroB _ _ _ hπ (fun q => by
      rw [Subsingleton.elim q 0]
      exact map_zero _)
end N5
theorem cokernel_unit_H_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), Subsingleton (Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F U))) (n + 1))
  := @N5.cokernel_unit_H_subsingleton
namespace N2



theorem unit_surjective_on_top : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι), ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), ∃ a : Sheaf.H F (n + 1), Abelian.Ext.comp a (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = x := by
  intro X _ n h2 hz ι 𝔘 hcov F ω x
  -- x maps to 0 in H^{n+1} of the cokernel of the image inclusion
  have hT1 : x.comp (Abelian.Ext.mk₀ (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω))))) (add_zero (n + 1)) = 0 :=
    @Subsingleton.elim _ (cokernel_unit_H_subsingleton n hz F (𝔘 ω)) _ _
  -- lift x to the image I
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) inferInstance inferInstance) x hT1
  -- lift x₁ to F, using H^{n+2} of the kernel of the epi F ↠ I
  have hT : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω)))) (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hT x₁ rfl
    (@Subsingleton.elim _ (h2 (kernel (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))))) _ _)
  refine ⟨y, ?_⟩
  rw [← hx₁, ← hy, Abelian.Ext.comp_assoc _ _ _ (add_zero _) (add_zero 0) (by simp),
    Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
end N2
theorem unit_surjective_on_top : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι), ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), ∃ a : Sheaf.H F (n + 1), Abelian.Ext.comp a (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = x
  := @N2.unit_surjective_on_top
namespace N0






theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hz ι 𝔘 hcov κ F hLeray ω
  have hS : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    obtain ⟨a, ha⟩ := unit_surjective_on_top n h2 hz 𝔘 hcov F ω x
    obtain ⟨c, hc, hca⟩ := hLeray a
    rw [← ha, ← hca]
    exact cech_unit_kills_classes n 𝔘 κ F ω c hc
  exact ⟨fun x y => (hS x).trans (hS y).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
