import Mathlib

/-! No-outline target, team run T09 (framing stage, v7.4, xhigh, stop rule + true record + encouragement): assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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
theorem cechInter_cons {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {m : ℕ} (τ : Fin (m + 1) → ι) : cechInter 𝔘 (Fin.cons ω τ : Fin (m + 2) → ι) = 𝔘 ω ⊓ cechInter 𝔘 τ := by
  apply le_antisymm
  · exact le_inf (iInf_le _ 0) (le_iInf fun i => iInf_le _ i.succ)
  · refine le_iInf fun k => ?_
    cases k using Fin.cases with
    | zero => exact inf_le_left
    | succ i => exact inf_le_right.trans (iInf_le (fun j => 𝔘 (τ j)) i)

theorem Y_le_cons0 {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {m : ℕ} (τ : Fin (m + 1) → ι) : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (m + 2) → ι) ⊓ 𝔘 ω := by
  rw [cechInter_cons]
  exact le_inf (le_inf inf_le_right inf_le_left) inf_le_right

theorem Y_le_cons {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {m : ℕ} (τ : Fin (m + 2) → ι) (k : Fin (m + 2)) : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (τ ∘ k.succAbove) : Fin (m + 2) → ι) ⊓ 𝔘 ω := by
  rw [cechInter_cons]
  exact le_inf (le_inf inf_le_right (inf_le_left.trans (cechInter_le 𝔘 τ k))) inf_le_right

theorem res_comp_G {X : TopCat.{u}} (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (y : G.obj (op C)) : (G.map (homOfLE h1).op).hom ((G.map (homOfLE h2).op).hom y) = (G.map (homOfLE (h1.trans h2)).op).hom y := by
  have e : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op := Subsingleton.elim _ _
  rw [← e, G.map_comp]
  rfl

theorem res_self_G {X : TopCat.{u}} (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A : Opens X} (y : G.obj (op A)) : (G.map (homOfLE (le_refl A)).op).hom y = y := by
  have e : (homOfLE (le_refl A)).op = 𝟙 (op A) := Subsingleton.elim _ _
  rw [e, G.map_id]
  rfl

theorem rr_transport {X : TopCat.{u}} {ι : Type v} (G : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) {m : ℕ} (σ τ : Fin (m + 1) → ι) (e : σ = τ) (A : Opens X) (h1 : A ≤ cechInter 𝔘 σ ⊓ 𝔘 ω) (h2 : A ≤ cechInter 𝔘 τ ⊓ 𝔘 ω) (w : ∀ ν : Fin (m + 1) → ι, G.obj (op (cechInter 𝔘 ν ⊓ 𝔘 ω))) : (G.map (homOfLE h1).op).hom (w σ) = (G.map (homOfLE h2).op).hom (w τ) := by
  subst e
  rfl

theorem cons_comp_succAbove {ι : Type v} {m : ℕ} (ω : ι) (τ : Fin (m + 1) → ι) (k : Fin (m + 1)) : (Fin.cons ω τ : Fin (m + 2) → ι) ∘ (Fin.succ k).succAbove = Fin.cons ω (τ ∘ k.succAbove) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp [Fin.succ_succAbove_succ]

theorem cons_comp_zero {ι : Type v} {m : ℕ} (ω : ι) (τ : Fin (m + 1) → ι) : (Fin.cons ω τ : Fin (m + 2) → ι) ∘ (0 : Fin (m + 2)).succAbove = τ := by
  funext i
  simp

theorem cons_comp_zero_n {ι : Type v} (ω : ι) (n : ℕ) (τ : Fin (n + 2) → ι) : (Fin.cons ω τ : Fin (n + 1 + 2) → ι) ∘ (0 : Fin (n + 1 + 2)).succAbove = τ := by
  funext i
  simp

theorem cons_comp_succ_n {ι : Type v} (ω : ι) (n : ℕ) (τ : Fin (n + 2) → ι) (k : Fin (n + 2)) : (Fin.cons ω τ : Fin (n + 1 + 2) → ι) ∘ (Fin.succ k).succAbove = Fin.cons ω (τ ∘ k.succAbove) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp [Fin.succ_succAbove_succ]

theorem Y_le_cons0_n {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (τ : Fin (n + 2) → ι) : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (n + 1 + 2) → ι) ⊓ 𝔘 ω :=
  Y_le_cons0 𝔘 ω τ

theorem cech_pushRestrict_cocycle_isCoboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (z : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) z = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = z := by
  intro X ι 𝔘 ω n F z hz
  let z' : ∀ σ : Fin (n + 2) → ι, F.1.obj (op (cechInter 𝔘 σ ⊓ 𝔘 ω)) := fun σ => z σ
  have hC : ∀ τ : Fin (n + 2) → ι, z' τ = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (Y_le_cons 𝔘 ω τ k)).op).hom (z' (Fin.cons ω (τ ∘ k.succAbove) : Fin (n + 2) → ι)) := by
    intro τ
    have h0 : ∑ j : Fin (n + 1 + 2), ((-1 : ℤ) ^ (j : ℕ)) • (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 1 + 2) → ι) j))).op).hom (z' ((Fin.cons ω τ : Fin (n + 1 + 2) → ι) ∘ j.succAbove)) = 0 := congrFun hz (Fin.cons ω τ : Fin (n + 1 + 2) → ι)
    rw [Fin.sum_univ_succ] at h0
    have h1 := congrArg (fun y => (F.1.map (homOfLE (Y_le_cons0_n 𝔘 ω n τ)).op).hom y) h0
    simp only [map_add, map_sum, map_zsmul, map_zero] at h1
    have t0 : (F.1.map (homOfLE (Y_le_cons0_n 𝔘 ω n τ)).op).hom ((F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 1 + 2) → ι) 0))).op).hom (z' ((Fin.cons ω τ : Fin (n + 1 + 2) → ι) ∘ (0 : Fin (n + 1 + 2)).succAbove))) = z' τ := by
      rw [res_comp_G F.1]
      exact (rr_transport F.1 𝔘 ω _ τ (cons_comp_zero_n ω n τ) _ _ (le_refl _) z').trans (res_self_G F.1 _)
    have tk : ∀ k : Fin (n + 2), (F.1.map (homOfLE (Y_le_cons0_n 𝔘 ω n τ)).op).hom ((F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω τ : Fin (n + 1 + 2) → ι) (Fin.succ k)))).op).hom (z' ((Fin.cons ω τ : Fin (n + 1 + 2) → ι) ∘ (Fin.succ k).succAbove))) = (F.1.map (homOfLE (Y_le_cons 𝔘 ω τ k)).op).hom (z' (Fin.cons ω (τ ∘ k.succAbove) : Fin (n + 2) → ι)) := by
      intro k
      rw [res_comp_G F.1]
      exact rr_transport F.1 𝔘 ω _ _ (cons_comp_succ_n ω n τ k) _ _ (Y_le_cons 𝔘 ω τ k) z'
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, t0, tk] at h1
    have hneg : ∑ k : Fin (n + 2), ((-1 : ℤ) ^ ((k : ℕ) + 1)) • (F.1.map (homOfLE (Y_le_cons 𝔘 ω τ k)).op).hom (z' (Fin.cons ω (τ ∘ k.succAbove) : Fin (n + 2) → ι)) = -∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (Y_le_cons 𝔘 ω τ k)).op).hom (z' (Fin.cons ω (τ ∘ k.succAbove) : Fin (n + 2) → ι)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, mul_neg, mul_one, neg_smul]
    rw [hneg] at h1
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h1)
  refine ⟨fun σ => (F.1.map (homOfLE (Y_le_cons0 𝔘 ω σ)).op).hom (z' (Fin.cons ω σ : Fin (n + 2) → ι)), ?_⟩
  funext τ
  change _ = z' τ
  rw [hC τ]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  show (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k))).op).hom ((F.1.map (homOfLE (Y_le_cons0 𝔘 ω (τ ∘ k.succAbove))).op).hom (z' (Fin.cons ω (τ ∘ k.succAbove) : Fin (n + 2) → ι))) = (F.1.map (homOfLE (Y_le_cons 𝔘 ω τ k)).op).hom (z' (Fin.cons ω (τ ∘ k.succAbove) : Fin (n + 2) → ι))
  rw [res_comp_G F.1]
end N1
theorem cech_pushRestrict_cocycle_isCoboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (z : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) z = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = z
  := @N1.cech_pushRestrict_cocycle_isCoboundary
namespace N2
theorem image_stalk_epi_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom) := by
  intro X F U x hxU
  have res_id : ∀ (A B : Opens X) (h1 : A ≤ B) (h2 : B ≤ A) (y : F.1.obj (op A)), (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom y) = y := by
    intro A B h1 h2 y
    have h : (homOfLE h2).op ≫ (homOfLE h1).op = 𝟙 _ := Subsingleton.elim _ _
    have e1 : (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom y) = (F.1.map ((homOfLE h2).op ≫ (homOfLE h1).op)).hom y := by
      rw [Functor.map_comp]
      rfl
    rw [e1, h, F.1.map_id]
    rfl
  have hsurj : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
    intro a
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
    have hxW : x ∈ V ⊓ U := ⟨hxV, hxU⟩
    have hWW : V ⊓ U ≤ (V ⊓ U) ⊓ U := le_inf le_rfl inf_le_right
    have hgr := TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxW
    have hg : (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hxW).hom (((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op).hom s) = (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV).hom s :=
      ConcreteCategory.congr_hom hgr s
    refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW ((F.1.map (homOfLE hWW).op).hom (((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op).hom s)), ?_⟩
    rw [← hg, TopCat.Presheaf.stalkFunctor_map_germ_apply]
    congr 1
    exact res_id _ _ inf_le_left hWW _
  have hfac : Abelian.factorThruImage (unitPushRestrict F U) ≫ Abelian.image.ι (unitPushRestrict F U) = unitPushRestrict F U := Abelian.image.fac _
  have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom := by
    rw [← Functor.map_comp]
    exact congrArg (fun f => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) hfac.symm
  have hsurjm : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom) := by
    intro c
    obtain ⟨b, hb⟩ := hsurj c
    exact ⟨(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom b, by rw [← hb, hcomp]; rfl⟩
  exact ConcreteCategory.epi_of_surjective _ hsurjm
end N2
theorem image_stalk_epi_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom)
  := @N2.image_stalk_epi_of_mem
namespace N3
theorem pushRestrict_stalk_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ interior ((U : Set X)ᶜ) → IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1) := by
  intro X F U x hx
  have hsub : ∀ a : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1, a = 0 := by
    intro a
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
    let W : Opens X := ⟨interior ((U : Set X)ᶜ), isOpen_interior⟩ ⊓ V
    have hxW : x ∈ W := ⟨hx, hxV⟩
    have hWU : W ⊓ U = ⊥ := by
      refine eq_bot_iff.2 fun y hy => ?_
      exact absurd hy.2 (interior_subset hy.1.1)
    have hz : IsZero ((pushRestrict F U).1.obj (op W)) := by
      show IsZero (F.1.obj (op (W ⊓ U)))
      rw [hWU]
      exact (TopCat.Sheaf.isTerminalOfEmpty F).isZero
    have hsubW := AddCommGrpCat.subsingleton_of_isZero hz
    have hs : (pushRestrict F U).1.map (homOfLE (inf_le_right : W ≤ V)).op s = 0 :=
      Subsingleton.elim _ _
    have key : (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV) s = (TopCat.Presheaf.germ (pushRestrict F U).1 W x hxW) ((pushRestrict F U).1.map (homOfLE (inf_le_right : W ≤ V)).op s) := by
      rw [← TopCat.Presheaf.germ_res]
      rfl
    rw [key, hs]
    exact map_zero _
  have hsubS : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1) := ⟨fun a b => (hsub a).trans (hsub b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N3
theorem pushRestrict_stalk_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ interior ((U : Set X)ᶜ) → IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1)
  := @N3.pushRestrict_stalk_isZero
namespace N4
theorem stalk_cokernel_isZero : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (m : A ⟶ B) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map m.hom) → IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel m).1) := by
  intro X A B m x hm
  have hπloc : TopCat.Presheaf.IsLocallySurjective (cokernel.π m).hom := (TopCat.Sheaf.isLocallySurjective_iff_epi (cokernel.π m)).2 inferInstance
  have hπs := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).1 hπloc x
  have hms := (AddCommGrpCat.epi_iff_surjective _).1 hm
  have hcond : m.hom ≫ (cokernel.π m).hom = 0 := congrArg (fun f => f.hom) (cokernel.condition m)
  have hzero : ∀ b : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj B.1, (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π m).hom)) b = 0 := by
    intro b
    obtain ⟨a, rfl⟩ := hms b
    have h1 : (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π m).hom)) ((ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map m.hom)) a) = (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (m.hom ≫ (cokernel.π m).hom))) a := by
      rw [Functor.map_comp]
      rfl
    rw [h1, hcond, Functor.map_zero]
    rfl
  have hsub : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel m).1) := ⟨fun c d => by
    obtain ⟨b, hb⟩ := hπs c
    obtain ⟨b', hb'⟩ := hπs d
    rw [← hb, ← hb', hzero b, hzero b']⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N4
theorem stalk_cokernel_isZero : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (m : A ⟶ B) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map m.hom) → IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel m).1)
  := @N4.stalk_cokernel_isZero
namespace N5
theorem cechD_cechMap : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  intro X ι F G f 𝔘 p c
  have nat : ∀ {V W : (Opens X)ᵒᵖ} (h : V ⟶ W) (x : F.obj V), (G.map h).hom ((f.app V).hom x) = (f.app W).hom ((F.map h).hom x) := by
    intro V W h x
    exact (ConcreteCategory.congr_hom (f.naturality h) x).symm
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nat]
end N5
theorem cechD_cechMap : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c)
  := @N5.cechD_cechMap
namespace N6
theorem cechMap_zero : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ), cechMap f 𝔘 p 0 = 0 := by
  intro X ι F G f 𝔘 p
  funext σ
  exact map_zero _
end N6
theorem cechMap_zero : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ), cechMap f 𝔘 p 0 = 0
  := @N6.cechMap_zero
namespace N7
theorem ext_comp_mk0_comp_mk0 : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A P Q R : TopCat.Sheaf AddCommGrpCat.{u} X} {k : ℕ} (α : Abelian.Ext A P k) (f : P ⟶ Q) (g : Q ⟶ R), (α.comp (Abelian.Ext.mk₀ f) (add_zero k)).comp (Abelian.Ext.mk₀ g) (add_zero k) = α.comp (Abelian.Ext.mk₀ (f ≫ g)) (add_zero k) := by
  intro X _ A P Q R k α f g
  rw [Abelian.Ext.comp_assoc α (Abelian.Ext.mk₀ f) (Abelian.Ext.mk₀ g) (add_zero k) (add_zero 0) (by simp)]
  rw [Abelian.Ext.mk₀_comp_mk₀]
end N7
theorem ext_comp_mk0_comp_mk0 : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A P Q R : TopCat.Sheaf AddCommGrpCat.{u} X} {k : ℕ} (α : Abelian.Ext A P k) (f : P ⟶ Q) (g : Q ⟶ R), (α.comp (Abelian.Ext.mk₀ f) (add_zero k)).comp (Abelian.Ext.mk₀ g) (add_zero k) = α.comp (Abelian.Ext.mk₀ (f ≫ g)) (add_zero k)
  := @N7.ext_comp_mk0_comp_mk0
namespace N0





















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hA hB ι 𝔘 hcov κ F hLeray ω
  -- Factor the unit F ⟶ G as F ↠ I ↪ G, with I = image.
  have hfac : Abelian.factorThruImage (unitPushRestrict F (𝔘 ω)) ≫ Abelian.image.ι (unitPushRestrict F (𝔘 ω)) = unitPushRestrict F (𝔘 ω) := Abelian.image.fac _
  -- 0 → ker → F → I → 0 and 0 → I → G → coker → 0 are short exact.
  have hS1 : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω)))) (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  have hS2 : (ShortComplex.mk (Abelian.image.ι (unitPushRestrict F (𝔘 ω))) (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  -- Z = complement of U = 𝔘 ω, Y = Z \ interior Z is closed with empty interior.
  have hZc : IsClosed (((𝔘 ω : Opens X) : Set X)ᶜ) := (𝔘 ω).isOpen.isClosed_compl
  have hYc : IsClosed ((((𝔘 ω : Opens X) : Set X)ᶜ) \ interior (((𝔘 ω : Opens X) : Set X)ᶜ)) :=
    hZc.sdiff isOpen_interior
  have hYi : interior ((((𝔘 ω : Opens X) : Set X)ᶜ) \ interior (((𝔘 ω : Opens X) : Set X)ᶜ)) = ∅ := by
    ext x
    constructor
    · intro hx
      exact ((interior_subset hx).2 (interior_mono Set.diff_subset hx)).elim
    · intro hx
      exact hx.elim
  -- The cokernel C of I ↪ G has zero stalks off Y.
  have hCst : ∀ x ∉ ((((𝔘 ω : Opens X) : Set X)ᶜ) \ interior (((𝔘 ω : Opens X) : Set X)ᶜ)),
      IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))).1) := by
    intro x hx
    apply stalk_cokernel_isZero
    by_cases hxU : x ∈ ((𝔘 ω : Opens X) : Set X)
    · exact image_stalk_epi_of_mem F (𝔘 ω) x hxU
    · have hxint : x ∈ interior (((𝔘 ω : Opens X) : Set X)ᶜ) := by
        by_contra h
        exact hx ⟨hxU, h⟩
      exact ⟨fun g h _ => (pushRestrict_stalk_isZero F (𝔘 ω) x hxint).eq_of_src g h⟩
  -- Every Čech class of G in degree n+1 is killed by κ (contraction plus map_coboundary).
  have key0 : ∀ (z : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hz : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) z = 0), κ.map (pushRestrict F (𝔘 ω)) z hz = 0 := by
    intro z hz
    obtain ⟨b, rfl⟩ := cech_pushRestrict_cocycle_isCoboundary 𝔘 ω n F z hz
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b hz
  refine ⟨fun x y => ?_⟩
  have hx0 : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    have hC : Subsingleton (Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (n + 1)) :=
      hB _ hYc hYi (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) hCst
    obtain ⟨x1, hx1⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 x (@Subsingleton.elim _ hC _ _)
    obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 x1 (rfl : n + 1 + 1 = n + 2) (@Subsingleton.elim _ (hA (kernel (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))))) _ _)
    have hxe : x2.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = x := by
      rw [← hx1, ← hx2, ext_comp_mk0_comp_mk0, hfac]
    obtain ⟨c, hc, hκ⟩ := hLeray x2
    have hz : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [cechD_cechMap, hc, cechMap_zero]
    have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hz
    rw [← hxe, ← hκ, ← hnat]
    exact key0 _ _
  exact (hx0 x).trans (hx0 y).symm
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
