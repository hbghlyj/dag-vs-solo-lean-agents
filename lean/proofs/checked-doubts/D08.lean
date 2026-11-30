import Mathlib

/-! No-outline target, checked-doubts comparison, run D08, with checked doubts (v9: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem D08y_nat_apply {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) {A B : Opens X} (h : A ≤ B) (x : F.obj (op B)) :
    (f.app (op A)).hom ((F.map (homOfLE h).op).hom x) = (G.map (homOfLE h).op).hom ((f.app (op B)).hom x) := by
  simp

theorem D08z_cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0 := by
  intro X ι F G f 𝔘 p c hc
  funext σ
  have h1 : cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) σ = (f.hom.app (op (cechInter 𝔘 σ))).hom (cechD F.1 𝔘 (p + 1) c σ) := by
    simp only [cechD, cechMap, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [D08y_nat_apply]
  have h2 : cechD F.1 𝔘 (p + 1) c σ = 0 := congrFun hc σ
  rw [h1, h2]
  exact map_zero _
end N1
theorem D08z_cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0
  := @N1.D08z_cechMap_cocycle
namespace N2
theorem D08z_contract : ∀ {X : TopCat.{u}} {ι : Type v} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c = 0), κ.map (pushRestrict F (𝔘 ω)) c hc = 0 := by
  intro X ι _ 𝔘 ω n κ F c hc
  have hA : ∀ (m : ℕ) (σ : Fin (m + 1) → ι),
      cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (m + 2) → ι) ⊓ 𝔘 ω := by
    intro m σ
    refine le_inf ?_ inf_le_right
    unfold cechInter
    refine le_iInf fun k => ?_
    cases k using Fin.cases with
    | zero => exact inf_le_right
    | succ j => exact inf_le_left.trans (iInf_le (fun k => 𝔘 (σ k)) j)
  have key : ∀ (A B : Opens X) (h1 : A ≤ B) (h2 : B ≤ A) (x : F.1.obj (op B)),
      (F.1.map (homOfLE h2).op).hom ((F.1.map (homOfLE h1).op).hom x) = x := by
    intro A B h1 h2 x
    have hAB : A = B := le_antisymm h1 h2
    subst hAB
    have e2 : (F.1.map (homOfLE h1).op ≫ F.1.map (homOfLE h2).op) = 𝟙 (F.1.obj (op A)) := by
      rw [← F.1.map_comp, Subsingleton.elim ((homOfLE h1).op ≫ (homOfLE h2).op) (𝟙 (op A)), F.1.map_id]
    exact congrArg (fun φ => φ.hom x) e2
  suffices hcb : ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b by
    obtain ⟨b, rfl⟩ := hcb
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b hc
  have rest : ∀ (A B C : Opens X) (hBA : B ≤ A) (hCB : C ≤ B) (hCA : C ≤ A) (x : F.1.obj (op A)),
      (F.1.map (homOfLE hCB).op).hom ((F.1.map (homOfLE hBA).op).hom x) = (F.1.map (homOfLE hCA).op).hom x := by
    intro A B C hBA hCB hCA x
    have e : (F.1.map (homOfLE hBA).op ≫ F.1.map (homOfLE hCB).op) = F.1.map (homOfLE hCA).op := by
      rw [← F.1.map_comp]
      exact congrArg _ (Subsingleton.elim _ _)
    exact congrArg (fun φ => φ.hom x) e
  have idr : ∀ (A : Opens X) (p : A ≤ A) (x : F.1.obj (op A)), (F.1.map (homOfLE p).op).hom x = x := by
    intro A p x
    rw [Subsingleton.elim (homOfLE p) (𝟙 A), op_id, F.1.map_id]
    rfl
  have trans : ∀ (t t' : Fin (n + 2) → ι), t = t' → ∀ (Z : Opens X)
      (p1 : Z ≤ cechInter 𝔘 t ⊓ 𝔘 ω) (p2 : Z ≤ cechInter 𝔘 t' ⊓ 𝔘 ω),
      (F.1.map (homOfLE p1).op).hom (c t) = (F.1.map (homOfLE p2).op).hom (c t') := by
    intro t t' h Z p1 p2
    subst h
    rfl
  refine ⟨fun τ => (F.1.map (homOfLE (hA n τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hsum := congrFun hc (Fin.cons ω σ)
  simp only [cechD, Pi.zero_apply] at hsum ⊢
  rw [Fin.sum_univ_succ] at hsum
  have hT := congrArg (fun x => (F.1.map (homOfLE (hA (n + 1) σ)).op).hom x) hsum
  simp only [map_add, map_sum, map_zsmul, map_zero, Pi.zero_apply, Fin.val_succ, Fin.val_zero, pow_zero, one_zsmul] at hT
  have hτ0 : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext i
    simp [Fin.succAbove_zero]
  have hL : ∀ j : Fin (n + 2), (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ j).succAbove
      = Fin.cons ω (σ ∘ j.succAbove) := by
    intro j
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Fin.succ_succAbove_zero]
    · simp [Fin.succ_succAbove_succ]
  have alg : ∀ (M : Type u) [AddCommGroup M] (m : ℕ) (a : M) (y : Fin m → M),
      a + ∑ j : Fin m, ((-1 : ℤ) ^ ((j : ℕ) + 1)) • y j = 0 →
        a = ∑ j : Fin m, ((-1 : ℤ) ^ (j : ℕ)) • y j := by
    intro M _ m a y h
    rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, mul_neg_one, neg_zsmul, neg_neg]
  let T : (pushRestrict F (𝔘 ω)).1.obj (op (cechInter 𝔘 (Fin.cons ω σ))) →+
      (pushRestrict F (𝔘 ω)).1.obj (op (cechInter 𝔘 σ)) :=
    (F.1.map (homOfLE (hA (n + 1) σ)).op).hom
  have h0 : T (((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
      (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove))) = c σ := by
    have P0 : cechInter 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) ⊓ 𝔘 ω ≤
        cechInter 𝔘 ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove) ⊓ 𝔘 ω :=
      inf_le_inf_right _ (cechInter_le 𝔘 (Fin.cons ω σ) 0)
    have hCA : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove) ⊓ 𝔘 ω :=
      le_of_eq (by rw [hτ0])
    exact (rest _ _ _ P0 (hA (n + 1) σ) hCA _).trans ((trans _ _ hτ0 _ hCA le_rfl).trans (idr _ le_rfl _))
  have hj : ∀ j : Fin (n + 2),
      T (((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j))).op).hom
          (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ j).succAbove)))
      = ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ j)).op).hom
          ((F.1.map (homOfLE (hA n (σ ∘ j.succAbove))).op).hom (c (Fin.cons ω (σ ∘ j.succAbove)))) := by
    intro j
    have P1 : cechInter 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) ⊓ 𝔘 ω ≤
        cechInter 𝔘 ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ j).succAbove) ⊓ 𝔘 ω :=
      inf_le_inf_right _ (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j))
    have Q : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (σ ∘ j.succAbove) ⊓ 𝔘 ω :=
      inf_le_inf_right _ (cechInter_le 𝔘 σ j)
    have hR : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ j.succAbove) : Fin (n + 2) → ι) ⊓ 𝔘 ω :=
      Q.trans (hA n (σ ∘ j.succAbove))
    have hL' : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ j).succAbove) ⊓ 𝔘 ω :=
      (hA (n + 1) σ).trans P1
    exact (rest _ _ _ P1 (hA (n + 1) σ) hL' _).trans
      ((trans _ _ (hL j) _ hL' hR).trans (rest _ _ _ (hA n (σ ∘ j.succAbove)) Q hR _).symm)
  refine alg _ _ _ _ ?_
  have hT := congrArg T hsum
  simp only [map_add, map_sum, map_zsmul, map_zero, Pi.zero_apply, Fin.val_succ, Fin.val_zero, pow_zero, one_zsmul] at hT
  have h00 : T ((0 : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 2)) (Fin.cons ω σ)) = 0 := map_zero T
  simp only [h0, hj] at hT
  rw [h00] at hT
  exact hT
end N2
theorem D08z_contract : ∀ {X : TopCat.{u}} {ι : Type v} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c = 0), κ.map (pushRestrict F (𝔘 ω)) c hc = 0
  := @N2.D08z_contract
namespace N3
theorem D08z_Z_closed : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) \ (U : Set X)) := by
  intro X U
  exact isClosed_closure.sdiff U.isOpen
end N3
theorem D08z_Z_closed : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) \ (U : Set X))
  := @N3.D08z_Z_closed
namespace N4
theorem D08z_Z_interior : ∀ {X : TopCat.{u}} (U : Opens X), interior (closure (U : Set X) \ (U : Set X)) = ∅ := by
  intro X U
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hW := interior_subset hx
  obtain ⟨y, hyo, hyU⟩ := mem_closure_iff.1 hW.1 _ isOpen_interior hx
  exact (interior_subset hyo).2 hyU
end N4
theorem D08z_Z_interior : ∀ {X : TopCat.{u}} (U : Opens X), interior (closure (U : Set X) \ (U : Set X)) = ∅
  := @N4.D08z_Z_interior
namespace N11
theorem D08z_cokernel_locally_surjective : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (V : Opens X) (q : (cokernel f).1.obj (op V)) (x : X), x ∈ V → ∃ (W : Opens X) (hxW : x ∈ W) (hWV : W ≤ V) (s : G.1.obj (op W)), (cokernel.π f).hom.app (op W) s = (cokernel f).1.map (homOfLE hWV).op q := by
  intro X F G f V q x hxV
  have hloc : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (cokernel.π f).hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi (cokernel.π f)).mpr inferInstance
  have hmem := hloc.imageSieve_mem q
  obtain ⟨W, i, hi, hxW⟩ := (Opens.mem_grothendieckTopology X).1 hmem x hxV
  obtain ⟨t, ht⟩ := hi
  exact ⟨W, hxW, leOfHom i, t, ht⟩
end N11
theorem D08z_cokernel_locally_surjective : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (V : Opens X) (q : (cokernel f).1.obj (op V)) (x : X), x ∈ V → ∃ (W : Opens X) (hxW : x ∈ W) (hWV : W ≤ V) (s : G.1.obj (op W)), (cokernel.π f).hom.app (op W) s = (cokernel f).1.map (homOfLE hWV).op q
  := @N11.D08z_cokernel_locally_surjective
namespace N10



theorem D08w_cokernel_proj_stalk_epi : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X), Epi ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f)) := by
  intro X F G f x
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, hxV, q, rfl⟩ := TopCat.Presheaf.germ_exist (cokernel f).1 t
  obtain ⟨W, hxW, hWV, s, hs⟩ := D08z_cokernel_locally_surjective f V q x hxV
  refine ⟨TopCat.Presheaf.germ G.1 W x hxW s, ?_⟩
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hs]
  exact TopCat.Presheaf.germ_res_apply _ (homOfLE hWV) x hxW q
end N10
theorem D08w_cokernel_proj_stalk_epi : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X),
    Epi ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f))
  := @N10.D08w_cokernel_proj_stalk_epi
namespace N7




theorem D08w_coker_stalk_zero_of_epi : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X),
    Epi ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f) →
    IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) := by
  intro X F G f x hf
  have hc := D08w_cokernel_proj_stalk_epi f x
  have hcf : (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (f ≫ cokernel.π f) = 0 := by
    rw [cokernel.condition, Functor.map_zero]
  rw [Functor.map_comp] at hcf
  have h0 : (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f) = 0 := by
    apply (cancel_epi ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f)).1
    rw [hcf, Limits.comp_zero]
  apply (IsZero.iff_id_eq_zero ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel f))).mpr
  apply (cancel_epi ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f))).1
  rw [Category.comp_id, Limits.comp_zero]
  exact h0
end N7
theorem D08w_coker_stalk_zero_of_epi : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X),
    Epi ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f) →
    IsZero (TopCat.Presheaf.stalk (cokernel f).1 x)
  := @N7.D08w_coker_stalk_zero_of_epi
namespace N8
theorem D08w_unit_stalk_epi_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ (U : Set X) → Epi ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U)) := by
  intro X F U x hx
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 t
  refine ⟨(TopCat.Presheaf.germ F.1 (V ⊓ U) x ⟨hxV, hx⟩) s, ?_⟩
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact TopCat.Presheaf.germ_res_apply _ (homOfLE inf_le_left) x _ s
end N8
theorem D08w_unit_stalk_epi_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∈ (U : Set X) →
    Epi ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U))
  := @N8.D08w_unit_stalk_epi_of_mem
namespace N9
theorem D08y_bot_mem {X : TopCat.{u}} : (⊥ : Sieve (⊥ : Opens X)) ∈ (Opens.grothendieckTopology X) ⊥ := by
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  exact hx.elim

theorem D08y_bot_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    IsZero (F.1.obj (op (⊥ : Opens X))) :=
  (CategoryTheory.Sheaf.isTerminalOfBotCover F ⊥ D08y_bot_mem).isZero

theorem D08y_epi_of_zero_tgt {A B : AddCommGrpCat.{u}} (f : A ⟶ B) (hB : IsZero B) : Epi f :=
  ⟨fun g h _ => hB.eq_of_src g h⟩

theorem D08y_stalk_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hx : x ∉ closure (U : Set X)) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1) := by
  have hzero : ∀ t : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1), t = 0 := by
    intro t
    obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
    let W : Opens X := ⟨(V : Set X) ∩ (closure (U : Set X))ᶜ, V.isOpen.inter isClosed_closure.isOpen_compl⟩
    have hWV : W ≤ V := fun _ hy => hy.1
    have hxW : x ∈ W := ⟨hxV, hx⟩
    have hbot : W ⊓ U = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      exact (hy.1.2 (subset_closure hy.2)).elim
    have hsub : IsZero ((pushRestrict F U).1.obj (op W)) := by
      show IsZero (F.1.obj (op (W ⊓ U)))
      rw [hbot]
      exact D08y_bot_zero F
    haveI := AddCommGrpCat.subsingleton_of_isZero hsub
    have hg := TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE hWV) x hxW
    have key := ConcreteCategory.congr_hom hg s
    rw [ConcreteCategory.comp_apply] at key
    rw [← hs, ← key, Subsingleton.elim ((pushRestrict F U).1.map (homOfLE hWV).op s) 0, map_zero]
    rfl
  haveI : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1) :=
    ⟨fun a b => by rw [hzero a, hzero b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

theorem D08w_unit_stalk_epi_of_not_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → Epi ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U)) := by
  intro X F U x hx
  exact D08y_epi_of_zero_tgt _ (D08y_stalk_zero F U x hx)
end N9
theorem D08w_unit_stalk_epi_of_not_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) →
    Epi ((TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U))
  := @N9.D08w_unit_stalk_epi_of_not_closure
namespace N5















theorem D08z_coker_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) \ (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  by_cases hU : x ∈ (U : Set X)
  · exact D08w_coker_stalk_zero_of_epi _ x (D08w_unit_stalk_epi_of_mem F U x hU)
  · have hc : x ∉ closure (U : Set X) := fun h => hx ⟨h, hU⟩
    exact D08w_coker_stalk_zero_of_epi _ x (D08w_unit_stalk_epi_of_not_closure F U x hc)
end N5
theorem D08z_coker_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) \ (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N5.D08z_coker_stalk
namespace N6
theorem D08z_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), (∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) → Subsingleton (Sheaf.H (cokernel η) (n + 1)) → ∀ (y : Sheaf.H G (n + 1)), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _) = y := by
  intro X _ n F G η hHigh hCok y
  have hS2 : (ShortComplex.mk (Abelian.image.ι η) (cokernel.π η) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π η)) inferInstance inferInstance
  have hS1 : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage η)) (Abelian.factorThruImage η) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (Abelian.factorThruImage η)) inferInstance inferInstance
  obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 y (Subsingleton.elim _ _)
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 z rfl (Subsingleton.elim _ _)
  refine ⟨x, ?_⟩
  have hfac : Abelian.factorThruImage η ≫ Abelian.image.ι η = η := Abelian.image.fac η
  calc Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _)
      = Abelian.Ext.comp x (Abelian.Ext.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage η)) (Abelian.Ext.mk₀ (Abelian.image.ι η)) (add_zero _)) (add_zero _) := by
        rw [Abelian.Ext.mk₀_comp_mk₀, hfac]
    _ = Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ (Abelian.factorThruImage η)) (add_zero _)) (Abelian.Ext.mk₀ (Abelian.image.ι η)) (add_zero _) :=
        (Abelian.Ext.comp_assoc _ _ _ (add_zero _) (add_zero _) (by omega)).symm
    _ = y := by rw [hx, hz]
end N6
theorem D08z_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), (∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) → Subsingleton (Sheaf.H (cokernel η) (n + 1)) → ∀ (y : Sheaf.H G (n + 1)), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _) = y
  := @N6.D08z_ext_surj
namespace N0


















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hHigh hZ ι 𝔘 hcov κ F hLeray ω
  have hCok : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hZ _ (D08z_Z_closed (𝔘 ω)) (D08z_Z_interior (𝔘 ω)) _ (fun x hx => D08z_coker_stalk F (𝔘 ω) x hx)
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := D08z_ext_surj n (unitPushRestrict F (𝔘 ω)) hHigh hCok y
    obtain ⟨c, hc, rfl⟩ := hLeray x
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc (D08z_cechMap_cocycle (unitPushRestrict F (𝔘 ω)) 𝔘 n c hc)]
    exact D08z_contract 𝔘 ω n κ F _ _
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
