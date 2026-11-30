import Mathlib

/-! No-outline target, checked-doubts comparison, run B06, control (v7.4.2: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem lem_cech_natural : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G) (c : CechCochain F.1 𝔘 p), cechD G.1 𝔘 p (cechMap η.hom 𝔘 p c) = cechMap η.hom 𝔘 (p + 1) (cechD F.1 𝔘 p c) := by
  intro X ι 𝔘 p F G η c
  funext σ
  have key : ∀ (V W : (Opens X)ᵒᵖ) (f : V ⟶ W) (x : F.1.obj V),
      (G.1.map f).hom ((η.hom.app V).hom x) = (η.hom.app W).hom ((F.1.map f).hom x) := by
    intro V W f x
    exact (ConcreteCategory.congr_hom (η.hom.naturality f).symm x)
  simp only [cechD, cechMap, map_sum, map_zsmul, key]
end N3
theorem lem_cech_natural : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G) (c : CechCochain F.1 𝔘 p), cechD G.1 𝔘 p (cechMap η.hom 𝔘 p c) = cechMap η.hom 𝔘 (p + 1) (cechD F.1 𝔘 p c)
  := @N3.lem_cech_natural
namespace N4
theorem lem_cech_map_zero : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G), cechMap η.hom 𝔘 p 0 = 0 := by
  intro X ι 𝔘 p F G η
  unfold cechMap
  funext σ
  exact map_zero _
end N4
theorem lem_cech_map_zero : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G), cechMap η.hom 𝔘 p 0 = 0
  := @N4.lem_cech_map_zero
namespace N6
theorem lem_cons_inter : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (q : ℕ) (τ : Fin (q + 1) → ι), cechInter 𝔘 (Fin.cons ω τ : Fin (q + 2) → ι) = cechInter 𝔘 τ ⊓ 𝔘 ω := by
  intro X ι 𝔘 ω q τ
  have h1 : cechInter 𝔘 (Fin.cons ω τ : Fin (q + 2) → ι) ≤ cechInter 𝔘 τ :=
    le_iInf fun k => (iInf_le (fun j : Fin (q + 2) => 𝔘 ((Fin.cons ω τ : Fin (q + 2) → ι) j)) k.succ : _)
  have h2 : cechInter 𝔘 (Fin.cons ω τ : Fin (q + 2) → ι) ≤ 𝔘 ω :=
    (iInf_le (fun j : Fin (q + 2) => 𝔘 ((Fin.cons ω τ : Fin (q + 2) → ι) j)) 0 : _)
  refine le_antisymm (le_inf h1 h2) ?_
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · exact inf_le_right
  · exact inf_le_left.trans (iInf_le (fun j => 𝔘 (τ j)) j)
end N6
theorem lem_cons_inter : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (q : ℕ) (τ : Fin (q + 1) → ι), cechInter 𝔘 (Fin.cons ω τ : Fin (q + 2) → ι) = cechInter 𝔘 τ ⊓ 𝔘 ω
  := @N6.lem_cons_inter
namespace N7
theorem lem_homotopy_identity : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → ∀ (hh1 : ∀ τ : Fin (p + 1) → ι, cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι) = cechInter 𝔘 τ ⊓ 𝔘 ω), (∀ σ : Fin (p + 2) → ι, cechInter 𝔘 (Fin.cons ω σ : Fin (p + 3) → ι) = cechInter 𝔘 σ ⊓ 𝔘 ω) → ∀ σ : Fin (p + 2) → ι, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p (fun τ => F.1.map (homOfLE (le_of_eq (hh1 τ).symm)).op (c (Fin.cons ω τ : Fin (p + 2) → ι))) σ = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c σ := by
  intro X ι 𝔘 ω p F c hc hh1 hh2 σ
  have comp : ∀ (A B C : Opens X) (g : A ≤ B) (h : B ≤ C) (x : F.1.obj (op C)),
      (F.1.map (homOfLE g).op).hom ((F.1.map (homOfLE h).op).hom x)
        = (F.1.map (homOfLE (g.trans h)).op).hom x := by
    intro A B C g h x
    show ((F.1.map (homOfLE h).op) ≫ (F.1.map (homOfLE g).op)).hom x = _
    rw [← F.1.map_comp]
    rfl
  have transport : ∀ (A : Opens X) (t t' : Fin (p + 2) → ι) (h : t = t')
      (hA : A ≤ cechInter 𝔘 t) (hA' : A ≤ cechInter 𝔘 t'),
      (F.1.map (homOfLE hA).op).hom (c t) = (F.1.map (homOfLE hA').op).hom (c t') := by
    intro A t t' h hA hA'
    subst h
    rfl
  have hcyc := congrFun hc (Fin.cons ω σ : Fin (p + 3) → ι)
  simp only [cechD, Pi.zero_apply] at hcyc
  rw [Fin.sum_univ_succ] at hcyc
  simp only [Fin.val_zero, pow_zero, one_zsmul] at hcyc
  have hterm : ∀ j : Fin (p + 2),
      ((-1 : ℤ) ^ ((Fin.succ j : Fin (p + 3)) : ℕ)) •
        (F.1.map (homOfLE (le_of_eq (hh2 σ).symm)).op).hom
          ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (p + 3) → ι) (Fin.succ j))).op).hom
            (c ((Fin.cons ω σ : Fin (p + 3) → ι) ∘ (Fin.succ j).succAbove)))
      = -(((-1 : ℤ) ^ (j : ℕ)) • (((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ j)).op).hom
          ((F.1.map (homOfLE (le_of_eq (hh1 (σ ∘ j.succAbove)).symm)).op).hom
            (c (Fin.cons ω (σ ∘ j.succAbove) : Fin (p + 2) → ι))))) := by
    intro j
    have key : (Fin.cons ω σ : Fin (p + 3) → ι) ∘ (Fin.succ j).succAbove
        = Fin.cons ω (σ ∘ j.succAbove) := by
      funext i
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp [Fin.succ_succAbove_succ]
    have hR : ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ j)).op).hom
        ((F.1.map (homOfLE (le_of_eq (hh1 (σ ∘ j.succAbove)).symm)).op).hom
          (c (Fin.cons ω (σ ∘ j.succAbove) : Fin (p + 2) → ι)))
        = (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)).trans
            (le_of_eq (hh1 (σ ∘ j.succAbove)).symm))).op).hom
          (c (Fin.cons ω (σ ∘ j.succAbove) : Fin (p + 2) → ι)) :=
      comp (cechInter 𝔘 σ ⊓ 𝔘 ω) (cechInter 𝔘 (σ ∘ j.succAbove) ⊓ 𝔘 ω)
        (cechInter 𝔘 (Fin.cons ω (σ ∘ j.succAbove) : Fin (p + 2) → ι))
        (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))
        (le_of_eq (hh1 (σ ∘ j.succAbove)).symm)
        (c (Fin.cons ω (σ ∘ j.succAbove) : Fin (p + 2) → ι))
    rw [transport (cechInter 𝔘 (Fin.cons ω σ : Fin (p + 3) → ι)) _ _ key
      (cechInter_le 𝔘 _ (Fin.succ j))
      ((cechInter_le 𝔘 _ (Fin.succ j)).trans (le_of_eq (congrArg (cechInter 𝔘) key)))]
    rw [comp, hR, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul]
    rfl
  have hT0 : (F.1.map (homOfLE (le_of_eq (hh2 σ).symm)).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (p + 3) → ι) 0)).op).hom
        (c ((Fin.cons ω σ : Fin (p + 3) → ι) ∘ (0 : Fin (p + 3)).succAbove)))
      = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c σ := by
    have k0 : (Fin.cons ω σ : Fin (p + 3) → ι) ∘ (0 : Fin (p + 3)).succAbove = σ := by
      funext i
      simp
    rw [transport (cechInter 𝔘 (Fin.cons ω σ : Fin (p + 3) → ι)) _ _ k0
      (cechInter_le 𝔘 _ 0)
      ((cechInter_le 𝔘 _ 0).trans (le_of_eq (congrArg (cechInter 𝔘) k0)))]
    rw [comp]
    rfl
  have hm := congrArg (fun x => (F.1.map (homOfLE (le_of_eq (hh2 σ).symm)).op).hom x) hcyc
  simp only [map_add, map_sum, map_zsmul] at hm
  simp only [hterm, hT0] at hm
  have e : ∑ x : Fin (p + 2), -(((-1 : ℤ) ^ (x : ℕ)) • (((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ x)).op).hom ((F.1.map (homOfLE (le_of_eq (hh1 (σ ∘ x.succAbove)).symm)).op).hom (c (Fin.cons ω (σ ∘ x.succAbove) : Fin (p + 2) → ι)))))
      = -(∑ x : Fin (p + 2), ((-1 : ℤ) ^ (x : ℕ)) • (((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ x)).op).hom ((F.1.map (homOfLE (le_of_eq (hh1 (σ ∘ x.succAbove)).symm)).op).hom (c (Fin.cons ω (σ ∘ x.succAbove) : Fin (p + 2) → ι))))) :=
    Finset.sum_neg_distrib _
  have hm' := (congrArg (fun z => cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c σ + z) e).symm.trans hm
  have hfinal := (add_neg_eq_zero.mp (hm'.trans (map_zero _))).symm
  unfold cechD
  exact hfinal
end N7
theorem lem_homotopy_identity : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → ∀ (hh1 : ∀ τ : Fin (p + 1) → ι, cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι) = cechInter 𝔘 τ ⊓ 𝔘 ω), (∀ σ : Fin (p + 2) → ι, cechInter 𝔘 (Fin.cons ω σ : Fin (p + 3) → ι) = cechInter 𝔘 σ ⊓ 𝔘 ω) → ∀ σ : Fin (p + 2) → ι, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p (fun τ => F.1.map (homOfLE (le_of_eq (hh1 τ).symm)).op (c (Fin.cons ω τ : Fin (p + 2) → ι))) σ = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c σ
  := @N7.lem_homotopy_identity
namespace N5






theorem lem_cech_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c := by
  intro X ι 𝔘 ω p F c hc
  exact ⟨fun τ => F.1.map (homOfLE (le_of_eq (lem_cons_inter 𝔘 ω p τ).symm)).op (c (Fin.cons ω τ : Fin (p + 2) → ι)), funext (lem_homotopy_identity 𝔘 ω p F c hc (lem_cons_inter 𝔘 ω p) (lem_cons_inter 𝔘 ω (p + 1)))⟩
end N5
theorem lem_cech_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c
  := @N5.lem_cech_homotopy
namespace N1









theorem lem_cech_kills : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ n ι 𝔘 κ F hκ ω x
  obtain ⟨c, hc, rfl⟩ := hκ x
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [lem_cech_natural, hc, lem_cech_map_zero]
  have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
  rw [← hnat]
  obtain ⟨b, hb⟩ := lem_cech_homotopy 𝔘 ω n F c hc
  have key : ∀ (y : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hy : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) y = 0), y = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) y hy = 0 := by
    rintro y hy rfl
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b _
  exact key _ hc' hb.symm
end N1
theorem lem_cech_kills : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N1.lem_cech_kills
namespace N10
theorem cok_stalk_of_epi : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.1) → IsZero (TopCat.Presheaf.stalk (cokernel η).1 x) := by
  intro X F G η x hη
  have hsurj : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).1) := by
    have hlc : TopCat.Presheaf.IsLocallySurjective (cokernel.π η).1 :=
      (TopCat.Sheaf.isLocallySurjective_iff_epi (cokernel.π η)).mpr inferInstance
    exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp hlc x
  have h0 : η.1 ≫ (cokernel.π η).1 = 0 := congrArg (fun f => f.hom) (cokernel.condition η)
  have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.1 ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).1 = 0 := by
    rw [← Functor.map_comp, h0, Functor.map_zero]
  have hzero : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).1 = 0 := by
    rw [← cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.1)]
    rw [hcomp, comp_zero]
  have hsub : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (cokernel η).1) := by
    constructor
    intro a b
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    have ha : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).1 a' = 0 := by
      rw [ConcreteCategory.congr_hom hzero a']
      rfl
    have hb : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).1 b' = 0 := by
      rw [ConcreteCategory.congr_hom hzero b']
      rfl
    rw [ha, hb]
  exact @AddCommGrpCat.isZero_of_subsingleton _ hsub
end N10
theorem cok_stalk_of_epi : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.1) → IsZero (TopCat.Presheaf.stalk (cokernel η).1 x)
  := @N10.cok_stalk_of_epi
namespace N12
theorem sheaf_bot_subsingleton : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X), Subsingleton (F.1.obj (op (⊥ : Opens X))) := by
  intro X F
  have hS : (⊥ : Sieve (⊥ : Opens X)) ∈ (Opens.grothendieckTopology X) (⊥ : Opens X) := by
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    exact absurd hx (by simp)
  have hsep := CategoryTheory.Presheaf.IsSheaf.isSeparated F.property
  constructor
  intro a b
  exact hsep (⊥ : Opens X) (⊥ : Sieve (⊥ : Opens X)) hS a b (fun Y f hf => (show False from hf).elim)
end N12
theorem sheaf_bot_subsingleton : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X), Subsingleton (F.1.obj (op (⊥ : Opens X)))
  := @N12.sheaf_bot_subsingleton
namespace N11



theorem unit_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1) := by
  intro X F U x hx
  rw [AddCommGrpCat.epi_iff_surjective]
  intro s
  obtain ⟨W, hxW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 s
  by_cases hxU : x ∈ (U : Set X)
  · have hxV : x ∈ W ⊓ U := ⟨hxW, hxU⟩
    refine ⟨TopCat.Presheaf.germ F.1 (W ⊓ U) x hxV t, ?_⟩
    have h1 := TopCat.Presheaf.stalkFunctor_map_germ (W ⊓ U) x hxV (unitPushRestrict F U).1
    have h2 := TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : W ⊓ U ≤ W)) x hxV
    have e1 := ConcreteCategory.congr_hom h1 t
    have e2 := ConcreteCategory.congr_hom h2 t
    exact e1.trans e2
  · have hcl : x ∉ closure (U : Set X) := by
      intro h
      apply hx
      refine ⟨h, ?_⟩
      intro hi
      exact hxU (interior_subset hi)
    let V' : Opens X := W ⊓ ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    have hxV' : x ∈ V' := ⟨hxW, hcl⟩
    have hbot : V' ⊓ U = ⊥ := by
      apply TopologicalSpace.Opens.ext
      rw [Opens.coe_bot, Set.eq_empty_iff_forall_notMem]
      rintro y ⟨⟨_, hyc⟩, hyU⟩
      exact hyc (subset_closure hyU)
    have : Subsingleton ((pushRestrict F U).1.obj (op V')) := by
      show Subsingleton (F.1.obj (op (V' ⊓ U)))
      rw [hbot]
      exact sheaf_bot_subsingleton F
    refine ⟨0, ?_⟩
    rw [map_zero]
    have h2 := TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V' ≤ W)) x hxV'
    have hz : (pushRestrict F U).1.map (homOfLE (inf_le_left : V' ≤ W)).op t = 0 :=
      Subsingleton.elim _ _
    have e : (TopCat.Presheaf.germ (pushRestrict F U).1 W x hxW) t
        = (TopCat.Presheaf.germ (pushRestrict F U).1 V' x hxV')
            ((pushRestrict F U).1.map (homOfLE (inf_le_left : V' ≤ W)).op t) :=
      (ConcreteCategory.congr_hom h2 t).symm
    rw [e, hz, map_zero]
    rfl
end N11
theorem unit_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1)
  := @N11.unit_stalk_epi
namespace N8






theorem cok_stalk_off_frontier : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  exact cok_stalk_of_epi (unitPushRestrict F U) x (unit_stalk_epi F U x hx)
end N8
theorem cok_stalk_off_frontier : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N8.cok_stalk_off_frontier
namespace N9
theorem surj_of_les : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → ∀ (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G), Subsingleton (Sheaf.H (cokernel η) (n + 1)) → ∀ y : Sheaf.H G (n + 1), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero (n + 1)) = y := by
  intro X _ n hA F G η hQ y
  have hfac : Abelian.factorThruImage η ≫ Abelian.image.ι η = η := Abelian.image.fac η
  have hzero : Abelian.image.ι η ≫ cokernel.π η = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage η), ← Category.assoc, hfac, cokernel.condition, comp_zero]
  have hex : (ShortComplex.mk (Abelian.image.ι η) (cokernel.π η) hzero).Exact :=
    (ShortComplex.exact_iff_exact_image_ι (ShortComplex.mk η (cokernel.π η) (cokernel.condition η))).mp
      (ShortComplex.exact_cokernel η)
  have hS2 : (ShortComplex.mk (Abelian.image.ι η) (cokernel.π η) hzero).ShortExact :=
    ShortComplex.ShortExact.mk' hex inferInstance inferInstance
  have hS1 : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage η)) (Abelian.factorThruImage η)
      (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  have hy : y.comp (Abelian.Ext.mk₀ (cokernel.π η)) (add_zero (n + 1)) = 0 := Subsingleton.elim _ _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 y hy
  have hK : Subsingleton (Sheaf.H (kernel (Abelian.factorThruImage η)) (n + 2)) := hA _
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 x₁ (rfl : n + 1 + 1 = n + 2)
    (Subsingleton.elim _ _)
  refine ⟨x₂, ?_⟩
  calc x₂.comp (Abelian.Ext.mk₀ η) (add_zero (n + 1))
      = x₂.comp ((Abelian.Ext.mk₀ (Abelian.factorThruImage η)).comp (Abelian.Ext.mk₀ (Abelian.image.ι η))
          (add_zero 0)) (add_zero (n + 1)) := by
        rw [Abelian.Ext.mk₀_comp_mk₀, hfac]
    _ = (x₂.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage η)) (add_zero (n + 1))).comp
          (Abelian.Ext.mk₀ (Abelian.image.ι η)) (add_zero (n + 1)) :=
        (Abelian.Ext.comp_assoc _ _ _ (add_zero (n + 1)) (add_zero 0) (add_zero (n + 1))).symm
    _ = x₁.comp (Abelian.Ext.mk₀ (Abelian.image.ι η)) (add_zero (n + 1)) := by rw [hx₂]
    _ = y := hx₁
end N9
theorem surj_of_les : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → ∀ (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G), Subsingleton (Sheaf.H (cokernel η) (n + 1)) → ∀ y : Sheaf.H G (n + 1), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero (n + 1)) = y
  := @N9.surj_of_les
namespace N2






theorem lem_unit_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (y : Sheaf.H (pushRestrict F U) (n + 1)), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = y := by
  intro X _ n hA hB F U y
  have hint : interior (frontier (U : Set X)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hxcl : x ∈ closure (U : Set X) := frontier_subset_closure (interior_subset hx)
    obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp hxcl (interior (frontier (U : Set X))) isOpen_interior hx
    have hzf : z ∈ frontier (U : Set X) := interior_subset hzV
    exact hzf.2 (by rw [U.isOpen.interior_eq]; exact hzU)
  have hQ : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1)) :=
    hB (frontier (U : Set X)) isClosed_frontier hint (cokernel (unitPushRestrict F U))
      (cok_stalk_off_frontier F U)
  exact surj_of_les n hA F (pushRestrict F U) (unitPushRestrict F U) hQ y
end N2
theorem lem_unit_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (y : Sheaf.H (pushRestrict F U) (n + 1)), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = y
  := @N2.lem_unit_surj
namespace N0






theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hH2 hH1 ι 𝔘 hcov κ F hκ ω
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, hx⟩ := lem_unit_surj n hH2 hH1 F (𝔘 ω) a
  obtain ⟨x', hx'⟩ := lem_unit_surj n hH2 hH1 F (𝔘 ω) b
  rw [← hx, ← hx', lem_cech_kills n 𝔘 κ F hκ ω x, lem_cech_kills n 𝔘 κ F hκ ω x']
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
