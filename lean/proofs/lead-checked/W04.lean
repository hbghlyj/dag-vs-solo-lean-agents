import Mathlib

/-! No-outline target, lead-with-checked-doubts comparison, run W04, without a lead (v9.1: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem zz_restr_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (y : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom y) = (F.map (homOfLE (h1.trans h2)).op).hom y := by
  have e : F.map (homOfLE (h1.trans h2)).op = F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op := by
    rw [← F.map_comp]; rfl
  rw [e]; rfl

theorem zz_pair {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (b : CechCochain F 𝔘 p) (A : Opens X) (s t : ℕ)
    {τ τ' : Fin (p + 1) → ι} (h : A ≤ cechInter 𝔘 τ) (h' : A ≤ cechInter 𝔘 τ')
    (hτ : τ = τ') (hst : (-1 : ℤ) ^ t = -(-1 : ℤ) ^ s) :
    ((-1 : ℤ) ^ s) • (F.map (homOfLE h).op).hom (b τ) + ((-1 : ℤ) ^ t) • (F.map (homOfLE h').op).hom (b τ') = 0 := by
  subst hτ
  rw [hst, neg_smul]
  abel

theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0 := by
  intro X ι F 𝔘 p b
  funext σ
  have hL : cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) σ
      = ∑ x : Fin (p + 3) × Fin (p + 2), ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) •
          (F.map (homOfLE ((cechInter_le 𝔘 σ x.1).trans (cechInter_le 𝔘 (σ ∘ x.1.succAbove) x.2))).op).hom
            (b (σ ∘ (x.1.succAbove ∘ x.2.succAbove))) := by
    rw [Fintype.sum_prod_type]
    simp only [cechD, map_sum, map_zsmul, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [smul_smul, ← pow_add, zz_restr_comp]
    all_goals rfl
  rw [hL]
  refine Finset.sum_involution
    (fun x _ => if h : (x.2 : ℕ) ≥ (x.1 : ℕ) then
        ((⟨(x.2 : ℕ) + 1, by have := x.2.isLt; omega⟩ : Fin (p + 3)),
         (⟨(x.1 : ℕ), by have := x.1.isLt; have := x.2.isLt; omega⟩ : Fin (p + 2)))
      else
        ((⟨(x.2 : ℕ), by have := x.2.isLt; omega⟩ : Fin (p + 3)),
         (⟨(x.1 : ℕ) - 1, by have := x.1.isLt; omega⟩ : Fin (p + 2)))) ?_ ?_ ?_ ?_
  · intro x _
    rcases x with ⟨j, k⟩
    dsimp only
    split_ifs with h
    · exact zz_pair F 𝔘 b _ _ _ _ _
        (by
          funext i
          simp only [Function.comp_apply]
          congr 1
          apply Fin.ext
          simp only [Fin.succAbove]
          split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_mk, Fin.ext_iff] at * <;> omega)
        (by simp only [Fin.val_mk]; ring)
    · exact zz_pair F 𝔘 b _ _ _ _ _
        (by
          funext i
          simp only [Function.comp_apply]
          congr 1
          apply Fin.ext
          simp only [Fin.succAbove]
          split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_mk, Fin.ext_iff] at * <;> omega)
        (by
          simp only [Fin.val_mk]
          rw [show (j : ℕ) + k = ((k : ℕ) + ((j : ℕ) - 1)) + 1 by omega]
          ring)
  · intro x _ _ heq
    rcases x with ⟨j, k⟩
    dsimp only at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_mk] at heq <;> omega
  · intro x _
    exact Finset.mem_univ _
  · intro x _
    rcases x with ⟨j, k⟩
    dsimp only
    split_ifs with h1 <;> (try rename_i h2) <;> (try dsimp only at h2) <;> refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      <;> (try dsimp only) <;> omega
end N1
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p),
    cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0
  := @N1.cechD_cechD
namespace N2
theorem W04y_le_cons {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) (ω : ι) {p : ℕ}
    (τ : Fin (p + 1) → ι) :
    cechInter U τ ⊓ U ω ≤ cechInter U (Fin.cons ω τ : Fin (p + 2) → ι) := by
  unfold cechInter
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact inf_le_right
  | succ j => simp only [Fin.cons_succ]; exact inf_le_left.trans (iInf_le (fun i => U (τ i)) j)

def W04y_b {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X)
    (ω : ι) (n : ℕ) (c : CechCochain F 𝔘 (n + 1)) : CechCochain (restrictPush F (𝔘 ω)) 𝔘 n :=
  fun τ => (F.map (homOfLE (W04y_le_cons 𝔘 ω τ)).op).hom (c (Fin.cons ω τ))

theorem W04y_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
      = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  calc (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
      = (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x := rfl
    _ = (F.map ((homOfLE h2).op ≫ (homOfLE h1).op)).hom x := by rw [F.map_comp]
    _ = (F.map (homOfLE (h1.trans h2)).op).hom x := rfl

theorem W04y_tr {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (c : CechCochain F 𝔘 p) (A : Opens X) {τ1 τ2 : Fin (p + 1) → ι}
    (f : A ≤ cechInter 𝔘 τ1) (g : A ≤ cechInter 𝔘 τ2) (h : τ1 = τ2) :
    (F.map (homOfLE f).op).hom (c τ1) = (F.map (homOfLE g).op).hom (c τ2) := by
  subst h; rfl

theorem W04y_tuple {ι : Type v} (ω : ι) {n : ℕ} (σ : Fin (n + 2) → ι) (k : Fin (n + 2)) :
    (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ k).succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
  funext m
  induction m using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.succ_succAbove_succ]

theorem W04y_zero_tuple {ι : Type v} (ω : ι) {n : ℕ} (σ : Fin (n + 2) → ι) :
    (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
  funext m
  simp [Fin.succAbove_zero]

theorem W04y_key {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F 𝔘 (n + 1))
    (hc : cechD F 𝔘 (n + 1) c = 0) (σ : Fin (n + 2) → ι) :
    cechD (restrictPush F (𝔘 ω)) 𝔘 n (W04y_b F 𝔘 ω n c) σ
      = (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
  have hK : ∀ k : Fin (n + 2), cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ k.succAbove)) :=
    fun k => (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)).trans (W04y_le_cons 𝔘 ω (σ ∘ k.succAbove))
  have g0 : cechInter 𝔘 (Fin.cons ω σ) ≤ cechInter 𝔘 σ := by
    have := cechInter_le 𝔘 (Fin.cons ω σ) 0
    rwa [W04y_zero_tuple ω σ] at this
  have e0 := W04y_tr F 𝔘 c (cechInter 𝔘 (Fin.cons ω σ)) (cechInter_le 𝔘 (Fin.cons ω σ) 0) g0
    (W04y_zero_tuple ω σ)
  have hr : ∀ k : Fin (n + 2),
      (F.map (homOfLE (W04y_le_cons 𝔘 ω σ)).op).hom
        ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ k))).op).hom
          (c (Fin.cons ω σ ∘ (Fin.succ k).succAbove)))
      = (F.map (homOfLE (hK k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    intro k
    have gk : cechInter 𝔘 (Fin.cons ω σ) ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ k.succAbove)) := by
      have := cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ k)
      rwa [W04y_tuple ω σ k] at this
    rw [W04y_tr F 𝔘 c _ (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ k)) gk (W04y_tuple ω σ k)]
    exact W04y_comp F (W04y_le_cons 𝔘 ω σ) gk _
  have eA : (F.map (homOfLE (W04y_le_cons 𝔘 ω σ)).op).hom
      ((F.map (homOfLE g0).op).hom (c σ))
      = (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) :=
    W04y_comp F (W04y_le_cons 𝔘 ω σ) g0 _
  have eR : ∀ k : Fin (n + 2),
      ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
        (W04y_b F 𝔘 ω n c (σ ∘ k.succAbove))
      = (F.map (homOfLE (hK k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    intro k
    exact W04y_comp F (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)) (W04y_le_cons 𝔘 ω (σ ∘ k.succAbove)) _
  have hS : cechD (restrictPush F (𝔘 ω)) 𝔘 n (W04y_b F 𝔘 ω n c) σ
      = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (hK k)).op).hom
          (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    unfold cechD
    exact Finset.sum_congr rfl (fun k _ => congrArg (fun x => ((-1 : ℤ) ^ (k : ℕ)) • x) (eR k))
  rw [hS]
  have h1 : ∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) j)).op).hom
        (c (Fin.cons ω σ ∘ j.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω σ)
  rw [Fin.sum_univ_succ, e0] at h1
  have h2 := congrArg (fun x => (F.map (homOfLE (W04y_le_cons 𝔘 ω σ)).op).hom x) h1
  simp only [map_add, map_sum, map_zsmul, map_zero, Fin.val_zero, pow_zero, one_smul, hr, eA] at h2
  simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib] at h2
  exact (add_neg_eq_zero.mp h2).symm

theorem cech_unit_primitive : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1))
    (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  intro X ι F 𝔘 ω n c hc
  refine ⟨W04y_b F.1 𝔘 ω n c, ?_⟩
  funext σ
  exact W04y_key F.1 𝔘 ω n c hc σ
end N2
theorem cech_unit_primitive : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1))
    (hc : cechD F.1 𝔘 (n + 1) c = 0),
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
  := @N2.cech_unit_primitive
namespace N3
theorem ext_image_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → ∀ {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : F ⟶ G), Subsingleton (Sheaf.H (cokernel φ) (n + 1)) → ∀ (x : Sheaf.H G (n + 1)), ∃ z : Sheaf.H F (n + 1), Abelian.Ext.comp z (Abelian.Ext.mk₀ φ) (add_zero (n + 1)) = x := by
  intro X _ n H2 F G φ hcok x
  have hS1 : (ShortComplex.mk (Abelian.image.ι φ) (cokernel.π φ) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_exact_image_ι _).mp (ShortComplex.exact_cokernel φ))
      inferInstance inferInstance
  have hS2 := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_kernel (Abelian.factorThruImage φ))
    (inferInstance : Mono (kernel.ι (Abelian.factorThruImage φ)))
    (inferInstance : Epi (Abelian.factorThruImage φ))
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS1 x
    (Subsingleton.elim (α := Sheaf.H (cokernel φ) (n + 1)) _ _)
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS2 x₁ rfl
    (Subsingleton.elim (α := Sheaf.H (kernel (Abelian.factorThruImage φ)) (n + 2)) _ _)
  refine ⟨x₂, ?_⟩
  rw [← hx₁, ← hx₂, Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  all_goals rfl
end N3
theorem ext_image_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    ∀ {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : F ⟶ G),
    Subsingleton (Sheaf.H (cokernel φ) (n + 1)) → ∀ (x : Sheaf.H G (n + 1)),
    ∃ z : Sheaf.H F (n + 1), Abelian.Ext.comp z (Abelian.Ext.mk₀ φ) (add_zero (n + 1)) = x
  := @N3.ext_image_surj
namespace N10
theorem presheaf_stalk_cokernel_iso : ∀ {X : TopCat.{u}} {A B : TopCat.Presheaf AddCommGrpCat.{u} X} (φ : A ⟶ B) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel φ) x ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ)) := by
  intro X A B φ x
  have : CategoryTheory.Limits.PreservesColimits (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) := inferInstance
  exact ⟨(asIso (CategoryTheory.Limits.cokernelComparison φ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x))).symm⟩
end N10
theorem presheaf_stalk_cokernel_iso : ∀ {X : TopCat.{u}} {A B : TopCat.Presheaf AddCommGrpCat.{u} X} (φ : A ⟶ B) (x : X),
    Nonempty (TopCat.Presheaf.stalk (cokernel φ) x ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ))
  := @N10.presheaf_stalk_cokernel_iso
namespace N11
theorem sheaf_cokernel_stalk_iso : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : A ⟶ B) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel φ).1 x ≅ TopCat.Presheaf.stalk (cokernel φ.1) x) := by
  intro X A B φ x
  have hiso : Nonempty (cokernel φ ≅ (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel φ.1)) := by
    let adj := CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}
    haveI : IsIso (adj.counit.app A) := inferInstance
    haveI : IsIso (adj.counit.app B) := inferInstance
    exact ⟨(CategoryTheory.Limits.cokernel.mapIso ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map φ)) φ (asIso (adj.counit.app A)) (asIso (adj.counit.app B)) (adj.counit.naturality φ)).symm ≪≫ asIso (CategoryTheory.Limits.cokernelComparison ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map φ) (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))⟩
  obtain ⟨e⟩ := hiso
  have hI : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (cokernel φ.1))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} _
  exact ⟨((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapIso e)) ≪≫ (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (cokernel φ.1)))).symm⟩
end N11
theorem sheaf_cokernel_stalk_iso : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : A ⟶ B) (x : X),
    Nonempty (TopCat.Presheaf.stalk (cokernel φ).1 x ≅ TopCat.Presheaf.stalk (cokernel φ.1) x)
  := @N11.sheaf_cokernel_stalk_iso
namespace N9








theorem W04y_stalk_cokernel : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : A ⟶ B) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel φ).1 x ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.1)) := by
  intro X A B φ x
  obtain ⟨e1⟩ := sheaf_cokernel_stalk_iso φ x
  obtain ⟨e2⟩ := presheaf_stalk_cokernel_iso φ.1 x
  exact ⟨e1 ≪≫ e2⟩
end N9
theorem W04y_stalk_cokernel : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : A ⟶ B) (x : X),
    Nonempty (TopCat.Presheaf.stalk (cokernel φ).1 x ≅
      cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.1))
  := @N9.W04y_stalk_cokernel
namespace N6





theorem coker_stalk_zero_of_surj : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X}
    (φ : A ⟶ B) (x : X), Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.1).hom →
    IsZero (TopCat.Presheaf.stalk (cokernel φ).1 x) := by
  intro X A B φ x hs
  obtain ⟨e⟩ := W04y_stalk_cokernel φ x
  have hepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.1) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr hs
  exact IsZero.of_iso (CategoryTheory.Limits.isZero_cokernel_of_epi _) e
end N6
theorem coker_stalk_zero_of_surj : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : A ⟶ B) (x : X),
    Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.1).hom →
    IsZero (TopCat.Presheaf.stalk (cokernel φ).1 x)
  := @N6.coker_stalk_zero_of_surj
namespace N7
theorem unitPushRestrict_stalk_surj_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1).hom := by
  intro X F U x hx t
  obtain ⟨W, hxW, s, hs⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 t
  change ToType (F.1.obj (op (W ⊓ U))) at s
  have hxW' : x ∈ W ⊓ U := ⟨hxW, hx⟩
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (W ⊓ U) x hxW') s, ?_⟩
  have h1 : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1)
      (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (W ⊓ U) x hxW') s)
      = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (W ⊓ U) x hxW')
          (ConcreteCategory.hom ((unitPushRestrict F U).1.app (op (W ⊓ U))) s) :=
    ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkFunctor_map_germ (W ⊓ U) x hxW' (unitPushRestrict F U).1) s
  refine Eq.trans h1 ?_
  rw [← hs]
  exact TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE inf_le_left : W ⊓ U ⟶ W) x hxW' s
end N7
theorem unitPushRestrict_stalk_surj_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X), x ∈ U →
    Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1).hom
  := @N7.unitPushRestrict_stalk_surj_of_mem
namespace N8
theorem pushRestrict_stalk_subsingleton_of_not_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : Opens X) (x : X), x ∉ closure (U : Set X) →
    Subsingleton ((TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u})) := by
  intro X F U x hx
  let Wc : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hbot : ∀ V : Opens X, (V ⊓ Wc) ⊓ U = ⊥ := by
    intro V
    rw [eq_bot_iff]
    intro y hy
    exact absurd (subset_closure (show y ∈ (U : Set X) from hy.2))
      (show y ∉ closure (U : Set X) from hy.1.2)
  have hsub : ∀ (A : Opens X), A = ⊥ → ∀ a b : F.1.obj (op A), a = b := by
    intro A hA a b
    subst hA
    have hZ : IsZero (F.1.obj (op (⊥ : Opens X))) :=
      (TopCat.Sheaf.isTerminalOfEmpty F).isZero
    have := AddCommGrpCat.subsingleton_of_isZero hZ
    exact Subsingleton.elim a b
  have hzero : ∀ (V : Opens X) (hxV : x ∈ V) (s : (pushRestrict F U).1.obj (op V)),
      ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV) s = 0 := by
    intro V hxV s
    have hxW : x ∈ V ⊓ Wc := ⟨hxV, hx⟩
    have hWV : V ⊓ Wc ≤ V := inf_le_left
    have hs0 : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hWV).op) s = 0 :=
      hsub _ (hbot V) _ _
    calc ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV) s
        = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ Wc) x hxW)
            (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hWV).op) s) :=
          (TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE hWV) x hxW s).symm
      _ = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ Wc) x hxW) 0 := by rw [hs0]
      _ = 0 := map_zero _
  refine ⟨fun a b => ?_⟩
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
  obtain ⟨V', hxV', s', rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 b
  rw [hzero V hxV s, hzero V' hxV' s']
end N8
theorem pushRestrict_stalk_subsingleton_of_not_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : Opens X) (x : X), x ∉ closure (U : Set X) →
    Subsingleton ((TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u}))
  := @N8.pushRestrict_stalk_subsingleton_of_not_closure
namespace N4















theorem coker_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  by_cases hxU : x ∈ U
  · exact coker_stalk_zero_of_surj _ x (unitPushRestrict_stalk_surj_of_mem F U x hxU)
  · have hcl : x ∉ closure (U : Set X) := fun hc => hx ⟨hc, fun h => hxU (interior_subset h)⟩
    have hsub := pushRestrict_stalk_subsingleton_of_not_closure F U x hcl
    refine coker_stalk_zero_of_surj _ x ?_
    intro y
    exact ⟨0, hsub.elim _ _⟩
end N4
theorem coker_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X), x ∉ frontier (U : Set X) →
    IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N4.coker_unit_stalk_zero
namespace N5
theorem interior_frontier_open : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  rw [← frontier_compl]
  exact interior_frontier U.isOpen.isClosed_compl
end N5
theorem interior_frontier_open : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (frontier (U : Set X)) = ∅
  := @N5.interior_frontier_open
namespace N0




























theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 h2' ι 𝔘 _ κ F hL ω
  have hQ : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    h2' (frontier (𝔘 ω : Set X)) isClosed_frontier (interior_frontier_open (𝔘 ω))
      (cokernel (unitPushRestrict F (𝔘 ω))) (fun x hx => coker_unit_stalk_zero F (𝔘 ω) x hx)
  have L2 : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain G.1 𝔘 (n + 1))
      (hc : cechD G.1 𝔘 (n + 1) c = 0) (b : CechCochain G.1 𝔘 n),
      cechD G.1 𝔘 n b = c → κ.map G c hc = 0 := by
    rintro G c hc b rfl
    exact κ.map_coboundary G b hc
  have key : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    obtain ⟨z, hz⟩ := ext_image_surj n h2 (unitPushRestrict F (𝔘 ω)) hQ x
    obtain ⟨c, hc, hcz⟩ := hL z
    subst hcz
    obtain ⟨b, hb⟩ := cech_unit_primitive F 𝔘 ω n c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [← hb]
      exact cechD_cechD _ 𝔘 n b
    rw [← hz, ← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    exact L2 _ _ hc' b hb
  refine ⟨fun x y => ?_⟩
  rw [key x, key y]
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
