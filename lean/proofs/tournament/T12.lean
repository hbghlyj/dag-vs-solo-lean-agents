import Mathlib

/-! No-outline target, team run T12 (framing stage, v7.4, xhigh, stop rule + true record): assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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

namespace N8
theorem cech_natural : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  intro X ι F G f 𝔘 p c
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact (ConcreteCategory.congr_hom (f.naturality (homOfLE (cechInter_le 𝔘 σ k)).op) (c (σ ∘ k.succAbove))).symm
end N8
theorem cech_natural : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c)
  := @N8.cech_natural
namespace N9
theorem cech_cons_inf {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {p : ℕ} (τ : Fin (p + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω τ) = 𝔘 ω ⊓ cechInter 𝔘 τ := by
  unfold cechInter
  apply le_antisymm
  · exact le_inf (iInf_le _ 0) (le_iInf fun j => iInf_le _ j.succ)
  · refine le_iInf fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · exact inf_le_left
    · exact inf_le_right.trans (iInf_le _ j)

theorem cech_cons_le {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {p : ℕ} (τ : Fin (p + 1) → ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) ⊓ 𝔘 ω := by
  rw [cech_cons_inf]
  exact le_inf (le_inf inf_le_right inf_le_left) inf_le_right

theorem cech_cons_comp {p : ℕ} {ι : Type v} (ω : ι) (σ : Fin (p + 2) → ι) (i : Fin (p + 2)) :
    (Fin.cons ω σ : Fin (p + 3) → ι) ∘ i.succ.succAbove = Fin.cons ω (σ ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.succ_succAbove_zero]
  · simp [Fin.succ_succAbove_succ]

theorem cech_cons_zero_comp {p : ℕ} {ι : Type v} (ω : ι) (σ : Fin (p + 2) → ι) :
    (Fin.cons ω σ : Fin (p + 3) → ι) ∘ (0 : Fin (p + 3)).succAbove = σ := by
  funext j
  simp [Fin.succAbove_zero]

theorem two_path {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A M M' B : Opens X}
    (h1 : A ≤ M) (h2 : M ≤ B) (h3 : A ≤ M') (h4 : M' ≤ B) (x : F.obj (op B)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) =
      (F.map (homOfLE h3).op).hom ((F.map (homOfLE h4).op).hom x) := by
  have key : ∀ (P Q R : Opens X) (f : P ⟶ Q) (g : Q ⟶ R) (y : F.obj (op R)),
      (F.map (f ≫ g).op).hom y = (F.map f.op).hom ((F.map g.op).hom y) := by
    intro P Q R f g y
    rw [op_comp, F.map_comp]
    rfl
  rw [← key, ← key]
  rfl

theorem comp_id_lem {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A M : Opens X}
    (h1 : A ≤ M) (h2 : M ≤ A) (x : F.obj (op A)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = x := by
  have key : ∀ (P Q R : Opens X) (f : P ⟶ Q) (g : Q ⟶ R) (y : F.obj (op R)),
      (F.map (f ≫ g).op).hom y = (F.map f.op).hom ((F.map g.op).hom y) := by
    intro P Q R f g y
    rw [op_comp, F.map_comp]
    rfl
  rw [← key]
  have e : (homOfLE h1 ≫ homOfLE h2 : A ⟶ A) = 𝟙 A := Subsingleton.elim _ _
  rw [e, op_id, F.map_id]
  rfl

theorem transp_gen {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} {ι : Type v}
    (M : (Fin n → ι) → Opens X) (c : ∀ τ : Fin n → ι, F.obj (op (M τ))) (τ1 τ2 : Fin n → ι) (h : τ1 = τ2) (Q : Opens X)
    (h1 : Q ≤ M τ1) (h2 : Q ≤ M τ2) :
    (F.map (homOfLE h1).op).hom (c τ1) = (F.map (homOfLE h2).op).hom (c τ2) := by
  subst h
  rw [Subsingleton.elim h1 h2]

theorem alg_sum {A : Type*} [AddCommGroup A] (p : ℕ) (X : Fin (p + 2) → A) (Z : A) :
    ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) • X k + (Z + ∑ i : Fin (p + 2), ((-1 : ℤ) ^ ((i : ℕ) + 1)) • X i) = Z := by
  have h : ∑ i : Fin (p + 2), ((-1 : ℤ) ^ ((i : ℕ) + 1)) • X i = -∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • X i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ, mul_smul, neg_one_smul, smul_neg]
  rw [h]
  abel


theorem alg2 {A B : Type*} [AddCommGroup A] [AddCommGroup B] (p : ℕ) (T : A →+ B)
    (X : Fin (p + 2) → B) (Y : Fin (p + 1 + 2) → A) (c : B)
    (h0 : T (Y 0) = c) (hi : ∀ i : Fin (p + 2), T (Y i.succ) = X i) :
    ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) • X k + T (∑ j : Fin (p + 1 + 2), ((-1 : ℤ) ^ (j : ℕ)) • Y j) = c := by
  rw [Fin.sum_univ_succ (fun j : Fin (p + 1 + 2) => ((-1 : ℤ) ^ (j : ℕ)) • Y j)]
  simp only [map_add, map_sum, map_zsmul, hi, h0, Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
  exact alg_sum p X c


theorem cechD_F {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ)
    (c' : ∀ τ : Fin (p + 1) → ι, F.obj (op (cechInter 𝔘 τ ⊓ 𝔘 ω))) (σ : Fin (p + 2) → ι) :
    cechD (restrictPush F (𝔘 ω)) 𝔘 p c' σ
      = ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
          (F.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom (c' (σ ∘ k.succAbove)) := rfl


theorem cech_key {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ)
    (c : ∀ τ : Fin (p + 2) → ι, F.obj (op (cechInter 𝔘 τ ⊓ 𝔘 ω))) (σ : Fin (p + 2) → ι) :
    HAdd.hAdd (α := (F.obj (op (cechInter 𝔘 σ ⊓ 𝔘 ω)) : Type _)) (β := (F.obj (op (cechInter 𝔘 σ ⊓ 𝔘 ω)) : Type _))
      (cechD (restrictPush F (𝔘 ω)) 𝔘 p (fun τ => (F.map (homOfLE (cech_cons_le 𝔘 ω τ)).op).hom (c (Fin.cons ω τ))) σ)
      ((F.map (homOfLE (cech_cons_le 𝔘 ω σ)).op).hom (cechD (restrictPush F (𝔘 ω)) 𝔘 (p + 1) c (Fin.cons ω σ))) = c σ := by
  have pieceY : ∀ i : Fin (p + 2),
      (F.map (homOfLE (cech_cons_le 𝔘 ω σ)).op).hom
        ((F.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω σ) i.succ))).op).hom
          (c ((Fin.cons ω σ) ∘ i.succ.succAbove)))
      = (F.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ i))).op).hom
          ((F.map (homOfLE (cech_cons_le 𝔘 ω (σ ∘ i.succAbove))).op).hom (c (Fin.cons ω (σ ∘ i.succAbove)))) := by
    intro i
    have h2 : cechInter 𝔘 (Fin.cons ω σ) ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ i.succAbove)) ⊓ 𝔘 ω := by
      have h := inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω σ) i.succ)
      rw [cech_cons_comp] at h
      exact h
    have e1 := transp_gen F (fun τ => cechInter 𝔘 τ ⊓ 𝔘 ω) c ((Fin.cons ω σ) ∘ i.succ.succAbove)
      (Fin.cons ω (σ ∘ i.succAbove)) (cech_cons_comp ω σ i) (cechInter 𝔘 (Fin.cons ω σ) ⊓ 𝔘 ω)
      (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω σ) i.succ)) h2
    rw [e1]
    exact two_path F (cech_cons_le 𝔘 ω σ) h2 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ i))
      (cech_cons_le 𝔘 ω (σ ∘ i.succAbove)) (c (Fin.cons ω (σ ∘ i.succAbove)))
  have pieceY0 :
      (F.map (homOfLE (cech_cons_le 𝔘 ω σ)).op).hom
        ((F.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω σ) (0 : Fin (p + 1 + 2))))).op).hom
          (c ((Fin.cons ω σ) ∘ (0 : Fin (p + 1 + 2)).succAbove)))
      = c σ := by
    have h0 : cechInter 𝔘 (Fin.cons ω σ) ⊓ 𝔘 ω ≤ cechInter 𝔘 σ ⊓ 𝔘 ω := by
      have h := inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω σ) (0 : Fin (p + 1 + 2)))
      rw [cech_cons_zero_comp] at h
      exact h
    have e0 := transp_gen F (fun τ => cechInter 𝔘 τ ⊓ 𝔘 ω) c ((Fin.cons ω σ) ∘ (0 : Fin (p + 1 + 2)).succAbove) σ
      (cech_cons_zero_comp ω σ) (cechInter 𝔘 (Fin.cons ω σ) ⊓ 𝔘 ω)
      (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω σ) (0 : Fin (p + 1 + 2)))) h0
    rw [e0]
    exact comp_id_lem F (cech_cons_le 𝔘 ω σ) h0 (c σ)
  rw [cechD_F, cechD_F]
  exact alg2 p _ _ _ (c σ) pieceY0 pieceY


theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (q : ℕ) (c : CechCochain (restrictPush F (𝔘 ω)) 𝔘 (q + 1)), cechD (restrictPush F (𝔘 ω)) 𝔘 (q + 1) c = 0 → ∃ b, cechD (restrictPush F (𝔘 ω)) 𝔘 q b = c := by
  intro X ι F 𝔘 ω q c hc
  have h0 : ∀ σ' : Fin (q + 2) → ι, (F.map (homOfLE (cech_cons_le 𝔘 ω σ')).op).hom (cechD (restrictPush F (𝔘 ω)) 𝔘 (q + 1) c (Fin.cons ω σ')) = 0 := by
    intro σ'
    rw [congrFun hc (Fin.cons ω σ')]
    exact map_zero _
  refine ⟨fun τ => (F.map (homOfLE (cech_cons_le 𝔘 ω τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have h := cech_key F 𝔘 ω q c σ
  rw [h0 σ] at h
  exact (add_zero _).symm.trans h
end N9
theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (q : ℕ) (c : CechCochain (restrictPush F (𝔘 ω)) 𝔘 (q + 1)), cechD (restrictPush F (𝔘 ω)) 𝔘 (q + 1) c = 0 → ∃ b, cechD (restrictPush F (𝔘 ω)) 𝔘 q b = c
  := @N9.cech_contract
namespace N1






theorem push_unit_kills : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hLeray : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ ι n 𝔘 κ F hLeray ω x
  obtain ⟨c, hc, rfl⟩ := hLeray x
  have hz : cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1 + 1) (0 : CechCochain F.1 𝔘 (n + 1 + 1)) = 0 := by
    funext σ
    exact map_zero _
  have hcG : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [cech_natural, show cechD F.1 𝔘 (n + 1) c = 0 from hc, hz]
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hcG]
  have key : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (h' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0), (∃ b, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = c') → κ.map (pushRestrict F (𝔘 ω)) c' h' = 0 := by
    rintro c' h' ⟨b, rfl⟩
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b _
  exact key _ _ (cech_contract F.1 𝔘 ω n _ hcG)
end N1
theorem push_unit_kills : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hLeray : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N1.push_unit_kills
namespace N2
theorem ses_of_epi : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) [Epi f], (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact := by
  intro X A B f _
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel f) inferInstance inferInstance
end N2
theorem ses_of_epi : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) [Epi f], (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact
  := @N2.ses_of_epi
namespace N3
theorem ses_of_mono : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) [Mono f], (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact := by
  intro X A B f _
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance
end N3
theorem ses_of_mono : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) [Mono f], (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact
  := @N3.ses_of_mono
namespace N4
theorem bdry_closed : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) \ (U : Set X)) := by
  intro X U
  rw [Set.diff_eq]
  exact isClosed_closure.inter (isClosed_compl_iff.mpr U.isOpen)
end N4
theorem bdry_closed : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) \ (U : Set X))
  := @N4.bdry_closed
namespace N5
theorem bdry_interior : ∀ {X : TopCat.{u}} (U : Opens X), interior (closure (U : Set X) \ (U : Set X)) = ∅ := by
  intro X U
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hcl : x ∈ closure (U : Set X) := (interior_subset hx).1
  obtain ⟨y, hyI, hyU⟩ := mem_closure_iff.mp hcl _ isOpen_interior hx
  exact (interior_subset hyI).2 hyU
end N5
theorem bdry_interior : ∀ {X : TopCat.{u}} (U : Opens X), interior (closure (U : Set X) \ (U : Set X)) = ∅
  := @N5.bdry_interior
namespace N13
theorem epi_locally_surj : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) [Epi f] (V : Opens X) (s : ↑(B.1.obj (op V))) (x : X), x ∈ V → ∃ W : Opens X, x ∈ W ∧ ∃ h : W ≤ V, ∃ t : ↑(A.1.obj (op W)), ConcreteCategory.hom (B.1.map (homOfLE h).op) s = ConcreteCategory.hom (f.hom.app (op W)) t := by
  intro X A B f _ V s x hxV
  have hls := (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} (J := Opens.grothendieckTopology X) f).mpr inferInstance
  have hp : TopCat.Presheaf.IsLocallySurjective f.hom := hls
  rw [TopCat.Presheaf.isLocallySurjective_iff] at hp
  obtain ⟨W, hWV, ⟨t, ht⟩, hxW⟩ := hp V s x hxV
  refine ⟨W, hxW, hWV, t, ?_⟩
  rw [ht]
  rfl
end N13
theorem epi_locally_surj : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) [Epi f] (V : Opens X) (s : ↑(B.1.obj (op V))) (x : X), x ∈ V → ∃ W : Opens X, x ∈ W ∧ ∃ h : W ≤ V, ∃ t : ↑(A.1.obj (op W)), ConcreteCategory.hom (B.1.map (homOfLE h).op) s = ConcreteCategory.hom (f.hom.app (op W)) t
  := @N13.epi_locally_surj
namespace N14
theorem locally_surj_stalk_surj : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), (∀ (V : Opens X) (s : ↑(B.1.obj (op V))), x ∈ V → ∃ W : Opens X, x ∈ W ∧ ∃ h : W ≤ V, ∃ t : ↑(A.1.obj (op W)), ConcreteCategory.hom (B.1.map (homOfLE h).op) s = ConcreteCategory.hom (f.hom.app (op W)) t) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)) := by
  intro X A B f x hloc t
  obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq B.1 t
  subst hs
  obtain ⟨W, hxW, h, t', ht'⟩ := hloc V s hxV
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ A.1 W x hxW) t', ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW f.hom t']
  rw [← ht']
  exact TopCat.Presheaf.germ_res_apply B.1 (homOfLE h) x hxW s
end N14
theorem locally_surj_stalk_surj : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), (∀ (V : Opens X) (s : ↑(B.1.obj (op V))), x ∈ V → ∃ W : Opens X, x ∈ W ∧ ∃ h : W ≤ V, ∃ t : ↑(A.1.obj (op W)), ConcreteCategory.hom (B.1.map (homOfLE h).op) s = ConcreteCategory.hom (f.hom.app (op W)) t) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom))
  := @N14.locally_surj_stalk_surj
namespace N10






theorem stalk_surj_of_epi :∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) [Epi f] (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)) := by
  intro X A B f _ x
  exact locally_surj_stalk_surj f x (fun V s hx => epi_locally_surj f V s x hx)
end N10
theorem stalk_surj_of_epi : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) [Epi f] (x : X), Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom))
  := @N10.stalk_surj_of_epi
namespace N11
theorem stalk_surj_unit : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ (U : Set X) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro X F U x hx t
  obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 t
  subst hs
  have hxW : x ∈ (V ⊓ U : Opens X) := ⟨hxV, hx⟩
  let s' : ToType (F.1.obj (op (V ⊓ U))) := s
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW) s', ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hxW (unitPushRestrict F U).hom s']
  rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxW s]
  rfl
end N11
theorem stalk_surj_unit : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ (U : Set X) → Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
  := @N11.stalk_surj_unit
namespace N12
theorem stalk_pushRestrict_subsingleton : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → Subsingleton ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  let Wc : Opens X := ⟨(closure (U : Set X))ᶜ, isOpen_compl_iff.mpr isClosed_closure⟩
  have hxWc : x ∈ Wc := hx
  have hbot : ∀ W : Opens X, W ≤ Wc → Subsingleton ↑((pushRestrict F U).1.obj (op W)) := by
    intro W hW
    have hWU : W ⊓ U = ⊥ := by
      refine le_antisymm ?_ bot_le
      intro y hy
      have h1 : y ∈ W := (show y ∈ W ∧ y ∈ U from hy).1
      have h2 : y ∈ U := (show y ∈ W ∧ y ∈ U from hy).2
      exact absurd (subset_closure h2) (show y ∉ closure (U : Set X) from hW h1)
    exact AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEqEmpty F hWU).isZero
  have key : ∀ (V : Opens X) (hxV : x ∈ V) (s : ↑((pushRestrict F U).1.obj (op V))) (W : Opens X) (hxW : x ∈ W) (hWV : W ≤ V) (hWc : W ≤ Wc), ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV) s = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 W x hxW) 0 := by
    intro V hxV s W hxW hWV hWc
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE hWV) x hxW s]
    congr 1
    exact @Subsingleton.elim _ (hbot W hWc) _ _
  refine ⟨fun a b => ?_⟩
  obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
  obtain ⟨V', hxV', s', hs'⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 b
  have hxW : x ∈ (V ⊓ V' ⊓ Wc : Opens X) := ⟨⟨hxV, hxV'⟩, hxWc⟩
  rw [← hs, ← hs', key V hxV s (V ⊓ V' ⊓ Wc) hxW (le_trans inf_le_left inf_le_left) inf_le_right, key V' hxV' s' (V ⊓ V' ⊓ Wc) hxW (le_trans inf_le_left inf_le_right) inf_le_right]
end N12
theorem stalk_pushRestrict_subsingleton : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → Subsingleton ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N12.stalk_pushRestrict_subsingleton
namespace N6









theorem coker_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x : X, x ∉ (closure (U : Set X) \ (U : Set X)) → IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x) := by
  intro X F U x hx
  have hq := stalk_surj_of_epi (cokernel.π (Abelian.image.ι (unitPushRestrict F U))) x
  by_cases hU : x ∈ (U : Set X)
  · have hη := stalk_surj_unit F U x hU
    have key : (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom)) ∘ (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom)) = ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
      funext a
      simp only [Function.comp_apply]
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact congrArg (fun h => ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map h) a) (congrArg (fun g => g.hom) (Abelian.image.fac (unitPushRestrict F U)))
    have hι : Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom)) := by
      apply Function.Surjective.of_comp (g := ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom))
      rw [key]
      exact hη
    have hzero : ∀ c, ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom) c = 0 := by
      intro c
      obtain ⟨a, rfl⟩ := hι c
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      have h0 : (Abelian.image.ι (unitPushRestrict F U)).hom ≫ (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0 :=
        congrArg (fun g => g.hom) (cokernel.condition (Abelian.image.ι (unitPushRestrict F U)))
      rw [h0, Functor.map_zero]
      rfl
    have hsub : Subsingleton ↑(TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x) := by
      refine ⟨fun p q => ?_⟩
      obtain ⟨p', rfl⟩ := hq p
      obtain ⟨q', rfl⟩ := hq q
      rw [hzero p', hzero q']
    exact AddCommGrpCat.isZero_of_subsingleton _
  · have hcl : x ∉ closure (U : Set X) := fun h => hx ⟨h, hU⟩
    have hG := stalk_pushRestrict_subsingleton F U x hcl
    have hsub : Subsingleton ↑(TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x) := by
      refine ⟨fun p q => ?_⟩
      obtain ⟨p', rfl⟩ := hq p
      obtain ⟨q', rfl⟩ := hq q
      rw [@Subsingleton.elim _ hG p' q']
    exact AddCommGrpCat.isZero_of_subsingleton _
end N6
theorem coker_stalk : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x : X, x ∉ (closure (U : Set X) \ (U : Set X)) → IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x)
  := @N6.coker_stalk
namespace N7
theorem ext_comp_mk0_mk0 : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B D E : TopCat.Sheaf AddCommGrpCat.{u} X} {n : ℕ} (x : Abelian.Ext A B n) (f : B ⟶ D) (g : D ⟶ E) (h1 : n + 0 = n) (h2 : n + 0 = n) (h3 : n + 0 = n), Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ f) h1) (Abelian.Ext.mk₀ g) h2 = Abelian.Ext.comp x (Abelian.Ext.mk₀ (f ≫ g)) h3 := by
  intro X _ A B D E n x f g h1 h2 h3
  rw [Abelian.Ext.comp_assoc x (Abelian.Ext.mk₀ f) (Abelian.Ext.mk₀ g) h1 (add_zero 0) (by omega), Abelian.Ext.mk₀_comp_mk₀]
end N7
theorem ext_comp_mk0_mk0 : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B D E : TopCat.Sheaf AddCommGrpCat.{u} X} {n : ℕ} (x : Abelian.Ext A B n) (f : B ⟶ D) (g : D ⟶ E) (h1 : n + 0 = n) (h2 : n + 0 = n) (h3 : n + 0 = n), Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ f) h1) (Abelian.Ext.mk₀ g) h2 = Abelian.Ext.comp x (Abelian.Ext.mk₀ (f ≫ g)) h3
  := @N7.ext_comp_mk0_mk0
namespace N0





















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hyp1 hyp2 ι 𝔘 _ κ F hLeray ω
  -- factor the unit η : F → j_*(F|_U) as F ↠ image η ↪ j_*(F|_U), with U = 𝔘 ω
  let e := Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))
  let j := Abelian.image.ι (unitPushRestrict F (𝔘 ω))
  have hfac : e ≫ j = unitPushRestrict F (𝔘 ω) := Abelian.image.fac _
  -- Step 1: the cokernel Q of j has H^{n+1}(Q) = 0 by hypothesis 2 with Z = closure U \ U
  have hQ : Subsingleton (Sheaf.H (cokernel j) (n + 1)) :=
    hyp2 (closure ((𝔘 ω : Opens X) : Set X) \ ((𝔘 ω : Opens X) : Set X)) (bdry_closed (𝔘 ω))
      (bdry_interior (𝔘 ω)) (cokernel j) (coker_stalk F (𝔘 ω))
  -- Step 2: every class in H^{n+1}(j_*(F|_U)) lifts to H^{n+1}(image η) (exactness at the middle)
  have hI : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), ∃ z : Sheaf.H (Abelian.image (unitPushRestrict F (𝔘 ω))) (n + 1),
      Abelian.Ext.comp z (Abelian.Ext.mk₀ j) (add_zero (n + 1)) = y := by
    intro y
    have h0 : Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π j)) (add_zero (n + 1)) = 0 :=
      hQ.elim _ _
    exact Abelian.Ext.covariant_sequence_exact₂ _ (ses_of_mono j) y h0
  -- Step 3: H^{n+1}(F) surjects onto H^{n+1}(image η), since H^{n+2}(ker e) = 0
  -- Step 4: the composite F → image η → j_*(F|_U) kills H^{n+1}(F), so H^{n+1}(j_*(F|_U)) = 0
  have hy : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨z, hz⟩ := hI y
    obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ (ses_of_epi e) z rfl ((hyp1 _).elim _ _)
    rw [← hz, ← hx, ext_comp_mk0_mk0 x e j, hfac]
    exact push_unit_kills n 𝔘 κ F hLeray ω x
  exact ⟨fun a b => by rw [hy a, hy b]⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
