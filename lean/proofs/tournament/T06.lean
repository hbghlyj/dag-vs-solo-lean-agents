import Mathlib

/-! No-outline target, team run T06 (framing stage, v7.4, xhigh, no framing line): assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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
theorem cechZ_inter_cons {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {n : ℕ} (ω : ι)
    (τ : Fin (n+1) → ι) :
    cechInter U (Fin.cons ω τ : Fin (n+2) → ι) = U ω ⊓ cechInter U τ := by
  unfold cechInter
  apply le_antisymm
  · exact le_inf (iInf_le _ 0) (le_iInf fun i => iInf_le _ i.succ)
  · exact le_iInf fun k => Fin.cases inf_le_left (fun j => inf_le_right.trans (iInf_le _ j)) k

theorem cechZ_le {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {n : ℕ} (ω : ι)
    (τ : Fin (n+1) → ι) :
    cechInter U τ ⊓ U ω ≤ cechInter U (Fin.cons ω τ : Fin (n+2) → ι) := by
  rw [cechZ_inter_cons]
  exact le_of_eq (inf_comm _ _)

theorem cechZ_cons_comp {ι : Type v} {m : ℕ} (ω : ι) (σ : Fin (m+1) → ι) (j : Fin (m+1)) :
    (Fin.cons ω σ : Fin (m+2) → ι) ∘ Fin.succAbove j.succ = Fin.cons ω (σ ∘ Fin.succAbove j) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.succAbove]
  · simp [Fin.succ_succAbove_succ]

theorem cechZ_neg_sum {A : Type*} [AddCommGroup A] {m : ℕ} (f : Fin m → A) :
    -(∑ x, -(f x)) = ∑ x, f x := by
  simp

theorem cechZ_res_comp {X : TopCat.{u}} (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : G.obj (op C)) :
    (G.map (homOfLE h1).op).hom ((G.map (homOfLE h2).op).hom x)
      = (G.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op := by
    rw [← op_comp, homOfLE_comp]
  rw [← e, Functor.map_comp]
  rfl

theorem cechZ_resc {X : TopCat.{u}} {ι : Type v} (G : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) {m : ℕ} {A : Opens X} {x y : Fin (m+1) → ι}
    (c : CechCochain G U m) (hA : A ≤ cechInter U x) (h : x = y) :
    (G.map (homOfLE hA).op).hom (c x)
      = (G.map (homOfLE (hA.trans (le_of_eq (congrArg (cechInter U) h)))).op).hom (c y) := by
  subst h
  rfl

theorem cech_unit_null : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι F 𝔘 ω n c hc
  refine ⟨fun τ => (F.1.map (homOfLE (cechZ_le 𝔘 ω τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have key : (∑ k : Fin (n + 1 + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k)).op).hom
        (c (Fin.cons ω σ ∘ k.succAbove))) = 0 := congrFun hc (Fin.cons ω σ)
  rw [Fin.sum_univ_succ] at key
  have key2 := congrArg (F.1.map (homOfLE (cechZ_le 𝔘 ω σ)).op).hom key
  simp only [map_add, map_sum, map_zsmul, map_zero, Fin.val_zero, pow_zero, one_zsmul] at key2
  have hfun0 : Fin.cons ω σ ∘ Fin.succAbove 0 = σ := by
    funext i
    simp [Fin.succAbove_zero]
  have h0 : (F.1.map (homOfLE (cechZ_le 𝔘 ω σ)).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
        (c (Fin.cons ω σ ∘ Fin.succAbove 0)))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [cechZ_res_comp]
    exact cechZ_resc F.1 𝔘 c _ hfun0
  have hj : ∀ j : Fin (n + 2),
      ((-1 : ℤ) ^ ((j.succ : Fin (n + 3)) : ℕ)) •
        (F.1.map (homOfLE (cechZ_le 𝔘 ω σ)).op).hom
          ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) j.succ)).op).hom
            (c (Fin.cons ω σ ∘ j.succ.succAbove)))
      = -(((-1 : ℤ) ^ (j : ℕ)) •
          (((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ j)).op).hom
            ((F.1.map (homOfLE (cechZ_le 𝔘 ω (σ ∘ Fin.succAbove j))).op).hom
              (c (Fin.cons ω (σ ∘ Fin.succAbove j)))))) := by
    intro j
    have hT : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ Fin.succAbove j)) :=
      (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)).trans (cechZ_le 𝔘 ω (σ ∘ Fin.succAbove j))
    have e1 : (F.1.map (homOfLE (cechZ_le 𝔘 ω σ)).op).hom
          ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) j.succ)).op).hom
            (c (Fin.cons ω σ ∘ j.succ.succAbove)))
        = (F.1.map (homOfLE hT).op).hom (c (Fin.cons ω (σ ∘ Fin.succAbove j))) := by
      rw [cechZ_res_comp]
      exact cechZ_resc F.1 𝔘 c _ (cechZ_cons_comp ω σ j)
    have e2 : ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ j)).op).hom
            ((F.1.map (homOfLE (cechZ_le 𝔘 ω (σ ∘ Fin.succAbove j))).op).hom
              (c (Fin.cons ω (σ ∘ Fin.succAbove j))))
        = (F.1.map (homOfLE hT).op).hom (c (Fin.cons ω (σ ∘ Fin.succAbove j))) := by
      change (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom
            ((F.1.map (homOfLE (cechZ_le 𝔘 ω (σ ∘ Fin.succAbove j))).op).hom
              (c (Fin.cons ω (σ ∘ Fin.succAbove j)))) = _
      rw [cechZ_res_comp]
    rw [e1, e2, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul]
    rfl
  refine (h0.symm.trans ?_)
  refine (eq_neg_of_add_eq_zero_left key2).trans ?_
  simp only [hj]
  exact cechZ_neg_sum _
end N1
theorem cech_unit_null : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N1.cech_unit_null
namespace N2
theorem cechZ_res_comp {X : TopCat.{u}} (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : G.obj (op C)) :
    (G.map (homOfLE h1).op).hom ((G.map (homOfLE h2).op).hom x)
      = (G.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op := by
    rw [← op_comp, homOfLE_comp]
  rw [← e, Functor.map_comp]
  rfl

theorem cechZ_resc {X : TopCat.{u}} {ι : Type v} (G : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) {m : ℕ} {A : Opens X} {x y : Fin (m+1) → ι}
    (c : CechCochain G U m) (hA : A ≤ cechInter U x) (h : x = y) :
    (G.map (homOfLE hA).op).hom (c x)
      = (G.map (homOfLE (hA.trans (le_of_eq (congrArg (cechInter U) h)))).op).hom (c y) := by
  subst h
  rfl

theorem cechDD_fin {p : ℕ} (x x' : Fin (p+3)) (y y' : Fin (p+2)) (hxy : y.val < x.val)
    (hx : x'.val = y.val) (hy : y'.val = x.val - 1) (i : Fin (p+1)) :
    x.succAbove (y.succAbove i) = x'.succAbove (y'.succAbove i) := by
  apply Fin.ext
  unfold Fin.succAbove
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

theorem cechDD_W {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (σ : Fin (p+3) → ι) (b : CechCochain F 𝔘 p)
    {x x' : Fin (p+3)} {y y' : Fin (p+2)} (hxy : y.val < x.val) (hx : x'.val = y.val)
    (hy : y'.val = x.val - 1) :
    (F.map (homOfLE (cechInter_le 𝔘 σ x)).op).hom
        ((F.map (homOfLE (cechInter_le 𝔘 (σ ∘ x.succAbove) y)).op).hom
          (b ((σ ∘ x.succAbove) ∘ y.succAbove)))
      = (F.map (homOfLE (cechInter_le 𝔘 σ x')).op).hom
        ((F.map (homOfLE (cechInter_le 𝔘 (σ ∘ x'.succAbove) y')).op).hom
          (b ((σ ∘ x'.succAbove) ∘ y'.succAbove))) := by
  rw [cechZ_res_comp, cechZ_res_comp]
  have ht : (σ ∘ x.succAbove) ∘ y.succAbove = (σ ∘ x'.succAbove) ∘ y'.succAbove := by
    funext i
    show σ (x.succAbove (y.succAbove i)) = σ (x'.succAbove (y'.succAbove i))
    rw [cechDD_fin x x' y y' hxy hx hy i]
  exact cechZ_resc F 𝔘 b _ ht

theorem cechDD_cancel {A : Type*} [AddCommGroup A] (e1 e2 : ℕ) (h : e2 + 1 = e1) (w : A) :
    ((-1 : ℤ) ^ e1) • w + ((-1 : ℤ) ^ e2) • w = 0 := by
  subst h
  rw [pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

theorem cechDD_gen {A : Type*} [AddCommGroup A] {p : ℕ} (f : Fin (p+3) → Fin (p+2) → A)
    (g : Fin (p+3) × Fin (p+2) → Fin (p+3) × Fin (p+2))
    (h1 : ∀ a, f a.1 a.2 + f (g a).1 (g a).2 = 0) (h2 : ∀ a, g a ≠ a) (h3 : ∀ a, g (g a) = a) :
    ∑ x, ∑ y, f x y = 0 := by
  have key : ∑ a : Fin (p+3) × Fin (p+2), f a.1 a.2 = 0 :=
    Finset.sum_involution (fun a _ => g a) (fun a _ => h1 a) (fun a _ _ => h2 a)
      (fun a _ => Finset.mem_univ _) (fun a _ => h3 a)
  exact (Fintype.sum_prod_type' f).symm.trans key

theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0 := by
  intro X ι F 𝔘 p b
  funext σ
  change (∑ k : Fin (p+3), ((-1:ℤ)^(k:ℕ)) • (F.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom ((cechD F 𝔘 p b) (σ ∘ k.succAbove))) = (0 : F.obj (op (cechInter 𝔘 σ)))
  simp only [cechD, map_sum, map_zsmul, Finset.smul_sum]
  refine cechDD_gen (fun x y => ((-1:ℤ)^(x:ℕ)) • ((-1:ℤ)^(y:ℕ)) •
      (F.map (homOfLE (cechInter_le 𝔘 σ x)).op).hom
        ((F.map (homOfLE (cechInter_le 𝔘 (σ ∘ x.succAbove) y)).op).hom
          (b ((σ ∘ x.succAbove) ∘ y.succAbove))))
    (fun a => if h : a.2.val < a.1.val then (Fin.castSucc a.2, (⟨a.1.val - 1, by have := a.1.isLt; omega⟩ : Fin (p+2)))
      else ((⟨a.2.val + 1, by have := a.2.isLt; omega⟩ : Fin (p+3)), (⟨a.1.val, by have := a.2.isLt; omega⟩ : Fin (p+2)))) ?_ ?_ ?_
  · intro a
    obtain ⟨x, y⟩ := a
    dsimp only
    by_cases hA : y.val < x.val
    · rw [dif_pos hA]
      dsimp only
      rw [← cechDD_W F 𝔘 σ b (x' := Fin.castSucc y) (y' := ⟨x.val - 1, by have := x.isLt; omega⟩) hA rfl rfl]
      rw [smul_smul, smul_smul, ← pow_add, ← pow_add]
      exact cechDD_cancel _ _ (by first | omega | (simp only [Fin.val_mk, Fin.val_castSucc]; omega)) _
    · rw [dif_neg hA]
      dsimp only
      rw [cechDD_W F 𝔘 σ b (x := ⟨y.val + 1, by have := y.isLt; omega⟩) (x' := x)
        (y := ⟨x.val, by have := y.isLt; omega⟩) (y' := y)
        (by first | omega | (simp only [Fin.val_mk]; omega)) rfl
        (by first | omega | (simp only [Fin.val_mk]; omega))]
      rw [smul_smul, smul_smul, ← pow_add, ← pow_add]
      refine (add_comm _ _).trans ?_
      exact cechDD_cancel _ _ (by first | omega | (simp only [Fin.val_mk]; omega)) _
  · intro a
    obtain ⟨x, y⟩ := a
    dsimp only
    by_cases hA : y.val < x.val
    · rw [dif_pos hA]
      intro h
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at h
      omega
    · rw [dif_neg hA]
      intro h
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_mk] at h
      omega
  · intro a
    obtain ⟨x, y⟩ := a
    dsimp only
    split_ifs with k1 k2 <;> refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> (try dsimp only) <;>
      (try simp only [Fin.val_mk, Fin.val_castSucc] at *) <;> omega
end N2
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p),
    cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0
  := @N2.cechD_cechD
namespace N3
theorem closure_diff_closed_empty_interior : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) \ (U : Set X)) ∧ interior (closure (U : Set X) \ (U : Set X)) = ∅ := by
  intro X U
  refine ⟨IsClosed.sdiff isClosed_closure U.isOpen, ?_⟩
  ext x
  constructor
  · intro hx
    have hO : IsOpen (interior (closure (U : Set X) \ (U : Set X))) := isOpen_interior
    have hxc : x ∈ closure (U : Set X) := (interior_subset hx).1
    obtain ⟨y, hyO, hyU⟩ := (mem_closure_iff.1 hxc) _ hO hx
    exact ((interior_subset hyO).2 hyU).elim
  · intro hx
    simp at hx
end N3
theorem closure_diff_closed_empty_interior : ∀ {X : TopCat.{u}} (U : Opens X),
    IsClosed (closure (U : Set X) \ (U : Set X)) ∧ interior (closure (U : Set X) \ (U : Set X)) = ∅
  := @N3.closure_diff_closed_empty_interior
namespace N6
theorem stalk_of_epi_coker : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom) → IsZero (TopCat.Presheaf.stalk (cokernel η).1 x) := by
  intro X F G η x hE
  have hη := (AddCommGrpCat.epi_iff_surjective _).mp hE
  have hq : Epi (cokernel.π η) := inferInstance
  have hloc : CategoryTheory.Sheaf.IsLocallySurjective (cokernel.π η) :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} (cokernel.π η)).mpr hq
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (cokernel.π η).hom).mp hloc x
  have hcomp : η.hom ≫ (cokernel.π η).hom = 0 :=
    congrArg (fun φ : F ⟶ cokernel η => φ.hom) (cokernel.condition η)
  have hmap : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).hom = 0 := by
    rw [← Functor.map_comp, hcomp, Functor.map_zero]
  have key : ∀ a : ↑(TopCat.Presheaf.stalk (cokernel η).1 x), a = 0 := by
    intro a
    obtain ⟨g, rfl⟩ := hsurj a
    obtain ⟨f, rfl⟩ := hη g
    have h0 : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).hom)
        (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom) f) = 0 := by
      rw [← ConcreteCategory.comp_apply, hmap]
      rfl
    exact h0
  haveI : Subsingleton ↑(TopCat.Presheaf.stalk (cokernel η).1 x) :=
    ⟨fun a b => (key a).trans (key b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N6
theorem stalk_of_epi_coker : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : X),
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom) →
    IsZero (TopCat.Presheaf.stalk (cokernel η).1 x)
  := @N6.stalk_of_epi_coker
namespace N7
theorem cechZ_res_comp {X : TopCat.{u}} (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : G.obj (op C)) :
    (G.map (homOfLE h1).op).hom ((G.map (homOfLE h2).op).hom x)
      = (G.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op := by
    rw [← op_comp, homOfLE_comp]
  rw [← e, Functor.map_comp]
  rfl

theorem unit_stalk_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro a h0
    obtain ⟨V, hV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq F.1 a
    rw [← hs, TopCat.Presheaf.stalkFunctor_map_germ_apply] at h0
    have h1 : (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hV))
        ((unitPushRestrict F U).hom.app (op V) s)
        = (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hV)) 0 := by
      rw [h0]
      exact (map_zero _).symm
    obtain ⟨W, hxW, iU, iV, he⟩ := TopCat.Presheaf.germ_eq (pushRestrict F U).1 x hV hV _ _ h1
    have he' : (ConcreteCategory.hom ((pushRestrict F U).1.map iU.op))
        ((unitPushRestrict F U).hom.app (op V) s) = 0 := he.trans (map_zero _)
    have e := cechZ_res_comp F.1 (inf_le_inf_right U (leOfHom iU)) (inf_le_left : V ⊓ U ≤ V) s
    have hz : (ConcreteCategory.hom (F.1.map (homOfLE (inf_le_left.trans (leOfHom iU) : W ⊓ U ≤ V)).op)) s = 0 :=
      e.symm.trans he'
    rw [← hs]
    have hWU : x ∈ W ⊓ U := Set.mem_inter hxW hx
    rw [← TopCat.Presheaf.germ_res_apply F.1 (homOfLE (inf_le_left.trans (leOfHom iU) : W ⊓ U ≤ V))
      x hWU s]
    rw [hz, map_zero]
    rfl
  · intro b
    obtain ⟨V, hV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 b
    have hVU : x ∈ V ⊓ U := Set.mem_inter hV hx
    refine ⟨(TopCat.Presheaf.germ F.1 (V ⊓ U) x hVU) t, ?_⟩
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hVU (unitPushRestrict F U).hom t).trans ?_
    exact TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V))
      x hVU t
end N7
theorem unit_stalk_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∈ U → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N7.unit_stalk_iso
namespace N8
theorem push_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  obtain ⟨W, hW⟩ : ∃ W : Opens X, (W : Set X) = (closure (U : Set X))ᶜ :=
    ⟨⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩, rfl⟩
  have hxW : x ∈ W := by rw [← SetLike.mem_coe, hW]; exact hx
  have key : ∀ t : ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x), t = 0 := by
    intro t
    obtain ⟨V', hV', s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
    have hxV : x ∈ V' ⊓ W := ⟨hV', hxW⟩
    have hdisj : (V' ⊓ W) ⊓ U = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨⟨_, hyW⟩, hyU⟩
      have hyW' : y ∈ (W : Set X) := hyW
      rw [hW] at hyW'
      exact hyW' (subset_closure hyU)
    have hz : IsZero (F.obj.obj (op ((V' ⊓ W) ⊓ U))) := by
      rw [hdisj]
      exact (TopCat.Sheaf.isTerminalOfEmpty F).isZero
    have hgerm := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1
      (homOfLE (inf_le_left : V' ⊓ W ≤ V') : (V' ⊓ W) ⟶ V') x hxV s
    have hsub : Subsingleton ↑((pushRestrict F U).1.obj (op (V' ⊓ W))) := AddCommGrpCat.subsingleton_of_isZero hz
    have hzero : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V' ⊓ W ≤ V')).op) s = 0 :=
      Subsingleton.elim _ _
    rw [← hs, ← hgerm, hzero, map_zero]
  have hsubs : Subsingleton ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x) :=
    ⟨fun a b => by rw [key a, key b]⟩
  have := hsubs
  exact AddCommGrpCat.isZero_of_subsingleton _
end N8
theorem push_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N8.push_stalk_zero
namespace N4













theorem coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x : X, x ∉ closure (U : Set X) \ (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  refine stalk_of_epi_coker (unitPushRestrict F U) x ?_
  by_cases hxU : x ∈ U
  · haveI := unit_stalk_iso F U x hxU
    infer_instance
  · have hcl : x ∉ closure (U : Set X) := fun h => hx ⟨h, hxU⟩
    have hz := push_stalk_zero F U x hcl
    exact ⟨fun g h _ => hz.eq_of_src g h⟩
end N4
theorem coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∀ x : X, x ∉ closure (U : Set X) \ (U : Set X) →
      IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N4.coker_stalk_zero
namespace N9
theorem epi_surj_Ext : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (F I : TopCat.Sheaf AddCommGrpCat.{u} X) (e : F ⟶ I), Epi e → (∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) → ∀ w : Sheaf.H I (n + 1), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ e) (add_zero _) = w := by
  intro X _ n F I e he hK w
  have hS : (ShortComplex.mk (kernel.ι e) e (kernel.condition e)).ShortExact := by
    haveI := he
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel e) inferInstance inferInstance
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS w rfl
    (@Subsingleton.elim _ (hK (kernel e)) _ _)
  exact ⟨x, hx⟩
end N9
theorem epi_surj_Ext : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (F I : TopCat.Sheaf AddCommGrpCat.{u} X) (e : F ⟶ I), Epi e →
    (∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) →
    ∀ w : Sheaf.H I (n + 1), ∃ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ e) (add_zero _) = w
  := @N9.epi_surj_Ext
namespace N10
theorem image_comp_Ext : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (F I G : TopCat.Sheaf AddCommGrpCat.{u} X) (x : Sheaf.H F (n + 1)) (e : F ⟶ I) (m : I ⟶ G), Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ e) (add_zero _)) (Abelian.Ext.mk₀ m) (add_zero _) = Abelian.Ext.comp x (Abelian.Ext.mk₀ (e ≫ m)) (add_zero _) := by
  intro X _ n F I G x e m
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
end N10
theorem image_comp_Ext : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (F I G : TopCat.Sheaf AddCommGrpCat.{u} X) (x : Sheaf.H F (n + 1)) (e : F ⟶ I) (m : I ⟶ G),
    Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ e) (add_zero _)) (Abelian.Ext.mk₀ m) (add_zero _)
      = Abelian.Ext.comp x (Abelian.Ext.mk₀ (e ≫ m)) (add_zero _)
  := @N10.image_comp_Ext
namespace N11
theorem ext_exact_at_middle : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G), Subsingleton (Sheaf.H (cokernel η) (n + 1)) → (∀ w : Sheaf.H (Abelian.image η) (n + 1), Abelian.Ext.comp w (Abelian.Ext.mk₀ (Abelian.image.ι η)) (add_zero _) = 0) → Subsingleton (Sheaf.H G (n + 1)) := by
  intro X _ n F G η hcok hyp
  have hex := (ShortComplex.exact_iff_exact_image_ι (ShortComplex.mk η (cokernel.π η) (cokernel.condition η))).mp (ShortComplex.exact_cokernel η)
  have hS := ShortComplex.ShortExact.mk' hex inferInstance inferInstance
  refine ⟨fun a b => ?_⟩
  have key : ∀ y : Sheaf.H G (n + 1), y = 0 := by
    intro y
    obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS y (@Subsingleton.elim _ hcok _ _)
    rw [← hx₁]
    exact hyp x₁
  rw [key a, key b]
end N11
theorem ext_exact_at_middle : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G),
    Subsingleton (Sheaf.H (cokernel η) (n + 1)) →
    (∀ w : Sheaf.H (Abelian.image η) (n + 1),
      Abelian.Ext.comp w (Abelian.Ext.mk₀ (Abelian.image.ι η)) (add_zero _) = 0) →
    Subsingleton (Sheaf.H G (n + 1))
  := @N11.ext_exact_at_middle
namespace N5





















theorem H_mono_of_coker : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G),
    (∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) →
    (∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _) = 0) →
    Subsingleton (Sheaf.H (cokernel η) (n + 1)) →
    Subsingleton (Sheaf.H G (n + 1)) := by
  intro X _ n F G η h2 hF hQ
  refine ext_exact_at_middle n F G η hQ ?_
  intro w
  obtain ⟨x, hx⟩ := epi_surj_Ext n F (Abelian.image η) (Abelian.factorThruImage η)
    (by infer_instance) h2 w
  rw [← hx, image_comp_Ext, Abelian.image.fac]
  exact hF x
end N5
theorem H_mono_of_coker : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G),
    (∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) →
    (∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _) = 0) →
    Subsingleton (Sheaf.H (cokernel η) (n + 1)) →
    Subsingleton (Sheaf.H G (n + 1))
  := @N5.H_mono_of_coker
namespace N0































theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 h1 ι 𝔘 _hcov κ F hLeray ω
  obtain ⟨hZc, hZi⟩ := closure_diff_closed_empty_interior (𝔘 ω)
  have hQ : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    h1 _ hZc hZi _ (coker_stalk_zero F (𝔘 ω))
  have hkill : ∀ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    obtain ⟨b, hb⟩ := cech_unit_null F 𝔘 ω n c hc
    have h' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [hb]; exact cechD_cechD _ 𝔘 n b
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc h']
    revert h'
    rw [hb]
    intro h'
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b h'
  exact H_mono_of_coker n F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) h2 hkill hQ
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
