import Mathlib

/-! No-outline target, team run T08 (framing stage, v7.4, xhigh, true record + encouragement): assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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
theorem unit_nat_aux {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    {A B : Opens X} (h : A ≤ B) (x : F.1.obj (op B)) :
    (pushRestrict F U).1.map (homOfLE h).op ((unitPushRestrict F U).hom.app (op B) x) =
      (unitPushRestrict F U).hom.app (op A) (F.1.map (homOfLE h).op x) := by
  simp

theorem cechMap_unit_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
  intro X ι 𝔘 n F ω c hc
  funext σ
  have hσ := congrFun hc σ
  have step : ∀ k : Fin (n + 1 + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
        ((unitPushRestrict F (𝔘 ω)).hom.app (op (cechInter 𝔘 (σ ∘ k.succAbove))) (c (σ ∘ k.succAbove)))
      = (unitPushRestrict F (𝔘 ω)).hom.app (op (cechInter 𝔘 σ))
          (((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom (c (σ ∘ k.succAbove))) := by
    intro k
    rw [map_zsmul, unit_nat_aux]
  show ∑ k : Fin (n + 1 + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
        ((unitPushRestrict F (𝔘 ω)).hom.app (op (cechInter 𝔘 (σ ∘ k.succAbove))) (c (σ ∘ k.succAbove)))
      = (0 : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1 + 1)) σ
  rw [Finset.sum_congr rfl (fun k _ => step k), ← map_sum]
  have hσ' : ∑ k : Fin (n + 1 + 2), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
      (c (σ ∘ k.succAbove)) = (0 : CechCochain F.1 𝔘 (n + 1 + 1)) σ := hσ
  rw [hσ']
  exact map_zero _
end N1
theorem cechMap_unit_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0
  := @N1.cechMap_unit_cocycle
namespace N2
lemma cons_helper {X : TopCat.{u}} {ι : Type v} {𝔘 : ι → Opens X} {p : ℕ} {W : Opens X} (ω : ι)
    {τ : Fin (p + 1) → ι} (h1 : W ≤ 𝔘 ω) (h2 : W ≤ cechInter 𝔘 τ) : W ≤ cechInter 𝔘 (Fin.cons ω τ) := by
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · simpa using h1
  · simp only [Fin.cons_succ]
    exact h2.trans (iInf_le (fun j => 𝔘 (τ j)) i)

lemma transport_res {X : TopCat.{u}} {ι : Type v} {F : TopCat.Presheaf AddCommGrpCat.{u} X}
    {U : ι → Opens X} {p : ℕ} (c : CechCochain F U p) {W : Opens X} {σa σb : Fin (p + 1) → ι}
    (h : σa = σb) (hWa : W ≤ cechInter U σa) (hWb : W ≤ cechInter U σb) :
    (F.map (homOfLE hWa).op).hom (c σa) = (F.map (homOfLE hWb).op).hom (c σb) := by
  subst h; rfl

lemma res_comp {X : TopCat.{u}} {F : TopCat.Presheaf AddCommGrpCat.{u} X} {A B C : Opens X}
    (h1 : B ≤ A) (h2 : C ≤ B) (x : F.obj (op A)) :
    (F.map (homOfLE h2).op).hom ((F.map (homOfLE h1).op).hom x) = (F.map (homOfLE (h2.trans h1)).op).hom x := by
  have e : F.map (homOfLE h1).op ≫ F.map (homOfLE h2).op = F.map (homOfLE (h2.trans h1)).op := by
    rw [← F.map_comp]; rfl
  rw [← e]; rfl


lemma cocyc_restrict {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) {p : ℕ} (c : CechCochain F U (p + 1)) (hc : cechD F U (p + 1) c = 0)
    (ω : ι) (σ : Fin (p + 2) → ι) (W : Opens X) (hWU : W ≤ U ω) (hWσ : W ≤ cechInter U σ) :
    (F.map (homOfLE hWσ).op).hom (c σ) = ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.map (homOfLE (cons_helper ω hWU (hWσ.trans (cechInter_le U σ k)))).op).hom
        (c (Fin.cons ω (σ ∘ k.succAbove))) := by
  have hρ : W ≤ cechInter U (Fin.cons ω σ) := cons_helper ω hWU hWσ
  have hz : ∑ j : Fin (p + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      (F.map (homOfLE (cechInter_le U (Fin.cons ω σ) j)).op).hom (c (Fin.cons ω σ ∘ j.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω σ)
  have hterm : ∀ j : Fin (p + 3), (F.map (homOfLE hρ).op).hom
      (((-1 : ℤ) ^ (j : ℕ)) • (F.map (homOfLE (cechInter_le U (Fin.cons ω σ) j)).op).hom
        (c (Fin.cons ω σ ∘ j.succAbove)))
      = ((-1 : ℤ) ^ (j : ℕ)) • (F.map (homOfLE (hρ.trans (cechInter_le U (Fin.cons ω σ) j))).op).hom
        (c (Fin.cons ω σ ∘ j.succAbove)) := by
    intro j
    rw [map_zsmul, res_comp]
  have hzW : ∑ j : Fin (p + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      (F.map (homOfLE (hρ.trans (cechInter_le U (Fin.cons ω σ) j))).op).hom
        (c (Fin.cons ω σ ∘ j.succAbove)) = 0 := by
    have h2 := congrArg (fun y => (F.map (homOfLE hρ).op).hom y) hz
    simp only [map_sum, map_zero] at h2
    exact (Finset.sum_congr rfl (fun j _ => (hterm j).symm)).trans h2
  rw [Fin.sum_univ_succ] at hzW
  have hs0 : Fin.cons ω σ ∘ (Fin.succAbove (0 : Fin (p + 3))) = σ := by
    funext i; simp [Fin.succAbove_zero]
  have hX0 := transport_res c hs0 (hρ.trans (cechInter_le U (Fin.cons ω σ) 0)) hWσ
  have hsi : ∀ i : Fin (p + 2), Fin.cons ω σ ∘ (Fin.succAbove i.succ) = Fin.cons ω (σ ∘ i.succAbove) := by
    intro i
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
  have hXi : ∀ i : Fin (p + 2), (F.map (homOfLE (hρ.trans (cechInter_le U (Fin.cons ω σ) i.succ))).op).hom
        (c (Fin.cons ω σ ∘ i.succ.succAbove)) = (F.map (homOfLE (cons_helper ω hWU (hWσ.trans (cechInter_le U σ i)))).op).hom
        (c (Fin.cons ω (σ ∘ i.succAbove))) := fun i =>
    transport_res c (hsi i) _ _
  have hsum : ∑ i : Fin (p + 2), ((-1 : ℤ) ^ ((i.succ : Fin (p + 3)) : ℕ)) •
      (F.map (homOfLE (hρ.trans (cechInter_le U (Fin.cons ω σ) i.succ))).op).hom
        (c (Fin.cons ω σ ∘ i.succ.succAbove)) = -∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      (F.map (homOfLE (cons_helper ω hWU (hWσ.trans (cechInter_le U σ i)))).op).hom
        (c (Fin.cons ω (σ ∘ i.succAbove))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hXi i, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  rw [hsum, hX0] at hzW
  simp only [pow_zero, one_smul, Fin.val_zero] at hzW
  exact add_neg_eq_zero.mp hzW

def hb {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (n : ℕ)
    (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n :=
  fun τ => (F.1.map (homOfLE (show cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) ⊓ 𝔘 ω from
    le_inf (cons_helper ω inf_le_right inf_le_left) inf_le_right)).op).hom
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c (Fin.cons ω τ))

theorem cech_unit_class_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) (cechMap_unit_cocycle 𝔘 n F ω c hc) = 0 := by
  intro X _ ι 𝔘 n κ F ω c hc
  have gen : ∀ (x : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (h : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) x = 0),
      x = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (hb F 𝔘 n ω c) → κ.map (pushRestrict F (𝔘 ω)) x h = 0 := by
    intro x h hx
    subst hx
    exact κ.map_coboundary _ _ h
  apply gen
  funext σ
  have term : ∀ k : Fin (n + 2), (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
      (hb F 𝔘 n ω c (σ ∘ Fin.succAbove k))
      = (F.1.map (homOfLE (cons_helper ω inf_le_right (inf_le_left.trans (cechInter_le 𝔘 σ k)))).op).hom
        (c (Fin.cons ω (σ ∘ Fin.succAbove k))) := by
    intro k
    show (F.1.map _).hom ((F.1.map _).hom ((F.1.map _).hom (c _))) = _
    rw [res_comp, res_comp]
  show (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ)
    = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom (hb F 𝔘 n ω c (σ ∘ Fin.succAbove k))
  rw [cocyc_restrict F.1 𝔘 c hc ω σ (cechInter 𝔘 σ ⊓ 𝔘 ω) inf_le_right inf_le_left]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [term k]
end N2
theorem cech_unit_class_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1))
    (hc : cechD F.1 𝔘 (n + 1) c = 0),
    κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c)
      (cechMap_unit_cocycle 𝔘 n F ω c hc) = 0
  := @N2.cech_unit_class_zero
namespace N5
theorem stalk_epi_of_epi : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) [Epi f] (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) := by
  intro X A B f _ x
  have hloc : Sheaf.IsLocallySurjective f := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} f).mpr inferInstance
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks f.hom).mp hloc x
  exact (AddCommGrpCat.epi_iff_surjective _).mpr hsurj
end N5
theorem stalk_epi_of_epi : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) [Epi f] (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)
  := @N5.stalk_epi_of_epi
namespace N6
theorem stalk_unit_iso_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hxU
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro a ha
    obtain ⟨V, mV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 a
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at ha
    obtain ⟨W, mW, iU, iV, heq⟩ := TopCat.Presheaf.germ_eq (pushRestrict F U).1 x mV mV _ 0
      (ha.trans (map_zero _).symm)
    have hn := ConcreteCategory.congr_hom ((unitPushRestrict F U).hom.naturality iU.op) s
    simp only [ConcreteCategory.comp_apply] at hn
    have hin : (F.1.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op) ((F.1.map iU.op) s) = 0 := by
      have e1 : (F.1.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op) ((F.1.map iU.op) s)
          = ((unitPushRestrict F U).hom.app (op W)) ((F.1.map iU.op) s) := rfl
      rw [e1, hn, heq]
      exact map_zero _
    have hWU : x ∈ W ⊓ U := by simp [mW, hxU]
    rw [← TopCat.Presheaf.germ_res_apply F.1 iU x mW s,
      ← TopCat.Presheaf.germ_res_apply F.1 (homOfLE (inf_le_left : W ⊓ U ≤ W)) x hWU _, hin]
    exact map_zero _
  · intro q
    obtain ⟨V, mV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 q
    have hVU : x ∈ V ⊓ U := by simp [mV, hxU]
    exact ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hVU) s,
      (TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hVU (unitPushRestrict F U).hom s).trans
        ((TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hVU s).trans hs)⟩
end N6
theorem stalk_unit_iso_of_mem : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N6.stalk_unit_iso_of_mem
namespace N7
theorem stalk_push_zero_of_not_mem_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  let V0 : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxV0 : x ∈ V0 := hx
  have hdisj : ∀ W : Opens X, W ≤ V0 → W ⊓ U = ⊥ := by
    intro W hW
    ext y
    simp
    intro hyW hyU
    have h1 : y ∈ closure (U : Set X) := subset_closure hyU
    have h2 : y ∈ V0 := hW hyW
    exact (show y ∉ closure (U : Set X) from h2) h1
  have hsubs := AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEmpty F).isZero
  have hgen : ∀ Y : Opens X, Y = ⊥ → ∀ c : F.1.obj (op Y), c = 0 := by
    intro Y hY c
    subst hY
    exact Subsingleton.elim c 0
  have hsub : ∀ W : Opens X, W ≤ V0 → ∀ b : (pushRestrict F U).1.obj (op W), b = 0 := by
    intro W hW b
    exact hgen (W ⊓ U) (hdisj W hW) b
  have hall : ∀ a : (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x), a = 0 := by
    intro a
    obtain ⟨V, mV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
    have hVV0 : x ∈ V ⊓ V0 := by
      rw [TopologicalSpace.Opens.mem_inf]
      exact ⟨mV, hxV0⟩
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ V0 ≤ V)) x hVV0 s]
    exact (congrArg (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ V0) x hVV0))
      (hsub (V ⊓ V0) inf_le_right _)).trans (map_zero _)
  have hsubst : Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x) :=
    ⟨fun a b => (hall a).trans (hall b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N7
theorem stalk_push_zero_of_not_mem_closure : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N7.stalk_push_zero_of_not_mem_closure
namespace N4









theorem unit_coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x) := by
  intro X F U x hx
  by_cases hxU : x ∈ U
  · have hiso := stalk_unit_iso_of_mem F U x hxU
    have hfac : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom =
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom := by
      rw [← Functor.map_comp]
      exact congrArg (fun g => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g.hom) (Abelian.image.fac (unitPushRestrict F U))
    have hmepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom) :=
      epi_of_epi_fac hfac
    have h0 : Abelian.image.ι (unitPushRestrict F U) ≫ cokernel.π (Abelian.image.ι (unitPushRestrict F U)) = 0 :=
      cokernel.condition _
    have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom = 0 := by
      rw [← Functor.map_comp]
      exact (congrArg (fun g => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g.hom) h0).trans
        (Functor.map_zero _ _ _)
    have hπ0 := zero_of_epi_comp _ hcomp
    haveI : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom) :=
      stalk_epi_of_epi _ x
    exact @IsZero.of_epi_eq_zero _ _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom) (stalk_epi_of_epi _ x) hπ0
  · have hcl : x ∉ closure (U : Set X) := fun hc => hx ⟨hc, fun hi => hxU (interior_subset hi)⟩
    have hG := stalk_push_zero_of_not_mem_closure F U x hcl
    haveI : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom) := stalk_epi_of_epi _ x
    exact @IsZero.of_epi _ _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (Abelian.image.ι (unitPushRestrict F U))).hom) (stalk_epi_of_epi _ x) hG
end N4
theorem unit_coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x)
  := @N4.unit_coker_stalk_zero
namespace N3
theorem surj_LES {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] (A : C) (n : ℕ)
    (hA : ∀ Y : C, Subsingleton (Abelian.Ext A Y (n + 2))) {F G : C} (η : F ⟶ G)
    (hB : Subsingleton (Abelian.Ext A (cokernel (Abelian.image.ι η)) (n + 1))) :
    Function.Surjective (fun ξ : Abelian.Ext A F (n + 1) => Abelian.Ext.comp ξ (Abelian.Ext.mk₀ η) (add_zero _)) := by
  intro b
  have hS2 := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (Abelian.image.ι η)) inferInstance inferInstance
  have hb0 : Abelian.Ext.comp b (Abelian.Ext.mk₀ (cokernel.π (Abelian.image.ι η))) (add_zero _) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ A hS2 b hb0
  have hS1 := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (Abelian.factorThruImage η)) inferInstance inferInstance
  have hz : x₁.comp hS1.extClass rfl = 0 := Subsingleton.elim _ _
  obtain ⟨x₀, hx₀⟩ := Abelian.Ext.covariant_sequence_exact₃ A hS1 x₁ rfl hz
  refine ⟨x₀, ?_⟩
  have hη : Abelian.Ext.mk₀ η = (Abelian.Ext.mk₀ (Abelian.factorThruImage η)).comp
      (Abelian.Ext.mk₀ (Abelian.image.ι η)) (add_zero 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  dsimp only
  rw [hη, ← Abelian.Ext.comp_assoc _ _ _ _ _ _, hx₀]
  exact hx₁
  all_goals rfl




theorem unit_surjective_H : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι), Function.Surjective (fun ξ : Sheaf.H F (n + 1) => (Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))) := by
  intro X _ n hA hB ι 𝔘 _ F ω
  have hint : interior (frontier ((𝔘 ω : Opens X) : Set X)) = ∅ := by
    rw [← frontier_compl]
    exact interior_frontier (𝔘 ω).isOpen.isClosed_compl
  have hBq := hB (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier hint _
    (fun x hx => unit_coker_stalk_zero F (𝔘 ω) x hx)
  refine surj_LES _ n (fun Y => hA Y) _ hBq
end N3
theorem unit_surjective_H : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
    ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) →
    ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι),
    Function.Surjective (fun ξ : Sheaf.H F (n + 1) =>
      (Abelian.Ext.comp ξ (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) :
        Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)))
  := @N3.unit_surjective_H
namespace N0

























theorem top_cohomology_pushRestrict_eq_zero :
    ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
      (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
      (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
        (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
      ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) →
      ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X),
        (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) →
        ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hB ι 𝔘 hcov κ F hF ω
  have hzero : ∀ ξ : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), ξ = 0 := by
    intro ξ
    obtain ⟨ξ0, hξ0⟩ := unit_surjective_H n h2 hB 𝔘 hcov F ω ξ
    obtain ⟨c, hc, rfl⟩ := hF ξ0
    dsimp only at hξ0
    rw [← hξ0, ← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc (cechMap_unit_cocycle 𝔘 n F ω c hc)]
    exact cech_unit_class_zero 𝔘 n κ F ω c hc
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
