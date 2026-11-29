import Mathlib

/-! No-outline round (platform v7.1, true-record framing, xhigh), team run OT2: assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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
/-- Outer index of the partner of a pair (a, c) in the square-zero cancellation. -/
def cechOuter (p : ℕ) (a : Fin (p+3)) (c : Fin (p+2)) : Fin (p+3) :=
  if h : a.val ≤ c.val then ⟨c.val + 1, by have := c.isLt; omega⟩ else ⟨c.val, by have := c.isLt; omega⟩

/-- Inner index of the partner of a pair (a, c) in the square-zero cancellation. -/
def cechInner (p : ℕ) (a : Fin (p+3)) (c : Fin (p+2)) : Fin (p+2) :=
  if h : a.val ≤ c.val then ⟨a.val, by have := c.isLt; omega⟩ else ⟨a.val - 1, by have := a.isLt; omega⟩

theorem cechOuter_val (p : ℕ) (a : Fin (p+3)) (c : Fin (p+2)) :
    (cechOuter p a c).val = if a.val ≤ c.val then c.val + 1 else c.val := by
  unfold cechOuter
  split_ifs <;> rfl

theorem cechInner_val (p : ℕ) (a : Fin (p+3)) (c : Fin (p+2)) :
    (cechInner p a c).val = if a.val ≤ c.val then a.val else a.val - 1 := by
  unfold cechInner
  split_ifs <;> rfl

theorem cech_sum_pairs_zero {M : Type*} [AddCommGroup M] (p : ℕ) (T : Fin (p+3) → Fin (p+2) → M)
    (hT : ∀ (a : Fin (p+3)) (c : Fin (p+2)) (h : a.val ≤ c.val),
      T a c + T c.succ ⟨a.val, by have := c.isLt; omega⟩ = 0) :
    ∑ a : Fin (p+3), ∑ c : Fin (p+2), T a c = 0 := by
  rw [← Fintype.sum_prod_type' (f := T)]
  refine Finset.sum_involution (fun x _ => (cechOuter p x.1 x.2, cechInner p x.1 x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, c⟩ _
    have := a.isLt
    have := c.isLt
    show T a c + T (cechOuter p a c) (cechInner p a c) = 0
    unfold cechOuter cechInner
    split_ifs with h
    · exact hT a c h
    · have h2 := hT ⟨c.val, by omega⟩ ⟨a.val - 1, by omega⟩ (by show c.val ≤ a.val - 1; omega)
      have e1 : (⟨a.val - 1, by omega⟩ : Fin (p+2)).succ = a := Fin.ext (by simp; omega)
      have e2 : (⟨c.val, by omega⟩ : Fin (p+2)) = c := Fin.ext rfl
      rw [e1, e2] at h2
      rw [add_comm]
      exact h2
  · rintro ⟨a, c⟩ _ _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have e1 := congrArg Fin.val h1
    have e2 := congrArg Fin.val h2
    unfold cechOuter at e1
    unfold cechInner at e2
    have := a.isLt
    have := c.isLt
    split_ifs at e1 e2 with h <;> (try simp only [Fin.val_succ, Fin.val_mk] at e1 e2) <;> omega
  · intros
    exact Finset.mem_univ _
  · rintro ⟨a, c⟩ _
    show (cechOuter p (cechOuter p a c) (cechInner p a c), cechInner p (cechOuter p a c) (cechInner p a c)) = (a, c)
    simp only [Prod.mk.injEq, Fin.ext_iff, cechOuter_val, cechInner_val]
    split_ifs <;> omega

theorem fin_succAbove_swap (p : ℕ) (a : Fin (p+3)) (c : Fin (p+2)) (h : a.val ≤ c.val) (x : Fin (p+1)) :
    a.succAbove (c.succAbove x) = c.succ.succAbove ((⟨a.val, by have := c.isLt; omega⟩ : Fin (p+2)).succAbove x) := by
  have := c.isLt
  have := a.isLt
  have := x.isLt
  simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> simp_all <;> omega

theorem presheaf_map_map {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {S M N : Opens X}
    (hSM : S ≤ M) (hMN : M ≤ N) (x : F.obj (op N)) :
    (F.map (homOfLE hSM).op).hom ((F.map (homOfLE hMN).op).hom x) = (F.map (homOfLE (le_trans hSM hMN)).op).hom x := by
  rw [show (homOfLE (le_trans hSM hMN)).op = (homOfLE hMN).op ≫ (homOfLE hSM).op from rfl, F.map_comp]
  rfl

theorem cech_map_congr {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p) (S : Opens X) (τ τ' : Fin (p+1) → ι) (h : τ = τ')
    (h1 : S ≤ cechInter 𝔘 τ) (h2 : S ≤ cechInter 𝔘 τ') :
    (F.map (homOfLE h1).op).hom (b τ) = (F.map (homOfLE h2).op).hom (b τ') := by
  subst h
  rfl

theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0 := by
  intro X ι F 𝔘 p b
  funext σ
  show ∑ a : Fin (p+3), ((-1:ℤ)^(a:ℕ)) • (F.map (homOfLE (cechInter_le 𝔘 σ a)).op).hom (cechD F 𝔘 p b (σ ∘ a.succAbove)) = (0 : F.obj (op (cechInter 𝔘 σ)))
  let T : Fin (p+3) → Fin (p+2) → F.obj (op (cechInter 𝔘 σ)) := fun a c =>
    ((-1:ℤ)^(a:ℕ) * (-1:ℤ)^(c:ℕ)) • (F.map (homOfLE (le_trans (cechInter_le 𝔘 σ a) (cechInter_le 𝔘 (σ ∘ a.succAbove) c))).op).hom (b (σ ∘ a.succAbove ∘ c.succAbove))
  have step : ∀ a : Fin (p+3), ((-1:ℤ)^(a:ℕ)) • (F.map (homOfLE (cechInter_le 𝔘 σ a)).op).hom (cechD F 𝔘 p b (σ ∘ a.succAbove)) = ∑ c : Fin (p+2), T a c := by
    intro a
    simp only [cechD, map_sum, map_zsmul, Finset.smul_sum, smul_smul, T]
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    exact presheaf_map_map F _ _ _
  rw [Finset.sum_congr rfl (fun a _ => step a)]
  apply cech_sum_pairs_zero p T
  intro a c hac
  have hτ : σ ∘ a.succAbove ∘ c.succAbove = σ ∘ c.succ.succAbove ∘ (⟨a.val, by have := c.isLt; omega⟩ : Fin (p+2)).succAbove := by
    funext x
    simp only [Function.comp_apply]
    rw [fin_succAbove_swap p a c hac x]
  have hb := cech_map_congr F 𝔘 p b _ _ _ hτ
    (le_trans (cechInter_le 𝔘 σ a) (cechInter_le 𝔘 (σ ∘ a.succAbove) c))
    (le_trans (cechInter_le 𝔘 σ c.succ) (cechInter_le 𝔘 (σ ∘ c.succ.succAbove) _))
  show ((-1:ℤ)^(a:ℕ) * (-1:ℤ)^(c:ℕ)) • (F.map (homOfLE (le_trans (cechInter_le 𝔘 σ a) (cechInter_le 𝔘 (σ ∘ a.succAbove) c))).op).hom (b (σ ∘ a.succAbove ∘ c.succAbove)) + ((-1:ℤ)^((c.succ : Fin (p+3)):ℕ) * (-1:ℤ)^((⟨a.val, by have := c.isLt; omega⟩ : Fin (p+2)):ℕ)) • (F.map (homOfLE (le_trans (cechInter_le 𝔘 σ c.succ) (cechInter_le 𝔘 (σ ∘ c.succ.succAbove) _))).op).hom (b (σ ∘ c.succ.succAbove ∘ (⟨a.val, by have := c.isLt; omega⟩ : Fin (p+2)).succAbove)) = 0
  rw [hb, ← add_smul]
  simp only [Fin.val_succ, Fin.val_mk, pow_succ]
  ring_nf
  simp
end N1
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0
  := @N1.cechD_cechD
namespace N2
theorem cechD_natural : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  intro X ι F G f 𝔘 p c
  funext σ
  unfold cechD cechMap
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  exact (congrArg (fun φ => φ.hom (c (σ ∘ k.succAbove))) (f.naturality (homOfLE (cechInter_le 𝔘 σ k)).op)).symm
end N2
theorem cechD_natural : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p), cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c)
  := @N2.cechD_natural
namespace N3
theorem cechInter_cons_le' {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (m : ℕ)
    (τ : Fin (m + 1) → ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (m + 2) → ι) := by
  apply le_iInf
  intro k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [Fin.cons_zero]
    exact inf_le_right
  · simp only [Fin.cons_succ]
    exact inf_le_left.trans (iInf_le (fun j => 𝔘 (τ j)) i)

theorem res_comp_aux {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : B ≤ A) (h2 : C ≤ B) (x : F.obj (op A)) :
    (F.map (homOfLE h2).op).hom ((F.map (homOfLE h1).op).hom x) =
      (F.map (homOfLE (h2.trans h1)).op).hom x := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  rfl

theorem restr_congr_aux {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {m : ℕ} (c : CechCochain F 𝔘 m) (τ τ' : Fin (m + 1) → ι) (h : τ = τ')
    (A : Opens X) (hA : A ≤ cechInter 𝔘 τ) (hB : A ≤ cechInter 𝔘 τ') :
    (F.map (homOfLE hA).op).hom (c τ) = (F.map (homOfLE hB).op).hom (c τ') := by
  subst h
  rfl

theorem unit_cech_cone {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1))
    (hc : cechD F.1 𝔘 (n + 1) c = 0) :
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  refine ⟨fun τ => (F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω n τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have H : ∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ j.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω σ)
  have H2 := congrArg (F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω (n + 1) σ)).op).hom H
  rw [map_sum, Fin.sum_univ_succ, map_zero] at H2
  simp only [map_zsmul, Fin.val_zero, Fin.val_succ, pow_zero, one_smul, pow_succ] at H2
  have h0 : (F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω (n + 1) σ)).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ Fin.succAbove 0)))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    refine (res_comp_aux F.1 (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)
      (cechInter_cons_le' 𝔘 ω (n + 1) σ) _).trans ?_
    exact restr_congr_aux F.1 𝔘 c _ σ (by funext i; simp [Fin.succAbove_zero]) _ _ _
  have htup : ∀ x : Fin (n + 2), (Fin.cons ω σ : Fin (n + 3) → ι) ∘ x.succ.succAbove
      = (Fin.cons ω (σ ∘ x.succAbove) : Fin (n + 2) → ι) := by
    intro x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.succ_succAbove_succ]
  have hterm : ∀ x : Fin (n + 2),
      ((-1 : ℤ) ^ (x : ℕ) * -1) •
        (F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω (n + 1) σ)).op).hom
          ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) x.succ)).op).hom
            (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ x.succ.succAbove)))
      = -(((-1 : ℤ) ^ (x : ℕ)) •
          (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ x)).trans
            (cechInter_cons_le' 𝔘 ω n (σ ∘ x.succAbove)))).op).hom
            (c (Fin.cons ω (σ ∘ x.succAbove)))) := by
    intro x
    have key : (F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω (n + 1) σ)).op).hom
          ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) x.succ)).op).hom
            (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ x.succ.succAbove)))
        = (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ x)).trans
            (cechInter_cons_le' 𝔘 ω n (σ ∘ x.succAbove)))).op).hom
            (c (Fin.cons ω (σ ∘ x.succAbove))) := by
      refine (res_comp_aux F.1 (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) x.succ)
        (cechInter_cons_le' 𝔘 ω (n + 1) σ) _).trans ?_
      exact restr_congr_aux F.1 𝔘 c _ _ (htup x) _ _ _
    rw [key, mul_neg_one, neg_smul]
  rw [h0] at H2
  rw [Finset.sum_congr rfl (fun x _ => hterm x)] at H2
  have hk : ∀ x : Fin (n + 2),
      ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ x)).op).hom
        ((F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω n (σ ∘ x.succAbove))).op).hom
          (c (Fin.cons ω (σ ∘ x.succAbove))))
      = (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ x)).trans
            (cechInter_cons_le' 𝔘 ω n (σ ∘ x.succAbove)))).op).hom
            (c (Fin.cons ω (σ ∘ x.succAbove))) :=
    fun x => res_comp_aux F.1 (cechInter_cons_le' 𝔘 ω n (σ ∘ x.succAbove))
      (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ x)) _
  have hS : cechD (pushRestrict F (𝔘 ω)).1 𝔘 n
      (fun τ => (F.1.map (homOfLE (cechInter_cons_le' 𝔘 ω n τ)).op).hom (c (Fin.cons ω τ))) σ
      = ∑ x : Fin (n + 2), ((-1 : ℤ) ^ (x : ℕ)) •
          (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ x)).trans
            (cechInter_cons_le' 𝔘 ω n (σ ∘ x.succAbove)))).op).hom
            (c (Fin.cons ω (σ ∘ x.succAbove))) := by
    simp only [cechD]
    exact Finset.sum_congr rfl (fun x _ => congrArg (fun y => ((-1 : ℤ) ^ (x : ℕ)) • y) (hk x))
  have hL : cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c σ
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := rfl
  rw [Finset.sum_neg_distrib, add_neg_eq_zero] at H2
  rw [hS, hL]
  exact H2
end N3
theorem unit_cech_cone : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N3.unit_cech_cone
namespace N4
theorem stalk_unit_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  by_cases hxU : x ∈ U
  · have hxVU : x ∈ V ⊓ U := by simp [m, hxU]
    let s' : ToType (F.1.obj (op (V ⊓ U))) := s
    refine ⟨(TopCat.Presheaf.germ F.1 (V ⊓ U) x hxVU) s', ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    exact TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxVU s
  · have hxc : x ∉ closure (U : Set X) := fun hc => hx ⟨hc, fun hi => hxU (interior_subset hi)⟩
    let C : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    have hxC : x ∈ C := hxc
    have hxVC : x ∈ V ⊓ C := by simp [m, hxC]
    have hbot : V ⊓ C ⊓ U = ⊥ := by
      apply SetLike.coe_injective
      rw [Opens.coe_bot, Set.eq_empty_iff_forall_notMem]
      rintro y ⟨⟨_, hyC⟩, hyU⟩
      exact hyC (subset_closure hyU)
    have hsub : Subsingleton (ToType ((pushRestrict F U).1.obj (op (V ⊓ C)))) :=
      AddCommGrpCat.subsingleton_of_isZero (CategoryTheory.Limits.IsTerminal.isZero (TopCat.Sheaf.isTerminalOfEqEmpty F hbot))
    have key := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ C ≤ V)) x hxVC s
    have hz : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ C ≤ V)).op) s = 0 := Subsingleton.elim _ _
    refine ⟨0, ?_⟩
    rw [← key, hz]
    exact (map_zero _).trans (map_zero _).symm
end N4
theorem stalk_unit_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N4.stalk_unit_epi
namespace N5
theorem frontier_interior_empty {X : TopCat.{u}} (U : Opens X) :
    interior (frontier (U : Set X)) = ∅ := by
  have hWo : IsOpen (interior (frontier (U : Set X))) := isOpen_interior
  have h1 : interior (frontier (U : Set X)) ⊆ (U : Set X)ᶜ := by
    intro x hx
    have hf := interior_subset hx
    rw [U.isOpen.frontier_eq] at hf
    exact hf.2
  have h2 : interior (frontier (U : Set X)) ⊆ closure (U : Set X) :=
    interior_subset.trans frontier_subset_closure
  have hdisj : interior (frontier (U : Set X)) ∩ (U : Set X) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hx hU => h1 hx hU
  ext x
  refine ⟨fun hx => ?_, fun hx => by simp at hx⟩
  have hx2 : x ∈ interior (frontier (U : Set X)) ∩ closure (U : Set X) := ⟨hx, h2 hx⟩
  have hx3 := hWo.inter_closure hx2
  rw [hdisj, closure_empty] at hx3
  exact hx3
end N5
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N5.frontier_interior_empty
namespace N9
theorem presheaf_cokernel_stalk_zero : ∀ {X : TopCat.{u}} {F P : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ P) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f) → IsZero (TopCat.Presheaf.stalk (cokernel f) x) := by
  intro X F P f x hf
  have h1 : IsZero (cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f)) :=
    CategoryTheory.Limits.isZero_cokernel_of_epi _
  have e := CategoryTheory.Limits.PreservesCokernel.iso (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) f
  exact IsZero.of_iso h1 e
end N9
theorem presheaf_cokernel_stalk_zero : ∀ {X : TopCat.{u}} {F P : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ P) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f) → IsZero (TopCat.Presheaf.stalk (cokernel f) x)
  := @N9.presheaf_cokernel_stalk_zero
namespace N11
theorem sheaf_cokernel_is_sheafify : ∀ {X : TopCat.{u}} {F P : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ P), Nonempty (cokernel η ≅ (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel η.hom)) := by
  intro X F P η
  let D : WalkingParallelPair ⥤ TopCat.Sheaf AddCommGrpCat.{u} X := parallelPair η 0
  let s := CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let E : Cocone (D ⋙ s) := colimit.cocone (D ⋙ s)
  have hS := CategoryTheory.Sheaf.isColimitSheafifyCocone E (colimit.isColimit _)
  have h1 : cokernel η ≅ (CategoryTheory.Sheaf.sheafifyCocone E).pt :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit D) hS
  have hD : D ⋙ s = parallelPair η.hom 0 := by
    apply CategoryTheory.Functor.ext
    · intro X' Y f
      change CategoryTheory.Limits.WalkingParallelPairHom X' Y at f
      cases f <;> first | rfl | exact CategoryTheory.Functor.map_zero _ _ _ | simp
    · intro i
      cases i <;> rfl
  have h2 : colimit (D ⋙ s) ≅ cokernel η.hom := HasColimit.isoOfNatIso (eqToIso hD)
  exact ⟨h1 ≪≫ (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapIso h2⟩
end N11
theorem sheaf_cokernel_is_sheafify : ∀ {X : TopCat.{u}} {F P : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ P), Nonempty (cokernel η ≅ (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel η.hom))
  := @N11.sheaf_cokernel_is_sheafify
namespace N10



theorem sheaf_cokernel_stalk_iso : ∀ {X : TopCat.{u}} {F P : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ P) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel η).1 x ≅ TopCat.Presheaf.stalk (cokernel η.hom) x) := by
  intro X F P η x
  obtain ⟨e⟩ := sheaf_cokernel_is_sheafify η
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} (cokernel η.hom)
  exact ⟨((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapIso e)) ≪≫ (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (cokernel η.hom)))).symm⟩
end N10
theorem sheaf_cokernel_stalk_iso : ∀ {X : TopCat.{u}} {F P : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ P) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel η).1 x ≅ TopCat.Presheaf.stalk (cokernel η.hom) x)
  := @N10.sheaf_cokernel_stalk_iso
namespace N7






theorem coker_stalk_zero : ∀ {X : TopCat.{u}} {F P : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ P) (T : Set X), (∀ x ∉ T, Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)) → ∀ x ∉ T, IsZero (TopCat.Presheaf.stalk (cokernel η).1 x) := by
  intro X F P η T hT x hx
  obtain ⟨e⟩ := sheaf_cokernel_stalk_iso η x
  exact IsZero.of_iso (presheaf_cokernel_stalk_zero η.hom x (hT x hx)) e
end N7
theorem coker_stalk_zero : ∀ {X : TopCat.{u}} {F P : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ P) (T : Set X),
    (∀ x ∉ T, Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)) →
    ∀ x ∉ T, IsZero (TopCat.Presheaf.stalk (cokernel η).1 x)
  := @N7.coker_stalk_zero
namespace N8
theorem factor_ses : ∀ {X : TopCat.{u}} {F P : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ P),
    ∃ (I : TopCat.Sheaf AddCommGrpCat.{u} X) (e : F ⟶ I) (m : I ⟶ P) (hz1 : kernel.ι η ≫ e = 0)
      (hz2 : m ≫ cokernel.π η = 0),
      e ≫ m = η ∧ (ShortComplex.mk (kernel.ι η) e hz1).ShortExact ∧ (ShortComplex.mk m (cokernel.π η) hz2).ShortExact := by
  intro X F P η
  have hz1 : kernel.ι η ≫ Abelian.factorThruImage η = 0 := by
    apply (cancel_mono (Abelian.image.ι η)).1
    simp
  have hz2 : Abelian.image.ι η ≫ cokernel.π η = 0 := kernel.condition (cokernel.π η)
  refine ⟨Abelian.image η, Abelian.factorThruImage η, Abelian.image.ι η, hz1, hz2, Abelian.image.fac η, ?_, ?_⟩
  · refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
    have hlift : ∀ {W : TopCat.Sheaf AddCommGrpCat.{u} X} (k : W ⟶ F), k ≫ Abelian.factorThruImage η = 0 → k ≫ η = 0 := by
      intro W k hk
      rw [← Abelian.image.fac η, ← Category.assoc, hk, zero_comp]
    exact ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι (kernel.ι η) hz1
      (fun {W'} g' eq' => kernel.lift η g' (hlift g' eq'))
      (fun {W'} g' eq' => kernel.lift_ι η g' (hlift g' eq'))
      (fun {W'} g' eq' m hm => by
        apply (cancel_mono (kernel.ι η)).1
        simp [hm]))
  · exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π η)) inferInstance inferInstance
end N8
theorem factor_ses : ∀ {X : TopCat.{u}} {F P : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ P),
    ∃ (I : TopCat.Sheaf AddCommGrpCat.{u} X) (e : F ⟶ I) (m : I ⟶ P) (hz1 : kernel.ι η ≫ e = 0)
      (hz2 : m ≫ cokernel.π η = 0),
      e ≫ m = η ∧ (ShortComplex.mk (kernel.ι η) e hz1).ShortExact ∧ (ShortComplex.mk m (cokernel.π η) hz2).ShortExact
  := @N8.factor_ses
namespace N6











theorem H_unit_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F P : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ P) (T : Set X), IsClosed T → interior T = ∅ → (∀ x ∉ T, Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)) → (∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _) = 0) → Subsingleton (Sheaf.H P (n + 1)) := by
  intro X _ n hA hB F P η T hTc hTi hepi hzero
  obtain ⟨I, e, m, hz1, hz2, hem, hS1, hS2⟩ := factor_ses η
  have hC : Subsingleton (Sheaf.H (cokernel η) (n + 1)) :=
    hB T hTc hTi _ (coker_stalk_zero η T hepi)
  have hK : Subsingleton (Sheaf.H (kernel η) (n + 1 + 1)) := hA (kernel η)
  have hsurj : ∀ y : Sheaf.H I (n + 1), ∃ x : Sheaf.H F (n + 1), x.comp (Abelian.Ext.mk₀ e) (add_zero _) = y := by
    intro y
    exact Abelian.Ext.covariant_sequence_exact₃ _ hS1 y rfl (Subsingleton.elim _ 0)
  have hPa : ∀ a : Sheaf.H P (n + 1), ∃ b : Sheaf.H I (n + 1), b.comp (Abelian.Ext.mk₀ m) (add_zero _) = a := by
    intro a
    exact Abelian.Ext.covariant_sequence_exact₂ _ hS2 a (Subsingleton.elim _ 0)
  have hcomp : ∀ x : Sheaf.H F (n + 1), (x.comp (Abelian.Ext.mk₀ e) (add_zero _)).comp (Abelian.Ext.mk₀ m) (add_zero _) = x.comp (Abelian.Ext.mk₀ η) (add_zero _) := by
    intro x
    rw [Abelian.Ext.comp_assoc x (Abelian.Ext.mk₀ e) (Abelian.Ext.mk₀ m) (add_zero _) (add_zero _) rfl, Abelian.Ext.mk₀_comp_mk₀, hem]
  have key : ∀ a : Sheaf.H P (n + 1), a = 0 := by
    intro a
    obtain ⟨b, hb⟩ := hPa a
    obtain ⟨x, hx⟩ := hsurj b
    rw [← hb, ← hx, hcomp x, hzero x]
  exact ⟨fun a b => (key a).trans (key b).symm⟩
end N6
theorem H_unit_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ (F P : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ P) (T : Set X), IsClosed T → interior T = ∅ → (∀ x ∉ T, Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)) → (∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _) = 0) → Subsingleton (Sheaf.H P (n + 1))
  := @N6.H_unit_subsingleton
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
  intro X _ n h2 hZ ι 𝔘 hcov κ F hLeray ω
  apply H_unit_subsingleton n h2 hZ F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω))
    (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (frontier_interior_empty (𝔘 ω))
    (fun x hx => stalk_unit_epi F (𝔘 ω) x hx)
  intro x
  obtain ⟨c, hc, rfl⟩ := hLeray x
  obtain ⟨b, hb⟩ := unit_cech_cone 𝔘 ω n F c hc
  refine (κ.map_natural _ c hc ?_).symm.trans ?_
  · rw [cechD_natural, hc]
    funext σ
    exact map_zero _
  · have key : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (h' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0), c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) c' h' = 0 := by
      rintro _ _ rfl
      exact κ.map_coboundary _ b (cechD_cechD _ 𝔘 n b)
    exact key _ _ hb
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
