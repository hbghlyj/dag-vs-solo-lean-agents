import Mathlib

/-! No-outline target, lead-with-checked-doubts comparison, run K08, with a lead (v10: lead + 3 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem cech_unit_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι n 𝔘 F ω c hc
  have hcons : ∀ {p : ℕ} (τ : Fin (p + 1) → ι), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := by
    intro p τ
    unfold cechInter
    refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => exact inf_le_right
    | succ j => exact inf_le_left.trans (iInf_le _ j)
  have rc : ∀ (A B C : Opens X) (h1 : A ≤ B) (h2 : B ≤ C) (x : F.1.obj (op C)),
      (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x)
        = (F.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    exact (congrArg (fun φ => φ.hom x) (F.1.map_comp (homOfLE h2).op (homOfLE h1).op)).symm
  have cong : ∀ (ρ ρ' : Fin (n + 1 + 1) → ι), ρ = ρ' → ∀ (A : Opens X)
      (h : A ≤ cechInter 𝔘 ρ) (h' : A ≤ cechInter 𝔘 ρ'),
      (F.1.map (homOfLE h).op).hom (c ρ) = (F.1.map (homOfLE h').op).hom (c ρ') := by
    intro ρ ρ' hρ A h h'
    subst hρ
    rfl
  have alt : ∀ {M : Type _} [AddCommGroup M] (g : Fin (n + 2) → M),
      ∑ x : Fin (n + 2), (-1 : ℤ) ^ (x : ℕ) • g x
        = -∑ x : Fin (n + 2), (-1 : ℤ) ^ ((x.succ : Fin (n + 3)) : ℕ) • g x := by
    intro M _ g
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_neg]
  refine ⟨fun τ => F.1.map (homOfLE (hcons τ)).op (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have H := congrFun hc (Fin.cons ω σ)
  simp only [cechD, Pi.zero_apply] at H
  rw [Fin.sum_univ_succ] at H
  have H2 := congrArg (fun y => (F.1.map (homOfLE (hcons σ)).op).hom y) H
  simp only [map_add, map_sum, map_zsmul, map_zero, Pi.zero_apply, Fin.val_zero, pow_zero, one_smul] at H2
  have hfun : ∀ i : Fin (n + 2), (Fin.cons ω σ ∘ i.succ.succAbove) = Fin.cons ω (σ ∘ i.succAbove) := by
    intro i
    funext j
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.succ_succAbove_succ]
  have hf0 : σ = Fin.cons ω σ ∘ Fin.succAbove 0 := by
    funext i
    simp [Fin.succAbove_zero]
  have hS : ∀ i : Fin (n + 2),
      (F.1.map (homOfLE (hcons σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) i.succ)).op).hom (c (Fin.cons ω σ ∘ i.succ.succAbove)))
        = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ i))).op).hom ((F.1.map (homOfLE (hcons (σ ∘ i.succAbove))).op).hom (c (Fin.cons ω (σ ∘ i.succAbove)))) := by
    intro i
    rw [rc, rc]
    exact cong _ _ (hfun i) _ _ _
  have hL : (AddCommGrpCat.Hom.hom ((unitPushRestrict F (𝔘 ω)).hom.app (Opposite.op (cechInter 𝔘 σ)))) (c σ)
      = (F.1.map (homOfLE (hcons σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom (c (Fin.cons ω σ ∘ Fin.succAbove 0))) := by
    rw [rc]
    exact (cong σ _ hf0 (cechInter 𝔘 σ ⊓ 𝔘 ω) inf_le_left _).symm
  simp only [hS] at H2
  refine hL.trans ?_
  simp only [cechD]
  rw [alt]
  exact eq_neg_of_add_eq_zero_left (H2.trans (map_zero _))
end N1
theorem cech_unit_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N1.cech_unit_homotopy
namespace N2
theorem k8z_res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
      = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  have h : F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op = F.map (homOfLE (h1.trans h2)).op := by
    rw [← Functor.map_comp]; rfl
  exact congrArg (fun g : F.obj (op C) ⟶ F.obj (op A) => g.hom x) h

theorem k8z_transport {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (n : ℕ) (b : CechCochain F 𝔘 n) (τ τ' : Fin (n+1) → ι) (h : τ = τ')
    {A : Opens X} (h1 : A ≤ cechInter 𝔘 τ) (h2 : A ≤ cechInter 𝔘 τ') :
    (F.map (homOfLE h1).op).hom (b τ) = (F.map (homOfLE h2).op).hom (b τ') := by
  subst h; rfl

def k8z_inv (n : ℕ) (p : Fin (n+3) × Fin (n+2)) : Fin (n+3) × Fin (n+2) :=
  if h : (p.2 : ℕ) < (p.1 : ℕ) then
    (⟨(p.2 : ℕ), by have := p.2.isLt; omega⟩, ⟨(p.1 : ℕ) - 1, by have := p.1.isLt; omega⟩)
  else
    (⟨(p.2 : ℕ) + 1, by have := p.2.isLt; omega⟩, ⟨(p.1 : ℕ), by have := p.1.isLt; omega⟩)

theorem k8z_fst_val (n : ℕ) (p : Fin (n+3) × Fin (n+2)) :
    ((k8z_inv n p).1 : ℕ) = if (p.2 : ℕ) < (p.1 : ℕ) then (p.2 : ℕ) else (p.2 : ℕ) + 1 := by
  unfold k8z_inv; split_ifs <;> rfl

theorem k8z_snd_val (n : ℕ) (p : Fin (n+3) × Fin (n+2)) :
    ((k8z_inv n p).2 : ℕ) = if (p.2 : ℕ) < (p.1 : ℕ) then (p.1 : ℕ) - 1 else (p.1 : ℕ) := by
  unfold k8z_inv; split_ifs <;> rfl

theorem k8z_inv_inv (n : ℕ) (p : Fin (n+3) × Fin (n+2)) : k8z_inv n (k8z_inv n p) = p := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  apply Prod.ext
  · apply Fin.ext
    simp only [k8z_fst_val, k8z_snd_val]
    split_ifs <;> omega
  · apply Fin.ext
    simp only [k8z_fst_val, k8z_snd_val]
    split_ifs <;> omega

theorem k8z_inv_ne (n : ℕ) (p : Fin (n+3) × Fin (n+2)) : k8z_inv n p ≠ p := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  unfold k8z_inv
  split_ifs with ha <;> simp only [ne_eq, Prod.ext_iff, Fin.ext_iff] <;> omega

theorem k8z_sign (n : ℕ) (p : Fin (n+3) × Fin (n+2)) :
    (-1:ℤ) ^ ((k8z_inv n p).1 : ℕ) * (-1:ℤ) ^ ((k8z_inv n p).2 : ℕ)
      = -((-1:ℤ) ^ (p.1 : ℕ) * (-1:ℤ) ^ (p.2 : ℕ)) := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  unfold k8z_inv
  split_ifs with ha
  · dsimp only
    obtain ⟨m, hm⟩ : ∃ m, (p.1 : ℕ) + (p.2 : ℕ) = m + 1 := ⟨(p.1:ℕ) + (p.2:ℕ) - 1, by omega⟩
    have e1 : (p.2 : ℕ) + ((p.1 : ℕ) - 1) = m := by omega
    rw [← pow_add, ← pow_add, e1, hm, pow_succ]
    ring
  · dsimp only
    ring

theorem k8z_comp_eq (n : ℕ) (l : Fin (n+3)) (k : Fin (n+2)) (j : Fin (n+1)) :
    l.succAbove (k.succAbove j) = (k8z_inv n (l,k)).1.succAbove ((k8z_inv n (l,k)).2.succAbove j) := by
  have h1 := l.isLt
  have h2 := k.isLt
  have h3 := j.isLt
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, k8z_fst_val, k8z_snd_val]
  split_ifs <;> (try simp only [Fin.coe_castSucc, Fin.val_succ] at *) <;> omega

theorem k8z_main {M : Type*} [AddCommGroup M] (n : ℕ) (R : Fin (n+3) → Fin (n+2) → M)
    (hR : ∀ l k, R l k = R (k8z_inv n (l,k)).1 (k8z_inv n (l,k)).2) :
    ∑ l : Fin (n+3), ∑ k : Fin (n+2), ((-1:ℤ) ^ (l : ℕ)) • ((-1:ℤ) ^ (k : ℕ)) • R l k = 0 := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution (k8z_inv n) ?_ ?_ ?_ ?_
  · rintro ⟨l, k⟩
    have hs := k8z_sign n (l, k)
    dsimp only at hs
    show (-1:ℤ) ^ (l : ℕ) • (-1:ℤ) ^ (k : ℕ) • R l k
      + (-1:ℤ) ^ ((k8z_inv n (l,k)).1 : ℕ) • (-1:ℤ) ^ ((k8z_inv n (l,k)).2 : ℕ)
        • R (k8z_inv n (l,k)).1 (k8z_inv n (l,k)).2 = 0
    rw [← hR l k, smul_smul, smul_smul, hs, neg_smul, add_neg_cancel]
  · intro x _
    exact k8z_inv_ne n x
  · intro x
    exact Finset.mem_univ _
  · intro x
    exact k8z_inv_inv n x

theorem cech_d_sq : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X) (G : TopCat.Sheaf AddCommGrpCat.{u} X) (b : CechCochain G.1 𝔘 n), cechD G.1 𝔘 (n + 1) (cechD G.1 𝔘 n b) = 0 := by
  intro X ι n 𝔘 G b
  funext σ
  let R : Fin (n+3) → Fin (n+2) → G.1.obj (op (cechInter 𝔘 σ)) := fun l k =>
    (G.1.map (homOfLE ((cechInter_le 𝔘 σ l).trans (cechInter_le 𝔘 (σ ∘ l.succAbove) k))).op).hom
      (b ((σ ∘ l.succAbove) ∘ k.succAbove))
  have hR : ∀ l k, R l k = R (k8z_inv n (l,k)).1 (k8z_inv n (l,k)).2 := by
    intro l k
    have hτ : ((σ ∘ l.succAbove) ∘ k.succAbove)
        = ((σ ∘ (k8z_inv n (l,k)).1.succAbove) ∘ (k8z_inv n (l,k)).2.succAbove) := by
      funext j
      simp only [Function.comp_apply]
      rw [k8z_comp_eq n l k j]
    exact k8z_transport G.1 𝔘 n b _ _ hτ _ _
  have key := k8z_main n R hR
  simp only [cechD, map_sum, map_zsmul, Finset.smul_sum, k8z_res_comp]
  exact key
end N2
theorem cech_d_sq : ∀ {X : TopCat.{u}} {ι : Type v} (n : ℕ) (𝔘 : ι → Opens X)
    (G : TopCat.Sheaf AddCommGrpCat.{u} X) (b : CechCochain G.1 𝔘 n),
    cechD G.1 𝔘 (n + 1) (cechD G.1 𝔘 n b) = 0
  := @N2.cech_d_sq
namespace N4
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  let W : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxW : x ∈ W := hx
  have hWU : W ⊓ U = ⊥ := by
    apply TopologicalSpace.Opens.ext
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact absurd (subset_closure h2) h1
    · intro h
      simp at h
  have gen : ∀ (V : Opens X) (mV : x ∈ V) (s : (pushRestrict F U).1.obj (op V)), ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x mV) s = 0 := by
    intro V mV s
    have hbot : (V ⊓ W) ⊓ U = ⊥ := by
      apply le_bot_iff.mp
      rw [← hWU]
      exact inf_le_inf_right U inf_le_right
    have hsubs : Subsingleton ((pushRestrict F U).1.obj (op (V ⊓ W))) :=
      AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEqEmpty F hbot).isZero
    have hmem : x ∈ V ⊓ W := ⟨mV, hxW⟩
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ W ≤ V)) x hmem s]
    have h0 := Subsingleton.elim (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) s) 0
    rw [h0, map_zero]
  refine AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b => ?_⟩
  obtain ⟨V, mV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
  obtain ⟨V', mV', t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 b
  rw [gen V mV s, gen V' mV' t]
end N4
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N4.pushRestrict_stalk_zero
namespace N12
theorem k8z_res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
      = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  have h : F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op = F.map (homOfLE (h1.trans h2)).op := by
    rw [← Functor.map_comp]; rfl
  exact congrArg (fun g : F.obj (op C) ⟶ F.obj (op A) => g.hom x) h

theorem k8z_unit_surj_app {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U W : Opens X)
    (hWU : W ≤ U) :
    Function.Surjective ⇑(ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op W))) := by
  refine fun (r : F.1.obj (op (W ⊓ U))) => ?_
  refine ⟨(F.1.map (homOfLE (le_inf le_rfl hWU)).op).hom r, ?_⟩
  show (F.1.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op).hom
      ((F.1.map (homOfLE (le_inf le_rfl hWU)).op).hom r) = r
  refine (k8z_res_comp F.1 inf_le_left (le_inf le_rfl hWU) r).trans ?_
  rw [show ∀ (h : W ⊓ U ≤ W ⊓ U), (homOfLE h : W ⊓ U ⟶ W ⊓ U) = 𝟙 _ from fun h => rfl, op_id,
    CategoryTheory.Functor.map_id]
  rfl

theorem unit_stalk_surj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective ⇑(ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro X F U x hx g
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 g
  have hW : x ∈ V ⊓ U := ⟨m, hx⟩
  obtain ⟨t, ht⟩ := k8z_unit_surj_app F U (V ⊓ U) inf_le_right
    (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) s)
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hW) t, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hW (unitPushRestrict F U).hom t, ht]
  exact TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE inf_le_left) x hW s
end N12
theorem unit_stalk_surj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Surjective ⇑(ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
  := @N12.unit_stalk_surj
namespace N13
theorem unit_stalk_inj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Injective ⇑(ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro X F U x hx
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨V, hxV, t, rfl⟩ := TopCat.Presheaf.germ_exist F.1 a
  have key := TopCat.Presheaf.stalkFunctor_map_germ (C := AddCommGrpCat.{u}) V x hxV (unitPushRestrict F U).hom
  have h1 : ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV) ((unitPushRestrict F U).hom.app (op V) t) = 0 := by
    exact (ConcreteCategory.congr_hom key t).symm.trans ha
  have h2 := TopCat.Presheaf.germ_eq (pushRestrict F U).1 x hxV hx _ 0 (h1.trans (map_zero _).symm)
  obtain ⟨W, hxW, iU, iV, hWeq⟩ := h2
  rw [map_zero] at hWeq
  have hWU : x ∈ W ⊓ U := ⟨hxW, hx⟩
  have hWV : W ⊓ U ≤ V := inf_le_left.trans (leOfHom iU)
  have rc : ∀ (A B C : Opens X) (h1 : A ≤ B) (h2 : B ≤ C) (s : F.obj.obj (op C)),
      ConcreteCategory.hom (F.obj.map (homOfLE h1).op) (ConcreteCategory.hom (F.obj.map (homOfLE h2).op) s)
        = ConcreteCategory.hom (F.obj.map (homOfLE (h1.trans h2)).op) s :=
    fun A B C h1 h2 s => (ConcreteCategory.congr_hom (F.obj.map_comp (homOfLE h2).op (homOfLE h1).op) s).symm
  have hz : ConcreteCategory.hom (F.obj.map (homOfLE hWV).op) t = 0 := by
    have e := hWeq
    change ConcreteCategory.hom (F.obj.map (homOfLE (inf_le_inf_right U (leOfHom iU))).op)
      (ConcreteCategory.hom (F.obj.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) t) = 0 at e
    rw [rc] at e
    exact e
  have e2 := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res F.obj (homOfLE hWV) x hWU) t
  exact e2.symm.trans (by rw [ConcreteCategory.comp_apply, hz, map_zero]; rfl)
end N13
theorem unit_stalk_inj : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Function.Injective ⇑(ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom))
  := @N13.unit_stalk_inj
namespace N5






theorem unit_stalk_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨unit_stalk_inj F U x hx, unit_stalk_surj F U x hx⟩
end N5
theorem unit_stalk_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N5.unit_stalk_iso
namespace N11
theorem stalk_map_epi_of_sheaf_epi : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), Epi f → ∀ (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) := by
  intro X A B f hf x
  have hloc : TopCat.Presheaf.IsLocallySurjective f.hom := (TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr hf
  have hstalk := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks f.hom).mp hloc x
  exact (AddCommGrpCat.epi_iff_surjective _).mpr hstalk
end N11
theorem stalk_map_epi_of_sheaf_epi : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), Epi f → ∀ (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)
  := @N11.stalk_map_epi_of_sheaf_epi
namespace N10



theorem cokernel_pi_stalk_epi : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.cokernel.π f).hom) := by
  intro X A B f x
  exact stalk_map_epi_of_sheaf_epi (Limits.cokernel.π f) inferInstance x
end N10
theorem cokernel_pi_stalk_epi : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.cokernel.π f).hom)
  := @N10.cokernel_pi_stalk_epi
namespace N6



theorem cokernel_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) \ (U : Set X) → IsZero (TopCat.Presheaf.stalk (Limits.cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  classical
  have hEpi := cokernel_pi_stalk_epi (unitPushRestrict F U) x
  have : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.cokernel.π (unitPushRestrict F U)).hom) := hEpi
  by_cases hxU : x ∈ U
  · have hiso := unit_stalk_iso F U x hxU
    have hc0 : (unitPushRestrict F U).hom ≫ (Limits.cokernel.π (unitPushRestrict F U)).hom = 0 :=
      congrArg (fun g => g.hom) (Limits.cokernel.condition (unitPushRestrict F U))
    have hc : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.cokernel.π (unitPushRestrict F U)).hom = 0 := by
      rw [← Functor.map_comp, hc0, Functor.map_zero]
    have hz : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.cokernel.π (unitPushRestrict F U)).hom = 0 := by
      calc (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.cokernel.π (unitPushRestrict F U)).hom
          = inv ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) ≫ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Limits.cokernel.π (unitPushRestrict F U)).hom) := by
            rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
        _ = 0 := by rw [hc, comp_zero]
    exact @IsZero.of_epi_eq_zero _ _ _ _ _ _ hEpi hz
  · have hxc : x ∉ closure (U : Set X) := fun h => hx ⟨h, hxU⟩
    exact @IsZero.of_epi _ _ _ _ _ _ hEpi (pushRestrict_stalk_zero F U x hxc)
end N6
theorem cokernel_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) \ (U : Set X) → IsZero (TopCat.Presheaf.stalk (Limits.cokernel (unitPushRestrict F U)).1 x)
  := @N6.cokernel_unit_stalk_zero
namespace N7
theorem interior_closure_diff : ∀ {X : TopCat.{u}} (U : Opens X), interior (closure (U : Set X) \ (U : Set X)) = ∅ := by
  intro X U
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨t, hts, ht, hxt⟩ := mem_interior.mp hx
  have hxcl : x ∈ closure (U : Set X) := (hts hxt).1
  obtain ⟨y, hyt, hyU⟩ := mem_closure_iff.mp hxcl t ht hxt
  exact (hts hyt).2 hyU
end N7
theorem interior_closure_diff : ∀ {X : TopCat.{u}} (U : Opens X), interior (closure (U : Set X) \ (U : Set X)) = ∅
  := @N7.interior_closure_diff
namespace N8
theorem ext_surj_factorThruImage : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → ∀ {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (y : Sheaf.H (Limits.image f) (n + 1)), ∃ x : Sheaf.H A (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (Limits.factorThruImage f)) (add_zero (n + 1)) = y := by
  intro X _ n hH A B f y
  have hSE := ShortComplex.ShortExact.mk (ShortComplex.exact_kernel (Limits.factorThruImage f))
  haveI := hH (Limits.kernel (Limits.factorThruImage f))
  have hvan : y.comp hSE.extClass rfl = 0 := Subsingleton.elim _ _
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSE y rfl hvan
  exact ⟨x₂, hx₂⟩
end N8
theorem ext_surj_factorThruImage : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → ∀ {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (y : Sheaf.H (Limits.image f) (n + 1)), ∃ x : Sheaf.H A (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (Limits.factorThruImage f)) (add_zero (n + 1)) = y
  := @N8.ext_surj_factorThruImage
namespace N9
theorem ext_surj_image_iota : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), Subsingleton (Sheaf.H (Limits.cokernel f) (n + 1)) → ∀ (y : Sheaf.H B (n + 1)), ∃ x : Sheaf.H (Limits.image f) (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (Limits.image.ι f)) (add_zero (n + 1)) = y := by
  intro X _ n A B f hsub y
  have hc : (Abelian.imageIsoImage f).inv ≫ Abelian.image.ι f = Limits.image.ι f := by
    rw [Abelian.imageIsoImage_inv]
    exact kernel.lift_ι _ _ _
  have hc' : Abelian.image.ι f = (Abelian.imageIsoImage f).hom ≫ Limits.image.ι f :=
    (Iso.inv_comp_eq _).1 hc
  have hz : Limits.image.ι f ≫ cokernel.π f = 0 := by
    rw [← hc, Category.assoc, kernel.condition, comp_zero]
  have hex : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition _)).Exact :=
    ShortComplex.exact_kernel _
  have hexL : (ShortComplex.mk (Limits.image.ι f) (cokernel.π f) hz).Exact :=
    ShortComplex.exact_of_iso (S₁ := ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition _))
      (S₂ := ShortComplex.mk (Limits.image.ι f) (cokernel.π f) hz)
      (ShortComplex.isoMk (Abelian.imageIsoImage f) (Iso.refl _) (Iso.refl _)
        (by simpa using hc'.symm) (by simp))
      hex
  have hSE : (ShortComplex.mk (Limits.image.ι f) (cokernel.π f) hz).ShortExact :=
    ShortComplex.ShortExact.mk hexL
  have hy := hsub.elim (y.comp (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero (n + 1))) 0
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hSE y hy
  exact ⟨x, hx⟩
end N9
theorem ext_surj_image_iota : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), Subsingleton (Sheaf.H (Limits.cokernel f) (n + 1)) → ∀ (y : Sheaf.H B (n + 1)), ∃ x : Sheaf.H (Limits.image f) (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (Limits.image.ι f)) (add_zero (n + 1)) = y
  := @N9.ext_surj_image_iota
namespace N3


















theorem pushRestrict_unit_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = y := by
  intro X _ n h2 h2' ι 𝔘 F ω y
  have hC : Subsingleton (Sheaf.H (Limits.cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    h2' (closure (𝔘 ω : Set X) \ (𝔘 ω : Set X)) (isClosed_closure.sdiff (𝔘 ω).isOpen) (interior_closure_diff (𝔘 ω)) (Limits.cokernel (unitPushRestrict F (𝔘 ω))) (fun x hx => cokernel_unit_stalk_zero F (𝔘 ω) x hx)
  obtain ⟨x1, hx1⟩ := ext_surj_image_iota n (unitPushRestrict F (𝔘 ω)) hC y
  obtain ⟨x, hx⟩ := ext_surj_factorThruImage n h2 (unitPushRestrict F (𝔘 ω)) x1
  refine ⟨x, ?_⟩
  rw [← hx1, ← hx, Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀, image.fac]
  all_goals simp
end N3
theorem pushRestrict_unit_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
    ∀ {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι)
      (y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)),
    ∃ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = y
  := @N3.pushRestrict_unit_surj
namespace N0






















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hvan ι 𝔘 hcov κ F hLeray ω
  have hsq : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} X) (b : CechCochain G.1 𝔘 n),
      cechD G.1 𝔘 (n + 1) (cechD G.1 𝔘 n b) = 0 :=
    fun G b => cech_d_sq n 𝔘 G b
  have hB : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain G.1 𝔘 (n + 1))
      (hc : cechD G.1 𝔘 (n + 1) c = 0), (∃ b : CechCochain G.1 𝔘 n, c = cechD G.1 𝔘 n b) →
      κ.map G c hc = 0 := by
    rintro G c hc ⟨b, rfl⟩
    exact κ.map_coboundary G b hc
  have hC : ∀ (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 →
      ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
        cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b :=
    fun c hc => cech_unit_homotopy n 𝔘 F ω c hc
  have hA : ∀ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    obtain ⟨b, hb⟩ := hC c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [hb]; exact hsq _ b
    have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
    rw [← hnat]
    exact hB _ _ hc' ⟨b, hb⟩
  have hD : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1),
      ∃ x : Sheaf.H F (n + 1),
        Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = y :=
    fun y => pushRestrict_unit_surj n h2 hvan 𝔘 F ω y
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hD a
  obtain ⟨y, rfl⟩ := hD b
  rw [hA x, hA y]
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
