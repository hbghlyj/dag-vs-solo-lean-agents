import Mathlib

/-! No-outline target, lead-agent comparison, run L02, with a lead agent (v8: 3 workers + lead); Haiku at medium effort, stop rule + true record: assembled final proof.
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
theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  intro X ι F 𝔘 ω n c hc
  have hle : ∀ {p : ℕ} (τ : Fin (p + 1) → ι), cechInter 𝔘 (Fin.cons ω τ) ≤ cechInter 𝔘 τ ⊓ 𝔘 ω := fun {p} τ => by
    unfold cechInter
    refine le_inf (le_iInf fun k => (iInf_le (fun j : Fin (p + 2) => 𝔘 ((Fin.cons ω τ : Fin (p + 2) → ι) j)) k.succ).trans (le_refl _)) ?_
    exact (iInf_le (fun j : Fin (p + 2) => 𝔘 ((Fin.cons ω τ : Fin (p + 2) → ι) j)) 0).trans (le_refl _)
  have hge : ∀ {p : ℕ} (τ : Fin (p + 1) → ι), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := fun {p} τ => by
    unfold cechInter
    refine le_iInf fun k => ?_
    cases k using Fin.cases with
    | zero => exact inf_le_right.trans (le_refl _)
    | succ j => exact inf_le_left.trans ((iInf_le (fun i => 𝔘 (τ i)) j).trans (le_refl _))
  refine ⟨fun τ => (F.1.map (homOfLE (hge τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hWV : cechInter 𝔘 (Fin.cons ω σ) = cechInter 𝔘 σ ⊓ 𝔘 ω := le_antisymm (hle σ) (hge σ)
  have comp : ∀ (A B C : Opens X) (h1 : A ≤ B) (h2 : B ≤ C) (x : F.1.obj (op C)), (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x) = (F.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    rw [← ConcreteCategory.comp_apply, ← F.1.map_comp]
    rfl
  have trc : ∀ (ρ ρ' : Fin (n + 2) → ι) (h : ρ = ρ') (g : Opens X) (h1 : g ≤ cechInter 𝔘 ρ) (h2 : g ≤ cechInter 𝔘 ρ'), (F.1.map (homOfLE h1).op).hom (c ρ) = (F.1.map (homOfLE h2).op).hom (c ρ') := by
    intro ρ ρ' h g h1 h2
    subst h
    rfl
  have hV : ∀ x : Fin (n + 2), cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ x.succAbove)) := fun x =>
    (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ x)).trans (hge _)
  have cd : ∀ (G : TopCat.Presheaf AddCommGrpCat.{u} X) (b : CechCochain G 𝔘 n) (σ' : Fin (n + 2) → ι), cechD G 𝔘 n b σ' = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • (G.map (homOfLE (cechInter_le 𝔘 σ' k)).op).hom (b (σ' ∘ k.succAbove)) :=
    fun G b σ' => rfl
  have hG : ∀ (A B : Opens X) (h : A ≤ B) (x : F.1.obj (op (B ⊓ 𝔘 ω))), ((pushRestrict F (𝔘 ω)).1.map (homOfLE h).op).hom x = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) h)).op).hom x :=
    fun A B h x => rfl
  have hRHS : cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c σ = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := rfl
  have hterm : ∀ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom ((F.1.map (homOfLE (hge (σ ∘ k.succAbove))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove)))) = ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (hV k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    intro k
    rw [hG, comp]
    rfl
  have htup : ∀ x : Fin (n + 2), Fin.cons ω σ ∘ x.succ.succAbove = Fin.cons ω (σ ∘ x.succAbove) := by
    intro x; funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.succAbove]
    · simp
  have h0 : Fin.cons ω σ ∘ Fin.succAbove 0 = σ := by
    funext j; simp [Fin.succAbove]
  have hsum := congrFun hc (Fin.cons ω σ)
  simp only [cechD] at hsum
  rw [Fin.sum_univ_succ] at hsum
  have hsum' := congrArg (fun y => (F.1.map (homOfLE (le_of_eq hWV.symm)).op).hom y) hsum
  have tA : ∀ (x : Fin (n + 2)) (h1 : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ ∘ x.succ.succAbove)), (F.1.map (homOfLE h1).op).hom (c (Fin.cons ω σ ∘ x.succ.succAbove)) = (F.1.map (homOfLE (hV x)).op).hom (c (Fin.cons ω (σ ∘ x.succAbove))) :=
    fun x h1 => trc _ _ (htup x) _ h1 _
  have t0 : ∀ (h1 : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ ∘ Fin.succAbove 0)), (F.1.map (homOfLE h1).op).hom (c (Fin.cons ω σ ∘ Fin.succAbove 0)) = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) :=
    fun h1 => trc _ _ h0 _ h1 _
  have h00 : ∀ ρ : Fin (n + 3) → ι, (0 : CechCochain F.1 𝔘 (n + 2)) ρ = 0 := fun ρ => rfl
  simp only [map_add, map_sum, map_zsmul, h00, map_zero, comp, tA, t0, Fin.val_zero, pow_zero, one_smul] at hsum'
  have hS : ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (hV k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) = -∑ x : Fin (n + 2), ((-1 : ℤ) ^ ((x.succ : Fin (n + 3)) : ℕ)) • (F.1.map (homOfLE (hV x)).op).hom (c (Fin.cons ω (σ ∘ x.succAbove))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_neg]
  refine (cd _ _ σ).trans ?_
  rw [hRHS]
  exact (Finset.sum_congr rfl fun k _ => hterm k).trans (hS.trans (eq_neg_of_add_eq_zero_left hsum').symm)
end N1
theorem cech_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
  := @N1.cech_unit_coboundary
namespace N10
theorem fin_partner_involution : ∀ (p : ℕ), ∃ φ : Fin (p + 3) × Fin (p + 2) → Fin (p + 3) × Fin (p + 2), (∀ x, φ (φ x) = x) ∧ (∀ x, φ x ≠ x) ∧ (∀ x : Fin (p + 3) × Fin (p + 2), (x.1.val ≤ x.2.val ∧ (φ x).1.val = x.2.val + 1 ∧ (φ x).2.val = x.1.val) ∨ (x.2.val < x.1.val ∧ (φ x).1.val = x.2.val ∧ (φ x).2.val + 1 = x.1.val)) := by
  intro p
  refine ⟨fun x => if h : x.1.val ≤ x.2.val then (⟨x.2.val + 1, by have := x.2.isLt; omega⟩, ⟨x.1.val, by have := x.1.isLt; have := x.2.isLt; omega⟩) else (⟨x.2.val, by have := x.2.isLt; omega⟩, ⟨x.1.val - 1, by have := x.1.isLt; omega⟩), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨k, l⟩ := x
    by_cases h : k.val ≤ l.val
    · have h2 : ¬ (l.val + 1 ≤ k.val) := by omega
      simp [h, h2]
    · have h2 : l.val ≤ k.val - 1 := by omega
      have h3 : k.val - 1 + 1 = k.val := by omega
      simp [h, h2, h3]
  · intro x hx
    obtain ⟨k, l⟩ := x
    by_cases h : k.val ≤ l.val <;> simp [h, Prod.ext_iff, Fin.ext_iff] at hx <;> omega
  · intro x
    obtain ⟨k, l⟩ := x
    dsimp only
    split_ifs with h
    · exact Or.inl ⟨h, rfl, rfl⟩
    · exact Or.inr ⟨by omega, rfl, by show k.val - 1 + 1 = k.val; omega⟩
end N10
theorem fin_partner_involution : ∀ (p : ℕ), ∃ φ : Fin (p + 3) × Fin (p + 2) → Fin (p + 3) × Fin (p + 2), (∀ x, φ (φ x) = x) ∧ (∀ x, φ x ≠ x) ∧ (∀ x : Fin (p + 3) × Fin (p + 2), (x.1.val ≤ x.2.val ∧ (φ x).1.val = x.2.val + 1 ∧ (φ x).2.val = x.1.val) ∨ (x.2.val < x.1.val ∧ (φ x).1.val = x.2.val ∧ (φ x).2.val + 1 = x.1.val))
  := @N10.fin_partner_involution
namespace N11
theorem sum_involution_zero : ∀ {α : Type} [Fintype α] {A : Type u} [AddCommGroup A] (T : α → A) (φ : α → α), (∀ x, φ (φ x) = x) → (∀ x, φ x ≠ x) → (∀ x, T (φ x) = -T x) → ∑ x, T x = 0 := by
  intro α _ A _ T φ hφφ hne hT
  refine Finset.sum_involution (fun a _ => φ a) ?_ ?_ ?_ ?_
  · intro a _
    simp [hT a]
  · intro a _ _
    exact hne a
  · intro a _
    exact Finset.mem_univ _
  · intro a _
    exact hφφ a
end N11
theorem sum_involution_zero : ∀ {α : Type} [Fintype α] {A : Type u} [AddCommGroup A] (T : α → A) (φ : α → α), (∀ x, φ (φ x) = x) → (∀ x, φ x ≠ x) → (∀ x, T (φ x) = -T x) → ∑ x, T x = 0
  := @N11.sum_involution_zero
namespace N12
theorem cech_term_partner : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (σ : Fin (p + 3) → ι) (b : CechCochain F U p) (k : Fin (p + 3)) (l : Fin (p + 2)) (k' : Fin (p + 3)) (l' : Fin (p + 2)), ((k.val ≤ l.val ∧ k'.val = l.val + 1 ∧ l'.val = k.val) ∨ (l.val < k.val ∧ k'.val = l.val ∧ l'.val + 1 = k.val)) → ((-1 : ℤ) ^ ((k : ℕ) + (l : ℕ))) • (F.map (homOfLE (cechInter_le U σ k)).op).hom ((F.map (homOfLE (cechInter_le U (σ ∘ k.succAbove) l)).op).hom (b (σ ∘ k.succAbove ∘ l.succAbove))) = -(((-1 : ℤ) ^ ((k' : ℕ) + (l' : ℕ))) • (F.map (homOfLE (cechInter_le U σ k')).op).hom ((F.map (homOfLE (cechInter_le U (σ ∘ k'.succAbove) l')).op).hom (b (σ ∘ k'.succAbove ∘ l'.succAbove)))) := by
  intro X ι F U p σ b k l k' l' hrel
  have hfun : k.succAbove ∘ l.succAbove = k'.succAbove ∘ l'.succAbove := by
    funext j
    apply Fin.ext
    rcases hrel with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp_all <;> omega
    · simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp_all <;> omega
  have hsign : ((-1 : ℤ) ^ ((k : ℕ) + (l : ℕ))) = -((-1 : ℤ) ^ ((k' : ℕ) + (l' : ℕ))) := by
    rcases hrel with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have e : (k' : ℕ) + (l' : ℕ) = (k : ℕ) + (l : ℕ) + 1 := by omega
      rw [e, pow_succ]
      ring
    · have e : (k : ℕ) + (l : ℕ) = (k' : ℕ) + (l' : ℕ) + 1 := by omega
      rw [e, pow_succ]
      ring
  have Lcomp : ∀ (σ' : Fin (p + 3) → ι) (k₀ : Fin (p + 3)) (l₀ : Fin (p + 2)) (y : F.obj (op (cechInter U (σ' ∘ k₀.succAbove ∘ l₀.succAbove)))), (F.map (homOfLE (cechInter_le U σ' k₀)).op).hom ((F.map (homOfLE (cechInter_le U (σ' ∘ k₀.succAbove) l₀)).op).hom y) = (F.map (homOfLE ((cechInter_le U σ' k₀).trans (cechInter_le U (σ' ∘ k₀.succAbove) l₀))).op).hom y := by
    intro σ' k₀ l₀ y
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have trans : ∀ (τ τ' : Fin (p + 1) → ι) (h : τ = τ') (g : Opens X) (h1 : g ≤ cechInter U τ) (h2 : g ≤ cechInter U τ'), (F.map (homOfLE h1).op).hom (b τ) = (F.map (homOfLE h2).op).hom (b τ') := by
    intro τ τ' h g h1 h2
    subst h
    rfl
  rw [Lcomp σ k l (b (σ ∘ k.succAbove ∘ l.succAbove)), Lcomp σ k' l' (b (σ ∘ k'.succAbove ∘ l'.succAbove)), hsign, neg_smul]
  congr 1
  congr 1
  exact trans _ _ (by rw [Function.comp_assoc, Function.comp_assoc, hfun]) _ _ _
end N12
theorem cech_term_partner : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (σ : Fin (p + 3) → ι) (b : CechCochain F U p) (k : Fin (p + 3)) (l : Fin (p + 2)) (k' : Fin (p + 3)) (l' : Fin (p + 2)), ((k.val ≤ l.val ∧ k'.val = l.val + 1 ∧ l'.val = k.val) ∨ (l.val < k.val ∧ k'.val = l.val ∧ l'.val + 1 = k.val)) → ((-1 : ℤ) ^ ((k : ℕ) + (l : ℕ))) • (F.map (homOfLE (cechInter_le U σ k)).op).hom ((F.map (homOfLE (cechInter_le U (σ ∘ k.succAbove) l)).op).hom (b (σ ∘ k.succAbove ∘ l.succAbove))) = -(((-1 : ℤ) ^ ((k' : ℕ) + (l' : ℕ))) • (F.map (homOfLE (cechInter_le U σ k')).op).hom ((F.map (homOfLE (cechInter_le U (σ ∘ k'.succAbove) l')).op).hom (b (σ ∘ k'.succAbove ∘ l'.succAbove))))
  := @N12.cech_term_partner
namespace N13
theorem cechD_double_expand : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p) (σ : Fin (p + 3) → ι), cechD F U (p + 1) (cechD F U p b) σ = ∑ x : Fin (p + 3) × Fin (p + 2), ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) • (F.map (homOfLE (cechInter_le U σ x.1)).op).hom ((F.map (homOfLE (cechInter_le U (σ ∘ x.1.succAbove) x.2)).op).hom (b (σ ∘ x.1.succAbove ∘ x.2.succAbove))) := by
  intro X ι F U p b σ
  simp only [cechD]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [map_zsmul, smul_smul, pow_add]
  rfl
end N13
theorem cechD_double_expand : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p) (σ : Fin (p + 3) → ι), cechD F U (p + 1) (cechD F U p b) σ = ∑ x : Fin (p + 3) × Fin (p + 2), ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) • (F.map (homOfLE (cechInter_le U σ x.1)).op).hom ((F.map (homOfLE (cechInter_le U (σ ∘ x.1.succAbove) x.2)).op).hom (b (σ ∘ x.1.succAbove ∘ x.2.succAbove)))
  := @N13.cechD_double_expand
namespace N5












theorem cechD_sq : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p), cechD F U (p + 1) (cechD F U p b) = 0 := by
  intro X ι F U p b
  funext σ
  obtain ⟨φ, hφφ, hne, hrel⟩ := fin_partner_involution p
  show cechD F U (p + 1) (cechD F U p b) σ = 0
  rw [cechD_double_expand]
  apply sum_involution_zero _ φ hφφ hne
  intro x
  have h := cech_term_partner F U p σ b x.1 x.2 (φ x).1 (φ x).2 (hrel x)
  rw [h, neg_neg]
end N5
theorem cechD_sq : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p), cechD F U (p + 1) (cechD F U p b) = 0
  := @N5.cechD_sq
namespace N2



theorem unit_comp_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (y : Sheaf.H F (n + 1)) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) (hy : κ.map F c hc = y), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ ι 𝔘 n κ F ω y c hc hy
  subst hy
  obtain ⟨b, hb⟩ := cech_unit_coboundary F 𝔘 ω n c hc
  have hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) = 0 :=
    cechD_sq (pushRestrict F (𝔘 ω)).1 𝔘 n b
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [← hb]; exact hd
  have h2 : κ.map (pushRestrict F (𝔘 ω)) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) hd = 0 :=
    κ.map_coboundary (pushRestrict F (𝔘 ω)) b hd
  have h3 : κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc' = 0 := by
    convert h2 using 2
    exact hb.symm
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
  exact h3
end N2
theorem unit_comp_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (y : Sheaf.H F (n + 1)) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) (hy : κ.map F c hc = y), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N2.unit_comp_zero
namespace N3
theorem les_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (H1 : ∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G) (h0 : ∀ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ η) (add_zero (n + 1)) = 0) (hQ : Subsingleton (Sheaf.H (cokernel η) (n + 1))), Subsingleton (Sheaf.H G (n + 1)) := by
  intro X hE n H1 F G η h0 hQ
  let p : F ⟶ Abelian.image η := Abelian.factorThruImage η
  let j : Abelian.image η ⟶ G := Abelian.image.ι η
  have hfac : p ≫ j = η := Abelian.image.fac η
  -- 0 → ker p → F → image η → 0
  let S1 : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS1 : S1.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance
  -- 0 → image η → G → cokernel j → 0
  let Sj : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hSj : Sj.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel j) inferInstance inferInstance
  -- every class of H^{n+1}(image η) lifts to H^{n+1}(F)
  have surj : ∀ x : Sheaf.H (Abelian.image η) (n + 1), ∃ z : Sheaf.H F (n + 1),
      Abelian.Ext.comp z (Abelian.Ext.mk₀ p) (add_zero (n + 1)) = x := by
    intro x
    exact Abelian.Ext.covariant_sequence_exact₃ _ hS1 x rfl
      (@Subsingleton.elim (Sheaf.H (kernel p) (n + 1 + 1)) (H1 (kernel p)) _ _)
  -- coker j and coker η agree
  have e : cokernel η ≅ cokernel j :=
    (cokernelIsoOfEq hfac).symm ≪≫ cokernelEpiComp p j
  have hQj : Subsingleton (Sheaf.H (cokernel j) (n + 1)) := by
    refine ⟨fun a b => ?_⟩
    have tr : ∀ x : Sheaf.H (cokernel j) (n + 1),
        Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ e.inv) (add_zero (n + 1)))
          (Abelian.Ext.mk₀ e.hom) (add_zero (n + 1)) = x := by
      intro x
      rw [Abelian.Ext.comp_assoc_of_third_deg_zero x (Abelian.Ext.mk₀ e.inv) (Abelian.Ext.mk₀ e.hom) (add_zero (n + 1)),
        Abelian.Ext.mk₀_comp_mk₀, e.inv_hom_id, Abelian.Ext.comp_mk₀_id]
    calc a = Abelian.Ext.comp (Abelian.Ext.comp a (Abelian.Ext.mk₀ e.inv) (add_zero (n + 1)))
          (Abelian.Ext.mk₀ e.hom) (add_zero (n + 1)) := (tr a).symm
      _ = Abelian.Ext.comp (Abelian.Ext.comp b (Abelian.Ext.mk₀ e.inv) (add_zero (n + 1)))
          (Abelian.Ext.mk₀ e.hom) (add_zero (n + 1)) := by
          rw [@Subsingleton.elim (Sheaf.H (cokernel η) (n + 1)) hQ
            (Abelian.Ext.comp a (Abelian.Ext.mk₀ e.inv) (add_zero (n + 1)))
            (Abelian.Ext.comp b (Abelian.Ext.mk₀ e.inv) (add_zero (n + 1)))]
      _ = b := tr b
  have hzero : ∀ x : Sheaf.H G (n + 1), x = 0 := by
    intro x
    have hx2 : Abelian.Ext.comp x (Abelian.Ext.mk₀ (cokernel.π j)) (add_zero (n + 1)) = 0 :=
      @Subsingleton.elim (Sheaf.H (cokernel j) (n + 1)) hQj _ _
    obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hSj x hx2
    obtain ⟨z, hz⟩ := surj x₁
    calc x = Abelian.Ext.comp x₁ (Abelian.Ext.mk₀ j) (add_zero (n + 1)) := hx₁.symm
      _ = Abelian.Ext.comp (Abelian.Ext.comp z (Abelian.Ext.mk₀ p) (add_zero (n + 1)))
          (Abelian.Ext.mk₀ j) (add_zero (n + 1)) := by rw [hz]
      _ = Abelian.Ext.comp z (Abelian.Ext.comp (Abelian.Ext.mk₀ p) (Abelian.Ext.mk₀ j) rfl)
          (add_zero (n + 1)) :=
          Abelian.Ext.comp_assoc_of_third_deg_zero z (Abelian.Ext.mk₀ p) (Abelian.Ext.mk₀ j) (add_zero (n + 1))
      _ = Abelian.Ext.comp z (Abelian.Ext.mk₀ η) (add_zero (n + 1)) := by
          rw [Abelian.Ext.mk₀_comp_mk₀, hfac]
      _ = 0 := h0 z
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N3
theorem les_subsingleton : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (H1 : ∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (η : F ⟶ G) (h0 : ∀ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ η) (add_zero (n + 1)) = 0) (hQ : Subsingleton (Sheaf.H (cokernel η) (n + 1))), Subsingleton (Sheaf.H G (n + 1))
  := @N3.les_subsingleton
namespace N14
theorem stalk_map_epi_of_epi : ∀ {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (g : A ⟶ B) [Epi g] (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g.hom) := by
  intro X A B g _ x
  have hls : CategoryTheory.Sheaf.IsLocallySurjective g :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} g).2 inferInstance
  have hpre : TopCat.Presheaf.IsLocallySurjective g.hom := hls
  have hs := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks g.hom).1 hpre x
  exact (AddCommGrpCat.epi_iff_surjective _).2 hs
end N14
theorem stalk_map_epi_of_epi : ∀ {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (g : A ⟶ B) [Epi g] (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map g.hom)
  := @N14.stalk_map_epi_of_epi
namespace N15
theorem stalk_map_zero_morphism : ∀ {X : TopCat.{u}} (F G : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X), (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (0 : F ⟶ G) = 0 := by
  intro X F G x
  apply TopCat.Presheaf.stalk_hom_ext F
  intro U hxU
  rw [TopCat.Presheaf.stalkFunctor_map_germ U x hxU, NatTrans.app_zero, zero_comp]
  exact comp_zero.symm
end N15
theorem stalk_map_zero_morphism : ∀ {X : TopCat.{u}} (F G : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X), (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (0 : F ⟶ G) = 0
  := @N15.stalk_map_zero_morphism
namespace N16
theorem epi_zero_isZero : ∀ {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] {Y Z : C} (g : Y ⟶ Z), Epi g → g = 0 → Limits.IsZero Z := by
  intro C _ _ Y Z g hg h
  rw [Limits.IsZero.iff_id_eq_zero]
  exact (cancel_epi g).1 (by rw [Category.comp_id, Limits.comp_zero]; exact h)
end N16
theorem epi_zero_isZero : ∀ {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] {Y Z : C} (g : Y ⟶ Z), Epi g → g = 0 → Limits.IsZero Z
  := @N16.epi_zero_isZero
namespace N6









theorem cok_stalk_zero_of_iso : ∀ {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (x : X), IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) := by
  intro X A B f x hiso
  have h1 : f.hom ≫ (cokernel.π f).hom = 0 := by
    exact congrArg (fun φ => φ.hom) (cokernel.condition f)
  have hcond : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom = 0 := by
    rw [← Functor.map_comp, h1, stalk_map_zero_morphism]
  have hz : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).hom = 0 :=
    (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)).1 (by rw [hcond, comp_zero])

  exact epi_zero_isZero _ (stalk_map_epi_of_epi B (cokernel f) (cokernel.π f) x) hz
end N6
theorem cok_stalk_zero_of_iso : ∀ {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (x : X), IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x)
  := @N6.cok_stalk_zero_of_iso
namespace N7






theorem cok_stalk_zero_of_zero : ∀ {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (x : X), IsZero (TopCat.Presheaf.stalk B.1 x) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) := by
  intro X A B f x hB
  exact epi_zero_isZero _ (stalk_map_epi_of_epi B (cokernel f) (cokernel.π f) x) (hB.eq_of_src _ 0)
end N7
theorem cok_stalk_zero_of_zero : ∀ {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (x : X), IsZero (TopCat.Presheaf.stalk B.1 x) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x)
  := @N7.cok_stalk_zero_of_zero
namespace N8
theorem unit_stalk_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∈ U), IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  have key : ∀ (V : Opens X) (m : x ∈ V) (s : F.1.obj (op V)),
      ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 V x m) s) = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x m) (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op V)) s) := by
    intro V m s
    exact ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ V x m (unitPushRestrict F U).hom) s
  have e1 : ∀ (V' O' : Opens X) (i : O' ⟶ V') (s : F.1.obj (op V')), ConcreteCategory.hom ((pushRestrict F U).1.map i.op) (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op V')) s) = ConcreteCategory.hom (F.1.map (homOfLE (inf_le_left.trans (leOfHom i)) : O' ⊓ U ⟶ V').op) s := by
    intro V' O' i s
    show ConcreteCategory.hom (F.1.map (homOfLE (inf_le_inf_right U (leOfHom i.op.unop))).op) (ConcreteCategory.hom (F.1.map (homOfLE (inf_le_left : V' ⊓ U ≤ V')).op) s) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨V, mV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 a
    obtain ⟨W, mW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 b
    rw [key, key] at hab
    obtain ⟨O, mO, iO, iW, heq⟩ := TopCat.Presheaf.germ_eq (pushRestrict F U).1 x mV mW _ _ hab
    have hA : x ∈ O ⊓ U := Set.mem_inter mO hx
    rw [e1 V O iO s, e1 W O iW t] at heq
    have g1 := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res F.1 (homOfLE (inf_le_left.trans (leOfHom iO)) : O ⊓ U ⟶ V) x hA) s
    have g2 := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res F.1 (homOfLE (inf_le_left.trans (leOfHom iW)) : O ⊓ U ⟶ W) x hA) t
    exact g1.symm.trans ((congrArg (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (O ⊓ U) x hA)) heq).trans g2)
  · intro τ
    obtain ⟨V, mV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 τ
    have hVU : x ∈ V ⊓ U := Set.mem_inter mV hx
    refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hVU) s, ?_⟩
    refine (key (V ⊓ U) hVU s).trans ?_
    exact ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hVU) s
end N8
theorem unit_stalk_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∈ U), IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N8.unit_stalk_iso
namespace N9
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∉ closure (U : Set X)), IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  let N : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hall : ∀ a : (TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u}), a = 0 := by
    intro a
    obtain ⟨V, mV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
    have hO : x ∈ N ⊓ V := Set.mem_inter hx mV
    have hbot : N ⊓ V ⊓ U = ⊥ := by
      apply SetLike.coe_injective
      ext y
      constructor
      · intro hy
        exact (hy.1.1 (subset_closure hy.2)).elim
      · intro hy
        simp at hy
    have hT : IsTerminal (F.1.obj (op (N ⊓ V ⊓ U))) := TopCat.Sheaf.isTerminalOfEqEmpty F hbot
    have hsub := AddCommGrpCat.subsingleton_of_isZero hT.isZero
    have hg : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_right : N ⊓ V ≤ V)).op) s = 0 :=
      @Subsingleton.elim _ hsub _ _
    have h2 := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_right : N ⊓ V ≤ V)) x hO) s
    exact h2.symm.trans (by rw [ConcreteCategory.comp_apply, hg, map_zero])
  haveI : Subsingleton (TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u}) := ⟨fun a b => (hall a).trans (hall b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N9
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∉ closure (U : Set X)), IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N9.pushRestrict_stalk_zero
namespace N4












theorem cokernel_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∉ frontier (U : Set X)), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  by_cases hxU : x ∈ U
  · exact cok_stalk_zero_of_iso F (pushRestrict F U) (unitPushRestrict F U) x (unit_stalk_iso F U x hxU)
  · have hxc : x ∉ closure (U : Set X) := fun hc =>
      hx ⟨hc, fun hi => hxU (by rw [U.isOpen.interior_eq] at hi; exact hi)⟩
    exact cok_stalk_zero_of_zero F (pushRestrict F U) (unitPushRestrict F U) x (pushRestrict_stalk_zero F U x hxc)
end N4
theorem cokernel_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∉ frontier (U : Set X)), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N4.cokernel_unit_stalk_zero
namespace N0












theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n H1 H2 ι 𝔘 hcov κ F hLeray ω
  have h0 : ∀ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro y
    obtain ⟨c, hc, hy⟩ := hLeray y
    exact unit_comp_zero 𝔘 n κ F ω y c hc hy
  have hint : interior (frontier (𝔘 ω : Set X)) = ∅ := by
    ext x
    constructor
    · intro hx
      have hcl : x ∈ closure (𝔘 ω : Set X) := frontier_subset_closure (interior_subset hx)
      obtain ⟨y, hyo, hyU⟩ := mem_closure_iff.1 hcl _ isOpen_interior hx
      have hy1 : y ∈ frontier (𝔘 ω : Set X) := interior_subset hyo
      have hy2 : y ∉ interior (𝔘 ω : Set X) := hy1.2
      rw [(𝔘 ω).isOpen.interior_eq] at hy2
      exact absurd hyU hy2
    · intro h
      exact ((Set.mem_empty_iff_false x).1 h).elim
  exact les_subsingleton n H1 F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) h0
    (H2 (frontier (𝔘 ω : Set X)) isClosed_frontier hint (cokernel (unitPushRestrict F (𝔘 ω)))
      (fun x hx => cokernel_unit_stalk_zero F (𝔘 ω) x hx))
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
