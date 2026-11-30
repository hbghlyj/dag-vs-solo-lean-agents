import Mathlib

/-! Čech-induction target, team run R01 (platform v9.2, 4 Haiku workers, medium effort, no hints).
    Assembled by the platform from the verified nodes; checked on AXLE (Lean 4.36.0 with Mathlib); AXLE adds only the `import Mathlib` line above. -/

open CategoryTheory Limits TopologicalSpace Opposite

universe u v w x

namespace AltCech

/-! ## Definitions (part of the pinned statement) -/

variable {X : TopCat.{u}}

/-- `U_σ = U_{σ 0} ∩ ⋯ ∩ U_{σ p}` for a tuple `σ` of indices into a finite family `U`. -/
def inter {n : ℕ} (U : Fin n → Opens X) {p : ℕ} (σ : Fin (p + 1) → Fin n) : Opens X := ⨅ k, U (σ k)

/-- Dropping index `k` from a tuple can only enlarge the intersection. -/
theorem inter_le {n : ℕ} (U : Fin n → Opens X) {p : ℕ} (σ : Fin (p + 2) → Fin n) (k : Fin (p + 2)) :
    inter U σ ≤ inter U (σ ∘ k.succAbove) :=
  le_iInf fun i => iInf_le (fun j => U (σ j)) (k.succAbove i)

/-- Alternating Čech `p`-cochains of the presheaf `F` for the finite family `U`:
a section of `F` over `U_σ` for every strictly increasing tuple `σ : Fin (p+1) → Fin n`. -/
def AltCochain (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (U : Fin n → Opens X) (p : ℕ) : Type u :=
  ∀ σ : {σ : Fin (p + 1) → Fin n // StrictMono σ}, F.obj (op (inter U σ.1))

instance (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (U : Fin n → Opens X) (p : ℕ) :
    AddCommGroup (AltCochain F U p) := by
  unfold AltCochain; infer_instance

/-- The Čech differential `(dc)_σ = Σ_k (-1)^k c_{σ without k}|_{U_σ}` on alternating cochains. -/
def altD (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (U : Fin n → Opens X) (p : ℕ) :
    AltCochain F U p → AltCochain F U (p + 1) := fun c σ =>
  ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
    (F.map (homOfLE (inter_le U σ.1 k)).op).hom (c ⟨σ.1 ∘ k.succAbove, σ.2.comp (Fin.strictMono_succAbove k)⟩)

/-- `Ȟ^{p+1}(U, F) = 0` for the alternating Čech complex: every `(p+1)`-cocycle is a coboundary. -/
def AltAcyclicAt (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (U : Fin n → Opens X) (p : ℕ) : Prop :=
  ∀ c : AltCochain F U (p + 1), altD F U (p + 1) c = 0 → ∃ b : AltCochain F U p, altD F U p b = c

end AltCech

open AltCech

namespace N14
theorem alt_acyclic_empty : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : Fin 0 → Opens X) (p : ℕ), AltAcyclicAt F U p := by
  intro X F U p c _
  refine ⟨0, ?_⟩
  funext σ
  exact Fin.elim0 (σ.1 0)
end N14
theorem alt_acyclic_empty : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : Fin 0 → Opens X) (p : ℕ),
    AltAcyclicAt F U p
  := @N14.alt_acyclic_empty
namespace N1
theorem alt_restr_bij : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X} (h : A = B),
    Function.Bijective (F.map (homOfLE h.le).op).hom := by
  intro X F A B h
  subst h
  simp
  exact Function.bijective_id
end N1
theorem alt_restr_bij : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X} (h : A = B),
    Function.Bijective (F.map (homOfLE h.le).op).hom
  := @N1.alt_restr_bij
namespace N2
theorem alt_inter_link : ∀ {X : TopCat.{u}} {m s : ℕ} (U : Fin (m+1) → Opens X) (τ : Fin (s+1) → Fin m),
    inter (fun i : Fin m => U 0 ⊓ U i.succ) τ = inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ)) := by
  intro X m s U τ
  apply le_antisymm
  · unfold inter
    refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => exact (iInf_le_of_le 0 inf_le_left).trans (le_of_eq (by simp))
    | succ j => exact iInf_le_of_le j (inf_le_right.trans (le_of_eq rfl))
  · unfold inter
    refine le_iInf fun j => ?_
    refine le_inf ?_ ?_
    · exact (iInf_le _ 0).trans (le_of_eq (by simp))
    · exact (iInf_le _ j.succ).trans (le_of_eq rfl)
end N2
theorem alt_inter_link : ∀ {X : TopCat.{u}} {m s : ℕ} (U : Fin (m+1) → Opens X) (τ : Fin (s+1) → Fin m),
    inter (fun i : Fin m => U 0 ⊓ U i.succ) τ = inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ))
  := @N2.alt_inter_link
namespace N3
theorem alt_link_le : ∀ {X : TopCat.{u}} {m s : ℕ} (U : Fin (m+1) → Opens X) (τ : Fin (s+1) → Fin m),
    inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ)) ≤ inter U (Fin.succ ∘ τ) := by
  intro X m s U τ
  unfold inter
  refine le_iInf fun j => ?_
  exact (iInf_le _ j.succ).trans (le_of_eq (by simp))
end N3
theorem alt_link_le : ∀ {X : TopCat.{u}} {m s : ℕ} (U : Fin (m+1) → Opens X) (τ : Fin (s+1) → Fin m),
    inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ)) ≤ inter U (Fin.succ ∘ τ)
  := @N3.alt_link_le
namespace N4
theorem alt_V_le : ∀ {X : TopCat.{u}} {m s : ℕ} (U : Fin (m+1) → Opens X) (τ : Fin (s+1) → Fin m),
    inter (fun i : Fin m => U 0 ⊓ U i.succ) τ ≤ inter (fun i : Fin m => U i.succ) τ := by
  intro X m s U τ
  unfold inter
  exact iInf_mono fun k => inf_le_right
end N4
theorem alt_V_le : ∀ {X : TopCat.{u}} {m s : ℕ} (U : Fin (m+1) → Opens X) (τ : Fin (s+1) → Fin m),
    inter (fun i : Fin m => U 0 ⊓ U i.succ) τ ≤ inter (fun i : Fin m => U i.succ) τ
  := @N4.alt_V_le
namespace N5
theorem alt_succ_mono : ∀ {m s : ℕ} (τ : Fin s → Fin m), StrictMono τ → StrictMono (Fin.succ ∘ τ) := by
  intro m s τ hτ a b hab
  exact Fin.succ_lt_succ_iff.mpr (hτ hab)
end N5
theorem alt_succ_mono : ∀ {m s : ℕ} (τ : Fin s → Fin m), StrictMono τ → StrictMono (Fin.succ ∘ τ)
  := @N5.alt_succ_mono
namespace N6
theorem alt_cons_mono : ∀ {m s : ℕ} (τ : Fin s → Fin m), StrictMono τ →
    StrictMono (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ) : Fin (s+1) → Fin (m+1)) := by
  intro m s τ hτ a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ b' => simp only [Fin.cons_zero, Fin.cons_succ]; exact Fin.succ_pos _
  | succ a' =>
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b' =>
      simp only [Fin.cons_succ, Function.comp]
      exact Fin.succ_lt_succ_iff.mpr (hτ (Fin.succ_lt_succ_iff.mp hab))
end N6
theorem alt_cons_mono : ∀ {m s : ℕ} (τ : Fin s → Fin m), StrictMono τ →
    StrictMono (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ) : Fin (s+1) → Fin (m+1))
  := @N6.alt_cons_mono
namespace N7
theorem alt_case_split : ∀ {m k : ℕ} (σ : Fin (k+1) → Fin (m+1)), StrictMono σ →
    (∃ ρ : Fin (k+1) → Fin m, StrictMono ρ ∧ σ = Fin.succ ∘ ρ) ∨
    (∃ τ : Fin k → Fin m, StrictMono τ ∧ σ = (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ) : Fin (k+1) → Fin (m+1))) := by
  intro m k σ hσ
  have key : ∀ i : Fin (k+1), (0 : Fin (k+1)) < i → 0 < (σ i).val := by
    intro i hi
    have h1 := hσ hi
    rw [Fin.lt_def] at h1
    omega
  by_cases h0 : σ 0 = 0
  · right
    refine ⟨fun i => ⟨(σ i.succ).val - 1, ?_⟩, ?_, ?_⟩
    · have h2 := key i.succ (Fin.succ_pos i)
      have h3 := (σ i.succ).isLt
      omega
    · intro a b hab
      have h1 := hσ (Fin.succ_lt_succ_iff.mpr hab)
      rw [Fin.lt_def] at h1
      have h2 := key a.succ (Fin.succ_pos a)
      have h3 := key b.succ (Fin.succ_pos b)
      show (σ a.succ).val - 1 < (σ b.succ).val - 1
      omega
    · funext i
      apply Fin.ext
      induction i using Fin.cases with
      | zero => simp [h0]
      | succ j =>
        have h2 := key j.succ (Fin.succ_pos j)
        simp only [Fin.cons_succ, Function.comp, Fin.val_succ]
        show (σ j.succ).val = (σ j.succ).val - 1 + 1
        omega
  · left
    have hpos : ∀ i : Fin (k+1), 0 < (σ i).val := by
      intro i
      by_cases hi : (0 : Fin (k+1)) < i
      · exact key i hi
      · have : i = 0 := by
          apply Fin.ext
          have := Fin.le_zero_iff.mp (not_lt.mp hi)
          exact this ▸ rfl
        subst this
        exact Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
    refine ⟨fun i => ⟨(σ i).val - 1, ?_⟩, ?_, ?_⟩
    · have h3 := (σ i).isLt
      omega
    · intro a b hab
      have h1 := hσ hab
      rw [Fin.lt_def] at h1
      have h2 := hpos a
      show (σ a).val - 1 < (σ b).val - 1
      omega
    · funext i
      apply Fin.ext
      have h2 := hpos i
      simp only [Function.comp, Fin.val_succ]
      show (σ i).val = (σ i).val - 1 + 1
      omega
end N7
theorem alt_case_split : ∀ {m k : ℕ} (σ : Fin (k+1) → Fin (m+1)), StrictMono σ →
    (∃ ρ : Fin (k+1) → Fin m, StrictMono ρ ∧ σ = Fin.succ ∘ ρ) ∨
    (∃ τ : Fin k → Fin m, StrictMono τ ∧ σ = (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ) : Fin (k+1) → Fin (m+1)))
  := @N7.alt_case_split
namespace N8
theorem alt_altD_sub : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (U : Fin n → Opens X) (q : ℕ)
    (x y : AltCochain F U q), altD F U q (x - y) = altD F U q x - altD F U q y := by
  intro X F n U q x y
  have hs : ∀ {p : ℕ} (a b : AltCochain F U p) (σ : {σ : Fin (p+1) → Fin n // StrictMono σ}),
      (a - b) σ = a σ - b σ := fun a b σ => rfl
  funext σ
  simp only [altD, hs, map_sub, smul_sub, Finset.sum_sub_distrib]
end N8
theorem alt_altD_sub : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (U : Fin n → Opens X) (q : ℕ)
    (x y : AltCochain F U q), altD F U q (x - y) = altD F U q x - altD F U q y
  := @N8.alt_altD_sub
namespace N10
theorem alt_altD_nonlink : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {m q : ℕ} (U : Fin (m+1) → Opens X)
    (b : AltCochain F U q) (a : AltCochain F (fun i => U i.succ) q),
    (∀ (ρ : {ρ : Fin (q+1) → Fin m // StrictMono ρ}) (hs : StrictMono (Fin.succ ∘ ρ.1)),
      b ⟨Fin.succ ∘ ρ.1, hs⟩ = a ρ) →
    ∀ (τ : {τ : Fin (q+2) → Fin m // StrictMono τ}) (hs : StrictMono (Fin.succ ∘ τ.1)),
      altD F U q b ⟨Fin.succ ∘ τ.1, hs⟩ = altD F (fun i => U i.succ) q a τ := by
  intro X F m q U b a hb τ hs
  simp only [altD]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact congrArg (F.map (homOfLE _).op).hom
    (hb ⟨τ.1 ∘ k.succAbove, τ.2.comp (Fin.strictMono_succAbove k)⟩
      (alt_succ_mono _ (τ.2.comp (Fin.strictMono_succAbove k))))
end N10
theorem alt_altD_nonlink : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {m q : ℕ} (U : Fin (m+1) → Opens X)
    (b : AltCochain F U q) (a : AltCochain F (fun i => U i.succ) q),
    (∀ (ρ : {ρ : Fin (q+1) → Fin m // StrictMono ρ}) (hs : StrictMono (Fin.succ ∘ ρ.1)),
      b ⟨Fin.succ ∘ ρ.1, hs⟩ = a ρ) →
    ∀ (τ : {τ : Fin (q+2) → Fin m // StrictMono τ}) (hs : StrictMono (Fin.succ ∘ τ.1)),
      altD F U q b ⟨Fin.succ ∘ τ.1, hs⟩ = altD F (fun i => U i.succ) q a τ
  := @N10.alt_altD_nonlink
namespace N11
theorem alt_altD_link : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {m s : ℕ} (U : Fin (m+1) → Opens X)
    (b : AltCochain F U (s+1)) (L : AltCochain F (fun i : Fin m => U 0 ⊓ U i.succ) s),
    (∀ (ρ : {ρ : Fin (s+1) → Fin m // StrictMono ρ}) (hc : StrictMono (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1) : Fin (s+2) → Fin (m+1)))
      (hv : inter (fun i : Fin m => U 0 ⊓ U i.succ) ρ.1 ≤ inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1))),
      (F.map (homOfLE hv).op).hom (b ⟨Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1), hc⟩) = L ρ) →
    ∀ (τ : {τ : Fin (s+2) → Fin m // StrictMono τ})
      (hc : StrictMono (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1) : Fin (s+3) → Fin (m+1)))
      (hs : StrictMono (Fin.succ ∘ τ.1))
      (hT : inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1)) ≤ inter U (Fin.succ ∘ τ.1))
      (hv2 : inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1)) ≤ inter (fun i : Fin m => U 0 ⊓ U i.succ) τ.1),
      altD F U (s+1) b ⟨Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1), hc⟩ =
        (F.map (homOfLE hT).op).hom (b ⟨Fin.succ ∘ τ.1, hs⟩) -
        (F.map (homOfLE hv2).op).hom (altD F (fun i : Fin m => U 0 ⊓ U i.succ) s L τ) := by
  intro X F m s U b L hL τ hc hs hT hv2
  have hgen : ∀ (f g : Fin (s+2) → Fin (m+1)) (p : StrictMono f) (q : StrictMono g) (h : f = g)
      (l1 : inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1)) ≤ inter U f)
      (l2 : inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1)) ≤ inter U g),
      (F.map (homOfLE l1).op).hom (b ⟨f, p⟩) = (F.map (homOfLE l2).op).hom (b ⟨g, q⟩) := by
    intro f g p q h l1 l2
    subst h
    rfl
  simp only [altD]
  rw [Fin.sum_univ_succ, map_sum]
  have idx0 : (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1) : Fin (s+3) → Fin (m+1)) ∘ Fin.succAbove 0
      = Fin.succ ∘ τ.1 := by
    funext j
    simp [Fin.succAbove_zero]
  have h0 := hgen _ _ (hc.comp (Fin.strictMono_succAbove 0)) hs idx0 (inter_le U _ 0) hT
  have idx : ∀ i : Fin (s+2), (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1) : Fin (s+3) → Fin (m+1)) ∘ i.succ.succAbove
      = (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ (τ.1 ∘ i.succAbove)) : Fin (s+2) → Fin (m+1)) := by
    intro i
    funext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Fin.succAbove]
    · by_cases h : j'.castSucc < i <;> simp [Fin.succAbove, h]
  have Ki : ∀ i : Fin (s+2), (F.map (homOfLE (inter_le U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1)) i.succ)).op).hom
      (b ⟨(Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1)) ∘ i.succ.succAbove, hc.comp (Fin.strictMono_succAbove i.succ)⟩)
      = (F.map (homOfLE hv2).op).hom ((F.map (homOfLE (inter_le (fun i : Fin m => U 0 ⊓ U i.succ) τ.1 i)).op).hom
          (L ⟨τ.1 ∘ i.succAbove, τ.2.comp (Fin.strictMono_succAbove i)⟩)) := by
    intro i
    rw [← hL ⟨τ.1 ∘ i.succAbove, τ.2.comp (Fin.strictMono_succAbove i)⟩
      (alt_cons_mono _ (τ.2.comp (Fin.strictMono_succAbove i))) (alt_inter_link U _).le]
    refine (hgen _ _ (hc.comp (Fin.strictMono_succAbove i.succ))
      (alt_cons_mono _ (τ.2.comp (Fin.strictMono_succAbove i))) (idx i)
      (inter_le U _ i.succ) ((inter_le U _ i.succ).trans (le_of_eq (congrArg (inter U) (idx i))))).trans ?_
    simp only [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Fin.val_zero, pow_zero, one_smul]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Ki i, map_zsmul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
end N11
theorem alt_altD_link : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {m s : ℕ} (U : Fin (m+1) → Opens X)
    (b : AltCochain F U (s+1)) (L : AltCochain F (fun i : Fin m => U 0 ⊓ U i.succ) s),
    (∀ (ρ : {ρ : Fin (s+1) → Fin m // StrictMono ρ})
      (hc : StrictMono (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1) : Fin (s+2) → Fin (m+1)))
      (hv : inter (fun i : Fin m => U 0 ⊓ U i.succ) ρ.1 ≤ inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1))),
      (F.map (homOfLE hv).op).hom (b ⟨Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1), hc⟩) = L ρ) →
    ∀ (τ : {τ : Fin (s+2) → Fin m // StrictMono τ})
      (hc : StrictMono (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1) : Fin (s+3) → Fin (m+1)))
      (hs : StrictMono (Fin.succ ∘ τ.1))
      (hT : inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1)) ≤ inter U (Fin.succ ∘ τ.1))
      (hv2 : inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1)) ≤ inter (fun i : Fin m => U 0 ⊓ U i.succ) τ.1),
      altD F U (s+1) b ⟨Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1), hc⟩ =
        (F.map (homOfLE hT).op).hom (b ⟨Fin.succ ∘ τ.1, hs⟩) -
        (F.map (homOfLE hv2).op).hom (altD F (fun i : Fin m => U 0 ⊓ U i.succ) s L τ)
  := @N11.alt_altD_link
namespace N12
theorem alt_restr_altD : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {m q : ℕ} (U : Fin (m+1) → Opens X)
    (x : AltCochain F (fun i => U i.succ) q)
    (hv : ∀ (ρ : {ρ : Fin (q+1) → Fin m // StrictMono ρ}), inter (fun i : Fin m => U 0 ⊓ U i.succ) ρ.1 ≤ inter (fun i => U i.succ) ρ.1)
    (τ : {τ : Fin (q+2) → Fin m // StrictMono τ})
    (hv' : inter (fun i : Fin m => U 0 ⊓ U i.succ) τ.1 ≤ inter (fun i => U i.succ) τ.1),
    altD F (fun i : Fin m => U 0 ⊓ U i.succ) q (fun ρ => (F.map (homOfLE (hv ρ)).op).hom (x ρ)) τ =
      (F.map (homOfLE hv').op).hom (altD F (fun i => U i.succ) q x τ) := by
  intro X F m q U x hv τ hv'
  simp only [altD]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  simp only [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
  rfl
end N12
theorem alt_restr_altD : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {m q : ℕ} (U : Fin (m+1) → Opens X)
    (x : AltCochain F (fun i => U i.succ) q)
    (hv : ∀ (ρ : {ρ : Fin (q+1) → Fin m // StrictMono ρ}), inter (fun i : Fin m => U 0 ⊓ U i.succ) ρ.1 ≤ inter (fun i => U i.succ) ρ.1)
    (τ : {τ : Fin (q+2) → Fin m // StrictMono τ})
    (hv' : inter (fun i : Fin m => U 0 ⊓ U i.succ) τ.1 ≤ inter (fun i => U i.succ) τ.1),
    altD F (fun i : Fin m => U 0 ⊓ U i.succ) q (fun ρ => (F.map (homOfLE (hv ρ)).op).hom (x ρ)) τ =
      (F.map (homOfLE hv').op).hom (altD F (fun i => U i.succ) q x τ)
  := @N12.alt_restr_altD
namespace N13
set_option maxHeartbeats 1000000 in
theorem alt_split_exists : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {m r : ℕ} (U : Fin (m+1) → Opens X) (a : AltCochain F (fun i => U i.succ) (r+1)) (mm : AltCochain F (fun i : Fin m => U 0 ⊓ U i.succ) r), ∃ b : AltCochain F U (r+1), (∀ (ρ : {ρ : Fin (r+2) → Fin m // StrictMono ρ}) (hs : StrictMono (Fin.succ ∘ ρ.1)), b ⟨Fin.succ ∘ ρ.1, hs⟩ = a ρ) ∧ (∀ (ρ : {ρ : Fin (r+1) → Fin m // StrictMono ρ}) (hc : StrictMono (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1) : Fin (r+2) → Fin (m+1))) (hv : inter (fun i : Fin m => U 0 ⊓ U i.succ) ρ.1 ≤ inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1))), (F.map (homOfLE hv).op).hom (b ⟨Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1), hc⟩) = mm ρ) := by
  intro X F m r U a mm
  classical
  have hcomp : ∀ {A B C : Opens X} (p : A ≤ B) (q : B ≤ C) (x : F.obj (op C)),
      (F.map (homOfLE p).op).hom ((F.map (homOfLE q).op).hom x)
        = (F.map (homOfLE (p.trans q)).op).hom x := by
    intro A B C p q x
    have h1 := (F.map_comp (homOfLE q).op (homOfLE p).op).symm
    have h2 : (F.map (homOfLE q).op ≫ F.map (homOfLE p).op).hom x
        = (F.map (homOfLE p).op).hom ((F.map (homOfLE q).op).hom x) := rfl
    rw [← h2, h1] <;> rfl
  have hid : ∀ (A : Opens X) (p : A ≤ A) (x : F.obj (op A)),
      (F.map (homOfLE p).op).hom x = x := by
    intro A p x
    rw [show homOfLE p = 𝟙 A from rfl, op_id, F.map_id] <;> rfl
  -- restriction along an equality of tuples of the shifted family
  have key : ∀ (ρ₁ ρ₂ : {ρ : Fin (r+2) → Fin m // StrictMono ρ})
      (e : Fin.succ ∘ ρ₂.1 = Fin.succ ∘ ρ₁.1),
      (F.map (homOfLE (congrArg (inter U) e).le).op).hom (a ρ₁) = a ρ₂ := by
    intro ρ₁ ρ₂ e
    have hρ : ρ₁ = ρ₂ := Subtype.ext (funext fun k => (Fin.succ_injective _ (congrFun e k)).symm)
    subst hρ
    exact hid _ _ _
  -- restriction of a link cochain along the equality of opens
  have key2 : ∀ (ρ τ : {τ : Fin (r+1) → Fin m // StrictMono τ})
      (E : (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1) : Fin (r+2) → Fin (m+1))
        = Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1))
      (hv : inter (fun i : Fin m => U 0 ⊓ U i.succ) ρ.1 ≤ inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1)))
      (eqU : inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1)) = inter (fun i : Fin m => U 0 ⊓ U i.succ) τ.1),
      (F.map (homOfLE hv).op).hom ((F.map (homOfLE eqU.le).op).hom (mm τ)) = mm ρ := by
    intro ρ τ E hv eqU
    have hρτ : ρ.1 = τ.1 := funext fun k => by simpa using congrFun E k.succ
    obtain rfl : ρ = τ := Subtype.ext hρτ
    exact (hcomp _ _ _).trans (hid _ _ _)
  refine ⟨fun (σ : {σ : Fin (r+1+1) → Fin (m+1) // StrictMono σ}) =>
      if h : ∃ ρ : Fin (r+2) → Fin m, StrictMono ρ ∧ σ.1 = Fin.succ ∘ ρ then
        (F.map (homOfLE (congrArg (inter U) (Classical.choose_spec h).2).le).op).hom
          (a ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
      else
        (F.map (homOfLE ((congrArg (inter U) (Classical.choose_spec
            ((alt_case_split σ.1 σ.2).resolve_left h)).2).trans
            (alt_inter_link (s := r) U (Classical.choose ((alt_case_split σ.1 σ.2).resolve_left h))).symm).le).op).hom
          (mm ⟨Classical.choose ((alt_case_split σ.1 σ.2).resolve_left h),
            (Classical.choose_spec ((alt_case_split σ.1 σ.2).resolve_left h)).1⟩), ?_, ?_⟩
  · intro ρ hs
    have hc : ∃ ρ' : Fin (r+2) → Fin m, StrictMono ρ' ∧
        (⟨Fin.succ ∘ ρ.1, hs⟩ : {σ : Fin (r+1+1) → Fin (m+1) // StrictMono σ}).1 = Fin.succ ∘ ρ' :=
      ⟨ρ.1, ρ.2, rfl⟩
    dsimp only
    rw [dif_pos hc]
    exact key ⟨Classical.choose hc, (Classical.choose_spec hc).1⟩ ρ (Classical.choose_spec hc).2
  · intro ρ hc hv
    have hn : ¬ ∃ ρ' : Fin (r+2) → Fin m, StrictMono ρ' ∧
        (⟨(Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1) : Fin (r+2) → Fin (m+1)), hc⟩ :
          {σ : Fin (r+1+1) → Fin (m+1) // StrictMono σ}).1 = Fin.succ ∘ ρ' := by
      rintro ⟨ρ', _, e⟩
      exact Fin.succ_ne_zero (ρ' 0) (by simpa using (congrFun e 0).symm)
    dsimp only
    rw [dif_neg hn]
    exact key2 ρ ⟨Classical.choose ((alt_case_split _ hc).resolve_left hn),
        (Classical.choose_spec ((alt_case_split _ hc).resolve_left hn)).1⟩
      (Classical.choose_spec ((alt_case_split _ hc).resolve_left hn)).2 hv
      ((congrArg (inter U) (Classical.choose_spec ((alt_case_split _ hc).resolve_left hn)).2).trans
        (alt_inter_link (s := r) U (Classical.choose ((alt_case_split _ hc).resolve_left hn))).symm)
end N13
theorem alt_split_exists : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {m r : ℕ} (U : Fin (m+1) → Opens X)
    (a : AltCochain F (fun i => U i.succ) (r+1)) (mm : AltCochain F (fun i : Fin m => U 0 ⊓ U i.succ) r),
    ∃ b : AltCochain F U (r+1),
      (∀ (ρ : {ρ : Fin (r+2) → Fin m // StrictMono ρ}) (hs : StrictMono (Fin.succ ∘ ρ.1)),
        b ⟨Fin.succ ∘ ρ.1, hs⟩ = a ρ) ∧
      (∀ (ρ : {ρ : Fin (r+1) → Fin m // StrictMono ρ}) (hc : StrictMono (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1) : Fin (r+2) → Fin (m+1)))
        (hv : inter (fun i : Fin m => U 0 ⊓ U i.succ) ρ.1 ≤ inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1))),
        (F.map (homOfLE hv).op).hom (b ⟨Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1), hc⟩) = mm ρ)
  := @N13.alt_split_exists
namespace N15
set_option maxHeartbeats 1000000 in
theorem alt_cone_step : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {m : ℕ} (U : Fin (m+1) → Opens X) (r : ℕ), AltAcyclicAt F (fun i => U i.succ) (r+1) → AltAcyclicAt F (fun i : Fin m => U 0 ⊓ U i.succ) r → AltAcyclicAt F U (r+1) := by
  intro X F m U r hT hL
  unfold AltAcyclicAt at hT hL ⊢
  intro c hc
  have hcomp : ∀ {A B C : Opens X} (p : A ≤ B) (q : B ≤ C) (x : F.obj (op C)),
      (F.map (homOfLE p).op).hom ((F.map (homOfLE q).op).hom x)
        = (F.map (homOfLE (p.trans q)).op).hom x := by
    intro A B C p q x
    have h1 := (F.map_comp (homOfLE q).op (homOfLE p).op).symm
    have h2 : (F.map (homOfLE q).op ≫ F.map (homOfLE p).op).hom x
        = (F.map (homOfLE p).op).hom ((F.map (homOfLE q).op).hom x) := rfl
    rw [← h2, h1] <;> rfl
  have hid : ∀ (A : Opens X) (p : A ≤ A) (x : F.obj (op A)),
      (F.map (homOfLE p).op).hom x = x := by
    intro A p x
    rw [show homOfLE p = 𝟙 A from rfl, op_id, F.map_id] <;> rfl
  -- the tail of c, as a cochain on the tail family
  have hcT : altD F (fun i => U i.succ) (r+1+1)
      (fun ρ => c ⟨Fin.succ ∘ ρ.1, alt_succ_mono ρ.1 ρ.2⟩) = 0 := by
    funext τ
    exact (alt_altD_nonlink F U c (fun ρ => c ⟨Fin.succ ∘ ρ.1, alt_succ_mono ρ.1 ρ.2⟩)
      (fun ρ hs => rfl) τ (alt_succ_mono τ.1 τ.2)).symm.trans
        (congrFun hc ⟨Fin.succ ∘ τ.1, alt_succ_mono τ.1 τ.2⟩)
  obtain ⟨bT, hbT⟩ := hT _ hcT
  -- the link cochain of c
  obtain ⟨cL, hcL⟩ : ∃ cL : AltCochain F (fun i : Fin m => U 0 ⊓ U i.succ) (r+1),
      cL = fun (ρ : {ρ : Fin (r+1+1) → Fin m // StrictMono ρ}) =>
        (F.map (homOfLE (alt_inter_link (s := r+1) U ρ.1).le).op).hom
        (c ⟨(Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1) : Fin (r+1+1+1) → Fin (m+1)),
          alt_cons_mono ρ.1 ρ.2⟩) := ⟨_, rfl⟩
  -- the restriction of bT to the link family
  obtain ⟨g1, hg1⟩ : ∃ g1 : AltCochain F (fun i : Fin m => U 0 ⊓ U i.succ) (r+1),
      g1 = fun (ρ : {ρ : Fin (r+1+1) → Fin m // StrictMono ρ}) =>
        (F.map (homOfLE (alt_V_le (s := r+1) U ρ.1)).op).hom (bT ρ) := ⟨_, rfl⟩
  have hLU : ∀ (ρ : {ρ : Fin (r+1+1) → Fin m // StrictMono ρ}),
      ∀ (hc' : StrictMono (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1) : Fin (r+1+1+1) → Fin (m+1)))
      (hv : inter (fun i : Fin m => U 0 ⊓ U i.succ) ρ.1 ≤ inter U (Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1))),
      (F.map (homOfLE hv).op).hom
        (c ⟨(Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ ρ.1) : Fin (r+1+1+1) → Fin (m+1)), hc'⟩) = cL ρ := by
    intro ρ hc' hv
    rw [hcL] <;> rfl
  -- the link cochain g1 - cL is a cocycle
  have hg : altD F (fun i : Fin m => U 0 ⊓ U i.succ) (r+1) (g1 - cL) = 0 := by
    rw [alt_altD_sub, sub_eq_zero]
    subst hg1
    funext τ
    have hA := alt_restr_altD F U bT (fun ρ => alt_V_le (s := r+1) U ρ.1) τ
      (alt_V_le (s := r+1+1) U τ.1)
    rw [hbT] at hA
    have hc0 := alt_altD_link F U c cL hLU τ (alt_cons_mono τ.1 τ.2) (alt_succ_mono τ.1 τ.2)
      (alt_link_le (s := r+1+1) U τ.1) ((alt_inter_link (s := r+1+1) U τ.1).symm.le)
    have h0 : altD F U (r+1+1) c
        ⟨(Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ.1) : Fin (r+1+1+1+1) → Fin (m+1)),
          alt_cons_mono τ.1 τ.2⟩ = 0 := congrFun hc _
    rw [hc0] at h0
    have h5 := sub_eq_zero.mp h0
    refine hA.trans ?_
    apply (alt_restr_bij F (alt_inter_link (s := r+1+1) U τ.1).symm).injective
    refine (hcomp _ _ _).trans ?_
    rw [← h5] <;> rfl
  obtain ⟨Lb, hLb⟩ := hL _ hg
  obtain ⟨b, hb1, hb2⟩ := alt_split_exists F U bT Lb
  refine ⟨b, ?_⟩
  funext σ
  rcases σ with ⟨σ, hσ⟩
  rcases alt_case_split σ hσ with ⟨ρ, hρ, rfl⟩ | ⟨τ, hτ, rfl⟩
  · have e := alt_altD_nonlink F U b bT hb1 ⟨ρ, hρ⟩ hσ
    rw [hbT] at e
    exact e
  · have e1 := hb1 ⟨τ, hτ⟩ (alt_succ_mono τ hτ)
    have hT' := alt_link_le (s := r+1) U τ
    have hv2' := (alt_inter_link (s := r+1) U τ).symm.le
    have e2 := alt_altD_link F U b Lb hb2 ⟨τ, hτ⟩ hσ (alt_succ_mono τ hτ) hT' hv2'
    have e3 : (F.map (homOfLE hv2').op).hom ((g1 - cL) ⟨τ, hτ⟩)
        = (F.map (homOfLE hT').op).hom (bT ⟨τ, hτ⟩)
          - c ⟨(Fin.cons (0 : Fin (m+1)) (Fin.succ ∘ τ) : Fin (r+1+1+1) → Fin (m+1)), hσ⟩ := by
      rw [show (g1 - cL) ⟨τ, hτ⟩ = g1 ⟨τ, hτ⟩ - cL ⟨τ, hτ⟩ from rfl, map_sub, hg1, hcL]
      dsimp only
      rw [hcomp, hcomp, hid] <;> rfl
    rw [e2, e1, hLb, e3, sub_sub_cancel] <;> rfl
end N15
theorem alt_cone_step : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {m : ℕ} (U : Fin (m+1) → Opens X) (r : ℕ),
    AltAcyclicAt F (fun i => U i.succ) (r+1) →
    AltAcyclicAt F (fun i : Fin m => U 0 ⊓ U i.succ) r → AltAcyclicAt F U (r+1)
  := @N15.alt_cone_step
namespace N0
























































































theorem cech_acyclic_of_H1 : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X), (∀ (n : ℕ) (U : Fin n → Opens X), AltAcyclicAt F U 0) → ∀ (n : ℕ) (U : Fin n → Opens X) (p : ℕ), AltAcyclicAt F U p := by
  intro X F h1 n
  induction n with
  | zero => intro U p; exact alt_acyclic_empty F U p
  | succ m ih =>
    intro U p
    cases p with
    | zero => exact h1 _ U
    | succ r => exact alt_cone_step F U r (ih _ (r+1)) (ih _ r)
end N0
theorem cech_acyclic_of_H1 : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X), (∀ (n : ℕ) (U : Fin n → Opens X), AltAcyclicAt F U 0) → ∀ (n : ℕ) (U : Fin n → Opens X) (p : ℕ), AltAcyclicAt F U p
  := @N0.cech_acyclic_of_H1
#print axioms cech_acyclic_of_H1
