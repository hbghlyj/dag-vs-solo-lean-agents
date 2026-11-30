import Mathlib

/-! Čech-induction target (Ȟ¹ = 0 for every finite family ⇒ all higher alternating Čech cohomology vanishes): the pinned statement.
    Checked on AXLE (Lean 4.36.0 with Mathlib). -/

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

theorem cech_acyclic_of_H1 : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X), (∀ (n : ℕ) (U : Fin n → Opens X), AltAcyclicAt F U 0) → ∀ (n : ℕ) (U : Fin n → Opens X) (p : ℕ), AltAcyclicAt F U p := by
  sorry
