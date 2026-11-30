import Mathlib

/-! Third target (contractible space, homotopy-invariant pullbacks given): the pinned statement.
    Checked on AXLE (Lean 4.36.0 with Mathlib). -/

open CategoryTheory Limits TopologicalSpace Opposite

universe u v w x

namespace Contr

/-! ## Definitions (part of the pinned statement) -/

/-- The constant sheaf on `X` with value the abelian group `A` (Mathlib's `constantSheaf`). -/
noncomputable abbrev constSh (X : TopCat.{u}) (A : AddCommGrpCat.{u}) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj A

end Contr

open Contr

theorem contractible_cohomology_of_homotopy_invariance : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}) (pb : ∀ (n : ℕ) {Y Z : TopCat.{u}}, (Y ⟶ Z) → (Sheaf.H (constSh Z A) n →+ Sheaf.H (constSh Y A) n)), (∀ (n : ℕ) (Y : TopCat.{u}), pb n (𝟙 Y) = AddMonoidHom.id _) → (∀ (n : ℕ) {Y Z W : TopCat.{u}} (f : Y ⟶ Z) (g : Z ⟶ W), pb n (f ≫ g) = (pb n f).comp (pb n g)) → (∀ (n : ℕ) {Y Z : TopCat.{u}} (f g : Y ⟶ Z), ContinuousMap.Homotopic f.hom g.hom → pb n f = pb n g) → ∀ (X : TopCat.{u}) [ContractibleSpace X], Nonempty (Sheaf.H (constSh X A) 0 ≃+ A) ∧ ∀ q : ℕ, 1 ≤ q → Subsingleton (Sheaf.H (constSh X A) q) := by
  sorry
