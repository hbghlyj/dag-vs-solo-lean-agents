import Mathlib

/-! Flasque target (flasque sheaves on a compact space are acyclic): the pinned statement.
    Checked on AXLE (Lean 4.36.0 with Mathlib). -/

open CategoryTheory Limits TopologicalSpace Opposite

universe u v w x

theorem flasque_acyclic : ∀ (M : TopCat.{u}) [CompactSpace M] [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} M)] (F : TopCat.Sheaf AddCommGrpCat.{u} M) [F.IsFlasque], ∀ q : ℕ, 1 ≤ q → Subsingleton (Sheaf.H F q) := by
  sorry
