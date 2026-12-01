import Mathlib

/-! H¹-characterization target (2026 web pilot): for a sheaf I of abelian groups, H¹(W, I|_W) = 0 for every open W if and only if
    every short exact sequence 0 → I|_W → F → G → 0 on W is onto on sections over W. Checked on AXLE (Lean 4.36.0 with Mathlib). -/
open CategoryTheory Limits TopologicalSpace Opposite

universe u v w x

namespace H1Char

variable {X : TopCat.{u}}

/-- `restr W F`: the restriction of the sheaf `F` to the open subspace `W`; its sections over `V ⊆ W` are `F(V)`. -/
def restr (W : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat X).obj W) :=
  ⟨W.isOpenEmbedding.functor.op ⋙ F.1, TopCat.Presheaf.isSheaf_of_isOpenEmbedding _ F.2⟩

end H1Char

open H1Char

theorem H1_iff_surjective : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ W : Opens M, Subsingleton (Sheaf.H (restr W I) 1)) ↔ (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) := by
  sorry
