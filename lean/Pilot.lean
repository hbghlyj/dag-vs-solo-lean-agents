import Mathlib

/-! Pilot statements: the three core lemmas, proofs left as `sorry`.
    Checked on AXLE (Lean 4.36.0 with Mathlib); AXLE adds only the `import Mathlib` line above. -/

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace Pilot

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

/-! ## Goal (a): a family containing the whole space has a Čech complex exact in positive degrees -/

theorem cech_exact_of_mem_top {X : TopCat.{u}} {ι : Type*} (F : TopCat.Presheaf AddCommGrpCat X)
    (U : ι → Opens X) (ω : ι) (hω : U ω = ⊤) (p : ℕ) (c : CechCochain F U (p + 1))
    (hc : cechD F U (p + 1) c = 0) : ∃ b : CechCochain F U p, cechD F U p b = c := by
  sorry

/-! ## Goal (b): if Hⁿ(coker f) = 0 and Hⁿ⁺¹(ker f) = 0, then f induces a surjection on Hⁿ
(here Hⁿ(-) = Extⁿ(Z, -); sheaf cohomology `Sheaf.H` is the case Z = the constant sheaf ℤ) -/

theorem ext_comp_surjective {C : Type*} [Category C] [Abelian C] [HasExt C]
    {A B : C} (f : A ⟶ B) (Z : C) (n : ℕ)
    (hQ : Subsingleton (Abelian.Ext Z (cokernel f) n))
    (hK : Subsingleton (Abelian.Ext Z (kernel f) (n + 1))) :
    Function.Surjective (fun x : Abelian.Ext Z A n => x.comp (Abelian.Ext.mk₀ f) (add_zero n)) := by
  sorry

/-! ## Goal (c): the cokernel of `η : F → j_*(F|_U)` has zero stalks on `U` and on the interior of `X ∖ U`,
so it is supported on `∂U` -/

theorem cokernel_unit_stalk_isZero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hx : x ∈ U ∨ x ∈ interior ((U : Set X)ᶜ)) :
    IsZero ((cokernel (unitRestrictPush F.1 U)).stalk x) := by
  sorry

end Pilot
