import Mathlib

/-! Čech-induction target, team run R02 (platform v9.2, 4 Haiku workers, medium effort, no hints).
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

namespace N1
theorem cech_base : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : Fin 0 → Opens X) (p : ℕ), AltAcyclicAt F U p := by
  intro X F U p c _
  refine ⟨0, ?_⟩
  funext σ
  exact (σ.1 0).elim0
end N1
theorem cech_base : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : Fin 0 → Opens X) (p : ℕ),
    AltAcyclicAt F U p
  := @N1.cech_base
namespace N3
theorem cech_altD_succ : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ) (U : Fin (n + 1) → Opens X) (q : ℕ) (b : AltCochain F U q) (σ : {σ : Fin (q + 2) → Fin n // StrictMono σ}), altD F U q b ⟨fun k => (σ.1 k).succ, Fin.strictMono_succ.comp σ.2⟩ = altD F (fun i : Fin n => U i.succ) q (fun τ => b ⟨fun k => (τ.1 k).succ, Fin.strictMono_succ.comp τ.2⟩) σ := by
  intro X F n U q b σ
  unfold altD
  rfl
end N3
theorem cech_altD_succ : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ)
    (U : Fin (n + 1) → Opens X) (q : ℕ) (b : AltCochain F U q) (σ : {σ : Fin (q + 2) → Fin n // StrictMono σ}),
    altD F U q b ⟨fun k => (σ.1 k).succ, Fin.strictMono_succ.comp σ.2⟩ =
      altD F (fun i : Fin n => U i.succ) q (fun τ => b ⟨fun k => (τ.1 k).succ, Fin.strictMono_succ.comp τ.2⟩) σ
  := @N3.cech_altD_succ
namespace N4
theorem cech_altD_sub : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ)
    (U : Fin n → Opens X) (p : ℕ) (a b : AltCochain F U p), altD F U p (a - b) = altD F U p a - altD F U p b := by
  intro X F n U p a b
  funext σ
  have hs : ∀ τ, (a - b) τ = a τ - b τ := fun τ => rfl
  have hp : ∀ τ, (altD F U p a - altD F U p b) τ = altD F U p a τ - altD F U p b τ := fun τ => rfl
  rw [hp]
  simp only [altD, hs, map_sub, smul_sub, Finset.sum_sub_distrib]
end N4
theorem cech_altD_sub : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ)
    (U : Fin n → Opens X) (p : ℕ) (a b : AltCochain F U p), altD F U p (a - b) = altD F U p a - altD F U p b
  := @N4.cech_altD_sub
namespace N5
theorem cech_altD_add : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ) (U : Fin n → Opens X) (p : ℕ) (a b : AltCochain F U p), altD F U p (a + b) = altD F U p a + altD F U p b := by
  intro X F n U p a b
  funext σ
  have key : ∀ x, (a + b) x = a x + b x := fun x => rfl
  have key2 : (altD F U p a + altD F U p b) σ = altD F U p a σ + altD F U p b σ := rfl
  rw [key2]
  unfold altD
  simp only [key, smul_add, map_add, Finset.sum_add_distrib]
end N5
theorem cech_altD_add : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ)
    (U : Fin n → Opens X) (p : ℕ) (a b : AltCochain F U p), altD F U p (a + b) = altD F U p a + altD F U p b
  := @N5.cech_altD_add
namespace N9
theorem cech_sum_involution : ∀ (M : Type u) [AddCommGroup M] (m : ℕ) (g : Fin (m + 3) × Fin (m + 2) → M)
    (ι : Fin (m + 3) × Fin (m + 2) → Fin (m + 3) × Fin (m + 2)),
    (∀ x, ι (ι x) = x) → (∀ x, ι x ≠ x) → (∀ x, g (ι x) = -g x) → ∑ x, g x = 0 := by
  intro M _ m g ι h1 h2 h3
  refine Finset.sum_involution (fun x _ => ι x) ?_ ?_ ?_ ?_
  · intro x _
    rw [h3 x, add_neg_cancel]
  · intro x _ _
    exact h2 x
  · intro x _
    exact Finset.mem_univ _
  · intro x _
    exact h1 x
end N9
theorem cech_sum_involution : ∀ (M : Type u) [AddCommGroup M] (m : ℕ) (g : Fin (m + 3) × Fin (m + 2) → M)
    (ι : Fin (m + 3) × Fin (m + 2) → Fin (m + 3) × Fin (m + 2)),
    (∀ x, ι (ι x) = x) → (∀ x, ι x ≠ x) → (∀ x, g (ι x) = -g x) → ∑ x, g x = 0
  := @N9.cech_sum_involution
namespace N10
theorem cech_pair_involution (m : ℕ) : ∃ ι : Fin (m + 3) × Fin (m + 2) → Fin (m + 3) × Fin (m + 2), (∀ x, ι (ι x) = x) ∧ (∀ x, ι x ≠ x) ∧ (∀ x, ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) = -((-1 : ℤ) ^ (((ι x).1 : ℕ) + ((ι x).2 : ℕ)))) ∧ (∀ x : Fin (m + 3) × Fin (m + 2), ∀ j : Fin (m + 1), x.1.succAbove (x.2.succAbove j) = (ι x).1.succAbove ((ι x).2.succAbove j)) := by
  have key : ∀ a b : ℕ, a % 2 ≠ b % 2 → ((-1 : ℤ) ^ a = -((-1 : ℤ) ^ b)) := by
    intro a b hab
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := b)]
    rcases (by omega : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2]
  have hsa : ∀ (n : ℕ) (k : Fin (n + 1)) (i : Fin n),
      (k.succAbove i).val = if i.val < k.val then i.val else i.val + 1 := by
    intro n k i
    unfold Fin.succAbove
    split_ifs with h1 h2 h2 <;> simp [Fin.lt_def, Fin.le_def] at h1 h2 ⊢ <;> omega
  let ι : Fin (m + 3) × Fin (m + 2) → Fin (m + 3) × Fin (m + 2) := fun x =>
    if h : x.2.val < x.1.val then
      (⟨x.2.val, by have := x.2.isLt; omega⟩, ⟨x.1.val - 1, by have := x.1.isLt; omega⟩)
    else
      (⟨x.2.val + 1, by have := x.2.isLt; omega⟩, ⟨x.1.val, by have := x.1.isLt; have := x.2.isLt; omega⟩)
  have hA : ∀ x : Fin (m + 3) × Fin (m + 2), x.2.val < x.1.val →
      (ι x).1.val = x.2.val ∧ (ι x).2.val = x.1.val - 1 := by
    intro x h
    constructor <;> simp [ι, h]
  have hB : ∀ x : Fin (m + 3) × Fin (m + 2), ¬ x.2.val < x.1.val →
      (ι x).1.val = x.2.val + 1 ∧ (ι x).2.val = x.1.val := by
    intro x h
    constructor <;> simp [ι, h]
  refine ⟨ι, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, l⟩
    by_cases h : l.val < k.val
    · obtain ⟨h1, h2⟩ := hA (k, l) h
      dsimp only at h1 h2
      obtain ⟨h3, h4⟩ := hB (ι (k, l)) (by omega)
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;> omega
    · obtain ⟨h1, h2⟩ := hB (k, l) h
      dsimp only at h1 h2
      obtain ⟨h3, h4⟩ := hA (ι (k, l)) (by omega)
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;> omega
  · rintro ⟨k, l⟩ he
    have hk := congrArg (fun y : Fin (m + 3) × Fin (m + 2) => y.1.val) he
    have hl := congrArg (fun y : Fin (m + 3) × Fin (m + 2) => y.2.val) he
    dsimp only at hk hl
    by_cases h : l.val < k.val
    · obtain ⟨h1, h2⟩ := hA (k, l) h
      dsimp only at h1 h2
      omega
    · obtain ⟨h1, h2⟩ := hB (k, l) h
      dsimp only at h1 h2
      omega
  · rintro ⟨k, l⟩
    by_cases h : l.val < k.val
    · obtain ⟨h1, h2⟩ := hA (k, l) h
      dsimp only at h1 h2 ⊢
      rw [h1, h2]
      apply key
      omega
    · obtain ⟨h1, h2⟩ := hB (k, l) h
      dsimp only at h1 h2 ⊢
      rw [h1, h2]
      apply key
      omega
  · rintro ⟨k, l⟩ j
    apply Fin.ext
    by_cases h : l.val < k.val
    · obtain ⟨h1, h2⟩ := hA (k, l) h
      dsimp only at h1 h2 ⊢
      simp only [hsa, h1, h2]
      split_ifs <;> omega
    · obtain ⟨h1, h2⟩ := hB (k, l) h
      dsimp only at h1 h2 ⊢
      simp only [hsa, h1, h2]
      split_ifs <;> omega
end N10
theorem cech_pair_involution : ∀ (m : ℕ), ∃ ι : Fin (m + 3) × Fin (m + 2) → Fin (m + 3) × Fin (m + 2),
    (∀ x, ι (ι x) = x) ∧ (∀ x, ι x ≠ x) ∧
    (∀ x, ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) = -((-1 : ℤ) ^ (((ι x).1 : ℕ) + ((ι x).2 : ℕ)))) ∧
    (∀ x : Fin (m + 3) × Fin (m + 2), ∀ j : Fin (m + 1),
      x.1.succAbove (x.2.succAbove j) = (ι x).1.succAbove ((ι x).2.succAbove j))
  := @N10.cech_pair_involution
namespace N11
theorem cech_face_value : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ) (U : Fin n → Opens X) (m : ℕ) (b : AltCochain F U m) (σ : {σ : Fin (m + 3) → Fin n // StrictMono σ}) (x y : Fin (m + 3) × Fin (m + 2)), (∀ j : Fin (m + 1), x.1.succAbove (x.2.succAbove j) = y.1.succAbove (y.2.succAbove j)) → (F.map (homOfLE (inter_le U σ.1 x.1)).op).hom ((F.map (homOfLE (inter_le U (fun j => σ.1 (x.1.succAbove j)) x.2)).op).hom (b ⟨fun j => σ.1 (x.1.succAbove (x.2.succAbove j)), (σ.2.comp (Fin.strictMono_succAbove x.1)).comp (Fin.strictMono_succAbove x.2)⟩)) = (F.map (homOfLE (inter_le U σ.1 y.1)).op).hom ((F.map (homOfLE (inter_le U (fun j => σ.1 (y.1.succAbove j)) y.2)).op).hom (b ⟨fun j => σ.1 (y.1.succAbove (y.2.succAbove j)), (σ.2.comp (Fin.strictMono_succAbove y.1)).comp (Fin.strictMono_succAbove y.2)⟩)) := by
  intro X F n U m b σ x y h
  have comp : ∀ {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (v : F.obj (op C)),
      (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom v) = (F.map (homOfLE (h1.trans h2)).op).hom v := by
    intro A B C h1 h2 v
    rw [show (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom v) = (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom v from rfl, ← F.map_comp]
    rfl
  have key : ∀ (T1 T2 : Fin (m + 1) → Fin n) (p1 : StrictMono T1) (p2 : StrictMono T2), T1 = T2 →
      ∀ (ψ1 : inter U σ.1 ≤ inter U T1) (ψ2 : inter U σ.1 ≤ inter U T2),
      (F.map (homOfLE ψ1).op).hom (b ⟨T1, p1⟩) = (F.map (homOfLE ψ2).op).hom (b ⟨T2, p2⟩) := by
    intro T1 T2 p1 p2 hT
    subst hT
    intro ψ1 ψ2
    rfl
  have hT : (fun j => σ.1 (x.1.succAbove (x.2.succAbove j))) = (fun j => σ.1 (y.1.succAbove (y.2.succAbove j))) :=
    funext fun j => congrArg σ.1 (h j)
  rw [comp, comp]
  exact key _ _ _ _ hT _ _
end N11
theorem cech_face_value : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ)
    (U : Fin n → Opens X) (m : ℕ) (b : AltCochain F U m) (σ : {σ : Fin (m + 3) → Fin n // StrictMono σ})
    (x y : Fin (m + 3) × Fin (m + 2)), (∀ j : Fin (m + 1), x.1.succAbove (x.2.succAbove j) = y.1.succAbove (y.2.succAbove j)) →
    (F.map (homOfLE (inter_le U σ.1 x.1)).op).hom
      ((F.map (homOfLE (inter_le U (fun j => σ.1 (x.1.succAbove j)) x.2)).op).hom
        (b ⟨fun j => σ.1 (x.1.succAbove (x.2.succAbove j)),
          (σ.2.comp (Fin.strictMono_succAbove x.1)).comp (Fin.strictMono_succAbove x.2)⟩)) =
    (F.map (homOfLE (inter_le U σ.1 y.1)).op).hom
      ((F.map (homOfLE (inter_le U (fun j => σ.1 (y.1.succAbove j)) y.2)).op).hom
        (b ⟨fun j => σ.1 (y.1.succAbove (y.2.succAbove j)),
          (σ.2.comp (Fin.strictMono_succAbove y.1)).comp (Fin.strictMono_succAbove y.2)⟩))
  := @N11.cech_face_value
namespace N6

























theorem cech_altD_altD : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ)
    (U : Fin n → Opens X) (p : ℕ) (b : AltCochain F U p), altD F U (p + 1) (altD F U p b) = 0 := by
  intro X F n U p b
  funext σ
  obtain ⟨ι, hι1, hι2, hι3, hι4⟩ := cech_pair_involution p
  simp only [altD, map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add]
  have H := cech_sum_involution (F.obj (op (inter U σ.1))) p
    (fun x => ((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) •
      (F.map (homOfLE (inter_le U σ.1 x.1)).op).hom
        ((F.map (homOfLE (inter_le U (fun j => σ.1 (x.1.succAbove j)) x.2)).op).hom
          (b ⟨fun j => σ.1 (x.1.succAbove (x.2.succAbove j)),
            (σ.2.comp (Fin.strictMono_succAbove x.1)).comp (Fin.strictMono_succAbove x.2)⟩)))
    ι hι1 hι2 (by
      intro x
      have hs : ((-1 : ℤ) ^ (((ι x).1 : ℕ) + ((ι x).2 : ℕ))) =
          -((-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ))) := by
        rw [hι3 x, neg_neg]
      have hT := cech_face_value F n U p b σ (ι x) x (fun j => (hι4 x j).symm)
      simp only [hs, hT, neg_smul])
  rw [Fintype.sum_prod_type] at H
  exact H
end N6
theorem cech_altD_altD : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ)
    (U : Fin n → Opens X) (p : ℕ) (b : AltCochain F U p), altD F U (p + 1) (altD F U p b) = 0
  := @N6.cech_altD_altD
namespace N7
theorem cech_restr_surj {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ) (U : Fin (n + 1) → Opens X) (q : ℕ) (g : AltCochain F (fun i : Fin n => U i.succ) q) :
    ∃ b : AltCochain F U q, ∀ τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}, b ⟨fun k => (τ.1 k).succ, Fin.strictMono_succ.comp τ.2⟩ = g τ := by
  -- the preimage of a tuple avoiding index 0
  let pr : ∀ σ : {σ : Fin (q + 1) → Fin (n + 1) // StrictMono σ}, (∀ k, σ.1 k ≠ 0) → {τ : Fin (q + 1) → Fin n // StrictMono τ} :=
    fun σ h => ⟨fun k => (σ.1 k).pred (h k), by
      intro a b hab
      have h1 : (σ.1 a).val < (σ.1 b).val := σ.2 hab
      have ha : (σ.1 a).val ≠ 0 := fun e => h a (Fin.ext e)
      show ((σ.1 a).pred (h a)).val < ((σ.1 b).pred (h b)).val
      rw [Fin.val_pred, Fin.val_pred]
      omega⟩
  have hinter : ∀ (σ : {σ : Fin (q + 1) → Fin (n + 1) // StrictMono σ}) (h : ∀ k, σ.1 k ≠ 0),
      inter (fun i : Fin n => U i.succ) (pr σ h).1 = inter U σ.1 := by
    intro σ h
    unfold inter
    apply iInf_congr
    intro k
    show U (Fin.succ ((σ.1 k).pred (h k))) = U (σ.1 k)
    rw [Fin.succ_pred]
  refine ⟨fun σ => if h : ∀ k, σ.1 k ≠ 0 then
      cast (congrArg (fun V : Opens X => (F.obj (op V) : Type u)) (hinter σ h)) (g (pr σ h)) else 0, ?_⟩
  intro τ
  have h : ∀ k, (Fin.succ (τ.1 k)) ≠ 0 := fun k => Fin.succ_ne_zero _
  dsimp only
  rw [dif_pos h]
  rfl
end N7
theorem cech_restr_surj : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ)
    (U : Fin (n + 1) → Opens X) (q : ℕ) (g : AltCochain F (fun i : Fin n => U i.succ) q),
    ∃ b : AltCochain F U q, ∀ τ : {τ : Fin (q + 1) → Fin n // StrictMono τ},
      b ⟨fun k => (τ.1 k).succ, Fin.strictMono_succ.comp τ.2⟩ = g τ
  := @N7.cech_restr_surj
namespace N8
theorem R02y_cons_mono {n k : ℕ} (τ : Fin (k+1) → Fin n) (hτ : StrictMono τ) :
    StrictMono (Fin.cons (0 : Fin (n+1)) (fun j => (τ j).succ) : Fin (k+2) → Fin (n+1)) := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact absurd hij (lt_irrefl _)
  · simp only [Fin.cons_zero, Fin.cons_succ]
    exact Fin.succ_pos _
  · exact absurd hij (Fin.not_lt_zero _)
  · simp only [Fin.cons_succ]
    exact Fin.succ_lt_succ_iff.mpr (hτ (Fin.succ_lt_succ_iff.mp hij))

theorem R02y_avoid_dec {n k : ℕ} (σ : Fin (k+1) → Fin (n+1)) (hσ : StrictMono σ)
    (h0 : ∀ j, σ j ≠ 0) :
    ∃ τ : Fin (k+1) → Fin n, ∃ _hτ : StrictMono τ, σ = fun j => (τ j).succ := by
  refine ⟨fun j => (σ j).pred (h0 j), ?_, ?_⟩
  · intro i j hij
    rw [Fin.pred_lt_pred_iff]
    exact hσ hij
  · funext j
    simp only [Fin.succ_pred]

theorem R02y_cons_dec {n k : ℕ} (σ : Fin (k+2) → Fin (n+1)) (hσ : StrictMono σ)
    (h0 : σ 0 = 0) :
    ∃ τ : Fin (k+1) → Fin n, ∃ _hτ : StrictMono τ, σ = Fin.cons 0 (fun j => (τ j).succ) := by
  have hne : ∀ j : Fin (k+1), σ j.succ ≠ 0 := by
    intro j heq
    have := hσ (Fin.succ_pos j)
    rw [h0, heq] at this
    exact Fin.not_lt_zero _ this
  refine ⟨fun j => (σ j.succ).pred (hne j), ?_, ?_⟩
  · intro i j hij
    rw [Fin.pred_lt_pred_iff]
    exact hσ (Fin.succ_lt_succ_iff.mpr hij)
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, h0]
    · simp only [Fin.cons_succ, Fin.succ_pred]

theorem R02y_cons_inj {n k : ℕ} (τ τ' : Fin (k+1) → Fin n)
    (e : (Fin.cons (0 : Fin (n+1)) (fun j => (τ j).succ) : Fin (k+2) → Fin (n+1)) = Fin.cons 0 (fun j => (τ' j).succ)) :
    τ = τ' := by
  funext j
  have := congrFun e j.succ
  simp only [Fin.cons_succ] at this
  exact Fin.succ_injective _ this

theorem R02y_R_trans {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x) = (F.map (homOfLE (hAB.trans hBC)).op).hom x :=
  congrArg (fun φ => φ.hom x) (F.map_comp (homOfLE hBC).op (homOfLE hAB).op).symm

theorem R02y_le_V_U {X : TopCat.{u}} {n k : ℕ} (U : Fin (n+1) → Opens X) (τ : Fin (k+1) → Fin n) :
    inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤ inter U (Fin.cons (0 : Fin (n+1)) (fun j => (τ j).succ) : Fin (k+2) → Fin (n+1)) := by
  unfold inter
  refine le_iInf fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact (iInf_le _ 0).trans inf_le_left
  · simp only [Fin.cons_succ]
    exact (iInf_le _ j).trans inf_le_right

theorem R02y_le_U_V {X : TopCat.{u}} {n k : ℕ} (U : Fin (n+1) → Opens X) (τ : Fin (k+1) → Fin n) :
    inter U (Fin.cons (0 : Fin (n+1)) (fun j => (τ j).succ) : Fin (k+2) → Fin (n+1)) ≤ inter (fun i : Fin n => U 0 ⊓ U i.succ) τ := by
  unfold inter
  refine le_iInf fun j => le_inf ?_ ?_
  · exact (iInf_le _ 0).trans (le_of_eq (by simp))
  · exact (iInf_le _ j.succ).trans (le_of_eq (by simp))
theorem R02y_eq_term {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n q : ℕ} (U : Fin (n+1) → Opens X) (c : AltCochain F U q) (f f' : Fin (q+1) → Fin (n+1)) (hf : StrictMono f) (hf' : StrictMono f') (e : f = f') {T : Opens X} (hT : T ≤ inter U f) (hT' : T ≤ inter U f') :
    (F.map (homOfLE hT).op).hom (c ⟨f, hf⟩) = (F.map (homOfLE hT').op).hom (c ⟨f', hf'⟩) := by
  subst e
  rfl

theorem R02y_fun_eq {n p : ℕ} (ρ : Fin (p+1) → Fin n) (j : Fin (p+1)) :
    (Fin.cons (0 : Fin (n+1)) (fun i => (ρ i).succ) : Fin (p+2) → Fin (n+1)) ∘ (Fin.succ j).succAbove
      = (Fin.cons (0 : Fin (n+1)) (fun i : Fin p => (ρ (j.succAbove i)).succ) : Fin (p+1) → Fin (n+1)) := by
  funext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]
theorem R02y_le_U_V' {X : TopCat.{u}} {n k : ℕ} (U : Fin (n+1) → Opens X) (σ : Fin (k+2) → Fin (n+1)) (τ : Fin (k+1) → Fin n)
    (e : σ = (Fin.cons (0 : Fin (n+1)) (fun j => (τ j).succ) : Fin (k+2) → Fin (n+1))) :
    inter U σ ≤ inter (fun i : Fin n => U 0 ⊓ U i.succ) τ := by
  subst e
  exact R02y_le_U_V U τ

theorem R02y_R_id {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A : Opens X} (h : A ≤ A) (x : F.obj (op A)) :
    (F.map (homOfLE h).op).hom x = x :=
  congrArg (fun φ => φ.hom x) (F.map_id (op A))
theorem cech_lift_prefix : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ) (U : Fin (n + 1) → Opens X) (m : ℕ), AltAcyclicAt F (fun i : Fin n => U 0 ⊓ U i.succ) m → ∀ c : AltCochain F U (m + 2), altD F U (m + 2) c = 0 → (∀ τ : {τ : Fin (m + 2 + 1) → Fin n // StrictMono τ}, c ⟨fun k => (τ.1 k).succ, Fin.strictMono_succ.comp τ.2⟩ = 0) → ∃ b : AltCochain F U (m + 1), altD F U (m + 1) b = c := by
  intro X F n U m hV c hc hz
  let g : AltCochain F (fun i : Fin n => U 0 ⊓ U i.succ) (m + 1) := fun τ =>
    (F.map (homOfLE (R02y_le_V_U (X := X) U τ.1)).op).hom (c ⟨Fin.cons (0 : Fin (n+1)) (fun j => (τ.1 j).succ), R02y_cons_mono τ.1 τ.2⟩)
  have hg : altD F (fun i : Fin n => U 0 ⊓ U i.succ) (m + 1) g = 0 := by
    funext ρ
    have hσ : StrictMono (Fin.cons (0 : Fin (n+1)) (fun j => (ρ.1 j).succ) : Fin (m+2+2) → Fin (n+1)) :=
      R02y_cons_mono ρ.1 ρ.2
    have hC : altD F U (m+2) c ⟨_, hσ⟩ = 0 := by
      rw [hc]
      rfl
    have hz' : ∀ (f : Fin (m+2+1) → Fin (n+1)) (hf : StrictMono f), (∀ j, f j = (ρ.1 j).succ) →
        ∀ {T : Opens X} (hT : T ≤ inter U f), (F.map (homOfLE hT).op).hom (c ⟨f, hf⟩) = 0 := by
      intro f hf e T hT
      have hfe : f = fun j => (ρ.1 j).succ := funext e
      subst hfe
      rw [hz ρ, map_zero]
    have key : altD F (fun i : Fin n => U 0 ⊓ U i.succ) (m + 1) g ρ
        = -((F.map (homOfLE (R02y_le_V_U (X := X) U ρ.1)).op).hom (altD F U (m+2) c ⟨_, hσ⟩)) := by
      simp only [altD, map_sum, map_zsmul]
      conv_rhs => rw [Fin.sum_univ_succ]
      have e0 : ∀ j : Fin (m+2+1), ((Fin.cons (0 : Fin (n+1)) (fun j => (ρ.1 j).succ) : Fin (m+2+2) → Fin (n+1)) ∘ (0 : Fin (m+2+2)).succAbove) j = (ρ.1 j).succ := by
        intro j
        simp
      rw [hz' _ _ e0]
      simp only [map_zero, smul_zero, zero_add]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [R02y_R_trans]
      simp only [g]
      simp only [R02y_R_trans]
      rw [R02y_eq_term F U c _ _ _ (R02y_cons_mono (ρ.1 ∘ j.succAbove) (ρ.2.comp (Fin.strictMono_succAbove j))) (R02y_fun_eq ρ.1 j) _ ((inter_le (fun i : Fin n => U 0 ⊓ U i.succ) ρ.1 j).trans (R02y_le_V_U (X := X) U (ρ.1 ∘ j.succAbove)))]
      simp only [Fin.val_succ, pow_succ, mul_smul, neg_smul, one_smul, smul_neg, neg_neg]
    rw [key, hC, map_zero, neg_zero]
    rfl
  obtain ⟨h, hh⟩ := hV g hg
  have htransport : ∀ (σv : Fin (m+2) → Fin (n+1)) (τ τ' : Fin (m+1) → Fin n) (hτ : StrictMono τ) (hτ' : StrictMono τ')
      (e : σv = (Fin.cons (0 : Fin (n+1)) (fun j => (τ j).succ) : Fin (m+2) → Fin (n+1)))
      (e' : σv = (Fin.cons (0 : Fin (n+1)) (fun j => (τ' j).succ) : Fin (m+2) → Fin (n+1))),
      (F.map (homOfLE (R02y_le_U_V' U σv τ e)).op).hom (h ⟨τ, hτ⟩) = (F.map (homOfLE (R02y_le_U_V' U σv τ' e')).op).hom (h ⟨τ', hτ'⟩) := by
    intro σv τ τ' hτ hτ' e e'
    have := R02y_cons_inj τ τ' (e.symm.trans e')
    subst this
    rfl
  let b : AltCochain F U (m + 1) := fun σ =>
    if hex : ∃ τ : Fin (m+1) → Fin n, ∃ _ : StrictMono τ, σ.1 = (Fin.cons (0 : Fin (n+1)) (fun j => (τ j).succ) : Fin (m+2) → Fin (n+1)) then
      -((F.map (homOfLE (R02y_le_U_V' U σ.1 (Classical.choose hex) (Classical.choose_spec (Classical.choose_spec hex)))).op).hom (h ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex)⟩))
    else 0
  have hbval : ∀ (σv : Fin (m+2) → Fin (n+1)) (hσv : StrictMono σv) (τ : Fin (m+1) → Fin n) (hτ : StrictMono τ)
      (e : σv = (Fin.cons (0 : Fin (n+1)) (fun j => (τ j).succ) : Fin (m+2) → Fin (n+1))),
      b ⟨σv, hσv⟩ = -((F.map (homOfLE (R02y_le_U_V' U σv τ e)).op).hom (h ⟨τ, hτ⟩)) := by
    intro σv hσv τ hτ e
    have hex : ∃ τ' : Fin (m+1) → Fin n, ∃ _ : StrictMono τ', σv = (Fin.cons (0 : Fin (n+1)) (fun j => (τ' j).succ) : Fin (m+2) → Fin (n+1)) :=
      ⟨τ, hτ, e⟩
    show (if hex' : ∃ τ' : Fin (m+1) → Fin n, ∃ _ : StrictMono τ', σv = (Fin.cons (0 : Fin (n+1)) (fun j => (τ' j).succ) : Fin (m+2) → Fin (n+1)) then
      -((F.map (homOfLE (R02y_le_U_V' U σv (Classical.choose hex') (Classical.choose_spec (Classical.choose_spec hex')))).op).hom (h ⟨Classical.choose hex', Classical.choose (Classical.choose_spec hex')⟩))
      else 0) = _
    rw [dif_pos hex]
    congr 1
    exact htransport σv _ τ _ hτ (Classical.choose_spec (Classical.choose_spec hex)) e
  have hb0 : ∀ (v : Fin (m+2) → Fin (n+1)) (hv : StrictMono v), (∀ j, v j ≠ 0) → b ⟨v, hv⟩ = 0 := by
    intro v hv hv0
    show (if hex' : ∃ τ' : Fin (m+1) → Fin n, ∃ _ : StrictMono τ', v = (Fin.cons (0 : Fin (n+1)) (fun j => (τ' j).succ) : Fin (m+2) → Fin (n+1)) then
      -((F.map (homOfLE (R02y_le_U_V' U v (Classical.choose hex') (Classical.choose_spec (Classical.choose_spec hex')))).op).hom (h ⟨Classical.choose hex', Classical.choose (Classical.choose_spec hex')⟩))
      else 0) = 0
    rw [dif_neg]
    rintro ⟨τ', hτ', e⟩
    exact hv0 0 (by rw [e]; simp)
  refine ⟨b, ?_⟩
  funext σ
  rcases σ with ⟨σv, hσv⟩
  by_cases hs : ∃ τ : Fin (m+2) → Fin n, ∃ _ : StrictMono τ, σv = (Fin.cons (0 : Fin (n+1)) (fun j => (τ j).succ) : Fin (m+2+1) → Fin (n+1))
  · obtain ⟨τ, hτ, rfl⟩ := hs
    have hcτ : c ⟨Fin.cons (0 : Fin (n+1)) (fun j => (τ j).succ), hσv⟩ = (F.map (homOfLE (R02y_le_U_V (X := X) U τ)).op).hom (g ⟨τ, hτ⟩) := by
      show _ = (F.map (homOfLE (R02y_le_U_V (X := X) U τ)).op).hom ((F.map (homOfLE (R02y_le_V_U (X := X) U τ)).op).hom (c ⟨Fin.cons (0 : Fin (n+1)) (fun j => (τ j).succ), R02y_cons_mono τ hτ⟩))
      rw [R02y_R_trans]
      exact (R02y_R_id F _ _).symm
    have hτh : altD F (fun i : Fin n => U 0 ⊓ U i.succ) m h ⟨τ, hτ⟩ = g ⟨τ, hτ⟩ := by
      rw [hh]
    rw [hcτ, ← hτh]
    simp only [altD, map_sum, map_zsmul]
    conv_lhs => rw [Fin.sum_univ_succ]
    have hz0 : ∀ j : Fin (m+2), ((Fin.cons (0 : Fin (n+1)) (fun j => (τ j).succ) : Fin (m+2+1) → Fin (n+1)) ∘ (0 : Fin (m+2+1)).succAbove) j ≠ 0 := by
      intro j
      simp
    rw [hb0 _ _ hz0]
    simp only [map_zero, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbval _ _ _ (hτ.comp (Fin.strictMono_succAbove j)) (R02y_fun_eq τ j)]
    simp only [R02y_R_trans, map_neg]
    simp only [Fin.val_succ, pow_succ, mul_smul, neg_smul, one_smul, smul_neg, neg_neg]
  · have h0 : σv 0 ≠ 0 := by
      intro h0'
      obtain ⟨τ, hτ, e⟩ := R02y_cons_dec σv hσv h0'
      exact hs ⟨τ, hτ, e⟩
    have hall : ∀ j, σv j ≠ 0 := by
      intro j hj
      apply h0
      have := hσv.monotone (Fin.zero_le j)
      rw [hj] at this
      exact le_antisymm this (Fin.zero_le _)
    obtain ⟨τ, hτ, e⟩ := R02y_avoid_dec σv hσv hall
    have hc0 : c ⟨σv, hσv⟩ = 0 := by
      subst e
      exact hz ⟨τ, hτ⟩
    rw [hc0]
    simp only [altD]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hb0]
    · simp
    · intro j
      exact hall _
end N8
theorem cech_lift_prefix : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ)
    (U : Fin (n + 1) → Opens X) (m : ℕ), AltAcyclicAt F (fun i : Fin n => U 0 ⊓ U i.succ) m →
    ∀ c : AltCochain F U (m + 2), altD F U (m + 2) c = 0 →
    (∀ τ : {τ : Fin (m + 2 + 1) → Fin n // StrictMono τ},
      c ⟨fun k => (τ.1 k).succ, Fin.strictMono_succ.comp τ.2⟩ = 0) →
    ∃ b : AltCochain F U (m + 1), altD F U (m + 1) b = c
  := @N8.cech_lift_prefix
namespace N2
































theorem cech_step : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ)
    (U : Fin (n + 1) → Opens X) (m : ℕ), AltAcyclicAt F (fun i : Fin n => U 0 ⊓ U i.succ) m →
    AltAcyclicAt F (fun i : Fin n => U i.succ) (m + 1) → AltAcyclicAt F U (m + 1) := by
  intro X F n U m h1 h2 c hc
  have hrc : altD F (fun i : Fin n => U i.succ) (m + 1 + 1)
      (fun τ : {τ : Fin (m + 1 + 1 + 1) → Fin n // StrictMono τ} =>
        c ⟨fun k => (τ.1 k).succ, Fin.strictMono_succ.comp τ.2⟩) = 0 := by
    funext σ
    rw [← cech_altD_succ F n U (m + 1 + 1) c σ, hc]
    rfl
  obtain ⟨b'', hb''⟩ := h2 _ hrc
  obtain ⟨bt, hbt⟩ := cech_restr_surj F n U (m + 1) b''
  have hc' : altD F U (m + 1 + 1) (c - altD F U (m + 1) bt) = 0 := by
    rw [cech_altD_sub, hc, cech_altD_altD, sub_self]
  have hv : ∀ τ : {τ : Fin (m + 2 + 1) → Fin n // StrictMono τ},
      (c - altD F U (m + 1) bt) ⟨fun k => (τ.1 k).succ, Fin.strictMono_succ.comp τ.2⟩ = 0 := by
    intro τ
    have e1 : (fun τ : {τ : Fin (m + 1 + 1) → Fin n // StrictMono τ} =>
        bt ⟨fun k => (τ.1 k).succ, Fin.strictMono_succ.comp τ.2⟩) = b'' := funext hbt
    show c _ - altD F U (m + 1) bt _ = 0
    rw [cech_altD_succ F n U (m + 1) bt τ, e1, hb'']
    exact sub_self _
  obtain ⟨bS, hbS⟩ := cech_lift_prefix F n U m h1 (c - altD F U (m + 1) bt) hc' hv
  refine ⟨bt + bS, ?_⟩
  rw [cech_altD_add, hbS]
  abel
end N2
theorem cech_step : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (n : ℕ) (U : Fin (n + 1) → Opens X)
    (m : ℕ), AltAcyclicAt F (fun i : Fin n => U 0 ⊓ U i.succ) m →
    AltAcyclicAt F (fun i : Fin n => U i.succ) (m + 1) →
    AltAcyclicAt F U (m + 1)
  := @N2.cech_step
namespace N0










theorem cech_acyclic_of_H1 : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X),
    (∀ (n : ℕ) (U : Fin n → Opens X), AltAcyclicAt F U 0) →
    ∀ (n : ℕ) (U : Fin n → Opens X) (p : ℕ), AltAcyclicAt F U p := by
  intro X F h
  have key : ∀ (n : ℕ) (U : Fin n → Opens X) (p : ℕ), AltAcyclicAt F U p := by
    intro n
    induction n with
    | zero => intro U p; exact cech_base F U p
    | succ n ih =>
      intro U p
      cases p with
      | zero => exact h (n + 1) U
      | succ m => exact cech_step F n U m (ih _ m) (ih _ (m + 1))
  intro n U p
  exact key n U p
end N0
theorem cech_acyclic_of_H1 : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X), (∀ (n : ℕ) (U : Fin n → Opens X), AltAcyclicAt F U 0) → ∀ (n : ℕ) (U : Fin n → Opens X) (p : ℕ), AltAcyclicAt F U p
  := @N0.cech_acyclic_of_H1
#print axioms cech_acyclic_of_H1
