import Mathlib

/-! No-outline target, team run T13 (framing stage, v7.4, xhigh, true record + encouragement): assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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
set_option maxHeartbeats 2000000 in
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p),
    cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0 := by
  intro X ι F 𝔘 p b
  funext σ
  have hR : ∀ (A B C : Opens X) (h₁ : A ≤ B) (h₂ : B ≤ C) (x : F.obj (op C)),
      (F.map (homOfLE h₁).op).hom ((F.map (homOfLE h₂).op).hom x) = (F.map (homOfLE (h₁.trans h₂)).op).hom x := by
    intro A B C h₁ h₂ x
    have e : F.map (homOfLE (h₁.trans h₂)).op = F.map (homOfLE h₂).op ≫ F.map (homOfLE h₁).op := by
      rw [← F.map_comp, ← op_comp, homOfLE_comp]
    rw [e]
    rfl
  have transp : ∀ (τ τ' : Fin (p + 1) → ι) (e : τ = τ') (A : Opens X) (h : A ≤ cechInter 𝔘 τ) (h' : A ≤ cechInter 𝔘 τ'),
      (F.map (homOfLE h).op).hom (b τ) = (F.map (homOfLE h').op).hom (b τ') := by
    intro τ τ' e A h h'
    subst e
    rfl
  have hjk : ∀ (j : Fin (p + 3)) (k : Fin (p + 2)), cechInter 𝔘 σ ≤ cechInter 𝔘 ((σ ∘ j.succAbove) ∘ k.succAbove) :=
    fun j k => (cechInter_le 𝔘 σ j).trans (cechInter_le 𝔘 (σ ∘ j.succAbove) k)
  have hexp : cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) σ = ∑ j : Fin (p + 3), ∑ k : Fin (p + 2),
      ((-1 : ℤ) ^ ((j : ℕ) + (k : ℕ))) • (F.map (homOfLE (hjk j k)).op).hom (b ((σ ∘ j.succAbove) ∘ k.succAbove)) := by
    simp only [cechD, map_sum, map_zsmul, Finset.smul_sum, smul_smul, hR, ← pow_add]
  have hprod : ∀ (T : Fin (p + 3) → Fin (p + 2) → F.obj (op (cechInter 𝔘 σ))),
      ∑ j, ∑ k, T j k = ∑ x : Fin (p + 3) × Fin (p + 2), T x.1 x.2 :=
    fun T => (Fintype.sum_prod_type' T).symm
  -- the involution (j,k) ↦ (k, j-1) if k < j, and (k+1, j) otherwise
  let g : Fin (p + 3) × Fin (p + 2) → Fin (p + 3) × Fin (p + 2) := fun x =>
    if h : (x.2 : ℕ) < (x.1 : ℕ) then (Fin.castSucc x.2, ⟨(x.1 : ℕ) - 1, by have := x.1.isLt; omega⟩)
    else (⟨(x.2 : ℕ) + 1, by have := x.2.isLt; omega⟩, ⟨(x.1 : ℕ), by have := x.2.isLt; omega⟩)
  have hcomp : ∀ (j : Fin (p + 3)) (k : Fin (p + 2)) (j' : Fin (p + 3)) (k' : Fin (p + 2)),
      (((j' : ℕ) = k ∧ (k' : ℕ) + 1 = j ∧ (k : ℕ) < j) ∨ ((j' : ℕ) = k + 1 ∧ (k' : ℕ) = j ∧ (j : ℕ) ≤ k)) →
      ∀ i : Fin (p + 1), j.succAbove (k.succAbove i) = j'.succAbove (k'.succAbove i) := by
    intro j k j' k' h i
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.coe_castSucc, Fin.val_succ]
    split_ifs <;> simp_all <;> omega
  have hT : ∀ (j : Fin (p + 3)) (k : Fin (p + 2)) (j' : Fin (p + 3)) (k' : Fin (p + 2)),
      (((j' : ℕ) = k ∧ (k' : ℕ) + 1 = j ∧ (k : ℕ) < j) ∨ ((j' : ℕ) = k + 1 ∧ (k' : ℕ) = j ∧ (j : ℕ) ≤ k)) →
      (F.map (homOfLE (hjk j k)).op).hom (b ((σ ∘ j.succAbove) ∘ k.succAbove)) =
        (F.map (homOfLE (hjk j' k')).op).hom (b ((σ ∘ j'.succAbove) ∘ k'.succAbove)) := by
    intro j k j' k' h
    exact transp _ _ (funext fun i => congrArg σ (hcomp j k j' k' h i)) _ _ _
  have hpm : ∀ n m : ℕ, (m = n + 1 ∨ n = m + 1) → (-1 : ℤ) ^ n + (-1 : ℤ) ^ m = 0 := by
    rintro n m (rfl | rfl) <;> rw [pow_succ] <;> ring
  rw [hexp, hprod]
  refine Finset.sum_involution (fun x _ => g x) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨j, k⟩ _
    dsimp only
    have hd : (((g (j, k)).1 : ℕ) = k ∧ ((g (j, k)).2 : ℕ) + 1 = j ∧ (k : ℕ) < j) ∨
        (((g (j, k)).1 : ℕ) = k + 1 ∧ ((g (j, k)).2 : ℕ) = j ∧ (j : ℕ) ≤ k) := by
      simp only [g]
      split_ifs with h <;> dsimp only <;> simp <;> omega
    rw [← hT j k _ _ hd, ← add_smul, hpm _ _ (by omega), zero_smul]
  · rintro ⟨j, k⟩ _ _ heq
    simp only [g] at heq
    split_ifs at heq with h <;> simp [Prod.ext_iff, Fin.ext_iff] at heq <;> omega
  · rintro ⟨j, k⟩ _
    simp only [g]
    split_ifs <;> simp only [Prod.mk.injEq] <;> simp only [Fin.ext_iff] at * <;> simp_all <;> omega
end N1
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p),
  cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0
  := @N1.cechD_cechD
namespace N2
set_option maxHeartbeats 4000000 in
theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ)
    (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  intro X ι F 𝔘 ω n c hc
  have hR : ∀ (A B C : Opens X) (h₁ : A ≤ B) (h₂ : B ≤ C) (x : F.1.obj (op C)),
      (F.1.map (homOfLE h₁).op).hom ((F.1.map (homOfLE h₂).op).hom x) =
        (F.1.map (homOfLE (h₁.trans h₂)).op).hom x := by
    intro A B C h₁ h₂ x
    have e : F.1.map (homOfLE (h₁.trans h₂)).op = F.1.map (homOfLE h₂).op ≫ F.1.map (homOfLE h₁).op := by
      rw [← F.1.map_comp, ← op_comp, homOfLE_comp]
    rw [e]
    rfl
  have hid_restr : ∀ (A B : Opens X) (h1 : A ≤ B) (h2 : B ≤ A) (z : F.1.obj (op B)),
      (F.1.map (homOfLE h2).op).hom ((F.1.map (homOfLE h1).op).hom z) = z := by
    intro A B h1 h2 z
    rw [hR, show homOfLE (h2.trans h1) = 𝟙 B from rfl, op_id, F.1.map_id]
    rfl
  have hcons_eq : ∀ (q : ℕ) (τ : Fin (q + 1) → ι),
      cechInter 𝔘 (Fin.cons ω τ) = 𝔘 ω ⊓ cechInter 𝔘 τ := by
    intro q τ
    unfold cechInter
    apply le_antisymm
    · exact le_inf (by simpa using iInf_le (fun k : Fin (q + 2) => 𝔘 ((Fin.cons ω τ : Fin (q + 2) → ι) k)) 0)
        (le_iInf fun i => by simpa using iInf_le (fun k : Fin (q + 2) => 𝔘 ((Fin.cons ω τ : Fin (q + 2) → ι) k)) i.succ)
    · refine le_iInf fun k => ?_
      cases k using Fin.cases with
      | zero => simpa using inf_le_left
      | succ i => simpa using inf_le_right.trans (iInf_le (fun k : Fin (q + 1) => 𝔘 (τ k)) i)
  have hle2 : ∀ (q : ℕ) (τ : Fin (q + 1) → ι),
      cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) ⊓ 𝔘 ω := by
    intro q τ
    rw [hcons_eq q τ]
    exact le_inf (le_inf inf_le_right inf_le_left) inf_le_right
  let H : (q : ℕ) → CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (q + 1) → CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 q :=
    fun q x τ => (F.1.map (homOfLE (hle2 q τ)).op).hom (x (Fin.cons ω τ))
  have hGmap : ∀ (V W : Opens X) (h : V ≤ W),
      (pushRestrict F (𝔘 ω)).1.map (homOfLE h).op = F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) h)).op :=
    fun _ _ _ => rfl
  have hid0 : ∀ (A : Opens X) (p : A ≤ A) (z : F.1.obj (op A)), (F.1.map (homOfLE p).op).hom z = z := by
    intro A p z
    rw [show homOfLE p = 𝟙 A from rfl, op_id, F.1.map_id]
    rfl
  have htr : ∀ (x : ∀ τ : Fin (n + 2) → ι, (pushRestrict F (𝔘 ω)).1.obj (op (cechInter 𝔘 τ))) (τ τ' : Fin (n + 2) → ι), τ = τ' →
      ∀ (A : Opens X) (p : A ≤ cechInter 𝔘 τ ⊓ 𝔘 ω) (p' : A ≤ cechInter 𝔘 τ' ⊓ 𝔘 ω),
      (F.1.map (homOfLE p).op).hom (x τ) = (F.1.map (homOfLE p').op).hom (x τ') := by
    intro x τ τ' e A p p'
    subst e
    rfl
  have hpair : ∀ (V : Opens X) (t : F.1.obj (op V)) (k : ℕ), ((-1 : ℤ) ^ k) • t + ((-1 : ℤ) ^ (k + 1)) • t = 0 := by
    intro V t k
    rw [← add_smul, show (-1 : ℤ) ^ k + (-1 : ℤ) ^ (k + 1) = 0 by ring, zero_smul]
  have hfin : ∀ (V : Opens X) (a : F.1.obj (op V)) (m : ℕ) (f g : Fin m → F.1.obj (op V)),
      (∀ k, f k + g k = 0) → a + (∑ k, f k + ∑ k, g k) = a := by
    intro V a m f g h
    rw [← Finset.sum_add_distrib, Finset.sum_eq_zero (fun k _ => h k), add_zero]
  have hid : ∀ (x : ∀ τ : Fin (n + 2) → ι, (pushRestrict F (𝔘 ω)).1.obj (op (cechInter 𝔘 τ))) (σ : Fin (n + 2) → ι),
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (H n x) σ + H (n + 1) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) x) σ = x σ := by
    intro x σ
    have ea : ∀ k : Fin (n + 2), (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ k).succAbove =
        Fin.cons ω (σ ∘ k.succAbove) := by
      intro k
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [Fin.succAbove]
      · simp [Fin.succAbove]
        split_ifs <;> simp_all [Fin.lt_def, Fin.ext_iff]
    have e0 : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
      funext i
      simp [Fin.succAbove_zero]
    have step1 : cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (H n x) σ =
        ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
          (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
            ((F.1.map (homOfLE (hle2 n (σ ∘ k.succAbove))).op).hom (x (Fin.cons ω (σ ∘ k.succAbove)))) := rfl
    have step2 : H (n + 1) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) x) σ =
        (F.1.map (homOfLE (hle2 (n + 1) σ)).op).hom
          (∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) •
            (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j))).op).hom
              (x ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ j.succAbove))) := rfl
    have step3 : (F.1.map (homOfLE (hle2 (n + 1) σ)).op).hom
          (∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) •
            (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j))).op).hom
              (x ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ j.succAbove)))
        = (@id (F.1.obj (op (cechInter 𝔘 σ ⊓ 𝔘 ω))) (x σ)) + ∑ k : Fin (n + 2), ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
          (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
            ((F.1.map (homOfLE (hle2 n (σ ∘ k.succAbove))).op).hom (x (Fin.cons ω (σ ∘ k.succAbove)))) := by
      rw [map_sum]
      conv_lhs => rw [Fin.sum_univ_succ]
      congr 1
      · rw [map_zsmul, Fin.val_zero, pow_zero, one_smul]
        refine (hR _ _ _ _ _ _).trans ?_
        exact (htr x _ _ e0 _ _ le_rfl).trans (hid0 _ _ _)
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_zsmul, Fin.val_succ]
        congr 1
        refine (hR _ _ _ _ _ _).trans (Eq.trans ?_ (hR _ _ _ _ _ _).symm)
        exact htr x _ _ (ea k) _ _ _
    rw [step1, step2, step3]
    refine (add_left_comm _ _ _).trans ?_
    exact hfin _ _ _ _ _ (fun k => hpair _ _ _)
  have hcm : ∀ (A B : TopCat.Presheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (q : ℕ) (d : CechCochain A 𝔘 q),
      cechD B 𝔘 q (cechMap f 𝔘 q d) = cechMap f 𝔘 (q + 1) (cechD A 𝔘 q d) := by
    intro A B f q d
    funext σ
    simp only [cechD, cechMap, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact (congrArg (fun φ => φ.hom (d (σ ∘ k.succAbove))) (f.naturality (homOfLE (cechInter_le 𝔘 σ k)).op)).symm
  let y := cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
  have hy : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) y = 0 := by
    rw [hcm F.1 (pushRestrict F (𝔘 ω)).1 (unitPushRestrict F (𝔘 ω)).hom (n + 1) c, hc]
    funext σ
    exact map_zero _
  refine ⟨H n y, ?_⟩
  funext σ
  have h1 := hid y σ
  have h0 : H (n + 1) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) y) σ = 0 := by
    rw [hy]
    exact map_zero _
  rw [h0, add_zero] at h1
  exact h1
end N2
theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ)
  (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 →
  ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
  := @N2.cech_contract
namespace N4
theorem exact_factor : ∀ {X : TopCat.{u}} {P Q : TopCat.Sheaf AddCommGrpCat.{u} X} (f : P ⟶ Q),
    ∃ (K I C : TopCat.Sheaf AddCommGrpCat.{u} X) (j : K ⟶ P) (p : P ⟶ I) (i : I ⟶ Q) (ε : Q ⟶ C)
      (h₁ : j ≫ p = 0) (h₂ : i ≫ ε = 0),
      (ShortComplex.mk j p h₁).ShortExact ∧ (ShortComplex.mk i ε h₂).ShortExact ∧ p ≫ i = f := by
  intro X P Q f
  refine ⟨kernel (Abelian.factorThruImage f), Abelian.image f, cokernel (Abelian.image.ι f),
    kernel.ι (Abelian.factorThruImage f), Abelian.factorThruImage f, Abelian.image.ι f,
    cokernel.π (Abelian.image.ι f), kernel.condition _, cokernel.condition _, ?_, ?_, Abelian.image.fac f⟩
  · exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  · exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
end N4
theorem exact_factor : ∀ {X : TopCat.{u}} {P Q : TopCat.Sheaf AddCommGrpCat.{u} X} (f : P ⟶ Q),
    ∃ (K I C : TopCat.Sheaf AddCommGrpCat.{u} X) (j : K ⟶ P) (p : P ⟶ I) (i : I ⟶ Q) (ε : Q ⟶ C)
      (h₁ : j ≫ p = 0) (h₂ : i ≫ ε = 0),
      (ShortComplex.mk j p h₁).ShortExact ∧ (ShortComplex.mk i ε h₂).ShortExact ∧ p ≫ i = f
  := @N4.exact_factor
namespace N5
theorem stalk_epi_of_epi : ∀ {X : TopCat.{u}} {P Q : TopCat.Sheaf AddCommGrpCat.{u} X} (ε : P ⟶ Q), Epi ε →
    ∀ x : X, Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ε.hom) := by
  intro X P Q ε hε x
  have hL : CategoryTheory.Sheaf.IsLocallySurjective ε :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} ε).mpr hε
  have hL' : TopCat.Presheaf.IsLocallySurjective ε.hom := hL
  have hS := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks ε.hom).mp hL' x
  exact ConcreteCategory.epi_of_surjective _ hS
end N5
theorem stalk_epi_of_epi : ∀ {X : TopCat.{u}} {P Q : TopCat.Sheaf AddCommGrpCat.{u} X} (ε : P ⟶ Q), Epi ε →
    ∀ x : X, Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ε.hom)
  := @N5.stalk_epi_of_epi
namespace N6
theorem stalk_cokernel_zero : ∀ {X : TopCat.{u}} {P Q C : TopCat.Sheaf AddCommGrpCat.{u} X} (f : P ⟶ Q) (ε : Q ⟶ C),
    f ≫ ε = 0 → Epi ε → ∀ x : X,
      (Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) ∨ IsZero (TopCat.Presheaf.stalk Q.1 x)) →
      IsZero (TopCat.Presheaf.stalk C.1 x) := by
  intro X P Q C f ε hf hε x hcase
  have hεx : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ε.hom) := stalk_epi_of_epi ε hε x
  have hfε : f.hom ≫ ε.hom = 0 := by
    simpa using congrArg (fun g => g.hom) hf
  have h0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ε.hom = 0 := by
    rw [← Functor.map_comp, hfε, Functor.map_zero]
  have key : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ε.hom = 0 →
      IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj C.1) := by
    intro hz
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    refine (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ε.hom)).1 ?_
    rw [Category.comp_id, comp_zero]
    exact hz
  rcases hcase with hE | hZ
  · apply key
    exact (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)).1
      (by rw [h0, comp_zero])
  · apply key
    exact IsZero.eq_of_src hZ _ _
end N6
theorem stalk_cokernel_zero : ∀ {X : TopCat.{u}} {P Q C : TopCat.Sheaf AddCommGrpCat.{u} X} (f : P ⟶ Q) (ε : Q ⟶ C),
    f ≫ ε = 0 → Epi ε → ∀ x : X,
      (Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) ∨ IsZero (TopCat.Presheaf.stalk Q.1 x)) →
      IsZero (TopCat.Presheaf.stalk C.1 x)
  := @N6.stalk_cokernel_zero
namespace N7
theorem unit_stalk_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U →
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hxU
  set η := (unitPushRestrict F U).hom with hη
  have hcomm : ∀ (V : Opens X) (hV : x ∈ V) (s : F.1.obj (op V)),
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η (TopCat.Presheaf.germ F.1 V x hV s) =
        TopCat.Presheaf.germ (restrictPush F.1 U) V x hV (η.app (op V) s) := by
    intro V hV s
    exact congrArg (fun φ => (ConcreteCategory.hom φ) s)
      (TopCat.Presheaf.stalkFunctor_map_germ V x hV η)
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 a
    rw [hcomm] at ha
    have hz : TopCat.Presheaf.germ (restrictPush F.1 U) V x hxV (η.app (op V) s) =
        TopCat.Presheaf.germ (restrictPush F.1 U) V x hxV 0 :=
      ha.trans (map_zero (ConcreteCategory.hom (TopCat.Presheaf.germ (restrictPush F.1 U) V x hxV))).symm
    obtain ⟨W, hxW, iU, iV, hE⟩ :=
      TopCat.Presheaf.germ_eq (restrictPush F.1 U) x hxV hxV _ _ hz
    simp only [map_zero] at hE
    have hWV : W ⊓ U ≤ V := inf_le_left.trans (leOfHom iU)
    have hWU : x ∈ W ⊓ U := (⟨hxW, hxU⟩ : x ∈ (W : Set X) ∩ (U : Set X))
    have key : (ConcreteCategory.hom (F.1.map (homOfLE hWV : W ⊓ U ⟶ V).op)) s =
        (ConcreteCategory.hom (F.1.map (homOfLE (inf_le_inf_right U (leOfHom iU)) : W ⊓ U ⟶ V ⊓ U).op))
          (ConcreteCategory.hom (F.1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) s) := by
      rw [← ConcreteCategory.comp_apply, ← F.1.map_comp]
      rfl
    have key2 : (ConcreteCategory.hom (F.1.map (homOfLE hWV : W ⊓ U ⟶ V).op)) s = 0 := by
      rw [key]
      exact hE
    show (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 V x hxV)) s = 0
    rw [← TopCat.Presheaf.germ_res_apply F.1 (homOfLE hWV : W ⊓ U ⟶ V) x hWU s, key2, map_zero]
  · intro t
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (restrictPush F.1 U) t
    have hxVU : x ∈ V ⊓ U := (⟨hxV, hxU⟩ : x ∈ (V : Set X) ∩ (U : Set X))
    exact ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x hxVU s, (hcomm (V ⊓ U) hxVU s).trans
      (TopCat.Presheaf.germ_res_apply (restrictPush F.1 U) (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxVU s)⟩
end N7
theorem unit_stalk_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U →
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N7.unit_stalk_iso
namespace N8
theorem push_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  let N : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxN : x ∈ N := hx
  have hNU : N ⊓ U = ⊥ := by
    apply SetLike.coe_injective
    ext y
    constructor
    · rintro ⟨hyN, hyU⟩
      exact absurd (subset_closure hyU) hyN
    · intro hy
      simp at hy
  have hsub : ∀ V : Opens X, V ≤ N → IsZero ((pushRestrict F U).1.obj (op V)) := by
    intro V hV
    have hVU : V ⊓ U = ⊥ := le_bot_iff.mp ((inf_le_inf_right U hV).trans hNU.le)
    exact (TopCat.Sheaf.isTerminalOfEqEmpty F hVU).isZero
  have hall : ∀ a : ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x), a = 0 := by
    intro a
    obtain ⟨W, hxW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (restrictPush F.1 U) a
    have hxV : x ∈ W ⊓ N := (⟨hxW, hxN⟩ : x ∈ (W : Set X) ∩ (N : Set X))
    have hi : W ⊓ N ≤ W := inf_le_left
    have h1 := TopCat.Presheaf.germ_res_apply (restrictPush F.1 U) (homOfLE hi) x hxV s
    rw [← h1]
    have hsS : Subsingleton ↑((restrictPush F.1 U).obj (op (W ⊓ N))) :=
      AddCommGrpCat.subsingleton_of_isZero (hsub (W ⊓ N) inf_le_right)
    have h0 : (ConcreteCategory.hom ((restrictPush F.1 U).map (homOfLE hi).op)) s = 0 :=
      Subsingleton.elim _ _
    rw [h0]
    exact map_zero _
  have : Subsingleton ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x) :=
    ⟨fun a b => (hall a).trans (hall b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N8
theorem push_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N8.push_stalk_zero
namespace N3
























theorem sheaf_sequences : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∃ (K I C : TopCat.Sheaf AddCommGrpCat.{u} X) (j : K ⟶ F) (p : F ⟶ I) (i : I ⟶ pushRestrict F U) (ε : pushRestrict F U ⟶ C)
      (h₁ : j ≫ p = 0) (h₂ : i ≫ ε = 0),
      (ShortComplex.mk j p h₁).ShortExact ∧ (ShortComplex.mk i ε h₂).ShortExact ∧ p ≫ i = unitPushRestrict F U ∧
      ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk C.1 x) := by
  intro X F U
  obtain ⟨K, I, C, j, p, i, ε, h₁, h₂, hS1, hS2, hcomp⟩ := exact_factor (unitPushRestrict F U)
  refine ⟨K, I, C, j, p, i, ε, h₁, h₂, hS1, hS2, hcomp, ?_⟩
  intro x hx
  have hf : unitPushRestrict F U ≫ ε = 0 := by
    rw [← hcomp, Category.assoc, h₂, comp_zero]
  have hε : Epi ε := hS2.epi_g
  by_cases hxU : x ∈ (U : Set X)
  · have hi := unit_stalk_iso F U x hxU
    exact stalk_cokernel_zero _ ε hf hε x (Or.inl (by infer_instance))
  · have hcl : x ∉ closure (U : Set X) := by
      intro hc
      apply hx
      refine ⟨hc, ?_⟩
      rw [U.isOpen.interior_eq]
      exact hxU
    exact stalk_cokernel_zero _ ε hf hε x (Or.inr (push_stalk_zero F U x hcl))
end N3
theorem sheaf_sequences : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
  ∃ (K I C : TopCat.Sheaf AddCommGrpCat.{u} X) (j : K ⟶ F) (p : F ⟶ I) (i : I ⟶ pushRestrict F U) (ε : pushRestrict F U ⟶ C)
    (h₁ : j ≫ p = 0) (h₂ : i ≫ ε = 0),
    (ShortComplex.mk j p h₁).ShortExact ∧ (ShortComplex.mk i ε h₂).ShortExact ∧ p ≫ i = unitPushRestrict F U ∧
    ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk C.1 x)
  := @N3.sheaf_sequences
namespace N0
















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h1 h2 ι 𝔘 _ κ F hL ω
  obtain ⟨K, I, C, j, p, i, ε, h₁, h₂, hS1, hS2, hcomp, hstalk⟩ := sheaf_sequences F (𝔘 ω)
  have hint : interior (frontier ((𝔘 ω : Opens X) : Set X)) = ∅ := by
    rw [← frontier_compl]
    exact interior_frontier (𝔘 ω).isOpen.isClosed_compl
  have hC : Subsingleton (Sheaf.H C (n + 1)) :=
    h2 (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier hint C hstalk
  have hsurj : ∀ y : Sheaf.H I (n + 1), ∃ z : Sheaf.H F (n + 1), z.comp (Abelian.Ext.mk₀ p) (add_zero _) = y := by
    intro y
    have hK := (h1 K).elim (y.comp hS1.extClass rfl) 0
    obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 y rfl hK
    exact ⟨z, hz⟩
  have hpre : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), ∃ y : Sheaf.H I (n + 1), y.comp (Abelian.Ext.mk₀ i) (add_zero _) = x := by
    intro x
    have hx : x.comp (Abelian.Ext.mk₀ ε) (add_zero _) = 0 := (hC.elim _ 0)
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 x hx
    exact ⟨y, hy⟩
  have hcongr : ∀ (t t' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (e : t = t')
      (ht : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) t = 0) (ht' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) t' = 0),
      κ.map (pushRestrict F (𝔘 ω)) t ht = κ.map (pushRestrict F (𝔘 ω)) t' ht' := by
    intro t t' e ht ht'
    subst e
    rfl
  have key : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    obtain ⟨y, hy⟩ := hpre x
    obtain ⟨z, hz⟩ := hsurj y
    obtain ⟨c, hc, hzc⟩ := hL z
    obtain ⟨b, hb⟩ := cech_contract F 𝔘 ω n c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [← hb]
      exact cechD_cechD _ 𝔘 n b
    have hmap : κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc' = 0 := by
      rw [hcongr _ (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) hb.symm hc' (cechD_cechD _ 𝔘 n b)]
      exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b (cechD_cechD _ 𝔘 n b)
    have hxz : x = z.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) := by
      calc x = (z.comp (Abelian.Ext.mk₀ p) (add_zero _)).comp (Abelian.Ext.mk₀ i) (add_zero _) := by rw [hz, hy]
        _ = z.comp ((Abelian.Ext.mk₀ p).comp (Abelian.Ext.mk₀ i) (add_zero _)) (add_zero _) := Abelian.Ext.comp_assoc _ _ _ (add_zero _) (add_zero _) (by omega)
        _ = z.comp (Abelian.Ext.mk₀ (p ≫ i)) (add_zero _) := by rw [Abelian.Ext.mk₀_comp_mk₀]
        _ = z.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) := by rw [hcomp]
    rw [hxz, ← hzc, ← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    exact hmap
  exact ⟨fun a b => (key a).trans (key b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
