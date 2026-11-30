import Mathlib

/-! No-outline target, lead-with-checked-doubts comparison, run W05, without a lead (v9.1: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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

section W05zHelp
variable {X : TopCat.{u}} {ι : Type v}

def w05z_phi (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) : Fin (p + 3) × Fin (p + 2) :=
  if h : x.2.val < x.1.val then
    (⟨x.2.val, by have := x.1.isLt; omega⟩, ⟨x.1.val - 1, by have := x.1.isLt; omega⟩)
  else
    (⟨x.2.val + 1, by have := x.2.isLt; omega⟩,
      ⟨x.1.val, by have := x.1.isLt; have := x.2.isLt; omega⟩)

theorem w05z_res_comp (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (s : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom s) =
      (F.map (homOfLE (h1.trans h2)).op).hom s := by
  rw [show (homOfLE (h1.trans h2)).op = (homOfLE h2).op ≫ (homOfLE h1).op from rfl, F.map_comp]
  rfl

theorem w05z_T_eq (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) {p : ℕ}
    (b : CechCochain F 𝔘 p) {A : Opens X} {τ τ' : Fin (p + 1) → ι} (h : τ = τ')
    (h1 : A ≤ cechInter 𝔘 τ) :
    (F.map (homOfLE h1).op).hom (b τ) =
      (F.map (homOfLE (h1.trans (le_of_eq (congrArg (cechInter 𝔘) h)))).op).hom (b τ') := by
  subst h; rfl

theorem w05z_succ_comm (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) (l : Fin (p + 1)) :
    x.1.succAbove (x.2.succAbove l) = (w05z_phi p x).1.succAbove ((w05z_phi p x).2.succAbove l) := by
  unfold w05z_phi
  apply Fin.ext
  split_ifs <;> simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;>
    split_ifs <;> simp_all [Fin.lt_def] <;> omega

theorem w05z_sign (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    (-1 : ℤ) ^ (x.1 : ℕ) * (-1 : ℤ) ^ (x.2 : ℕ) +
      (-1 : ℤ) ^ ((w05z_phi p x).1 : ℕ) * (-1 : ℤ) ^ ((w05z_phi p x).2 : ℕ) = 0 := by
  unfold w05z_phi
  split_ifs with h
  · obtain ⟨m, hm⟩ : ∃ m, (x.1 : ℕ) = m + 1 := ⟨(x.1 : ℕ) - 1, by omega⟩
    simp only [hm, Nat.add_sub_cancel]
    ring
  · ring

theorem w05z_phi_ne (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) : w05z_phi p x ≠ x := by
  intro heq
  unfold w05z_phi at heq
  split_ifs at heq with h <;> simp only [Prod.ext_iff, Fin.ext_iff] at heq <;> omega

theorem w05z_phi_fst (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    ((w05z_phi p x).1 : ℕ) = if x.2.val < x.1.val then x.2.val else x.2.val + 1 := by
  unfold w05z_phi
  split_ifs <;> rfl

theorem w05z_phi_snd (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    ((w05z_phi p x).2 : ℕ) = if x.2.val < x.1.val then x.1.val - 1 else x.1.val := by
  unfold w05z_phi
  split_ifs <;> rfl

theorem w05z_phi_inv (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) : w05z_phi p (w05z_phi p x) = x := by
  apply Prod.ext <;> apply Fin.ext
  · simp only [w05z_phi_fst, w05z_phi_snd]
    split_ifs <;> omega
  · simp only [w05z_phi_fst, w05z_phi_snd]
    split_ifs <;> omega

end W05zHelp

theorem w05z_tuple (p : ℕ) {ι : Type v} (σ : Fin (p + 3) → ι) (x : Fin (p + 3) × Fin (p + 2)) :
    (σ ∘ x.1.succAbove) ∘ x.2.succAbove = (σ ∘ (w05z_phi p x).1.succAbove) ∘ (w05z_phi p x).2.succAbove := by
  funext l
  exact congrArg σ (w05z_succ_comm p x l)

theorem w05_cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (G : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain G.1 𝔘 p), cechD G.1 𝔘 (p + 1) (cechD G.1 𝔘 p b) = 0 := by
  intro X ι G 𝔘 p b
  funext σ
  simp only [cechD, Pi.zero_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul, w05z_res_comp]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun x _ => w05z_phi p x) ?_ ?_ ?_ ?_
  · intro x _
    rw [w05z_T_eq G.1 𝔘 b (w05z_tuple p σ x) _, ← add_smul, w05z_sign p x, zero_smul]
  · intro x _ _
    exact w05z_phi_ne p x
  · intro x _
    exact Finset.mem_univ _
  · intro x _
    exact w05z_phi_inv p x
end N1
theorem w05_cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (G : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain G.1 𝔘 p), cechD G.1 𝔘 (p + 1) (cechD G.1 𝔘 p b) = 0
  := @N1.w05_cechD_cechD
namespace N2
theorem w05_unit_cech_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι F 𝔘 ω n c hc
  -- equal index tuples give equal values (up to restriction)
  have transp : ∀ {m : ℕ} (c' : CechCochain F.1 𝔘 m) (τ τ' : Fin (m + 1) → ι), τ = τ' →
      ∀ (W : Opens X) (h1 : W ≤ cechInter 𝔘 τ) (h2 : W ≤ cechInter 𝔘 τ'),
        (F.1.map (homOfLE h1).op).hom (c' τ) = (F.1.map (homOfLE h2).op).hom (c' τ') := by
    rintro m c' τ τ' rfl W h1 h2
    rfl
  -- composing restrictions
  have hmap : ∀ {a b d : Opens X} (h1 : a ≤ b) (h2 : b ≤ d) (x : F.1.obj (op d)),
      (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x)
        = (F.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro a b d h1 h2 x
    calc (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x)
        = (F.1.map (homOfLE h2).op ≫ F.1.map (homOfLE h1).op).hom x := rfl
      _ = (F.1.map ((homOfLE h2).op ≫ (homOfLE h1).op)).hom x := by rw [Functor.map_comp]
      _ = (F.1.map (homOfLE (h1.trans h2)).op).hom x := rfl
  -- the cone point of the homotopy: U = 𝔘 ω contains every intersection with ω added
  have hB : ∀ {p : ℕ} (τ : Fin (p + 1) → ι),
      cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι) := by
    intro p τ
    unfold cechInter
    refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => exact inf_le_right
    | succ j => exact inf_le_left.trans (iInf_le (fun j => 𝔘 (τ j)) j)
  -- sums with alternating signs
  have alg : ∀ {M : Type u} [AddCommGroup M] (y0 : M) (Y : Fin (n + 2) → M),
      y0 + ∑ k : Fin (n + 2), ((-1 : ℤ) ^ ((k : ℕ) + 1)) • Y k = 0 →
        y0 = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • Y k := by
    intro M _ y0 Y h
    have hsum : ∑ k : Fin (n + 2), ((-1 : ℤ) ^ ((k : ℕ) + 1)) • Y k
        = -∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • Y k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_succ, mul_neg_one, neg_smul]
    rw [hsum] at h
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h)
  -- the homotopy defines the primitive
  refine ⟨fun τ => (F.1.map (homOfLE (hB τ)).op).hom (c (Fin.cons ω τ : Fin (n + 2) → ι)), ?_⟩
  funext σ
  show (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ)
      = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
          (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
            ((F.1.map (homOfLE (hB (σ ∘ k.succAbove))).op).hom
              (c (Fin.cons ω (σ ∘ k.succAbove) : Fin (n + 2) → ι)))
  -- the cocycle condition at the tuple (ω, σ)
  have hc' : ∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ Fin.succAbove j)) = 0 :=
    congrFun hc (Fin.cons ω σ : Fin (n + 3) → ι)
  have h1 : (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ Fin.succAbove 0))
      + ∑ k : Fin (n + 2), ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
          (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) (Fin.succ k))).op).hom
            (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ Fin.succAbove (Fin.succ k))) = 0 := by
    rw [Fin.sum_univ_succ] at hc'
    simpa only [Fin.val_zero, Fin.val_succ, pow_zero, one_smul] using hc'
  have hz0 : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ Fin.succAbove (0 : Fin (n + 3)) = σ := by
    funext i
    simp [Fin.succAbove_zero]
  have hcomm : ∀ k : Fin (n + 2), (Fin.cons ω σ : Fin (n + 3) → ι) ∘ Fin.succAbove (Fin.succ k)
      = Fin.cons ω (σ ∘ Fin.succAbove k) := by
    intro k
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ m => simp [Fin.succ_succAbove_succ]
  have hle0 : cechInter 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) ≤ cechInter 𝔘 σ := by
    have h := cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0
    rwa [hz0] at h
  have E0 : (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ Fin.succAbove 0))
      = (F.1.map (homOfLE hle0).op).hom (c σ) :=
    transp c _ _ hz0 _ _ _
  calc (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ)
      = (F.1.map (homOfLE (hB σ)).op).hom
          ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
            (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ Fin.succAbove 0))) := by
        rw [E0]
        exact (hmap _ _ _).symm
    _ = (F.1.map (homOfLE (hB σ)).op).hom
          (∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
            (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) (Fin.succ k))).op).hom
              (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ Fin.succAbove (Fin.succ k)))) := by
        rw [alg _ _ h1]
    _ = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
          (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
            ((F.1.map (homOfLE (hB (σ ∘ k.succAbove))).op).hom
              (c (Fin.cons ω (σ ∘ k.succAbove) : Fin (n + 2) → ι))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_zsmul, hmap, hmap]
        congr 1
        exact transp c _ _ (hcomm k) _ _ _
end N2
theorem w05_unit_cech_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N2.w05_unit_cech_homotopy
namespace N3
theorem w05_ext_chase : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → ∀ {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), (∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero (n + 1)) = 0) → Subsingleton (Sheaf.H (cokernel η) (n + 1)) → Subsingleton (Sheaf.H G (n + 1)) := by
  intro X _ n hK F G η hF hC
  -- 0 → image η → G → coker η → 0 is short exact
  have hS1 := ShortComplex.ShortExact.mk'
    ((ShortComplex.exact_iff_exact_image_ι _).mp (ShortComplex.exact_cokernel η)) inferInstance inferInstance
  -- 0 → ker (factorThruImage η) → F → image η → 0 is short exact
  have hS2 := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_kernel (Abelian.factorThruImage η)) inferInstance inferInstance
  have hall : ∀ y : Sheaf.H G (n + 1), y = 0 := by
    intro y
    have hyC : y.comp (Abelian.Ext.mk₀ (cokernel.π η)) (add_zero (n + 1)) = 0 := Subsingleton.elim _ _
    obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS1 y hyC
    obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS2 z rfl (Subsingleton.elim _ _)
    have hfac : Abelian.Ext.mk₀ (Abelian.factorThruImage η ≫ Abelian.image.ι η) = Abelian.Ext.mk₀ η := by
      rw [Abelian.image.fac]
    rw [← hz, ← hx, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, hfac]
    exact hF x
  exact ⟨fun a b => (hall a).trans (hall b).symm⟩
end N3
theorem w05_ext_chase : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → ∀ {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), (∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero (n + 1)) = 0) → Subsingleton (Sheaf.H (cokernel η) (n + 1)) → Subsingleton (Sheaf.H G (n + 1))
  := @N3.w05_ext_chase
namespace N4
theorem w05_frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hcl : x ∈ closure (U : Set X) := frontier_subset_closure (interior_subset hx)
  obtain ⟨y, hyO, hyU⟩ := mem_closure_iff.mp hcl (interior (frontier (U : Set X))) isOpen_interior hx
  have hyF : y ∈ frontier (U : Set X) := interior_subset hyO
  have hyN : y ∉ interior (U : Set X) := hyF.2
  rw [U.isOpen.interior_eq] at hyN
  exact hyN hyU
end N4
theorem w05_frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N4.w05_frontier_interior_empty
namespace N6
theorem w05_stalk_coker_of_epi : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom) → IsZero (TopCat.Presheaf.stalk (cokernel η).1 x) := by
  intro X _ F G η x hη
  have hπloc : Epi (cokernel.π η) := inferInstance
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (cokernel.π η).hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi (cokernel.π η)).mpr hπloc) x
  have h0 : η.hom ≫ (cokernel.π η).hom = 0 := congrArg (fun f => f.hom) (cokernel.condition η)
  have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).hom = 0 := by
    rw [← Functor.map_comp, h0, Functor.map_zero]
  have hg0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π η).hom = 0 :=
    (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom)).1 (by rw [hcomp, comp_zero])
  exact @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => by
    obtain ⟨d, rfl⟩ := hsurj a
    obtain ⟨d', rfl⟩ := hsurj b
    rw [hg0]
    rfl⟩
end N6
theorem w05_stalk_coker_of_epi : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom) → IsZero (TopCat.Presheaf.stalk (cokernel η).1 x)
  := @N6.w05_stalk_coker_of_epi
namespace N7
theorem w05_unit_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hx
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hxVU : x ∈ V ⊓ U := by simp [hxV, hx]
  refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x hxVU s, ?_⟩
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hxVU (unitPushRestrict F U).hom s).trans
    (TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxVU s)
end N7
theorem w05_unit_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N7.w05_unit_stalk_epi
namespace N8
theorem w05_pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  -- W: an open neighbourhood of x that is disjoint from U
  let W : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxW : x ∈ W := hx
  -- every germ of a section over an open V containing x is zero
  have aux : ∀ (V : Opens X) (hxV : x ∈ V) (s : (pushRestrict F U).1.obj (op V)),
      (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV)) s = 0 := by
    intro V hxV s
    let V' : Opens X := V ⊓ W
    have hxV' : x ∈ V' := ⟨hxV, hxW⟩
    have hle : V' ≤ V := inf_le_left
    have hdisj : V' ⊓ U = ⊥ := by
      apply TopologicalSpace.Opens.ext
      rw [TopologicalSpace.Opens.coe_bot]
      refine Set.subset_empty_iff.mp (fun y hy => ?_)
      obtain ⟨⟨_, hyW⟩, hyU⟩ := hy
      exact (hyW (subset_closure hyU)).elim
    have hz : IsZero (F.1.obj (op (V' ⊓ U))) := (TopCat.Sheaf.isTerminalOfEqEmpty F hdisj).isZero
    have hsub : Subsingleton ((pushRestrict F U).1.obj (op V')) := AddCommGrpCat.subsingleton_of_isZero hz
    have hgerm := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE hle) x hxV' s
    have hs0 := Subsingleton.elim ((ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hle).op)) s) 0
    rw [← hgerm, hs0, map_zero]
  refine ⟨fun t t' => ?_⟩
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  obtain ⟨V2, hxV2, s2, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t'
  exact (aux V hxV s).trans (aux V2 hxV2 s2).symm
end N8
theorem w05_pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N8.w05_pushRestrict_stalk_zero
namespace N5









theorem w05_coker_stalk_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X _ F U x hx
  by_cases hU : x ∈ U
  · exact w05_stalk_coker_of_epi _ x (w05_unit_stalk_epi F U x hU)
  · have hcl : x ∉ closure (U : Set X) := fun h => hx ⟨h, by rw [U.isOpen.interior_eq]; exact hU⟩
    exact w05_stalk_coker_of_epi _ x ⟨fun g h _ => (w05_pushRestrict_stalk_zero F U x hcl).eq_of_src g h⟩
end N5
theorem w05_coker_stalk_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N5.w05_coker_stalk_zero
namespace N0















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hA hB ι 𝔘 _ κ F hL ω
  have key : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (h1 : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0)
      (b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n),
      c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) c' h1 = 0 := by
    intro c' h1 b hb
    subst hb
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b h1
  have hkill : ∀ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hL x
    obtain ⟨b, hb⟩ := w05_unit_cech_homotopy F 𝔘 ω n c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [hb]
      exact w05_cechD_cechD _ 𝔘 n b
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    exact key _ hc' b hb
  have hQ : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hB (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (w05_frontier_interior_empty (𝔘 ω))
      (cokernel (unitPushRestrict F (𝔘 ω)))
      (fun x hx => w05_coker_stalk_zero F (𝔘 ω) x hx)
  exact w05_ext_chase n hA (unitPushRestrict F (𝔘 ω)) hkill hQ
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
