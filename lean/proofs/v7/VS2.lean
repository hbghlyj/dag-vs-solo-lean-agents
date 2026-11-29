import Mathlib

/-! Platform v7 test (true-record framing, xhigh), solo run VS2 (checkpoints, no automatic re-routing): assembled final proof of the full goal from scratch (no pilot lemmas).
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

namespace N0
section StepA

variable {C : Type*} [Category C] [Abelian C] [HasExt C]

/-- Surjectivity of `- ∘ mk₀ f` on `Ext^m(Z, -)` when the kernel and cokernel of `f` have no
`Ext^{m+1}` (resp. `Ext^m`) from `Z`. -/
theorem stepA_surj (Z A B : C) (f : A ⟶ B) (m : ℕ)
    (hK : Subsingleton (Abelian.Ext Z (kernel f) (m + 1)))
    (hQ : Subsingleton (Abelian.Ext Z (cokernel f) m))
    (y : Abelian.Ext Z B m) :
    ∃ x : Abelian.Ext Z A m, x.comp (Abelian.Ext.mk₀ f) (add_zero m) = y := by
  have hS1 := ShortComplex.ShortExact.mk
    ((ShortComplex.exact_iff_exact_image_ι _).mp (ShortComplex.exact_cokernel f))
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS1 y
    (@Subsingleton.elim _ hQ _ _)
  have hz : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, kernel.condition,
      zero_comp]
  have key : ∀ {W' : C} (g' : W' ⟶ A), g' ≫ Abelian.factorThruImage f = 0 → g' ≫ f = 0 := by
    intro W' g' e
    rw [← Abelian.image.fac f, ← Category.assoc, e, zero_comp]
  have hlim : IsLimit (KernelFork.ofι (kernel.ι f) hz) :=
    KernelFork.IsLimit.ofι (kernel.ι f) hz (fun g' eq' => kernel.lift f g' (key g' eq'))
      (fun g' eq' => kernel.lift_ι _ _ _)
      (fun g' eq' m hm => by
        apply (cancel_mono (kernel.ι f)).mp
        rw [hm, kernel.lift_ι])
  have hex : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz).Exact :=
    ShortComplex.exact_of_f_is_kernel _ hlim
  have hS2 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz).ShortExact :=
    ShortComplex.ShortExact.mk' hex inferInstance inferInstance
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS2 x₁ rfl
    (@Subsingleton.elim _ hK _ _)
  refine ⟨x₂, ?_⟩
  have hcomp : (x₂.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero m)).comp
      (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) = x₂.comp (Abelian.Ext.mk₀ f) (add_zero m) := by
    rw [Abelian.Ext.comp_assoc x₂ (Abelian.Ext.mk₀ (Abelian.factorThruImage f))
      (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) (add_zero 0) (by simp),
      Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  rw [← hcomp, hx₂, hx₁]

end StepA

section Cech

variable {X : TopCat.{u}} {ι : Type v}

/-! Helper lemmas for `d ∘ d = 0`. -/

theorem vs2b_res_res {F : TopCat.Presheaf AddCommGrpCat.{u} X} {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) =
      (F.map (homOfLE (h1.trans h2)).op).hom x := by
  change (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x = _
  rw [← F.map_comp]
  rfl

theorem vs2b_res_congr {F : TopCat.Presheaf AddCommGrpCat.{u} X} {U : ι → Opens X} {A : Opens X}
    {p : ℕ} {τ1 τ2 : Fin (p + 1) → ι} (h : τ1 = τ2)
    (h1 : A ≤ cechInter U τ1) (h2 : A ≤ cechInter U τ2) (c : CechCochain F U p) :
    (F.map (homOfLE h1).op).hom (c τ1) = (F.map (homOfLE h2).op).hom (c τ2) := by
  subst h
  rfl

theorem vs2b_fin_val {m : ℕ} (q : Fin (m + 1)) (i : Fin m) :
    ((q.succAbove i : Fin (m + 1)) : ℕ) = if (i : ℕ) < (q : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  by_cases h : (i : ℕ) < (q : ℕ)
  · have h' : i.castSucc < q := by rw [Fin.lt_def, Fin.coe_castSucc]; exact h
    rw [Fin.succAbove_of_castSucc_lt q i h', if_pos h, Fin.coe_castSucc]
  · have h' : q ≤ i.castSucc := by rw [Fin.le_def, Fin.coe_castSucc]; omega
    rw [Fin.succAbove_of_le_castSucc q i h', if_neg h, Fin.val_succ]

theorem vs2b_swap_lt (p : ℕ) (j : Fin (p + 3)) (k : Fin (p + 2)) (i : Fin (p + 1))
    (h : (k : ℕ) < (j : ℕ)) :
    j.succAbove (k.succAbove i) =
      (Fin.castSucc k).succAbove (((⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin (p + 2))).succAbove i) := by
  apply Fin.ext
  have hi := i.isLt
  have hk := k.isLt
  have hj := j.isLt
  simp only [vs2b_fin_val, Fin.coe_castSucc, Fin.val_mk]
  split_ifs <;> omega

theorem vs2b_swap_ge (p : ℕ) (j : Fin (p + 3)) (k : Fin (p + 2)) (i : Fin (p + 1))
    (h : (j : ℕ) ≤ (k : ℕ)) :
    j.succAbove (k.succAbove i) =
      (Fin.succ k).succAbove (((⟨(j : ℕ), by have := k.isLt; omega⟩ : Fin (p + 2))).succAbove i) := by
  apply Fin.ext
  have hi := i.isLt
  have hk := k.isLt
  have hj := j.isLt
  simp only [vs2b_fin_val, Fin.val_succ, Fin.val_mk]
  split_ifs <;> omega

/-- The involution on index pairs `(j, k) ∈ Fin (p+3) × Fin (p+2)` behind `d ∘ d = 0`. -/
def vs2b_pairInv (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) : Fin (p + 3) × Fin (p + 2) :=
  if h : (x.2 : ℕ) < (x.1 : ℕ) then
    (Fin.castSucc x.2, ⟨(x.1 : ℕ) - 1, by have := x.1.isLt; omega⟩)
  else
    (Fin.succ x.2, ⟨(x.1 : ℕ), by have := x.2.isLt; omega⟩)

theorem vs2b_pairInv_spec (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) (i : Fin (p + 1)) :
    x.1.succAbove (x.2.succAbove i) =
      (vs2b_pairInv p x).1.succAbove ((vs2b_pairInv p x).2.succAbove i) := by
  unfold vs2b_pairInv
  split_ifs with h
  · exact vs2b_swap_lt p x.1 x.2 i h
  · exact vs2b_swap_ge p x.1 x.2 i (by omega)

theorem vs2b_pairInv_sign (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    (-1 : ℤ) ^ (x.1 : ℕ) * (-1) ^ (x.2 : ℕ) +
      (-1) ^ ((vs2b_pairInv p x).1 : ℕ) * (-1) ^ ((vs2b_pairInv p x).2 : ℕ) = 0 := by
  unfold vs2b_pairInv
  split_ifs with h
  · obtain ⟨c, hc⟩ : ∃ c, (x.1 : ℕ) = c + 1 := ⟨(x.1 : ℕ) - 1, by omega⟩
    simp only [Fin.coe_castSucc, Fin.val_mk, hc, Nat.add_sub_cancel]
    ring
  · simp only [Fin.val_succ, Fin.val_mk]
    ring

theorem vs2b_pairInv_fst (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    ((vs2b_pairInv p x).1 : ℕ) = if (x.2 : ℕ) < (x.1 : ℕ) then (x.2 : ℕ) else (x.2 : ℕ) + 1 := by
  unfold vs2b_pairInv
  by_cases h : (x.2 : ℕ) < (x.1 : ℕ)
  · rw [dif_pos h, if_pos h]; rfl
  · rw [dif_neg h, if_neg h]; rfl

theorem vs2b_pairInv_snd (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    ((vs2b_pairInv p x).2 : ℕ) = if (x.2 : ℕ) < (x.1 : ℕ) then (x.1 : ℕ) - 1 else (x.1 : ℕ) := by
  unfold vs2b_pairInv
  by_cases h : (x.2 : ℕ) < (x.1 : ℕ)
  · rw [dif_pos h, if_pos h]
  · rw [dif_neg h, if_neg h]

theorem vs2b_pairInv_inv (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    vs2b_pairInv p (vs2b_pairInv p x) = x := by
  have := x.1.isLt
  have := x.2.isLt
  apply Prod.ext <;> apply Fin.ext <;> simp only [vs2b_pairInv_fst, vs2b_pairInv_snd] <;>
    split_ifs <;> omega

theorem vs2b_pairInv_ne (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) :
    vs2b_pairInv p x ≠ x := by
  intro heq
  unfold vs2b_pairInv at heq
  split_ifs at heq with h
  · have h1 := congrArg (fun q => (q.1 : ℕ)) heq
    simp only [Fin.coe_castSucc] at h1
    omega
  · have h1 := congrArg (fun q => (q.1 : ℕ)) heq
    have h2 := congrArg (fun q => (q.2 : ℕ)) heq
    simp only [Fin.val_succ, Fin.val_mk] at h1 h2
    omega

theorem vs2b_R_eq {F : TopCat.Presheaf AddCommGrpCat.{u} X} {U : ι → Opens X} {p : ℕ}
    (σ : Fin (p + 3) → ι) (c : CechCochain F U p) (j j' : Fin (p + 3)) (k k' : Fin (p + 2))
    (hτ : (σ ∘ j.succAbove) ∘ k.succAbove = (σ ∘ j'.succAbove) ∘ k'.succAbove) :
    (F.map (homOfLE (cechInter_le U σ j)).op).hom
        ((F.map (homOfLE (cechInter_le U (σ ∘ j.succAbove) k)).op).hom
          (c ((σ ∘ j.succAbove) ∘ k.succAbove))) =
      (F.map (homOfLE (cechInter_le U σ j')).op).hom
        ((F.map (homOfLE (cechInter_le U (σ ∘ j'.succAbove) k')).op).hom
          (c ((σ ∘ j'.succAbove) ∘ k'.succAbove))) := by
  rw [vs2b_res_res, vs2b_res_res]
  exact vs2b_res_congr (A := cechInter U σ) hτ _ _ c

theorem vs2b_pair_zero {M : Type*} [AddCommGroup M] (x y : ℤ) (R : M) (h : x + y = 0) :
    x • R + y • R = 0 := by
  rw [← add_smul, h, zero_smul]

/-- `d ∘ d = 0` for the Čech differential. -/
theorem cechD_cechD (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ)
    (c : CechCochain F 𝔘 p) : cechD F 𝔘 (p + 1) (cechD F 𝔘 p c) = 0 := by
  funext σ
  simp only [cechD, Pi.zero_apply, Finset.sum_apply, map_sum, map_zsmul, Finset.smul_sum,
    smul_smul]
  rw [← Fintype.sum_prod_type']
  apply Finset.sum_involution (fun x _ => vs2b_pairInv p x)
  · intro x _
    rw [vs2b_R_eq σ c x.1 (vs2b_pairInv p x).1 x.2 (vs2b_pairInv p x).2
      (funext fun i => by
        simp only [Function.comp_apply]
        rw [vs2b_pairInv_spec p x i])]
    exact vs2b_pair_zero _ _ _ (vs2b_pairInv_sign p x)
  · intro x _ _ heq
    exact vs2b_pairInv_ne p x heq
  · intro x _
    exact Finset.mem_univ _
  · intro x _
    exact vs2b_pairInv_inv p x

/-- A Čech cocycle of `F` pushed to `j_*(F|_U)` (with `U = 𝔘 ω`) is a coboundary. -/
theorem cechMap_unit_coboundary (n : ℕ) (𝔘 : ι → Opens X) (ω : ι) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0) :
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  have hle : ∀ (m : ℕ) (σ : Fin (m + 1) → ι),
      cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := by
    intro m σ
    refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => exact inf_le_right
    | succ i => exact inf_le_left.trans (iInf_le _ i)
  have hzero : ∀ (m : ℕ) (i : Fin (m + 1)), (0 : Fin (m + 2)).succAbove i = i.succ := by
    intro m i
    apply Fin.ext
    rw [vs2b_fin_val]
    simp
  have hcons : ∀ (σ : Fin (n + 2) → ι) (k : Fin (n + 2)),
      Fin.cons ω σ ∘ (Fin.succ k).succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
    intro σ k
    funext i
    induction i using Fin.cases with
    | zero =>
      have h0 : (Fin.succ k).succAbove 0 = 0 := by
        apply Fin.ext
        rw [vs2b_fin_val]
        simp
      simp [Function.comp, h0]
    | succ i => simp [Function.comp, Fin.succ_succAbove_succ]
  refine ⟨fun σ => (F.1.map (homOfLE (hle n σ)).op).hom (c (Fin.cons ω σ)), ?_⟩
  funext σ
  have hcoc := congrFun hc (Fin.cons ω σ)
  simp only [cechD, Pi.zero_apply] at hcoc
  rw [Fin.sum_univ_succ] at hcoc
  have h00 : ∀ τ : Fin (n + 1 + 2) → ι, (0 : CechCochain F.1 𝔘 (n + 1 + 1)) τ = 0 :=
    fun τ => rfl
  have hτ0 : Fin.cons ω σ ∘ (0 : Fin (n + 1 + 2)).succAbove = σ := by
    funext i
    simp [Function.comp, hzero]
  have h0 : (F.1.map (homOfLE ((hle (n + 1) σ).trans (cechInter_le 𝔘 (Fin.cons ω σ) 0))).op).hom
      (c (Fin.cons ω σ ∘ (0 : Fin (n + 1 + 2)).succAbove)) =
      (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) :=
    vs2b_res_congr hτ0 _ _ c
  have hsumeq : ∀ i : Fin (n + 2),
      (F.1.map (homOfLE ((hle (n + 1) σ).trans (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ i)))).op).hom
        (c (Fin.cons ω σ ∘ (Fin.succ i).succAbove)) =
      (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ i)).trans
        (hle n (σ ∘ i.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ i.succAbove))) :=
    fun i => vs2b_res_congr (hcons σ i) _ _ c
  have hfinal : ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)).trans
        (hle n (σ ∘ k.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove)))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    have hρ := congrArg (fun x => (F.1.map (homOfLE (hle (n + 1) σ)).op).hom x) hcoc
    simp only [map_add, map_sum, map_zsmul, map_zero, h00, vs2b_res_res] at hρ
    rw [h0] at hρ
    simp only [hsumeq] at hρ
    simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
      Fin.val_zero, pow_zero, one_smul] at hρ
    rw [add_neg_eq_zero] at hρ
    exact hρ.symm
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hfinal
  exact congrArg (fun x => ((-1 : ℤ) ^ (k : ℕ)) • x) (vs2b_res_res (F := F.1) _ _ _)

end Cech

theorem sheaf_bot_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (a : F.1.obj (op (⊥ : Opens X))) : a = 0 := by
  have hbot : (⊥ : Sieve (⊥ : Opens X)) ∈ (Opens.grothendieckTopology X) (⊥ : Opens X) := by
    intro x hx
    exact hx.elim
  have hT := CategoryTheory.Sheaf.isTerminalOfBotCover F (⊥ : Opens X) hbot
  have h := hT.hom_ext (𝟙 (F.1.obj (op (⊥ : Opens X))))
    (0 : F.1.obj (op (⊥ : Opens X)) ⟶ F.1.obj (op (⊥ : Opens X)))
  have h1 := congrArg
    (fun φ : F.1.obj (op (⊥ : Opens X)) ⟶ F.1.obj (op (⊥ : Opens X)) => ConcreteCategory.hom φ a) h
  simpa using h1

theorem sheaf_zero_of_eq_bot {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (V : Opens X)
    (hV : V = ⊥) (a : F.1.obj (op V)) : a = 0 := by
  subst hV
  exact sheaf_bot_zero F a

theorem pushRestrict_zero_of_bot {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U W : Opens X)
    (hW : W ⊓ U = ⊥) (a : (pushRestrict F U).1.obj (op W)) : a = 0 := by
  have h := sheaf_zero_of_eq_bot F (W ⊓ U) hW a
  exact h

/-- The open interior of the complement of `U`. -/
def interiorCompl {X : TopCat.{u}} (U : Opens X) : Opens X :=
  ⟨interior ((U : Set X)ᶜ), isOpen_interior⟩

/-- Stalks of the sheaf cokernel of `η : F ⟶ j_*(F|_U)` vanish off the frontier of `U`. -/
theorem unit_stalk_epi_of_mem {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hx : x ∈ U) :
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hm : x ∈ (V ⊓ U : Opens X) := ⟨m, hx⟩
  let s' : F.1.obj (op (V ⊓ U)) := s
  refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x hm s', ?_⟩
  have key := TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hm (unitPushRestrict F U).hom
  have hgr := TopCat.Presheaf.germ_res (pushRestrict F U).1
    (homOfLE (inf_le_left : (V ⊓ U : Opens X) ≤ V)) x hm
  have c1 : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (unitPushRestrict F U).hom) (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hm) s')
      = ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hm ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) s' := rfl
  have c2 : ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hm ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) s'
      = ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op (V ⊓ U)) ≫
          TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hm) s' := by rw [key]; rfl
  have c3 : ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op (V ⊓ U)) ≫
          TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hm) s'
      = ConcreteCategory.hom ((pushRestrict F U).1.map
          (homOfLE (inf_le_left : (V ⊓ U : Opens X) ≤ V)).op ≫
          TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hm) s := rfl
  have c4 : ConcreteCategory.hom ((pushRestrict F U).1.map
          (homOfLE (inf_le_left : (V ⊓ U : Opens X) ≤ V)).op ≫
          TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hm) s
      = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x m) s := by rw [hgr]
  exact c1.trans (c2.trans (c3.trans c4))

theorem stalk_pushRestrict_subsingleton_of_mem {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : Opens X) (x : X) (hx : x ∈ interior ((U : Set X)ᶜ)) :
    Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x) := by
  refine ⟨fun t₁ t₂ => ?_⟩
  have hz : ∀ t : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x, t = 0 := by
    intro t
    obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
    have hWU : ((V ⊓ interiorCompl U) ⊓ U : Opens X) = ⊥ := by
      rw [eq_bot_iff, SetLike.le_def]
      rintro y ⟨⟨_, hyO⟩, hyU⟩
      exact (interior_subset hyO hyU).elim
    have hm : x ∈ (V ⊓ interiorCompl U : Opens X) := ⟨m, hx⟩
    have hr := TopCat.Presheaf.germ_res (pushRestrict F U).1
      (homOfLE (inf_le_left : (V ⊓ interiorCompl U : Opens X) ≤ V)) x hm
    have hs := pushRestrict_zero_of_bot F U _ hWU
      (ConcreteCategory.hom ((pushRestrict F U).1.map
        (homOfLE (inf_le_left : (V ⊓ interiorCompl U : Opens X) ≤ V)).op) s)
    rw [← hr, ConcreteCategory.comp_apply, hs, map_zero]
  rw [hz t₁, hz t₂]

theorem isZero_of_epi_zero_elem {A B : AddCommGrpCat.{u}} (f : A ⟶ B) (hE : Epi f) (h0 : f = 0) :
    IsZero B := by
  haveI : Subsingleton B := ⟨fun a b => by
    obtain ⟨s, rfl⟩ := (AddCommGrpCat.epi_iff_surjective f).mp hE a
    obtain ⟨t, rfl⟩ := (AddCommGrpCat.epi_iff_surjective f).mp hE b
    have key : ∀ s, (ConcreteCategory.hom f) s = 0 := fun s => by rw [h0]; rfl
    rw [key s, key t]⟩
  exact AddCommGrpCat.isZero_of_subsingleton B

set_option synthInstance.maxHeartbeats 400000 in
theorem stalk_cokernel_unit_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) :
    ∀ x ∉ frontier (U : Set X),
      IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro x hx
  have hcases : x ∈ U ∨ x ∈ interior ((U : Set X)ᶜ) := by
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · right
      rw [interior_compl]
      exact fun hc => hx ⟨hc, fun hi => hxU (interior_subset hi)⟩
  have hSx := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp
    (ShortComplex.exact_cokernel (unitPushRestrict F U)) x
  have hT := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact
    (ShortComplex.mk (cokernel.π (unitPushRestrict F U))
      (0 : cokernel (unitPushRestrict F U) ⟶ cokernel (unitPushRestrict F U)) (by simp))).mp
    ((ShortComplex.exact_iff_epi _ rfl).mpr inferInstance) x
  have hEpiπ : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (cokernel.π (unitPushRestrict F U)).hom) :=
    (ShortComplex.exact_iff_epi _ (by simp <;> rfl)).mp hT
  have hEpiη : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (unitPushRestrict F U).hom) := by
    rcases hcases with hU | hI
    · exact unit_stalk_epi_of_mem F U x hU
    · haveI : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1) :=
        stalk_pushRestrict_subsingleton_of_mem F U x hI
      exact (AddCommGrpCat.epi_iff_surjective _).mpr fun t => ⟨0, Subsingleton.elim _ _⟩
  have hπ0 := (ShortComplex.Exact.epi_f_iff hSx).mp hEpiη
  exact isZero_of_epi_zero_elem _ hEpiπ hπ0

theorem top_cohomology_pushRestrict_eq_zero :
    ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
      (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
      (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
        (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
      ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) →
        ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X),
          (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) →
          ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hnd ι 𝔘 _hcov κ F hLeray ω
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    have hK := hdim (kernel (unitPushRestrict F (𝔘 ω)))
    have hUc : IsClosed ((𝔘 ω : Set X))ᶜ := isClosed_compl_iff.mpr (𝔘 ω).isOpen
    have hQ := hnd (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier
      (by rw [← frontier_compl]; exact interior_frontier hUc)
      (cokernel (unitPushRestrict F (𝔘 ω))) (stalk_cokernel_unit_zero F (𝔘 ω))
    obtain ⟨x, hx⟩ := stepA_surj _ _ _ (unitPushRestrict F (𝔘 ω)) (n + 1) hK hQ y
    obtain ⟨c, hc, hcx⟩ := hLeray x
    obtain ⟨b, hb⟩ := cechMap_unit_coboundary n 𝔘 ω F c hc
    have h2 : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) = 0 :=
      cechD_cechD _ _ _ _
    have hcoc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [← hb]; exact h2
    have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hcoc
    have hz := κ.map_coboundary (pushRestrict F (𝔘 ω)) b h2
    have hz' : κ.map (pushRestrict F (𝔘 ω)) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hcoc
        = 0 := by
      convert hz using 2
      exact hb.symm
    rw [← hx, ← hcx, ← hnat]
    exact hz'
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
