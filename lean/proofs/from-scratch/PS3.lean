import Mathlib

/-! Framing experiment, wave 3 (true-record + emotional-stimuli framing), solo run PS3: assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem ps3b_surj {C : Type*} [Category C] [Abelian C] [HasExt C] {A B Z : C} (f : A ⟶ B) (m : ℕ)
    (h1 : Subsingleton (Abelian.Ext Z (cokernel f) m))
    (h2 : Subsingleton (Abelian.Ext Z (kernel f) (m + 1)))
    (x : Abelian.Ext Z B m) :
    ∃ y : Abelian.Ext Z A m, y.comp (Abelian.Ext.mk₀ f) (add_zero m) = x := by
  have hz1 : Abelian.image.ι f ≫ cokernel.π f = 0 := by
    apply (cancel_epi (Abelian.factorThruImage f)).1
    rw [comp_zero, ← Category.assoc, Abelian.image.fac, cokernel.condition]
  have hz2 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, kernel.condition,
      zero_comp]
  have hS1 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) hz1).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  have hlift : ∀ {W' : C} (g' : W' ⟶ A), g' ≫ Abelian.factorThruImage f = 0 → g' ≫ f = 0 := by
    intro W' g' h
    rw [← Abelian.image.fac f, ← Category.assoc, h, zero_comp]
  have hS2 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz2).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
    apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι (kernel.ι f) hz2 (fun g' h => kernel.lift f g' (hlift g' h))
      ?_ ?_
    · intro W' g' h
      exact kernel.lift_ι _ _ _
    · intro W' g' h m hm
      exact (cancel_mono (kernel.ι f)).1 (by rw [hm, kernel.lift_ι])
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS1 x (@Subsingleton.elim _ h1 _ _)
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS2 x₁ rfl (@Subsingleton.elim _ h2 _ _)
  refine ⟨y, ?_⟩
  dsimp only at hx₁ hy
  have hmk : Abelian.Ext.mk₀ f = (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp
      (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  rw [hmk, ← Abelian.Ext.comp_assoc y (Abelian.Ext.mk₀ (Abelian.factorThruImage f))
    (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) (add_zero 0) rfl, hy, hx₁]

theorem ps3b_res_comp {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (x : P.obj (op C)) :
    (P.map (homOfLE hAB).op).hom ((P.map (homOfLE hBC).op).hom x)
      = (P.map (homOfLE (hAB.trans hBC)).op).hom x := by
  have h : P.map (homOfLE hBC).op ≫ P.map (homOfLE hAB).op
      = P.map (homOfLE (hAB.trans hBC)).op := by
    rw [← P.map_comp]
    rfl
  exact congrArg (fun g => g.hom x) h

theorem ps3b_R_eq {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) {m : ℕ} (b : CechCochain P U m) (A : Opens X)
    (τ τ' : Fin (m + 1) → ι) (h : τ = τ')
    (hτ : A ≤ cechInter U τ) (hτ' : A ≤ cechInter U τ') :
    (P.map (homOfLE hτ).op).hom (b τ) = (P.map (homOfLE hτ').op).hom (b τ') := by
  subst h
  rfl

def ps3bG (p : ℕ) (a : Fin (p + 3) × Fin (p + 2)) : Fin (p + 3) × Fin (p + 2) :=
  if h : (a.2 : ℕ) < (a.1 : ℕ) then
    (⟨(a.2 : ℕ), by have := a.2.isLt; omega⟩, ⟨(a.1 : ℕ) - 1, by have := a.1.isLt; omega⟩)
  else
    (⟨(a.2 : ℕ) + 1, by have := a.2.isLt; omega⟩, ⟨(a.1 : ℕ), by have := a.1.isLt; omega⟩)

theorem ps3bG_fst (p : ℕ) (a : Fin (p + 3) × Fin (p + 2)) :
    ((ps3bG p a).1 : ℕ) = if (a.2 : ℕ) < (a.1 : ℕ) then (a.2 : ℕ) else (a.2 : ℕ) + 1 := by
  unfold ps3bG
  split_ifs <;> rfl

theorem ps3bG_snd (p : ℕ) (a : Fin (p + 3) × Fin (p + 2)) :
    ((ps3bG p a).2 : ℕ) = if (a.2 : ℕ) < (a.1 : ℕ) then (a.1 : ℕ) - 1 else (a.1 : ℕ) := by
  unfold ps3bG
  split_ifs <;> rfl

theorem ps3bG_inv (p : ℕ) (a : Fin (p + 3) × Fin (p + 2)) : ps3bG p (ps3bG p a) = a := by
  apply Prod.ext
  · apply Fin.ext
    simp only [ps3bG_fst, ps3bG_snd]
    have hk := a.1.isLt
    have hj := a.2.isLt
    split_ifs <;> omega
  · apply Fin.ext
    simp only [ps3bG_fst, ps3bG_snd]
    have hk := a.1.isLt
    have hj := a.2.isLt
    split_ifs <;> omega

theorem ps3bG_ne (p : ℕ) (a : Fin (p + 3) × Fin (p + 2)) : ps3bG p a ≠ a := by
  obtain ⟨k, j⟩ := a
  have hk := k.isLt
  have hj := j.isLt
  unfold ps3bG
  try dsimp only at *
  split_ifs with h1 <;> simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff] at * <;> omega

theorem ps3b_neg_pow (m : ℕ) : (-1 : ℤ) ^ (m + 1) + (-1 : ℤ) ^ m = 0 := by
  rw [pow_succ]; ring

theorem ps3bG_sign (p : ℕ) (a : Fin (p + 3) × Fin (p + 2)) :
    (-1 : ℤ) ^ ((a.1 : ℕ) + (a.2 : ℕ))
      + (-1 : ℤ) ^ (((ps3bG p a).1 : ℕ) + ((ps3bG p a).2 : ℕ)) = 0 := by
  obtain ⟨k, j⟩ := a
  have hk := k.isLt
  have hj := j.isLt
  unfold ps3bG
  try dsimp only at *
  split_ifs with h1
  · have e : (k : ℕ) + (j : ℕ) = ((j : ℕ) + ((k : ℕ) - 1)) + 1 := by omega
    show (-1 : ℤ) ^ ((k : ℕ) + (j : ℕ)) + (-1 : ℤ) ^ ((j : ℕ) + ((k : ℕ) - 1)) = 0
    rw [e]
    exact ps3b_neg_pow _
  · have e : (j : ℕ) + 1 + (k : ℕ) = ((k : ℕ) + (j : ℕ)) + 1 := by omega
    show (-1 : ℤ) ^ ((k : ℕ) + (j : ℕ)) + (-1 : ℤ) ^ ((j : ℕ) + 1 + (k : ℕ)) = 0
    rw [e, add_comm]
    exact ps3b_neg_pow _

theorem ps3b_fin_eq {ι : Type v} (p : ℕ) (σ : Fin (p + 3) → ι) (a : Fin (p + 3) × Fin (p + 2)) :
    σ ∘ (a.1.succAbove ∘ a.2.succAbove)
      = σ ∘ ((ps3bG p a).1.succAbove ∘ (ps3bG p a).2.succAbove) := by
  obtain ⟨k, j⟩ := a
  funext i
  apply congrArg σ
  apply Fin.ext
  have hk := k.isLt
  have hj := j.isLt
  have hi := i.isLt
  unfold ps3bG
  try dsimp only at *
  simp only [Function.comp_apply]
  unfold Fin.succAbove
  split_ifs at * <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff] at * <;> omega

def ps3b_le {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) (p : ℕ) (σ : Fin (p + 3) → ι)
    (a : Fin (p + 3) × Fin (p + 2)) :
    cechInter U σ ≤ cechInter U (σ ∘ (a.1.succAbove ∘ a.2.succAbove)) :=
  (cechInter_le U σ a.1).trans (cechInter_le U (σ ∘ a.1.succAbove) a.2)

def ps3bT {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) (p : ℕ) (b : CechCochain P U p) (σ : Fin (p + 3) → ι)
    (a : Fin (p + 3) × Fin (p + 2)) : P.obj (op (cechInter U σ)) :=
  (-1 : ℤ) ^ ((a.1 : ℕ) + (a.2 : ℕ))
    • (P.map (homOfLE (ps3b_le U p σ a)).op).hom (b (σ ∘ (a.1.succAbove ∘ a.2.succAbove)))

theorem ps3b_dd_pt {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) (p : ℕ) (b : CechCochain P U p) (σ : Fin (p + 3) → ι) :
    cechD P U (p + 1) (cechD P U p b) σ = 0 := by
  have expand : cechD P U (p + 1) (cechD P U p b) σ
      = ∑ a : Fin (p + 3) × Fin (p + 2), ps3bT P U p b σ a := by
    rw [Fintype.sum_prod_type]
    show (∑ k : Fin (p + 3), ((-1 : ℤ) ^ (k : ℕ))
      • (P.map (homOfLE (cechInter_le U σ k)).op).hom ((cechD P U p b) (σ ∘ k.succAbove)))
        = _
    refine Finset.sum_congr rfl (fun k _ => ?_)
    show ((-1 : ℤ) ^ (k : ℕ)) • (P.map (homOfLE (cechInter_le U σ k)).op).hom
      (∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ))
        • (P.map (homOfLE (cechInter_le U (σ ∘ k.succAbove) j)).op).hom
          (b ((σ ∘ k.succAbove) ∘ j.succAbove))) = _
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_zsmul, smul_smul, ← pow_add, ps3b_res_comp]
    try rfl
  rw [expand]
  refine Finset.sum_involution (fun a _ => ps3bG p a) ?_ ?_ ?_ ?_
  · intro a _
    have hτ := ps3b_fin_eq p σ a
    have key := ps3b_R_eq P U b (cechInter U σ) _ _ hτ (ps3b_le U p σ a)
      (ps3b_le U p σ (ps3bG p a))
    unfold ps3bT
    rw [key, ← add_smul, ps3bG_sign, zero_smul]
  · intro a _ _
    exact ps3bG_ne p a
  · intro a _
    exact Finset.mem_univ _
  · intro a _
    exact ps3bG_inv p a

theorem ps3b_dd {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) (p : ℕ) (b : CechCochain P U p) :
    cechD P U (p + 1) (cechD P U p b) = 0 := by
  funext σ
  exact ps3b_dd_pt P U p b σ

theorem ps3b_hb {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) (ω : ι) {n : ℕ} (τ : Fin (n + 1) → ι) :
    cechInter U τ ⊓ U ω ≤ cechInter U (Fin.cons ω τ) := by
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · exact inf_le_right
  · exact inf_le_left.trans (iInf_le (fun j => U (τ j)) j)

theorem ps3b_cons_comp {ι : Type v} {n : ℕ} (ω : ι) (σ : Fin (n + 2) → ι) (k : Fin (n + 2)) :
    (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ k).succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]

def ps3bB {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F 𝔘 (n + 1)) :
    CechCochain (restrictPush F (𝔘 ω)) 𝔘 n :=
  fun τ => (F.map (homOfLE (ps3b_hb 𝔘 ω τ)).op).hom (c (Fin.cons ω τ))

theorem ps3bYle {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (σ : Fin (n + 2) → ι) (k : Fin (n + 2)) :
    cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ k.succAbove)) :=
  (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)).trans (ps3b_hb 𝔘 ω (σ ∘ k.succAbove))

theorem ps3b_hom_pt {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F 𝔘 (n + 1))
    (hc : cechD F 𝔘 (n + 1) c = 0) (σ : Fin (n + 2) → ι) :
    cechMap (unitRestrictPush F (𝔘 ω)) 𝔘 (n + 1) c σ
      = cechD (restrictPush F (𝔘 ω)) 𝔘 n (ps3bB F 𝔘 ω n c) σ := by
  have hcτ : cechD F 𝔘 (n + 1) c (Fin.cons ω σ) = 0 := congrFun hc _
  have hAτ : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := ps3b_hb 𝔘 ω σ
  have E : ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ))
      • (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k)).op).hom
          (c ((Fin.cons ω σ) ∘ k.succAbove)) = 0 := hcτ
  rw [Fin.sum_univ_succ] at E
  have E2 := congrArg (F.map (homOfLE hAτ).op).hom E
  rw [map_add, map_sum, map_zero] at E2
  have T0 : (F.map (homOfLE hAτ).op).hom
      (((-1 : ℤ) ^ ((0 : Fin (n + 3)) : ℕ))
        • (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
          (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove)))
      = (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [map_zsmul, Fin.val_zero, pow_zero, one_smul, ps3b_res_comp]
    exact ps3b_R_eq F 𝔘 c _ _ _ (by funext i; simp) _ _
  have Tk : ∀ k : Fin (n + 2),
      (F.map (homOfLE hAτ).op).hom
        (((-1 : ℤ) ^ ((Fin.succ k : Fin (n + 3)) : ℕ))
          • (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ k))).op).hom
            (c ((Fin.cons ω σ) ∘ (Fin.succ k).succAbove)))
        = ((-1 : ℤ) ^ ((k : ℕ) + 1))
          • (F.map (homOfLE (ps3bYle 𝔘 ω σ k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    intro k
    rw [map_zsmul, ps3b_res_comp, Fin.val_succ]
    congr 1
    exact ps3b_R_eq F 𝔘 c _ _ _ (by rw [ps3b_cons_comp]) _ _
  have RHS : cechD (restrictPush F (𝔘 ω)) 𝔘 n (ps3bB F 𝔘 ω n c) σ
      = ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ)
          • (F.map (homOfLE (ps3bYle 𝔘 ω σ k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    unfold cechD
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    show (F.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
      ((F.map (homOfLE (ps3b_hb 𝔘 ω (σ ∘ k.succAbove))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))))
        = _
    rw [ps3b_res_comp]
  have sumneg : ∑ k : Fin (n + 2), ((-1 : ℤ) ^ ((k : ℕ) + 1))
          • (F.map (homOfLE (ps3bYle 𝔘 ω σ k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove)))
      = -∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ))
          • (F.map (homOfLE (ps3bYle 𝔘 ω σ k)).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pow_succ, mul_neg_one, neg_smul]
  rw [RHS]
  show (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) = _
  rw [T0] at E2
  simp only [Tk] at E2
  rw [sumneg] at E2
  rw [← sub_eq_add_neg] at E2
  exact sub_eq_zero.mp E2

theorem ps3b_int_frontier {X : TopCat.{u}} (U : Opens X) :
    interior (frontier (U : Set X)) = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hfr : y ∈ frontier (U : Set X) := interior_subset hy
  have hcl : y ∈ closure (U : Set X) := hfr.1
  obtain ⟨z, hzW, hzU⟩ := mem_closure_iff.1 hcl (interior (frontier (U : Set X))) isOpen_interior hy
  have hdisj := U.isOpen.inter_frontier_eq
  have hz : z ∈ (U : Set X) ∩ frontier (U : Set X) := ⟨hzU, interior_subset hzW⟩
  rw [hdisj] at hz
  exact hz

abbrev ps3bGp {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) :
    TopCat.Presheaf AddCommGrpCat.{u} X :=
  (pushRestrict F U).1

noncomputable abbrev ps3bCp {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) :
    TopCat.Presheaf AddCommGrpCat.{u} X :=
  (cokernel (unitPushRestrict F U)).1

theorem ps3b_G_stalk_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hcl : x ∉ closure (U : Set X))
    (g : ↑(TopCat.Presheaf.stalk (ps3bGp F U) x)) : g = 0 := by
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (ps3bGp F U) g
  have hopen : IsOpen ((V : Set X) ∩ (closure (U : Set X))ᶜ) :=
    V.isOpen.inter isClosed_closure.isOpen_compl
  let W : Opens X := ⟨(V : Set X) ∩ (closure (U : Set X))ᶜ, hopen⟩
  have hxW : x ∈ W := ⟨hxV, hcl⟩
  have hWV : W ≤ V := fun y hy => hy.1
  have hWU : W ⊓ U = ⊥ := by
    ext y
    constructor
    · rintro ⟨hyW, hyU⟩
      exact absurd (subset_closure hyU) hyW.2
    · intro hy
      exact absurd hy (by simp)
  have hsub : Subsingleton ((ps3bGp F U).obj (op W)) := by
    show Subsingleton (F.1.obj (op (W ⊓ U)))
    rw [hWU]
    exact AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEmpty F).isZero
  have h2 := TopCat.Presheaf.germ_res (ps3bGp F U) (homOfLE hWV) x hxW
  have h3 : ((ps3bGp F U).map (homOfLE hWV).op).hom s = 0 :=
    @Subsingleton.elim _ hsub _ _
  have h4 : (TopCat.Presheaf.germ (ps3bGp F U) V x hxV).hom s
      = (TopCat.Presheaf.germ (ps3bGp F U) W x hxW).hom
          (((ps3bGp F U).map (homOfLE hWV).op).hom s) := by
    rw [← h2]
    rfl
  rw [h4, h3, map_zero]

theorem ps3b_eta_surj {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hU : x ∈ U) (g : ↑(TopCat.Presheaf.stalk (ps3bGp F U) x)) :
    ∃ f : ↑(TopCat.Presheaf.stalk F.1 x),
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).hom).hom f = g := by
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (ps3bGp F U) g
  have hxW : x ∈ V ⊓ U := ⟨hxV, hU⟩
  have hWV : V ⊓ U ≤ V := inf_le_left
  refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x hxW s, ?_⟩
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hxW (unitPushRestrict F U).hom
  have h2 := TopCat.Presheaf.germ_res (ps3bGp F U) (homOfLE hWV) x hxW
  refine Eq.trans (congrArg (fun φ => φ.hom s) h1) ?_
  show (TopCat.Presheaf.germ (ps3bGp F U) (V ⊓ U) x hxW).hom
      (((unitPushRestrict F U).hom.app (op (V ⊓ U))).hom s)
        = (TopCat.Presheaf.germ (ps3bGp F U) V x hxV).hom s
  rw [← h2]
  rfl

theorem ps3b_stalk_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X) (hx : x ∉ frontier (U : Set X)) :
    IsZero (TopCat.Presheaf.stalk (ps3bCp F U) x) := by
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks
    (cokernel.π (unitPushRestrict F U)).hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi (cokernel.π (unitPushRestrict F U))).mpr inferInstance) x
  have hcomp : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 := by
    have := congrArg (fun φ => φ.hom) (cokernel.condition (unitPushRestrict F U))
    exact this
  have hzeroW : ∀ (W : Opens X) (f : F.1.obj (op W)),
      ((cokernel.π (unitPushRestrict F U)).hom.app (op W)).hom
        (((unitPushRestrict F U).hom.app (op W)).hom f) = 0 := by
    intro W f
    have h := congrArg (fun φ : F.1 ⟶ ps3bCp F U => (φ.app (op W)).hom f) hcomp
    exact h
  have hz : ∀ (W : Opens X) (hxW : x ∈ W) (f : F.1.obj (op W)),
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (cokernel.π (unitPushRestrict F U)).hom).hom
        (((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).hom).hom
          ((TopCat.Presheaf.germ F.1 W x hxW).hom f)) = 0 := by
    intro W hxW f
    have e1 : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).hom).hom
        ((TopCat.Presheaf.germ F.1 W x hxW).hom f)
          = (TopCat.Presheaf.germ (ps3bGp F U) W x hxW).hom ((unitPushRestrict F U).hom.app (op W) |>.hom f) :=
      congrArg (fun φ => φ.hom f) (TopCat.Presheaf.stalkFunctor_map_germ W x hxW (unitPushRestrict F U).hom)
    have e2 : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (cokernel.π (unitPushRestrict F U)).hom).hom
        ((TopCat.Presheaf.germ (ps3bGp F U) W x hxW).hom (((unitPushRestrict F U).hom.app (op W)).hom f))
          = (TopCat.Presheaf.germ (ps3bCp F U) W x hxW).hom
              (((cokernel.π (unitPushRestrict F U)).hom.app (op W)).hom
                (((unitPushRestrict F U).hom.app (op W)).hom f)) :=
      congrArg (fun φ => φ.hom (((unitPushRestrict F U).hom.app (op W)).hom f))
        (TopCat.Presheaf.stalkFunctor_map_germ W x hxW (cokernel.π (unitPushRestrict F U)).hom)
    rw [e1, e2, hzeroW]
    exact map_zero _
  have key : ∀ a : ↑(TopCat.Presheaf.stalk (ps3bCp F U) x), a = 0 := by
    intro a
    obtain ⟨g, hg⟩ := hsurj a
    by_cases hU : x ∈ U
    · obtain ⟨f, hf⟩ := ps3b_eta_surj F U x hU g
      obtain ⟨W, hxW, f0, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 f
      rw [← hg, ← hf]
      exact hz W hxW f0
    · have hcl : x ∉ closure (U : Set X) := by
        intro hc
        apply hx
        show x ∈ closure (U : Set X) \ interior (U : Set X)
        refine ⟨hc, ?_⟩
        rw [U.isOpen.interior_eq]
        exact hU
      rw [← hg, ps3b_G_stalk_zero F U x hcl g]
      exact map_zero _
  haveI : Subsingleton ↑(TopCat.Presheaf.stalk (ps3bCp F U) x) :=
    ⟨fun a b => (key a).trans (key b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

theorem ps3b_stepB {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1))
    (hc : cechD F.1 𝔘 (n + 1) c = 0) :
    Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1))
      = 0 := by
  have heq : cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
      = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (ps3bB F.1 𝔘 ω n c) :=
    funext (ps3b_hom_pt F.1 𝔘 ω n c hc)
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [heq]
    exact ps3b_dd (pushRestrict F (𝔘 ω)).1 𝔘 n (ps3bB F.1 𝔘 ω n c)
  have key := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
  rw [← key]
  have gen : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (h' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0),
      c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (ps3bB F.1 𝔘 ω n c) →
      κ.map (pushRestrict F (𝔘 ω)) c' h' = 0 := by
    rintro c' h' rfl
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) (ps3bB F.1 𝔘 ω n c)
      (ps3b_dd (pushRestrict F (𝔘 ω)).1 𝔘 n (ps3bB F.1 𝔘 ω n c))
  exact gen _ hc' heq

theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimNW ι 𝔘 _ κ F hLeray ω
  have hcok : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hdimNW (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (ps3b_int_frontier (𝔘 ω))
      (cokernel (unitPushRestrict F (𝔘 ω))) (fun x hx => ps3b_stalk_zero F (𝔘 ω) x hx)
  have hker : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 1 + 1)) :=
    hdim (kernel (unitPushRestrict F (𝔘 ω)))
  have hsurj := fun x => ps3b_surj (unitPushRestrict F (𝔘 ω)) (n + 1) hcok hker x
  refine ⟨fun a b => ?_⟩
  obtain ⟨ya, hya⟩ := hsurj a
  obtain ⟨yb, hyb⟩ := hsurj b
  have hzero : ∀ y : Sheaf.H F (n + 1),
      Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro y
    obtain ⟨c, hc, rfl⟩ := hLeray y
    exact ps3b_stepB 𝔘 n κ F ω c hc
  rw [← hya, ← hyb, hzero, hzero]
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
