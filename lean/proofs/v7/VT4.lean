import Mathlib

/-! Platform v7 test (true-record framing, xhigh), team run VT4 on v7.1 (checkpoints; the goal must be sketched before it is checkpointed): assembled final proof of the full goal from scratch (no pilot lemmas).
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

namespace N5
theorem exact_kernel_factor : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (w : kernel.ι f ≫ Abelian.factorThruImage f = 0), (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) w).Exact := by
  intro X F G f w
  have hk' : ∀ {W' : TopCat.Sheaf AddCommGrpCat.{u} X} (k : W' ⟶ F), k ≫ Abelian.factorThruImage f = 0 → k ≫ f = 0 := by
    intro W' k hk
    rw [← Abelian.image.fac f, ← Category.assoc, hk, zero_comp]
  have hlim : IsLimit (KernelFork.ofι (kernel.ι f) w) :=
    KernelFork.IsLimit.ofι (kernel.ι f) w (fun k hk => kernel.lift f k (hk' k hk))
      (fun k hk => kernel.lift_ι _ _ _)
      (fun k hk m hm => (cancel_mono (kernel.ι f)).1 (by rw [kernel.lift_ι]; exact hm))
  exact ShortComplex.exact_of_f_is_kernel _ hlim
end N5
theorem exact_kernel_factor : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G)
    (w : kernel.ι f ≫ Abelian.factorThruImage f = 0),
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) w).Exact
  := @N5.exact_kernel_factor
namespace N1





theorem surj_unit : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1)) → ∀ y : Sheaf.H (pushRestrict F U) (n + 1), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = y := by
  intro X _ n F U hK hQ y
  set f := unitPushRestrict F U with hf
  have w1 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, kernel.condition, zero_comp]
  have w2 : Abelian.image.ι f ≫ cokernel.π f = 0 := kernel.condition (cokernel.π f)
  have hS1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) w1).ShortExact :=
    ShortComplex.ShortExact.mk' (exact_kernel_factor f w1) inferInstance inferInstance
  have hS2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) w2).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  obtain ⟨x1, hx1⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 y (hQ.elim _ _)
  obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 x1 rfl ((hK (kernel f)).elim _ _)
  refine ⟨x2, ?_⟩
  rw [← hx1, ← hx2, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
end N1
theorem surj_unit : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1)) →
    ∀ y : Sheaf.H (pushRestrict F U) (n + 1),
      ∃ x : Sheaf.H F (n + 1),
        Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero (n + 1)) = y
  := @N1.surj_unit
namespace N2
theorem vt4_mm {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x) =
      (F.map (homOfLE (hAB.trans hBC)).op).hom x := by
  rw [show (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x) =
      ((F.map (homOfLE hBC).op ≫ F.map (homOfLE hAB).op).hom x) from rfl, ← F.map_comp]
  rfl

theorem vt4_cic {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) {m : ℕ} (σ : Fin (m + 1) → ι) (ω : ι) :
    cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := by
  unfold cechInter
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact inf_le_right
  | succ i => simp only [Fin.cons_succ]; exact inf_le_left.trans (iInf_le (fun j => 𝔘 (σ j)) i)

theorem vt4_cons_succAbove {α : Type*} {m : ℕ} (ω : α) (σ : Fin (m + 1) → α) (j : Fin (m + 1)) :
    (Fin.cons ω σ : Fin (m + 2) → α) ∘ (Fin.succ j).succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [Fin.succAbove]
  | succ i => simp [Fin.succ_succAbove_succ]

theorem vt4_congr {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (c : CechCochain F 𝔘 p) {A : Opens X} (τ τ' : Fin (p + 1) → ι)
    (e : τ = τ') (h : A ≤ cechInter 𝔘 τ) (h' : A ≤ cechInter 𝔘 τ') :
    (F.map (homOfLE h).op).hom (c τ) = (F.map (homOfLE h').op).hom (c τ') := by
  subst e
  rfl

theorem vt4_nat {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G)
    {A B : Opens X} (h : A ≤ B) (y : F.obj (op B)) :
    (f.app (op A)).hom ((F.map (homOfLE h).op).hom y) =
      (G.map (homOfLE h).op).hom ((f.app (op B)).hom y) :=
  congrArg (fun φ => φ.hom y) (f.naturality (homOfLE h).op)

theorem vt4_cechD_nat {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p) :
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vt4_nat]

theorem vt4_cechMap_zero {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) : cechMap f 𝔘 p 0 = 0 := by
  funext σ
  simp only [cechMap]
  exact map_zero _

theorem vt4_alt {M : Type*} [AddCommGroup M] {N : ℕ} (a : Fin N → M) (x : M)
    (h : x + ∑ j : Fin N, ((-1 : ℤ) ^ ((Fin.succ j : Fin (N + 1)) : ℕ)) • a j = 0) :
    x = ∑ j : Fin N, ((-1 : ℤ) ^ (j : ℕ)) • a j := by
  have e : ∑ j : Fin N, ((-1 : ℤ) ^ ((Fin.succ j : Fin (N + 1)) : ℕ)) • a j =
      -∑ j : Fin N, ((-1 : ℤ) ^ (j : ℕ)) • a j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  rw [e, add_neg_eq_zero] at h
  exact h

theorem vt4_key {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (n : ℕ) (ω : ι)
    (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0)
    (b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n)
    (hb : ∀ τ : Fin (n + 1) → ι, b τ = (F.1.map (homOfLE (vt4_cic 𝔘 τ ω)).op).hom (c (Fin.cons ω τ))) :
    cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  funext σ
  have h := congrArg (fun φ => φ (Fin.cons ω σ)) hc
  simp only [cechD, Pi.zero_apply] at h
  rw [Fin.sum_univ_succ] at h
  have h2 := congrArg (fun y => (F.1.map (homOfLE (vt4_cic 𝔘 σ ω)).op).hom y) h
  simp only [map_add, map_sum, map_zsmul, Fin.val_zero, pow_zero, one_smul] at h2
  have hz : (F.1.map (homOfLE (vt4_cic 𝔘 σ ω)).op).hom
      ((0 : CechCochain F.1 𝔘 (n + 2)) (Fin.cons ω σ)) = 0 := map_zero _
  rw [hz] at h2
  have t0 : (F.1.map (homOfLE (vt4_cic 𝔘 σ ω)).op).hom
      ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
        (c (Fin.cons ω σ ∘ (0 : Fin (n + 2 + 1)).succAbove))) =
      (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [vt4_mm]
    exact vt4_congr F.1 𝔘 c _ _ (by funext i; simp [Fin.succAbove_zero]) _ _
  have tj : ∀ j : Fin (n + 2),
      (F.1.map (homOfLE (vt4_cic 𝔘 σ ω)).op).hom
        ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j))).op).hom
          (c (Fin.cons ω σ ∘ (Fin.succ j).succAbove))) =
      (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom
        ((F.1.map (homOfLE (vt4_cic 𝔘 (σ ∘ j.succAbove) ω)).op).hom
          (c (Fin.cons ω (σ ∘ j.succAbove)))) := by
    intro j
    rw [vt4_mm, vt4_mm]
    exact vt4_congr F.1 𝔘 c _ _ (vt4_cons_succAbove ω σ j) _ _
  have hR : cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b σ =
      ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom
          ((F.1.map (homOfLE (vt4_cic 𝔘 (σ ∘ j.succAbove) ω)).op).hom
            (c (Fin.cons ω (σ ∘ j.succAbove)))) := by
    simp only [cechD]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb]
    rfl
  rw [hR]
  rw [t0] at h2
  simp only [tj] at h2
  exact vt4_alt _ _ h2

theorem unit_kills_top : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ n ι 𝔘 κ F hLeray ω x
  obtain ⟨c, hc, rfl⟩ := hLeray x
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [vt4_cechD_nat, hc, vt4_cechMap_zero]
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
  obtain ⟨b, hb⟩ : ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      ∀ τ : Fin (n + 1) → ι, b τ = (F.1.map (homOfLE (vt4_cic 𝔘 τ ω)).op).hom (c (Fin.cons ω τ)) :=
    ⟨fun τ => (F.1.map (homOfLE (vt4_cic 𝔘 τ ω)).op).hom (c (Fin.cons ω τ)), fun τ => rfl⟩
  have key := vt4_key F 𝔘 n ω c hc b hb
  have gen : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (hc'' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0),
      c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) c' hc'' = 0 := by
    rintro c' hc'' rfl
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b _
  exact gen _ _ key
end N2
theorem unit_kills_top : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X),
    (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι) (x : Sheaf.H F (n + 1)),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N2.unit_kills_top
namespace N3
theorem frontier_open_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  constructor
  · intro hx
    exfalso
    have hxf : x ∈ frontier (U : Set X) := interior_subset hx
    have hxc : x ∈ closure (U : Set X) := hxf.1
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hxc _ isOpen_interior hx
    have hyf : y ∈ frontier (U : Set X) := interior_subset hyV
    apply hyf.2
    rw [U.isOpen.interior_eq]
    exact hyU
  · intro h
    simp at h
end N3
theorem frontier_open_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (frontier (U : Set X)) = ∅
  := @N3.frontier_open_interior_empty
namespace N4
theorem stalk_coker_unit_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  let R : TopCat.Presheaf AddCommGrpCat.{u} X := (pushRestrict F U).1
  let P : TopCat.Presheaf AddCommGrpCat.{u} X := F.1
  have hloc : TopCat.Presheaf.IsLocallySurjective (cokernel.π (unitPushRestrict F U)).hom :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} (J := Opens.grothendieckTopology X) (cokernel.π (unitPushRestrict F U))).2 inferInstance
  have hsurjπ := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).1 hloc x
  have hcomp : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
    congrArg (fun φ => φ.hom) (cokernel.condition (unitPushRestrict F U))
  have hzero_map : ∀ g, (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (cokernel.π (unitPushRestrict F U)).hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).hom g) = 0 := by
    intro g
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hcomp, Functor.map_zero]
    exact rfl
  have hηsurj : ∀ hxU : x ∈ U,
      Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).hom) := by
    intro hxU t
    obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq R t
    have hWU : x ∈ W ⊓ U := show x ∈ (W : Set X) ∩ (U : Set X) from ⟨hW, hxU⟩
    refine ⟨TopCat.Presheaf.germ P (W ⊓ U) x hWU s, ?_⟩
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (W ⊓ U) x hWU (unitPushRestrict F U).hom s).trans
      (TopCat.Presheaf.germ_res_apply R (homOfLE (inf_le_left : W ⊓ U ≤ W)) x hWU s)
  have hzeroR : ∀ (W : Opens X) (hW : x ∈ W) (s : R.obj (op W)), x ∉ closure (U : Set X) →
      (ConcreteCategory.hom (TopCat.Presheaf.germ R W x hW)) s = 0 := by
    intro W hW s hxc
    let V : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    have hxV : x ∈ V := hxc
    have hW'x : x ∈ W ⊓ V := show x ∈ (W : Set X) ∩ (V : Set X) from ⟨hW, hxV⟩
    have hi : W ⊓ V ≤ W := inf_le_left
    have hsub : (W ⊓ V) ⊓ U = ⊥ := by
      ext y
      simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, hyV⟩ hyU
      exact (hyV : y ∉ closure (U : Set X)) (subset_closure hyU)
    have hterm := TopCat.Sheaf.isTerminalOfEqEmpty F hsub
    have hz : IsZero (F.1.obj (op ((W ⊓ V) ⊓ U))) := hterm.isZero
    have hsubs : Subsingleton (F.1.obj (op ((W ⊓ V) ⊓ U))) := AddCommGrpCat.isZero_iff_subsingleton.mp hz
    have h0 : (ConcreteCategory.hom (R.map (homOfLE hi).op)) s = 0 :=
      @Subsingleton.elim (F.1.obj (op ((W ⊓ V) ⊓ U))) hsubs _ _
    rw [← TopCat.Presheaf.germ_res_apply R (homOfLE hi) x hW'x s, h0, map_zero]
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  refine ⟨fun a b => ?_⟩
  obtain ⟨g, rfl⟩ := hsurjπ a
  obtain ⟨g', rfl⟩ := hsurjπ b
  by_cases hxU : x ∈ U
  · obtain ⟨h, rfl⟩ := hηsurj hxU g
    obtain ⟨h', rfl⟩ := hηsurj hxU g'
    rw [hzero_map h, hzero_map h']
  · have hxc : x ∉ closure (U : Set X) := fun hc => hx ⟨hc, fun hi => hxU (interior_subset hi)⟩
    obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq R g
    obtain ⟨W', hW', s', rfl⟩ := TopCat.Presheaf.exists_germ_eq R g'
    rw [hzeroR W hW s hxc, hzeroR W' hW' s' hxc]
end N4
theorem stalk_coker_unit_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X), x ∉ frontier (U : Set X) →
    IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N4.stalk_coker_unit_zero
namespace N0

























theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hK hdimNW ι 𝔘 hcov κ F hLeray ω
  have hQ : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hdimNW (frontier (𝔘 ω : Set X)) isClosed_frontier (frontier_open_interior_empty (𝔘 ω))
      (cokernel (unitPushRestrict F (𝔘 ω))) (stalk_coker_unit_zero F (𝔘 ω))
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := surj_unit n F (𝔘 ω) hK hQ a
  obtain ⟨x', rfl⟩ := surj_unit n F (𝔘 ω) hK hQ b
  rw [unit_kills_top n 𝔘 κ F hLeray ω x, unit_kills_top n 𝔘 κ F hLeray ω x']
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
