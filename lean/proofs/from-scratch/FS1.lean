import Mathlib

/-! Framing experiment, wave 1, solo run FS1: assembled final proof of the full goal from scratch (no pilot lemmas).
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
open CategoryTheory Limits Opposite



/-- Step A, general form: surjectivity of composition with `mk₀ f` on `Ext^m(Z, -)`. -/
theorem stepA_aux {C : Type*} [Category C] [Abelian C] [HasExt C] {A B Z : C} (f : A ⟶ B) (m : ℕ)
    (hK : Subsingleton (Abelian.Ext Z (kernel f) (m + 1)))
    (hC : Subsingleton (Abelian.Ext Z (cokernel f) m))
    (y : Abelian.Ext Z B m) :
    ∃ x : Abelian.Ext Z A m, x.comp (Abelian.Ext.mk₀ f) (add_zero m) = y := by
  have hfac : Abelian.factorThruImage f ≫ Abelian.image.ι f = f := Abelian.image.fac f
  have hz1 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    apply (cancel_mono (Abelian.image.ι f)).1
    rw [Category.assoc, hfac, kernel.condition, zero_comp]
  have hz2 : Abelian.image.ι f ≫ cokernel.π f = 0 := kernel.condition (cokernel.π f)
  have hlim : IsLimit (KernelFork.ofι (kernel.ι f) hz1) :=
    KernelFork.IsLimit.ofι (kernel.ι f) hz1
      (fun g' eq' => kernel.lift f g' (by rw [← hfac, ← Category.assoc, eq', zero_comp]))
      (fun g' eq' => kernel.lift_ι f g' _)
      (fun g' eq' m hm => (cancel_mono (kernel.ι f)).1 (by rw [hm, kernel.lift_ι]))
  have hS1e : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz1).Exact :=
    ShortComplex.exact_of_f_is_kernel _ hlim
  have hS2e : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) hz2).Exact :=
    ShortComplex.exact_kernel (cokernel.π f)
  have hS1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz1).ShortExact :=
    ShortComplex.ShortExact.mk' hS1e inferInstance inferInstance
  have hS2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) hz2).ShortExact :=
    ShortComplex.ShortExact.mk' hS2e inferInstance inferInstance
  have hy0 : y.comp (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero m) = 0 :=
    @Subsingleton.elim _ hC _ _
  obtain ⟨y1, hy1⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS2 y hy0
  have hy1' : y1.comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) = y := hy1
  obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS1 y1 rfl
    (@Subsingleton.elim _ hK _ _)
  have hx2' : x2.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero m) = y1 := hx2
  refine ⟨x2, ?_⟩
  calc x2.comp (Abelian.Ext.mk₀ f) (add_zero m)
      = x2.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f ≫ Abelian.image.ι f)) (add_zero m) := by
          rw [hfac]
    _ = (x2.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero m)).comp
          (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) := by
          rw [Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀] <;> rfl
    _ = y1.comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) := by rw [hx2']
    _ = y := hy1'

/-- Pushing a Čech cochain along a morphism of presheaves commutes with the Čech differential. -/
theorem cechD_cechMap {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p) :
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  have hnat : ∀ {V W : (Opens X)ᵒᵖ} (h : V ⟶ W) (x : F.obj V),
      (G.map h).hom ((f.app V).hom x) = (f.app W).hom ((F.map h).hom x) :=
    fun h x => (ConcreteCategory.congr_hom (f.naturality h) x).symm
  funext τ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hnat]

theorem cechInter_cons_ge {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {m : ℕ}
    (σ : Fin (m + 1) → ι) : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := by
  unfold cechInter
  refine le_iInf fun k => ?_
  cases k using Fin.cases with
  | zero => exact inf_le_right
  | succ j => exact inf_le_left.trans (iInf_le _ j)

theorem cech_transport {X : TopCat.{u}} {ι : Type v} {𝔘 : ι → Opens X} {m : ℕ}
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (c : CechCochain F 𝔘 m) {s s' : Fin (m + 1) → ι}
    (h : s = s') {W : Opens X} (h1 : W ≤ cechInter 𝔘 s) (h2 : W ≤ cechInter 𝔘 s') :
    (F.map (homOfLE h1).op).hom (c s) = (F.map (homOfLE h2).op).hom (c s') := by
  subst h
  rfl

theorem presheaf_restrict_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    {A B C : Opens X} (hAB : A ≤ B) (hBC : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x)
      = (F.map (homOfLE (hAB.trans hBC)).op).hom x := by
  calc (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x)
      = (F.map (homOfLE hBC).op ≫ F.map (homOfLE hAB).op).hom x := rfl
    _ = (F.map ((homOfLE hBC).op ≫ (homOfLE hAB).op)).hom x := by rw [F.map_comp]
    _ = (F.map (homOfLE (hAB.trans hBC)).op).hom x := by
          rw [Subsingleton.elim ((homOfLE hBC).op ≫ (homOfLE hAB).op) (homOfLE (hAB.trans hBC)).op]

theorem pushRestrict_map_eq {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    {A B : Opens X} (h : A ≤ B) (x : F.1.obj (op (B ⊓ U))) :
    ((pushRestrict F U).1.map (homOfLE h).op).hom x
      = (F.1.map (homOfLE (inf_le_inf_right U h)).op).hom x := rfl

theorem cech_coboundary {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (ω : ι)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (c : CechCochain F.1 𝔘 (n + 1))
    (hc : cechD F.1 𝔘 (n + 1) c = 0) :
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  refine ⟨fun σ => (F.1.map (homOfLE (cechInter_cons_ge 𝔘 ω σ)).op).hom (c (Fin.cons ω σ)), ?_⟩
  funext τ
  have hρ : cechD F.1 𝔘 (n + 1) c (Fin.cons ω τ) = 0 := congrFun hc _
  have hW : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := cechInter_cons_ge 𝔘 ω τ
  have e0 : Fin.cons ω τ ∘ (0 : Fin (n + 3)).succAbove = τ := by
    funext i
    simp [Fin.succAbove_zero]
  have ej : ∀ j : Fin (n + 2), Fin.cons ω τ ∘ (Fin.succ j).succAbove
      = Fin.cons ω (τ ∘ j.succAbove) := by
    intro j
    funext i
    cases i using Fin.cases with
    | zero => simp [Fin.succAbove_of_castSucc_lt]
    | succ i => simp [Fin.succ_succAbove_succ]
  have hWj : ∀ j : Fin (n + 2), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (τ ∘ j.succAbove)) :=
    fun j => (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ j)).trans (cechInter_cons_ge 𝔘 ω _)
  have T0 := cech_transport F.1 c e0 (hW.trans (cechInter_le 𝔘 (Fin.cons ω τ) 0)) inf_le_left
  have Tj : ∀ j : Fin (n + 2), (F.1.map (homOfLE (hW.trans (cechInter_le 𝔘 (Fin.cons ω τ) (Fin.succ j)))).op).hom
      (c (Fin.cons ω τ ∘ (Fin.succ j).succAbove))
      = (F.1.map (homOfLE (hWj j)).op).hom (c (Fin.cons ω (τ ∘ j.succAbove))) :=
    fun j => cech_transport F.1 c (ej j) _ (hWj j)
  have claimA := congrArg (F.1.map (homOfLE hW).op).hom hρ
  simp only [cechD, map_sum, map_zsmul, map_zero, presheaf_restrict_comp] at claimA
  rw [Fin.sum_univ_succ] at claimA
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ] at claimA
  rw [T0] at claimA
  simp only [Tj] at claimA
  have hRHS : ∀ j : Fin (n + 2), (pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 τ j)).op = 
      (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ j))).op) := fun _ => rfl
  have hR : ∀ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 τ j)).op).hom
        ((F.1.map (homOfLE (cechInter_cons_ge 𝔘 ω (τ ∘ j.succAbove))).op).hom
          (c (Fin.cons ω (τ ∘ j.succAbove))))
      = ((-1 : ℤ) ^ (j : ℕ)) • (F.1.map (homOfLE (hWj j)).op).hom
          (c (Fin.cons ω (τ ∘ j.succAbove))) := by
    intro j
    rw [pushRestrict_map_eq, presheaf_restrict_comp]
    rfl
  have hneg : ∀ j : Fin (n + 2), ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
      (F.1.map (homOfLE (hWj j)).op).hom (c (Fin.cons ω (τ ∘ j.succAbove)))
      = -(((-1 : ℤ) ^ (j : ℕ)) • (F.1.map (homOfLE (hWj j)).op).hom
          (c (Fin.cons ω (τ ∘ j.succAbove)))) := by
    intro j
    rw [pow_succ, mul_neg_one, neg_smul]
  simp only [cechMap, cechD, unitPushRestrict, unitRestrictPush]
  simp only [hR]
  simp only [hneg, Finset.sum_neg_distrib] at claimA
  exact add_neg_eq_zero.mp claimA

/-- Restriction from `W ⊓ U` up to `W` is surjective when `W ≤ U`. -/
theorem restr_surj_le {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {W U : Opens X}
    (hW : W ≤ U) (g : F.obj (op (W ⊓ U))) :
    ∃ t : F.obj (op W), (F.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op).hom t = g := by
  refine ⟨(F.map (homOfLE (le_inf le_rfl hW : W ≤ W ⊓ U)).op).hom g, ?_⟩
  rw [presheaf_restrict_comp]
  have h1 : (homOfLE ((inf_le_left : W ⊓ U ≤ W).trans (le_inf le_rfl hW : W ≤ W ⊓ U)) :
      W ⊓ U ⟶ W ⊓ U).op = 𝟙 (op (W ⊓ U)) := Subsingleton.elim _ _
  rw [h1, F.map_id]
  rfl

/-- The cokernel projection kills sections of the pushforward over opens inside `U`. -/
theorem push_coker_zero_of_le {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U W : Opens X)
    (hW : W ≤ U) (g : (pushRestrict F U).1.obj (op W)) :
    ConcreteCategory.hom ((cokernel.π (unitPushRestrict F U)).hom.app (op W)) g = 0 := by
  obtain ⟨t, ht⟩ := restr_surj_le F.1 hW g
  have hc : ((unitPushRestrict F U) ≫ cokernel.π (unitPushRestrict F U)).hom
      = (0 : F ⟶ cokernel (unitPushRestrict F U)).hom :=
    congrArg (fun φ => φ.hom) (cokernel.condition (unitPushRestrict F U))
  have h2 := congrArg (fun φ : F.1 ⟶ (cokernel (unitPushRestrict F U)).1 =>
    ConcreteCategory.hom (φ.app (op W)) t) hc
  have h3 : ConcreteCategory.hom ((cokernel.π (unitPushRestrict F U)).hom.app (op W))
      (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op W)) t) = 0 := by
    exact h2.trans (by simp)
  rw [← ht]
  exact h3

/-- Sections of `j_*(F|_U)` over an open set disjoint from `U` vanish. -/
theorem push_sec_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U W : Opens X)
    (h : W ⊓ U = ⊥) (g : (pushRestrict F U).1.obj (op W)) : g = 0 := by
  have hz : IsZero (F.1.obj (op (W ⊓ U))) := (TopCat.Sheaf.isTerminalOfEqEmpty F h).isZero
  have hss : Subsingleton ((pushRestrict F U).1.obj (op W)) :=
    AddCommGrpCat.subsingleton_of_isZero hz
  exact Subsingleton.elim _ _

/-- Stalks of the sheaf cokernel of the unit vanish off the frontier of `U`. -/
theorem coker_stalk_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) :
    ∀ x ∉ frontier (U : Set X),
      IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro x hx
  have hsheaf := (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
    (cokernel.π (unitPushRestrict F U))).mpr inferInstance
  have hloc' := (TopCat.Presheaf.isLocallySurjective_iff (cokernel.π (unitPushRestrict F U)).hom).mp hsheaf
  let O : Opens X := ⟨interior (U : Set X)ᶜ, isOpen_interior⟩
  have hsplit : x ∈ U ∨ x ∈ O := by
    by_cases hxU : x ∈ (U : Set X)
    · exact Or.inl hxU
    · refine Or.inr ?_
      show x ∈ interior (U : Set X)ᶜ
      rw [interior_compl]
      intro hcl
      exact hx ⟨hcl, fun hint => hxU (interior_subset hint)⟩
  have hOU : O ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨h1, h2⟩
    exact absurd h2 (interior_subset h1)
  have key : ∀ (V : Opens X) (t : ToType ((cokernel (unitPushRestrict F U)).1.obj (op V)))
      (hxV : x ∈ V),
      ((TopCat.Presheaf.germ (cokernel (unitPushRestrict F U)).1 V x hxV)).hom t = 0 := by
    intro V t hxV
    obtain ⟨W, hWV, ⟨s, hs⟩, hxW⟩ := hloc' V t x hxV
    have hs2 : ((cokernel (unitPushRestrict F U)).1.map (homOfLE hWV).op).hom t
        = ((cokernel.π (unitPushRestrict F U)).hom.app (op W)).hom s := by
      rw [hs]; rfl
    have hgen : ∀ (W' : Opens X) (h1 : W' ≤ W),
        (∀ g : (pushRestrict F U).1.obj (op W'),
          ((cokernel.π (unitPushRestrict F U)).hom.app (op W')).hom g = 0) →
        ((cokernel (unitPushRestrict F U)).1.map (homOfLE (h1.trans hWV)).op).hom t = 0 := by
      intro W' h1 hz
      rw [← presheaf_restrict_comp _ h1 hWV t, hs2]
      have key2 : ((cokernel.π (unitPushRestrict F U)).hom.app (op W')).hom
          (((pushRestrict F U).1.map (homOfLE h1).op).hom s)
          = ((cokernel (unitPushRestrict F U)).1.map (homOfLE h1).op).hom
            (((cokernel.π (unitPushRestrict F U)).hom.app (op W)).hom s) :=
        ConcreteCategory.congr_hom ((cokernel.π (unitPushRestrict F U)).hom.naturality (homOfLE h1).op) s
      rw [← key2]
      exact hz _
    rcases hsplit with hxU | hxO
    · have hxWU : x ∈ W ⊓ U := ⟨hxW, hxU⟩
      have hz := hgen (W ⊓ U) inf_le_left (fun g => push_coker_zero_of_le F U (W ⊓ U) inf_le_right g)
      calc ((TopCat.Presheaf.germ (cokernel (unitPushRestrict F U)).1 V x hxV)).hom t
          = ((TopCat.Presheaf.germ (cokernel (unitPushRestrict F U)).1 (W ⊓ U) x hxWU)).hom
              (((cokernel (unitPushRestrict F U)).1.map (homOfLE (inf_le_left.trans hWV)).op).hom t) :=
            (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
        _ = 0 := by rw [hz, map_zero]
    · have hWOU : (W ⊓ O) ⊓ U = ⊥ := by
        rw [eq_bot_iff]
        exact (inf_le_inf_right U inf_le_right).trans hOU.le
      have hxWO : x ∈ W ⊓ O := ⟨hxW, hxO⟩
      have hz := hgen (W ⊓ O) inf_le_left
        (fun g => by rw [push_sec_zero F U (W ⊓ O) hWOU g]; exact map_zero _)
      calc ((TopCat.Presheaf.germ (cokernel (unitPushRestrict F U)).1 V x hxV)).hom t
          = ((TopCat.Presheaf.germ (cokernel (unitPushRestrict F U)).1 (W ⊓ O) x hxWO)).hom
              (((cokernel (unitPushRestrict F U)).1.map (homOfLE (inf_le_left.trans hWV)).op).hom t) :=
            (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
        _ = 0 := by rw [hz, map_zero]
  have h0 : ∀ a : ToType (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x), a = 0 := by
    intro a
    obtain ⟨V, hV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (cokernel (unitPushRestrict F U)).1 a
    rw [← hs]
    exact key V s hV
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

theorem top_cohomology_pushRestrict_eq_zero :
    ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
      (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
      (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
        (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
      ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n)
        (F : TopCat.Sheaf AddCommGrpCat.{u} X),
        (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) →
        ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hND ι 𝔘 hcov κ F hLeray ω
  have hK := hdim (kernel (unitPushRestrict F (𝔘 ω)))
  have hint : interior (frontier (𝔘 ω : Set X)) = ∅ := by
    rw [← frontier_compl]
    exact interior_frontier (𝔘 ω).isOpen.isClosed_compl
  have hC := hND (frontier (𝔘 ω : Set X)) isClosed_frontier hint
    (cokernel (unitPushRestrict F (𝔘 ω))) (coker_stalk_zero F (𝔘 ω))
  have key : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (h' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0),
      (∃ b, c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) →
      κ.map (pushRestrict F (𝔘 ω)) c' h' = 0 := by
    rintro c' h' ⟨b, rfl⟩
    exact κ.map_coboundary _ b _
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := stepA_aux (unitPushRestrict F (𝔘 ω)) (n + 1) hK hC y
    obtain ⟨c, hc, hcx⟩ := hLeray x
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [cechD_cechMap, hc]
      funext σ
      exact map_zero _
    have hmap := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
    rw [← hx, ← hcx, ← hmap]
    obtain ⟨b, hb⟩ := cech_coboundary 𝔘 n ω F c hc
    exact key _ hc' ⟨b, hb⟩
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
