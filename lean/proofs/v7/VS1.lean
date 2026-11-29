import Mathlib

/-! Platform v7 test (true-record framing, xhigh), solo run VS1 (checkpoints, no automatic re-routing): assembled final proof of the full goal from scratch (no pilot lemmas).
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

/-! Step A: general fact about Ext in an abelian category. -/

theorem kerι_factor_zero {C : Type*} [Category C] [Abelian C] {A B : C} (f : A ⟶ B) :
    kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
  rw [← cancel_mono (Abelian.image.ι f)]
  simp

noncomputable def isLimit_kernel_factorThruImage {C : Type*} [Category C] [Abelian C] {A B : C}
    (f : A ⟶ B) (w : kernel.ι f ≫ Abelian.factorThruImage f = 0) :
    IsLimit (KernelFork.ofι (kernel.ι f) w) := by
  have hz : ∀ s : KernelFork (Abelian.factorThruImage f), s.ι ≫ f = 0 := by
    intro s
    have hs := KernelFork.condition s
    have key : s.ι ≫ f = s.ι ≫ Abelian.factorThruImage f ≫ Abelian.image.ι f := by
      rw [Abelian.image.fac]
    rw [key, ← Category.assoc, hs, zero_comp]
  refine Fork.IsLimit.mk _ (fun s => kernel.lift f s.ι (hz s)) (fun s => ?_) (fun s m hm => ?_)
  · exact kernel.lift_ι _ _ _
  · rw [← cancel_mono (kernel.ι f), kernel.lift_ι]
    exact hm

theorem ses_ker_image {C : Type*} [Category C] [Abelian C] {A B : C} (f : A ⟶ B) :
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) (kerι_factor_zero f)).ShortExact := by
  have hex := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) (kerι_factor_zero f))
    (isLimit_kernel_factorThruImage f (kerι_factor_zero f))
  exact ShortComplex.ShortExact.mk' hex inferInstance inferInstance

theorem ses_image_coker {C : Type*} [Category C] [Abelian C] {A B : C} (f : A ⟶ B) :
    (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (by simp)).ShortExact := by
  have hex : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (by simp)).Exact :=
    (ShortComplex.exact_iff_exact_image_ι _).mp (ShortComplex.exact_cokernel f)
  exact ShortComplex.ShortExact.mk' hex inferInstance inferInstance

theorem ext_comp_mk₀_factor {C : Type*} [Category C] [Abelian C] [HasExt C]
    {Z A I B : C} (e : A ⟶ I) (i : I ⟶ B) (k : ℕ) (x : Abelian.Ext Z A k)
    (h₁ : k + 0 = k) (h₂ : k + 0 = k) :
    (x.comp (Abelian.Ext.mk₀ e) h₁).comp (Abelian.Ext.mk₀ i) h₂ =
      x.comp (Abelian.Ext.mk₀ (e ≫ i)) h₁ := by
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero x (Abelian.Ext.mk₀ e) (Abelian.Ext.mk₀ i) h₂,
    Abelian.Ext.mk₀_comp_mk₀]

theorem ext_mk0_surj {C : Type*} [Category C] [Abelian C] [HasExt C]
    (Z : C) {A B : C} (f : A ⟶ B) (k : ℕ)
    (hC : Subsingleton (Abelian.Ext Z (cokernel f) k))
    (hK : Subsingleton (Abelian.Ext Z (kernel f) (k + 1)))
    (y : Abelian.Ext Z B k) :
    ∃ x : Abelian.Ext Z A k, x.comp (Abelian.Ext.mk₀ f) (add_zero k) = y := by
  obtain ⟨w, hw⟩ :=
    Abelian.Ext.covariant_sequence_exact₂ Z (ses_image_coker f) y (Subsingleton.elim _ _)
  obtain ⟨x, hx⟩ :=
    Abelian.Ext.covariant_sequence_exact₃ Z (ses_ker_image f) w rfl (Subsingleton.elim _ _)
  refine ⟨x, ?_⟩
  have h1 := ext_comp_mk₀_factor (Abelian.factorThruImage f) (Abelian.image.ι f) k x
    (add_zero k) (add_zero k)
  rw [Abelian.image.fac f] at h1
  rw [← h1, hx]
  exact hw

/-! Stalk and topology facts. -/

theorem interior_frontier_open_eq_empty {X : TopCat.{u}} (U : Opens X) :
    interior (frontier (U : Set X)) = ∅ := by
  rw [← frontier_compl]
  exact interior_frontier (isClosed_compl_iff.mpr U.isOpen)

/-! Čech helper lemmas. -/

theorem cech_res_res {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h₁ : A ≤ B) (h₂ : B ≤ C) (h : A ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h₁).op).hom ((F.map (homOfLE h₂).op).hom x) = (F.map (homOfLE h).op).hom x := by
  have e : (homOfLE h).op = (homOfLE h₂).op ≫ (homOfLE h₁).op := rfl
  rw [e, F.map_comp]
  rfl

theorem cech_tuple_eq {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type*}
    (𝔘 : ι → Opens X) {m : ℕ} (c : CechCochain F 𝔘 m) {τ₁ τ₂ : Fin (m + 1) → ι} (h : τ₁ = τ₂)
    {V : Opens X} (h₁ : V ≤ cechInter 𝔘 τ₁) (h₂ : V ≤ cechInter 𝔘 τ₂) :
    (F.map (homOfLE h₁).op).hom (c τ₁) = (F.map (homOfLE h₂).op).hom (c τ₂) := by
  subst h
  rfl

theorem cons_inter_eq {X : TopCat.{u}} {ι : Type*} (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (σ : Fin (n + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω σ : Fin (n + 2) → ι) = cechInter 𝔘 σ ⊓ 𝔘 ω := by
  apply le_antisymm
  · unfold cechInter
    refine le_inf (le_iInf fun k => ?_) ?_
    · exact (iInf_le (fun j : Fin (n + 2) => 𝔘 ((Fin.cons ω σ : Fin (n + 2) → ι) j)) k.succ)
    · exact (iInf_le (fun j : Fin (n + 2) => 𝔘 ((Fin.cons ω σ : Fin (n + 2) → ι) j)) 0)
  · unfold cechInter
    refine le_iInf fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · exact inf_le_right
    · exact inf_le_left.trans (iInf_le (fun j : Fin (n + 1) => 𝔘 (σ j)) j)

theorem cons_comp_succAbove {ι : Type*} (ω : ι) {n : ℕ} (σ : Fin (n + 2) → ι) (k : Fin (n + 2)) :
    (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ k).succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem vs1c_surj {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X}
    (hAB : A ≤ B) (hBA : B ≤ A) (z : F.obj (op A)) :
    ∃ f : F.obj (op B), (F.map (homOfLE hAB).op).hom f = z := by
  refine ⟨(F.map (homOfLE hBA).op).hom z, ?_⟩
  rw [cech_res_res F hAB hBA le_rfl z]
  simp

theorem vs1c_elem_zero_of_isTerminal {T : AddCommGrpCat.{u}} (hT : IsTerminal T) (a : T) :
    a = 0 := by
  have h := hT.hom_ext (𝟙 T) 0
  have h1 := congrArg (fun φ : T ⟶ T => ConcreteCategory.hom φ a) h
  simpa using h1

theorem vs1c_stalk_zero_of_epi {X : TopCat.{u}} {G C : TopCat.Sheaf AddCommGrpCat.{u} X}
    (π : G ⟶ C) [Epi π] (x : X)
    (hZ : ∀ (W : Opens X) (hW : x ∈ W) (t : ↑(G.1.obj (op W))),
      ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom)
        (ConcreteCategory.hom (TopCat.Presheaf.germ G.1 W x hW) t) = 0) :
    IsZero (TopCat.Presheaf.stalk C.1 x) := by
  have hLS : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) π.hom :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u}
      (J := Opens.grothendieckTopology X) π).mpr inferInstance
  have key : ∀ a : ↑(TopCat.Presheaf.stalk C.1 x), a = 0 := by
    intro a
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq C.1 a
    obtain ⟨W, f, hf, hxW⟩ :=
      (Opens.mem_grothendieckTopology X).mp (hLS.imageSieve_mem s) x hxV
    obtain ⟨t, ht⟩ := hf
    have e1 : ConcreteCategory.hom (TopCat.Presheaf.germ C.1 V x hxV) s
        = ConcreteCategory.hom (TopCat.Presheaf.germ C.1 W x hxW)
            (ConcreteCategory.hom (π.hom.app (op W)) t) := by
      rw [← TopCat.Presheaf.germ_res_apply C.1 f x hxW s, ht]
    rw [e1, ← TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW π.hom t]
    exact hZ W hxW t
  haveI : Subsingleton ↑(TopCat.Presheaf.stalk C.1 x) := ⟨fun a b => (key a).trans (key b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

theorem stalk_cokernel_unit_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : Opens X) (x : X) (hx : x ∉ frontier (U : Set X)) :
    IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  haveI : Epi (cokernel.π (unitPushRestrict F U)) := inferInstance
  have hπη : ∀ (V : Opens X) (f : F.1.obj (op V)),
      ConcreteCategory.hom ((cokernel.π (unitPushRestrict F U)).hom.app (op V))
        (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op V)) f) = 0 := by
    intro V f
    exact congrArg (fun φ : F ⟶ cokernel (unitPushRestrict F U) =>
      ConcreteCategory.hom (φ.hom.app (op V)) f) (cokernel.condition (unitPushRestrict F U))
  apply vs1c_stalk_zero_of_epi (cokernel.π (unitPushRestrict F U)) x
  intro W hW t
  by_cases hxU : x ∈ U
  · have hxW' : x ∈ W ⊓ U := ⟨hW, hxU⟩
    have hgerm := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1
      (homOfLE (inf_le_left : W ⊓ U ≤ W)) x hxW' t
    obtain ⟨f, hf⟩ := vs1c_surj F.1 (A := (W ⊓ U) ⊓ U) (B := W ⊓ U) inf_le_left
      (le_inf le_rfl inf_le_right) ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op t)
    have e1 : TopCat.Presheaf.germ (pushRestrict F U).1 W x hW t
        = TopCat.Presheaf.germ (pushRestrict F U).1 (W ⊓ U) x hxW'
          ((unitPushRestrict F U).hom.app (op (W ⊓ U)) f) := by
      rw [← hgerm]
      congr 1
      exact hf.symm
    rw [e1, TopCat.Presheaf.stalkFunctor_map_germ_apply, hπη]
    exact map_zero _
  · have hx' : x ∉ closure (U : Set X) \ (U : Set X) := by
      unfold frontier at hx
      rwa [U.isOpen.interior_eq] at hx
    have hxc : x ∉ closure (U : Set X) := fun hc => hx' ⟨hc, hxU⟩
    let W0 : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    have hxW0 : x ∈ W0 := hxc
    have hW0U : W0 ⊓ U = ⊥ := by
      ext y
      constructor
      · rintro ⟨hy0, hyU⟩
        exact absurd (subset_closure hyU) hy0
      · intro hy
        exact absurd hy (by simp)
    have hbot : ∀ V : Opens X, V ≤ W0 → V ⊓ U = ⊥ := fun V hV =>
      le_antisymm (le_trans (inf_le_inf_right U hV) hW0U.le) bot_le
    have hxV : x ∈ W ⊓ W0 := ⟨hW, hxW0⟩
    have hT : IsTerminal (F.1.obj (op ((W ⊓ W0) ⊓ U))) :=
      TopCat.Sheaf.isTerminalOfEqEmpty F (hbot (W ⊓ W0) inf_le_right)
    have hz : (pushRestrict F U).1.map (homOfLE (inf_le_left : W ⊓ W0 ≤ W)).op t = 0 :=
      vs1c_elem_zero_of_isTerminal hT _
    have hgerm := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1
      (homOfLE (inf_le_left : W ⊓ W0 ≤ W)) x hxV t
    rw [← hgerm, hz, map_zero]
    exact map_zero _

/-! Step B: Čech facts. -/

/-! Čech d² = 0: index-pair involution. -/

def cechPairInv (p : ℕ) (x : Fin (p + 3) × Fin (p + 2)) : Fin (p + 3) × Fin (p + 2) :=
  if h : x.1.val ≤ x.2.val then
    (⟨x.2.val + 1, by have := x.2.isLt; omega⟩, ⟨x.1.val, by have := x.1.isLt; omega⟩)
  else
    (⟨x.2.val, by have := x.2.isLt; omega⟩, ⟨x.1.val - 1, by have := x.1.isLt; omega⟩)

theorem cechPairInv_val_le {p : ℕ} (x : Fin (p + 3) × Fin (p + 2)) (h : x.1.val ≤ x.2.val) :
    (cechPairInv p x).1.val = x.2.val + 1 ∧ (cechPairInv p x).2.val = x.1.val := by
  unfold cechPairInv
  rw [dif_pos h]
  exact ⟨rfl, rfl⟩

theorem cechPairInv_val_gt {p : ℕ} (x : Fin (p + 3) × Fin (p + 2)) (h : ¬ x.1.val ≤ x.2.val) :
    (cechPairInv p x).1.val = x.2.val ∧ (cechPairInv p x).2.val = x.1.val - 1 := by
  unfold cechPairInv
  rw [dif_neg h]
  exact ⟨rfl, rfl⟩

theorem cechPairInv_ne {p : ℕ} (x : Fin (p + 3) × Fin (p + 2)) : cechPairInv p x ≠ x := by
  intro heq
  have e1 : (cechPairInv p x).1.val = x.1.val := congrArg (fun y => y.1.val) heq
  by_cases h : x.1.val ≤ x.2.val
  · obtain ⟨a1, _⟩ := cechPairInv_val_le x h
    omega
  · obtain ⟨a1, _⟩ := cechPairInv_val_gt x h
    omega

theorem cechPairInv_inv {p : ℕ} (x : Fin (p + 3) × Fin (p + 2)) :
    cechPairInv p (cechPairInv p x) = x := by
  by_cases h : x.1.val ≤ x.2.val
  · obtain ⟨a1, a2⟩ := cechPairInv_val_le x h
    have h' : ¬ ((cechPairInv p x).1.val ≤ (cechPairInv p x).2.val) := by omega
    obtain ⟨b1, b2⟩ := cechPairInv_val_gt (cechPairInv p x) h'
    apply Prod.ext <;> apply Fin.ext <;> omega
  · obtain ⟨a1, a2⟩ := cechPairInv_val_gt x h
    have h' : (cechPairInv p x).1.val ≤ (cechPairInv p x).2.val := by omega
    obtain ⟨b1, b2⟩ := cechPairInv_val_le (cechPairInv p x) h'
    apply Prod.ext <;> apply Fin.ext <;> omega

theorem vs1c_sign {p : ℕ} (x : Fin (p + 3) × Fin (p + 2)) :
    (-1 : ℤ) ^ ((cechPairInv p x).1.val + (cechPairInv p x).2.val)
      = -((-1 : ℤ) ^ (x.1.val + x.2.val)) := by
  by_cases h : x.1.val ≤ x.2.val
  · obtain ⟨a1, a2⟩ := cechPairInv_val_le x h
    rw [a1, a2, show x.2.val + 1 + x.1.val = (x.1.val + x.2.val) + 1 by omega, pow_succ,
      mul_neg_one]
  · obtain ⟨a1, a2⟩ := cechPairInv_val_gt x h
    rw [a1, a2, show x.1.val + x.2.val = (x.2.val + (x.1.val - 1)) + 1 by omega, pow_succ,
      mul_neg_one, neg_neg]

theorem vs1c_succAbove_val {n : ℕ} (q : Fin (n + 1)) (i : Fin n) :
    (q.succAbove i).val = if i.val < q.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 <;> (try simp only [Fin.lt_def, Fin.coe_castSucc, Fin.val_succ] at *) <;> omega

theorem vs1c_pair_comp {p : ℕ} (x : Fin (p + 3) × Fin (p + 2)) :
    x.1.succAbove ∘ x.2.succAbove = (cechPairInv p x).1.succAbove ∘ (cechPairInv p x).2.succAbove := by
  funext m
  apply Fin.ext
  have hm := m.isLt
  by_cases h : x.1.val ≤ x.2.val
  · obtain ⟨a1, a2⟩ := cechPairInv_val_le x h
    simp only [Function.comp, vs1c_succAbove_val, a1, a2]
    split_ifs <;> omega
  · obtain ⟨a1, a2⟩ := cechPairInv_val_gt x h
    simp only [Function.comp, vs1c_succAbove_val, a1, a2]
    split_ifs <;> omega

theorem vs1c_pair_sum {A : Type*} [AddCommGroup A] (p : ℕ) (R : Fin (p + 3) → Fin (p + 2) → A)
    (hR : ∀ x : Fin (p + 3) × Fin (p + 2), R x.1 x.2 = R (cechPairInv p x).1 (cechPairInv p x).2) :
    ∑ j : Fin (p + 3), ∑ k : Fin (p + 2), ((-1 : ℤ) ^ ((j : ℕ) + (k : ℕ))) • R j k = 0 := by
  rw [← Fintype.sum_prod_type']
  apply Finset.sum_involution (fun x _ => cechPairInv p x)
  · intro x _
    rw [hR x, vs1c_sign x, neg_smul]
    abel
  · intro x _ _ heq
    exact cechPairInv_ne x heq
  · intro x _
    exact Finset.mem_univ _
  · intro x _
    exact cechPairInv_inv x

def cechPairR {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type*}
    (𝔘 : ι → Opens X) {p : ℕ} (c : CechCochain F 𝔘 p) (σ : Fin (p + 3) → ι)
    (j : Fin (p + 3)) (k : Fin (p + 2)) : ↑(F.obj (op (cechInter 𝔘 σ))) :=
  (F.map (homOfLE ((cechInter_le 𝔘 σ j).trans (cechInter_le 𝔘 (σ ∘ j.succAbove) k))).op).hom
    (c ((σ ∘ j.succAbove) ∘ k.succAbove))

theorem cechD_cechD {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    {ι : Type*} (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F 𝔘 p) :
    cechD F 𝔘 (p + 1) (cechD F 𝔘 p c) = 0 := by
  funext σ
  have hA : ∀ j : Fin (p + 3), (F.map (homOfLE (cechInter_le 𝔘 σ j)).op).hom
      (cechD F 𝔘 p c (σ ∘ j.succAbove))
      = ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) • cechPairR F 𝔘 c σ j k := by
    intro j
    unfold cechD
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_zsmul]
    congr 1
    exact cech_res_res F (cechInter_le 𝔘 σ j) (cechInter_le 𝔘 (σ ∘ j.succAbove) k)
      ((cechInter_le 𝔘 σ j).trans (cechInter_le 𝔘 (σ ∘ j.succAbove) k)) _
  have htup : ∀ x : Fin (p + 3) × Fin (p + 2),
      (σ ∘ x.1.succAbove) ∘ x.2.succAbove
        = (σ ∘ (cechPairInv p x).1.succAbove) ∘ (cechPairInv p x).2.succAbove := by
    intro x
    show σ ∘ (x.1.succAbove ∘ x.2.succAbove) = σ ∘ ((cechPairInv p x).1.succAbove ∘ (cechPairInv p x).2.succAbove)
    rw [vs1c_pair_comp x]
  have hR : ∀ x : Fin (p + 3) × Fin (p + 2),
      cechPairR F 𝔘 c σ x.1 x.2 = cechPairR F 𝔘 c σ (cechPairInv p x).1 (cechPairInv p x).2 := by
    intro x
    unfold cechPairR
    exact cech_tuple_eq F 𝔘 c (htup x) ((cechInter_le 𝔘 σ x.1).trans (cechInter_le 𝔘 _ x.2))
      ((cechInter_le 𝔘 σ (cechPairInv p x).1).trans (cechInter_le 𝔘 _ (cechPairInv p x).2))
  show ∑ j : Fin (p + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      (F.map (homOfLE (cechInter_le 𝔘 σ j)).op).hom (cechD F 𝔘 p c (σ ∘ j.succAbove)) = 0
  simp only [hA, Finset.smul_sum, smul_smul, ← pow_add]
  exact vs1c_pair_sum p (cechPairR F 𝔘 c σ) hR

theorem cech_cocycle_coboundary {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    {ι : Type*} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1))
    (hc : cechD F.1 𝔘 (n + 1) c = 0) :
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  refine ⟨fun τ => (F.1.map (homOfLE (le_of_eq (cons_inter_eq 𝔘 ω τ).symm)).op).hom
    (c (Fin.cons ω τ : Fin (n + 2) → ι)), ?_⟩
  funext σ
  have hcσ : ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) k)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ k.succAbove)) = 0 := by
    have h := congrFun hc (Fin.cons ω σ : Fin (n + 3) → ι)
    simp only [cechD] at h
    exact h
  rw [Fin.sum_univ_succ] at hcσ
  have hτ0 : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext i
    simp
  have hle0 : cechInter 𝔘 σ ⊓ 𝔘 ω ≤
      cechInter 𝔘 ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove) := by
    rw [hτ0]
    exact inf_le_left
  have hA : (F.1.map (homOfLE (le_of_eq (cons_inter_eq 𝔘 ω σ).symm)).op).hom
      (((-1 : ℤ) ^ ((0 : Fin (n + 3)) : ℕ)) •
        (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
          (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove)))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    simp only [Fin.val_zero, pow_zero, one_smul]
    rw [cech_res_res F.1 (le_of_eq (cons_inter_eq 𝔘 ω σ).symm)
      (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0) hle0]
    exact cech_tuple_eq F.1 𝔘 c hτ0 hle0 inf_le_left
  have L : ∀ k : Fin (n + 2),
      (F.1.map (homOfLE (le_of_eq (cons_inter_eq 𝔘 ω σ).symm)).op).hom
        (((-1 : ℤ) ^ ((k.succ : Fin (n + 3)) : ℕ)) •
          (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) k.succ)).op).hom
            (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ k.succ.succAbove)))
      = -(((-1 : ℤ) ^ (k : ℕ)) •
          (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
            ((F.1.map (homOfLE (le_of_eq (cons_inter_eq 𝔘 ω (σ ∘ k.succAbove)).symm)).op).hom
              (c (Fin.cons ω (σ ∘ k.succAbove) : Fin (n + 2) → ι)))) := by
    intro k
    have e1 : (-1 : ℤ) ^ ((k.succ : Fin (n + 3)) : ℕ) = -((-1 : ℤ) ^ (k : ℕ)) := by
      rw [Fin.val_succ, pow_succ, mul_neg_one]
    have hleK : cechInter 𝔘 σ ⊓ 𝔘 ω ≤
        cechInter 𝔘 ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ k.succ.succAbove) :=
      (le_of_eq (cons_inter_eq 𝔘 ω σ).symm).trans
        (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) k.succ)
    have hτk : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ k.succ.succAbove
        = (Fin.cons ω (σ ∘ k.succAbove) : Fin (n + 2) → ι) :=
      cons_comp_succAbove ω σ k
    have hleK' : cechInter 𝔘 σ ⊓ 𝔘 ω ≤
        cechInter 𝔘 (Fin.cons ω (σ ∘ k.succAbove) : Fin (n + 2) → ι) := by
      rw [← hτk]
      exact hleK
    have e2 : (F.1.map (homOfLE (le_of_eq (cons_inter_eq 𝔘 ω σ).symm)).op).hom
        ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) k.succ)).op).hom
          (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ k.succ.succAbove)))
        = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
            ((F.1.map (homOfLE (le_of_eq (cons_inter_eq 𝔘 ω (σ ∘ k.succAbove)).symm)).op).hom
              (c (Fin.cons ω (σ ∘ k.succAbove) : Fin (n + 2) → ι))) := by
      refine Eq.trans (cech_res_res F.1 (le_of_eq (cons_inter_eq 𝔘 ω σ).symm)
          (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) k.succ) hleK _) ?_
      refine Eq.trans (cech_tuple_eq F.1 𝔘 c hτk hleK hleK') ?_
      exact (cech_res_res F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))
          (le_of_eq (cons_inter_eq 𝔘 ω (σ ∘ k.succAbove)).symm) hleK' _).symm
    rw [e1, neg_smul, map_neg, map_zsmul, e2]
  have hsum := congrArg (⇑((F.1.map (homOfLE (le_of_eq (cons_inter_eq 𝔘 ω σ).symm)).op).hom)) hcσ
  rw [map_add, map_sum, map_zero, hA, Finset.sum_congr rfl (fun k _ => L k),
    Finset.sum_neg_distrib] at hsum
  exact (add_neg_eq_zero.mp hsum).symm

/-! Main theorem. -/

theorem top_cohomology_pushRestrict_eq_zero :
    ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
      (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
      (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
          (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
      ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) →
        ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X),
          (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) →
          ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimNW ι 𝔘 hcover κ F hLeray ω
  have hC : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hdimNW (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier
      (interior_frontier_open_eq_empty (𝔘 ω)) (cokernel (unitPushRestrict F (𝔘 ω)))
      (fun x hx => stalk_cokernel_unit_zero F (𝔘 ω) x hx)
  have hK : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 1 + 1)) :=
    hdim _
  have hy : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := ext_mk0_surj _ (unitPushRestrict F (𝔘 ω)) (n + 1) hC hK y
    obtain ⟨c, hc, hcx⟩ := hLeray x
    obtain ⟨b, hb⟩ := cech_cocycle_coboundary F 𝔘 ω n c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [← hb]
      exact cechD_cechD _ 𝔘 n b
    have gen : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
        (h' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0),
        c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b →
        κ.map (pushRestrict F (𝔘 ω)) c' h' = 0 := by
      rintro c' h' rfl
      exact κ.map_coboundary _ b _
    have hz : κ.map (pushRestrict F (𝔘 ω))
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) hc' = 0 :=
      gen _ hc' hb.symm
    have hnat := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
    rw [hcx] at hnat
    rw [← hx, ← hnat, hz]
  exact ⟨fun a b => (hy a).trans (hy b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
