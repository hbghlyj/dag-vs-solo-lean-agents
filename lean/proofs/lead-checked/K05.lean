import Mathlib

/-! No-outline target, lead-with-checked-doubts comparison, run K05, with a lead (v10: lead + 3 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem s3_cons_ge {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) {m : ℕ} (ω : ι)
    (σ : Fin (m + 1) → ι) :
    cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (m + 2) → ι) := by
  simp only [cechInter]
  refine le_iInf fun j => ?_
  cases j using Fin.cases with
  | zero => exact inf_le_right.trans (le_of_eq (by simp))
  | succ k => exact (inf_le_left.trans (iInf_le _ k)).trans (le_of_eq (by simp))

theorem s3_comp {X : TopCat.{u}} (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h₁ : B ≤ C) (h₂ : A ≤ B) (x : G.obj (op C)) :
    (G.map (homOfLE h₂).op).hom ((G.map (homOfLE h₁).op).hom x) =
      (G.map (homOfLE (h₂.trans h₁)).op).hom x := by
  have e : (homOfLE (h₂.trans h₁)).op = (homOfLE h₁).op ≫ (homOfLE h₂).op := by
    rw [← op_comp, homOfLE_comp]
  rw [e, G.map_comp]
  rfl

theorem s3_tr {X : TopCat.{u}} {ι : Type v} {𝔘 : ι → Opens X} {m : ℕ}
    (G : TopCat.Presheaf AddCommGrpCat.{u} X) (c : CechCochain G 𝔘 m) {A : Opens X}
    {τ τ' : Fin (m + 1) → ι} (e : τ = τ') (h : A ≤ cechInter 𝔘 τ) (h' : A ≤ cechInter 𝔘 τ') :
    (G.map (homOfLE h).op).hom (c τ) = (G.map (homOfLE h').op).hom (c τ') := by
  subst e; rfl

theorem s3_cons_succ {ι : Type v} {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι) (k : Fin (m + 1)) :
    (Fin.cons ω σ : Fin (m + 2) → ι) ∘ (Fin.succ k).succAbove =
      (Fin.cons ω (σ ∘ k.succAbove) : Fin (m + 1) → ι) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem s3_cons_zero {ι : Type v} {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι) :
    (Fin.cons ω σ : Fin (m + 2) → ι) ∘ (0 : Fin (m + 2)).succAbove = σ := by
  funext i
  simp


theorem s3_alg {M : Type*} [AddCommGroup M] {Y : M} {m : ℕ} (G : Fin m → M)
    (h : Y + ∑ k : Fin m, ((-1 : ℤ) ^ ((k : ℕ) + 1)) • G k = 0) :
    ∑ k : Fin m, ((-1 : ℤ) ^ (k : ℕ)) • G k = Y := by
  have e : ∀ k : Fin m, ((-1 : ℤ) ^ ((k : ℕ) + 1)) • G k = -(((-1 : ℤ) ^ (k : ℕ)) • G k) := by
    intro k
    rw [pow_succ, mul_neg_one, neg_smul]
  simp only [e, Finset.sum_neg_distrib] at h
  exact (add_neg_eq_zero.mp h).symm

theorem step3_ax : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  intro X ι 𝔘 n F ω c hc
  refine ⟨fun τ => (F.1.map (homOfLE (s3_cons_ge 𝔘 ω τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hc' : ∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ j.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω σ)
  rw [Fin.sum_univ_succ] at hc'
  have h2 := congrArg (⇑(F.1.map (homOfLE (s3_cons_ge 𝔘 ω σ)).op).hom) hc'
  simp only [map_add, map_sum, map_zsmul, map_zero, s3_comp] at h2
  have hH : ∀ k : Fin (n + 2),
      (F.1.map (homOfLE ((s3_cons_ge 𝔘 ω σ).trans
          (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) (Fin.succ k)))).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ k).succAbove)) =
      (F.1.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k)).trans
          (s3_cons_ge 𝔘 ω (σ ∘ k.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))) :=
    fun k => s3_tr _ _ (s3_cons_succ ω σ k) _ _
  have hz : (F.1.map (homOfLE ((s3_cons_ge 𝔘 ω σ).trans
          (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0))).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove)) =
      (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) :=
    s3_tr _ _ (s3_cons_zero ω σ) _ _
  simp only [hH, hz, Fin.val_succ, Fin.val_zero, pow_zero, one_smul] at h2
  change ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom
        ((F.1.map (homOfLE (s3_cons_ge 𝔘 ω (σ ∘ k.succAbove))).op).hom
          (c (Fin.cons ω (σ ∘ k.succAbove)))) =
      (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ)
  simp only [s3_comp]
  apply s3_alg
  exact h2
end N1
theorem step3_ax : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
  := @N1.step3_ax
namespace N2
theorem hcomm_ax : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
  intro X ι 𝔘 n F ω c hc
  have key : cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 2) (cechD F.1 𝔘 (n + 1) c) = cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) := by
    funext σ
    simp only [cechMap, cechD, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact congrArg (fun φ => AddCommGrpCat.Hom.hom φ (c (σ ∘ k.succAbove)))
      ((unitPushRestrict F (𝔘 ω)).hom.naturality (homOfLE (cechInter_le 𝔘 σ k)).op)
  rw [← key, hc]
  funext σ
  first
    | exact map_zero _
    | simp [cechMap]
    | rfl
end N2
theorem hcomm_ax : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0
  := @N2.hcomm_ax
namespace N5
theorem ses_mono_coker_ax : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (i : A ⟶ B) [Mono i], ShortComplex.ShortExact (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)) := by
  intro X A B i _
  exact { exact := ShortComplex.exact_cokernel i, mono_f := inferInstance, epi_g := inferInstance }
end N5
theorem ses_mono_coker_ax : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (i : A ⟶ B) [Mono i], ShortComplex.ShortExact (ShortComplex.mk i (cokernel.π i) (cokernel.condition i))
  := @N5.ses_mono_coker_ax
namespace N6
theorem ses_epi_ker_ax : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (e : A ⟶ B) [Epi e], ShortComplex.ShortExact (ShortComplex.mk (kernel.ι e) e (kernel.condition e)) := by
  intro X A B e _
  exact { exact := ShortComplex.exact_kernel e, mono_f := inferInstance, epi_g := inferInstance }
end N6
theorem ses_epi_ker_ax : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (e : A ⟶ B) [Epi e], ShortComplex.ShortExact (ShortComplex.mk (kernel.ι e) e (kernel.condition e))
  := @N6.ses_epi_ker_ax
namespace N7
theorem s7_bot {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (A : Opens X)
    (h : A = ⊥) (s : F.1.obj (op A)) : s = 0 := by
  subst h
  have hsub : Subsingleton (F.1.obj (op ⊥)) :=
    AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEmpty F).isZero
  exact Subsingleton.elim s 0

theorem s7_surjU {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hxU : x ∈ U) :
    Function.Surjective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro t
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hW : x ∈ V ⊓ U := ⟨hV, hxU⟩
  let s' : F.1.obj (op (V ⊓ U)) := s
  refine ⟨(TopCat.Presheaf.germ F.1 (V ⊓ U) x hW) s', ?_⟩
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hW (unitPushRestrict F U).hom
  have h3 := TopCat.Presheaf.germ_res (pushRestrict F U).1
    (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW
  exact (ConcreteCategory.congr_hom h1 s').trans (ConcreteCategory.congr_hom h3 s)

theorem s7_surjOut {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hx : x ∉ closure (U : Set X)) :
    Function.Surjective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro b
  have hb : b = 0 := by
    obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 b
    let Vc : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    have hxV : x ∈ V ⊓ Vc := ⟨hV, hx⟩
    have hbot : (V ⊓ Vc) ⊓ U = ⊥ := by
      apply Opens.ext
      simp only [Opens.coe_inf, Opens.coe_bot]
      ext y
      constructor
      · rintro ⟨⟨_, hyc⟩, hyU⟩
        exact absurd (subset_closure hyU) hyc
      · intro h
        exact h.elim
    have hres := ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_res (pushRestrict F U).1
        (homOfLE (inf_le_left : V ⊓ Vc ≤ V)) x hxV) s
    simp only [ConcreteCategory.comp_apply] at hres
    have hz : ConcreteCategory.hom ((pushRestrict F U).1.map
        (homOfLE (inf_le_left : V ⊓ Vc ≤ V)).op) s
        = (0 : (pushRestrict F U).1.obj (op (V ⊓ Vc))) :=
      s7_bot F ((V ⊓ Vc) ⊓ U) hbot _
    rw [← hres, hz]
    exact map_zero _
  exact ⟨0, (map_zero _).trans hb.symm⟩

theorem s7_hcomp {X : TopCat.{u}} {F P : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ P) :
    η ≫ cokernel.π (Abelian.image.ι η) = 0 := by
  calc η ≫ cokernel.π (Abelian.image.ι η)
      = (Abelian.factorThruImage η ≫ Abelian.image.ι η) ≫ cokernel.π (Abelian.image.ι η) := by
        rw [Abelian.image.fac]
    _ = Abelian.factorThruImage η ≫ (Abelian.image.ι η ≫ cokernel.π (Abelian.image.ι η)) := by
        rw [Category.assoc]
    _ = 0 := by rw [cokernel.condition, comp_zero]

theorem s7_coker {X : TopCat.{u}} {F P Q : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ P)
    (π : P ⟶ Q) [Epi π] (hcomp : η ≫ π = 0) (x : X)
    (hsurj : Function.Surjective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom))) :
    IsZero (TopCat.Presheaf.stalk Q.1 x) := by
  have hloc : CategoryTheory.Sheaf.IsLocallySurjective π :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} π).2 inferInstance
  have hπsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks π.hom).1 hloc x
  have h1 : η.hom ≫ π.hom = 0 := by
    first
      | exact congrArg (fun g => g.hom) hcomp
      | simpa using congrArg (fun g => g.hom) hcomp
  have h2 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom = 0 := by
    rw [← Functor.map_comp, h1]
    first
      | exact Functor.map_zero _ _ _
      | simp
  have hzero : ∀ a, ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom)
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom) a) = 0 := by
    intro a
    have h3 := ConcreteCategory.congr_hom h2 a
    have h4 : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom) a =
        ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom)
          (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom) a) :=
      rfl
    exact (h4.symm.trans h3).trans (by first | rfl | simp)
  have hkill : ∀ c, ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom) c = 0 := by
    intro c
    obtain ⟨e, rfl⟩ := hsurj c
    exact hzero e
  first
    | refine (AddCommGrpCat.isZero_iff_subsingleton _).2 ⟨fun a b => ?_⟩
    | refine (AddCommGrpCat.isZero_iff_subsingleton).2 ⟨fun a b => ?_⟩
  obtain ⟨c, rfl⟩ := hπsurj a
  obtain ⟨d, rfl⟩ := hπsurj b
  rw [hkill c, hkill d]

theorem coker_sub_ax : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
    ∀ {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι),
      Subsingleton (Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (n + 1)) := by
  intro X _ n hZ ι 𝔘 F ω
  refine hZ (closure ((𝔘 ω : Opens X) : Set X) \ (𝔘 ω : Set X))
    ((isClosed_closure).sdiff (𝔘 ω).isOpen) ?_ _ ?_
  · ext x
    refine ⟨fun hx => ?_, fun h => h.elim⟩
    have hcl : x ∈ closure ((𝔘 ω : Opens X) : Set X) := (interior_subset hx).1
    obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.1 hcl _ isOpen_interior hx
    exact ((interior_subset hyW).2 hyU).elim
  · intro x hx
    apply s7_coker (unitPushRestrict F (𝔘 ω)) (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω))))
      (s7_hcomp _) x
    by_cases hxU : x ∈ 𝔘 ω
    · exact s7_surjU F (𝔘 ω) x hxU
    · exact s7_surjOut F (𝔘 ω) x (fun h => hx ⟨h, hxU⟩)
end N7
theorem coker_sub_ax : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι), Subsingleton (Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (n + 1))
  := @N7.coker_sub_ax
namespace N4









theorem hsurj2_ax : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = x := by
  intro X _ n hA hB ι 𝔘 F ω x
  have hS1 := ses_mono_coker_ax (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))
  have hS2 := ses_epi_ker_ax (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω)))
  have hQ := coker_sub_ax n hB 𝔘 F ω
  have h1 : Abelian.Ext.comp x (Abelian.Ext.mk₀ (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω))))) (add_zero (n + 1)) = 0 :=
    @Subsingleton.elim _ hQ _ 0
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS1 x h1
  have hvan : Abelian.Ext.comp x₁ hS2.extClass (rfl : (n + 1) + 1 = n + 2) = 0 :=
    @Subsingleton.elim _ (hA (kernel (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))))) _ 0
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS2 x₁ (rfl : (n + 1) + 1 = n + 2) hvan
  refine ⟨x₂, ?_⟩
  rw [← hx₁, ← hx₂, Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  all_goals rfl
end N4
theorem hsurj2_ax : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = x
  := @N4.hsurj2_ax
namespace N0









theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hA hB ι 𝔘 hcov κ F hLeray ω
  have hz : ∀ (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0),
      Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro c hc
    obtain ⟨b, hb⟩ := step3_ax 𝔘 n F ω c hc
    have hc' := hcomm_ax 𝔘 n F ω c hc
    have h0 : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) = 0 := by
      rw [hb]; exact hc'
    have key : ∀ (G' : TopCat.Sheaf AddCommGrpCat.{u} X) (x y : CechCochain G'.1 𝔘 (n + 1))
        (h1 : cechD G'.1 𝔘 (n + 1) x = 0) (h2 : cechD G'.1 𝔘 (n + 1) y = 0), x = y →
        κ.map G' x h1 = κ.map G' y h2 := by
      rintro G' x y h1 h2 rfl; rfl
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    rw [key _ _ _ hc' h0 hb.symm]
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b h0
  refine ⟨fun a b => ?_⟩
  obtain ⟨y, hy⟩ := hsurj2_ax n hA hB 𝔘 F ω a
  obtain ⟨c, hc, hκ⟩ := hLeray y
  obtain ⟨y', hy'⟩ := hsurj2_ax n hA hB 𝔘 F ω b
  obtain ⟨c', hc', hκ'⟩ := hLeray y'
  rw [← hy, ← hy', ← hκ, ← hκ', hz c hc, hz c' hc']
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
