import Mathlib

/-! No-outline target, team run T14 (framing stage, v7.4, xhigh, stop rule + true record + encouragement): assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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
theorem cc_restr_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x)
      = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op = F.map (homOfLE (h1.trans h2)).op := by
    rw [← F.map_comp]; rfl
  exact congrArg (fun φ => φ.hom x) e

theorem cc_id {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A : Opens X}
    (x : F.obj (op A)) : (F.map (homOfLE (le_refl A)).op).hom x = x := by
  simp

theorem cc_tuple {ι : Type v} (n : ℕ) (ω : ι) (σ : Fin (n + 2) → ι) (k : Fin (n + 2)) :
    Fin.cons ω σ ∘ (Fin.succ k).succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
  funext i
  induction i using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.succ_succAbove_succ]

theorem cc_comb {M : Type*} [AddCommGroup M] {m : ℕ} (a b : M) (Ψ Q : Fin m → M) (ha : a = b)
    (hΨ : ∀ x, Ψ x = Q x) (H : a + ∑ x : Fin m, ((-1 : ℤ) ^ ((x : ℕ) + 1)) • Ψ x = 0) :
    ∑ x : Fin m, ((-1 : ℤ) ^ (x : ℕ)) • Q x = b := by
  have h1 : ∑ x : Fin m, ((-1 : ℤ) ^ ((x : ℕ) + 1)) • Q x = -∑ x : Fin m, ((-1 : ℤ) ^ (x : ℕ)) • Q x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_succ, mul_neg_one, neg_smul]
  simp only [hΨ] at H
  rw [h1, ha] at H
  exact (add_neg_eq_zero.mp H).symm

theorem cech_contract_pushRestrict : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c = 0), κ.map (pushRestrict F (𝔘 ω)) c hc = 0 := by
  intro X _ ι 𝔘 n κ F ω c hc
  obtain ⟨c', rfl⟩ : ∃ c' : ∀ τ : Fin (n + 2) → ι, F.1.obj (op (cechInter 𝔘 τ ⊓ 𝔘 ω)),
      c' = c := ⟨c, rfl⟩
  have hle : ∀ {m : ℕ} (τ : Fin (m + 1) → ι),
      cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) ⊓ 𝔘 ω := by
    intro m τ
    refine le_inf ?_ ?_
    · unfold cechInter
      refine le_iInf fun k => ?_
      induction k using Fin.cases with
      | zero => exact inf_le_right
      | succ j => exact inf_le_left.trans (iInf_le (fun j => 𝔘 (τ j)) j)
    · exact inf_le_right
  have hex : ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = c' := by
    refine ⟨fun τ => (F.1.map (homOfLE (hle τ)).op).hom (c' (Fin.cons ω τ)), ?_⟩
    funext σ
    have Kx : ∀ (x : Fin (n + 2)) (τ : Fin (n + 2) → ι) (hτ : τ = Fin.cons ω (σ ∘ x.succAbove))
        (h : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ ⊓ 𝔘 ω)
        (h' : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ x.succAbove)) ⊓ 𝔘 ω),
        (F.1.map (homOfLE h).op).hom (c' τ)
          = (F.1.map (homOfLE h').op).hom (c' (Fin.cons ω (σ ∘ x.succAbove))) := by
      intro x τ hτ h h'
      subst hτ
      rfl
    have hc0 : ∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) •
        (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω σ) j))).op).hom
          (c' (Fin.cons ω σ ∘ j.succAbove)) = 0 :=
      congrFun hc (Fin.cons ω σ)
    rw [Fin.sum_univ_succ] at hc0
    have H := congrArg (fun x => (F.1.map (homOfLE (hle σ)).op).hom x) hc0
    simp only [map_add, map_sum, map_zsmul, map_zero, Fin.val_zero, pow_zero, one_smul,
      Fin.val_succ, cc_restr_comp] at H
    show ∑ x : Fin (n + 2), ((-1 : ℤ) ^ (x : ℕ)) •
        (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ x))).op).hom
          ((F.1.map (homOfLE (hle (σ ∘ x.succAbove))).op).hom (c' (Fin.cons ω (σ ∘ x.succAbove))))
        = c' σ
    simp only [cc_restr_comp]
    refine cc_comb _ _ _ _ (cc_id F.1 (c' σ)) ?_ H
    intro x
    exact Kx x _ (cc_tuple n ω σ x) _ _
  obtain ⟨b, rfl⟩ := hex
  exact κ.map_coboundary _ b _
end N1
theorem cech_contract_pushRestrict : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c = 0), κ.map (pushRestrict F (𝔘 ω)) c hc = 0
  := @N1.cech_contract_pushRestrict
namespace N2
theorem cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), cechD G.1 𝔘 (n + 1) (cechMap f.hom 𝔘 (n + 1) c) = 0 := by
  intro X ι F G f 𝔘 n c hc
  have nat : ∀ {A B : Opens X} (h : A ≤ B) (x : F.1.obj (op B)),
      (f.hom.app (op A)).hom ((F.1.map (homOfLE h).op).hom x)
        = (G.1.map (homOfLE h).op).hom ((f.hom.app (op B)).hom x) := by
    intro A B h x
    have := ConcreteCategory.congr_hom (f.hom.naturality (homOfLE h).op) x
    simpa using this
  have key : cechMap f.hom 𝔘 (n + 1 + 1) (cechD F.1 𝔘 (n + 1) c)
      = cechD G.1 𝔘 (n + 1) (cechMap f.hom 𝔘 (n + 1) c) := by
    funext σ
    simp only [cechMap, cechD, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, nat (cechInter_le 𝔘 σ k)]
  rw [← key, hc]
  funext σ
  exact map_zero _
end N2
theorem cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), cechD G.1 𝔘 (n + 1) (cechMap f.hom 𝔘 (n + 1) c) = 0
  := @N2.cechMap_cocycle
namespace N4
theorem frontier_isClosed : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) \ (U : Set X)) := by
  intro X U
  exact isClosed_closure.inter U.isOpen.isClosed_compl
end N4
theorem frontier_isClosed : ∀ {X : TopCat.{u}} (U : Opens X),
    IsClosed (closure (U : Set X) \ (U : Set X))
  := @N4.frontier_isClosed
namespace N5
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (closure (U : Set X) \ (U : Set X)) = ∅ := by
  intro X U
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have h1 := interior_subset hx
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h1.1 _ isOpen_interior hx
  exact (interior_subset hy1).2 hy2
end N5
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (closure (U : Set X) \ (U : Set X)) = ∅
  := @N5.frontier_interior_empty
namespace N8
theorem stalk_pushRestrict_zero_outside : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  let W0 : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hsub : ∀ Y : Opens X, Y = ⊥ → Subsingleton (F.1.obj (op Y)) := by
    rintro Y rfl
    exact AddCommGrpCat.subsingleton_of_isZero (IsTerminal.isZero (TopCat.Sheaf.isTerminalOfEmpty F))
  have hz : ∀ (V : Opens X) (m : x ∈ V) (s : (pushRestrict F U).1.obj (op V)),
      (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x m)) s = 0 := by
    intro V m s
    have hbot : (V ⊓ W0) ⊓ U = ⊥ := by
      refine eq_bot_iff.2 fun y hy => ?_
      obtain ⟨⟨_, hyW⟩, hyU⟩ := hy
      exact False.elim (hyW (subset_closure hyU))
    have hs : Subsingleton ((pushRestrict F U).1.obj (op (V ⊓ W0))) := hsub _ hbot
    have key := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1
      (homOfLE (inf_le_left : V ⊓ W0 ≤ V)) x ⟨m, hx⟩ s
    rw [← key]
    exact (congrArg (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ W0) x ⟨m, hx⟩))
      (Subsingleton.elim _ 0)).trans (map_zero _)
  refine AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b => ?_⟩
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
  obtain ⟨V', m', s', rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 b
  rw [hz V m s, hz V' m' s']
end N8
theorem stalk_pushRestrict_zero_outside : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N8.stalk_pushRestrict_zero_outside
namespace N9
theorem stalk_unitPushRestrict_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ (U : Set X) → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hxU
  have e : ∀ (A B C : Opens X) (p : A ≤ B) (q : B ≤ C) (y : F.1.obj (op C)),
      (ConcreteCategory.hom (F.1.map (homOfLE p).op)) ((ConcreteCategory.hom (F.1.map (homOfLE q).op)) y)
        = (ConcreteCategory.hom (F.1.map (homOfLE (p.trans q)).op)) y := by
    intro A B C p q y
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 a
    obtain ⟨V', m', t, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 b
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply] at hab
    obtain ⟨W, hxW, iU, iV, heq⟩ := TopCat.Presheaf.germ_eq (pushRestrict F U).1 x m m' _ _ hab
    have hWU : x ∈ W ⊓ U := Set.mem_inter hxW hxU
    have h1 := TopCat.Presheaf.germ_res_apply F.1 (homOfLE (le_trans (inf_le_left : W ⊓ U ≤ W) (leOfHom iU))) x hWU s
    have h2 := TopCat.Presheaf.germ_res_apply F.1 (homOfLE (le_trans (inf_le_left : W ⊓ U ≤ W) (leOfHom iV))) x hWU t
    have hL : (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op V) ≫ (pushRestrict F U).1.map iU.op)) s
        = (ConcreteCategory.hom (F.1.map (homOfLE (le_trans (inf_le_left : W ⊓ U ≤ W) (leOfHom iU))).op)) s :=
      (ConcreteCategory.comp_apply _ _ _).trans (e _ _ _ _ _ s)
    have hR : (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op V') ≫ (pushRestrict F U).1.map iV.op)) t
        = (ConcreteCategory.hom (F.1.map (homOfLE (le_trans (inf_le_left : W ⊓ U ≤ W) (leOfHom iV))).op)) t :=
      (ConcreteCategory.comp_apply _ _ _).trans (e _ _ _ _ _ t)
    rw [← h1, ← h2]
    congr 1
    exact hL.symm.trans (heq.trans hR)
  · intro b
    obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 b
    have hVU : x ∈ V ⊓ U := Set.mem_inter m hxU
    let s' : F.1.obj (op (V ⊓ U)) := s
    refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hVU) s', ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hVU s]
    congr 1
end N9
theorem stalk_unitPushRestrict_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ (U : Set X) → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N9.stalk_unitPushRestrict_iso
namespace N16
theorem sheafify_stalk_iso : ∀ {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X), Nonempty (TopCat.Presheaf.stalk ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj P).1 x ≅ TopCat.Presheaf.stalk P x) := by
  intro X P x
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
  exact ⟨(asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P))).symm⟩
end N16
theorem sheafify_stalk_iso : ∀ {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X), Nonempty (TopCat.Presheaf.stalk ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj P).1 x ≅ TopCat.Presheaf.stalk P x)
  := @N16.sheafify_stalk_iso
namespace N17
theorem sheaf_cokernel_is_sheafify : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G), Nonempty ((cokernel f).1 ≅ ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel f.hom)).1) := by
  intro X F G f
  have : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0}
      (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    (CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).leftAdjoint_preservesColimits
  have hcomm : f ≫ (CategoryTheory.sheafificationIso G).hom
      = (CategoryTheory.sheafificationIso F).hom ≫
        (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map f.hom := by
    apply (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map_injective
    simp only [Functor.map_comp]
    exact CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology X) f.hom
  let e1 := CategoryTheory.Limits.cokernel.mapIso f
    ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map f.hom)
    (CategoryTheory.sheafificationIso F) (CategoryTheory.sheafificationIso G) hcomm
  let e2 := CategoryTheory.Limits.PreservesCokernel.iso
    (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) f.hom
  exact ⟨(CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapIso
    (e1.trans e2.symm)⟩
end N17
theorem sheaf_cokernel_is_sheafify : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G), Nonempty ((cokernel f).1 ≅ ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (cokernel f.hom)).1)
  := @N17.sheaf_cokernel_is_sheafify
namespace N14






theorem stalk_sheafCokernel_eq_presheaf : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (x : X), IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) ↔ IsZero (TopCat.Presheaf.stalk (cokernel f.hom) x) := by
  intro X F G f x
  obtain ⟨e⟩ := sheaf_cokernel_is_sheafify F G f
  obtain ⟨e2⟩ := sheafify_stalk_iso (cokernel f.hom) x
  have eAC : TopCat.Presheaf.stalk (cokernel f).1 x ≅ TopCat.Presheaf.stalk (cokernel f.hom) x :=
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso e).trans e2
  exact ⟨fun h => IsZero.of_iso h eAC.symm, fun h => IsZero.of_iso h eAC⟩
end N14
theorem stalk_sheafCokernel_eq_presheaf : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (x : X), IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) ↔ IsZero (TopCat.Presheaf.stalk (cokernel f.hom) x)
  := @N14.stalk_sheafCokernel_eq_presheaf
namespace N15
theorem stalk_presheafCokernel_iff : ∀ {X : TopCat.{u}} (F G : TopCat.Presheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (x : X), IsZero (TopCat.Presheaf.stalk (cokernel f) x) ↔ IsZero (cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f)) := by
  intro X F G f x
  let e := CategoryTheory.Limits.PreservesCokernel.iso (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) f
  exact ⟨fun h => IsZero.of_iso h e.symm, fun h => IsZero.of_iso h e⟩
end N15
theorem stalk_presheafCokernel_iff : ∀ {X : TopCat.{u}} (F G : TopCat.Presheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (x : X), IsZero (TopCat.Presheaf.stalk (cokernel f) x) ↔ IsZero (cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f))
  := @N15.stalk_presheafCokernel_iff
namespace N13






theorem cokernel_stalk_iff : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (x : X), IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) ↔ IsZero (cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)) := by
  intro X F G f x
  exact (stalk_sheafCokernel_eq_presheaf F G f x).trans (stalk_presheafCokernel_iff F.1 G.1 f.hom x)
end N13
theorem cokernel_stalk_iff : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (x : X), IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) ↔ IsZero (cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom))
  := @N13.cokernel_stalk_iff
namespace N10



theorem stalk_cokernel_zero : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (x : X), (IsZero (TopCat.Presheaf.stalk G.1 x) ∨ IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) := by
  intro X F G f x h
  rw [cokernel_stalk_iff F G f x]
  rcases h with h | h
  · have : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom) := ⟨fun {_} g k _ => h.eq_of_src g k⟩
    exact CategoryTheory.Limits.isZero_cokernel_of_epi _
  · exact CategoryTheory.Limits.isZero_cokernel_of_epi _
end N10
theorem stalk_cokernel_zero : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G) (x : X), (IsZero (TopCat.Presheaf.stalk G.1 x) ∨ IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom)) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x)
  := @N10.stalk_cokernel_zero
namespace N6









theorem cokernel_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ (closure (U : Set X) \ (U : Set X)), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  by_cases hxU : x ∈ (U : Set X)
  · exact stalk_cokernel_zero F (pushRestrict F U) (unitPushRestrict F U) x (Or.inr (stalk_unitPushRestrict_iso F U x hxU))
  · exact stalk_cokernel_zero F (pushRestrict F U) (unitPushRestrict F U) x (Or.inl (stalk_pushRestrict_zero_outside F U x (fun h => hx ⟨h, hxU⟩)))
end N6
theorem cokernel_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∀ x ∉ (closure (U : Set X) \ (U : Set X)),
      IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N6.cokernel_stalk_zero
namespace N11
theorem kernel_factor_shortExact : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G), (ShortComplex.kernelSequence (Abelian.factorThruImage f)).ShortExact := by
  intro X _ F G f
  have : Epi (Abelian.factorThruImage f) := inferInstance
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (Abelian.factorThruImage f)) inferInstance this
end N11
theorem kernel_factor_shortExact : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G), (ShortComplex.kernelSequence (Abelian.factorThruImage f)).ShortExact
  := @N11.kernel_factor_shortExact
namespace N12
theorem image_cokernel_shortExact : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G), ∃ h : Abelian.image.ι f ≫ cokernel.π f = 0, (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) h).ShortExact := by
  intro X _ F G f
  have hz : Abelian.image.ι f ≫ cokernel.π f = 0 := by
    have h1 : Abelian.factorThruImage f ≫ (Abelian.image.ι f ≫ cokernel.π f) = 0 := by
      rw [← Category.assoc, Abelian.image.fac]
      exact cokernel.condition f
    exact (cancel_epi (Abelian.factorThruImage f)).1 (by rw [h1, comp_zero])
  refine ⟨hz, ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_exact_image_ι _).1 (ShortComplex.exact_cokernel f)) inferInstance inferInstance⟩
end N12
theorem image_cokernel_shortExact : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G), ∃ h : Abelian.image.ι f ≫ cokernel.π f = 0, (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) h).ShortExact
  := @N12.image_cokernel_shortExact
namespace N7






theorem surj_of_coker : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2)))
    (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G)
    (hQ : Subsingleton (Sheaf.H (cokernel f) (n + 1))) (y : Sheaf.H G (n + 1)),
    ∃ x : Sheaf.H F (n + 1), x.comp (Abelian.Ext.mk₀ f) (add_zero _) = y := by
  intro X _ n h2 F G f hQ y
  obtain ⟨hz, hS2⟩ := image_cokernel_shortExact F G f
  have hS1 := kernel_factor_shortExact F G f
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 y (hQ.elim _ _)
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : Sheaf.H F (n + 1), x₂.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero _) = x₁ :=
    Abelian.Ext.covariant_sequence_exact₃ _ hS1 x₁ rfl ((h2 _).elim _ _)
  have hcomp : Abelian.Ext.mk₀ f = (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero _) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  refine ⟨x₂, ?_⟩
  rw [hcomp, ← hx₁, ← hx₂, Abelian.Ext.comp_assoc]
  rfl
end N7
theorem surj_of_coker : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2)))
    (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G)
    (hQ : Subsingleton (Sheaf.H (cokernel f) (n + 1))) (y : Sheaf.H G (n + 1)),
    ∃ x : Sheaf.H F (n + 1), x.comp (Abelian.Ext.mk₀ f) (add_zero _) = y
  := @N7.surj_of_coker
namespace N3




















theorem surj_pushRestrict : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) (hnd : ∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (y : Sheaf.H (pushRestrict F U) (n + 1)), ∃ x : Sheaf.H F (n + 1), x.comp (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) = y := by
  intro X _ n h2 hnd F U y
  have hQ : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F U)) (n + 1)) :=
    hnd (closure (U : Set X) \ (U : Set X)) (frontier_isClosed U) (frontier_interior_empty U)
      (cokernel (unitPushRestrict F U)) (cokernel_stalk_zero F U)
  exact surj_of_coker n h2 F (pushRestrict F U) (unitPushRestrict F U) hQ y
end N3
theorem surj_pushRestrict : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (h2 : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) (hnd : ∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (y : Sheaf.H (pushRestrict F U) (n + 1)), ∃ x : Sheaf.H F (n + 1), x.comp (Abelian.Ext.mk₀ (unitPushRestrict F U)) (add_zero _) = y
  := @N3.surj_pushRestrict
namespace N0









theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hnd ι 𝔘 hcov κ F hLeray ω
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := surj_pushRestrict n h2 hnd F (𝔘 ω) y
    obtain ⟨c, hc, rfl⟩ := hLeray x
    have hc' := cechMap_cocycle (unitPushRestrict F (𝔘 ω)) 𝔘 n c hc
    rw [← hx, ← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    exact cech_contract_pushRestrict 𝔘 n κ F ω _ _
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
