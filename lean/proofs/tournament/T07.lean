import Mathlib

/-! No-outline target, team run T07 (framing stage, v7.4, xhigh, stop rule + true record): assembled final proof of the full goal from scratch, with no proof outline in the prompt.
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
theorem bdry_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (closure (U : Set X) ∩ (U : Set X)ᶜ) = ∅ := by
  intro X U
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hxB : x ∈ closure (U : Set X) ∩ (U : Set X)ᶜ := interior_subset hx
  obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.1 hxB.1 _ isOpen_interior hx
  exact (interior_subset hyW).2 hyU
end N1
theorem bdry_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (closure (U : Set X) ∩ (U : Set X)ᶜ) = ∅
  := @N1.bdry_interior_empty
namespace N2
theorem sheaf_empty_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (A : Opens X) (hA : A = ⊥)
    (s : F.1.obj (op A)) : s = 0 := by
  subst hA
  have h := (TopCat.Sheaf.isTerminalOfEmpty F).isZero
  haveI := AddCommGrpCat.subsingleton_of_isZero h
  exact Subsingleton.elim s 0

theorem pushRestrict_stalk_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hx : x ∉ closure (U : Set X))
    (g : ((TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u}))) : g = 0 := by
  obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 g
  let O : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxO : x ∈ O := hx
  have hW : x ∈ V ⊓ O := ⟨m, hxO⟩
  have hle : V ⊓ O ≤ V := inf_le_left
  have hres := TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE hle) x hW
  have hO : (V ⊓ O) ⊓ U = ⊥ := by
    apply TopologicalSpace.Opens.ext
    ext y
    simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot, Set.mem_inter_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hyO⟩, hyU⟩
    exact hyO (subset_closure hyU)
  have hs0 : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE hle).op) s = 0 :=
    sheaf_empty_zero F ((V ⊓ O) ⊓ U) hO _
  have h2 := ConcreteCategory.congr_hom hres s
  simp only [ConcreteCategory.comp_apply] at h2
  rw [← h2, hs0, map_zero]

theorem unit_stalk_surj {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hxU : x ∈ U) :
    Function.Surjective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro t
  obtain ⟨V, m, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hW : x ∈ V ⊓ U := ⟨m, hxU⟩
  let s' : F.1.obj (op (V ⊓ U)) := s
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hW) s', ?_⟩
  have key := ConcreteCategory.congr_hom
    (TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hW (unitPushRestrict F U).hom) s'
  have h2 := ConcreteCategory.congr_hom
    (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW) s
  simp only [ConcreteCategory.comp_apply] at h2
  exact key.trans (h2.trans hs)

theorem coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) ∩ (U : Set X)ᶜ → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hloc : TopCat.Presheaf.IsLocallySurjective (cokernel.π (unitPushRestrict F U)).hom :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} (cokernel.π (unitPushRestrict F U))).mpr
      inferInstance
  have hsurj : Function.Surjective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom)) :=
    (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp hloc x
  have hfπ : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
    congrArg (fun φ => φ.hom) (cokernel.condition (unitPushRestrict F U))
  have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 := by
    rw [← Functor.map_comp, hfπ, Functor.map_zero]
  have allzero : ∀ t : ((TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x : AddCommGrpCat.{u})),
      t = 0 := by
    intro t
    obtain ⟨g, rfl⟩ := hsurj t
    by_cases hxU : x ∈ U
    · obtain ⟨h, rfl⟩ := unit_stalk_surj F U x hxU g
      have h0 := ConcreteCategory.congr_hom hcomp h
      simp only [ConcreteCategory.comp_apply] at h0
      exact h0
    · have hxc : x ∉ closure (U : Set X) := fun hc => hx ⟨hc, hxU⟩
      have hg : g = 0 := pushRestrict_stalk_zero F U x hxc g
      rw [hg]
      exact map_zero _
  haveI : Subsingleton ((TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x : AddCommGrpCat.{u})) :=
    ⟨fun a b => (allzero a).trans (allzero b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N2
theorem coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) ∩ (U : Set X)ᶜ →
    IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.coker_stalk_zero
namespace N3
theorem ext_surj_of_coker : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G), (∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) → Subsingleton (Sheaf.H (cokernel f) (n + 1)) → ∀ x : Sheaf.H G (n + 1), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ f) (add_zero _) = x := by
  intro X _ n F G f hK hQ x
  have hS1 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_kernel (cokernel.π f))
  have hS2 : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage f)) (Abelian.factorThruImage f)
      (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_kernel _)
  have hK' := hK (kernel (Abelian.factorThruImage f))
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS1 x (Subsingleton.elim _ _)
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS2 x₁ (n₁ := n + 2) rfl (Subsingleton.elim _ _)
  refine ⟨y, ?_⟩
  rw [← hx₁, ← hy, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
    Abelian.image.fac f]
end N3
theorem ext_surj_of_coker : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (F G : TopCat.Sheaf AddCommGrpCat.{u} X) (f : F ⟶ G),
    (∀ K : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H K (n + 2))) →
    Subsingleton (Sheaf.H (cokernel f) (n + 1)) →
    ∀ x : Sheaf.H G (n + 1), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ f) (add_zero _) = x
  := @N3.ext_surj_of_coker
namespace N4
theorem cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0 := by
  intro X ι F G f 𝔘 p c hc
  funext σ
  have hσ : cechD F.1 𝔘 (p + 1) c σ = 0 := congrFun hc σ
  have key : (f.hom.app (op (cechInter 𝔘 σ))).hom (cechD F.1 𝔘 (p + 1) c σ)
      = cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) σ := by
    simp only [cechD, cechMap, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact congrArg (fun φ => φ.hom (c (σ ∘ k.succAbove)))
      (f.hom.naturality (homOfLE (cechInter_le 𝔘 σ k)).op)
  rw [hσ, map_zero] at key
  exact key.symm
end N4
theorem cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)),
    cechD F.1 𝔘 (p + 1) c = 0 → cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0
  := @N4.cechMap_cocycle
namespace N6
theorem cech_le_cons {X : TopCat.{u}} {ι : Type v} {n : ℕ} (𝔘 : ι → Opens X) (ω : ι) (ρ : Fin (n + 1) → ι) :
    cechInter 𝔘 ρ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω ρ : Fin (n + 2) → ι) ⊓ 𝔘 ω := by
  refine le_inf ?_ inf_le_right
  unfold cechInter
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => simp
  | succ j => exact le_trans inf_le_left (iInf_le (fun m => 𝔘 (ρ m)) j)

theorem cech_cons_le {X : TopCat.{u}} {ι : Type v} {n : ℕ} (𝔘 : ι → Opens X) (ω : ι) (ρ : Fin (n + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω ρ : Fin (n + 2) → ι) ≤ cechInter 𝔘 ρ := by
  unfold cechInter
  refine le_iInf fun k => ?_
  exact iInf_le (fun m : Fin (n + 2) => 𝔘 ((Fin.cons ω ρ : Fin (n + 2) → ι) m)) k.succ

theorem cons_comp_succ_succAbove {ι : Type v} {n : ℕ} (ω : ι) (τ : Fin (n + 2) → ι) (k : Fin (n + 2)) :
    (Fin.cons ω τ : Fin (n + 3) → ι) ∘ (Fin.succ k).succAbove = Fin.cons ω (τ ∘ k.succAbove) := by
  funext m
  induction m using Fin.cases with
  | zero => simp
  | succ i => simp [Fin.succ_succAbove_succ]

theorem F_map_comp_homOfLE {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h₁ : A ≤ B) (h₂ : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h₁).op).hom ((F.map (homOfLE h₂).op).hom x) = (F.map (homOfLE (h₁.trans h₂)).op).hom x := by
  calc (F.map (homOfLE h₁).op).hom ((F.map (homOfLE h₂).op).hom x)
      = (F.map ((homOfLE h₂).op ≫ (homOfLE h₁).op)).hom x := by rw [F.map_comp]; rfl
    _ = (F.map (homOfLE (h₁.trans h₂)).op).hom x := rfl

theorem F_map_refl {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A : Opens X} (h : A ≤ A)
    (x : F.obj (op A)) : (F.map (homOfLE h).op).hom x = x := by
  have e : (homOfLE h).op = 𝟙 (op A) := rfl
  rw [e, F.map_id]
  rfl

theorem cech_val_congr {X : TopCat.{u}} {ι : Type v} {q : ℕ} (G : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (c : CechCochain G 𝔘 q) {σ₁ σ₂ : Fin (q + 1) → ι} (h : σ₁ = σ₂) {V : Opens X}
    (h₁ : V ≤ cechInter 𝔘 σ₁) (h₂ : V ≤ cechInter 𝔘 σ₂) :
    (G.map (homOfLE h₁).op).hom (c σ₁) = (G.map (homOfLE h₂).op).hom (c σ₂) := by
  subst h
  rfl

/-- Transport of a cochain value from the cone of ω ⊓ cechInter ρ down to cechInter ρ (both sections equal F(… ⊓ U)). -/
def cechTr {X : TopCat.{u}} {ι : Type v} {n : ℕ} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι)
    (ρ : Fin (n + 1) → ι) :
    (restrictPush F (𝔘 ω)).obj (op (cechInter 𝔘 (Fin.cons ω ρ : Fin (n + 2) → ι)))
      ⟶ (restrictPush F (𝔘 ω)).obj (op (cechInter 𝔘 ρ)) :=
  F.map (homOfLE (cech_le_cons 𝔘 ω ρ)).op

theorem cech_tr_res0 {X : TopCat.{u}} {ι : Type v} {n : ℕ} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (τ : Fin (n + 1) → ι)
    (h0 : cechInter 𝔘 (Fin.cons ω τ : Fin (n + 2) → ι) ≤ cechInter 𝔘 τ)
    (x : (restrictPush F (𝔘 ω)).obj (op (cechInter 𝔘 τ))) :
    (cechTr F 𝔘 ω τ).hom (((restrictPush F (𝔘 ω)).map (homOfLE h0).op).hom x) = x := by
  unfold cechTr
  have h₁ := cech_le_cons 𝔘 ω τ
  have h₂ := inf_le_inf_right (𝔘 ω) h0
  exact (F_map_comp_homOfLE F h₁ h₂ x).trans (F_map_refl F (h₁.trans h₂) x)

theorem cech_tr_comm {X : TopCat.{u}} {ι : Type v} {m : ℕ} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (τ : Fin (m + 2) → ι) (k : Fin (m + 2))
    (hs : cechInter 𝔘 (Fin.cons ω τ : Fin (m + 3) → ι) ≤ cechInter 𝔘 (Fin.cons ω (τ ∘ k.succAbove) : Fin (m + 2) → ι))
    (y : (restrictPush F (𝔘 ω)).obj (op (cechInter 𝔘 (Fin.cons ω (τ ∘ k.succAbove) : Fin (m + 2) → ι)))) :
    (cechTr F 𝔘 ω τ).hom (((restrictPush F (𝔘 ω)).map (homOfLE hs).op).hom y)
      = ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 τ k)).op).hom
          ((cechTr F 𝔘 ω (τ ∘ k.succAbove)).hom y) := by
  unfold cechTr
  have h₁ := cech_le_cons 𝔘 ω τ
  have h₂ := inf_le_inf_right (𝔘 ω) hs
  have h₃ := inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 τ k)
  have h₄ := cech_le_cons 𝔘 ω (τ ∘ k.succAbove)
  exact (F_map_comp_homOfLE F h₁ h₂ y).trans (F_map_comp_homOfLE F h₃ h₄ y).symm

/-- Prepending ω: b ρ is c (ω, ρ) transported from U ⊓ cechInter ρ to cechInter ρ. -/
def cechB {X : TopCat.{u}} {ι : Type v} {p : ℕ} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (c : CechCochain (restrictPush F (𝔘 ω)) 𝔘 (p + 1)) :
    CechCochain (restrictPush F (𝔘 ω)) 𝔘 p :=
  fun ρ => (cechTr F 𝔘 ω ρ).hom (c (Fin.cons ω ρ))

theorem cech_homotopy {X : TopCat.{u}} {ι : Type v} {p : ℕ} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (c : CechCochain (restrictPush F (𝔘 ω)) 𝔘 (p + 1))
    (hc : cechD (restrictPush F (𝔘 ω)) 𝔘 (p + 1) c = 0) (τ : Fin (p + 2) → ι) :
    cechD (restrictPush F (𝔘 ω)) 𝔘 p (cechB F 𝔘 ω c) τ = c τ := by
  have hcyc := congrFun hc (Fin.cons ω τ)
  simp only [cechD] at hcyc
  rw [Fin.sum_univ_succ] at hcyc
  have hs : ∀ k : Fin (p + 2), cechInter 𝔘 (Fin.cons ω τ : Fin (p + 3) → ι)
      ≤ cechInter 𝔘 (Fin.cons ω (τ ∘ k.succAbove) : Fin (p + 2) → ι) := fun k => by
    rw [← cons_comp_succ_succAbove ω τ k]
    exact cechInter_le 𝔘 _ (Fin.succ k)
  have e0 : ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ : Fin (p + 3) → ι) 0)).op).hom
      (c ((Fin.cons ω τ : Fin (p + 3) → ι) ∘ (0 : Fin (p + 3)).succAbove))
      = ((restrictPush F (𝔘 ω)).map (homOfLE (cech_cons_le 𝔘 ω τ)).op).hom (c τ) :=
    cech_val_congr _ 𝔘 c (by funext i; simp) _ _
  have eS : ∀ k : Fin (p + 2), ((-1 : ℤ) ^ ((Fin.succ k : Fin (p + 3)) : ℕ)) •
      ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ : Fin (p + 3) → ι) (Fin.succ k))).op).hom
        (c ((Fin.cons ω τ : Fin (p + 3) → ι) ∘ (Fin.succ k).succAbove))
      = ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
        ((restrictPush F (𝔘 ω)).map (homOfLE (hs k)).op).hom (c (Fin.cons ω (τ ∘ k.succAbove) : Fin (p + 2) → ι)) := by
    intro k
    rw [Fin.val_succ, cech_val_congr _ 𝔘 c (cons_comp_succ_succAbove ω τ k) _ (hs k)]
  rw [e0, Finset.sum_congr rfl (fun k _ => eS k)] at hcyc
  have hA : ((-1 : ℤ) ^ (((0 : Fin (p + 1 + 2)) : ℕ))) • ((restrictPush F (𝔘 ω)).map (homOfLE (cech_cons_le 𝔘 ω τ)).op).hom (c τ)
      + ∑ k : Fin (p + 2), ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
        ((restrictPush F (𝔘 ω)).map (homOfLE (hs k)).op).hom (c (Fin.cons ω (τ ∘ k.succAbove) : Fin (p + 2) → ι))
      = 0 := hcyc
  have hz := congrArg (cechTr F 𝔘 ω τ).hom hA
  simp only [map_add, map_sum, map_zsmul, map_zero] at hz
  rw [cech_tr_res0 F 𝔘 ω τ (cech_cons_le 𝔘 ω τ) (c τ)] at hz
  have hs0 : ((-1 : ℤ) ^ (((0 : Fin (p + 1 + 2)) : ℕ))) • c τ = c τ := by simp
  rw [hs0] at hz
  have hT : ∀ k : Fin (p + 2), ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
      ((cechTr F 𝔘 ω τ).hom
        (((restrictPush F (𝔘 ω)).map (homOfLE (hs k)).op).hom (c (Fin.cons ω (τ ∘ k.succAbove) : Fin (p + 2) → ι))))
      = ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
        ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 τ k)).op).hom (cechB F 𝔘 ω c (τ ∘ k.succAbove)) := by
    intro k
    rw [cech_tr_comm F 𝔘 ω τ k (hs k)]
    rfl
  rw [Finset.sum_congr rfl (fun k _ => hT k)] at hz
  have hneg : ∀ k : Fin (p + 2), ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
      ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 τ k)).op).hom (cechB F 𝔘 ω c (τ ∘ k.succAbove))
      = -(((-1 : ℤ) ^ (k : ℕ)) •
        ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 τ k)).op).hom (cechB F 𝔘 ω c (τ ∘ k.succAbove))) := by
    intro k
    rw [pow_succ, mul_smul, neg_one_smul, smul_neg]
  rw [Finset.sum_congr rfl (fun k _ => hneg k), Finset.sum_neg_distrib] at hz
  show ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 τ k)).op).hom (cechB F 𝔘 ω c (τ ∘ k.succAbove)) = c τ
  exact (add_neg_eq_zero.mp hz).symm

theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (p : ℕ) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1)),
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1) c = 0 → ∃ b, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = c := by
  intro X ι 𝔘 F ω p c hc
  exact ⟨cechB F.1 𝔘 ω c, funext fun τ => cech_homotopy F.1 𝔘 ω c hc τ⟩
end N6
theorem cech_contract : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (p : ℕ) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1)),
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1) c = 0 → ∃ b, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = c
  := @N6.cech_contract
namespace N5




theorem cech_class_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (p : ℕ) (κ : CechComparison 𝔘 p) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1)) (hc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1) c = 0), κ.map (pushRestrict F (𝔘 ω)) c hc = 0 := by
  intro X _ ι 𝔘 p κ F ω c hc
  obtain ⟨b, hb⟩ := cech_contract 𝔘 F ω p c hc
  subst hb
  exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b hc
end N5
theorem cech_class_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v}
    (𝔘 : ι → Opens X) (p : ℕ) (κ : CechComparison 𝔘 p) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι)
    (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1))
    (hc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1) c = 0),
    κ.map (pushRestrict F (𝔘 ω)) c hc = 0
  := @N5.cech_class_zero
namespace N0




























theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hA hB ι 𝔘 _ κ F hLeray ω
  have hZclosed : IsClosed (closure ((𝔘 ω : Opens X) : Set X) ∩ ((𝔘 ω : Opens X) : Set X)ᶜ) :=
    isClosed_closure.inter (𝔘 ω).isOpen.isClosed_compl
  have hQ : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hB _ hZclosed (bdry_interior_empty (𝔘 ω)) (cokernel (unitPushRestrict F (𝔘 ω)))
      (fun x hx => coker_stalk_zero F (𝔘 ω) x hx)
  have hsurj := ext_surj_of_coker n F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) hA hQ
  have key : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), x = 0 := by
    intro x
    obtain ⟨y, hy⟩ := hsurj x
    obtain ⟨c, hc, rfl⟩ := hLeray y
    rw [← hy, ← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc (cechMap_cocycle _ _ n c hc)]
    exact cech_class_zero 𝔘 n κ F ω _ _
  exact ⟨fun a b => (key a).trans (key b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
