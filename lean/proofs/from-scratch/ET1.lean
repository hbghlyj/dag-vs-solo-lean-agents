import Mathlib

/-! Framing experiment, wave 1, team run ET1: assembled final proof of the full goal from scratch (no pilot lemmas).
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
set_option maxHeartbeats 1000000 in
theorem ext_mk0_surj : ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (Z A B : C) (f : A ⟶ B) (m : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) m) → Subsingleton (Abelian.Ext Z (kernel f) (m + 1)) → ∀ (y : Abelian.Ext Z B m), ∃ x : Abelian.Ext Z A m, Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero m) = y := by
  intro C _ _ _ Z A B f m hZ1 hZ2 y
  have hS2 := ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  have hz : y.comp (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero m) = 0 := by
    have := hZ1
    exact Subsingleton.elim _ _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS2 y hz
  have hzero : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    apply (cancel_mono (Abelian.image.ι f)).1
    simp [Abelian.image.fac, kernel.condition]
  have hexact1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hzero).Exact :=
    ShortComplex.exact_of_f_is_kernel _
      (KernelFork.IsLimit.ofι (kernel.ι f) hzero
        (fun {W'} g' eq' => kernel.lift f g' (by rw [← Abelian.image.fac f, ← Category.assoc, eq', zero_comp]))
        (fun g' eq' => kernel.lift_ι _ _ _)
        (fun g' eq' m' hm => (cancel_mono (kernel.ι f)).1 (by rw [hm, kernel.lift_ι])))
  have hS1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hzero).ShortExact :=
    ShortComplex.ShortExact.mk' hexact1 inferInstance inferInstance
  have hcond : x₁.comp (ShortComplex.ShortExact.extClass hS1) rfl = 0 := by
    haveI := hZ2
    exact Subsingleton.elim _ _
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS1 x₁ rfl hcond
  dsimp only at hx₁ hx₂
  refine ⟨x₂, ?_⟩
  calc Abelian.Ext.comp x₂ (Abelian.Ext.mk₀ f) (add_zero m)
      = Abelian.Ext.comp x₂ (Abelian.Ext.mk₀ (Abelian.factorThruImage f ≫ Abelian.image.ι f)) (add_zero m) := by
        rw [Abelian.image.fac]
    _ = Abelian.Ext.comp (Abelian.Ext.comp x₂ (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero m))
          (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) := by
        rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
    _ = Abelian.Ext.comp x₁ (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) := by
        rw [hx₂]
    _ = y := hx₁
end N1
theorem ext_mk0_surj : ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (Z A B : C) (f : A ⟶ B) (m : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) m) → Subsingleton (Abelian.Ext Z (kernel f) (m + 1)) → ∀ (y : Abelian.Ext Z B m), ∃ x : Abelian.Ext Z A m, Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero m) = y
  := @N1.ext_mk0_surj
namespace N2
open CategoryTheory Limits TopologicalSpace Opposite

theorem coker_unit_stalk_zero :
    ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
      x ∉ frontier (U : Set X) →
      IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  let η := unitPushRestrict F U
  let π := cokernel.π η
  let S := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have hepiS : Epi π := inferInstance
  have hloc := (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} π).mpr hepiS
  have hsurjπ := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks π.hom).mp hloc x
  have h0 : η.hom ≫ π.hom = 0 :=
    congrArg (fun f => f.hom) (cokernel.condition η)
  have hsurjη : Function.Surjective ⇑(S.map η.hom) := by
    by_cases hU : x ∈ (U : Set X)
    · intro t
      obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 t
      have hxVU : x ∈ V ⊓ U := ⟨hxV, hU⟩
      refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x hxVU s, ?_⟩
      show ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hxVU ≫ S.map η.hom) s = _
      rw [TopCat.Presheaf.stalkFunctor_map_germ]
      exact TopCat.Presheaf.germ_res_apply (pushRestrict F U).1
        (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxVU s
    · have hcl : x ∉ closure (U : Set X) :=
        fun h => hx (⟨h, by rw [U.isOpen.interior_eq]; exact hU⟩ : x ∈ closure (U : Set X) \ interior (U : Set X))
      let N : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
      have hbot : (⊥ : Sieve (⊥ : Opens X)) ∈ (Opens.grothendieckTopology X) (⊥ : Opens X) :=
        fun y hy => hy.elim
      have hG : ∀ t : S.obj (pushRestrict F U).1, t = 0 := by
        intro t
        obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 t
        have hWx : x ∈ V ⊓ N := ⟨hxV, hcl⟩
        have hWU : (V ⊓ N) ⊓ U = ⊥ := by
          apply TopologicalSpace.Opens.ext
          ext y
          exact ⟨fun h => absurd (subset_closure h.2) h.1.2, fun h => False.elim h⟩
        have hsub : ∀ a b : F.1.obj (op ((V ⊓ N) ⊓ U)), a = b := by
          rw [hWU]
          intro a b
          have hZ : IsZero (F.1.obj (op (⊥ : Opens X))) :=
            (CategoryTheory.Sheaf.isTerminalOfBotCover F (⊥ : Opens X) hbot).isZero
          let fa : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (F.1.obj (op (⊥ : Opens X))) :=
            AddCommGrpCat.ofHom
              { toFun := fun n => n.down • a
                map_zero' := by simp
                map_add' := fun m n => by simp [add_smul] }
          let fb : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (F.1.obj (op (⊥ : Opens X))) :=
            AddCommGrpCat.ofHom
              { toFun := fun n => n.down • b
                map_zero' := by simp
                map_add' := fun m n => by simp [add_smul] }
          have h1 := hZ.eq_of_tgt fa fb
          have h2 := ConcreteCategory.congr_hom h1 (ULift.up 1)
          simpa [fa, fb] using h2
        have key := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1
          (homOfLE (inf_le_left : V ⊓ N ≤ V)) x hWx s
        have hz0 : (ConcreteCategory.hom ((pushRestrict F U).1.map
            (homOfLE (inf_le_left : V ⊓ N ≤ V)).op)) s = 0 := hsub _ _
        rw [← key, hz0]
        exact map_zero _
      intro t
      exact ⟨0, by rw [map_zero]; exact (hG t).symm⟩
  have h1 : S.map η.hom ≫ S.map π.hom = 0 := by
    rw [← S.map_comp, h0, S.map_zero]
  have hzero : S.map π.hom = 0 := by
    apply ConcreteCategory.hom_ext
    intro t
    obtain ⟨s, rfl⟩ := hsurjη t
    have h2 := ConcreteCategory.congr_hom h1 s
    simpa using h2
  have hepi : Epi (S.map π.hom) := ConcreteCategory.epi_of_surjective _ hsurjπ
  exact @IsZero.of_epi_eq_zero _ _ _ _ _ (S.map π.hom) hepi hzero
end N2
theorem coker_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.coker_unit_stalk_zero
namespace N3
theorem interior_frontier_open : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  have hfr : ∀ y ∈ interior (frontier (U : Set X)), y ∈ closure (U : Set X) ∧ y ∉ (U : Set X) := by
    intro y hy
    have h := interior_subset hy
    rw [frontier, U.isOpen.interior_eq] at h
    exact h
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hxcl, _⟩ := hfr x hx
  rw [mem_closure_iff] at hxcl
  obtain ⟨y, hyW, hyU⟩ := hxcl _ isOpen_interior hx
  exact (hfr y hyW).2 hyU
end N3
theorem interior_frontier_open : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N3.interior_frontier_open
namespace N4
theorem cons_inter_eq {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) (n : ℕ)
    (σ : Fin (n + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω σ : Fin (n + 2) → ι) = cechInter 𝔘 σ ⊓ 𝔘 ω := by
  unfold cechInter
  apply le_antisymm
  · refine le_inf (le_iInf fun k => ?_) ?_
    · exact iInf_le_of_le k.succ (by rw [Fin.cons_succ])
    · exact iInf_le_of_le 0 (by rw [Fin.cons_zero])
  · refine le_iInf fun j => ?_
    induction j using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact inf_le_right
    | succ i =>
      have h1 : (⨅ k, 𝔘 (σ k)) ≤ 𝔘 (σ i) := iInf_le (fun k => 𝔘 (σ k)) i
      rw [Fin.cons_succ]
      exact inf_le_left.trans h1

def resMap {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X} (h : B ≤ A) :
    F.obj (op A) →+ F.obj (op B) :=
  (F.map (homOfLE h).op).hom

theorem resMap_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : B ≤ A) (h2 : C ≤ B) (x : F.obj (op A)) :
    resMap F h2 (resMap F h1 x) = resMap F (h2.trans h1) x := by
  have e : (homOfLE (h2.trans h1)).op = (homOfLE h1).op ≫ (homOfLE h2).op := rfl
  unfold resMap
  rw [e, F.map_comp]
  rfl

theorem cgen' {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (c : CechCochain F 𝔘 p) (s t : Fin (p + 1) → ι) (h : s = t)
    (A : Opens X) (hs : A ≤ cechInter 𝔘 s) (ht : A ≤ cechInter 𝔘 t) :
    resMap F hs (c s) = resMap F ht (c t) := by
  subst h
  rfl

theorem idx_zero {ι : Type v} (ω : ι) (m : ℕ) (τ : Fin (m + 1) → ι) :
    (Fin.cons ω τ : Fin (m + 2) → ι) ∘ (0 : Fin (m + 2)).succAbove = τ := by
  funext i
  simp [Fin.succAbove_zero]

theorem idx_succ {ι : Type v} (ω : ι) (m : ℕ) (τ : Fin (m + 1) → ι) (j : Fin (m + 1)) :
    (Fin.cons ω τ : Fin (m + 2) → ι) ∘ (Fin.succ j).succAbove = Fin.cons ω (τ ∘ j.succAbove) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [Fin.succ_succAbove_zero]
  | succ k => simp [Fin.succ_succAbove_succ]

theorem cechMap_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  intro X ι F 𝔘 ω n c hc
  refine ⟨fun σ => resMap F.1 (le_of_eq (cons_inter_eq 𝔘 ω n σ).symm) (c (Fin.cons ω σ)), ?_⟩
  funext τ
  have h1 : cechD F.1 𝔘 (n + 1) c (Fin.cons ω τ) = 0 := congrFun hc (Fin.cons ω τ)
  have h3 : ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) • resMap F.1 (cechInter_le 𝔘 (Fin.cons ω τ) k) (c (Fin.cons ω τ ∘ k.succAbove)) = 0 := h1
  have h4 := congrArg (resMap F.1 (le_of_eq (cons_inter_eq 𝔘 ω (n + 1) τ).symm)) h3
  rw [map_sum, map_zero] at h4
  simp only [map_zsmul, resMap_comp] at h4
  rw [Fin.sum_univ_succ, cgen' F.1 𝔘 c _ τ (idx_zero ω (n + 1) τ)] at h4
  have hX : ∀ j : Fin (n + 2), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (τ ∘ j.succAbove) : Fin (n + 2) → ι) := fun j => by
    rw [cons_inter_eq]
    exact inf_le_inf_right _ (cechInter_le 𝔘 τ j)
  have key : ∀ (j : Fin (n + 2)) (hs : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ ∘ (Fin.succ j).succAbove)),
      resMap F.1 hs (c (Fin.cons ω τ ∘ (Fin.succ j).succAbove)) = resMap F.1 (hX j) (c (Fin.cons ω (τ ∘ j.succAbove))) :=
    fun j hs => cgen' F.1 𝔘 c _ _ (idx_succ ω (n + 1) τ j) _ hs _
  simp only [key] at h4
  have hL : cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (fun σ => resMap F.1 (le_of_eq (cons_inter_eq 𝔘 ω n σ).symm) (c (Fin.cons ω σ))) τ = ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • resMap F.1 (hX j) (c (Fin.cons ω (τ ∘ j.succAbove))) := by
    unfold cechD
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact resMap_comp F.1 (le_of_eq (cons_inter_eq 𝔘 ω n (τ ∘ j.succAbove)).symm) (inf_le_inf_right _ (cechInter_le 𝔘 τ j)) (c (Fin.cons ω (τ ∘ j.succAbove)))
  rw [hL]
  show _ = resMap F.1 (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ) (c τ)
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib] at h4
  exact (add_neg_eq_zero.mp h4).symm
end N4
theorem cechMap_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
  := @N4.cechMap_unit_coboundary
namespace N5
theorem nat_apply_ex {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G)
    {A B : Opens X} (h : B ≤ A) (x : F.1.obj (op A)) :
    (G.1.map (homOfLE h).op).hom ((f.hom.app (op A)).hom x) =
      (f.hom.app (op B)).hom ((F.1.map (homOfLE h).op).hom x) := by
  have hn := f.hom.naturality (homOfLE h).op
  exact (ConcreteCategory.congr_hom hn x).symm

theorem cechD_cechMap : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 p), cechD G.1 𝔘 p (cechMap f.hom 𝔘 p c) = cechMap f.hom 𝔘 (p + 1) (cechD F.1 𝔘 p c) := by
  intro X ι F G f 𝔘 p c
  funext σ
  unfold cechD cechMap
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, nat_apply_ex]
end N5
theorem cechD_cechMap : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 p), cechD G.1 𝔘 p (cechMap f.hom 𝔘 p c) = cechMap f.hom 𝔘 (p + 1) (cechD F.1 𝔘 p c)
  := @N5.cechD_cechMap
namespace N6
theorem cechMap_zero {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) : cechMap f.hom 𝔘 p 0 = 0 := by
  funext σ
  exact map_zero (f.hom.app (op (cechInter 𝔘 σ))).hom
end N6
theorem cechMap_zero : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ), cechMap f.hom 𝔘 p 0 = 0
  := @N6.cechMap_zero
namespace N0


















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hnw ι 𝔘 hcov κ F hLeray ω
  have hco : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hnw (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (interior_frontier_open (𝔘 ω))
      (cokernel (unitPushRestrict F (𝔘 ω))) (fun x hx => coker_unit_stalk_zero F (𝔘 ω) x hx)
  have hk : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 1 + 1)) :=
    hdim (kernel (unitPushRestrict F (𝔘 ω)))
  have hsurj : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), ∃ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = y :=
    fun y => ext_mk0_surj _ _ _ _ _ hco hk y
  have hcob : ∀ (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0) (b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n),
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = d → κ.map (pushRestrict F (𝔘 ω)) d hd = 0 := by
    rintro d hd b rfl
    exact κ.map_coboundary _ b hd
  have hB : ∀ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [cechD_cechMap, hc, cechMap_zero]
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    obtain ⟨b, hb⟩ := cechMap_unit_coboundary F 𝔘 ω n c hc
    exact hcob _ hc' b hb
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    rw [← hx]
    exact hB x
  exact (h0 a).trans (h0 b).symm
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
