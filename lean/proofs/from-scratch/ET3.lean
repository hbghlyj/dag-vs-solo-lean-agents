import Mathlib

/-! Framing experiment, wave 3 (expect-success framing), team run ET3: assembled final proof of the full goal from scratch (no pilot lemmas).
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

namespace N6
theorem h_image_exact : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), ∃ h : kernel.ι f ≫ Abelian.factorThruImage f = 0, (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) h).ShortExact := by
  intro X A B f
  have h : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    apply (cancel_mono (Abelian.image.ι f)).mp
    rw [Category.assoc, Abelian.image.fac, kernel.condition, zero_comp]
  refine ⟨h, ?_⟩
  have hlim : IsLimit (KernelFork.ofι (kernel.ι f) h) := by
    refine KernelFork.IsLimit.ofι' (kernel.ι f) h (fun {A'} k hk => ?_)
    have hk' : k ≫ f = 0 := by
      rw [← Abelian.image.fac f, ← Category.assoc, hk, zero_comp]
    exact ⟨kernel.lift f k hk', kernel.lift_ι f k hk'⟩
  have hexact : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) h).Exact :=
    ShortComplex.exact_of_f_is_kernel _ hlim
  exact ShortComplex.ShortExact.mk' hexact inferInstance inferInstance
end N6
theorem h_image_exact : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), ∃ h : kernel.ι f ≫ Abelian.factorThruImage f = 0, (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) h).ShortExact
  := @N6.h_image_exact
namespace N1



theorem h_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (m : ℕ), Subsingleton (Sheaf.H (kernel f) (m + 1)) → Subsingleton (Sheaf.H (cokernel f) m) → ∀ (x : Sheaf.H B m), ∃ y : Sheaf.H A m, Abelian.Ext.comp y (Abelian.Ext.mk₀ f) (add_zero m) = x := by
  intro X _ A B f m hK hC x
  have hS2 : (ShortComplex.mk (kernel.ι (cokernel.π f)) (cokernel.π f) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  obtain ⟨h1, hS1⟩ := h_image_exact f
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 x (Subsingleton.elim _ _)
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 x₁ rfl (Subsingleton.elim _ _)
  refine ⟨y, ?_⟩
  have hf := (Abelian.Ext.mk₀_comp_mk₀ (Abelian.factorThruImage f) (Abelian.image.ι f)).symm
  rw [Abelian.image.fac] at hf
  rw [← hx₁, ← hy, hf]
  exact (Abelian.Ext.comp_assoc y (Abelian.Ext.mk₀ (Abelian.factorThruImage f))
    (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) (add_zero 0) (by simp)).symm
end N1
theorem h_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (m : ℕ), Subsingleton (Sheaf.H (kernel f) (m + 1)) → Subsingleton (Sheaf.H (cokernel f) m) → ∀ (x : Sheaf.H B m), ∃ y : Sheaf.H A m, Abelian.Ext.comp y (Abelian.Ext.mk₀ f) (add_zero m) = x
  := @N1.h_ext_surj
namespace N2
theorem h_interior_frontier : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hV : IsOpen (interior (frontier (U : Set X))) := isOpen_interior
  have hxc : x ∈ closure (U : Set X) := frontier_subset_closure (interior_subset hx)
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hxc _ hV hx
  have hdisj : (U : Set X) ∩ frontier (U : Set X) = ∅ := U.isOpen.inter_frontier_eq
  have hy3 : y ∈ frontier (U : Set X) := interior_subset hy1
  have hmem : y ∈ (U : Set X) ∩ frontier (U : Set X) := ⟨hy2, hy3⟩
  rw [hdisj] at hmem
  exact hmem
end N2
theorem h_interior_frontier : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N2.h_interior_frontier
namespace N3
theorem h_stalk_coker_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hloc := (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} (cokernel.π (unitPushRestrict F U))).mpr inferInstance
  have hSurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (cokernel.π (unitPushRestrict F U)).hom).mp hloc x
  have hcomp : ∀ (W : Opens X) (a : ToType (F.1.obj (op W))),
      ConcreteCategory.hom ((cokernel.π (unitPushRestrict F U)).hom.app (op W)) (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op W)) a) = 0 := by
    intro W a
    have h1 : ((unitPushRestrict F U) ≫ cokernel.π (unitPushRestrict F U)).hom.app (op W) = (0 : F ⟶ cokernel (unitPushRestrict F U)).hom.app (op W) := by
      rw [cokernel.condition]
    have h2 := ConcreteCategory.congr_hom h1 a
    exact h2.trans (by simp)
  have hsub : ∀ W : Opens X, W ⊓ U = ⊥ → ∀ a b : ToType ((pushRestrict F U).1.obj (op W)), a = b := by
    intro W hW' a b
    haveI := AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEqEmpty F hW').isZero
    exact Subsingleton.elim (α := ToType (F.1.obj (op (W ⊓ U)))) a b
  have hzero : ∀ g, ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) g = 0 := by
    intro g
    obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 g
    by_cases hxU : x ∈ U
    · have hW : x ∈ V ⊓ U := ⟨m, hxU⟩
      have e2 : ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x m) s
          = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hW)
              (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op (V ⊓ U))) s) := by
        exact (ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE inf_le_left : V ⊓ U ⟶ V) x hW) s).symm
      have e3 : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom)
            (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hW)
              (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op (V ⊓ U))) s))
          = ConcreteCategory.hom (TopCat.Presheaf.germ (cokernel (unitPushRestrict F U)).1 (V ⊓ U) x hW)
              (ConcreteCategory.hom ((cokernel.π (unitPushRestrict F U)).hom.app (op (V ⊓ U)))
                (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op (V ⊓ U))) s)) :=
        ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hW (cokernel.π (unitPushRestrict F U)).hom) _
      rw [e2, e3, hcomp (V ⊓ U) s]
      exact map_zero _
    · let Z : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
      have hxcl : x ∉ closure (U : Set X) := by
        intro hc
        apply hx
        rw [frontier]
        refine ⟨hc, fun hi => hxU ?_⟩
        rw [U.isOpen.interior_eq] at hi
        exact hi
      have hxZ : x ∈ V ⊓ Z := ⟨m, hxcl⟩
      have hbot : (V ⊓ Z) ⊓ U = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        exact absurd (subset_closure hy.2 : y ∈ closure (U : Set X)) hy.1.2
      have e4 : ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x m) s
          = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ Z) x hxZ)
              (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE inf_le_left : V ⊓ Z ⟶ V).op) s) := by
        exact (ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE inf_le_left : V ⊓ Z ⟶ V) x hxZ) s).symm
      have hb : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE inf_le_left : V ⊓ Z ⟶ V).op) s = 0 :=
        hsub (V ⊓ Z) hbot _ 0
      rw [e4, hb, map_zero]
      exact map_zero _
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => ?_⟩
  obtain ⟨g, rfl⟩ := hSurj a
  obtain ⟨g', rfl⟩ := hSurj b
  rw [hzero g, hzero g']
end N3
theorem h_stalk_coker_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N3.h_stalk_coker_zero
namespace N4
theorem ET3z_abs {M : Type*} [AddCommGroup M] (p : ℕ) (Φ : Fin (p+3) → Fin (p+2) → M)
    (hΦ : ∀ (j : Fin (p+3)) (k : Fin (p+2)) (h : (j:ℕ) ≤ (k:ℕ)), Φ j k = Φ k.succ ⟨j, by have := k.isLt; omega⟩) :
    ∑ j : Fin (p+3), ∑ k : Fin (p+2), ((-1 : ℤ) ^ ((j:ℕ) + (k:ℕ))) • Φ j k = 0 := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution
    (fun x _ => if h : (x.1:ℕ) ≤ (x.2:ℕ) then (x.2.succ, ⟨(x.1:ℕ), by have := x.2.isLt; omega⟩)
      else (⟨(x.2:ℕ), by have := x.2.isLt; omega⟩, ⟨(x.1:ℕ) - 1, by have := x.1.isLt; omega⟩)) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ _
    have hj := j.isLt
    have hk := k.isLt
    by_cases h : (j:ℕ) ≤ (k:ℕ)
    · dsimp only
      rw [dif_pos h, ← hΦ j k h, ← add_smul]
      simp only [Fin.val_succ]
      rw [show (k:ℕ) + 1 + (j:ℕ) = ((j:ℕ) + (k:ℕ)) + 1 by ring, pow_succ]
      ring_nf
      rw [zero_smul]
    · dsimp only
      rw [dif_neg h]
      have hk2 : (k:ℕ) ≤ (j:ℕ) - 1 := by omega
      have H := hΦ ⟨(k:ℕ), by omega⟩ ⟨(j:ℕ) - 1, by omega⟩ (by simp only []; omega)
      have e1 : (Fin.succ (⟨(j:ℕ) - 1, by omega⟩ : Fin (p+2))) = j := Fin.ext (by simp; omega)
      rw [e1] at H
      simp only [Fin.eta] at H
      rw [H, ← add_smul]
      have key : ∀ a : ℕ, (-1:ℤ)^(a+1) + (-1:ℤ)^a = 0 := fun a => by rw [pow_succ]; ring
      rw [show (j:ℕ) + (k:ℕ) = ((k:ℕ) + ((j:ℕ) - 1)) + 1 by omega, key, zero_smul]
  · rintro ⟨j, k⟩ _ _
    dsimp only
    split_ifs with h
    · intro heq
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ] at heq
      omega
    · intro heq
      simp only [Prod.mk.injEq, Fin.ext_iff] at heq
      omega
  · intro x _; exact Finset.mem_univ _
  · rintro ⟨j, k⟩ _
    have hj := j.isLt
    have hk := k.isLt
    by_cases h : (j:ℕ) ≤ (k:ℕ)
    · rw [dif_pos h]
      dsimp only
      split_ifs with h2
      all_goals first
        | (exfalso; simp only [Fin.val_succ] at h2; omega)
        | (simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_mk]; omega)
        | rfl
    · rw [dif_neg h]
      dsimp only
      split_ifs with h2
      · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · show (j:ℕ) - 1 + 1 = (j:ℕ)
          omega
        · rfl
      · exact absurd (show (k:ℕ) ≤ (j:ℕ) - 1 by omega) h2

theorem ET3z_le {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {n q : ℕ} (σ : Fin (n+1) → ι)
    (g : Fin (q+1) → Fin (n+1)) : cechInter U σ ≤ cechInter U (σ ∘ g) :=
  le_iInf fun i => iInf_le (fun j => U (σ j)) (g i)

theorem ET3z_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  show (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x = _
  rw [← F.map_comp]
  rfl

theorem ET3z_E_eq {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p) {A : Opens X} {τ τ' : Fin (p+1) → ι}
    (h : A ≤ cechInter U τ) (h' : A ≤ cechInter U τ') (e : τ = τ') :
    (F.map (homOfLE h).op).hom (b τ) = (F.map (homOfLE h').op).hom (b τ') := by
  subst e
  rfl

theorem ET3z_simp {p : ℕ} (j : Fin (p+3)) (k : Fin (p+2)) (h : (j:ℕ) ≤ (k:ℕ)) :
    j.succAbove ∘ k.succAbove = (k.succ).succAbove ∘ (⟨(j:ℕ), by have := k.isLt; omega⟩ : Fin (p+2)).succAbove := by
  funext i
  apply Fin.ext
  simp only [Function.comp_apply]
  unfold Fin.succAbove
  split_ifs <;> simp only [Fin.lt_def, Fin.coe_castSucc, Fin.val_succ, Fin.val_mk] at * <;> omega

theorem ET3z_hPhi {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p) (σ : Fin (p+3) → ι)
    (j : Fin (p+3)) (k : Fin (p+2)) (h : (j:ℕ) ≤ (k:ℕ)) :
    (F.map (homOfLE (ET3z_le U σ (j.succAbove ∘ k.succAbove))).op).hom (b (σ ∘ (j.succAbove ∘ k.succAbove)))
      = (F.map (homOfLE (ET3z_le U σ ((k.succ).succAbove ∘ (⟨(j:ℕ), by have := k.isLt; omega⟩ : Fin (p+2)).succAbove))).op).hom
          (b (σ ∘ ((k.succ).succAbove ∘ (⟨(j:ℕ), by have := k.isLt; omega⟩ : Fin (p+2)).succAbove))) :=
  ET3z_E_eq F U p b _ _ (congrArg (fun g => σ ∘ g) (ET3z_simp j k h))

theorem h_cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0 := by
  intro X ι F U p b
  refine funext fun σ => ?_
  have H := ET3z_abs p (fun j k => (F.map (homOfLE (ET3z_le U σ (j.succAbove ∘ k.succAbove))).op).hom
    (b (σ ∘ (j.succAbove ∘ k.succAbove)))) (fun j k h => ET3z_hPhi F U p b σ j k h)
  simp only [cechD, Pi.zero_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add, ET3z_comp]
  exact H
end N4
theorem h_cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain F 𝔘 p), cechD F 𝔘 (p + 1) (cechD F 𝔘 p b) = 0
  := @N4.h_cechD_cechD
namespace N5
theorem h_cech_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  intro X ι F 𝔘 ω n c hc
  have res_comp : ∀ {A B C : Opens X} (h₁ : A ≤ B) (h₂ : B ≤ C) (s : F.1.obj (op C)), (F.1.map (homOfLE h₁).op).hom ((F.1.map (homOfLE h₂).op).hom s) = (F.1.map (homOfLE (h₁.trans h₂)).op).hom s := by
    intro A B C h₁ h₂ s
    rw [show (homOfLE (h₁.trans h₂)).op = (homOfLE h₂).op ≫ (homOfLE h₁).op from rfl, F.1.map_comp]
    rfl
  have hcongr : ∀ (A : Opens X) (τ τ' : Fin (n + 2) → ι) (h : τ = τ') (hA : A ≤ cechInter 𝔘 τ) (hA' : A ≤ cechInter 𝔘 τ'), (F.1.map (homOfLE hA).op).hom (c τ) = (F.1.map (homOfLE hA').op).hom (c τ') := by
    intro A τ τ' h hA hA'
    subst h
    rfl
  have hcons_inf : ∀ {p : ℕ} (τ : Fin (p + 1) → ι), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι) := by
    intro p τ
    unfold cechInter
    refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => exact inf_le_right
    | succ j => exact inf_le_left.trans (iInf_le (fun k => 𝔘 (τ k)) j)
  refine ⟨fun τ => (F.1.map (homOfLE (hcons_inf τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hcyc : (∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j)).op).hom (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ j.succAbove))) = 0 := congrArg (fun f => f (Fin.cons ω σ : Fin (n + 3) → ι)) hc
  have hr := congrArg (fun y => (F.1.map (homOfLE (hcons_inf σ)).op).hom y) hcyc
  simp only [map_sum, map_zsmul, map_zero] at hr
  rw [Fin.sum_univ_succ] at hr
  have hzero : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext i
    simp
  have hidx : ∀ x : Fin (n + 2), (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ x).succAbove = (Fin.cons ω (σ ∘ x.succAbove) : Fin (n + 2) → ι) := by
    intro x
    funext i
    induction i using Fin.cases with
    | zero => simp [Fin.succAbove_of_castSucc_lt]
    | succ j => simp [Fin.succ_succAbove_succ]
  have hX : ∀ x : Fin (n + 2), cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ x.succAbove) : Fin (n + 2) → ι) :=
    fun x => (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ x)).trans (hcons_inf _)
  have e0 : (F.1.map (homOfLE (hcons_inf σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove))) = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [res_comp]
    exact hcongr _ _ _ hzero _ _
  have ex : ∀ x : Fin (n + 2), (F.1.map (homOfLE (hcons_inf σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) (Fin.succ x))).op).hom (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ x).succAbove))) = (F.1.map (homOfLE (hX x)).op).hom (c (Fin.cons ω (σ ∘ x.succAbove) : Fin (n + 2) → ι)) := by
    intro x
    rw [res_comp]
    exact hcongr _ _ _ (hidx x) _ _
  have hG : ∀ x : Fin (n + 2), (((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ x)).op).hom ((F.1.map (homOfLE (hcons_inf (σ ∘ x.succAbove))).op).hom (c (Fin.cons ω (σ ∘ x.succAbove) : Fin (n + 2) → ι)))) = (F.1.map (homOfLE (hX x)).op).hom (c (Fin.cons ω (σ ∘ x.succAbove) : Fin (n + 2) → ι)) := by
    intro x
    exact res_comp (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ x)) (hcons_inf (σ ∘ x.succAbove)) _
  simp only [cechD, cechMap, unitPushRestrict, unitRestrictPush]
  simp only [hG]
  rw [e0] at hr
  simp only [ex] at hr
  simp only [Fin.val_succ, Fin.val_zero, pow_succ, pow_zero, one_smul, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib] at hr
  rw [← sub_eq_add_neg, sub_eq_zero] at hr
  exact hr.symm
end N5
theorem h_cech_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
  := @N5.h_cech_coboundary
namespace N0















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimNW ι 𝔘 _ κ F hLeray ω
  have hsurj : ∀ x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), ∃ y : Sheaf.H F (n + 1),
      Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = x :=
    fun x => h_ext_surj (unitPushRestrict F (𝔘 ω)) (n + 1)
      (hdim _)
      (hdimNW (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (h_interior_frontier (𝔘 ω)) _
        (fun y hy => h_stalk_coker_zero F (𝔘 ω) y hy)) x
  have hB : ∀ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    obtain ⟨b, hb⟩ := h_cech_coboundary F 𝔘 ω n c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [← hb]; exact h_cechD_cechD _ 𝔘 n b
    have key : ∀ (Y : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
        (hY : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) Y = 0),
        Y = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) Y hY = 0 := by
      rintro Y hY rfl
      exact κ.map_coboundary _ b _
    exact (κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc').symm.trans (key _ hc' hb.symm)
  refine ⟨fun y y' => ?_⟩
  have h0 : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    rw [← hx]
    exact hB x
  exact (h0 y).trans (h0 y').symm
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
