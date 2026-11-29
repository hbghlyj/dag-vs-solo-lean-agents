import Mathlib

/-! Framing experiment, wave 4 (true-record + emotional-stimuli framing), team run PT4: assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem kernel_factorThruImage_shortExact : ∀ {C : Type x} [Category.{v} C] [Abelian C] {A B : C} (f : A ⟶ B),
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by apply (cancel_mono (Abelian.image.ι f)).1; simp [Abelian.image.fac, kernel.condition])).ShortExact := by
  intro C _ _ A B f
  have w : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    apply (cancel_mono (Abelian.image.ι f)).1
    simp [kernel.condition]
  have hk : ∀ {W : C} (k : W ⟶ A), k ≫ Abelian.factorThruImage f = 0 → k ≫ f = 0 := by
    intro W k h
    rw [← Abelian.image.fac f, ← Category.assoc, h, zero_comp]
  have hS : IsLimit (KernelFork.ofι (kernel.ι f) w) :=
    KernelFork.IsLimit.ofι (kernel.ι f) w (fun {W'} g' hg' => kernel.lift f g' (hk g' hg'))
      (fun g' hg' => kernel.lift_ι f g' (hk g' hg'))
      (fun g' hg' m hm => by
        apply (cancel_mono (kernel.ι f)).1
        rw [hm, kernel.lift_ι])
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) w) hS) inferInstance inferInstance
end N6
theorem kernel_factorThruImage_shortExact : ∀ {C : Type x} [Category.{v} C] [Abelian C] {A B : C} (f : A ⟶ B),
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (by apply (cancel_mono (Abelian.image.ι f)).1; simp [Abelian.image.fac, kernel.condition])).ShortExact
  := @N6.kernel_factorThruImage_shortExact
namespace N1





/-- In an abelian category with Ext: if `Ext^k(Z, coker f)` and `Ext^(k+1)(Z, ker f)` vanish, then every class in `Ext^k(Z, B)` is `mk₀ f` pushed forward from `Ext^k(Z, A)`. -/
theorem ext_mk0_surjective : ∀ {C : Type x} [Category.{v} C] [Abelian C] [HasExt.{w} C] (Z A B : C) (f : A ⟶ B) (k : ℕ),
    Subsingleton (Abelian.Ext Z (cokernel f) k) → Subsingleton (Abelian.Ext Z (kernel f) (k + 1)) →
    ∀ y : Abelian.Ext Z B k, ∃ x : Abelian.Ext Z A k, x.comp (Abelian.Ext.mk₀ f) (add_zero k) = y := by
  intro C _ _ _ Z A B f k hQ hK y
  have E2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition (cokernel.π f))).ShortExact :=
    ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_exact_image_ι _).1 (ShortComplex.exact_cokernel f))
      inferInstance inferInstance
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z E2 y (Subsingleton.elim _ _)
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ Z (kernel_factorThruImage_shortExact f) x₁ (rfl : k + 1 = k + 1)
    (Subsingleton.elim _ _)
  refine ⟨x₂, ?_⟩
  rw [← hx₁, ← hx₂, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
  simp only [Abelian.image.fac]
end N1
theorem ext_mk0_surjective : ∀ {C : Type x} [Category.{v} C] [Abelian C] [HasExt.{w} C] (Z A B : C) (f : A ⟶ B) (k : ℕ),
    Subsingleton (Abelian.Ext Z (cokernel f) k) → Subsingleton (Abelian.Ext Z (kernel f) (k + 1)) →
    ∀ y : Abelian.Ext Z B k, ∃ x : Abelian.Ext Z A k, x.comp (Abelian.Ext.mk₀ f) (add_zero k) = y
  := @N1.ext_mk0_surjective
namespace N2
def pt4x_swapA {q : ℕ} (z : Fin (q+3) × Fin (q+2)) : Fin (q+3) × Fin (q+2) :=
  (⟨z.2.val, Nat.lt_of_lt_of_le z.2.isLt (by omega)⟩, ⟨z.1.val - 1, by have := z.1.isLt; omega⟩)

def pt4x_swapB {q : ℕ} (z : Fin (q+3) × Fin (q+2)) : Fin (q+3) × Fin (q+2) :=
  (⟨z.2.val + 1, by have := z.2.isLt; omega⟩, ⟨min z.1.val (q+1), by omega⟩)

theorem pt4x_sum_pairs_zero {M : Type*} [AddCommGroup M] (q : ℕ) (G : Fin (q+3) → Fin (q+2) → M)
    (hG : ∀ z : Fin (q+3) × Fin (q+2), z.2.val < z.1.val →
      G (pt4x_swapA z).1 (pt4x_swapA z).2 = -G z.1 z.2) :
    ∑ x, ∑ x1, G x x1 = 0 := by
  have e : ∑ x, ∑ x1, G x x1 = ∑ z : Fin (q+3) × Fin (q+2), G z.1 z.2 :=
    (Fintype.sum_prod_type' G).symm
  have split : ∑ z : Fin (q+3) × Fin (q+2), G z.1 z.2 =
      ∑ z ∈ Finset.univ.filter (fun z : Fin (q+3) × Fin (q+2) => z.2.val < z.1.val), G z.1 z.2
      + ∑ z ∈ Finset.univ.filter (fun z : Fin (q+3) × Fin (q+2) => ¬ z.2.val < z.1.val), G z.1 z.2 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have key : ∑ z ∈ Finset.univ.filter (fun z : Fin (q+3) × Fin (q+2) => ¬ z.2.val < z.1.val), G z.1 z.2
      = ∑ w ∈ Finset.univ.filter (fun z : Fin (q+3) × Fin (q+2) => z.2.val < z.1.val), -G w.1 w.2 := by
    refine Finset.sum_bij' (fun z _ => pt4x_swapB z) (fun w _ => pt4x_swapA w) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz
      have := z.1.isLt
      have := z.2.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pt4x_swapB]
      omega
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, pt4x_swapA]
      omega
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz
      have := z.1.isLt
      have := z.2.isLt
      apply Prod.ext <;> apply Fin.ext <;> simp only [pt4x_swapA, pt4x_swapB] <;> omega
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have := w.1.isLt
      have := w.2.isLt
      apply Prod.ext <;> apply Fin.ext <;> simp only [pt4x_swapA, pt4x_swapB] <;> omega
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz
      have := z.1.isLt
      have := z.2.isLt
      have hA : (pt4x_swapB z).2.val < (pt4x_swapB z).1.val := by
        simp only [pt4x_swapB]
        omega
      have hinv : pt4x_swapA (pt4x_swapB z) = z := by
        apply Prod.ext <;> apply Fin.ext <;> simp only [pt4x_swapA, pt4x_swapB] <;> omega
      have h1 := hG (pt4x_swapB z) hA
      rw [hinv] at h1
      exact h1
  rw [e, split, key, Finset.sum_neg_distrib, add_neg_cancel]

theorem pt4x_val_succAbove {n : ℕ} (p : Fin (n+1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 <;> simp_all [Fin.lt_def] <;> omega

theorem pt4x_succAbove_swap {q : ℕ} (z : Fin (q+3) × Fin (q+2)) (hz : z.2.val < z.1.val)
    (i : Fin (q+1)) :
    z.1.succAbove (z.2.succAbove i) = (pt4x_swapA z).1.succAbove ((pt4x_swapA z).2.succAbove i) := by
  apply Fin.ext
  have := z.1.isLt
  have := z.2.isLt
  have := i.isLt
  simp only [pt4x_val_succAbove, pt4x_swapA, Fin.val_mk]
  split_ifs <;> omega

theorem pt4x_restr_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (z : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom z)
      = (F.map (homOfLE (h1.trans h2)).op).hom z := by
  have := congrArg (fun t => AddCommGrpCat.Hom.hom t z) (F.map_comp (homOfLE h2).op (homOfLE h1).op)
  exact this.symm

theorem pt4x_restr_congr {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) {p : ℕ} (b : CechCochain F U p) (A : Opens X) (T T' : Fin (p+1) → ι)
    (h : T = T') (h1 : A ≤ cechInter U T) (h2 : A ≤ cechInter U T') :
    (F.map (homOfLE h1).op).hom (b T) = (F.map (homOfLE h2).op).hom (b T') := by
  subst h
  rfl

theorem pt4x_sign_swap {M : Type*} [AddCommGroup M] (a b : ℕ) (w : M) (ha : 1 ≤ a) :
    ((-1:ℤ)^b) • ((-1:ℤ)^(a-1)) • w = -(((-1:ℤ)^a) • ((-1:ℤ)^b) • w) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  module

theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p), cechD F U (p + 1) (cechD F U p b) = 0 := by
  intro X ι F U p b
  funext σ
  simp only [cechD, map_sum, map_zsmul, Finset.smul_sum]
  refine pt4x_sum_pairs_zero p (fun x x1 => ((-1:ℤ)^(x:ℕ)) • ((-1:ℤ)^(x1:ℕ)) •
    (F.map (homOfLE (cechInter_le U σ x)).op).hom
      ((F.map (homOfLE (cechInter_le U (σ ∘ x.succAbove) x1)).op).hom
        (b ((σ ∘ x.succAbove) ∘ x1.succAbove)))) ?_
  intro z hz
  show ((-1:ℤ)^((pt4x_swapA z).1 : ℕ)) • ((-1:ℤ)^((pt4x_swapA z).2 : ℕ)) •
      (F.map (homOfLE (cechInter_le U σ (pt4x_swapA z).1)).op).hom
        ((F.map (homOfLE (cechInter_le U (σ ∘ (pt4x_swapA z).1.succAbove) (pt4x_swapA z).2)).op).hom
          (b ((σ ∘ (pt4x_swapA z).1.succAbove) ∘ (pt4x_swapA z).2.succAbove)))
      = -(((-1:ℤ)^(z.1:ℕ)) • ((-1:ℤ)^(z.2:ℕ)) •
      (F.map (homOfLE (cechInter_le U σ z.1)).op).hom
        ((F.map (homOfLE (cechInter_le U (σ ∘ z.1.succAbove) z.2)).op).hom
          (b ((σ ∘ z.1.succAbove) ∘ z.2.succAbove)))) 
  have hT : (σ ∘ (pt4x_swapA z).1.succAbove) ∘ (pt4x_swapA z).2.succAbove
      = (σ ∘ z.1.succAbove) ∘ z.2.succAbove := by
    funext i
    simp only [Function.comp_apply, pt4x_succAbove_swap z hz i]
  have hR := pt4x_restr_congr F U b (cechInter U σ)
    ((σ ∘ (pt4x_swapA z).1.succAbove) ∘ (pt4x_swapA z).2.succAbove)
    ((σ ∘ z.1.succAbove) ∘ z.2.succAbove) hT
    ((cechInter_le U σ (pt4x_swapA z).1).trans (cechInter_le U _ (pt4x_swapA z).2))
    ((cechInter_le U σ z.1).trans (cechInter_le U _ z.2))
  rw [pt4x_restr_comp F, pt4x_restr_comp F, hR]
  exact pt4x_sign_swap z.1.val z.2.val _ (by omega)
end N2
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ)
    (b : CechCochain F U p), cechD F U (p + 1) (cechD F U p b) = 0
  := @N2.cechD_cechD
namespace N3
theorem interior_frontier_of_isOpen : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  have hU : IsOpen (U : Set X) := U.isOpen
  have hV : IsOpen (interior (frontier (U : Set X))) := isOpen_interior
  have hsub : interior (frontier (U : Set X)) ⊆ closure (U : Set X) := by
    intro x hx
    exact frontier_subset_closure (interior_subset hx)
  have hdisj : interior (frontier (U : Set X)) ⊆ (U : Set X)ᶜ := by
    intro x hx
    have h := interior_subset hx
    rw [hU.frontier_eq] at h
    exact h.2
  ext x
  constructor
  · intro hx
    exfalso
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 (hsub hx) _ hV hx
    exact hdisj hyV hyU
  · intro hx
    simp at hx
end N3
theorem interior_frontier_of_isOpen : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N3.interior_frontier_of_isOpen
namespace N4
theorem pushRestrict_stalk_isZero_of_notMem_closure {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hx : x ∉ closure (U : Set X)) : IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  refine ⟨fun a b => ?_⟩
  have key : ∀ a : ↑(TopCat.Presheaf.stalk (pushRestrict F U).1 x), a = 0 := by
    intro a
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
    let C : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    let W : Opens X := V ⊓ C
    have hW : x ∈ W := Opens.mem_inf.2 ⟨hxV, hx⟩
    have hbot : W ⊓ U = ⊥ := by
      refine SetLike.ext (fun y => ⟨fun h => ?_, fun h => ?_⟩)
      · obtain ⟨hyW, hyU⟩ := Opens.mem_inf.1 h
        obtain ⟨_, hyC⟩ := Opens.mem_inf.1 hyW
        exact (show ¬ (y ∈ closure (U : Set X)) from hyC) (subset_closure hyU)
      · simp at h
    have e := TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : W ≤ V)) x hW
    rw [← e, ConcreteCategory.comp_apply]
    have hT : IsZero ((pushRestrict F U).1.obj (op W)) :=
      IsTerminal.isZero (TopCat.Sheaf.isTerminalOfEqEmpty F hbot)
    have hS := AddCommGrpCat.isZero_iff_subsingleton.1 hT
    have h0 : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ≤ V)).op) s = 0 :=
      Subsingleton.elim _ _
    rw [h0, map_zero]
  rw [key a, key b]

theorem unit_stalk_surjective_of_mem {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hxU : x ∈ U) :
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro t
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hVU : x ∈ V ⊓ U := Opens.mem_inf.2 ⟨hxV, hxU⟩
  let s' : ↑(F.1.obj (op (V ⊓ U))) := s
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hVU) s', ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  have e := TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hVU
  rw [← e]
  rfl

theorem stalk_cokernel_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hepi : Epi (cokernel.π (unitPushRestrict F U)) := inferInstance
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (cokernel.π (unitPushRestrict F U)).hom).1
    ((CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} _).2 hepi) x
  have hEpiπ : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) :=
    (AddCommGrpCat.epi_iff_surjective _).2 hsurj
  by_cases hxC : x ∈ closure (U : Set X)
  · have hxU : x ∈ U := by
      by_contra hn
      have hfr : x ∈ frontier (U : Set X) := by
        rw [U.isOpen.frontier_eq]
        exact ⟨hxC, hn⟩
      exact hx hfr
    have hηsurj := unit_stalk_surjective_of_mem F U x hxU
    have hηEpi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) :=
      (AddCommGrpCat.epi_iff_surjective _).2 hηsurj
    have h2 : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
      congrArg (fun f => f.hom) (cokernel.condition (unitPushRestrict F U))
    have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 := by
      rw [← Functor.map_comp, h2, Functor.map_zero]
    have hπ0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 :=
      zero_of_epi_comp ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) hcomp
    have hzero : ∀ c, ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) c = 0 := by
      intro c
      rw [hπ0]
      rfl
    refine AddCommGrpCat.isZero_iff_subsingleton.2 ⟨fun a b => ?_⟩
    obtain ⟨c, hc⟩ := hsurj a
    obtain ⟨d, hd⟩ := hsurj b
    rw [← hc, ← hd, hzero, hzero]
  · have hG := pushRestrict_stalk_isZero_of_notMem_closure F U x hxC
    exact @IsZero.of_epi AddCommGrpCat _ _ _ _ _ hEpiπ hG
end N4
theorem stalk_cokernel_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N4.stalk_cokernel_isZero
namespace N7
theorem cons_inter_le : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (τ : Fin (n + 1) → ι),
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := by
  intro X ι 𝔘 n ω τ
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.cons_zero]
    exact inf_le_right
  · simp only [Fin.cons_succ]
    exact le_trans inf_le_left (iInf_le (fun i => 𝔘 (τ i)) j)
end N7
theorem cons_inter_le : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (ω : ι) (τ : Fin (n + 1) → ι),
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ)
  := @N7.cons_inter_le
namespace N8
theorem pt4x_val_succAbove {n : ℕ} (p : Fin (n+1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 <;> simp_all [Fin.lt_def] <;> omega

theorem pt4x_restr_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (z : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom z)
      = (F.map (homOfLE (h1.trans h2)).op).hom z := by
  have := congrArg (fun t => AddCommGrpCat.Hom.hom t z) (F.map_comp (homOfLE h2).op (homOfLE h1).op)
  exact this.symm

theorem pt4x_restr_congr {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) {p : ℕ} (b : CechCochain F U p) (A : Opens X) (T T' : Fin (p+1) → ι)
    (h : T = T') (h1 : A ≤ cechInter U T) (h2 : A ≤ cechInter U T') :
    (F.map (homOfLE h1).op).hom (b T) = (F.map (homOfLE h2).op).hom (b T') := by
  subst h
  rfl

theorem pt4x_alt_abs {M N : Type*} [AddCommGroup M] [AddCommGroup N] (φ : M →+ N) (n : ℕ)
    (y : Fin (n+3) → M) (hsum0 : ∑ k : Fin (n+3), ((-1:ℤ)^(k:ℕ)) • y k = 0) (A : N)
    (h0 : φ (y 0) = A) (R : Fin (n+2) → N) (hR : ∀ j : Fin (n+2), φ (y j.succ) = R j) :
    ∑ j : Fin (n+2), ((-1:ℤ)^(j:ℕ)) • R j = A := by
  have h1 : φ (∑ k : Fin (n+3), ((-1:ℤ)^(k:ℕ)) • y k) = 0 := by
    rw [hsum0, map_zero]
  rw [map_sum] at h1
  simp only [map_zsmul] at h1
  rw [Fin.sum_univ_succ, h0] at h1
  have e : ∑ j : Fin (n+2), ((-1:ℤ)^((j.succ : Fin (n+3)) : ℕ)) • φ (y j.succ)
      = -∑ j : Fin (n+2), ((-1:ℤ)^(j:ℕ)) • R j := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hR j, Fin.val_succ]
    module
  rw [e, Fin.val_zero, pow_zero, one_smul] at h1
  exact (add_neg_eq_zero.mp h1).symm

theorem cocycle_restrict : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Presheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F 𝔘 (n + 1)), cechD F 𝔘 (n + 1) c = 0 → ∀ σ : Fin (n + 2) → ι, ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • (F.map (homOfLE (le_trans (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)) (cons_inter_le 𝔘 n ω (σ ∘ j.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ j.succAbove))) = (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
  intro X ι 𝔘 n F ω c hc σ
  have hVτ : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) := cons_inter_le 𝔘 (n+1) ω σ
  have h0s : ∀ i : Fin (n+2), (0 : Fin (n+3)).succAbove i = i.succ :=
    fun i => Fin.ext (by rw [pt4x_val_succAbove]; simp)
  have hT0 : Fin.cons ω σ ∘ (0 : Fin (n+3)).succAbove = σ := by
    funext i
    simp [h0s]
  have hsum0 : ∑ k : Fin (n+3), ((-1:ℤ)^(k:ℕ)) •
      (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k)).op).hom (c (Fin.cons ω σ ∘ k.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω σ)
  have h0 : (F.map (homOfLE hVτ).op).hom ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
      (c (Fin.cons ω σ ∘ (0 : Fin (n+3)).succAbove)))
      = (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [pt4x_restr_comp F]
    exact pt4x_restr_congr F 𝔘 c _ _ _ hT0 _ _
  have hR : ∀ j : Fin (n+2),
      (F.map (homOfLE hVτ).op).hom ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) j.succ)).op).hom
        (c (Fin.cons ω σ ∘ j.succ.succAbove)))
      = (F.map (homOfLE (le_trans (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))
          (cons_inter_le 𝔘 n ω (σ ∘ j.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ j.succAbove))) := by
    intro j
    have hTj : Fin.cons ω σ ∘ j.succ.succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
      funext i
      refine Fin.cases ?_ (fun i' => ?_) i
      · have h00 : j.succ.succAbove 0 = 0 := Fin.ext (by rw [pt4x_val_succAbove]; simp)
        simp [h00]
      · simp [Fin.succ_succAbove_succ]
    rw [pt4x_restr_comp F]
    exact pt4x_restr_congr F 𝔘 c _ _ _ hTj _ _
  exact pt4x_alt_abs (F.map (homOfLE hVτ).op).hom n
    (fun k => (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k)).op).hom (c (Fin.cons ω σ ∘ k.succAbove)))
    hsum0 _ h0 _ hR
end N8
theorem cocycle_restrict : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Presheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F 𝔘 (n + 1)),
    cechD F 𝔘 (n + 1) c = 0 → ∀ σ : Fin (n + 2) → ι,
    ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        (F.map (homOfLE (le_trans (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)) (cons_inter_le 𝔘 n ω (σ ∘ j.succAbove)))).op).hom
          (c (Fin.cons ω (σ ∘ j.succAbove)))
      = (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ)
  := @N8.cocycle_restrict
namespace N5












theorem cechMap_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  intro X ι 𝔘 n F ω c hc
  refine ⟨fun τ => (F.1.map (homOfLE (cons_inter_le 𝔘 n ω τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (cocycle_restrict 𝔘 n F.1 ω c hc σ)
  exact congrArg (fun φ => ((-1 : ℤ) ^ (j : ℕ)) • φ.hom (c (Fin.cons ω (σ ∘ j.succAbove)))) (F.1.map_comp _ _).symm
end N5
theorem cechMap_unit_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
  := @N5.cechMap_unit_coboundary
namespace N0























theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X inst n hdim hnd ι 𝔘 hcov κ F hLeray ω
  have hQ := hnd (frontier (𝔘 ω : Set X)) isClosed_frontier (interior_frontier_of_isOpen _)
    (cokernel (unitPushRestrict F (𝔘 ω))) (fun x hx => stalk_cokernel_isZero F (𝔘 ω) x hx)
  have hK := hdim (kernel (unitPushRestrict F (𝔘 ω)))
  have hsurj : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1),
      ∃ x : Sheaf.H F (n + 1), x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = y :=
    fun y => ext_mk0_surjective _ _ _ _ (n + 1) hQ hK y
  have key : ∀ (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0)
      (b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n), cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = d →
      κ.map (pushRestrict F (𝔘 ω)) d hd = 0 := by
    rintro d hd b rfl
    exact κ.map_coboundary _ b _
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨c, hc, rfl⟩ := hLeray x
    obtain ⟨b, hb⟩ := cechMap_unit_coboundary 𝔘 n F ω c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [← hb]; exact cechD_cechD _ _ _ _
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    exact key _ hc' b hb
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
