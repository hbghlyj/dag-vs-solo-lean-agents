import Mathlib

/-! Framing experiment, wave 3 (invented-record framing), team run FT3: assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem ext_iso_subsingleton_aux {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (Z K K' : C) (e : K ≅ K') (m : ℕ) (h : Subsingleton (Abelian.Ext Z K m)) :
    Subsingleton (Abelian.Ext Z K' m) := by
  have key : ∀ x : Abelian.Ext Z K' m,
      (x.comp (Abelian.Ext.mk₀ e.inv) (add_zero m)).comp (Abelian.Ext.mk₀ e.hom) (add_zero m) = x := by
    intro x
    rw [Abelian.Ext.comp_assoc x (Abelian.Ext.mk₀ e.inv) (Abelian.Ext.mk₀ e.hom)
      (add_zero m) (add_zero 0) (by simp)]
    rw [Abelian.Ext.mk₀_comp_mk₀, e.inv_hom_id, Abelian.Ext.comp_mk₀_id]
  refine ⟨fun a b => ?_⟩
  rw [← key a, ← key b,
    Subsingleton.elim (a.comp (Abelian.Ext.mk₀ e.inv) (add_zero m))
      (b.comp (Abelian.Ext.mk₀ e.inv) (add_zero m))]

theorem ext_comp_mk0_surj : ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (Z A B : C) (f : A ⟶ B) (n : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) n) → Subsingleton (Abelian.Ext Z (kernel f) (n + 1)) → ∀ (y : Abelian.Ext Z B n), ∃ x : Abelian.Ext Z A n, Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero n) = y := by
  intro C _ _ _ Z A B f n hC hK y
  have hfac : Abelian.factorThruImage f ≫ Abelian.image.ι f = f := Abelian.image.fac f
  have hS₂ : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
      (kernel.condition (cokernel.π f))).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  have hS₁ : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage f)) (Abelian.factorThruImage f)
      (kernel.condition (Abelian.factorThruImage f))).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (Abelian.factorThruImage f)) inferInstance inferInstance
  have e : kernel f ≅ kernel (Abelian.factorThruImage f) :=
    (kernelIsoOfEq hfac).symm ≪≫ kernelCompMono (Abelian.factorThruImage f) (Abelian.image.ι f)
  have hK' : Subsingleton (Abelian.Ext Z (kernel (Abelian.factorThruImage f)) (n + 1)) :=
    ext_iso_subsingleton_aux Z (kernel f) (kernel (Abelian.factorThruImage f)) e (n + 1) hK
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS₂ y (Subsingleton.elim _ _)
  have hx₁' : x₁.comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero n) = y := hx₁
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS₁ x₁ rfl (Subsingleton.elim _ _)
  have hx₂' : x₂.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero n) = x₁ := hx₂
  refine ⟨x₂, ?_⟩
  have hm : (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp (Abelian.Ext.mk₀ (Abelian.image.ι f))
      (add_zero 0) = Abelian.Ext.mk₀ f := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  have e1 : x₂.comp (Abelian.Ext.mk₀ f) (add_zero n)
      = (x₂.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero n)).comp
          (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero n) := by
    rw [← hm]
    exact (Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by simp)).symm
  rw [e1, hx₂']
  exact hx₁'
end N1
theorem ext_comp_mk0_surj : ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (Z A B : C) (f : A ⟶ B) (n : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) n) → Subsingleton (Abelian.Ext Z (kernel f) (n + 1)) → ∀ (y : Abelian.Ext Z B n), ∃ x : Abelian.Ext Z A n, Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero n) = y
  := @N1.ext_comp_mk0_surj
namespace N7
theorem sum_involution_zero : ∀ (A : Type u) [AddCommGroup A] (S : Type) [Fintype S] (g : S → S) (s : S → ℤ) (T : S → A),
    (∀ a, g (g a) = a) → (∀ a, g a ≠ a) → (∀ a, s (g a) = -s a) → (∀ a, T (g a) = T a) → ∑ a, s a • T a = 0 := by
  intro A _ S _ g s T hinv hne hsgn hT
  exact Finset.sum_involution (fun a _ => g a)
    (fun a _ => by
      show s a • T a + s (g a) • T (g a) = 0
      rw [hsgn a, hT a, neg_smul, add_neg_cancel])
    (fun a _ _ => hne a)
    (fun a _ => Finset.mem_univ _)
    (fun a _ => hinv a)
end N7
theorem sum_involution_zero : ∀ (A : Type u) [AddCommGroup A] (S : Type) [Fintype S] (g : S → S) (s : S → ℤ) (T : S → A),
    (∀ a, g (g a) = a) → (∀ a, g a ≠ a) → (∀ a, s (g a) = -s a) → (∀ a, T (g a) = T a) → ∑ a, s a • T a = 0
  := @N7.sum_involution_zero
namespace N8
theorem cechD_cechD_pairs : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p) (σ : Fin (p + 3) → ι),
    cechD F U (p + 1) (cechD F U p b) σ = ∑ a : Fin (p + 3) × Fin (p + 2), ((-1 : ℤ) ^ ((a.1 : ℕ) + (a.2 : ℕ))) • (F.map (homOfLE (le_trans (cechInter_le U σ a.1) (cechInter_le U (σ ∘ a.1.succAbove) a.2))).op).hom (b (σ ∘ a.1.succAbove ∘ a.2.succAbove)) := by
  intro X ι F U p b σ
  have key : ∀ (A B C : Opens X) (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)),
      (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = (F.map (homOfLE (le_trans h1 h2)).op).hom x := by
    intro A B C h1 h2 x
    rw [show (homOfLE (le_trans h1 h2)).op = (homOfLE h2).op ≫ (homOfLE h1).op from rfl, F.map_comp]
    rfl
  simp only [cechD, map_sum, map_zsmul, Finset.smul_sum, smul_smul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [pow_add, key]
  rfl
end N8
theorem cechD_cechD_pairs : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p) (σ : Fin (p + 3) → ι),
    cechD F U (p + 1) (cechD F U p b) σ = ∑ a : Fin (p + 3) × Fin (p + 2), ((-1 : ℤ) ^ ((a.1 : ℕ) + (a.2 : ℕ))) • (F.map (homOfLE (le_trans (cechInter_le U σ a.1) (cechInter_le U (σ ∘ a.1.succAbove) a.2))).op).hom (b (σ ∘ a.1.succAbove ∘ a.2.succAbove))
  := @N8.cechD_cechD_pairs
namespace N9
theorem cosimplicial_pair_involution : ∀ (p : ℕ), ∃ g : Fin (p + 3) × Fin (p + 2) → Fin (p + 3) × Fin (p + 2),
    (∀ a, g (g a) = a) ∧ (∀ a, g a ≠ a) ∧
    (∀ a, (-1 : ℤ) ^ (((g a).1 : ℕ) + ((g a).2 : ℕ)) = -((-1 : ℤ) ^ ((a.1 : ℕ) + (a.2 : ℕ)))) ∧
    (∀ (α : Type v) (σ : Fin (p + 3) → α) (a : Fin (p + 3) × Fin (p + 2)), σ ∘ a.1.succAbove ∘ a.2.succAbove = σ ∘ (g a).1.succAbove ∘ (g a).2.succAbove) := by
  intro p
  have sgn : ∀ n m : ℕ, (n = m + 1 ∨ m = n + 1) → (-1 : ℤ) ^ n = -((-1 : ℤ) ^ m) := by
    rintro n m (rfl | rfl) <;> ring
  have hs : ∀ (n : ℕ) (q : Fin (n + 1)) (i : Fin n), ((q.succAbove i : Fin (n + 1)) : ℕ) = if (i : ℕ) < (q : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
    intro n q i
    unfold Fin.succAbove
    split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] <;> omega
  refine ⟨fun a => if h : (a.2 : ℕ) < (a.1 : ℕ) then
      (⟨a.2, by have h1 := a.1.isLt; have h2 := a.2.isLt; omega⟩, ⟨a.1 - 1, by have h1 := a.1.isLt; have h2 := a.2.isLt; omega⟩)
    else
      (⟨a.2 + 1, by have h1 := a.1.isLt; have h2 := a.2.isLt; omega⟩, ⟨a.1, by have h1 := a.1.isLt; have h2 := a.2.isLt; omega⟩), ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
    by_cases hjk : j < k
    · simp only [dif_pos hjk]
      split_ifs <;> (try dsimp only at *) <;> (try simp only [Prod.mk.injEq, Fin.mk.injEq] at *) <;> (try simp_all) <;> omega
    · simp only [dif_neg hjk]
      split_ifs <;> (try dsimp only at *) <;> (try simp only [Prod.mk.injEq, Fin.mk.injEq] at *) <;> (try simp_all) <;> omega
  · rintro ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
    dsimp only
    split_ifs <;> (try dsimp only at *) <;> simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq] <;> omega
  · rintro ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
    dsimp only
    split_ifs with h <;> (try dsimp only at *) <;> exact sgn _ _ (by omega)
  · rintro α σ ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
    dsimp only
    split_ifs with h <;> (try dsimp only at *)
    all_goals
      funext m
      simp only [Function.comp_apply]
      congr 1
      apply Fin.ext
      simp only [hs, Fin.val_mk]
      split_ifs <;> omega
end N9
theorem cosimplicial_pair_involution : ∀ (p : ℕ), ∃ g : Fin (p + 3) × Fin (p + 2) → Fin (p + 3) × Fin (p + 2),
    (∀ a, g (g a) = a) ∧ (∀ a, g a ≠ a) ∧
    (∀ a, (-1 : ℤ) ^ (((g a).1 : ℕ) + ((g a).2 : ℕ)) = -((-1 : ℤ) ^ ((a.1 : ℕ) + (a.2 : ℕ)))) ∧
    (∀ (α : Type v) (σ : Fin (p + 3) → α) (a : Fin (p + 3) × Fin (p + 2)), σ ∘ a.1.succAbove ∘ a.2.succAbove = σ ∘ (g a).1.succAbove ∘ (g a).2.succAbove)
  := @N9.cosimplicial_pair_involution
namespace N5














theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p), cechD F U (p + 1) (cechD F U p b) = 0 := by
  intro X ι F U p b
  funext σ
  rw [cechD_cechD_pairs F U p b σ]
  obtain ⟨g, hinv, hne, hsgn, htup⟩ := cosimplicial_pair_involution p
  have transport : ∀ (τ τ' : Fin (p + 1) → ι) (A : Opens X) (h1 : A ≤ cechInter U τ) (h2 : A ≤ cechInter U τ'), τ = τ' →
      (F.map (homOfLE h1).op).hom (b τ) = (F.map (homOfLE h2).op).hom (b τ') := by
    intro τ τ' A h1 h2 h
    subst h
    rfl
  refine sum_involution_zero _ _ g _ _ hinv hne hsgn ?_
  intro a
  exact transport _ _ _ _ _ (htup ι σ a).symm
end N5
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p),
    cechD F U (p + 1) (cechD F U p b) = 0
  := @N5.cechD_cechD
namespace N6
theorem cechMap_unit_isCoboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b := by
  intro X ι F 𝔘 ω n c hc
  have res_comp : ∀ (G : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : G.obj (op C)),
      (G.map (homOfLE h1).op).hom ((G.map (homOfLE h2).op).hom x) = (G.map (homOfLE (h1.trans h2)).op).hom x := by
    intro G A B C h1 h2 x
    show (G.map (homOfLE h2).op ≫ G.map (homOfLE h1).op).hom x = _
    rw [← G.map_comp]
    all_goals rfl
  have transfer : ∀ (G : TopCat.Presheaf AddCommGrpCat.{u} X) {p : ℕ} (c' : CechCochain G 𝔘 p) {t t' : Fin (p + 1) → ι}
      (h : t = t') (A : Opens X) (h1 : A ≤ cechInter 𝔘 t) (h2 : A ≤ cechInter 𝔘 t'),
      (G.map (homOfLE h1).op).hom (c' t) = (G.map (homOfLE h2).op).hom (c' t') := by
    intro G p c' t t' h A h1 h2
    subst h
    rfl
  have hle : ∀ {p : ℕ} (τ : Fin (p + 1) → ι), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) := by
    intro p τ
    show _ ≤ ⨅ k : Fin (p + 2), 𝔘 ((Fin.cons ω τ : Fin (p + 2) → ι) k)
    refine le_iInf fun k => ?_
    induction k using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact inf_le_right
    | succ i => simp only [Fin.cons_succ]; exact inf_le_left.trans (iInf_le (fun k => 𝔘 (τ k)) i)
  refine ⟨fun τ => (F.1.map (homOfLE (hle τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  refine funext fun σ => ?_
  have e0 : (Fin.cons ω σ : Fin (n + 2 + 1) → ι) ∘ (0 : Fin (n + 2 + 1)).succAbove = σ := by
    funext i
    simp [Fin.succAbove_zero]
  have ej : ∀ j : Fin (n + 2), (Fin.cons ω σ : Fin (n + 2 + 1) → ι) ∘ (Fin.succ j).succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
    intro j
    funext i
    induction i using Fin.cases with
    | zero => simp [Fin.succAbove_of_castSucc_lt]
    | succ i => simp [Fin.succ_succAbove_succ]
  have hcs : ∀ j : Fin (n + 2), cechInter 𝔘 (Fin.cons ω σ) ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ j.succAbove)) := fun j =>
    (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j)).trans (le_of_eq (congrArg (cechInter 𝔘) (ej j)))
  have hc0 : cechInter 𝔘 (Fin.cons ω σ) ≤ cechInter 𝔘 σ :=
    (cechInter_le 𝔘 (Fin.cons ω σ) 0).trans (le_of_eq (congrArg (cechInter 𝔘) e0))
  have h0 : cechD F.1 𝔘 (n + 1) c (Fin.cons ω σ) = 0 := by
    rw [hc]
    all_goals rfl
  have hL : (F.1.map (homOfLE (hle σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom (c ((Fin.cons ω σ) ∘ (0 : Fin (n + 2 + 1)).succAbove))) = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [transfer F.1 c e0 _ (cechInter_le 𝔘 _ 0) hc0, res_comp F.1 (hle σ) hc0]
    all_goals rfl
  have hY : ∀ j : Fin (n + 2), (F.1.map (homOfLE (hle σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j))).op).hom (c ((Fin.cons ω σ) ∘ (Fin.succ j).succAbove))) = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom ((F.1.map (homOfLE (hle (σ ∘ j.succAbove))).op).hom (c (Fin.cons ω (σ ∘ j.succAbove)))) := by
    intro j
    rw [transfer F.1 c (ej j) _ (cechInter_le 𝔘 _ _) (hcs j), res_comp F.1 (hle σ) (hcs j), res_comp F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)) (hle (σ ∘ j.succAbove))]
    all_goals rfl
  unfold cechD at h0
  rw [Fin.sum_univ_succ] at h0
  have h1 := congrArg (fun x => (F.1.map (homOfLE (hle σ)).op).hom x) h0
  simp only [map_add, map_sum, map_zsmul, map_zero, Fin.val_zero, pow_zero, one_smul, hL, hY] at h1
  simp only [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib] at h1
  show (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) = ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))).op).hom ((F.1.map (homOfLE (hle (σ ∘ k.succAbove))).op).hom (c (Fin.cons ω (σ ∘ k.succAbove))))
  exact add_neg_eq_zero.mp h1
end N6
theorem cechMap_unit_isCoboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)) (hc : cechD F.1 𝔘 (n + 1) c = 0),
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b
  := @N6.cechMap_unit_isCoboundary
namespace N2








theorem unit_comp_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  intro X _ n ι 𝔘 κ F hLeray ω x
  obtain ⟨c, hc, rfl⟩ := hLeray x
  obtain ⟨b, hb⟩ := cechMap_unit_isCoboundary F 𝔘 ω n c hc
  have key : ∀ (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0), d = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) d hd = 0 := by
    rintro d hd rfl
    exact κ.map_coboundary _ b hd
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc (by rw [hb]; exact cechD_cechD _ _ _ _)]
  exact key _ _ hb
end N2
theorem unit_comp_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {ι : Type v} (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0
  := @N2.unit_comp_zero
namespace N3
theorem coker_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hloc : TopCat.Presheaf.IsLocallySurjective (cokernel.π (unitPushRestrict F U)).1 :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi _).2 inferInstance
  have hsurjπ := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (cokernel.π (unitPushRestrict F U)).1).1 hloc x
  have hz : (unitPushRestrict F U).1 ≫ (cokernel.π (unitPushRestrict F U)).1 = 0 :=
    congrArg (fun φ => φ.1) (cokernel.condition (unitPushRestrict F U))
  have hcomp : ∀ h, ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (cokernel.π (unitPushRestrict F U)).1) (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).1) h) = 0 := by
    intro h
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hz, Functor.map_zero]
    rfl
  have hall : ∀ k : ↑(TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x), k = 0 := by
    intro k
    obtain ⟨g, rfl⟩ := hsurjπ k
    obtain ⟨V, hxV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 g
    subst hs
    by_cases hU : x ∈ (U : Set X)
    · have hxVU : x ∈ V ⊓ U := by
        simp [hxV]
        exact hU
      have hres : (pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op ≫ TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hxVU = TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV :=
        TopCat.Presheaf.germ_res _ _ _ _
      have hnat := TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hxVU (unitPushRestrict F U).1
      have he : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).1) (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hxVU) s) = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hxVU) (ConcreteCategory.hom ((unitPushRestrict F U).1.app (op (V ⊓ U))) s) :=
        ConcreteCategory.congr_hom hnat s
      have hfin : ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV) s = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hxVU) (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) s) := by
        rw [← hres]
        rfl
      have hmapA : ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (unitPushRestrict F U).1) (ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hxVU) s) = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV) s := by
        rw [hfin]
        exact he
      rw [← hmapA]
      exact hcomp _
    · have hxc : x ∉ closure (U : Set X) := by
        intro hc
        apply hx
        rw [frontier, Set.mem_diff]
        exact ⟨hc, by rw [U.isOpen.interior_eq]; exact hU⟩
      let O : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
      have hxO : x ∈ O := hxc
      have hxVO : x ∈ V ⊓ O := by
        simp [hxV]
        exact hxO
      have hres : (pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ O ≤ V)).op ≫ TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ O) x hxVO = TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV :=
        TopCat.Presheaf.germ_res _ _ _ _
      have hbot : (V ⊓ O) ⊓ U = ⊥ := by
        apply TopologicalSpace.Opens.coe_eq_empty.1
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hyO⟩, hyU⟩
        exact hyO (subset_closure hyU)
      have hzero : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ O ≤ V)).op) s = 0 :=
        @Subsingleton.elim (↑(F.1.obj (op ((V ⊓ O) ⊓ U)))) (AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEqEmpty F hbot).isZero) _ _
      have hgerm : ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV) s = 0 := by
        rw [← hres, ConcreteCategory.comp_apply, hzero]
        exact map_zero _
      rw [hgerm]
      exact map_zero _
  have : Subsingleton ↑(TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := ⟨fun a b => by rw [hall a, hall b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N3
theorem coker_unit_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X), ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N3.coker_unit_stalk_zero
namespace N4
theorem frontier_open_interior : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hW : IsOpen (interior (frontier (U : Set X))) := isOpen_interior
  have hcl : interior (frontier (U : Set X)) ⊆ closure (U : Set X) :=
    interior_subset.trans frontier_subset_closure
  have hdisj : interior (frontier (U : Set X)) ⊆ (U : Set X)ᶜ := by
    intro y hy hyU
    have h1 := interior_subset hy
    exact h1.2 (by rw [U.isOpen.interior_eq]; exact hyU)
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (hcl hx) _ hW hx
  exact hdisj hz1 hz2
end N4
theorem frontier_open_interior : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N4.frontier_open_interior
namespace N0












theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimNZ ι 𝔘 hcov κ F hLeray ω
  have hsub : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := ext_comp_mk0_surj _ _ _ (unitPushRestrict F (𝔘 ω)) (n + 1)
      (hdimNZ (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (frontier_open_interior (𝔘 ω))
        (cokernel (unitPushRestrict F (𝔘 ω))) (coker_unit_stalk_zero F (𝔘 ω)))
      (hdim (kernel (unitPushRestrict F (𝔘 ω)))) y
    rw [← hx]
    exact unit_comp_zero n 𝔘 κ F hLeray ω x
  exact ⟨fun a b => by rw [hsub a, hsub b]⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
