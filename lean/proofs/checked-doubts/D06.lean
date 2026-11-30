import Mathlib

/-! No-outline target, checked-doubts comparison, run D06, with checked doubts (v9: 4 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (G : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain G 𝔘 p), cechD G 𝔘 (p + 1) (cechD G 𝔘 p b) = 0 := by
  intro X ι G 𝔘 p b
  funext σ
  have hΦ : ∀ (ρ1 ρ2 : Fin (p + 1) → ι) (h : ρ1 = ρ2) (h1 : cechInter 𝔘 σ ≤ cechInter 𝔘 ρ1)
      (h2 : cechInter 𝔘 σ ≤ cechInter 𝔘 ρ2),
      (ConcreteCategory.hom (G.map (homOfLE h1).op)) (b ρ1) = (ConcreteCategory.hom (G.map (homOfLE h2).op)) (b ρ2) := by
    intro ρ1 ρ2 h h1 h2
    subst h
    rfl
  have hcomp : ∀ (k : Fin (p + 3)) (j : Fin (p + 2)) (h : cechInter 𝔘 σ ≤ cechInter 𝔘 (σ ∘ k.succAbove ∘ j.succAbove)),
      (ConcreteCategory.hom (G.map (homOfLE (cechInter_le 𝔘 σ k)).op))
        (ConcreteCategory.hom (G.map (homOfLE (cechInter_le 𝔘 (σ ∘ k.succAbove) j)).op) (b (σ ∘ k.succAbove ∘ j.succAbove)))
        = ConcreteCategory.hom (G.map (homOfLE h).op) (b (σ ∘ k.succAbove ∘ j.succAbove)) := by
    intro k j h
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have expand : cechD G 𝔘 (p + 1) (cechD G 𝔘 p b) σ = ∑ k : Fin (p + 3), ∑ j : Fin (p + 2),
      (((-1 : ℤ) ^ (k : ℕ)) * ((-1 : ℤ) ^ (j : ℕ))) •
        ConcreteCategory.hom (G.map (homOfLE (cechInter_le 𝔘 σ k)).op)
          (ConcreteCategory.hom (G.map (homOfLE (cechInter_le 𝔘 (σ ∘ k.succAbove) j)).op) (b (σ ∘ k.succAbove ∘ j.succAbove))) := by
    simp only [cechD, map_sum, map_zsmul, Finset.smul_sum, smul_smul]
    rfl
  have hidx1 : ∀ (k : Fin (p + 3)) (j : Fin (p + 2)) (k' : Fin (p + 3)) (j' : Fin (p + 2)) (m : Fin (p + 1)),
      j.val < k.val → k'.val = j.val → j'.val = k.val - 1 →
      k.succAbove (j.succAbove m) = k'.succAbove (j'.succAbove m) := by
    intro k j k' j' m hjk hk' hj'
    have hk := k.isLt
    have hj := j.isLt
    have hm := m.isLt
    apply Fin.ext
    unfold Fin.succAbove
    split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have hidx2 : ∀ (k : Fin (p + 3)) (j : Fin (p + 2)) (k' : Fin (p + 3)) (j' : Fin (p + 2)) (m : Fin (p + 1)),
      ¬ j.val < k.val → k'.val = j.val + 1 → j'.val = k.val →
      k.succAbove (j.succAbove m) = k'.succAbove (j'.succAbove m) := by
    intro k j k' j' m hjk hk' hj'
    have hk := k.isLt
    have hj := j.isLt
    have hm := m.isLt
    apply Fin.ext
    unfold Fin.succAbove
    split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have hfun1 : ∀ (k : Fin (p + 3)) (j : Fin (p + 2)) (k' : Fin (p + 3)) (j' : Fin (p + 2)),
      j.val < k.val → k'.val = j.val → j'.val = k.val - 1 →
      σ ∘ k.succAbove ∘ j.succAbove = σ ∘ k'.succAbove ∘ j'.succAbove := by
    intro k j k' j' hjk hk' hj'
    funext m
    show σ (k.succAbove (j.succAbove m)) = σ (k'.succAbove (j'.succAbove m))
    rw [hidx1 k j k' j' m hjk hk' hj']
  have hfun2 : ∀ (k : Fin (p + 3)) (j : Fin (p + 2)) (k' : Fin (p + 3)) (j' : Fin (p + 2)),
      ¬ j.val < k.val → k'.val = j.val + 1 → j'.val = k.val →
      σ ∘ k.succAbove ∘ j.succAbove = σ ∘ k'.succAbove ∘ j'.succAbove := by
    intro k j k' j' hjk hk' hj'
    funext m
    show σ (k.succAbove (j.succAbove m)) = σ (k'.succAbove (j'.succAbove m))
    rw [hidx2 k j k' j' m hjk hk' hj']
  have hTeq : ∀ (k : Fin (p + 3)) (j : Fin (p + 2)) (k' : Fin (p + 3)) (j' : Fin (p + 2)),
      σ ∘ k.succAbove ∘ j.succAbove = σ ∘ k'.succAbove ∘ j'.succAbove →
      ConcreteCategory.hom (G.map (homOfLE (cechInter_le 𝔘 σ k)).op)
        (ConcreteCategory.hom (G.map (homOfLE (cechInter_le 𝔘 (σ ∘ k.succAbove) j)).op) (b (σ ∘ k.succAbove ∘ j.succAbove)))
      = ConcreteCategory.hom (G.map (homOfLE (cechInter_le 𝔘 σ k')).op)
        (ConcreteCategory.hom (G.map (homOfLE (cechInter_le 𝔘 (σ ∘ k'.succAbove) j')).op) (b (σ ∘ k'.succAbove ∘ j'.succAbove))) := by
    intro k j k' j' h
    rw [hcomp k j ((cechInter_le 𝔘 σ k).trans (cechInter_le 𝔘 (σ ∘ k.succAbove) j)),
      hcomp k' j' ((cechInter_le 𝔘 σ k').trans (cechInter_le 𝔘 (σ ∘ k'.succAbove) j'))]
    exact hΦ _ _ h _ _
  rw [expand, ← Fintype.sum_prod_type']
  obtain ⟨gp, hgp⟩ : ∃ gp : Fin (p + 3) × Fin (p + 2) → Fin (p + 3) × Fin (p + 2), ∀ k j, gp (k, j) =
      (if h : j.val < k.val then
        ((⟨j.val, by have := j.isLt; omega⟩ : Fin (p + 3)), (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin (p + 2)))
      else
        ((⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (p + 3)), (⟨k.val, by have := j.isLt; omega⟩ : Fin (p + 2)))) :=
    ⟨fun a => if h : a.2.val < a.1.val then
        ((⟨a.2.val, by have := a.2.isLt; omega⟩ : Fin (p + 3)), (⟨a.1.val - 1, by have := a.1.isLt; omega⟩ : Fin (p + 2)))
      else
        ((⟨a.2.val + 1, by have := a.2.isLt; omega⟩ : Fin (p + 3)), (⟨a.1.val, by have := a.2.isLt; omega⟩ : Fin (p + 2))),
     fun _ _ => rfl⟩
  have hgp1 : ∀ (k : Fin (p + 3)) (j : Fin (p + 2)), j.val < k.val →
      gp (k, j) = ((⟨j.val, by have := j.isLt; omega⟩ : Fin (p + 3)), (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin (p + 2))) := by
    intro k j h
    rw [hgp k j, dif_pos h]
  have hgp2 : ∀ (k : Fin (p + 3)) (j : Fin (p + 2)), ∀ (h : ¬ j.val < k.val),
      gp (k, j) = ((⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (p + 3)), (⟨k.val, by have := j.isLt; omega⟩ : Fin (p + 2))) := by
    intro k j h
    rw [hgp k j, dif_neg h]
  refine Finset.sum_involution (fun a _ => gp a) ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ _
    try dsimp only
    by_cases h : j.val < k.val
    · rw [hgp1 k j h]
      have hk := k.isLt
      have hj := j.isLt
      rw [hTeq k j (⟨j.val, by omega⟩ : Fin (p + 3)) (⟨k.val - 1, by omega⟩ : Fin (p + 2))
        (hfun1 k j (⟨j.val, by omega⟩ : Fin (p + 3)) (⟨k.val - 1, by omega⟩ : Fin (p + 2)) h rfl rfl), ← add_smul]
      obtain ⟨n, hn⟩ : ∃ n, (k : ℕ) = n + 1 := ⟨k.val - 1, by omega⟩
      have hs : ((-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (j : ℕ)) + ((-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (k.val - 1)) = 0 := by
        rw [hn, Nat.add_sub_cancel, pow_succ]
        ring
      rw [hs, zero_smul]
    · rw [hgp2 k j h]
      have hk := k.isLt
      have hj := j.isLt
      rw [hTeq k j (⟨j.val + 1, by omega⟩ : Fin (p + 3)) (⟨k.val, by omega⟩ : Fin (p + 2))
        (hfun2 k j (⟨j.val + 1, by omega⟩ : Fin (p + 3)) (⟨k.val, by omega⟩ : Fin (p + 2)) h rfl rfl), ← add_smul]
      have hs : ((-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (j : ℕ)) + ((-1 : ℤ) ^ (j.val + 1) * (-1 : ℤ) ^ (k : ℕ)) = 0 := by
        rw [pow_succ]
        ring
      rw [hs, zero_smul]
  · rintro ⟨k, j⟩ _ _ heq
    try dsimp only at heq
    by_cases h : j.val < k.val
    · rw [hgp1 k j h] at heq
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_mk] at heq
      omega
    · rw [hgp2 k j h] at heq
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_mk] at heq
      omega
  · intros
    exact Finset.mem_univ _
  · rintro ⟨k, j⟩ _
    try dsimp only
    by_cases h : j.val < k.val
    · rw [hgp1 k j h, hgp2 (⟨j.val, by have := j.isLt; omega⟩ : Fin (p + 3))
        (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin (p + 2)) (by simp only [Fin.val_mk] <;> omega)]
      exact Prod.ext (Fin.ext (by simp only [Fin.val_mk] <;> omega)) (Fin.ext (by simp only [Fin.val_mk] <;> omega))
    · rw [hgp2 k j h, hgp1 (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (p + 3))
        (⟨k.val, by have := j.isLt; omega⟩ : Fin (p + 2)) (by simp only [Fin.val_mk] <;> omega)]
      exact Prod.ext (Fin.ext (by simp only [Fin.val_mk] <;> omega)) (Fin.ext (by simp only [Fin.val_mk] <;> omega))
end N1
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (G : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (p : ℕ) (b : CechCochain G 𝔘 p),
    cechD G 𝔘 (p + 1) (cechD G 𝔘 p b) = 0
  := @N1.cechD_cechD
namespace N2
theorem cone_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)) (hc : cechD F.1 𝔘 (p + 1) c = 0), ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b := by
  intro X ι F 𝔘 ω p c hc
  have hcons : ∀ {q : ℕ} (σ : Fin (q + 1) → ι), cechInter 𝔘 (Fin.cons ω σ) = cechInter 𝔘 σ ⊓ 𝔘 ω := by
    intro q σ
    unfold cechInter
    apply le_antisymm
    · have h0 : ∀ k : Fin (q + 2), (⨅ j : Fin (q + 2), 𝔘 ((Fin.cons ω σ : Fin (q + 2) → ι) j)) ≤ 𝔘 ((Fin.cons ω σ : Fin (q + 2) → ι) k) :=
        fun k => iInf_le (fun j : Fin (q + 2) => 𝔘 ((Fin.cons ω σ : Fin (q + 2) → ι) j)) k
      exact le_inf (le_iInf fun k => h0 k.succ) (h0 0)
    · refine le_iInf fun k => ?_
      refine Fin.cases ?_ (fun k' => ?_) k
      · exact inf_le_right
      · exact inf_le_left.trans (iInf_le (fun j => 𝔘 (σ j)) k')
  have hb : ∀ {q : ℕ} (σ : Fin (q + 1) → ι), cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ) :=
    fun σ => le_of_eq (hcons σ).symm
  have hcomp : ∀ {A B C : Opens X} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (h1 : A ≤ B) (h2 : B ≤ C) (x : P.obj (op C)),
      (P.map (homOfLE h1).op).hom ((P.map (homOfLE h2).op).hom x) = (P.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C P h1 h2 x
    rw [← ConcreteCategory.comp_apply, ← P.map_comp]
    rfl
  have hrp : ∀ {A B : Opens X} (h : A ≤ B),
      ((pushRestrict F (𝔘 ω)).1.map (homOfLE h).op).hom = (F.1.map (homOfLE (show A ⊓ 𝔘 ω ≤ B ⊓ 𝔘 ω from inf_le_inf_right (𝔘 ω) h)).op).hom :=
    fun h => rfl
  refine ⟨fun σ => (F.1.map (homOfLE (hb σ)).op).hom (c (Fin.cons ω σ)), ?_⟩
  funext τ
  have H : ∑ k : Fin (p + 3), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ) k)).op).hom (c (Fin.cons ω τ ∘ k.succAbove)) = 0 := congrFun hc (Fin.cons ω τ)
  rw [Fin.sum_univ_succ] at H
  have tr_c : ∀ {σ σ' : Fin (p + 2) → ι} (h : σ = σ'),
      (F.1.map (homOfLE (le_of_eq (congrArg (fun s => cechInter 𝔘 s) h).symm)).op).hom (c σ) = c σ' := by
    rintro σ σ' rfl
    simp
  have e0 : Fin.cons ω τ ∘ (0 : Fin (p + 3)).succAbove = τ := by
    funext j
    simp
  have es : ∀ i : Fin (p + 2), Fin.cons ω τ ∘ (i.succ).succAbove = Fin.cons ω (τ ∘ i.succAbove) := by
    intro i
    funext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp
    · simp [Fin.succ_succAbove_succ]
  obtain ⟨E, hE⟩ : ∃ E, E = (F.1.map (homOfLE (le_of_eq (hcons τ).symm)).op).hom := ⟨_, rfl⟩
  have hA0 : E (((-1 : ℤ) ^ ((0 : Fin (p + 3)) : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ) 0)).op).hom (c (Fin.cons ω τ ∘ (0 : Fin (p + 3)).succAbove)))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ) := by
    rw [Fin.val_zero, pow_zero, one_smul, hE, ← tr_c e0]
    simp only [hcomp]
  have hX : ∀ i : Fin (p + 2), E ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ) i.succ)).op).hom (c (Fin.cons ω τ ∘ (i.succ).succAbove)))
      = (((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 τ i)).op).hom ((F.1.map (homOfLE (hb (τ ∘ i.succAbove))).op).hom (c (Fin.cons ω (τ ∘ i.succAbove))))) := by
    intro i
    rw [← tr_c (es i), hE, hrp]
    generalize c (Fin.cons ω τ ∘ i.succ.succAbove) = x
    rw [hcomp, hcomp]
    exact (hcomp F.1 _ _ _).symm
  have H2 := congrArg E H
  rw [map_add, map_sum, map_zero] at H2
  rw [hA0] at H2
  have hB : ∀ i : Fin (p + 2), E (((-1 : ℤ) ^ ((Fin.succ i : Fin (p + 3)) : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω τ) i.succ)).op).hom (c (Fin.cons ω τ ∘ (i.succ).succAbove)))
      = -(((-1 : ℤ) ^ (i : ℕ)) • (((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 τ i)).op).hom ((F.1.map (homOfLE (hb (τ ∘ i.succAbove))).op).hom (c (Fin.cons ω (τ ∘ i.succAbove)))))) := by
    intro i
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_neg, map_zsmul, hX i]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => hB i)] at H2
  erw [Finset.sum_neg_distrib] at H2
  show (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 τ)).op).hom (c τ) = ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) • ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 τ k)).op).hom ((F.1.map (homOfLE (hb (τ ∘ k.succAbove))).op).hom (c (Fin.cons ω (τ ∘ k.succAbove))))
  rw [eq_neg_of_add_eq_zero_left H2, neg_neg]
  rfl
end N2
theorem cone_coboundary : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1))
    (hc : cechD F.1 𝔘 (p + 1) c = 0),
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p,
      cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (p + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b
  := @N2.cone_coboundary
namespace N4
theorem quot_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)) (hS : S.ShortExact) (hQ : Subsingleton (Sheaf.H S.X₃ (n + 1))) (x : Sheaf.H S.X₂ (n + 1)), ∃ y : Sheaf.H S.X₁ (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ S.f) (add_zero _) = x := by
  intro X _ n S hS hQ x
  have := hQ
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS x (Subsingleton.elim (α := Sheaf.H S.X₃ (n + 1)) _ _)
  exact ⟨y, hy⟩
end N4
theorem quot_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)) (hS : S.ShortExact)
    (hQ : Subsingleton (Sheaf.H S.X₃ (n + 1))) (x : Sheaf.H S.X₂ (n + 1)),
    ∃ y : Sheaf.H S.X₁ (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ S.f) (add_zero _) = x
  := @N4.quot_surj
namespace N5
theorem sub_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) (hK : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)) (hS : S.ShortExact) (x : Sheaf.H S.X₃ (n + 1)), ∃ y : Sheaf.H S.X₂ (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ S.g) (add_zero _) = x := by
  intro X _ n hK S hS x
  have := hK S.X₁
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS x (rfl : n + 1 + 1 = n + 2)
    (Subsingleton.elim (α := Sheaf.H S.X₁ (n + 2)) _ _)
  exact ⟨y, hy⟩
end N5
theorem sub_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    (hK : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2)))
    (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)) (hS : S.ShortExact)
    (x : Sheaf.H S.X₃ (n + 1)),
    ∃ y : Sheaf.H S.X₂ (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ S.g) (add_zero _) = x
  := @N5.sub_surj
namespace N8
theorem stalk_cokernel_isZero : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.1) → IsZero (TopCat.Presheaf.stalk (cokernel f).1 x) := by
  intro X A B f x hf
  have hqe : Epi (cokernel.π f) := inferInstance
  have hqloc : TopCat.Presheaf.IsLocallySurjective (cokernel.π f).1 :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi (cokernel.π f)).mpr hqe
  have hsurj : Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).1)) :=
    (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (cokernel.π f).1).mp hqloc x
  have hfq : f.1 ≫ (cokernel.π f).1 = 0 := by
    have h := cokernel.condition f
    exact congrArg (fun g => g.1) h
  have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.1 ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).1 = 0 := by
    rw [← Functor.map_comp, hfq, Functor.map_zero]
  have hq0 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π f).1 = 0 := by
    apply (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.1)).1
    rw [hcomp, comp_zero]
  refine AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b => ?_⟩
  have ha : a = 0 := by
    obtain ⟨s, rfl⟩ := hsurj a
    rw [hq0]
    rfl
  have hb : b = 0 := by
    obtain ⟨s, rfl⟩ := hsurj b
    rw [hq0]
    rfl
  rw [ha, hb]
end N8
theorem stalk_cokernel_isZero : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X),
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.1) →
    IsZero (TopCat.Presheaf.stalk (cokernel f).1 x)
  := @N8.stalk_cokernel_isZero
namespace N9
theorem image_unit_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).1) := by
  intro X F U x hxU
  have hη : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1) := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro t
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
    have hW : x ∈ V ⊓ U := ⟨hxV, hxU⟩
    let s' : F.1.obj (op (V ⊓ U)) := s
    refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hW) s', ?_⟩
    have e1 := TopCat.Presheaf.stalkFunctor_map_germ (V ⊓ U) x hW (unitPushRestrict F U).1
    have e2 := TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW
    have hk : ConcreteCategory.hom ((unitPushRestrict F U).1.app (op (V ⊓ U))) s' = ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) s := rfl
    exact (ConcreteCategory.congr_hom e1 s').trans
      ((congrArg (ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 (V ⊓ U) x hW)) hk).trans
        (ConcreteCategory.congr_hom e2 s))
  have hfac : (Abelian.factorThruImage (unitPushRestrict F U)).1 ≫ (Abelian.image.ι (unitPushRestrict F U)).1 = (unitPushRestrict F U).1 :=
    congrArg (fun φ => φ.1) (Abelian.image.fac (unitPushRestrict F U))
  have hmap : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.factorThruImage (unitPushRestrict F U)).1 ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).1 = (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1 := by
    rw [← Functor.map_comp, hfac]
  exact epi_of_epi_fac hmap
end N9
theorem image_unit_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (Abelian.image.ι (unitPushRestrict F U)).1)
  := @N9.image_unit_stalk_epi
namespace N10
theorem push_stalk_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  let V : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxV : x ∈ V := hx
  have hzero : ∀ W : Opens X, W ≤ V → IsZero ((pushRestrict F U).1.obj (op W)) := by
    intro W hW
    have hbot : W ⊓ U = ⊥ := by
      ext y
      constructor
      · intro h
        exact absurd (hW h.1) (fun hV => hV (subset_closure h.2))
      · intro h
        exact absurd h (by simp)
    show IsZero (F.1.obj (op (W ⊓ U)))
    rw [hbot]
    exact (TopCat.Sheaf.isTerminalOfEmpty F).isZero
  have hel : ∀ (Y : AddCommGrpCat.{u}), IsZero Y → ∀ y : Y, y = 0 := by
    intro Y hY y
    have := AddCommGrpCat.subsingleton_of_isZero hY
    exact Subsingleton.elim _ _
  refine AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b => ?_⟩
  have ha : a = 0 := by
    obtain ⟨W, hW, s, hs⟩ := TopCat.Presheaf.exists_germ_eq _ a
    have hWV : x ∈ W ⊓ V := ⟨hW, hxV⟩
    rw [← hs, ← TopCat.Presheaf.germ_res_apply _ (homOfLE (inf_le_left : W ⊓ V ≤ W)) x hWV s]
    have hz : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op) s = 0 :=
      hel _ (hzero (W ⊓ V) inf_le_right) _
    rw [hz, map_zero]
  have hb : b = 0 := by
    obtain ⟨W, hW, s, hs⟩ := TopCat.Presheaf.exists_germ_eq _ b
    have hWV : x ∈ W ⊓ V := ⟨hW, hxV⟩
    rw [← hs, ← TopCat.Presheaf.germ_res_apply _ (homOfLE (inf_le_left : W ⊓ V ≤ W)) x hWV s]
    have hz : ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op) s = 0 :=
      hel _ (hzero (W ⊓ V) inf_le_right) _
    rw [hz, map_zero]
  rw [ha, hb]
end N10
theorem push_stalk_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N10.push_stalk_isZero
namespace N11
theorem epi_of_isZero_target : ∀ {A B : AddCommGrpCat.{u}} (f : A ⟶ B), IsZero B → Epi f := by
  intro A B f hB
  exact ⟨fun g h _ => hB.eq_of_src g h⟩
end N11
theorem epi_of_isZero_target : ∀ {A B : AddCommGrpCat.{u}} (f : A ⟶ B), IsZero B → Epi f
  := @N11.epi_of_isZero_target
namespace N6
















theorem coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x) := by
  intro X F U x hx
  by_cases hxU : x ∈ U
  · exact stalk_cokernel_isZero _ x (image_unit_stalk_epi F U x hxU)
  · have hcl : x ∉ closure (U : Set X) := fun h => hx (by
      rw [U.isOpen.frontier_eq]
      exact ⟨h, hxU⟩)
    exact stalk_cokernel_isZero _ x (epi_of_isZero_target _ (push_stalk_isZero F U x hcl))
end N6
theorem coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ frontier (U : Set X) →
    IsZero (TopCat.Presheaf.stalk (cokernel (Abelian.image.ι (unitPushRestrict F U))).1 x)
  := @N6.coker_stalk_zero
namespace N7
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hx' : x ∈ frontier (U : Set X) := interior_subset hx
  rw [U.isOpen.frontier_eq] at hx'
  have hxcl : x ∈ closure (U : Set X) := hx'.1
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hxcl (interior (frontier (U : Set X))) isOpen_interior hx
  have hyf : y ∈ frontier (U : Set X) := interior_subset hy1
  rw [U.isOpen.frontier_eq] at hyf
  exact hyf.2 hy2
end N7
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (frontier (U : Set X)) = ∅
  := @N7.frontier_interior_empty
namespace N3






















theorem unit_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)), ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = x := by
  intro X _ n hH2 hZ ι 𝔘 F ω x
  have hQ : Subsingleton (Sheaf.H (cokernel (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))) (n + 1)) :=
    hZ (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (frontier_interior_empty (𝔘 ω)) _
      (fun y hy => coker_stalk_zero F (𝔘 ω) y hy)
  have hS1 : (ShortComplex.mk (Abelian.image.ι (unitPushRestrict F (𝔘 ω)))
      (cokernel.π (Abelian.image.ι (unitPushRestrict F (𝔘 ω))))
      (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  obtain ⟨z, hz⟩ := quot_surj n _ hS1 hQ x
  have hS2 : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))))
      (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  obtain ⟨y, hy⟩ := sub_surj n hH2 _ hS2 z
  refine ⟨y, ?_⟩
  rw [← Abelian.image.fac (unitPushRestrict F (𝔘 ω)), ← Abelian.Ext.mk₀_comp_mk₀,
    ← Abelian.Ext.comp_assoc]
  rw [hy]
  exact hz
  all_goals simp
end N3
theorem unit_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
    ∀ {ι : Type v} (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι)
      (x : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)),
      ∃ y : Sheaf.H F (n + 1), Abelian.Ext.comp y (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = x
  := @N3.unit_surj
namespace N0





















theorem top_cohomology_pushRestrict_eq_zero :
    ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
      (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
      (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
        (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
      ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) →
      ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X),
        (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) →
        ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X inst n hA hB ι 𝔘 hcov κ F hLeray ω
  have gen : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (h' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0),
      (∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) →
      κ.map (pushRestrict F (𝔘 ω)) c' h' = 0 := by
    rintro c' h' ⟨b, rfl⟩
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b _
  have zero : ∀ a : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), a = 0 := by
    intro a
    obtain ⟨y, hy⟩ := unit_surj n hA hB 𝔘 F ω a
    obtain ⟨c, hc, rfl⟩ := hLeray y
    obtain ⟨b, hb⟩ := cone_coboundary F 𝔘 ω n c hc
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [hb]; exact cechD_cechD _ 𝔘 n b
    have key := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc'
    subst hy
    exact key.symm.trans (gen _ hc' ⟨b, hb⟩)
  exact Subsingleton.intro fun a b => (zero a).trans (zero b).symm
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
