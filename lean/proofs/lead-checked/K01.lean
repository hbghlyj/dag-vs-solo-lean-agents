import Mathlib

/-! No-outline target, lead-with-checked-doubts comparison, run K01, with a lead (v10: lead + 3 workers); Haiku at medium effort, stop rule + true record: assembled final proof. -/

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
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hxcl : x ∈ closure (U : Set X) := (interior_subset hx).1
  obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.1 hxcl _ isOpen_interior hx
  have hyfr : y ∈ frontier (U : Set X) := interior_subset hyW
  have hyint : y ∈ interior (U : Set X) := by
    rw [U.isOpen.interior_eq]
    exact hyU
  exact hyfr.2 hyint
end N1
theorem frontier_interior_empty : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (frontier (U : Set X)) = ∅
  := @N1.frontier_interior_empty
namespace N2
theorem cechInter_cons_aux {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {n : ℕ} (ω : ι) (τ : Fin (n + 1) → ι) :
    cechInter U (Fin.cons ω τ : Fin (n + 2) → ι) = cechInter U τ ⊓ U ω := by
  unfold cechInter
  apply le_antisymm
  · refine le_inf (le_iInf fun j => ?_) ?_
    · exact (iInf_le (fun k : Fin (n + 2) => U ((Fin.cons ω τ : Fin (n + 2) → ι) k)) j.succ).trans (le_of_eq (by simp))
    · exact (iInf_le (fun k : Fin (n + 2) => U ((Fin.cons ω τ : Fin (n + 2) → ι) k)) 0).trans (le_of_eq (by simp))
  · refine le_iInf fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero]; exact inf_le_right
    · simp only [Fin.cons_succ]; exact inf_le_left.trans (iInf_le (fun k => U (τ k)) j)

theorem cech_map_congr_aux {X : TopCat.{u}} {ι : Type v} {F : TopCat.Presheaf AddCommGrpCat.{u} X} {p : ℕ} (𝔘 : ι → Opens X) (c : CechCochain F 𝔘 p) {x y : Fin (p + 1) → ι} (h : x = y) (A : Opens X) (hA : A ≤ cechInter 𝔘 x) :
    (F.map (homOfLE hA).op).hom (c x) = (F.map (homOfLE (hA.trans (le_of_eq (congrArg (cechInter 𝔘) h)))).op).hom (c y) := by
  subst h; rfl

theorem tr_map_aux {X : TopCat.{u}} {G : TopCat.Presheaf AddCommGrpCat.{u} X} {A A' B : Opens X} (hA : A = A') (P : A ≤ B) (Q : A' ≤ B) (x : G.obj (op B)) :
    (G.map (eqToHom (congrArg op hA))).hom ((G.map (homOfLE P).op).hom x) = (G.map (homOfLE Q).op).hom x := by
  subst hA; simp

theorem restr_comp_aux {X : TopCat.{u}} {G : TopCat.Presheaf AddCommGrpCat.{u} X} {A B C : Opens X} (P : A ≤ B) (Q : B ≤ C) (x : G.obj (op C)) :
    (G.map (homOfLE P).op).hom ((G.map (homOfLE Q).op).hom x) = (G.map (homOfLE (P.trans Q)).op).hom x := by
  have h := G.map_comp (homOfLE Q).op (homOfLE P).op
  have h2 : (homOfLE Q).op ≫ (homOfLE P).op = (homOfLE (P.trans Q)).op := rfl
  rw [h2] at h
  rw [h]; rfl

theorem cons_succAbove_aux {ι : Type v} {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι) (i : Fin (m + 1)) :
    (Fin.cons ω σ : Fin (m + 2) → ι) ∘ i.succ.succAbove = (Fin.cons ω (σ ∘ i.succAbove) : Fin (m + 1) → ι) := by
  funext j
  refine Fin.cases ?_ (fun j' => ?_) j
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem zero_cons_aux {ι : Type v} {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι) :
    (Fin.cons ω σ : Fin (m + 2) → ι) ∘ Fin.succAbove 0 = σ := by
  funext j
  simp

theorem alg_aux {M : Type*} [AddCommGroup M] {m : ℕ} (R : Fin m → M) (u : M)
    (h : u + ∑ i : Fin m, ((-1 : ℤ) ^ ((i : ℕ) + 1)) • R i = 0) :
    u = ∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ)) • R i := by
  have hs : ∑ i : Fin m, ((-1 : ℤ) ^ ((i : ℕ) + 1)) • R i = -∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ)) • R i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ, mul_comm, mul_smul, neg_one_smul]
  rw [hs, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

theorem cech_cone : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c := by
  intro X ι F 𝔘 ω n c hc
  refine ⟨fun τ => (F.1.map (homOfLE (le_of_eq (cechInter_cons_aux 𝔘 ω τ).symm)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hσ : cechD F.1 𝔘 (n + 1) c (Fin.cons ω σ) = 0 := congrFun hc (Fin.cons ω σ)
  unfold cechD at hσ
  rw [Fin.sum_univ_succ] at hσ
  unfold cechD cechMap
  have hT := congrArg (F.1.map (eqToHom (congrArg op (cechInter_cons_aux 𝔘 ω σ)))).hom hσ
  simp only [map_add, map_sum, map_zero, map_zsmul, Fin.val_succ, Fin.val_zero, pow_zero, one_smul] at hT
  have e0 : (F.1.map (eqToHom (congrArg op (cechInter_cons_aux 𝔘 ω σ)))).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom (c (Fin.cons ω σ ∘ Fin.succAbove 0))) = ((unitPushRestrict F (𝔘 ω)).hom.app (op (cechInter 𝔘 σ))).hom (c σ) := by
    rw [cech_map_congr_aux 𝔘 c (zero_cons_aux ω σ) (cechInter 𝔘 (Fin.cons ω σ)) (cechInter_le 𝔘 (Fin.cons ω σ) 0)]
    exact tr_map_aux (cechInter_cons_aux 𝔘 ω σ) _ _ (c σ)
  have e2 : ∀ i : Fin (n + 2), (F.1.map (eqToHom (congrArg op (cechInter_cons_aux 𝔘 ω σ)))).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) i.succ)).op).hom (c (Fin.cons ω σ ∘ i.succ.succAbove))) = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ i))).op).hom ((F.1.map (homOfLE (le_of_eq (cechInter_cons_aux 𝔘 ω (σ ∘ i.succAbove)).symm)).op).hom (c (Fin.cons ω (σ ∘ i.succAbove)))) := by
    intro i
    rw [cech_map_congr_aux 𝔘 c (cons_succAbove_aux ω σ i) (cechInter 𝔘 (Fin.cons ω σ)) (cechInter_le 𝔘 (Fin.cons ω σ) i.succ)]
    rw [tr_map_aux (cechInter_cons_aux 𝔘 ω σ) _ _ (c (Fin.cons ω (σ ∘ i.succAbove)))]
    rw [restr_comp_aux]
  simp only [e0, e2] at hT
  exact (alg_aux _ _ hT).symm
end N2
theorem cech_cone : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n,
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c
  := @N2.cech_cone
namespace N3
theorem cech_map_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
  intro X ι F 𝔘 ω n c hc
  have nat : ∀ {A B : TopCat.Presheaf AddCommGrpCat.{u} X} (f : A ⟶ B) {V W : Opens X} (h : V ≤ W) (x : A.obj (op W)),
      (f.app (op V)).hom ((A.map (homOfLE h).op).hom x) = (B.map (homOfLE h).op).hom ((f.app (op W)).hom x) := by
    intro A B f V W h x
    exact congrArg (fun φ => φ.hom x) (f.naturality (homOfLE h).op)
  have key : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 2) (cechD F.1 𝔘 (n + 1) c) := by
    funext σ
    simp only [cechD, cechMap, map_sum, map_zsmul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [nat]
  rw [key, hc]
  funext σ
  exact map_zero _
end N3
theorem cech_map_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1)),
    cechD F.1 𝔘 (n + 1) c = 0 →
    cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0
  := @N3.cech_map_cocycle
namespace N6
theorem coker_stalk_zero : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (m : A ⟶ B) (x : X), Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map m.hom) → IsZero (TopCat.Presheaf.stalk (cokernel m).1 x) := by
  intro X A B m x hm
  let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X) :=
    ShortComplex.mk (cokernel.π m) (0 : cokernel m ⟶ cokernel m) comp_zero
  have hex : S.Exact := (ShortComplex.exact_iff_epi S rfl).mpr inferInstance
  have hsurj := (ShortComplex.ab_exact_iff _).mp ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hex x)
  have h1 : m.hom ≫ (cokernel.π m).hom = 0 :=
    congrArg (fun f => f.hom) (cokernel.condition m)
  have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map m.hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π m).hom = 0 := by
    rw [← Functor.map_comp, h1, Functor.map_zero]
  have hall : ∀ c : ToType (TopCat.Presheaf.stalk (cokernel m).1 x), c = 0 := by
    intro c
    obtain ⟨b, hb⟩ := hsurj c (by simp [S] <;> exact rfl)
    obtain ⟨a, ha⟩ := (AddCommGrpCat.epi_iff_surjective _).mp hm b
    rw [← hb, ← ha]
    show (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π m).hom)) ((ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map m.hom)) a) = 0
    have := DFunLike.congr_fun (congrArg ConcreteCategory.hom hcomp) a
    simp only [ConcreteCategory.comp_apply] at this
    exact this.trans rfl
  exact AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun c d => (hall c).trans (hall d).symm⟩
end N6
theorem coker_stalk_zero : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (m : A ⟶ B) (x : X),
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map m.hom) →
    IsZero (TopCat.Presheaf.stalk (cokernel m).1 x)
  := @N6.coker_stalk_zero
namespace N7
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  let W : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxW : x ∈ W := hx
  let G : TopCat.Presheaf AddCommGrpCat.{u} X := (pushRestrict F U).1
  have hsub : ∀ T : Opens X, T ≤ W → Subsingleton (G.obj (op T)) := by
    intro T hT
    have hbot : T ⊓ U = ⊥ := by
      apply le_bot_iff.mp
      intro y hy
      exact (hT hy.1) (subset_closure hy.2)
    have hterm : IsTerminal (F.1.obj (op (⊥ : Opens X))) :=
      Sheaf.isTerminalOfBotCover F ⊥ (fun y hy => by simp at hy)
    have hz : IsZero (F.1.obj (op (⊥ : Opens X))) := hterm.isZero
    show Subsingleton (F.1.obj (op (T ⊓ U)))
    rw [hbot]
    exact AddCommGrpCat.subsingleton_of_isZero hz
  have hall : ∀ t : ToType (TopCat.Presheaf.stalk G x), t = 0 := by
    intro t
    obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G t
    have hVW : x ∈ V ⊓ W := ⟨m, hxW⟩
    haveI := hsub (V ⊓ W) inf_le_right
    rw [← TopCat.Presheaf.germ_res_apply G (homOfLE (inf_le_left : V ⊓ W ≤ V)) x hVW s]
    have h0 : (ConcreteCategory.hom (G.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)) s = 0 :=
      Subsingleton.elim _ _
    rw [h0]
    exact map_zero _
  exact AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hall a).trans (hall b).symm⟩
end N7
theorem pushRestrict_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N7.pushRestrict_stalk_zero
namespace N8
theorem restr_comp_aux {X : TopCat.{u}} {G : TopCat.Presheaf AddCommGrpCat.{u} X} {A B C : Opens X} (P : A ≤ B) (Q : B ≤ C) (x : G.obj (op C)) :
    (G.map (homOfLE P).op).hom ((G.map (homOfLE Q).op).hom x) = (G.map (homOfLE (P.trans Q)).op).hom x := by
  have h := G.map_comp (homOfLE Q).op (homOfLE P).op
  have h2 : (homOfLE Q).op ≫ (homOfLE P).op = (homOfLE (P.trans Q)).op := rfl
  rw [h2] at h
  rw [h]; rfl

theorem unit_stalk_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hxU
  rw [CategoryTheory.ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨W, hxW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 a
    have hcomm := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ (C := AddCommGrpCat.{u}) W x hxW (unitPushRestrict F U).hom) s
    have hg : ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 W x hxW) (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op W)) s)
        = ConcreteCategory.hom (TopCat.Presheaf.germ (pushRestrict F U).1 ⊤ x trivial) 0 := by
      rw [map_zero]
      exact hcomm.symm.trans ha
    obtain ⟨W', hxW', iU, iV, hW'⟩ := TopCat.Presheaf.germ_eq (pushRestrict F U).1 x hxW trivial _ _ hg
    rw [map_zero] at hW'
    have hz : ConcreteCategory.hom (F.1.map (homOfLE ((inf_le_inf_right U (leOfHom iU)).trans inf_le_left)).op) s = 0 :=
      (restr_comp_aux (inf_le_inf_right U (leOfHom iU)) inf_le_left s).symm.trans hW'
    have hi := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res F.1 (homOfLE ((inf_le_inf_right U (leOfHom iU)).trans inf_le_left) : W' ⊓ U ⟶ W) x ⟨hxW', hxU⟩) s
    calc ConcreteCategory.hom (TopCat.Presheaf.germ F.1 W x hxW) s
        = ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (W' ⊓ U) x ⟨hxW', hxU⟩) (ConcreteCategory.hom (F.1.map (homOfLE ((inf_le_inf_right U (leOfHom iU)).trans inf_le_left)).op) s) := hi.symm
      _ = 0 := by rw [hz]; exact map_zero _
  · intro b
    obtain ⟨V, hxV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 b
    refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x ⟨hxV, hxU⟩) t, ?_⟩
    have h1 := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ (C := AddCommGrpCat.{u}) (V ⊓ U) x ⟨hxV, hxU⟩ (unitPushRestrict F U).hom) t
    refine h1.trans ?_
    exact ConcreteCategory.congr_hom (TopCat.Presheaf.germ_res (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x ⟨hxV, hxU⟩) t
end N8
theorem unit_stalk_iso : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∈ U → IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N8.unit_stalk_iso
namespace N4













theorem sheaf_sequences : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∃ (I Q K : TopCat.Sheaf AddCommGrpCat.{u} X) (k : K ⟶ F) (e : F ⟶ I)
      (m : I ⟶ pushRestrict F U) (p : pushRestrict F U ⟶ Q),
      ∃ (hke : k ≫ e = 0) (hmp : m ≫ p = 0),
        (ShortComplex.mk k e hke).ShortExact ∧ (ShortComplex.mk m p hmp).ShortExact ∧
        e ≫ m = unitPushRestrict F U ∧
        ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk Q.1 x) := by
  intro X F U
  refine ⟨Abelian.image (unitPushRestrict F U), cokernel (Abelian.image.ι (unitPushRestrict F U)),
    kernel (Abelian.factorThruImage (unitPushRestrict F U)), kernel.ι _,
    Abelian.factorThruImage (unitPushRestrict F U), Abelian.image.ι (unitPushRestrict F U),
    cokernel.π _, kernel.condition _, cokernel.condition _, ?_, ?_, Abelian.image.fac _, ?_⟩
  · exact ShortComplex.ShortExact.mk (ShortComplex.exact_kernel _)
  · exact ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel _)
  · intro x hx
    apply coker_stalk_zero
    by_cases hxU : x ∈ U
    · have _ := unit_stalk_iso F U x hxU
      have hh : (Abelian.factorThruImage (unitPushRestrict F U)).hom ≫
          (Abelian.image.ι (unitPushRestrict F U)).hom = (unitPushRestrict F U).hom :=
        congrArg (fun φ : F ⟶ pushRestrict F U => φ.hom) (Abelian.image.fac (unitPushRestrict F U))
      have h2 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          (Abelian.factorThruImage (unitPushRestrict F U)).hom ≫
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
            (Abelian.image.ι (unitPushRestrict F U)).hom =
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom := by
        rw [← Functor.map_comp, hh]
      exact epi_of_epi_fac h2
    · have hcl : x ∉ closure (U : Set X) := fun h =>
        hx ⟨h, fun hi => hxU (by rwa [U.isOpen.interior_eq] at hi)⟩
      have hz := pushRestrict_stalk_zero F U x hcl
      exact ⟨fun g h _ => hz.eq_of_src g h⟩
end N4
theorem sheaf_sequences : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X),
    ∃ (I Q K : TopCat.Sheaf AddCommGrpCat.{u} X) (k : K ⟶ F) (e : F ⟶ I)
      (m : I ⟶ pushRestrict F U) (p : pushRestrict F U ⟶ Q),
      ∃ (hke : k ≫ e = 0) (hmp : m ≫ p = 0),
        (ShortComplex.mk k e hke).ShortExact ∧ (ShortComplex.mk m p hmp).ShortExact ∧
        e ≫ m = unitPushRestrict F U ∧
        ∀ x ∉ frontier (U : Set X), IsZero (TopCat.Presheaf.stalk Q.1 x)
  := @N4.sheaf_sequences
namespace N5
theorem ext_chase : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ) {K F I G Q : TopCat.Sheaf AddCommGrpCat.{u} X} (k : K ⟶ F) (e : F ⟶ I) (m : I ⟶ G) (p : G ⟶ Q) (hke : k ≫ e = 0) (hmp : m ≫ p = 0), (ShortComplex.mk k e hke).ShortExact → (ShortComplex.mk m p hmp).ShortExact → Subsingleton (Sheaf.H K (n + 2)) → Subsingleton (Sheaf.H Q (n + 1)) → (∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (e ≫ m)) (add_zero _) = 0) → Subsingleton (Sheaf.H G (n + 1)) := by
  intro X _ n K F I G Q k e m p hke hmp hSA hSB hK hQ hz
  have hG : ∀ x : Sheaf.H G (n + 1), x = 0 := by
    intro x
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hSB x (hQ.allEq _ _)
    obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSA y (rfl : n + 1 + 1 = n + 2) (hK.allEq _ _)
    rw [← hy, ← hw, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
    exact hz w
  exact ⟨fun a b => (hG a).trans (hG b).symm⟩
end N5
theorem ext_chase : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ)
    {K F I G Q : TopCat.Sheaf AddCommGrpCat.{u} X} (k : K ⟶ F) (e : F ⟶ I) (m : I ⟶ G) (p : G ⟶ Q)
    (hke : k ≫ e = 0) (hmp : m ≫ p = 0),
    (ShortComplex.mk k e hke).ShortExact → (ShortComplex.mk m p hmp).ShortExact →
    Subsingleton (Sheaf.H K (n + 2)) → Subsingleton (Sheaf.H Q (n + 1)) →
    (∀ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ (e ≫ m)) (add_zero _) = 0) →
    Subsingleton (Sheaf.H G (n + 1))
  := @N5.ext_chase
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
  intro X _ n h2 hZ ι 𝔘 _hcov κ F hLeray ω
  obtain ⟨I, Q, K, k, e, m, p, hke, hmp, hS1, hS2, hfac, hstalk⟩ := sheaf_sequences F (𝔘 ω)
  have hQ : Subsingleton (Sheaf.H Q (n + 1)) :=
    hZ (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier (frontier_interior_empty (𝔘 ω)) Q hstalk
  have hF : ∀ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (e ≫ m)) (add_zero _) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    obtain ⟨b, hb⟩ := cech_cone F 𝔘 ω n c hc
    have key := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc (cech_map_cocycle F 𝔘 ω n c hc)
    have hcongr : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} X) (c1 c2 : CechCochain G.1 𝔘 (n + 1))
        (e : c1 = c2) (h1 : cechD G.1 𝔘 (n + 1) c1 = 0) (h2 : cechD G.1 𝔘 (n + 1) c2 = 0),
        κ.map G c1 h1 = κ.map G c2 h2 := by
      intro G c1 c2 e h1 h2
      subst e
      rfl
    have hcob := κ.map_coboundary (pushRestrict F (𝔘 ω)) b
      (by rw [hb]; exact cech_map_cocycle F 𝔘 ω n c hc)
    rw [hfac, ← key]
    exact (hcongr _ _ _ hb.symm _ _).trans hcob
  exact ext_chase n k e m p hke hmp hS1 hS2 (h2 K) hQ hF
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
