import Mathlib

/-! Framing experiment, wave 3 (invented-record framing), solo run FS3: assembled final proof of the full goal from scratch (no pilot lemmas).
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
universe s t

theorem ext_surj_aux {C : Type s} [Category.{t} C] [Abelian C] [HasExt.{w} C]
    (Z A B : C) (f : A ⟶ B) (m : ℕ)
    (hK : Subsingleton (Abelian.Ext Z (kernel (Abelian.factorThruImage f)) (m + 1)))
    (hC : Subsingleton (Abelian.Ext Z (cokernel f) m))
    (y : Abelian.Ext Z B m) :
    ∃ x : Abelian.Ext Z A m, x.comp (Abelian.Ext.mk₀ f) (add_zero m) = y := by
  have hfac : Abelian.factorThruImage f ≫ Abelian.image.ι f = f := Abelian.image.fac f
  have w : Abelian.image.ι f ≫ cokernel.π f = 0 := by
    apply (cancel_epi (Abelian.factorThruImage f)).1
    rw [← Category.assoc, hfac, cokernel.condition, comp_zero]
  have hex2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) w).Exact :=
    (ShortComplex.exact_iff_exact_image_ι _).mp (ShortComplex.exact_cokernel f)
  have hS2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) w).ShortExact :=
    ShortComplex.ShortExact.mk' hex2 inferInstance inferInstance
  have hepi : Epi (Abelian.factorThruImage f) := inferInstance
  have hmono : Mono (kernel.ι (Abelian.factorThruImage f)) := inferInstance
  have hS1 : (ShortComplex.kernelSequence (Abelian.factorThruImage f)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) hmono hepi
  obtain ⟨x1, hx1⟩ : ∃ x1 : Abelian.Ext Z (Abelian.image f) m,
      x1.comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) = y :=
    Abelian.Ext.covariant_sequence_exact₂ Z hS2 y (Subsingleton.elim (α := Abelian.Ext Z (cokernel f) m) _ _)
  obtain ⟨x2, hx2⟩ : ∃ x2 : Abelian.Ext Z A m,
      x2.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero m) = x1 :=
    Abelian.Ext.covariant_sequence_exact₃ Z hS1 x1 rfl
      (Subsingleton.elim (α := Abelian.Ext Z (kernel (Abelian.factorThruImage f)) (m + 1)) _ _)
  refine ⟨x2, ?_⟩
  have key : (Abelian.Ext.mk₀ f : Abelian.Ext A B 0) =
      (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, hfac]
  rw [key, ← Abelian.Ext.comp_assoc, hx2, hx1]
  all_goals simp

theorem frontier_interior_empty {X : TopCat.{u}} (U : Opens X) :
    interior (frontier (U : Set X)) = ∅ := by
  have hsub : frontier (U : Set X) ⊆ (U : Set X)ᶜ := fun y hy => by
    have h := hy.2
    rwa [U.isOpen.interior_eq] at h
  have h2 : interior (frontier (U : Set X)) ⊆ (closure (U : Set X))ᶜ := by
    have := interior_mono hsub
    rwa [interior_compl] at this
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  exact (h2 hx) (frontier_subset_closure (interior_subset hx))

theorem cons_comp_succAbove {ι : Type v} {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι) (k : Fin (m + 1)) :
    (Fin.cons ω σ : Fin (m + 2) → ι) ∘ k.succ.succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Fin.succ_succAbove_zero]
  · simp [Fin.succ_succAbove_succ]

theorem cons_comp_zero_succAbove {ι : Type v} {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι) :
    (Fin.cons ω σ : Fin (m + 2) → ι) ∘ (0 : Fin (m + 2)).succAbove = σ := by
  funext j
  simp [Fin.zero_succAbove]

theorem cechInter_cons {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (τ : Fin (n + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω τ : Fin (n + 2) → ι) = cechInter 𝔘 τ ⊓ 𝔘 ω := by
  apply le_antisymm
  · exact le_inf (le_iInf fun k => iInf_le _ k.succ) (iInf_le _ 0)
  · exact le_iInf fun k => Fin.cases inf_le_right (fun j => inf_le_left.trans (iInf_le _ j)) k

theorem face_eq {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) {q : ℕ}
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (c : CechCochain F 𝔘 q)
    (τ : Fin (q + 2) → ι) (k : Fin (q + 2)) (τ' : Fin (q + 1) → ι)
    (h : τ ∘ k.succAbove = τ') (hle : cechInter 𝔘 τ ≤ cechInter 𝔘 τ') :
    (F.map (homOfLE (cechInter_le 𝔘 τ k)).op).hom (c (τ ∘ k.succAbove)) =
      (F.map (homOfLE hle).op).hom (c τ') := by
  subst h
  rfl

theorem map_map_apply {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) =
      (F.map (homOfLE (h1.trans h2)).op).hom x := by
  have h := congrArg (fun φ : F.obj (op C) ⟶ F.obj (op A) => φ.hom x)
    (F.map_comp (homOfLE h2).op (homOfLE h1).op)
  exact h.symm

theorem nat_apply {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G)
    {V W : (Opens X)ᵒᵖ} (h : V ⟶ W) (x : F.obj V) :
    (G.map h).hom ((f.app V).hom x) = (f.app W).hom ((F.map h).hom x) := by
  have h' := congrArg (fun φ : F.obj V ⟶ G.obj W => φ.hom x) (f.naturality h)
  exact h'.symm

def cechHom {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (c : CechCochain F 𝔘 (n + 1)) :
    CechCochain (restrictPush F (𝔘 ω)) 𝔘 n :=
  fun τ => (F.map (homOfLE (le_of_eq (cechInter_cons 𝔘 ω τ).symm)).op).hom (c (Fin.cons ω τ))

theorem cechD_cechMap {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) {p : ℕ}
    {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (c : CechCochain F 𝔘 p) :
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD F 𝔘 p c) := by
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nat_apply f]

def cechRHS {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (c : CechCochain F 𝔘 (n + 1))
    (σ : Fin (n + 2) → ι) (k : Fin (n + 2)) : (restrictPush F (𝔘 ω)).obj (op (cechInter 𝔘 σ)) :=
  ((restrictPush F (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 σ k)).op).hom
    (cechHom 𝔘 ω F c (σ ∘ k.succAbove))

theorem cech_homotopy {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (c : CechCochain F 𝔘 (n + 1))
    (hc : cechD F 𝔘 (n + 1) c = 0) :
    cechMap (unitRestrictPush F (𝔘 ω)) 𝔘 (n + 1) c =
      cechD (restrictPush F (𝔘 ω)) 𝔘 n (cechHom 𝔘 ω F c) := by
  funext σ
  have hc' : ∑ k : Fin (n + 1 + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k)).op).hom
        (c (Fin.cons ω σ ∘ k.succAbove)) = 0 := congrFun hc (Fin.cons ω σ)
  rw [Fin.sum_univ_succ] at hc'
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ] at hc'
  have hle0 : cechInter 𝔘 (Fin.cons ω σ : Fin (n + 2 + 1) → ι) ≤ cechInter 𝔘 σ := by
    have := cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 2 + 1) → ι) 0
    rwa [cons_comp_zero_succAbove] at this
  have term0 := face_eq 𝔘 F c (Fin.cons ω σ : Fin (n + 2 + 1) → ι) 0 σ
    (cons_comp_zero_succAbove ω σ) hle0
  rw [term0] at hc'
  have hL : ∀ x : F.obj (op (cechInter 𝔘 σ)),
      (F.map (homOfLE (le_of_eq (cechInter_cons 𝔘 ω σ).symm)).op).hom
        ((F.map (homOfLE hle0).op).hom x) = (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom x :=
    fun x => map_map_apply F _ _ x
  have hterm : ∀ k' : Fin (n + 2),
      (F.map (homOfLE (le_of_eq (cechInter_cons 𝔘 ω σ).symm)).op).hom
        ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 2 + 1) → ι) k'.succ)).op).hom
          (c (Fin.cons ω σ ∘ k'.succ.succAbove))) = cechRHS 𝔘 ω F c σ k' := by
    intro k'
    have e1 := face_eq 𝔘 F c (Fin.cons ω σ : Fin (n + 2 + 1) → ι) k'.succ
      (Fin.cons ω (σ ∘ k'.succAbove)) (cons_comp_succAbove ω σ k')
      (by rw [← cons_comp_succAbove]; exact cechInter_le _ _ _)
    rw [e1]
    dsimp only [cechRHS, cechHom, restrictPush]
    exact (map_map_apply F _ _ _).trans (map_map_apply F _ _ _).symm
  have hρ := congrArg (fun y => (F.map (homOfLE (le_of_eq (cechInter_cons 𝔘 ω σ).symm)).op).hom y) hc'
  simp only [map_add, map_sum, map_zsmul, map_zero, hL, hterm] at hρ
  refine (eq_neg_of_add_eq_zero_left hρ).trans ?_
  show -∑ x : Fin (n + 2), ((-1 : ℤ) ^ ((x : ℕ) + 1)) • cechRHS 𝔘 ω F c σ x =
    ∑ x : Fin (n + 2), ((-1 : ℤ) ^ (x : ℕ)) • cechRHS 𝔘 ω F c σ x
  simp only [pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, neg_neg]

theorem coboundary_map_zero {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n)
    (G : TopCat.Sheaf AddCommGrpCat.{u} X) (c' : CechCochain G.1 𝔘 (n + 1))
    (b : CechCochain G.1 𝔘 n) (h : c' = cechD G.1 𝔘 n b)
    (hc' : cechD G.1 𝔘 (n + 1) c' = 0) : κ.map G c' hc' = 0 := by
  subst h
  exact κ.map_coboundary G b hc'

theorem cech_hzero {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]
    {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (hLeray : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι)
    (x : Sheaf.H F (n + 1)) :
    x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  obtain ⟨c, hc, rfl⟩ := hLeray x
  have hcoc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [cechD_cechMap 𝔘 (unitPushRestrict F (𝔘 ω)).hom c, hc]
    funext σ
    exact map_zero _
  have hb := cech_homotopy 𝔘 ω F.1 c hc
  have hz := coboundary_map_zero 𝔘 n κ (pushRestrict F (𝔘 ω))
    (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) (cechHom 𝔘 ω F.1 c) hb hcoc
  have hn := κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hcoc
  rw [← hn]
  exact hz

theorem zero_of_bot {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (A : Opens X)
    (hA : A = ⊥) : Subsingleton (F.1.obj (op A)) := by
  subst hA
  exact AddCommGrpCat.subsingleton_of_isZero ((TopCat.Sheaf.isTerminalOfEmpty F).isZero)

theorem stalk_cokernel_zero {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : Opens X) (x : X) (hx : x ∉ frontier (U : Set X)) :
    IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  set η := unitPushRestrict F U with hη
  set π := cokernel.π η with hπ
  haveI hLS : CategoryTheory.Sheaf.IsLocallySurjective π :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} _).mpr inferInstance
  have hcover : ∀ (V : Opens X) (s : (cokernel η).1.obj (op V)) (y : X), y ∈ V →
      ∃ (W : Opens X) (_ : y ∈ W) (hWV : W ≤ V) (t : (restrictPush F.1 U).obj (op W)),
        (π.hom.app (op W)) t = (cokernel η).1.map (homOfLE hWV).op s := by
    intro V s y hy
    have hmem := CategoryTheory.Presheaf.IsLocallySurjective.imageSieve_mem
      (J := Opens.grothendieckTopology X) (f := π.hom) (self := hLS) s
    obtain ⟨W, i, hS, hyW⟩ := (Opens.mem_grothendieckTopology _).mp hmem y hy
    obtain ⟨t, ht⟩ := hS
    exact ⟨W, hyW, leOfHom i, t, ht⟩
  have hπη : ∀ (V : Opens X) (f : F.1.obj (op V)), (π.hom.app (op V)) ((η.hom.app (op V)) f) = 0 := by
    intro V f
    exact congrArg (fun φ : F ⟶ cokernel η => ((φ.hom.app (op V)).hom f)) (cokernel.condition η)
  have hnat : ∀ (A B : Opens X) (h : A ≤ B) (t : (restrictPush F.1 U).obj (op B)),
      (cokernel η).1.map (homOfLE h).op ((π.1.app (op B)) t) =
        (π.1.app (op A)) ((restrictPush F.1 U).map (homOfLE h).op t) := by
    intro A B h t
    exact (congrArg (fun φ : (restrictPush F.1 U).obj (op B) ⟶ (cokernel η).1.obj (op A) => φ.hom t)
      (π.hom.naturality (homOfLE h).op)).symm
  have hzero : ∀ (V : Opens X) (hxV : x ∈ V) (s : (cokernel η).1.obj (op V)),
      TopCat.Presheaf.germ (cokernel η).1 V x hxV s = 0 := by
    intro V hxV s
    obtain ⟨W, hxW, hWV, t, ht⟩ := hcover V s x hxV
    by_cases hxU : x ∈ U
    · have hxW' : x ∈ W ⊓ U := ⟨hxW, hxU⟩
      have hWV' : W ⊓ U ≤ V := inf_le_left.trans hWV
      calc TopCat.Presheaf.germ (cokernel η).1 V x hxV s
          = TopCat.Presheaf.germ (cokernel η).1 (W ⊓ U) x hxW' ((cokernel η).1.map (homOfLE hWV').op s) :=
            (TopCat.Presheaf.germ_res_apply (cokernel η).1 (homOfLE hWV') x hxW' s).symm
        _ = TopCat.Presheaf.germ (cokernel η).1 (W ⊓ U) x hxW'
              ((cokernel η).1.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op
                ((cokernel η).1.map (homOfLE hWV).op s)) := by
            exact congrArg _ (map_map_apply (cokernel η).1 inf_le_left hWV s).symm
        _ = TopCat.Presheaf.germ (cokernel η).1 (W ⊓ U) x hxW'
              ((π.1.app (op (W ⊓ U))) ((restrictPush F.1 U).map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op t)) := by
            rw [← ht, hnat]
        _ = TopCat.Presheaf.germ (cokernel η).1 (W ⊓ U) x hxW' ((π.1.app (op (W ⊓ U))) ((η.1.app (op (W ⊓ U))) t)) := rfl
        _ = 0 := by rw [hπη (W ⊓ U) t]; exact map_zero _
    · have hxO : x ∈ interior ((U : Set X)ᶜ) := by
        rw [interior_compl]
        intro hcl
        exact hx ⟨hcl, by rw [U.isOpen.interior_eq]; exact hxU⟩
      let O : Opens X := ⟨interior ((U : Set X)ᶜ), isOpen_interior⟩
      have hxO' : x ∈ O := hxO
      have hxW' : x ∈ W ⊓ O := ⟨hxW, hxO'⟩
      have hWO : W ⊓ O ≤ V := inf_le_left.trans hWV
      have hbot : (W ⊓ O) ⊓ U = ⊥ := by
        apply Opens.ext
        rw [Opens.coe_bot]
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hyO⟩, hyU⟩
        exact (interior_subset hyO) hyU
      have hsub : Subsingleton ((restrictPush F.1 U).obj (op (W ⊓ O))) :=
        zero_of_bot F ((W ⊓ O) ⊓ U) hbot
      haveI := hsub
      have h0 : (restrictPush F.1 U).map (homOfLE (inf_le_left : W ⊓ O ≤ W)).op t = 0 :=
        Subsingleton.elim _ _
      calc TopCat.Presheaf.germ (cokernel η).1 V x hxV s
          = TopCat.Presheaf.germ (cokernel η).1 (W ⊓ O) x hxW' ((cokernel η).1.map (homOfLE hWO).op s) :=
            (TopCat.Presheaf.germ_res_apply (cokernel η).1 (homOfLE hWO) x hxW' s).symm
        _ = TopCat.Presheaf.germ (cokernel η).1 (W ⊓ O) x hxW'
              ((cokernel η).1.map (homOfLE (inf_le_left : W ⊓ O ≤ W)).op
                ((cokernel η).1.map (homOfLE hWV).op s)) := by
            exact congrArg _ (map_map_apply (cokernel η).1 inf_le_left hWV s).symm
        _ = TopCat.Presheaf.germ (cokernel η).1 (W ⊓ O) x hxW'
              ((π.1.app (op (W ⊓ O))) ((restrictPush F.1 U).map (homOfLE (inf_le_left : W ⊓ O ≤ W)).op t)) := by
            rw [← ht, hnat]
        _ = TopCat.Presheaf.germ (cokernel η).1 (W ⊓ O) x hxW' ((π.hom.app (op (W ⊓ O))).hom 0) := by
            rw [h0]
            rfl
        _ = 0 := by
            rw [map_zero (π.hom.app (op (W ⊓ O))).hom]
            exact map_zero (TopCat.Presheaf.germ (cokernel η).1 (W ⊓ O) x hxW').hom
  refine @AddCommGrpCat.isZero_of_subsingleton _ ?_
  constructor
  intro a b
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (cokernel η).1 a
  obtain ⟨V', hxV', s', rfl⟩ := TopCat.Presheaf.exists_germ_eq (cokernel η).1 b
  rw [hzero V hxV s, hzero V' hxV' s']

theorem top_cohomology_pushRestrict_eq_zero :
    ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
      (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
      (∀ Z : Set X, IsClosed Z → interior Z = ∅ →
        ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) →
          Subsingleton (Sheaf.H G (n + 1))) →
      ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) →
        ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X),
          (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) →
          ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimNZ ι 𝔘 _ κ F hLeray ω
  have hsurj : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1),
      ∃ x : Sheaf.H F (n + 1),
        x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = y :=
    fun y => ext_surj_aux _ F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) (n + 1)
      (hdim _)
      (hdimNZ _ isClosed_frontier (frontier_interior_empty (𝔘 ω)) _
        (fun x hx => stalk_cokernel_zero F (𝔘 ω) x hx))
      y
  have hzero : ∀ x : Sheaf.H F (n + 1),
      x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 :=
    fun x => cech_hzero 𝔘 n κ F hLeray ω x
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj a
  obtain ⟨x', rfl⟩ := hsurj b
  rw [hzero x, hzero x']
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
