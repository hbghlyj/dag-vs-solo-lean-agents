import Mathlib

/-! Effort round (high effort, true-record framing), solo run HS4: assembled final proof of the full goal from scratch (no pilot lemmas).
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
open CategoryTheory Limits Abelian Opposite TopologicalSpace

namespace HS4a

section Algebra
variable {C : Type*} [Category C] [Abelian C] [HasExt C]

lemma comp_mk₀_mk₀ {X Y Z W : C} {n : ℕ} (x : Ext X Y n) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (x.comp (Ext.mk₀ g) (add_zero n)).comp (Ext.mk₀ h) (add_zero n)
      = x.comp (Ext.mk₀ (g ≫ h)) (add_zero n) := by
  first
  | rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  | simp [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

lemma ext_surj_aux {A B Z : C} (f : A ⟶ B) (m : ℕ)
    (hC : Subsingleton (Ext Z (cokernel f) m))
    (hK : Subsingleton (Ext Z (kernel (Abelian.factorThruImage f)) (m + 1)))
    (y : Ext Z B m) :
    ∃ x : Ext Z A m, x.comp (Ext.mk₀ f) (add_zero m) = y := by
  have hS1 : (ShortComplex.mk (kernel.ι (Abelian.factorThruImage f)) (Abelian.factorThruImage f)
      (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_kernel _)
  have hS2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_kernel _)
  obtain ⟨x₁, hx₁⟩ := Ext.covariant_sequence_exact₂ Z hS2 y (Subsingleton.elim _ _)
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ Z hS1 x₁ rfl (Subsingleton.elim _ _)
  refine ⟨x₂, ?_⟩
  calc x₂.comp (Ext.mk₀ f) (add_zero m)
      = x₂.comp (Ext.mk₀ (Abelian.factorThruImage f ≫ Abelian.image.ι f)) (add_zero m) := by
        rw [Abelian.image.fac]
    _ = (x₂.comp (Ext.mk₀ (Abelian.factorThruImage f)) (add_zero m)).comp
          (Ext.mk₀ (Abelian.image.ι f)) (add_zero m) := (comp_mk₀_mk₀ x₂ _ _).symm
    _ = x₁.comp (Ext.mk₀ (Abelian.image.ι f)) (add_zero m) := by rw [hx₂]
    _ = y := hx₁

end Algebra

section Stalks
variable {X : TopCat.{u}}

abbrev presh (F : TopCat.Sheaf AddCommGrpCat.{u} X) : TopCat.Presheaf AddCommGrpCat.{u} X := F.1

lemma stalk_surj_of_epi {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : F ⟶ G) [Epi φ] (x : X) :
    Function.Surjective
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom)) := by
  have h1 : Sheaf.IsLocallySurjective φ :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} φ).2 inferInstance
  have h2 : TopCat.Presheaf.IsLocallySurjective φ.hom := by
    first
    | exact h1.locallySurjective
    | exact h1.1
    | exact h1.isLocallySurjective
    | infer_instance
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).1 h2 x

lemma stalk_zero_of_cok {F G Q : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (π : G ⟶ Q)
    [Epi π] (hcomp : η ≫ π = 0) (x : X)
    (hs : Function.Surjective
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom))) :
    IsZero (TopCat.Presheaf.stalk Q.1 x) := by
  have hsπ := stalk_surj_of_epi π x
  have h0 : η.hom ≫ π.hom = 0 := by
    have h := congrArg (fun φ => φ.hom) hcomp
    first
    | exact h
    | simpa using h
  have key : ∀ b, ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom)
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom) b) = 0 := by
    intro b
    obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 b
    have hz : π.hom.app (op V) (η.hom.app (op V) s) = 0 := by
      have h := congrArg (fun φ => φ.app (op V) s) h0
      simpa using h
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply V x hV η.hom s,
      TopCat.Presheaf.stalkFunctor_map_germ_apply V x hV π.hom]
    first
    | (rw [hz]; exact map_zero _)
    | simp [hz]
  have hsub : Subsingleton (TopCat.Presheaf.stalk Q.1 x : AddCommGrpCat.{u}) := by
    constructor
    intro a b
    obtain ⟨a', rfl⟩ := hsπ a
    obtain ⟨a'', rfl⟩ := hsπ b
    obtain ⟨a3, rfl⟩ := hs a'
    obtain ⟨b3, rfl⟩ := hs a''
    rw [key, key]
  exact AddCommGrpCat.isZero_of_subsingleton _

lemma stalk_cok_isZero {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : X)
    (hs : Function.Surjective
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom))) :
    IsZero (TopCat.Presheaf.stalk (cokernel η).1 x) :=
  stalk_zero_of_cok η (cokernel.π η) (cokernel.condition η) x hs

lemma subsing_of_bot (F : TopCat.Sheaf AddCommGrpCat.{u} X) {U : Opens X} (hU : U = ⊥) :
    Subsingleton (F.1.obj (op U) : AddCommGrpCat.{u}) := by
  have ht := TopCat.Sheaf.isTerminalOfEqEmpty F hU
  have hz : IsZero (F.1.obj (op U) : AddCommGrpCat.{u}) := by
    first
    | exact ht.isZero
    | exact IsTerminal.isZero ht
  exact AddCommGrpCat.subsingleton_of_isZero hz

lemma stalk_zero_of_src_zero {G Q : TopCat.Sheaf AddCommGrpCat.{u} X} (π : G ⟶ Q) [Epi π] (x : X)
    (hG : Subsingleton (TopCat.Presheaf.stalk (presh G) x : AddCommGrpCat.{u})) :
    IsZero (TopCat.Presheaf.stalk Q.1 x) := by
  have hsπ := stalk_surj_of_epi π x
  have hsub : Subsingleton (TopCat.Presheaf.stalk Q.1 x : AddCommGrpCat.{u}) := by
    constructor
    intro a b
    obtain ⟨a', rfl⟩ := hsπ a
    obtain ⟨b', rfl⟩ := hsπ b
    rw [@Subsingleton.elim _ hG a' 0, @Subsingleton.elim _ hG b' 0]
  exact AddCommGrpCat.isZero_of_subsingleton _

lemma stalk_eta_surj (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∈ U) :
    Function.Surjective
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (unitPushRestrict F U).hom)) := by
  intro t
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (presh (pushRestrict F U)) t
  refine ⟨(TopCat.Presheaf.germ F.1 (V ⊓ U) x ⟨hV, hx⟩) s, ?_⟩
  first
  | (rw [TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x ⟨hV, hx⟩ (unitPushRestrict F U).hom s,
      ← TopCat.Presheaf.germ_res_apply (presh (pushRestrict F U)) (homOfLE (inf_le_left : V ⊓ U ≤ V)) x
        ⟨hV, hx⟩ s]
     rfl)
  | simp [TopCat.Presheaf.stalkFunctor_map_germ_apply, ← TopCat.Presheaf.germ_res_apply]

lemma stalk_push_subsing (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hx : x ∈ interior (U : Set X)ᶜ) :
    Subsingleton (TopCat.Presheaf.stalk (presh (pushRestrict F U)) x : AddCommGrpCat.{u}) := by
  have hall : ∀ t : (TopCat.Presheaf.stalk (presh (pushRestrict F U)) x : AddCommGrpCat.{u}), t = 0 := by
    intro t
    obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (presh (pushRestrict F U)) t
    let O : Opens X := ⟨interior (U : Set X)ᶜ, isOpen_interior⟩
    let W : Opens X := V ⊓ O
    have hxW : x ∈ W := ⟨hV, hx⟩
    have hWU : W ⊓ U = ⊥ := by
      ext y
      constructor
      · rintro ⟨⟨_, hy⟩, hyU⟩
        exact absurd hyU (interior_subset hy)
      · intro hy
        simp at hy
    have hsubW : Subsingleton ((presh (pushRestrict F U)).obj (op W) : AddCommGrpCat.{u}) :=
      subsing_of_bot F hWU
    have hres := TopCat.Presheaf.germ_res_apply (presh (pushRestrict F U))
      (homOfLE (inf_le_left : W ≤ V)) x hxW s
    have hz : (presh (pushRestrict F U)).map (homOfLE (inf_le_left : W ≤ V)).op s = 0 :=
      @Subsingleton.elim _ hsubW _ _
    rw [← hres, hz, map_zero]
  constructor
  intro t t'
  rw [hall t, hall t']

end Stalks



section Cech2
variable {X : TopCat.{u}} {ι : Type v} {𝔘 : ι → Opens X}

abbrev res (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X} (h : A ≤ B) :
    P.obj (op B) →+ P.obj (op A) :=
  (P.map (homOfLE h).op).hom

lemma res_res {P : TopCat.Presheaf AddCommGrpCat.{u} X} {A B C : Opens X} (hAB : A ≤ B)
    (hBC : B ≤ C) (x : P.obj (op C)) : res P hAB (res P hBC x) = res P (hAB.trans hBC) x := by
  first
  | (rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl)
  | (simp only [res, ← Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]; rfl)
  | simp [res, ← Functor.map_comp]

lemma cochain_congr {P : TopCat.Presheaf AddCommGrpCat.{u} X} {p : ℕ}
    (c : CechCochain P 𝔘 p) {ρ ρ' : Fin (p+1) → ι} (h : ρ = ρ') {A : Opens X}
    (h1 : A ≤ cechInter 𝔘 ρ) (h2 : A ≤ cechInter 𝔘 ρ') :
    res P h1 (c ρ) = res P h2 (c ρ') := by
  subst h
  rfl

lemma cechInter_cons (i : ι) {p : ℕ} (ρ : Fin (p+1) → ι) :
    cechInter 𝔘 (Fin.cons i ρ : Fin (p+2) → ι) = 𝔘 i ⊓ cechInter 𝔘 ρ := by
  unfold cechInter
  apply le_antisymm
  · refine le_inf ?_ ?_
    · exact (iInf_le (fun k : Fin (p+2) => 𝔘 ((Fin.cons i ρ : Fin (p+2) → ι) k)) 0).trans (le_of_eq (by simp))
    · refine le_iInf fun k => ?_
      exact (iInf_le (fun k : Fin (p+2) => 𝔘 ((Fin.cons i ρ : Fin (p+2) → ι) k)) k.succ).trans (le_of_eq (by simp))
  · refine le_iInf fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero]
      exact inf_le_left
    · simp only [Fin.cons_succ]
      exact inf_le_right.trans (iInf_le (fun k : Fin (p+1) => 𝔘 (ρ k)) j)

lemma cons_comp_succ {p : ℕ} (ω : ι) (σ : Fin (p+2) → ι) (k : Fin (p+2)) :
    (Fin.cons ω σ : Fin (p+3) → ι) ∘ (k.succ).succAbove = Fin.cons ω (σ ∘ k.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [Fin.succ_succAbove_zero]
  · simp [Fin.succ_succAbove_succ]

lemma inter_le_cons {p : ℕ} (ω : ι) (σ : Fin (p+2) → ι) (k : Fin (p+2)) :
    cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ k.succAbove) : Fin (p+2) → ι) := by
  rw [cechInter_cons]
  exact le_inf inf_le_right (inf_le_left.trans (cechInter_le 𝔘 σ k))

lemma cechD_apply {P : TopCat.Presheaf AddCommGrpCat.{u} X} {p : ℕ}
    (c : CechCochain P 𝔘 p) (σ : Fin (p+2) → ι) :
    cechD P 𝔘 p c σ
      = ∑ k : Fin (p+2), (-1 : ℤ) ^ (k : ℕ) • res P (cechInter_le 𝔘 σ k) (c (σ ∘ k.succAbove)) :=
  rfl

lemma cocycle_id (P : TopCat.Presheaf AddCommGrpCat.{u} X) (ω : ι) {n : ℕ}
    (c : CechCochain P 𝔘 (n+1)) (hc : cechD P 𝔘 (n+1) c = 0) (σ : Fin (n+2) → ι) :
    res P (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ) (c σ)
      = ∑ k : Fin (n+2), (-1 : ℤ) ^ (k : ℕ)
          • res P (inter_le_cons ω σ k) (c (Fin.cons ω (σ ∘ k.succAbove))) := by
  have hτ : (∑ j : Fin (n+3), (-1 : ℤ) ^ (j : ℕ)
      • res P (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n+3) → ι) j)
          (c ((Fin.cons ω σ : Fin (n+3) → ι) ∘ j.succAbove))) = 0 :=
    congrFun hc (Fin.cons ω σ : Fin (n+3) → ι)
  rw [Fin.sum_univ_succ] at hτ
  have e0 : (Fin.cons ω σ : Fin (n+3) → ι) ∘ (0 : Fin (n+3)).succAbove = σ := by
    funext i
    simp
  have h2 : cechInter 𝔘 (Fin.cons ω σ : Fin (n+3) → ι) ≤ cechInter 𝔘 σ := by
    have := cechInter_le 𝔘 (Fin.cons ω σ : Fin (n+3) → ι) 0
    rwa [e0] at this
  have t0 := cochain_congr c e0 (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n+3) → ι) 0) h2
  have hk : ∀ k : Fin (n+2), cechInter 𝔘 (Fin.cons ω σ : Fin (n+3) → ι)
      ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ k.succAbove) : Fin (n+2) → ι) := by
    intro k
    have := cechInter_le 𝔘 (Fin.cons ω σ : Fin (n+3) → ι) k.succ
    rwa [cons_comp_succ] at this
  have tk : ∀ k : Fin (n+2), res P (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n+3) → ι) k.succ)
      (c ((Fin.cons ω σ : Fin (n+3) → ι) ∘ (k.succ).succAbove))
      = res P (hk k) (c (Fin.cons ω (σ ∘ k.succAbove))) := fun k =>
    cochain_congr c (cons_comp_succ ω σ k) _ _
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ] at hτ
  rw [t0] at hτ
  simp only [tk] at hτ
  have hV : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (n+3) → ι) := by
    rw [cechInter_cons]
    exact le_inf inf_le_right inf_le_left
  have hθ := congrArg (res P hV) hτ
  simp only [map_add, map_sum, map_zsmul, map_zero, res_res] at hθ
  have hneg : ∑ k : Fin (n+2), (-1 : ℤ) ^ ((k : ℕ) + 1)
        • res P (hV.trans (hk k)) (c (Fin.cons ω (σ ∘ k.succAbove)))
      = - ∑ k : Fin (n+2), (-1 : ℤ) ^ (k : ℕ)
        • res P (inter_le_cons ω σ k) (c (Fin.cons ω (σ ∘ k.succAbove))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [pow_succ, mul_smul, smul_neg]
  rw [hneg] at hθ
  exact add_neg_eq_zero.mp hθ

end Cech2



section Step
variable {X : TopCat.{u}} {ι : Type v} {𝔘 : ι → Opens X}

lemma res_push (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) {A B : Opens X} (h : A ≤ B)
    (y : (presh (pushRestrict F U)).obj (op B)) :
    res (presh (pushRestrict F U)) h y = res (presh F) (inf_le_inf_right U h) y :=
  rfl

def bcoch (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) {n : ℕ}
    (c : CechCochain (presh F) 𝔘 (n+1)) : CechCochain (presh (pushRestrict F (𝔘 ω))) 𝔘 n :=
  fun ρ => res (presh F)
    (show cechInter 𝔘 ρ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω ρ : Fin (n+2) → ι) by
      rw [cechInter_cons]
      exact le_of_eq (inf_comm _ _))
    (c (Fin.cons ω ρ : Fin (n+2) → ι))

lemma cechD_bcoch (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) {n : ℕ}
    (c : CechCochain (presh F) 𝔘 (n+1)) (σ : Fin (n+2) → ι) :
    cechD (presh (pushRestrict F (𝔘 ω))) 𝔘 n (bcoch F ω c) σ
      = ∑ k : Fin (n+2), (-1 : ℤ) ^ (k : ℕ)
          • res (presh F) (inter_le_cons ω σ k) (c (Fin.cons ω (σ ∘ k.succAbove))) := by
  rw [cechD_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [res_push]
  exact res_res _ _ _

lemma cechMap_eq_cechD (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) {n : ℕ}
    (c : CechCochain (presh F) 𝔘 (n+1)) (hc : cechD (presh F) 𝔘 (n+1) c = 0) :
    cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n+1) c
      = cechD (presh (pushRestrict F (𝔘 ω))) 𝔘 n (bcoch F ω c) := by
  funext σ
  rw [cechD_bcoch]
  exact cocycle_id (presh F) ω c hc σ

lemma nat_apply {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) {A B : Opens X}
    (h : A ≤ B) (x : F.obj (op B)) :
    (f.app (op A)).hom ((F.map (homOfLE h).op).hom x)
      = (G.map (homOfLE h).op).hom ((f.app (op B)).hom x) := by
  have h2 : F.map (homOfLE h).op ≫ f.app (op A) = f.app (op B) ≫ G.map (homOfLE h).op :=
    f.naturality (homOfLE h).op
  have h3 := congrArg (fun φ : F.obj (op B) ⟶ G.obj (op A) => ConcreteCategory.hom φ x) h2
  first
  | simpa using h3
  | simpa [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] using h3
  | exact h3

lemma cechMap_cechD {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (p : ℕ)
    (c : CechCochain F 𝔘 p) :
    cechD G 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p+1) (cechD F 𝔘 p c) := by
  funext σ
  rw [cechD_apply]
  change _ = (f.app (op (cechInter 𝔘 σ))).hom (cechD F 𝔘 p c σ)
  rw [cechD_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  exact (nat_apply f _ _).symm

lemma cechMap_zero {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (p : ℕ) :
    cechMap f 𝔘 p (0 : CechCochain F 𝔘 p) = 0 := by
  funext σ
  exact map_zero _

variable [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)]

lemma stepB {n : ℕ} (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (hLeray : ∀ x : Sheaf.H F (n+1), ∃ c hc, κ.map F c hc = x) (ω : ι) (x : Sheaf.H F (n+1)) :
    Ext.comp x (Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n+1)) = 0 := by
  obtain ⟨c, hc, rfl⟩ := hLeray x
  have hc' : cechD (presh (pushRestrict F (𝔘 ω))) 𝔘 (n+1)
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n+1) c) = 0 := by
    rw [cechMap_cechD, hc]
    exact cechMap_zero _ _
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
  have key : ∀ (c' : CechCochain (presh (pushRestrict F (𝔘 ω))) 𝔘 (n+1))
      (h' : cechD (presh (pushRestrict F (𝔘 ω))) 𝔘 (n+1) c' = 0),
      c' = cechD (presh (pushRestrict F (𝔘 ω))) 𝔘 n (bcoch F ω c) →
        κ.map (pushRestrict F (𝔘 ω)) c' h' = 0 := by
    intro c' h' e
    subst e
    exact κ.map_coboundary _ _ h'
  exact key _ _ (cechMap_eq_cechD F ω c hc)

end Step




end HS4a

open HS4a

theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hdimN ι 𝔘 _ κ F hLeray ω
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    have hfr : IsClosed (frontier ((𝔘 ω : Opens X) : Set X)) := isClosed_frontier
    have hint : interior (frontier ((𝔘 ω : Opens X) : Set X)) = ∅ := by
      rw [← frontier_compl]
      exact interior_frontier (𝔘 ω).isOpen.isClosed_compl
    have hstalk : ∀ x ∉ frontier ((𝔘 ω : Opens X) : Set X),
        IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F (𝔘 ω))).1 x) := by
      intro x hx
      by_cases hxU : x ∈ 𝔘 ω
      · exact stalk_cok_isZero (unitPushRestrict F (𝔘 ω)) x (stalk_eta_surj F (𝔘 ω) x hxU)
      · have hcl : x ∉ closure ((𝔘 ω : Opens X) : Set X) :=
          fun h => hx ⟨h, fun hi => hxU (interior_subset hi)⟩
        have hmem : x ∈ interior ((𝔘 ω : Opens X) : Set X)ᶜ := by
          rw [interior_compl]
          exact hcl
        exact stalk_zero_of_src_zero (cokernel.π (unitPushRestrict F (𝔘 ω))) x
          (stalk_push_subsing F (𝔘 ω) x hmem)
    have hC := hdimN _ hfr hint (cokernel (unitPushRestrict F (𝔘 ω))) hstalk
    have hK := hdim (kernel (Abelian.factorThruImage (unitPushRestrict F (𝔘 ω))))
    obtain ⟨x, hx⟩ := ext_surj_aux (unitPushRestrict F (𝔘 ω)) (n + 1) hC hK y
    rw [← hx]
    exact stepB κ F hLeray ω x
  exact ⟨fun a b => by rw [hzero a, hzero b]⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
