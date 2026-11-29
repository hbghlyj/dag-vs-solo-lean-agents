import Mathlib

/-! Framing experiment, wave 3 (expect-success framing), solo run ES3: assembled final proof of the full goal from scratch (no pilot lemmas).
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
open CategoryTheory Limits

theorem ext_surj_aux {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (Z A B : C) (f : A ⟶ B) (n : ℕ)
    (h1 : Subsingleton (Abelian.Ext Z (cokernel f) n))
    (h2 : Subsingleton (Abelian.Ext Z (kernel f) (n + 1)))
    (x : Abelian.Ext Z B n) :
    ∃ y : Abelian.Ext Z A n, y.comp (Abelian.Ext.mk₀ f) (add_zero n) = x := by
  have hz1 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    apply (cancel_mono (Abelian.image.ι f)).1
    simp
  have hz2 : Abelian.image.ι f ≫ cokernel.π f = 0 := kernel.condition _
  have ex1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz1).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι (kernel.ι f) hz1
      (fun g' hg' => kernel.lift f g' (by
        rw [← Abelian.image.fac f, ← Category.assoc, hg', zero_comp]))
      (fun g' hg' => kernel.lift_ι _ _ _)
      (fun g' hg' m hm => by
        apply (cancel_mono (kernel.ι f)).1
        simp [hm]))
  have ex2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) hz2).Exact :=
    ShortComplex.exact_kernel (cokernel.π f)
  have sh1 := ShortComplex.ShortExact.mk' ex1 inferInstance inferInstance
  have sh2 := ShortComplex.ShortExact.mk' ex2 inferInstance inferInstance
  have hC : x.comp (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero n) = 0 := Subsingleton.elim _ _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.covariant_sequence_exact₂ Z sh2 x hC
  have hK : x₁.comp sh1.extClass rfl = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ Z sh1 x₁ rfl hK
  refine ⟨y, ?_⟩
  have hf : Abelian.Ext.mk₀ f = (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp
      (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  rw [hf, ← Abelian.Ext.comp_assoc, hy]
  · exact hx₁
  all_goals simp

theorem stalk_quotient_isZero {X : TopCat.{u}} {F G Q : TopCat.Sheaf AddCommGrpCat.{u} X}
    (η : F ⟶ G) (π : G ⟶ Q) (hcomp : η ≫ π = 0) (hπ : Sheaf.IsLocallySurjective π) (x : X)
    (hsurj : Function.Surjective
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom))) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj Q.1) := by
  have hc : η.hom ≫ π.hom = 0 := by
    have h := congrArg (fun φ => φ.hom) hcomp
    simpa using h
  have hst := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks π.hom).1 hπ x
  have h0 : ∀ q : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj Q.1, q = 0 := by
    intro q
    obtain ⟨g, rfl⟩ := hst q
    obtain ⟨f, rfl⟩ := hsurj g
    have hmap : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom = 0 := by
      rw [← Functor.map_comp, hc, Functor.map_zero]
    have := ConcreteCategory.congr_hom hmap f
    rw [ConcreteCategory.comp_apply] at this
    exact this
  haveI : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj Q.1) :=
    ⟨fun a b => by rw [h0 a, h0 b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

theorem cokernel_pi_locallySurj {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (η : F ⟶ G) : Sheaf.IsLocallySurjective (cokernel.π η) :=
  (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} (cokernel.π η)).2 inferInstance

theorem sheaf_obj_bot_subsingleton {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (T : Opens X) (hT : T = ⊥) : Subsingleton (F.1.obj (op T)) := by
  subst hT
  have hbot : (⊥ : Sieve (⊥ : Opens X)) ∈ Opens.grothendieckTopology X (⊥ : Opens X) := by
    intro x hx
    simp at hx
  have hterm := CategoryTheory.Sheaf.isTerminalOfBotCover F (⊥ : Opens X) hbot
  exact AddCommGrpCat.subsingleton_of_isZero hterm.isZero

theorem stalk_restrictPush_surj {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : Opens X) (x : X) (hxU : x ∈ U) :
    Function.Surjective
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (unitRestrictPush P U))) := by
  intro g
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (restrictPush P U) g
  refine ⟨TopCat.Presheaf.germ P (V ⊓ U) x (Set.mem_inter hxV hxU) s, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x (Set.mem_inter hxV hxU)
    (unitRestrictPush P U) s]
  rw [← TopCat.Presheaf.germ_res_apply (restrictPush P U)
    (homOfLE (inf_le_left : V ⊓ U ≤ V)) x (Set.mem_inter hxV hxU) s]
  rfl

theorem stalk_restrictPush_subsingleton {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : Opens X) (x : X) (hx : x ∈ interior ((U : Set X)ᶜ)) :
    Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (restrictPush F.1 U)) := by
  have key : ∀ a : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (restrictPush F.1 U),
      a = 0 := by
    intro a
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (restrictPush F.1 U) a
    let O : Opens X := ⟨interior ((U : Set X)ᶜ), isOpen_interior⟩
    let W : Opens X := V ⊓ O
    have hxW : x ∈ W := Set.mem_inter hxV hx
    have hWU : W ⊓ U = ⊥ := eq_bot_iff.2 (fun y hy => absurd hy.2 (interior_subset hy.1.2))
    have hsub : Subsingleton ((restrictPush F.1 U).obj (op W)) :=
      sheaf_obj_bot_subsingleton F (W ⊓ U) hWU
    have hres := TopCat.Presheaf.germ_res_apply (restrictPush F.1 U)
      (homOfLE (inf_le_left : W ≤ V)) x hxW s
    rw [← hres]
    have hz : ConcreteCategory.hom ((restrictPush F.1 U).map (homOfLE (inf_le_left : W ≤ V)).op) s = 0 :=
      Subsingleton.elim _ _
    rw [hz]
    exact map_zero _
  exact ⟨fun a b => by rw [key a, key b]⟩

theorem interior_frontier_of_isOpen {X : Type*} [TopologicalSpace X] (U : Set X) (hU : IsOpen U) :
    interior (frontier U) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 (fun x hx => ?_)
  have hx1 : x ∈ frontier U := interior_subset hx
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hx1.1 (interior (frontier U)) isOpen_interior hx
  have hy : y ∈ frontier U := interior_subset hyV
  exact hy.2 (by rw [hU.interior_eq]; exact hyU)

theorem cechInter_cons_eq {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {p : ℕ}
    (τ : Fin (p + 1) → ι) :
    cechInter 𝔘 (Fin.cons ω τ) = cechInter 𝔘 τ ⊓ 𝔘 ω := by
  apply le_antisymm
  · refine le_inf ?_ ?_
    · have h := cechInter_le 𝔘 (Fin.cons ω τ) 0
      have e : (Fin.cons ω τ : Fin (p + 2) → ι) ∘ (0 : Fin (p + 2)).succAbove = τ := by
        funext i
        simp
      rw [e] at h
      exact h
    · exact iInf_le (fun k : Fin (p + 2) => 𝔘 ((Fin.cons ω τ : Fin (p + 2) → ι) k)) 0
  · refine le_iInf (fun k => ?_)
    refine Fin.cases ?_ (fun j => ?_) k
    · exact inf_le_right
    · exact inf_le_left.trans (iInf_le (fun i => 𝔘 (τ i)) j)

theorem restrict_comp_apply {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (s : P.obj (op C)) :
    (P.map (homOfLE h1).op).hom ((P.map (homOfLE h2).op).hom s) =
      (P.map (homOfLE (h1.trans h2)).op).hom s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem restrictPush_map_hom {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : Opens X) {A B : Opens X} (h : A ≤ B) (s : (restrictPush P U).obj (op B)) :
    ((restrictPush P U).map (homOfLE h).op).hom s =
      (P.map (homOfLE (inf_le_inf_right U h)).op).hom s := rfl

theorem cons_comp_zero_succAbove {ι : Type v} {n : ℕ} (ω : ι) (σ : Fin (n + 2) → ι) :
    (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
  funext i
  simp

theorem cons_comp_succ_succAbove {ι : Type v} {n : ℕ} (ω : ι) (σ : Fin (n + 2) → ι)
    (j : Fin (n + 2)) :
    (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (Fin.succ j).succAbove =
      Fin.cons ω (σ ∘ j.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem cech_transport {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (c : CechCochain P 𝔘 p) {x y : Fin (p + 1) → ι} (h : x = y)
    {A : Opens X} (h1 : A ≤ cechInter 𝔘 x) :
    (P.map (homOfLE h1).op).hom (c x) =
      (P.map (homOfLE (h1.trans (le_of_eq (congrArg (cechInter 𝔘) h)))).op).hom (c y) := by
  subst h
  rfl

theorem cech_homotopy_identity {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain P 𝔘 (n + 1)) (σ : Fin (n + 2) → ι)
    (hsum : ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) •
      (P.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) k)).op).hom
        (c (Fin.cons ω σ ∘ k.succAbove)) = 0) :
    (P.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) =
      ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        ((restrictPush P (𝔘 ω)).map (homOfLE (cechInter_le 𝔘 σ j)).op).hom
          ((P.map (homOfLE (cechInter_cons_eq 𝔘 ω (σ ∘ j.succAbove)).symm.le).op).hom
            (c (Fin.cons ω (σ ∘ j.succAbove)))) := by
  have hR := congrArg
    (fun t => (P.map (homOfLE (cechInter_cons_eq 𝔘 ω σ).symm.le).op).hom t) hsum
  simp only [map_sum, map_zero] at hR
  rw [Fin.sum_univ_succ] at hR
  have E0 : (P.map (homOfLE (cechInter_cons_eq 𝔘 ω σ).symm.le).op).hom
      (((-1 : ℤ) ^ ((0 : Fin (n + 3)) : ℕ)) •
        (P.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
          (c (Fin.cons ω σ ∘ (0 : Fin (n + 3)).succAbove))) =
      (P.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [map_zsmul, Fin.val_zero, pow_zero, one_smul,
      cech_transport P 𝔘 c (cons_comp_zero_succAbove ω σ) _, restrict_comp_apply]
  have Ej : ∀ j : Fin (n + 2),
      (P.map (homOfLE (cechInter_cons_eq 𝔘 ω σ).symm.le).op).hom
        (((-1 : ℤ) ^ ((Fin.succ j : Fin (n + 3)) : ℕ)) •
          (P.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j))).op).hom
            (c (Fin.cons ω σ ∘ (Fin.succ j).succAbove))) +
      ((-1 : ℤ) ^ (j : ℕ)) •
        (P.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom
          ((P.map (homOfLE (cechInter_cons_eq 𝔘 ω (σ ∘ j.succAbove)).symm.le).op).hom
            (c (Fin.cons ω (σ ∘ j.succAbove)))) = 0 := by
    intro j
    rw [map_zsmul, Fin.val_succ, pow_succ,
      cech_transport P 𝔘 c (cons_comp_succ_succAbove ω σ j) _, restrict_comp_apply,
      restrict_comp_apply, mul_neg_one, neg_smul, neg_add_cancel]
  rw [E0] at hR
  have key2 := Finset.sum_eq_zero (s := Finset.univ) (fun j _ => Ej j)
  rw [Finset.sum_add_distrib] at key2
  exact (eq_neg_of_add_eq_zero_left hR).trans (eq_neg_of_add_eq_zero_right key2).symm

theorem cechD_cechMap_comm {X : TopCat.{u}} {ι : Type v} {P Q : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : P ⟶ Q) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain P 𝔘 p) :
    cechD Q 𝔘 p (cechMap f 𝔘 p c) = cechMap f 𝔘 (p + 1) (cechD P 𝔘 p c) := by
  funext σ
  simp only [cechD, cechMap]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_zsmul]
  congr 1
  have := ConcreteCategory.congr_hom
    (f.naturality (homOfLE (cechInter_le 𝔘 σ k)).op) (c (σ ∘ k.succAbove))
  simpa using this.symm

theorem cechMap_zero' {X : TopCat.{u}} {ι : Type v} {P Q : TopCat.Presheaf AddCommGrpCat.{u} X}
    (f : P ⟶ Q) (𝔘 : ι → Opens X) (p : ℕ) : cechMap f 𝔘 p 0 = 0 := by
  funext σ
  exact map_zero _

theorem cechMap_unit_eq {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) (n : ℕ) (c : CechCochain P 𝔘 (n + 1))
    (hc : cechD P 𝔘 (n + 1) c = 0) :
    cechMap (unitRestrictPush P (𝔘 ω)) 𝔘 (n + 1) c =
      cechD (restrictPush P (𝔘 ω)) 𝔘 n
        (fun τ => (P.map (homOfLE (cechInter_cons_eq 𝔘 ω τ).symm.le).op).hom (c (Fin.cons ω τ))) := by
  funext σ
  exact cech_homotopy_identity P 𝔘 ω n c σ (congrFun hc (Fin.cons ω σ))

theorem top_cohomology_pushRestrict_eq_zero :
    ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ),
    (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) →
    (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X,
      (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) →
    ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) →
    ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X),
    (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) →
    ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hNW ι 𝔘 hcov κ F hLeray ω
  have hcoker : ∀ x ∉ frontier ((𝔘 ω : Opens X) : Set X),
      IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
        (cokernel (unitPushRestrict F (𝔘 ω))).1) := by
    intro x hx
    by_cases hxU : x ∈ 𝔘 ω
    · exact stalk_quotient_isZero (unitPushRestrict F (𝔘 ω)) (cokernel.π _)
        (cokernel.condition _) (cokernel_pi_locallySurj _) x
        (stalk_restrictPush_surj F.1 (𝔘 ω) x hxU)
    · have hxI : x ∈ interior (((𝔘 ω : Opens X) : Set X)ᶜ) := by
        rw [interior_compl]
        intro hcl
        exact hx (Set.mem_diff_of_mem hcl (fun h => hxU (by
          rw [(𝔘 ω).isOpen.interior_eq] at h
          exact h)))
      have hsub : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
          (pushRestrict F (𝔘 ω)).1) := stalk_restrictPush_subsingleton F (𝔘 ω) x hxI
      haveI := hsub
      exact stalk_quotient_isZero (unitPushRestrict F (𝔘 ω)) (cokernel.π _)
        (cokernel.condition _) (cokernel_pi_locallySurj _) x
        (fun g => ⟨0, Subsingleton.elim _ _⟩)
  have h1 : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hNW (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier
      (interior_frontier_of_isOpen _ (𝔘 ω).isOpen) _ hcoker
  have h2 : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 1 + 1)) :=
    hdim _
  have stepB : ∀ x : Sheaf.H F (n + 1),
      Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hLeray x
    have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
        (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
      rw [cechD_cechMap_comm, hc, cechMap_zero']
    rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
    have hb := cechMap_unit_eq F.1 𝔘 ω n c hc
    have key : ∀ (d : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
        (hd : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) d = 0)
        (b' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n),
        d = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b' →
        κ.map (pushRestrict F (𝔘 ω)) d hd = 0 := by
      rintro d hd b' rfl
      exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b' _
    exact key _ _ _ hb
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := ext_surj_aux _ _ _ (unitPushRestrict F (𝔘 ω)) (n + 1) h1 h2 y
    rw [← hx]
    exact stepB x
  exact ⟨fun a b => by rw [hzero a, hzero b]⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
