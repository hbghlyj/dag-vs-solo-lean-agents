import Mathlib

/-! Effort round (medium effort, true-record framing), solo run MS4: assembled final proof of the full goal from scratch (no pilot lemmas).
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

namespace MS4b

section StepA

variable {C : Type*} [Category C] [Abelian C] [HasExt C]

theorem exact_kernel_factorThruImage {A B : C} (f : A ⟶ B)
    (hz : kernel.ι f ≫ Abelian.factorThruImage f = 0) :
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz).Exact := by
  have hsf : ∀ s : Fork (Abelian.factorThruImage f) 0, s.ι ≫ f = 0 := by
    intro s
    have h : s.ι ≫ Abelian.factorThruImage f = 0 := by simpa using s.condition
    calc s.ι ≫ f = s.ι ≫ Abelian.factorThruImage f ≫ Abelian.image.ι f := by
          rw [Abelian.image.fac]
      _ = 0 := by rw [← Category.assoc, h, zero_comp]
  apply ShortComplex.exact_of_f_is_kernel
  refine Fork.IsLimit.mk _ (fun s => kernel.lift f s.ι (hsf s)) (fun s => ?_) (fun s m hm => ?_)
  · simp
  · have hm' : m ≫ kernel.ι f = s.ι := hm
    rw [← cancel_mono (kernel.ι f), hm', kernel.lift_ι]

theorem surj_mk₀ {Z A B : C} (f : A ⟶ B) (m : ℕ)
    (h1 : Subsingleton (Abelian.Ext Z (cokernel f) m))
    (h2 : Subsingleton (Abelian.Ext Z (kernel f) (m + 1)))
    (y : Abelian.Ext Z B m) :
    ∃ x : Abelian.Ext Z A m, x.comp (Abelian.Ext.mk₀ f) (add_zero m) = y := by
  have hfac : Abelian.factorThruImage f ≫ Abelian.image.ι f = f := Abelian.image.fac f
  have hz2 : Abelian.image.ι f ≫ cokernel.π f = 0 := kernel.condition (cokernel.π f)
  have hz1 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    apply (cancel_mono (Abelian.image.ι f)).1
    rw [Category.assoc, hfac, kernel.condition, zero_comp]
  have hS2 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) hz2).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  have hS1 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) hz1).ShortExact :=
    ShortComplex.ShortExact.mk' (exact_kernel_factorThruImage f hz1) inferInstance inferInstance
  have hy : y.comp (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero m) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨x1, hx1⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS2 y hy
  have hx1' : x1.comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero m) = y := hx1
  have hz : x1.comp (ShortComplex.ShortExact.extClass hS1) rfl = 0 := Subsingleton.elim _ _
  obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS1 x1 rfl hz
  have hx2' : x2.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero m) = x1 := hx2
  refine ⟨x2, ?_⟩
  rw [← hx1', ← hx2', Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀, hfac]
  all_goals rfl

end StepA

section Topo

theorem interior_frontier_of_isOpen {Y : Type*} [TopologicalSpace Y] {U : Set Y} (hU : IsOpen U) :
    interior (frontier U) = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hV : IsOpen (interior (frontier U)) := isOpen_interior
  have hsub : interior (frontier U) ⊆ closure U := interior_subset.trans frontier_subset_closure
  obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.1 (hsub hy) _ hV hy
  have h0 : U ∩ frontier U = ∅ := hU.inter_frontier_eq
  have hz : z ∈ U ∩ frontier U := ⟨hzU, interior_subset hzV⟩
  rw [h0] at hz
  simp at hz

variable {X : TopCat.{u}}

theorem stalk_surj_of_epi {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : F ⟶ G) [Epi φ] (x : X) :
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map φ.hom)) := by
  have h := (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} φ).2 inferInstance
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks φ.hom).1 h x

theorem stalk_unit_surj (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X) (hx : x ∈ U) :
    Function.Surjective (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)) := by
  intro t
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x (show x ∈ V ⊓ U from And.intro hxV hx)) s, ?_⟩
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x (show x ∈ V ⊓ U from And.intro hxV hx)
      (unitPushRestrict F U).hom s).trans
    (TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x
      (show x ∈ V ⊓ U from And.intro hxV hx) s)

theorem sub_bot (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    Subsingleton (F.1.obj (op (⊥ : Opens X))) := by
  have hbot : (⊥ : Sieve (⊥ : Opens X)) ∈ (Opens.grothendieckTopology X) (⊥ : Opens X) := by
    intro x hx
    exact absurd hx (by simp)
  exact AddCommGrpCat.subsingleton_of_isZero ((CategoryTheory.Sheaf.isTerminalOfBotCover F ⊥ hbot).isZero)

theorem stalk_push_subsingleton (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hx : x ∉ closure (U : Set X)) :
    Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x) := by
  have hkey : ∀ t : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x, t = 0 := by
    intro t
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
    let O : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    let W : Opens X := O ⊓ V
    have hxW : x ∈ W := show x ∈ O ⊓ V from And.intro hx hxV
    have hWU : W ⊓ U = ⊥ := by
      refine eq_bot_iff.2 ?_
      intro y hy
      exact absurd (subset_closure hy.2) hy.1.1
    have hsub : Subsingleton ((pushRestrict F U).1.obj (op W)) := by
      show Subsingleton (F.1.obj (op (W ⊓ U)))
      rw [hWU]
      exact sub_bot F
    have hres := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_right : W ≤ V)) x hxW s
    rw [← hres]
    rw [Subsingleton.elim (ConcreteCategory.hom ((pushRestrict F U).1.map (homOfLE (inf_le_right : W ≤ V)).op) s) 0, map_zero]
  exact ⟨fun a b => by rw [hkey a, hkey b]⟩

theorem cokernel_stalk_isZero (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X)
    (hx : x ∉ frontier (U : Set X)) :
    IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel (unitPushRestrict F U)).1 x) := by
  have hzero : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
    congrArg (fun φ => φ.hom) (cokernel.condition (unitPushRestrict F U))
  have h0 : ∀ (W : Opens X) (t : F.1.obj (op W)),
      ConcreteCategory.hom ((cokernel.π (unitPushRestrict F U)).hom.app (op W))
        (ConcreteCategory.hom ((unitPushRestrict F U).hom.app (op W)) t) = 0 := by
    intro W t
    have := congrArg (fun φ : F.1 ⟶ (cokernel (unitPushRestrict F U)).1 =>
      ConcreteCategory.hom (φ.app (op W)) t) hzero
    simpa using this
  have hkey : ∀ q : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel (unitPushRestrict F U)).1 x, q = 0 := by
    intro q
    obtain ⟨g, rfl⟩ := stalk_surj_of_epi (cokernel.π (unitPushRestrict F U)) x q
    by_cases hxU : x ∈ U
    · obtain ⟨f, rfl⟩ := stalk_unit_surj F U x hxU g
      obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.1 f
      simp only [TopCat.Presheaf.stalkFunctor_map_germ_apply]
      rw [h0 V s, map_zero]
    · have hxc : x ∉ closure (U : Set X) := fun h =>
        hx (show x ∈ closure (U : Set X) \ interior (U : Set X) from
          And.intro h (by rw [U.isOpen.interior_eq]; exact hxU))
      haveI : Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj (pushRestrict F U).1) :=
        stalk_push_subsingleton F U x hxc
      rw [Subsingleton.elim g 0]
      exact map_zero _
  haveI : Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (cokernel (unitPushRestrict F U)).1 x) :=
    ⟨fun a b => by rw [hkey a, hkey b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

end Topo

section Cech

variable {X : TopCat.{u}} {ι : Type v}

theorem cechMap_zero {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) :
    cechMap f 𝔘 p (0 : CechCochain F 𝔘 p) = 0 := by
  funext σ
  simp only [cechMap]
  exact map_zero _

theorem cechD_cechMap {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X)
    (p : ℕ) (c : CechCochain F 𝔘 (p + 1)) :
    cechD G 𝔘 (p + 1) (cechMap f 𝔘 (p + 1) c) = cechMap f 𝔘 (p + 2) (cechD F 𝔘 (p + 1) c) := by
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 1
  have := ConcreteCategory.congr_hom (f.naturality (homOfLE (cechInter_le 𝔘 σ k)).op)
    (c (σ ∘ k.succAbove))
  simpa using this.symm

theorem le_cons_ms (𝔘 : ι → Opens X) {p : ℕ} (ω : ι) (τ : Fin (p + 1) → ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (p + 2) → ι) := by
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.cons_zero]
    exact inf_le_right
  · simp only [Fin.cons_succ]
    exact inf_le_left.trans (iInf_le (fun i => 𝔘 (τ i)) j)

theorem cons_comp_succ_ms {m : ℕ} (ω : ι) (σ : Fin (m + 1) → ι) (j : Fin (m + 1)) :
    (Fin.cons ω σ : Fin (m + 2) → ι) ∘ j.succ.succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]

/-- The contracting homotopy `b τ = c(ω, τ)|_{U_τ ∩ U}`. -/
def homot (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X)
    (ω : ι) (n : ℕ) (c : CechCochain F 𝔘 (n + 1)) : CechCochain (restrictPush F (𝔘 ω)) 𝔘 n :=
  fun τ => (F.map (homOfLE (le_cons_ms 𝔘 ω τ)).op).hom (c (Fin.cons ω τ))

theorem res_comp (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X} (hAB : A ≤ B)
    (hBC : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x) =
      (F.map (homOfLE (hAB.trans hBC)).op).hom x := by
  have h : (homOfLE hBC).op ≫ (homOfLE hAB).op = (homOfLE (hAB.trans hBC)).op := rfl
  rw [← h, Functor.map_comp]
  rfl

theorem transport_res (F : TopCat.Presheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) {m : ℕ}
    (c : CechCochain F 𝔘 (m + 1)) {T T' : Fin (m + 2) → ι} (h : T = T') {V : Opens X}
    (hV : V ≤ cechInter 𝔘 T) (hV' : V ≤ cechInter 𝔘 T') :
    (F.map (homOfLE hV).op).hom (c T) = (F.map (homOfLE hV').op).hom (c T') := by
  subst h
  rfl

theorem term_key (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (n : ℕ)
    (c : CechCochain F.1 𝔘 (n + 1)) (σ : Fin (n + 2) → ι) (j : Fin (n + 2)) :
    (F.1.map (homOfLE (le_cons_ms 𝔘 ω σ)).op).hom
        ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j.succ)).op).hom
          (c (Fin.cons ω σ ∘ j.succ.succAbove))) =
      ((pushRestrict F (𝔘 ω)).1.map (homOfLE (cechInter_le 𝔘 σ j)).op).hom
        (homot F.1 𝔘 ω n c (σ ∘ j.succAbove)) := by
  have hT := cons_comp_succ_ms ω σ j
  have hVT : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ ∘ j.succ.succAbove : Fin (n + 2) → ι) :=
    (le_cons_ms 𝔘 ω σ).trans (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j.succ)
  have hV : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ j.succAbove) : Fin (n + 2) → ι) :=
    (inf_le_inf_right _ (cechInter_le 𝔘 σ j)).trans (le_cons_ms 𝔘 ω (σ ∘ j.succAbove))
  rw [res_comp F.1 (le_cons_ms 𝔘 ω σ) (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j.succ)]
  refine (transport_res F.1 𝔘 c hT hVT hV).trans ?_
  show _ = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom
    ((F.1.map (homOfLE (le_cons_ms 𝔘 ω (σ ∘ j.succAbove))).op).hom (c (Fin.cons ω (σ ∘ j.succAbove))))
  rw [res_comp F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)) (le_cons_ms 𝔘 ω (σ ∘ j.succAbove))]

theorem sign_neg_succ {A : Type*} [AddCommGroup A] (j : ℕ) (y : A) :
    ((-1 : ℤ) ^ (j + 1)) • y = -(((-1 : ℤ) ^ j) • y) := by
  rw [pow_succ, mul_neg_one, neg_smul]

theorem cech_identity (𝔘 : ι → Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (ω : ι) (n : ℕ) (c : CechCochain F.1 𝔘 (n + 1))
    (hc : cechD F.1 𝔘 (n + 1) c = 0) :
    cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c =
      cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (homot F.1 𝔘 ω n c) := by
  funext σ
  have hcoc : ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) k)).op).hom
        (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ k.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω σ)
  rw [Fin.sum_univ_succ] at hcoc
  have hR := congrArg (F.1.map (homOfLE (le_cons_ms 𝔘 ω σ)).op).hom hcoc
  rw [map_add, map_zero, map_sum] at hR
  simp only [map_neg, map_zsmul, term_key, Fin.val_succ, Fin.val_zero, pow_zero, one_smul,
    sign_neg_succ, Finset.sum_neg_distrib] at hR
  have hT0 : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext i
    simp [Fin.succAbove_zero]
  have hL : (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ)
      = (F.1.map (homOfLE (le_cons_ms 𝔘 ω σ)).op).hom
          ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom
            (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove))) := by
    rw [res_comp F.1 (le_cons_ms 𝔘 ω σ) (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)]
    exact (transport_res F.1 𝔘 c hT0 _ _).symm
  refine Eq.trans hL ?_
  simp only [cechD]
  exact add_neg_eq_zero.mp hR

theorem step_B [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (𝔘 : ι → Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (ω : ι) (n : ℕ) (κ : CechComparison 𝔘 n) (c : CechCochain F.1 𝔘 (n + 1))
    (hc : cechD F.1 𝔘 (n + 1) c = 0) :
    Abelian.Ext.comp (κ.map F c hc) (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [cechD_cechMap, hc, cechMap_zero]
  have hcob := cech_identity 𝔘 F ω n c hc
  have gen : ∀ (X' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (hX : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) X' = 0),
      X' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (homot F.1 𝔘 ω n c) →
      κ.map (pushRestrict F (𝔘 ω)) X' hX = 0 := by
    rintro X' hX rfl
    exact κ.map_coboundary _ _ hX
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
  exact gen _ hc' hcob

end Cech

end MS4b

theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hnd ι 𝔘 hcov κ F hL ω
  have h1 : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hnd (frontier ((𝔘 ω : Opens X) : Set X)) isClosed_frontier
      (MS4b.interior_frontier_of_isOpen (𝔘 ω).isOpen) _
      (fun x hx => MS4b.cokernel_stalk_isZero F (𝔘 ω) x hx)
  have h2 : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 2)) := hdim _
  have hsurj : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1),
      ∃ x : Sheaf.H F (n + 1),
        x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = y :=
    fun y => MS4b.surj_mk₀ (unitPushRestrict F (𝔘 ω)) (n + 1) h1 h2 y
  have hz : ∀ x : Sheaf.H F (n + 1),
      x.comp (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero (n + 1)) = 0 := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hL x
    exact MS4b.step_B 𝔘 F ω n κ c hc
  have hzero : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    rw [← hx]
    exact hz x
  exact ⟨fun a b => by rw [hzero a, hzero b]⟩
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
