import Mathlib

/-! Framing experiment, wave 4 (no-framing framing), team run NT4: assembled final proof of the full goal from scratch (no pilot lemmas).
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

-- added by NT4w
/-- Cone cochain `b σ := c (ω, σ)` on `j_*(F|_U)` for `U = 𝔘 ω`: the restriction of `c (Fin.cons ω σ)` to `cechInter σ ⊓ 𝔘 ω`. -/
def coneB {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X)
    (ω : ι) {n : ℕ} (c : CechCochain F.1 𝔘 (n + 1)) : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n :=
  fun σ => (F.1.map (homOfLE (show cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω σ : Fin (n + 2) → ι) from by
      unfold cechInter
      refine le_iInf fun k => ?_
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [Fin.cons_zero]; exact inf_le_right
      · simp only [Fin.cons_succ]; exact inf_le_left.trans (iInf_le _ j))).op) (c (Fin.cons ω σ))

namespace N7
theorem ses_kernel_image : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), ∃ h0 : kernel.ι f ≫ Abelian.factorThruImage f = 0, (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) h0).ShortExact := by
  intro X A B f
  have hcomm : cokernel.π (kernel.ι f) ≫ Abelian.coimageImageComparison f = Abelian.factorThruImage f := by
    apply (cancel_mono (Abelian.image.ι f)).1
    calc (cokernel.π (kernel.ι f) ≫ Abelian.coimageImageComparison f) ≫ Abelian.image.ι f
        = Abelian.coimage.π f ≫ Abelian.coimageImageComparison f ≫ Abelian.image.ι f := by
          simp only [Category.assoc]
      _ = f := Abelian.coimage_image_factorisation f
      _ = Abelian.factorThruImage f ≫ Abelian.image.ι f := (Abelian.image.fac f).symm
  have h0 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    rw [← hcomm, ← Category.assoc, cokernel.condition, zero_comp]
  have hS0 : (ShortComplex.mk (kernel.ι f) (cokernel.π (kernel.ι f))
      (cokernel.condition (kernel.ι f))).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (kernel.ι f)) inferInstance inferInstance
  let e : ShortComplex.mk (kernel.ι f) (cokernel.π (kernel.ι f)) (cokernel.condition (kernel.ι f))
      ≅ ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) h0 :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso (Abelian.coimageImageComparison f))
      (by simp) (by simp [hcomm])
  exact ⟨h0, ShortComplex.shortExact_of_iso e hS0⟩
end N7
theorem ses_kernel_image : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B),
    ∃ h0 : kernel.ι f ≫ Abelian.factorThruImage f = 0,
      (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) h0).ShortExact
  := @N7.ses_kernel_image
namespace N8
theorem ses_image_cokernel : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B), ∃ h0 : Abelian.image.ι f ≫ cokernel.π f = 0, (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) h0).ShortExact := by
  intro X A B f
  exact ⟨kernel.condition (cokernel.π f), ShortComplex.ShortExact.mk (ShortComplex.exact_kernel (cokernel.π f))⟩
end N8
theorem ses_image_cokernel : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B),
    ∃ h0 : Abelian.image.ι f ≫ cokernel.π f = 0,
      (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) h0).ShortExact
  := @N8.ses_image_cokernel
namespace N1










/-- If the Ext of the sheaf cokernel in degree `k` and the Ext of the sheaf kernel in degree `k+1` vanish, then composing with a sheaf morphism `f : A ⟶ B` is onto in degree `k`. -/
theorem sheaf_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (k : ℕ), Subsingleton (Sheaf.H (cokernel f) k) → Subsingleton (Sheaf.H (kernel f) (k + 1)) → ∀ (y : Sheaf.H B k), ∃ x : Sheaf.H A k, Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero k) = y := by
  intro X _ A B f k hc hk y
  obtain ⟨h1, hS2⟩ := ses_image_cokernel f
  obtain ⟨h0, hS1⟩ := ses_kernel_image f
  have hy0 : y.comp (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero k) = 0 := Subsingleton.elim _ _
  obtain ⟨y', hy'⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS2 y hy0
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS1 y' (rfl : k + 1 = k + 1)
    (Subsingleton.elim _ _)
  refine ⟨x, ?_⟩
  have key : Abelian.Ext.mk₀ f = (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp
      (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero 0) := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  rw [← hy', key, ← Abelian.Ext.comp_assoc x _ _ (add_zero k) (add_zero 0) (by simp), hx]
end N1
theorem sheaf_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (f : A ⟶ B) (k : ℕ), Subsingleton (Sheaf.H (cokernel f) k) → Subsingleton (Sheaf.H (kernel f) (k + 1)) → ∀ (y : Sheaf.H B k), ∃ x : Sheaf.H A k, Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero k) = y
  := @N1.sheaf_ext_surj
namespace N2
theorem coker_stalk_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  set η := unitPushRestrict F U with hη
  set p := cokernel.π η with hp
  have hloc : Sheaf.IsLocallySurjective p :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} p).2 inferInstance
  have hsurj : ∀ y : X, Function.Surjective
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map p.hom)) :=
    fun y => (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks p.hom).1 hloc y
  have hcond : η ≫ p = 0 := cokernel.condition η
  have hpη : ∀ (V : (Opens X)ᵒᵖ) (h : F.1.obj V), (p.hom.app V) ((η.hom.app V) h) = 0 := by
    intro V h
    have h1 : η.hom.app V ≫ p.hom.app V = 0 := by
      have := congrArg (fun g : F ⟶ cokernel η => g.hom.app V) hcond
      simpa using this
    simpa using ConcreteCategory.congr_hom h1 h
  have hall : ∀ t : ToType (TopCat.Presheaf.stalk (cokernel η).1 x), t = 0 := by
    by_cases hxU : x ∈ U
    · intro t
      obtain ⟨g, rfl⟩ := hsurj x t
      obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 g
      have hxW : x ∈ V ⊓ U := ⟨m, hxU⟩
      have hWV : V ⊓ U ≤ V := inf_le_left
      have i : V ⊓ U ⟶ V := homOfLE hWV
      have e1 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p.hom
          (TopCat.Presheaf.germ (pushRestrict F U).1 V x m s)
          = TopCat.Presheaf.germ (cokernel η).1 V x m (p.hom.app (op V) s) := by
        have := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ V x m p.hom) s
        exact this
      have hnat : (cokernel η).1.map i.op (p.hom.app (op V) s)
          = p.hom.app (op (V ⊓ U)) ((pushRestrict F U).1.map i.op s) := by
        have := ConcreteCategory.congr_hom (p.hom.naturality i.op) s
        simpa only [ConcreteCategory.comp_apply] using this.symm
      have hGη : (pushRestrict F U).1.map i.op s = η.hom.app (op (V ⊓ U)) s := rfl
      rw [e1, ← TopCat.Presheaf.germ_res_apply (cokernel η).1 i x hxW (p.hom.app (op V) s),
        hnat, hGη, hpη (op (V ⊓ U)) s]
      simp only [map_zero]
    · have hncl : x ∉ closure (U : Set X) := fun hcl =>
        hx ⟨hcl, fun hint => hxU (by rwa [U.isOpen.interior_eq] at hint)⟩
      let N : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
      intro t
      obtain ⟨g, rfl⟩ := hsurj x t
      obtain ⟨V, m, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 g
      have hxW : x ∈ V ⊓ N := ⟨m, hncl⟩
      have hWU : (V ⊓ N) ⊓ U = ⊥ := by
        ext y
        constructor
        · rintro ⟨⟨_, hyN⟩, hyU⟩
          exact absurd (subset_closure hyU) hyN
        · intro h
          exact absurd h (by simp)
      have hWV : V ⊓ N ≤ V := inf_le_left
      have i : V ⊓ N ⟶ V := homOfLE hWV
      have hT : IsTerminal ((pushRestrict F U).1.obj (op (V ⊓ N))) :=
        TopCat.Sheaf.isTerminalOfEqEmpty F hWU
      have hsub := AddCommGrpCat.isZero_iff_subsingleton.1 hT.isZero
      have hz : (pushRestrict F U).1.map i.op s = 0 := Subsingleton.elim _ _
      have e1 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p.hom
          (TopCat.Presheaf.germ (pushRestrict F U).1 V x m s)
          = TopCat.Presheaf.germ (cokernel η).1 V x m (p.hom.app (op V) s) := by
        have := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ V x m p.hom) s
        exact this
      have hnat : (cokernel η).1.map i.op (p.hom.app (op V) s)
          = p.hom.app (op (V ⊓ N)) ((pushRestrict F U).1.map i.op s) := by
        have := ConcreteCategory.congr_hom (p.hom.naturality i.op) s
        simpa only [ConcreteCategory.comp_apply] using this.symm
      rw [e1, ← TopCat.Presheaf.germ_res_apply (cokernel η).1 i x hxW (p.hom.app (op V) s),
        hnat, hz]
      simp only [map_zero]
  exact AddCommGrpCat.isZero_iff_subsingleton.2 ⟨fun a b => (hall a).trans (hall b).symm⟩
end N2
theorem coker_stalk_isZero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N2.coker_stalk_isZero
namespace N3
theorem interior_frontier_open : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅ := by
  intro X U
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hVopen : IsOpen (interior (frontier (U : Set X))) := isOpen_interior
  have hcl : x ∈ closure (U : Set X) := frontier_subset_closure (interior_subset hx)
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hcl _ hVopen hx
  have h := interior_subset hyV
  rw [frontier, U.isOpen.interior_eq] at h
  exact h.2 hyU
end N3
theorem interior_frontier_open : ∀ {X : TopCat.{u}} (U : Opens X), interior (frontier (U : Set X)) = ∅
  := @N3.interior_frontier_open
namespace N5
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p), cechD F U (p + 1) (cechD F U p b) = 0 := by
  have pw1 : ∀ (p : ℕ) (k : Fin (p + 3)) (j : Fin (p + 2)), (j : ℕ) < (k : ℕ) → ∀ i : Fin (p + 1),
      k.succAbove (j.succAbove i) = (Fin.castLE (by omega) j).succAbove
        ((⟨(k : ℕ) - 1, by have := k.isLt; omega⟩ : Fin (p + 2)).succAbove i) := by
    intro p k j hjk i
    apply Fin.ext
    have := k.isLt
    have := j.isLt
    have := i.isLt
    unfold Fin.succAbove
    split_ifs <;> simp_all [Fin.lt_def] <;> omega
  have pw2 : ∀ (p : ℕ) (k : Fin (p + 3)) (j : Fin (p + 2)) (hjk : ¬ (j : ℕ) < (k : ℕ)) (i : Fin (p + 1)),
      k.succAbove (j.succAbove i) = j.succ.succAbove
        ((⟨(k : ℕ), by have := j.isLt; omega⟩ : Fin (p + 2)).succAbove i) := by
    intro p k j hjk i
    apply Fin.ext
    have := k.isLt
    have := j.isLt
    have := i.isLt
    unfold Fin.succAbove
    split_ifs <;> simp_all [Fin.lt_def] <;> omega
  intro X ι F U p b
  refine funext fun σ => ?_
  have restr : ∀ {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)),
      (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = (F.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    have e : (homOfLE (h1.trans h2)).op = (homOfLE h2).op ≫ (homOfLE h1).op := rfl
    rw [e, F.map_comp]; rfl
  have hval : ∀ (τ τ' : Fin (p + 1) → ι) (h : τ = τ') (h1 : cechInter U σ ≤ cechInter U τ)
      (h2 : cechInter U σ ≤ cechInter U τ'),
      (F.map (homOfLE h1).op).hom (b τ) = (F.map (homOfLE h2).op).hom (b τ') := by
    intro τ τ' h h1 h2
    subst h
    rfl
  simp only [cechD, map_sum, map_zsmul, Finset.smul_sum, restr, smul_smul]
  show _ = (0 : F.obj (op (cechInter U σ)))
  rw [← Fintype.sum_prod_type']
  let g : Fin (p + 1 + 1 + 1) × Fin (p + 1 + 1) → Fin (p + 1 + 1 + 1) × Fin (p + 1 + 1) := fun x =>
    if h : (x.2 : ℕ) < (x.1 : ℕ) then
      (Fin.castLE (by omega) x.2, (⟨(x.1 : ℕ) - 1, by have := x.1.isLt; omega⟩ : Fin (p + 1 + 1)))
    else (x.2.succ, (⟨(x.1 : ℕ), by have := x.1.isLt; have := x.2.isLt; omega⟩ : Fin (p + 1 + 1)))
  have hg1' : ∀ (K : Fin (p + 1 + 1 + 1)) (J : Fin (p + 1 + 1)), (J : ℕ) < (K : ℕ) →
      g (K, J) = (Fin.castLE (by omega) J, (⟨(K : ℕ) - 1, by have := K.isLt; omega⟩ : Fin (p + 1 + 1))) := by
    intro K J h
    simp only [g, dif_pos h]
  have hg2' : ∀ (K : Fin (p + 1 + 1 + 1)) (J : Fin (p + 1 + 1)) (h : ¬ (J : ℕ) < (K : ℕ)),
      g (K, J) = (J.succ, (⟨(K : ℕ), by have := J.isLt; omega⟩ : Fin (p + 1 + 1))) := by
    intro K J h
    simp only [g, dif_neg h]
  refine Finset.sum_involution (fun x _ => g x) ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ _
    dsimp only
    by_cases hjk : (j : ℕ) < (k : ℕ)
    · have hg : g (k, j) = (Fin.castLE (by omega) j,
          (⟨(k : ℕ) - 1, by have := k.isLt; omega⟩ : Fin (p + 1 + 1))) := by
        simp only [g, dif_pos hjk]
      have hfun : (σ ∘ k.succAbove) ∘ j.succAbove = (σ ∘ (Fin.castLE (by omega) j).succAbove) ∘
          (⟨(k : ℕ) - 1, by have := k.isLt; omega⟩ : Fin (p + 1 + 1)).succAbove := by
        funext i
        simp only [Function.comp_apply]
        congr 1
        exact pw1 p k j hjk i
      have hs : (-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (j : ℕ) =
          -((-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ ((k : ℕ) - 1)) := by
        obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 1 := ⟨(k : ℕ) - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel]
        ring
      have hV := hval _ _ hfun ((cechInter_le U σ k).trans (cechInter_le U _ j))
        ((cechInter_le U σ (Fin.castLE (by omega) j)).trans
          (cechInter_le U _ (⟨(k : ℕ) - 1, by have := k.isLt; omega⟩ : Fin (p + 1 + 1))))
      rw [hg]
      dsimp only [Fin.coe_castLE, Fin.val_mk]
      rw [hV, hs, neg_smul, neg_add_cancel]
    · have hg : g (k, j) = (j.succ, (⟨(k : ℕ), by have := j.isLt; omega⟩ : Fin (p + 1 + 1))) := by
        simp only [g, dif_neg hjk]
      have hfun : (σ ∘ k.succAbove) ∘ j.succAbove = (σ ∘ j.succ.succAbove) ∘
          (⟨(k : ℕ), by have := j.isLt; omega⟩ : Fin (p + 1 + 1)).succAbove := by
        funext i
        simp only [Function.comp_apply]
        congr 1
        exact pw2 p k j hjk i
      have hs : (-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (j : ℕ) =
          -((-1 : ℤ) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ (k : ℕ)) := by
        ring
      have hV := hval _ _ hfun ((cechInter_le U σ k).trans (cechInter_le U _ j))
        ((cechInter_le U σ j.succ).trans
          (cechInter_le U _ (⟨(k : ℕ), by have := j.isLt; omega⟩ : Fin (p + 1 + 1))))
      rw [hg]
      dsimp only [Fin.val_succ, Fin.val_mk]
      rw [hV, hs, neg_smul, neg_add_cancel]
  · rintro ⟨k, j⟩ _ _ heq
    by_cases hjk : (j : ℕ) < (k : ℕ)
    · simp only [g, dif_pos hjk, Prod.mk.injEq, Fin.ext_iff, Fin.coe_castLE, Fin.val_mk] at heq
      omega
    · simp only [g, dif_neg hjk, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_mk] at heq
      omega
  · intros
    exact Finset.mem_univ _
  · rintro ⟨k, j⟩ _
    clear restr hval
    by_cases hjk : (j : ℕ) < (k : ℕ)
    · rw [hg1' k j hjk, hg2' (Fin.castLE (by omega) j) (⟨(k : ℕ) - 1, by have := k.isLt; omega⟩ : Fin (p + 1 + 1))
        (by simp only [Fin.val_mk, Fin.coe_castLE]; omega)]
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_mk, Fin.coe_castLE]
      try simp only [and_true, true_and]
      omega
    · rw [hg2' k j hjk, hg1' (j.succ) (⟨(k : ℕ), by have := j.isLt; omega⟩ : Fin (p + 1 + 1))
        (by simp only [Fin.val_succ, Fin.val_mk]; omega)]
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_mk, Fin.coe_castLE]
      try simp only [and_true, true_and]
      omega
end N5
theorem cechD_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : ι → Opens X) (p : ℕ) (b : CechCochain F U p), cechD F U (p + 1) (cechD F U p b) = 0
  := @N5.cechD_cechD
namespace N6
theorem le_cons_aux {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (ω : ι) {n : ℕ} (τ : Fin (n + 1) → ι) :
    cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (n + 2) → ι) := by
  unfold cechInter
  refine le_iInf fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.cons_zero]; exact inf_le_right
  · simp only [Fin.cons_succ]; exact inf_le_left.trans (iInf_le _ j)

theorem res_res_aux {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : P.obj (op C)) :
    (P.map (homOfLE h1).op).hom ((P.map (homOfLE h2).op).hom x)
      = (P.map (homOfLE (h1.trans h2)).op).hom x := by
  show (P.map (homOfLE h2).op ≫ P.map (homOfLE h1).op).hom x = _
  rw [← P.map_comp]
  rfl

theorem canon_aux {X : TopCat.{u}} {ι : Type v} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) {p : ℕ} (c : CechCochain P 𝔘 p) (A : Opens X) (τ τ' : Fin (p + 1) → ι)
    (h : τ = τ') (hA : A ≤ cechInter 𝔘 τ) (hA' : A ≤ cechInter 𝔘 τ') :
    (P.map (homOfLE hA).op).hom (c τ) = (P.map (homOfLE hA').op).hom (c τ') := by
  subst h
  rfl

theorem cons_succAbove_aux {ι : Type v} (ω : ι) {n : ℕ} (σ : Fin (n + 2) → ι) (j : Fin (n + 2)) :
    (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (j.succ).succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.succ_succAbove_zero]
  · simp [Fin.succ_succAbove_succ]

theorem cons_succAbove_zero_aux {ι : Type v} (ω : ι) {n : ℕ} (σ : Fin (n + 2) → ι) :
    (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
  funext i
  simp [Fin.succAbove_zero]

theorem cocycle_aux {X : TopCat.{u}} {ι : Type v} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (𝔘 : ι → Opens X) (ω : ι) {n : ℕ}
    (c : CechCochain F 𝔘 (n + 1)) (hc : cechD F 𝔘 (n + 1) c = 0) (σ : Fin (n + 2) → ι) :
    (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ)
      = ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (F.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)).trans
            (le_cons_aux 𝔘 ω (σ ∘ j.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ j.succAbove))) := by
  have hcσ : cechD F 𝔘 (n + 1) c (Fin.cons ω σ) = 0 := congrFun hc (Fin.cons ω σ)
  have hexp : cechD F 𝔘 (n + 1) c (Fin.cons ω σ)
      = ((-1 : ℤ) ^ ((0 : Fin (n + 3)) : ℕ)) •
          (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
            (c (Fin.cons ω σ ∘ (0 : Fin (n + 3)).succAbove))
        + ∑ j : Fin (n + 2), ((-1 : ℤ) ^ ((j.succ : Fin (n + 3)) : ℕ)) •
          (F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) j.succ)).op).hom
            (c (Fin.cons ω σ ∘ (j.succ : Fin (n + 3)).succAbove)) := by
    unfold cechD
    exact Fin.sum_univ_succ _
  have h2 := congrArg (F.map (homOfLE (le_cons_aux 𝔘 ω σ)).op).hom hcσ
  have hterm0 : (F.map (homOfLE (le_cons_aux 𝔘 ω σ)).op).hom
      ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) 0)).op).hom
        (c (Fin.cons ω σ ∘ (0 : Fin (n + 3)).succAbove)))
      = (F.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [res_res_aux]
    exact canon_aux F 𝔘 c _ _ _ (cons_succAbove_zero_aux ω σ) _ _
  have htermj : ∀ j : Fin (n + 2),
      (F.map (homOfLE (le_cons_aux 𝔘 ω σ)).op).hom
        ((F.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ) j.succ)).op).hom
          (c (Fin.cons ω σ ∘ (j.succ : Fin (n + 3)).succAbove)))
      = (F.map (homOfLE ((inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)).trans
            (le_cons_aux 𝔘 ω (σ ∘ j.succAbove)))).op).hom (c (Fin.cons ω (σ ∘ j.succAbove))) := by
    intro j
    rw [res_res_aux]
    exact canon_aux F 𝔘 c _ _ _ (cons_succAbove_aux ω σ j) _ _
  rw [hexp] at h2
  simp only [map_add, map_sum, map_zsmul, map_zero, hterm0, htermj] at h2
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib] at h2
  exact add_neg_eq_zero.mp h2

theorem cechMap_eq_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) {n : ℕ} (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (coneB F 𝔘 ω c) := by
  intro X ι F 𝔘 ω n c hc
  funext σ
  refine Eq.trans (cocycle_aux F.1 𝔘 ω c hc σ) (Finset.sum_congr rfl fun k _ => ?_)
  exact congrArg (fun x => ((-1 : ℤ) ^ (k : ℕ)) • x)
    (res_res_aux F.1 (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ k))
      (le_cons_aux 𝔘 ω (σ ∘ k.succAbove)) (c (Fin.cons ω (σ ∘ k.succAbove)))).symm
end N6
theorem cechMap_eq_cechD : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) {n : ℕ} (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n (coneB F 𝔘 ω c)
  := @N6.cechMap_eq_cechD
namespace N4






theorem unit_comp_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hF : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
  intro X _ ι 𝔘 n κ F hF ω x
  have key : ∀ (G : TopCat.Sheaf AddCommGrpCat.{u} X) (c' : CechCochain G.1 𝔘 (n + 1))
      (hc'' : cechD G.1 𝔘 (n + 1) c' = 0) (b : CechCochain G.1 𝔘 n),
      c' = cechD G.1 𝔘 n b → κ.map G c' hc'' = 0 := by
    rintro G c' hc'' b rfl
    exact κ.map_coboundary G b hc''
  obtain ⟨c, hc, rfl⟩ := hF x
  have hD := cechMap_eq_cechD F 𝔘 ω c hc
  have hc' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)
      (cechMap (unitPushRestrict F (𝔘 ω)).hom 𝔘 (n + 1) c) = 0 := by
    rw [hD]; exact cechD_cechD _ _ _ _
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hc']
  exact key _ _ hc' (coneB F 𝔘 ω c) hD
end N4
theorem unit_comp_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (hF : ∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) (ω : ι) (x : Sheaf.H F (n + 1)), Abelian.Ext.comp x (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0
  := @N4.unit_comp_eq_zero
namespace N0












theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n hdim hZ ι 𝔘 hcov κ F hF ω
  have hC : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hZ (frontier (𝔘 ω : Set X)) isClosed_frontier (interior_frontier_open (𝔘 ω))
      (cokernel (unitPushRestrict F (𝔘 ω)))
      (fun x hx => coker_stalk_isZero F (𝔘 ω) x hx)
  have hK : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 1 + 1)) :=
    hdim _
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := sheaf_ext_surj F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) (n + 1) hC hK a
  obtain ⟨x', rfl⟩ := sheaf_ext_surj F (pushRestrict F (𝔘 ω)) (unitPushRestrict F (𝔘 ω)) (n + 1) hC hK b
  rw [unit_comp_eq_zero 𝔘 n κ F hF ω x, unit_comp_eq_zero 𝔘 n κ F hF ω x']
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
