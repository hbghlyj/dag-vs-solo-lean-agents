import Mathlib

/-! Framing experiment, wave 2, team run ET2: assembled final proof of the full goal from scratch (no pilot lemmas).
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
theorem absSurj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (Z : TopCat.Sheaf AddCommGrpCat.{u} X) {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (n : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) (n + 1)) → Subsingleton (Abelian.Ext Z (kernel f) (n + 2)) → ∀ x : Abelian.Ext Z B (n + 1), ∃ y : Abelian.Ext Z A (n + 1), y.comp (Abelian.Ext.mk₀ f) (add_zero _) = x := by
  intro X _ Z A B f n hcok hker x
  -- image sequence 0 -> image f -> B -> coker f -> 0 (image f is kernel of cokernel.π f)
  have w1 : Abelian.image.ι f ≫ cokernel.π f = 0 := kernel.condition (cokernel.π f)
  have hS1 : (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) w1).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (cokernel.π f)) inferInstance inferInstance
  have h0 : x.comp (Abelian.Ext.mk₀ (cokernel.π f)) (add_zero (n + 1)) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨a, ha⟩ := Abelian.Ext.covariant_sequence_exact₂ Z hS1 x h0
  -- kernel-image sequence 0 -> ker f -> A -> image f -> 0
  have w2 : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
    apply (cancel_mono (Abelian.image.ι f)).1
    rw [zero_comp, Category.assoc, Abelian.image.fac, kernel.condition]
  have hgf : ∀ {W' : TopCat.Sheaf AddCommGrpCat.{u} X} (g' : W' ⟶ A), g' ≫ Abelian.factorThruImage f = 0 → g' ≫ f = 0 := by
    intro W' g' h
    rw [← Abelian.image.fac f, ← Category.assoc, h, zero_comp]
  have hk : CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.KernelFork.ofι (kernel.ι f) w2) :=
    CategoryTheory.Limits.KernelFork.IsLimit.ofι (kernel.ι f) w2
      (fun g' eq' => kernel.lift f g' (hgf g' eq'))
      (fun g' eq' => kernel.lift_ι f g' (hgf g' eq'))
      (fun g' eq' m hm => by
        apply (cancel_mono (kernel.ι f)).1
        rw [kernel.lift_ι]
        exact hm)
  have hex2 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) w2).Exact :=
    ShortComplex.exact_of_f_is_kernel _ hk
  have hS2 : (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) w2).ShortExact :=
    ShortComplex.ShortExact.mk' hex2 inferInstance inferInstance
  have h3 : a.comp hS2.extClass rfl = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ Z hS2 a rfl h3
  refine ⟨y, ?_⟩
  have hf : Abelian.Ext.mk₀ f
      = (Abelian.Ext.mk₀ (Abelian.factorThruImage f)).comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) rfl := by
    rw [Abelian.Ext.mk₀_comp_mk₀, Abelian.image.fac]
  have hy' : y.comp (Abelian.Ext.mk₀ (Abelian.factorThruImage f)) (add_zero _) = a := hy
  have ha' : a.comp (Abelian.Ext.mk₀ (Abelian.image.ι f)) (add_zero _) = x := ha
  rw [hf, ← Abelian.Ext.comp_assoc y (Abelian.Ext.mk₀ (Abelian.factorThruImage f))
    (Abelian.Ext.mk₀ (Abelian.image.ι f)) rfl rfl rfl, hy', ha']
end N1
theorem absSurj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (Z : TopCat.Sheaf AddCommGrpCat.{u} X) {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (n : ℕ), Subsingleton (Abelian.Ext Z (cokernel f) (n + 1)) → Subsingleton (Abelian.Ext Z (kernel f) (n + 2)) → ∀ x : Abelian.Ext Z B (n + 1), ∃ y : Abelian.Ext Z A (n + 1), y.comp (Abelian.Ext.mk₀ f) (add_zero _) = x
  := @N1.absSurj
namespace N2
theorem frontier_facts : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (frontier (U : Set X)) ∧ interior (frontier (U : Set X)) = ∅ := by
  intro X U
  refine ⟨isClosed_frontier, ?_⟩
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hV : IsOpen (interior (frontier (U : Set X))) := isOpen_interior
  have hfr : frontier (U : Set X) = closure (U : Set X) \ (U : Set X) := U.isOpen.frontier_eq
  have hxf : x ∈ frontier (U : Set X) := interior_subset hx
  rw [hfr] at hxf
  obtain ⟨hxc, _⟩ := hxf
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hxc _ hV hx
  have hyf : y ∈ frontier (U : Set X) := interior_subset hyV
  rw [hfr] at hyf
  exact hyf.2 hyU
end N2
theorem frontier_facts : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (frontier (U : Set X)) ∧ interior (frontier (U : Set X)) = ∅
  := @N2.frontier_facts
namespace N5
theorem stalk_cokernel_presheaf : ∀ {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X), Nonempty (TopCat.Presheaf.stalk (cokernel f) x ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f)) := by
  intro X F G f x
  exact ⟨CategoryTheory.Limits.PreservesCokernel.iso (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) f⟩
end N5
theorem stalk_cokernel_presheaf : ∀ {X : TopCat.{u}} {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (x : X),
  Nonempty (TopCat.Presheaf.stalk (cokernel f) x ≅ cokernel ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f))
  := @N5.stalk_cokernel_presheaf
namespace N6
theorem stalk_sheaf_cokernel {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X) :
    Nonempty (TopCat.Presheaf.stalk (cokernel f).1 x ≅ TopCat.Presheaf.stalk (cokernel f.1) x) := by
  classical
  let J := Opens.grothendieckTopology X
  let D := parallelPair f 0 ⋙ sheafToPresheaf J AddCommGrpCat.{u}
  have hS := CategoryTheory.Sheaf.isColimitSheafifyCocone (colimit.cocone D) (colimit.isColimit D)
  have e := IsColimit.coconePointUniqueUpToIso hS (colimit.isColimit (parallelPair f 0))
  have hpp : D ≅ parallelPair f.1 0 := by
    refine NatIso.ofComponents (fun j => ?_) ?_
    · cases j
      · exact Iso.refl _
      · exact Iso.refl _
    · rintro (_|_) (_|_) (_|_|_) <;> first | rfl | simp
  have hQ : colimit D ≅ colimit (parallelPair f.1 0) := HasColimit.isoOfNatIso hpp
  have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (toSheafify J (colimit D))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} (colimit D)
  let s1 := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
    ((sheafToPresheaf J AddCommGrpCat.{u}).mapIso e.symm)
  let s2 := (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (toSheafify J (colimit D)))).symm
  let s3 := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso hQ
  exact ⟨s1 ≪≫ s2 ≪≫ s3⟩
end N6
theorem stalk_sheaf_cokernel : ∀ {X : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} X} (f : A ⟶ B) (x : X),
  Nonempty (TopCat.Presheaf.stalk (cokernel f).1 x ≅ TopCat.Presheaf.stalk (cokernel f.1) x)
  := @N6.stalk_sheaf_cokernel
namespace N9
theorem stalkCoker_cokernel_stalk_isZero : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (η : F ⟶ G) (x : X),
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.1) →
    IsZero (TopCat.Presheaf.stalk (cokernel η).1 x) := by
  intro X F G η x h
  obtain ⟨e1⟩ := stalk_sheaf_cokernel η x
  obtain ⟨e2⟩ := stalk_cokernel_presheaf η.1 x
  exact IsZero.of_iso (isZero_cokernel_of_epi _) (e1 ≪≫ e2)
end N9
theorem stalkCoker_cokernel_stalk_isZero : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (η : F ⟶ G) (x : X),
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η.1) →
    IsZero (TopCat.Presheaf.stalk (cokernel η).1 x)
  := @N9.stalkCoker_cokernel_stalk_isZero
namespace N7
theorem epi_stalk_unit : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1) := by
  intro X F U x hxU
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 t
  have hxVU : x ∈ V ⊓ U := ⟨hxV, hxU⟩
  let s' : F.1.obj (Opposite.op (V ⊓ U)) := s
  refine ⟨TopCat.Presheaf.germ F.1 (V ⊓ U) x hxVU s', ?_⟩
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  erw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hxVU s]
  rfl
end N7
theorem epi_stalk_unit : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ (U : Set X) →
  Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1)
  := @N7.epi_stalk_unit
namespace N8
theorem push_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x) := by
  intro X F U x hx
  have hopen : IsOpen ((closure (U : Set X))ᶜ) := isClosed_closure.isOpen_compl
  let C : Opens X := ⟨(closure (U : Set X))ᶜ, hopen⟩
  have key : ∀ (V : Opens X) (hxV : x ∈ V) (s : (pushRestrict F U).1.obj (Opposite.op V)),
      TopCat.Presheaf.germ (pushRestrict F U).1 V x hxV s = 0 := by
    intro V hxV s
    have hxW : x ∈ V ⊓ C := ⟨hxV, hx⟩
    have hWV : V ⊓ C ≤ V := inf_le_left
    have hres := TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE hWV) x hxW s
    have hbot : (V ⊓ C) ⊓ U = ⊥ := by
      apply SetLike.ext
      intro y
      constructor
      · rintro ⟨⟨_, hyc⟩, hyU⟩
        exact absurd (subset_closure hyU) hyc
      · intro h
        simp at h
    have hT : IsZero ((pushRestrict F U).1.obj (Opposite.op (V ⊓ C))) :=
      IsTerminal.isZero (TopCat.Sheaf.isTerminalOfEqEmpty F hbot)
    have hsub := AddCommGrpCat.subsingleton_of_isZero hT
    have h0 : (pushRestrict F U).1.map (homOfLE hWV).op s = 0 := Subsingleton.elim _ _
    rw [← hres, h0]
    exact map_zero _
  have hsing : Subsingleton ((TopCat.Presheaf.stalk (pushRestrict F U).1 x : AddCommGrpCat.{u})) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 a
    obtain ⟨V', hxV', s', rfl⟩ := TopCat.Presheaf.germ_exist (pushRestrict F U).1 b
    rw [key V hxV s, key V' hxV' s']
  exact AddCommGrpCat.isZero_of_subsingleton _
end N8
theorem push_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) →
  IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N8.push_stalk_zero
namespace N10
theorem stalkCoker_unit_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1) := by
  intro X F U x hx
  by_cases hxU : x ∈ interior (U : Set X)
  · exact epi_stalk_unit F U x (interior_subset hxU)
  · have hxc : x ∉ closure (U : Set X) := fun hc => hx ⟨hc, hxU⟩
    have hz := push_stalk_zero F U x hxc
    exact ⟨fun a b _ => hz.eq_of_src a b⟩
end N10
theorem stalkCoker_unit_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X)
    (x : X), x ∉ frontier (U : Set X) →
    Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).1)
  := @N10.stalkCoker_unit_stalk_epi
namespace N3











theorem stalkCoker : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X),
    x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  exact stalkCoker_cokernel_stalk_isZero (unitPushRestrict F U) x (stalkCoker_unit_stalk_epi F U x hx)
end N3
theorem stalkCoker : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ frontier (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N3.stalkCoker
namespace N11
theorem cech_unit_comm : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c) = cechMap (unitPushRestrict F (𝔘 ω)).1 𝔘 (n + 2) (cechD F.1 𝔘 (n + 1) c) := by
  intro X ι 𝔘 n F ω c
  funext σ
  simp only [cechD, cechMap, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (ConcreteCategory.congr_hom ((unitPushRestrict F (𝔘 ω)).1.naturality (homOfLE (cechInter_le 𝔘 σ k)).op) (c (σ ∘ k.succAbove))).symm
end N11
theorem cech_unit_comm : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c) = cechMap (unitPushRestrict F (𝔘 ω)).1 𝔘 (n + 2) (cechD F.1 𝔘 (n + 1) c)
  := @N11.cech_unit_comm
namespace N12
theorem cech_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c := by
  intro X ι 𝔘 n F ω c hc
  have hcons : ∀ {m : ℕ} (τ : Fin (m + 1) → ι),
      cechInter 𝔘 (Fin.cons ω τ : Fin (m + 2) → ι) = 𝔘 ω ⊓ cechInter 𝔘 τ := by
    intro m τ
    unfold cechInter
    apply le_antisymm
    · exact le_inf (iInf_le (fun k => 𝔘 ((Fin.cons ω τ : Fin (m + 2) → ι) k)) 0)
        (le_iInf fun j => by simpa using iInf_le (fun k => 𝔘 ((Fin.cons ω τ : Fin (m + 2) → ι) k)) j.succ)
    · exact le_iInf fun k => Fin.cases inf_le_left (fun j => inf_le_right.trans (iInf_le (fun i => 𝔘 (τ i)) j)) k
  have h : ∀ {m : ℕ} (τ : Fin (m + 1) → ι),
      cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ : Fin (m + 2) → ι) :=
    fun τ => by rw [hcons, inf_comm]
  have fcomp : ∀ {V W Z : Opens X} (p : V ≤ W) (q : W ≤ Z) (x : F.1.obj (Opposite.op Z)),
      (F.1.map (homOfLE p).op).hom ((F.1.map (homOfLE q).op).hom x)
        = (F.1.map (homOfLE (p.trans q)).op).hom x := by
    intro V W Z p q x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have TL : ∀ (τ₁ τ₂ : Fin (n + 2) → ι), τ₁ = τ₂ → ∀ (Y : Opens X) (p : Y ≤ cechInter 𝔘 τ₁)
      (p' : Y ≤ cechInter 𝔘 τ₂), (F.1.map (homOfLE p).op).hom (c τ₁) = (F.1.map (homOfLE p').op).hom (c τ₂) := by
    intro τ₁ τ₂ e Y p p'
    subst e
    rfl
  have hsucc : ∀ (σ : Fin (n + 2) → ι) (j : Fin (n + 2)),
      (Fin.cons ω σ : Fin (n + 3) → ι) ∘ j.succ.succAbove = Fin.cons ω (σ ∘ j.succAbove) := by
    intro σ j
    funext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp
    · simp [Fin.succ_succAbove_succ]
  refine ⟨fun τ => (F.1.map (homOfLE (h τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have hσ0 : cechD F.1 𝔘 (n + 1) c (Fin.cons ω σ : Fin (n + 3) → ι) = 0 := by
    rw [hc]
    rfl
  have hT := congrArg (F.1.map (homOfLE (h σ)).op).hom hσ0
  simp only [cechD, Pi.zero_apply, map_sum, map_zsmul, map_zero] at hT
  rw [Fin.sum_univ_succ] at hT
  have hz : (Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove = σ := by
    funext i
    simp
  have hj : ∀ j : Fin (n + 2),
      (F.1.map (homOfLE (h σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j.succ)).op).hom (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ j.succ.succAbove)))
        = (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom ((F.1.map (homOfLE (h (σ ∘ j.succAbove))).op).hom (c (Fin.cons ω (σ ∘ j.succAbove)))) := by
    intro j
    rw [TL _ _ (hsucc σ j) _ (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j.succ)
      ((cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j.succ).trans (le_of_eq (congrArg (cechInter 𝔘) (hsucc σ j))))]
    rw [fcomp, fcomp]
  have h0 : (F.1.map (homOfLE (h σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)).op).hom (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove)))
      = (F.1.map (homOfLE (inf_le_left : cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 σ)).op).hom (c σ) := by
    rw [TL _ _ hz _ (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0)
      ((cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) 0).trans (le_of_eq (congrArg (cechInter 𝔘) hz)))]
    rw [fcomp]
  have hsum : ∑ j : Fin (n + 2), ((-1 : ℤ) ^ ((j.succ : Fin (n + 3)) : ℕ)) •
      (F.1.map (homOfLE (h σ)).op).hom ((F.1.map (homOfLE (cechInter_le 𝔘 (Fin.cons ω σ : Fin (n + 3) → ι) j.succ)).op).hom (c ((Fin.cons ω σ : Fin (n + 3) → ι) ∘ j.succ.succAbove)))
      = -∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom ((F.1.map (homOfLE (h (σ ∘ j.succAbove))).op).hom (c (Fin.cons ω (σ ∘ j.succAbove)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hj j, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  rw [h0, hsum] at hT
  simp only [Fin.val_zero, pow_zero, one_smul, Pi.zero_apply, map_zero] at hT
  exact (add_neg_eq_zero.mp hT).symm
end N12
theorem cech_homotopy : ∀ {X : TopCat.{u}} {ι : Type v} (𝔘 : ι → Opens X) (n : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι) (c : CechCochain F.1 𝔘 (n + 1)), cechD F.1 𝔘 (n + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 n, cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b = cechMap (unitPushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c
  := @N12.cech_homotopy
namespace N4






theorem stepB : ∀ {X : TopCat.{u}} {ι : Type v} {n : ℕ} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ z : Sheaf.H F (n + 1), Abelian.Ext.comp z (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0 := by
  intro X ι n _ 𝔘 κ F ω hLeray z
  obtain ⟨c, hc, rfl⟩ := hLeray z
  have hcη : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechMap (unitPushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c) = 0 := by
    rw [cech_unit_comm 𝔘 n F ω c, hc]
    funext σ
    exact map_zero _
  obtain ⟨b, hBd⟩ := cech_homotopy 𝔘 n F ω c hc
  have h2 : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) (cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b) = 0 := by
    rw [hBd]
    exact hcη
  have key : ∀ (c' : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1)) (h' : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c' = 0), c' = cechD (pushRestrict F (𝔘 ω)).1 𝔘 n b → κ.map (pushRestrict F (𝔘 ω)) c' h' = 0 := by
    rintro c' h' rfl
    exact κ.map_coboundary (pushRestrict F (𝔘 ω)) b h2
  rw [← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc hcη]
  exact key _ hcη hBd.symm
end N4
theorem stepB : ∀ {X : TopCat.{u}} {ι : Type v} {n : ℕ} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (𝔘 : ι → Opens X) (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X) (ω : ι), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ z : Sheaf.H F (n + 1), Abelian.Ext.comp z (Abelian.Ext.mk₀ (unitPushRestrict F (𝔘 ω))) (add_zero _) = 0
  := @N4.stepB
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
  intro X _ n hdim hNW ι 𝔘 hcov κ F hLeray ω
  obtain ⟨hcl, hint⟩ := frontier_facts (𝔘 ω)
  have hQ : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hNW (frontier ((𝔘 ω : Opens X) : Set X)) hcl hint _ (fun x hx => stalkCoker F (𝔘 ω) x hx)
  have hK : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 2)) := hdim _
  constructor
  intro a b
  obtain ⟨a', ha⟩ := absSurj _ (unitPushRestrict F (𝔘 ω)) n hQ hK a
  obtain ⟨b', hb⟩ := absSurj _ (unitPushRestrict F (𝔘 ω)) n hQ hK b
  rw [← ha, ← hb, stepB 𝔘 κ F ω hLeray a', stepB 𝔘 κ F ω hLeray b']
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
