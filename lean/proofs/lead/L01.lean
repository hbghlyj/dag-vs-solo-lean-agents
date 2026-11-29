import Mathlib

/-! No-outline target, lead-agent comparison, run L01, with a lead agent (v8: 3 workers + lead); Haiku at medium effort, stop rule + true record: assembled final proof.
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
theorem pr_bdry_closed : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) \ (U : Set X)) := by
  intro X U
  exact isClosed_closure.sdiff U.isOpen
end N1
theorem pr_bdry_closed : ∀ {X : TopCat.{u}} (U : Opens X), IsClosed (closure (U : Set X) \ (U : Set X))
  := @N1.pr_bdry_closed
namespace N2
theorem pr_bdry_interior : ∀ {X : TopCat.{u}} (U : Opens X),
    interior (closure (U : Set X) \ (U : Set X)) = ∅ := by
  intro X U
  ext x
  constructor
  · intro hx
    exfalso
    have hVsub : interior (closure (U : Set X) \ (U : Set X)) ⊆
        closure (U : Set X) \ (U : Set X) := interior_subset
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 ((hVsub hx).1) _ isOpen_interior hx
    exact (hVsub hyV).2 hyU
  · intro hx
    simp at hx
end N2
theorem pr_bdry_interior : ∀ {X : TopCat.{u}} (U : Opens X), interior (closure (U : Set X) \ (U : Set X)) = ∅
  := @N2.pr_bdry_interior
namespace N7
theorem pr_stalk_epi : ∀ {X : TopCat.{u}} {C D : TopCat.Sheaf AddCommGrpCat.{u} X} (π : C ⟶ D), Epi π → ∀ x : X, Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom) := by
  intro X C D π hπ x
  rw [AddCommGrpCat.epi_iff_surjective]
  have hloc : TopCat.Presheaf.IsLocallySurjective π.hom :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} π).2 hπ
  exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks π.hom).1 hloc x
end N7
theorem pr_stalk_epi : ∀ {X : TopCat.{u}} {C D : TopCat.Sheaf AddCommGrpCat.{u} X} (π : C ⟶ D), Epi π → ∀ x : X, Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map π.hom)
  := @N7.pr_stalk_epi
namespace N8
theorem pr_unit_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) := by
  intro X F U x hxU
  rw [AddCommGrpCat.epi_iff_surjective]
  intro t
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 t
  have hW : x ∈ V ⊓ U := Set.mem_inter hxV hxU
  refine ⟨ConcreteCategory.hom (TopCat.Presheaf.germ F.1 (V ⊓ U) x hW) s, ?_⟩
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x hW (unitPushRestrict F U).hom s).trans ?_
  exact TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : V ⊓ U ≤ V)) x hW s
end N8
theorem pr_unit_stalk_epi : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∈ U → Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)
  := @N8.pr_unit_stalk_epi
namespace N9
theorem pr_push_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x) := by
  intro X F U x hx
  let Vo : Opens X := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hxVo : x ∈ Vo := hx
  have hsub : ∀ a : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x, a = 0 := by
    intro a
    obtain ⟨W, hxW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (pushRestrict F U).1 a
    have hW' : x ∈ W ⊓ Vo := Set.mem_inter hxW hxVo
    have hbot : (W ⊓ Vo) ⊓ U = ⊥ := by
      apply TopologicalSpace.Opens.ext
      rw [TopologicalSpace.Opens.coe_bot]
      exact Set.ext fun y => ⟨fun hy => (hy.1.2 (subset_closure hy.2)).elim, fun h => False.elim h⟩
    have hT : IsZero ((pushRestrict F U).1.obj (Opposite.op (W ⊓ Vo))) :=
      IsTerminal.isZero (TopCat.Sheaf.isTerminalOfEqEmpty F hbot)
    haveI := AddCommGrpCat.subsingleton_of_isZero hT
    rw [← TopCat.Presheaf.germ_res_apply (pushRestrict F U).1 (homOfLE (inf_le_left : W ⊓ Vo ≤ W)) x hW' s,
      Subsingleton.elim ((pushRestrict F U).1.map (homOfLE (inf_le_left : W ⊓ Vo ≤ W)).op s) 0, map_zero]
  haveI : Subsingleton (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (pushRestrict F U).1 x) := ⟨fun a b => by rw [hsub a, hsub b]⟩
  exact AddCommGrpCat.isZero_of_subsingleton _
end N9
theorem pr_push_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) → IsZero (TopCat.Presheaf.stalk (pushRestrict F U).1 x)
  := @N9.pr_push_stalk_zero
namespace N3









theorem pr_coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) \ (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x) := by
  intro X F U x hx
  have hcomp : unitPushRestrict F U ≫ cokernel.π (unitPushRestrict F U) = 0 := cokernel.condition _
  by_cases hxU : x ∈ U
  · have hE1 : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom) :=
      pr_unit_stalk_epi F U x hxU
    have hE2 : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) :=
      pr_stalk_epi _ inferInstance x
    have h0 : (unitPushRestrict F U).hom ≫ (cokernel.π (unitPushRestrict F U)).hom = 0 :=
      congrArg (fun f => f.hom) hcomp
    have e : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 := by
      rw [← Functor.map_comp, h0]
      exact Functor.map_zero _ _ _
    have hz : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom = 0 :=
      (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (unitPushRestrict F U).hom)).1 (by rw [e, comp_zero])
    exact @IsZero.of_epi_eq_zero _ _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) hE2 hz
  · have hcl : x ∉ closure (U : Set X) := fun h => hx ⟨h, hxU⟩
    have hE2 : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) :=
      pr_stalk_epi _ inferInstance x
    exact @IsZero.of_epi_eq_zero _ _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (cokernel.π (unitPushRestrict F U)).hom) hE2 ((pr_push_stalk_zero F U x hcl).eq_of_src _ 0)
end N3
theorem pr_coker_stalk_zero : ∀ {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) (x : X), x ∉ closure (U : Set X) \ (U : Set X) → IsZero (TopCat.Presheaf.stalk (cokernel (unitPushRestrict F U)).1 x)
  := @N3.pr_coker_stalk_zero
namespace N11
theorem pr_comp_zero_ker : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), kernel.ι η ≫ Abelian.factorThruImage η = 0 := by
  intro X F G η
  apply (cancel_mono (Abelian.image.ι η)).1
  rw [Category.assoc, Abelian.image.fac, kernel.condition, zero_comp]
end N11
theorem pr_comp_zero_ker : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), kernel.ι η ≫ Abelian.factorThruImage η = 0
  := @N11.pr_comp_zero_ker
namespace N12
theorem pr_comp_zero_im : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), Abelian.image.ι η ≫ cokernel.π η = 0 := by
  intro X F G η
  apply (cancel_epi (Abelian.factorThruImage η)).1
  rw [← Category.assoc, Abelian.image.fac, cokernel.condition, comp_zero]
end N12
theorem pr_comp_zero_im : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), Abelian.image.ι η ≫ cokernel.π η = 0
  := @N12.pr_comp_zero_im
namespace N17
theorem pr_ker_iso : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G),
    ∃ i : kernel η ≅ kernel (Abelian.factorThruImage η), i.hom ≫ kernel.ι (Abelian.factorThruImage η) = kernel.ι η := by
  intro X F G η
  have hz' : kernel.ι (Abelian.factorThruImage η) ≫ η = 0 := by
    have h : kernel.ι (Abelian.factorThruImage η) ≫ Abelian.factorThruImage η ≫ Abelian.image.ι η = 0 := by
      rw [← Category.assoc, kernel.condition, zero_comp]
    rwa [Abelian.image.fac] at h
  refine ⟨{ hom := kernel.lift (Abelian.factorThruImage η) (kernel.ι η) (pr_comp_zero_ker η),
            inv := kernel.lift η (kernel.ι (Abelian.factorThruImage η)) hz',
            hom_inv_id := ?_, inv_hom_id := ?_ }, ?_⟩
  · refine Fork.IsLimit.hom_ext (kernelIsKernel η) ?_
    simp
  · refine Fork.IsLimit.hom_ext (kernelIsKernel (Abelian.factorThruImage η)) ?_
    simp
  · simp
end N17
theorem pr_ker_iso : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G),
    ∃ i : kernel η ≅ kernel (Abelian.factorThruImage η), i.hom ≫ kernel.ι (Abelian.factorThruImage η) = kernel.ι η
  := @N17.pr_ker_iso
namespace N16




theorem pr_exact_ker : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G),
    (ShortComplex.mk (kernel.ι η) (Abelian.factorThruImage η) (pr_comp_zero_ker η)).Exact := by
  intro X F G η
  obtain ⟨i, hi⟩ := pr_ker_iso η
  apply ShortComplex.exact_of_f_is_kernel
  exact kernel.isoKernel (Abelian.factorThruImage η) (kernel.ι η) i hi
end N16
theorem pr_exact_ker : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), (ShortComplex.mk (kernel.ι η) (Abelian.factorThruImage η) (pr_comp_zero_ker η)).Exact
  := @N16.pr_exact_ker
namespace N13



theorem pr_ses_ker : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), (ShortComplex.mk (kernel.ι η) (Abelian.factorThruImage η) (pr_comp_zero_ker η)).ShortExact := by
  intro X F G η
  exact ShortComplex.ShortExact.mk' (pr_exact_ker η) inferInstance inferInstance
end N13
theorem pr_ses_ker : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), (ShortComplex.mk (kernel.ι η) (Abelian.factorThruImage η) (pr_comp_zero_ker η)).ShortExact
  := @N13.pr_ses_ker
namespace N14
theorem pr_ses_im : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G),
    (ShortComplex.mk (Abelian.image.ι η) (cokernel.π η) (pr_comp_zero_im η)).ShortExact := by
  intro X F G η
  exact ShortComplex.ShortExact.mk (ShortComplex.exact_kernel (cokernel.π η))
end N14
theorem pr_ses_im : ∀ {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G), (ShortComplex.mk (Abelian.image.ι η) (cokernel.π η) (pr_comp_zero_im η)).ShortExact
  := @N14.pr_ses_im
namespace N15
theorem pr_ext_assoc : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (Y0 : TopCat.Sheaf AddCommGrpCat.{u} X) {A B C : TopCat.Sheaf AddCommGrpCat.{u} X} (n : ℕ) (x : Abelian.Ext Y0 A n) (f : A ⟶ B) (g : B ⟶ C), Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero n)) (Abelian.Ext.mk₀ g) (add_zero n) = Abelian.Ext.comp x (Abelian.Ext.mk₀ (f ≫ g)) (add_zero n) := by
  intro X _ Y0 A B C n x f g
  rw [Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀]
  all_goals rfl
end N15
theorem pr_ext_assoc : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (Y0 : TopCat.Sheaf AddCommGrpCat.{u} X) {A B C : TopCat.Sheaf AddCommGrpCat.{u} X} (n : ℕ) (x : Abelian.Ext Y0 A n) (f : A ⟶ B) (g : B ⟶ C), Abelian.Ext.comp (Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero n)) (Abelian.Ext.mk₀ g) (add_zero n) = Abelian.Ext.comp x (Abelian.Ext.mk₀ (f ≫ g)) (add_zero n)
  := @N15.pr_ext_assoc
namespace N4















theorem pr_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (n : ℕ), Subsingleton (Sheaf.H (kernel η) (n + 2)) → Subsingleton (Sheaf.H (cokernel η) (n + 1)) → ∀ y : Sheaf.H G (n + 1), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _) = y := by
  intro X _ F G η n hK hC y
  have hcy : Abelian.Ext.comp y (Abelian.Ext.mk₀ (cokernel.π η)) (add_zero _) = 0 :=
    @Subsingleton.elim _ hC _ _
  obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₂ _ (pr_ses_im η) y hcy
  have hzz : Abelian.Ext.comp z (pr_ses_ker η).extClass rfl = 0 :=
    @Subsingleton.elim _ hK _ _
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ (pr_ses_ker η) z rfl hzz
  refine ⟨x, ?_⟩
  rw [← hz, ← hx]
  exact (congrArg (fun f => Abelian.Ext.comp x (Abelian.Ext.mk₀ f) (add_zero _)) (Abelian.image.fac η).symm).trans (pr_ext_assoc _ _ _ _ _).symm
end N4
theorem pr_ext_surj : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (n : ℕ), Subsingleton (Sheaf.H (kernel η) (n + 2)) → Subsingleton (Sheaf.H (cokernel η) (n + 1)) → ∀ y : Sheaf.H G (n + 1), ∃ x : Sheaf.H F (n + 1), Abelian.Ext.comp x (Abelian.Ext.mk₀ η) (add_zero _) = y
  := @N4.pr_ext_surj
namespace N5
theorem pr_cone_exact : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1)), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = c := by
  intro X ι F 𝔘 ω p c hc
  have hle : ∀ {m : ℕ} (τ : Fin (m + 1) → ι), cechInter 𝔘 τ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω τ) ⊓ 𝔘 ω := by
    intro m τ
    refine le_inf ?_ inf_le_right
    refine le_iInf fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · exact inf_le_right
    · exact inf_le_left.trans (iInf_le (fun j => 𝔘 (τ j)) j)
  have hcomp : ∀ {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.1.obj (Opposite.op C)),
      (F.1.map (homOfLE h1).op).hom ((F.1.map (homOfLE h2).op).hom x)
        = (F.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    rw [← ConcreteCategory.comp_apply, ← F.1.map_comp]
    rfl
  have hid : ∀ {A : Opens X} (h : A ≤ A) (x : F.1.obj (Opposite.op A)),
      (F.1.map (homOfLE h).op).hom x = x := by
    intro A h x
    have e : homOfLE h = 𝟙 A := rfl
    rw [e, op_id, F.1.map_id]
    rfl
  have gen : ∀ (τ τ' : Fin (p + 2) → ι) (hτ : τ = τ') (A : Opens X)
      (h : A ≤ cechInter 𝔘 τ ⊓ 𝔘 ω) (h' : A ≤ cechInter 𝔘 τ' ⊓ 𝔘 ω),
      (F.1.map (homOfLE h).op).hom (c τ) = (F.1.map (homOfLE h').op).hom (c τ') := by
    intro τ τ' hτ A h h'
    subst hτ
    rfl
  refine ⟨fun τ => (F.1.map (homOfLE (hle τ)).op).hom (c (Fin.cons ω τ)), ?_⟩
  funext σ
  have h3 : ∑ k : Fin (p + 3), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω σ) k))).op).hom
        (c (Fin.cons ω σ ∘ k.succAbove)) = 0 :=
    congrFun hc (Fin.cons ω σ)
  have h4 := congrArg (F.1.map (homOfLE (hle σ)).op).hom h3
  rw [Fin.sum_univ_succ] at h4
  simp only [map_add, map_sum, map_zsmul, map_zero] at h4
  have htup : ∀ j : Fin (p + 2), (Fin.cons ω σ ∘ (Fin.succ j).succAbove) = Fin.cons ω (σ ∘ j.succAbove) := by
    intro j
    funext i
    refine Fin.cases ?_ (fun m => ?_) i
    · simp [Fin.succAbove_of_castSucc_lt]
    · simp [Fin.succ_succAbove_succ]
  have hσ : ∀ j : Fin (p + 2), cechInter 𝔘 σ ⊓ 𝔘 ω ≤ cechInter 𝔘 (Fin.cons ω (σ ∘ j.succAbove)) ⊓ 𝔘 ω :=
    fun j => (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j)).trans (hle _)
  have e0 : (F.1.map (homOfLE (hle σ)).op).hom ((F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω σ) 0))).op).hom (c (Fin.cons ω σ ∘ (0 : Fin (p + 3)).succAbove))) = c σ := by
    exact (hcomp _ _ _).trans ((gen (Fin.cons ω σ ∘ (0 : Fin (p + 3)).succAbove) σ (by funext i; simp [Fin.succAbove_zero]) _ _ le_rfl).trans (hid _ _))
  have ej : ∀ j : Fin (p + 2), (F.1.map (homOfLE (hle σ)).op).hom ((F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 (Fin.cons ω σ) (Fin.succ j)))).op).hom (c (Fin.cons ω σ ∘ (Fin.succ j).succAbove))) = (F.1.map (homOfLE (hσ j)).op).hom (c (Fin.cons ω (σ ∘ j.succAbove))) := by
    intro j
    exact (hcomp _ _ _).trans (gen _ _ (htup j) _ _ _)
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, e0, ej, Finset.sum_neg_distrib] at h4
  have h7 := eq_neg_of_add_eq_zero_left h4
  rw [neg_neg] at h7
  show ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • (F.1.map (homOfLE (inf_le_inf_right (𝔘 ω) (cechInter_le 𝔘 σ j))).op).hom ((F.1.map (homOfLE (hle (σ ∘ j.succAbove))).op).hom (c (Fin.cons ω (σ ∘ j.succAbove)))) = c σ
  refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg (fun x => ((-1 : ℤ) ^ (j : ℕ)) • x) (hcomp _ _ _)) ?_
  exact h7.symm.trans (one_zsmul _)
end N5
theorem pr_cone_exact : ∀ {X : TopCat.{u}} {ι : Type v} (F : TopCat.Sheaf AddCommGrpCat.{u} X) (𝔘 : ι → Opens X) (ω : ι) (p : ℕ) (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1)), cechD (pushRestrict F (𝔘 ω)).1 𝔘 (p + 1) c = 0 → ∃ b : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 p, cechD (pushRestrict F (𝔘 ω)).1 𝔘 p b = c
  := @N5.pr_cone_exact
namespace N6
theorem pr_cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0 := by
  intro X ι F G f 𝔘 p c hc
  funext σ
  have hσ : cechD F.1 𝔘 (p + 1) c σ = 0 := congrFun hc σ
  have hnat : ∀ k : Fin (p + 3), (G.1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom ((cechMap f.hom 𝔘 (p + 1) c) (σ ∘ k.succAbove)) = (f.hom.app (Opposite.op (cechInter 𝔘 σ))).hom ((F.1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom (c (σ ∘ k.succAbove))) :=
    fun k => (ConcreteCategory.congr_hom (f.hom.naturality (homOfLE (cechInter_le 𝔘 σ k)).op) (c (σ ∘ k.succAbove))).symm
  show ∑ k : Fin (p + 3), ((-1 : ℤ) ^ (k : ℕ)) • (G.1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom ((cechMap f.hom 𝔘 (p + 1) c) (σ ∘ k.succAbove)) = 0
  simp only [hnat]
  have hsum : (∑ k : Fin (p + 3), ((-1 : ℤ) ^ (k : ℕ)) • (f.hom.app (Opposite.op (cechInter 𝔘 σ))).hom ((F.1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom (c (σ ∘ k.succAbove)))) = (f.hom.app (Opposite.op (cechInter 𝔘 σ))).hom (∑ k : Fin (p + 3), ((-1 : ℤ) ^ (k : ℕ)) • (F.1.map (homOfLE (cechInter_le 𝔘 σ k)).op).hom (c (σ ∘ k.succAbove))) := by
    simp only [map_sum, map_zsmul]
  rw [hsum]
  exact (congrArg (f.hom.app (Opposite.op (cechInter 𝔘 σ))).hom hσ).trans (map_zero _)
end N6
theorem pr_cechMap_cocycle : ∀ {X : TopCat.{u}} {ι : Type v} {F G : TopCat.Sheaf AddCommGrpCat.{u} X} (f : F ⟶ G) (𝔘 : ι → Opens X) (p : ℕ) (c : CechCochain F.1 𝔘 (p + 1)), cechD F.1 𝔘 (p + 1) c = 0 → cechD G.1 𝔘 (p + 1) (cechMap f.hom 𝔘 (p + 1) c) = 0
  := @N6.pr_cechMap_cocycle
namespace N0


















theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1)) := by
  intro X _ n h2 hZ ι 𝔘 _ κ F hLeray ω
  have hkey : ∀ (c : CechCochain (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1))
      (hc : cechD (pushRestrict F (𝔘 ω)).1 𝔘 (n + 1) c = 0),
      κ.map (pushRestrict F (𝔘 ω)) c hc = 0 := by
    intro c hc
    obtain ⟨b, rfl⟩ := pr_cone_exact F 𝔘 ω n c hc
    exact κ.map_coboundary _ b hc
  have hC : Subsingleton (Sheaf.H (cokernel (unitPushRestrict F (𝔘 ω))) (n + 1)) :=
    hZ _ (pr_bdry_closed (𝔘 ω)) (pr_bdry_interior (𝔘 ω)) _
      (fun x hx => pr_coker_stalk_zero F (𝔘 ω) x hx)
  have hK : Subsingleton (Sheaf.H (kernel (unitPushRestrict F (𝔘 ω))) (n + 2)) := h2 _
  have hsurj := pr_ext_surj (unitPushRestrict F (𝔘 ω)) n hK hC
  have hz : ∀ y : Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1), y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    obtain ⟨c, hc, hxc⟩ := hLeray x
    rw [← hx, ← hxc,
      ← κ.map_natural (unitPushRestrict F (𝔘 ω)) c hc
        (pr_cechMap_cocycle (unitPushRestrict F (𝔘 ω)) 𝔘 n c hc)]
    exact hkey _ _
  exact Subsingleton.intro fun a b => (hz a).trans (hz b).symm
end N0
theorem top_cohomology_pushRestrict_eq_zero : ∀ {X : TopCat.{u}} [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} X)] (n : ℕ), (∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (Sheaf.H G (n + 2))) → (∀ Z : Set X, IsClosed Z → interior Z = ∅ → ∀ G : TopCat.Sheaf AddCommGrpCat.{u} X, (∀ x ∉ Z, IsZero (TopCat.Presheaf.stalk G.1 x)) → Subsingleton (Sheaf.H G (n + 1))) → ∀ {ι : Type v} (𝔘 : ι → Opens X), (⨆ i, 𝔘 i = ⊤) → ∀ (κ : CechComparison 𝔘 n) (F : TopCat.Sheaf AddCommGrpCat.{u} X), (∀ x : Sheaf.H F (n + 1), ∃ c hc, κ.map F c hc = x) → ∀ (ω : ι), Subsingleton (Sheaf.H (pushRestrict F (𝔘 ω)) (n + 1))
  := @N0.top_cohomology_pushRestrict_eq_zero
#print axioms top_cohomology_pushRestrict_eq_zero
