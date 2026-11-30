import Mathlib

/-! Third target (contractible space, homotopy-invariant pullbacks given), team run P01 (platform v9.2, 4 Haiku workers, medium effort).
    Assembled by the platform from the verified nodes; checked on AXLE (Lean 4.36.0 with Mathlib); AXLE adds only the `import Mathlib` line above. -/

open CategoryTheory Limits TopologicalSpace Opposite

universe u v w x

namespace Contr

/-! ## Definitions (part of the pinned statement) -/

/-- The constant sheaf on `X` with value the abelian group `A` (Mathlib's `constantSheaf`). -/
noncomputable abbrev constSh (X : TopCat.{u}) (A : AddCommGrpCat.{u}) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj A

end Contr

open Contr

namespace N1
theorem pt_top_sieve (S : Sieve (⊤ : Opens (TopCat.of PUnit.{u+1}))) (hS : S ∈ Opens.grothendieckTopology _ (⊤ : Opens (TopCat.of PUnit.{u+1}))) : S.arrows (𝟙 _) := by
  obtain ⟨V, f, hf, hx⟩ := (Opens.mem_grothendieckTopology _).mp hS PUnit.unit trivial
  have hV : V = ⊤ := by
    ext y
    have hy : y = PUnit.unit := Subsingleton.elim _ _
    subst hy
    simp [hx]
  subst hV
  have hf' : f = 𝟙 _ := Subsingleton.elim _ _
  subst hf'
  exact hf

theorem pt_sections_epi (F G : Sheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}) (φ : F ⟶ G) (hφ : Epi φ) (s : G.obj.obj (Opposite.op (⊤ : Opens (TopCat.of PUnit.{u+1})))) : ∃ t, φ.hom.app (Opposite.op (⊤ : Opens (TopCat.of PUnit.{u+1}))) t = s := by
  have hloc := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} φ).mpr hφ
  have hmem := hloc.imageSieve_mem s
  obtain ⟨t, ht⟩ := pt_top_sieve _ hmem
  exact ⟨t, by simpa using ht⟩

instance pt_sections_preserves_epi : ((CategoryTheory.sheafSections (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (Opposite.op (⊤ : Opens (TopCat.of PUnit.{u+1})))).PreservesEpimorphisms := by
  constructor
  intro F G φ hφ
  rw [AddCommGrpCat.epi_iff_surjective]
  intro s
  exact pt_sections_epi F G φ hφ s

def pt_top_isTerminal : CategoryTheory.Limits.IsTerminal (⊤ : Opens (TopCat.of PUnit.{u+1})) :=
  CategoryTheory.Limits.IsTerminal.ofUniqueHom (fun U => CategoryTheory.homOfLE (by intro x _; trivial)) (fun U m => Subsingleton.elim _ _)

theorem pt_ulift_projective : CategoryTheory.Projective (AddCommGrpCat.of (ULift.{u} ℤ)) := by
  constructor
  intro E X f e hepi
  obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective e).mp hepi (ConcreteCategory.hom f (ULift.up 1))
  let g : ULift.{u} ℤ →+ E :=
    { toFun := fun n => n.down • y
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul] }
  refine ⟨AddCommGrpCat.ofHom g, ?_⟩
  ext n
  have hn : n = n.down • (ULift.up (1 : ℤ)) := by
    apply ULift.ext
    simp
  show e (n.down • y) = f n
  rw [map_zsmul, hy, ← map_zsmul, ← hn]

/-- The one-point space with constant coefficients has vanishing higher sheaf cohomology. -/
theorem pt_H_subsingleton : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}) (q : ℕ), 1 ≤ q → Subsingleton (Sheaf.H (constSh (TopCat.of PUnit.{u+1}) A) q) := by
  intro hinst A q hq
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have : CategoryTheory.Projective ((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) :=
    (constantSheafAdj (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u} pt_top_isTerminal).map_projective _ pt_ulift_projective
  exact Abelian.Ext.subsingleton_of_projective _ _ n
end N1
theorem pt_H_subsingleton : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}) (q : ℕ), 1 ≤ q → Subsingleton (Sheaf.H (constSh (TopCat.of PUnit.{u+1}) A) q)
  := @N1.pt_H_subsingleton
namespace N4
theorem gen_iso_pt {J : Type*} [Category J] (G : J ⥤ AddCommGrpCat.{u}) [HasColimit G] (t : J) (ht : IsTerminal t) : IsIso (colimit.ι G t) := by
  refine ⟨colimit.desc G (coconeOfDiagramTerminal ht G), ?_, ?_⟩
  · rw [colimit.ι_desc]
    simp [coconeOfDiagramTerminal, ht.hom_ext (ht.from t) (𝟙 t)]
  · apply colimit.hom_ext
    intro j
    simp [colimit.ι_desc, coconeOfDiagramTerminal]

theorem pt_toSheafify_top_iso : ∀ (A : AddCommGrpCat.{u}), IsIso ((CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) ((Functor.const (Opens (TopCat.of PUnit.{u+1}))ᵒᵖ).obj A)).app (Opposite.op (⊤ : Opens (TopCat.of PUnit.{u+1})))) := by
  intro A
  have key : ∀ {F : TopCat.Presheaf AddCommGrpCat.{u} (TopCat.of PUnit.{u+1})}, IsIso (F.germ (⊤ : Opens (TopCat.of PUnit.{u+1})) PUnit.unit trivial) := by
    intro F
    have ht : IsTerminal (Opposite.op (⟨⊤, trivial⟩ : OpenNhds (X := TopCat.of PUnit.{u+1}) PUnit.unit)) := by
      refine IsTerminal.ofUniqueHom (fun Y => (homOfLE ?_).op) (fun Y m => Subsingleton.elim _ _)
      intro z _
      have hz : z = PUnit.unit := Subsingleton.elim _ _
      subst hz
      exact Y.unop.2
    exact gen_iso_pt _ _ ht
  have hcomm := TopCat.Presheaf.stalkFunctor_map_germ (⊤ : Opens (TopCat.of PUnit.{u+1})) PUnit.unit trivial (CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) ((Functor.const (Opens (TopCat.of PUnit.{u+1}))ᵒᵖ).obj A))
  have hM : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} PUnit.unit).map (CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) ((Functor.const (Opens (TopCat.of PUnit.{u+1}))ᵒᵖ).obj A))) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso PUnit.unit AddCommGrpCat.{u} ((Functor.const (Opens (TopCat.of PUnit.{u+1}))ᵒᵖ).obj A)
  have hP := @key ((Functor.const (Opens (TopCat.of PUnit.{u+1}))ᵒᵖ).obj A)
  have hS := @key (sheafify (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) ((Functor.const (Opens (TopCat.of PUnit.{u+1}))ᵒᵖ).obj A))
  have h2 : IsIso ((CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) ((Functor.const (Opens (TopCat.of PUnit.{u+1}))ᵒᵖ).obj A)).app (Opposite.op (⊤ : Opens (TopCat.of PUnit.{u+1}))) ≫ TopCat.Presheaf.germ (sheafify (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) ((Functor.const (Opens (TopCat.of PUnit.{u+1}))ᵒᵖ).obj A)) (⊤ : Opens (TopCat.of PUnit.{u+1})) PUnit.unit trivial) := by
    rw [← hcomm]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hP hM
  refine IsIso.of_isIso_comp_right _ (TopCat.Presheaf.germ (sheafify (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) ((Functor.const (Opens (TopCat.of PUnit.{u+1}))ᵒᵖ).obj A)) (⊤ : Opens (TopCat.of PUnit.{u+1})) PUnit.unit trivial)
end N4
theorem pt_toSheafify_top_iso : ∀ (A : AddCommGrpCat.{u}), IsIso ((CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) ((Functor.const (Opens (TopCat.of PUnit.{u+1}))ᵒᵖ).obj A)).app (Opposite.op (⊤ : Opens (TopCat.of PUnit.{u+1}))))
  := @N4.pt_toSheafify_top_iso
namespace N3



theorem pt_unit_iso : ∀ (hT : CategoryTheory.Limits.IsTerminal (⊤ : Opens (TopCat.of PUnit.{u+1}))) (A : AddCommGrpCat.{u}), IsIso ((constantSheafAdj (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u} hT).unit.app A) := by
  intro hT A
  exact pt_toSheafify_top_iso A
end N3
theorem pt_unit_iso : ∀ (hT : CategoryTheory.Limits.IsTerminal (⊤ : Opens (TopCat.of PUnit.{u+1}))) (A : AddCommGrpCat.{u}), IsIso ((constantSheafAdj (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u} hT).unit.app A)
  := @N3.pt_unit_iso
namespace N2
def pt_top_isTerminal : CategoryTheory.Limits.IsTerminal (⊤ : Opens (TopCat.of PUnit.{u+1})) :=
  CategoryTheory.Limits.IsTerminal.ofUniqueHom (fun U => CategoryTheory.homOfLE (by intro x _; trivial)) (fun U m => Subsingleton.elim _ _)

theorem pt_ulift_hom_bij (B : AddCommGrpCat.{u}) : Function.Bijective (fun φ : (AddCommGrpCat.of (ULift.{u} ℤ) ⟶ B) => ConcreteCategory.hom φ (ULift.up 1)) := by
  have key : ∀ (φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ B) (n : ULift.{u} ℤ), ConcreteCategory.hom φ n = n.down • ConcreteCategory.hom φ (ULift.up 1) := by
    intro φ n
    have hn : n = n.down • (ULift.up (1 : ℤ)) := by
      apply ULift.ext
      simp
    conv_lhs => rw [hn]
    exact map_zsmul _ _ _
  constructor
  · intro φ ψ h
    ext x
    rw [key φ x, key ψ x]
    exact congrArg (fun b => x.down • b) h
  · intro b
    let φb : ULift.{u} ℤ →+ B :=
      { toFun := fun n => n.down • b
        map_zero' := by simp
        map_add' := fun x y => by simp [add_smul] }
    refine ⟨AddCommGrpCat.ofHom φb, ?_⟩
    simp [φb]

theorem pt_H0_adj_add (A : AddCommGrpCat.{u}) (Z : AddCommGrpCat.{u}) (f g : (constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj Z ⟶ (constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj A) :
    (constantSheafAdj (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u} pt_top_isTerminal).homEquiv Z _ (f + g) = (constantSheafAdj (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u} pt_top_isTerminal).homEquiv Z _ f + (constantSheafAdj (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u} pt_top_isTerminal).homEquiv Z _ g := by
  simp [CategoryTheory.Adjunction.homEquiv_unit]




/-- The one-point space with constant coefficients: H^0 is the coefficient group. -/
theorem pt_H0_equiv : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}), Nonempty (Sheaf.H (constSh (TopCat.of PUnit.{u+1}) A) 0 ≃+ A) := by
  intro hinst A
  let adj := constantSheafAdj (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u} pt_top_isTerminal
  have hunit : IsIso (adj.unit.app A) := pt_unit_iso pt_top_isTerminal A
  have := hunit
  let Z := AddCommGrpCat.of (ULift.{u} ℤ)
  let Ψ : ((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj Z ⟶ (constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj A) →+ A :=
    { toFun := fun f => ConcreteCategory.hom (inv (adj.unit.app A)) (ConcreteCategory.hom (adj.homEquiv Z _ f) (ULift.up 1))
      map_zero' := by simp [CategoryTheory.Adjunction.homEquiv_unit]
      map_add' := fun f g => by
        rw [pt_H0_adj_add]
        simp only [map_add, AddCommGrpCat.hom_add, AddMonoidHom.add_apply]
        rfl }
  have hΨ : Function.Bijective Ψ := by
    have key3 : ∀ y, ConcreteCategory.hom (adj.unit.app A) (ConcreteCategory.hom (inv (adj.unit.app A)) y) = y := by
      intro y
      rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]
    constructor
    · intro f g h
      have h' : ConcreteCategory.hom (inv (adj.unit.app A)) (ConcreteCategory.hom (adj.homEquiv Z _ f) (ULift.up 1)) = ConcreteCategory.hom (inv (adj.unit.app A)) (ConcreteCategory.hom (adj.homEquiv Z _ g) (ULift.up 1)) := h
      have e1 := congrArg (ConcreteCategory.hom (adj.unit.app A)) h'
      rw [key3, key3] at e1
      exact (adj.homEquiv Z _).injective ((pt_ulift_hom_bij _).1 e1)
    · intro a
      obtain ⟨φ, hφ⟩ := (pt_ulift_hom_bij _).2 (ConcreteCategory.hom (adj.unit.app A) a)
      refine ⟨(adj.homEquiv Z _).symm φ, ?_⟩
      show ConcreteCategory.hom (inv (adj.unit.app A)) (ConcreteCategory.hom (adj.homEquiv Z _ ((adj.homEquiv Z _).symm φ)) (ULift.up 1)) = a
      rw [Equiv.apply_symm_apply]
      change ConcreteCategory.hom (inv (adj.unit.app A)) (ConcreteCategory.hom φ (ULift.up 1)) = a
      have hφ' : ConcreteCategory.hom φ (ULift.up 1) = ConcreteCategory.hom (adj.unit.app A) a := hφ
      rw [hφ', ← ConcreteCategory.comp_apply, IsIso.hom_inv_id, ConcreteCategory.id_apply]
  exact ⟨(Abelian.Ext.addEquiv₀).trans (AddEquiv.ofBijective Ψ hΨ)⟩
end N2
theorem pt_H0_equiv : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}), Nonempty (Sheaf.H (constSh (TopCat.of PUnit.{u+1}) A) 0 ≃+ A)
  := @N2.pt_H0_equiv
namespace N0






theorem contractible_cohomology_of_homotopy_invariance : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}) (pb : ∀ (n : ℕ) {Y Z : TopCat.{u}}, (Y ⟶ Z) → (Sheaf.H (constSh Z A) n →+ Sheaf.H (constSh Y A) n)), (∀ (n : ℕ) (Y : TopCat.{u}), pb n (𝟙 Y) = AddMonoidHom.id _) → (∀ (n : ℕ) {Y Z W : TopCat.{u}} (f : Y ⟶ Z) (g : Z ⟶ W), pb n (f ≫ g) = (pb n f).comp (pb n g)) → (∀ (n : ℕ) {Y Z : TopCat.{u}} (f g : Y ⟶ Z), ContinuousMap.Homotopic f.hom g.hom → pb n f = pb n g) → ∀ (X : TopCat.{u}) [ContractibleSpace X], Nonempty (Sheaf.H (constSh X A) 0 ≃+ A) ∧ ∀ q : ℕ, 1 ≤ q → Subsingleton (Sheaf.H (constSh X A) q) := by
  intro hinst A pb hid hcomp hhom X hX
  let P : TopCat.{u} := TopCat.of PUnit.{u+1}
  let f : X ⟶ P := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  obtain ⟨c, hc⟩ := id_nullhomotopic (↑X : Type u)
  let g : P ⟶ X := TopCat.ofHom ⟨fun _ => c, continuous_const⟩
  have hH : ContinuousMap.Homotopic (f ≫ g).hom (ContinuousMap.id (↑X : Type u)) := hc.symm
  have key1 : ∀ n (x : Sheaf.H (constSh X A) n), pb n f (pb n g x) = x := by
    intro n x
    have h := congrArg (fun φ : Sheaf.H (constSh X A) n →+ Sheaf.H (constSh X A) n => φ x)
      ((hcomp n f g).symm.trans ((hhom n (f ≫ g) (𝟙 X) hH).trans (hid n X)))
    simpa using h
  have hgf : g ≫ f = 𝟙 P := by
    ext x
  have key2 : ∀ n (y : Sheaf.H (constSh P A) n), pb n g (pb n f y) = y := by
    intro n y
    have h := congrArg (fun φ : Sheaf.H (constSh P A) n →+ Sheaf.H (constSh P A) n => φ y)
      ((hcomp n g f).symm.trans ((congrArg (pb n) hgf).trans (hid n P)))
    simpa using h
  have hpt1 : ∀ q : ℕ, 1 ≤ q → Subsingleton (Sheaf.H (constSh X A) q) := by
    intro q hq
    have := pt_H_subsingleton A q hq
    exact Function.Injective.subsingleton (f := pb q g)
      (fun x y h => (key1 q x).symm.trans ((congrArg (pb q f) h).trans (key1 q y)))
  have hpt0 : Nonempty (Sheaf.H (constSh X A) 0 ≃+ A) := by
    obtain ⟨e⟩ := pt_H0_equiv A
    exact ⟨(AddEquiv.ofBijective (pb 0 g)
      ⟨fun x y h => (key1 0 x).symm.trans ((congrArg (pb 0 f) h).trans (key1 0 y)),
       fun y => ⟨pb 0 f y, key2 0 y⟩⟩).trans e⟩
  exact ⟨hpt0, hpt1⟩
end N0
theorem contractible_cohomology_of_homotopy_invariance : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}) (pb : ∀ (n : ℕ) {Y Z : TopCat.{u}}, (Y ⟶ Z) → (Sheaf.H (constSh Z A) n →+ Sheaf.H (constSh Y A) n)), (∀ (n : ℕ) (Y : TopCat.{u}), pb n (𝟙 Y) = AddMonoidHom.id _) → (∀ (n : ℕ) {Y Z W : TopCat.{u}} (f : Y ⟶ Z) (g : Z ⟶ W), pb n (f ≫ g) = (pb n f).comp (pb n g)) → (∀ (n : ℕ) {Y Z : TopCat.{u}} (f g : Y ⟶ Z), ContinuousMap.Homotopic f.hom g.hom → pb n f = pb n g) → ∀ (X : TopCat.{u}) [ContractibleSpace X], Nonempty (Sheaf.H (constSh X A) 0 ≃+ A) ∧ ∀ q : ℕ, 1 ≤ q → Subsingleton (Sheaf.H (constSh X A) q)
  := @N0.contractible_cohomology_of_homotopy_invariance
#print axioms contractible_cohomology_of_homotopy_invariance
