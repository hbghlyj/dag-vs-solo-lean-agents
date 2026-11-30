import Mathlib

/-! Third target (contractible space, homotopy-invariant pullbacks given), team run P02 (platform v9.2, 4 Haiku workers, medium effort).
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

namespace N5
open Classical in
/-- Subgroup killed in the quotient presheaf: everything on the empty open, nothing elsewhere. -/
noncomputable def ptK (A : AddCommGrpCat.{u}) (U : Opens (TopCat.of PUnit.{u+1})) : AddSubgroup (A : Type u) :=
  if U = ⊥ then ⊤ else ⊥

theorem ptK_bot (A : AddCommGrpCat.{u}) : ptK A ⊥ = ⊤ := by
  unfold ptK
  simp

theorem ptK_top (A : AddCommGrpCat.{u}) : ptK A ⊤ = ⊥ := by
  unfold ptK
  rw [if_neg]
  exact top_ne_bot

theorem ptK_anti (A : AddCommGrpCat.{u}) {U V : Opens (TopCat.of PUnit.{u+1})} (h : V ≤ U) :
    ptK A U ≤ ptK A V := by
  unfold ptK
  split_ifs with hU hV
  · exact le_rfl
  · exact absurd (le_bot_iff.mp (hU ▸ h)) hV
  · exact bot_le
  · exact le_rfl

open Classical in
/-- Quotient presheaf: value A / ptK U on U; a sheaf, and a quotient of the constant presheaf. -/
noncomputable def ptQ (A : AddCommGrpCat.{u}) : (Opens (TopCat.of PUnit.{u+1}))ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of ((A : Type u) ⧸ ptK A U.unop)
  map {U V} i := AddCommGrpCat.ofHom (QuotientAddGroup.map (ptK A U.unop) (ptK A V.unop) (AddMonoidHom.id _) (ptK_anti A i.unop.le))
  map_id U := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

/-- The map from the constant presheaf to the quotient presheaf. -/
noncomputable def ptphi (A : AddCommGrpCat.{u}) : (Functor.const (Opens (TopCat.of PUnit.{u+1}))ᵒᵖ).obj A ⟶ ptQ A where
  app U := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (ptK A U.unop))
  naturality U V i := by
    ext a
    rfl

theorem ptQ_isSheaf (A : AddCommGrpCat.{u}) : TopCat.Presheaf.IsSheaf (ptQ A) := by
  rw [TopCat.Presheaf.isSheaf_on_punit_iff_isTerminal]
  refine ⟨?_⟩
  have hsub : Subsingleton ((A : Type u) ⧸ ptK A ⊥) := by
    constructor
    intro x y
    induction x using QuotientAddGroup.induction_on
    induction y using QuotientAddGroup.induction_on
    exact QuotientAddGroup.eq.mpr (by rw [ptK_bot]; exact AddSubgroup.mem_top _)
  exact (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of ((A : Type u) ⧸ ptK A ⊥))).isTerminal

theorem ptJ_of_id {U : Opens (TopCat.of PUnit.{u+1})} (S : Sieve U) (h : S.arrows (𝟙 U)) :
    S ∈ (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) U := by
  intro x hx
  exact ⟨U, 𝟙 U, h, hx⟩

theorem ptJ_of_bot {U : Opens (TopCat.of PUnit.{u+1})} (hU : U = ⊥) (S : Sieve U) :
    S ∈ (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) U := by
  intro x hx
  rw [hU] at hx
  simp at hx

theorem ptphi_W (A : AddCommGrpCat.{u}) :
    (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})).W (ptphi A) := by
  have : Presheaf.IsLocallyInjective (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) (ptphi A) :=
    ⟨by
      intro X x y hxy
      by_cases hU : X.unop = ⊥
      · exact ptJ_of_bot hU _
      · apply ptJ_of_id
        have hK : ptK A X.unop = ⊥ := by
          unfold ptK
          rw [if_neg hU]
        have hxy' : QuotientAddGroup.mk' (ptK A X.unop) x = QuotientAddGroup.mk' (ptK A X.unop) y := hxy
        have h1 := QuotientAddGroup.eq.mp hxy'
        rw [hK, AddSubgroup.mem_bot, neg_add_eq_zero] at h1
        simp [Presheaf.equalizerSieve, h1]⟩
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) (ptphi A) :=
    ⟨by
      intro U s
      apply ptJ_of_id
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective (s : (A : Type u) ⧸ ptK A U)
      exact ⟨a, rfl⟩⟩
  exact GrothendieckTopology.W_of_isLocallyBijective _ _

noncomputable def isoToAddEquiv' {X Y : AddCommGrpCat.{u}} (f : X ≅ Y) : (X : Type u) ≃+ (Y : Type u) :=
  { f.hom.hom with
    invFun := f.inv.hom
    left_inv := fun x => by
      have h : (f.hom ≫ f.inv).hom x = x := by
        rw [f.hom_inv_id]
        rfl
      exact h
    right_inv := fun y => by
      have h : (f.inv ≫ f.hom).hom y = y := by
        rw [f.inv_hom_id]
        rfl
      exact h }

theorem point_sections_top : ∀ (A : AddCommGrpCat.{u}), Nonempty (((sheafSections (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (Opposite.op ⊤)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj A) ≃+ A) := by
  intro A
  have hQ : Presheaf.IsSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) (ptQ A) := ptQ_isSheaf A
  let Qs : Sheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u} := ⟨ptQ A, hQ⟩
  have hiso : IsIso ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).map (ptphi A)) :=
    (GrothendieckTopology.W_iff _ _).mp (ptphi_W A)
  let e : (constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj A ≅ Qs :=
    asIso ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).map (ptphi A)) ≪≫ (sheafificationIso Qs).symm
  have hval := ((sheafSections (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (Opposite.op ⊤)).mapIso e
  exact ⟨(isoToAddEquiv' hval).trans ((QuotientAddGroup.quotientAddEquivOfEq (ptK_top A)).trans QuotientAddGroup.quotientBot)⟩
end N5
theorem point_sections_top : ∀ (A : AddCommGrpCat.{u}), Nonempty (((sheafSections (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (Opposite.op ⊤)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj A) ≃+ A)
  := @N5.point_sections_top
namespace N9
theorem hom_const_ulift_addEquiv : ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of PUnit.{u+1})), Nonempty (((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F) ≃+ (AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.obj.obj (op (⊤ : Opens (TopCat.of PUnit.{u+1}))))) := by
  intro F
  let adj := constantSheafAdj (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u} isTerminalTop
  exact ⟨{ toEquiv := adj.homEquiv _ _
           map_add' := by
             intro f g
             simp only [Equiv.toFun_as_coe, Adjunction.homEquiv_unit]
             rw [← Preadditive.comp_add]
             rfl }⟩
end N9
theorem hom_const_ulift_addEquiv : ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of PUnit.{u+1})), Nonempty (((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F) ≃+ (AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.obj.obj (op (⊤ : Opens (TopCat.of PUnit.{u+1})))))
  := @N9.hom_const_ulift_addEquiv
namespace N10
theorem ulift_hom_addEquiv : ∀ (M : AddCommGrpCat.{u}), Nonempty ((AddCommGrpCat.of (ULift.{u} ℤ) ⟶ M) ≃+ M) := by
  intro M
  have key : ∀ (g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ M) (n : ℤ), ConcreteCategory.hom g ⟨n⟩ = n • ConcreteCategory.hom g ⟨1⟩ := by
    intro g n
    rw [← map_zsmul]
    congr 1
    exact ULift.ext (by simp)
  refine ⟨{ toFun := fun f => ConcreteCategory.hom f ⟨1⟩
            invFun := fun m => AddCommGrpCat.ofHom ((zmultiplesHom M m).comp AddEquiv.ulift.toAddMonoidHom)
            left_inv := fun f => ?_
            right_inv := fun m => ?_
            map_add' := fun f g => rfl }⟩
  · apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨n⟩
    show n • ConcreteCategory.hom f ⟨1⟩ = ConcreteCategory.hom f ⟨n⟩
    rw [key f n]
  · show (1 : ℤ) • m = m
    exact one_smul ℤ m
end N10
theorem ulift_hom_addEquiv : ∀ (M : AddCommGrpCat.{u}), Nonempty ((AddCommGrpCat.of (ULift.{u} ℤ) ⟶ M) ≃+ M)
  := @N10.ulift_hom_addEquiv
namespace N7






theorem hom_ulift_addEquiv : ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of PUnit.{u+1})), Nonempty (((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F) ≃+ F.obj.obj (op (⊤ : Opens (TopCat.of PUnit.{u+1})))) := by
  intro F
  obtain ⟨h1⟩ := hom_const_ulift_addEquiv F
  obtain ⟨h2⟩ := ulift_hom_addEquiv (F.obj.obj (op (⊤ : Opens (TopCat.of PUnit.{u+1}))))
  exact ⟨h1.trans h2⟩
end N7
theorem hom_ulift_addEquiv : ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of PUnit.{u+1})), Nonempty (((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F) ≃+ F.obj.obj (op (⊤ : Opens (TopCat.of PUnit.{u+1}))))
  := @N7.hom_ulift_addEquiv
namespace N8
theorem ext_zero_addEquiv : ∀ [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of PUnit.{u+1}))] (X Y : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of PUnit.{u+1})), Nonempty ((Abelian.Ext X Y 0) ≃+ (X ⟶ Y)) := by
  intro _ X Y
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' Abelian.Ext.homEquiv₀ fun a b => ?_) Abelian.Ext.homEquiv₀.bijective⟩
  have hA := Abelian.Ext.mk₀_homEquiv₀_apply a
  have hB := Abelian.Ext.mk₀_homEquiv₀_apply b
  have hm : ∀ f : (X ⟶ Y), Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀ f) = f := fun f => by
    rw [← Abelian.Ext.homEquiv₀_symm_apply, Equiv.apply_symm_apply]
  have key : a + b = Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ a + Abelian.Ext.homEquiv₀ b) := by
    rw [Abelian.Ext.mk₀_add, hA, hB]
  rw [key, hm]
end N8
theorem ext_zero_addEquiv : ∀ [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of PUnit.{u+1}))] (X Y : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of PUnit.{u+1})), Nonempty ((Abelian.Ext X Y 0) ≃+ (X ⟶ Y))
  := @N8.ext_zero_addEquiv
namespace N6






theorem point_H0_sections : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}), Nonempty (Sheaf.H (constSh (TopCat.of PUnit.{u+1}) A) 0 ≃+ ((sheafSections (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (Opposite.op ⊤)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj A)) := by
  intro _ A
  obtain ⟨h1⟩ := ext_zero_addEquiv ((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) (constSh (TopCat.of PUnit.{u+1}) A)
  obtain ⟨h2⟩ := hom_ulift_addEquiv (constSh (TopCat.of PUnit.{u+1}) A)
  exact ⟨h1.trans h2⟩
end N6
theorem point_H0_sections : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}), Nonempty (Sheaf.H (constSh (TopCat.of PUnit.{u+1}) A) 0 ≃+ ((sheafSections (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (Opposite.op ⊤)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj A))
  := @N6.point_H0_sections
namespace N1






/-- The one-point space has H^0 equal to A: global sections of the constant sheaf there are A. -/
theorem point_H0 : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}),
    Nonempty (Sheaf.H (constSh (TopCat.of PUnit.{u+1}) A) 0 ≃+ A) := by
  intro _ A
  obtain ⟨e⟩ := point_H0_sections A
  obtain ⟨s⟩ := point_sections_top A
  exact ⟨e.trans s⟩
end N1
theorem point_H0 : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}),
  Nonempty (Sheaf.H (constSh (TopCat.of PUnit.{u+1}) A) 0 ≃+ A)
  := @N1.point_H0
namespace N3
theorem epi_surj_top : ∀ (E X : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of PUnit.{u+1})) (e : E ⟶ X), Epi e → Function.Surjective (ConcreteCategory.hom (e.hom.app (op (⊤ : Opens (TopCat.of PUnit.{u+1}))))) := by
  intro E X e he s
  have hl := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat e).mpr he
  have hmem := Presheaf.IsLocallySurjective.imageSieve_mem (self := hl) (U := (⊤ : Opens (TopCat.of PUnit.{u+1}))) s
  obtain ⟨V, i, hi, hx⟩ := (Opens.mem_grothendieckTopology _).mp hmem PUnit.unit trivial
  have hV : V = ⊤ := by
    ext y
    constructor
    · intro _
      trivial
    · intro _
      rw [Subsingleton.elim y PUnit.unit]
      exact hx
  subst hV
  have hi1 : i = 𝟙 _ := Subsingleton.elim _ _
  subst hi1
  obtain ⟨t, ht⟩ := hi
  exact ⟨t, by simpa using ht⟩
end N3
theorem epi_surj_top : ∀ (E X : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of PUnit.{u+1})) (e : E ⟶ X), Epi e → Function.Surjective (ConcreteCategory.hom (e.hom.app (op (⊤ : Opens (TopCat.of PUnit.{u+1})))))
  := @N3.epi_surj_top
namespace N4
theorem const_int_projective : Projective ((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  refine Projective.mk fun {E X} f e he => ?_
  have hT : Limits.IsTerminal (⊤ : Opens (TopCat.of PUnit.{u+1})) :=
    Limits.IsTerminal.ofUniqueHom (fun U => CategoryTheory.homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  let adj := constantSheafAdj (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u} hT
  obtain ⟨g, hg⟩ := epi_surj_top E X e he (ConcreteCategory.hom (adj.homEquiv (AddCommGrpCat.of (ULift.{u} ℤ)) X f) (ULift.up 1))
  let ψ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ E.obj.obj (op (⊤ : Opens (TopCat.of PUnit.{u+1}))) :=
    AddCommGrpCat.ofHom
      { toFun := fun x => x.down • g
        map_zero' := by simp
        map_add' := fun x y => by simp [add_smul] }
  have hφ : ∀ n : ℤ, ConcreteCategory.hom (adj.homEquiv (AddCommGrpCat.of (ULift.{u} ℤ)) X f) ⟨n⟩ = n • ConcreteCategory.hom (adj.homEquiv (AddCommGrpCat.of (ULift.{u} ℤ)) X f) ⟨1⟩ := by
    intro n
    rw [← map_zsmul]
    congr 1
    exact ULift.ext (by simp)
  refine ⟨(adj.homEquiv (AddCommGrpCat.of (ULift.{u} ℤ)) E).symm ψ, ?_⟩
  apply (adj.homEquiv (AddCommGrpCat.of (ULift.{u} ℤ)) X).injective
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  ext ⟨n⟩
  change ConcreteCategory.hom (e.hom.app _) (n • g) = _
  rw [map_zsmul, hg, hφ n]
end N4
theorem const_int_projective : Projective ((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)))
  := @N4.const_int_projective
namespace N2






theorem point_Hq : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}) (q : ℕ), 1 ≤ q → Subsingleton (Sheaf.H (constSh (TopCat.of PUnit.{u+1}) A) q) := by
  intro _ A q hq
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  haveI := const_int_projective
  exact Abelian.Ext.subsingleton_of_projective _ _ n
end N2
theorem point_Hq : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}) (q : ℕ),
  1 ≤ q → Subsingleton (Sheaf.H (constSh (TopCat.of PUnit.{u+1}) A) q)
  := @N2.point_Hq
namespace N0








theorem contractible_cohomology_of_homotopy_invariance : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}) (pb : ∀ (n : ℕ) {Y Z : TopCat.{u}}, (Y ⟶ Z) → (Sheaf.H (constSh Z A) n →+ Sheaf.H (constSh Y A) n)), (∀ (n : ℕ) (Y : TopCat.{u}), pb n (𝟙 Y) = AddMonoidHom.id _) → (∀ (n : ℕ) {Y Z W : TopCat.{u}} (f : Y ⟶ Z) (g : Z ⟶ W), pb n (f ≫ g) = (pb n f).comp (pb n g)) → (∀ (n : ℕ) {Y Z : TopCat.{u}} (f g : Y ⟶ Z), ContinuousMap.Homotopic f.hom g.hom → pb n f = pb n g) → ∀ (X : TopCat.{u}) [ContractibleSpace X], Nonempty (Sheaf.H (constSh X A) 0 ≃+ A) ∧ ∀ q : ℕ, 1 ≤ q → Subsingleton (Sheaf.H (constSh X A) q) := by
  intro _ A pb hid hcomp hhom X _
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (X : Type u)
  let P : TopCat.{u} := TopCat.of PUnit.{u+1}
  let x0 : (X : Type u) := e.invFun ()
  let i : P ⟶ X := TopCat.ofHom ⟨fun _ => x0, continuous_const⟩
  let c : X ⟶ P := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  have hXc : (𝟙 X : X ⟶ X).hom.Homotopic (c ≫ i).hom := by
    rw [TopCat.hom_id, TopCat.hom_comp]
    have heq : (i.hom).comp (c.hom) = e.invFun.comp e.toFun := by
      ext y
      show x0 = e.invFun (e.toFun y)
      rw [Subsingleton.elim (e.toFun y) ()]
    rw [heq]
    exact e.left_inv.symm
  have h1 : ∀ n, (pb n c).comp (pb n i) = AddMonoidHom.id _ := fun n => by
    rw [← hcomp n c i]
    exact (hhom n (𝟙 X) (c ≫ i) hXc).symm.trans (hid n X)
  have hPi : (i ≫ c) = 𝟙 P := by
    apply TopCat.Hom.ext
    ext y
  have h2 : ∀ n, (pb n i).comp (pb n c) = AddMonoidHom.id _ := fun n => by
    rw [← hcomp n i c, hPi]
    exact hid n P
  let iso : ∀ n, Sheaf.H (constSh X A) n ≃+ Sheaf.H (constSh P A) n := fun n =>
    { toFun := pb n i
      invFun := pb n c
      left_inv := fun x => congrArg (fun f : _ →+ _ => f x) (h1 n)
      right_inv := fun y => congrArg (fun f : _ →+ _ => f y) (h2 n)
      map_add' := (pb n i).map_add }
  obtain ⟨φ⟩ := point_H0 A
  refine ⟨⟨(iso 0).trans φ⟩, fun q hq => ?_⟩
  have := point_Hq A q hq
  apply Subsingleton.intro
  intro a b
  apply (iso q).injective
  exact Subsingleton.elim _ _
end N0
theorem contractible_cohomology_of_homotopy_invariance : ∀ [∀ Y : TopCat.{u}, HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} Y)] (A : AddCommGrpCat.{u}) (pb : ∀ (n : ℕ) {Y Z : TopCat.{u}}, (Y ⟶ Z) → (Sheaf.H (constSh Z A) n →+ Sheaf.H (constSh Y A) n)), (∀ (n : ℕ) (Y : TopCat.{u}), pb n (𝟙 Y) = AddMonoidHom.id _) → (∀ (n : ℕ) {Y Z W : TopCat.{u}} (f : Y ⟶ Z) (g : Z ⟶ W), pb n (f ≫ g) = (pb n f).comp (pb n g)) → (∀ (n : ℕ) {Y Z : TopCat.{u}} (f g : Y ⟶ Z), ContinuousMap.Homotopic f.hom g.hom → pb n f = pb n g) → ∀ (X : TopCat.{u}) [ContractibleSpace X], Nonempty (Sheaf.H (constSh X A) 0 ≃+ A) ∧ ∀ q : ℕ, 1 ≤ q → Subsingleton (Sheaf.H (constSh X A) q)
  := @N0.contractible_cohomology_of_homotopy_invariance
#print axioms contractible_cohomology_of_homotopy_invariance
