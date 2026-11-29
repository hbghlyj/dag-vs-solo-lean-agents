import Mathlib

/-! Second target (B: the pushforward of the constant sheaf on V is the pushforward of the constant sheaf on closure V, under a local preconnectedness hypothesis), team run BT2 (platform v7.2, xhigh), with an informal proof in the prompt.
    Checked on AXLE (Lean 4.36.0 with Mathlib); AXLE adds only the `import Mathlib` line above. -/

open CategoryTheory TopologicalSpace Topology

universe u v w x

-- added by BT2z
/-- The presheaf on the opens of S assigning to U the locally constant M-valued functions on U, with restriction along inclusions of opens (comap). -/
def lcPresheaf (S : TopCat.{u}) (M : Type u) : (Opens S)ᵒᵖ ⥤ Type u where
  obj U := LocallyConstant ↥(Opposite.unop U) M
  map {U V} i := TypeCat.ofHom (LocallyConstant.comap ⟨Set.inclusion (leOfHom i.unop), continuous_inclusion (leOfHom i.unop)⟩)
  map_id U := by
    ext f
    rfl
  map_comp {U V W} i j := by
    ext f
    rfl

namespace N1
theorem sheaf_iso_of_bijective : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf (Type u) X) (φ : F ⟶ G), (∀ U : (Opens X)ᵒᵖ, Function.Bijective (φ.hom.app U)) → IsIso φ := by
  intro X F G φ h
  have hpre : IsIso φ.hom := by
    have : ∀ U : (Opens X)ᵒᵖ, IsIso (φ.hom.app U) := fun U => (isIso_iff_bijective (φ.hom.app U)).mpr (h U)
    exact CategoryTheory.NatIso.isIso_of_isIso_app φ.hom
  have : IsIso ((CategoryTheory.sheafToPresheaf _ _).map φ) := hpre
  exact isIso_of_reflects_iso φ (CategoryTheory.sheafToPresheaf _ _)
end N1
theorem sheaf_iso_of_bijective : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf (Type u) X) (φ : F ⟶ G), (∀ U : (Opens X)ᵒᵖ, Function.Bijective (φ.hom.app U)) → IsIso φ
  := @N1.sheaf_iso_of_bijective
namespace N8
theorem lcPresheaf_isSheaf : ∀ (S : TopCat.{u}) (M : Type u), CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology S) (lcPresheaf S M) := by
  intro S M
  apply TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types
  intro ι U sf0 hc
  let sf : ∀ i, LocallyConstant ↥(U i) M := fun i => sf0 i
  have hmem : ∀ x : ↥(⨆ i, U i), ∃ i, x.1 ∈ U i := fun x => (TopologicalSpace.Opens.mem_iSup).1 x.2
  let g : ↥(⨆ i, U i) → M := fun x => sf (hmem x).choose ⟨x.1, (hmem x).choose_spec⟩
  have key : ∀ (i : ι) (y : ↥(⨆ i, U i)) (hy : y.1 ∈ U i), g y = sf i ⟨y.1, hy⟩ := by
    intro i y hy
    exact congrArg (fun f : LocallyConstant ↥(U (hmem y).choose ⊓ U i) M => f ⟨y.1, ⟨(hmem y).choose_spec, hy⟩⟩) (hc (hmem y).choose i)
  have hloc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨i, hi⟩ := hmem x
    obtain ⟨W, hW, hxW, hWc⟩ := (IsLocallyConstant.iff_exists_open _).1 (sf i).isLocallyConstant ⟨x.1, hi⟩
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hW
    refine ⟨Subtype.val ⁻¹' (t ∩ (U i : Set S)), ?_, ?_, ?_⟩
    · exact (continuous_subtype_val).isOpen_preimage _ (ht.inter (U i).isOpen)
    · exact ⟨hxW, hi⟩
    · intro y hy
      have hyi : y.1 ∈ U i := hy.2
      rw [key i y hyi, key i x hi]
      exact hWc ⟨y.1, hyi⟩ hy.1
  refine ⟨⟨g, hloc⟩, fun i => ?_, fun t ht => ?_⟩
  · refine LocallyConstant.ext fun y => ?_
    exact key i ⟨y.1, (le_iSup U i) y.2⟩ y.2
  · refine LocallyConstant.ext fun x => ?_
    obtain ⟨i, hi⟩ := hmem x
    have h := congrArg (fun f : LocallyConstant ↥(U i) M => f ⟨x.1, hi⟩) (ht i)
    exact h.trans (key i x hi).symm
end N8
theorem lcPresheaf_isSheaf : ∀ (S : TopCat.{u}) (M : Type u), CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology S) (lcPresheaf S M)
  := @N8.lcPresheaf_isSheaf
namespace N10
theorem const_to_lc_locallyBijective : ∀ (S : TopCat.{u}) (M : Type u), ∃ α : (Functor.const (Opens S)ᵒᵖ).obj M ⟶ lcPresheaf S M, CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology S) α ∧ CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology S) α := by
  intro S M
  let α : (Functor.const (Opens S)ᵒᵖ).obj M ⟶ lcPresheaf S M :=
    { app := fun U => TypeCat.ofHom (fun m => LocallyConstant.const ↥(Opposite.unop U) m)
      naturality := fun U V i => by
        ext m
        exact LocallyConstant.ext fun _ => rfl }
  refine ⟨α, ⟨fun {U} x y h => ?_⟩, ⟨fun {U} t => ?_⟩⟩
  · have h' : LocallyConstant.const ↥(Opposite.unop U) x = LocallyConstant.const ↥(Opposite.unop U) y := h
    intro z hz
    have hxy : x = y := congrArg (fun g : LocallyConstant ↥(Opposite.unop U) M => g ⟨z, hz⟩) h'
    subst hxy
    exact ⟨Opposite.unop U, 𝟙 _, rfl, hz⟩
  · let t' : LocallyConstant ↥U M := t
    intro z hz
    obtain ⟨W, hW, hWfib⟩ := isOpen_induced_iff.mp (t'.isLocallyConstant.isOpen_fiber (t' ⟨z, hz⟩))
    have hzW : z ∈ W := by
      have h1 : (⟨z, hz⟩ : ↥U) ∈ (Subtype.val ⁻¹' W : Set ↥U) := by
        rw [hWfib]; rfl
      exact h1
    have key : ∀ p : ↥U, p.1 ∈ W → t' p = t' ⟨z, hz⟩ := fun p hp => by
      have h2 : p ∈ (Subtype.val ⁻¹' W : Set ↥U) := hp
      rw [hWfib] at h2
      exact h2
    refine ⟨(⟨W ∩ (U : Set S), hW.inter U.isOpen⟩ : Opens S), homOfLE (fun _ hz => hz.2), ⟨t' ⟨z, hz⟩, LocallyConstant.ext fun w => by
      obtain ⟨h1, h2⟩ := w.2
      change t' ⟨z, hz⟩ = t' ⟨w.1, h2⟩
      exact (key ⟨w.1, h2⟩ h1).symm⟩, hzW, hz⟩
end N10
theorem const_to_lc_locallyBijective : ∀ (S : TopCat.{u}) (M : Type u), ∃ α : (Functor.const (Opens S)ᵒᵖ).obj M ⟶ lcPresheaf S M, CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology S) α ∧ CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology S) α
  := @N10.const_to_lc_locallyBijective
namespace N11
theorem sheafify_map_iso_of_locallyBijective : ∀ (S : TopCat.{u}) (M : Type u) (α : (Functor.const (Opens S)ᵒᵖ).obj M ⟶ lcPresheaf S M) [CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology S) α] [CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology S) α], IsIso ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology S) (Type u)).map α) := by
  intro S M α _ _
  exact (CategoryTheory.GrothendieckTopology.W_iff (Opens.grothendieckTopology S) α).mp (CategoryTheory.GrothendieckTopology.W_of_isLocallyBijective (Opens.grothendieckTopology S) α)
end N11
theorem sheafify_map_iso_of_locallyBijective : ∀ (S : TopCat.{u}) (M : Type u) (α : (Functor.const (Opens S)ᵒᵖ).obj M ⟶ lcPresheaf S M) [CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology S) α] [CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology S) α], IsIso ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology S) (Type u)).map α)
  := @N11.sheafify_map_iso_of_locallyBijective
namespace N9






theorem constantSheaf_obj_iso_lc : ∀ (S : TopCat.{u}) (M : Type u), Nonempty ((((constantSheaf (Opens.grothendieckTopology S) (Type u)).obj M).obj) ≅ lcPresheaf S M) := by
  intro S M
  obtain ⟨α, hI, hS⟩ := const_to_lc_locallyBijective S M
  have := hI
  have := hS
  have hφ := sheafify_map_iso_of_locallyBijective S M α
  have := hφ
  exact ⟨(CategoryTheory.sheafToPresheaf _ _).mapIso (asIso ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology S) (Type u)).map α)) ≪≫ (CategoryTheory.isoSheafify _ (lcPresheaf_isSheaf S M)).symm⟩
end N9
theorem constantSheaf_obj_iso_lc : ∀ (S : TopCat.{u}) (M : Type u), Nonempty ((((constantSheaf (Opens.grothendieckTopology S) (Type u)).obj M).obj) ≅ lcPresheaf S M)
  := @N9.constantSheaf_obj_iso_lc
namespace N3






theorem const_sections_LC : ∀ (S : TopCat.{u}) (M : Type u), ∃ e : ∀ O : Opens S, (((constantSheaf (Opens.grothendieckTopology S) (Type u)).obj M).obj).obj (Opposite.op O) ≃ LocallyConstant O M, ∀ (O O' : Opens S) (h : O' ≤ O) (s : (((constantSheaf (Opens.grothendieckTopology S) (Type u)).obj M).obj).obj (Opposite.op O)), (e O') ((((constantSheaf (Opens.grothendieckTopology S) (Type u)).obj M).obj).map (homOfLE h).op s) = LocallyConstant.comap ⟨Set.inclusion h, continuous_inclusion h⟩ (e O s) := by
  intro S M
  obtain ⟨i⟩ := constantSheaf_obj_iso_lc S M
  refine ⟨fun O => (i.app (Opposite.op O)).toEquiv, ?_⟩
  intro O O' h s
  exact congrArg (fun g => g s) (i.hom.naturality (homOfLE h).op)
end N3
theorem const_sections_LC : ∀ (S : TopCat.{u}) (M : Type u), ∃ e : ∀ O : Opens S, (((constantSheaf (Opens.grothendieckTopology S) (Type u)).obj M).obj).obj (Opposite.op O) ≃ LocallyConstant O M, ∀ (O O' : Opens S) (h : O' ≤ O) (s : (((constantSheaf (Opens.grothendieckTopology S) (Type u)).obj M).obj).obj (Opposite.op O)), (e O') ((((constantSheaf (Opens.grothendieckTopology S) (Type u)).obj M).obj).map (homOfLE h).op s) = LocallyConstant.comap ⟨Set.inclusion h, continuous_inclusion h⟩ (e O s)
  := @N3.const_sections_LC
namespace N6
theorem restrict_LC_injective : ∀ {X : TopCat.{u}} (M : Type u) (V : Set X) (U : Opens X) (f : ContinuousMap ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U)), (∀ x, f x = ⟨⟨x.1.1, subset_closure x.1.2⟩, x.2⟩) → Function.Injective (LocallyConstant.comap f : LocallyConstant ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U) M → LocallyConstant ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) M) := by
  intro X M V U f hf
  have key : ∀ (y : ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U)) (N : Set ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U)), IsOpen N → y ∈ N → ∃ x : ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U), f x ∈ N := by
    intro y N hN hyN
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hN
    obtain ⟨t', ht', rfl⟩ := isOpen_induced_iff.1 ht
    obtain ⟨v, ⟨⟨hvt, hvU⟩, hvV⟩⟩ := mem_closure_iff.1 y.1.2 (t' ∩ (U : Set X)) (ht'.inter U.isOpen) ⟨hyN, y.2⟩
    refine ⟨⟨⟨v, hvV⟩, hvU⟩, ?_⟩
    rw [hf]
    exact hvt
  intro g1 g2 h
  ext y
  have o1 : IsOpen (⇑g1 ⁻¹' {g1 y}) := g1.isLocallyConstant _
  have o2 : IsOpen (⇑g2 ⁻¹' {g2 y}) := g2.isLocallyConstant _
  obtain ⟨x, hx⟩ := key y _ (o1.inter o2) ⟨rfl, rfl⟩
  have e1 : g1 (f x) = g1 y := hx.1
  have e2 : g2 (f x) = g2 y := hx.2
  have e3 : g1 (f x) = g2 (f x) := congrArg (fun k => k x) h
  exact e1.symm.trans (e3.trans e2)
end N6
theorem restrict_LC_injective : ∀ {X : TopCat.{u}} (M : Type u) (V : Set X) (U : Opens X) (f : ContinuousMap ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U)), (∀ x, f x = ⟨⟨x.1.1, subset_closure x.1.2⟩, x.2⟩) → Function.Injective (LocallyConstant.comap f : LocallyConstant ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U) M → LocallyConstant ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) M)
  := @N6.restrict_LC_injective
namespace N7
theorem restrict_LC_surjective : ∀ {X : TopCat.{u}} (M : Type u) (V : Set X), (∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V)) → ∀ (U : Opens X) (f : ContinuousMap ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U)), (∀ x, f x = ⟨⟨x.1.1, subset_closure x.1.2⟩, x.2⟩) → Function.Surjective (LocallyConstant.comap f : LocallyConstant ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U) M → LocallyConstant ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) M) := by
  intro X M V hV U f hf k
  have K1 : ∀ (W : Set X), W ⊆ (U : Set X) → IsPreconnected (W ∩ V) → ∀ a b : ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U), a.1.1 ∈ W → b.1.1 ∈ W → k a = k b := by
    intro W hWU hWp a b ha hb
    have hind : IsInducing (fun x : ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) => x.1.1) := IsInducing.subtypeVal.comp IsInducing.subtypeVal
    have himg : (fun x : ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) => x.1.1) '' ((fun x : ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) => x.1.1) ⁻¹' W) = W ∩ V := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, x.1.2⟩
      · rintro ⟨hyW, hyV⟩
        exact ⟨⟨⟨y, hyV⟩, hWU hyW⟩, hyW, rfl⟩
    have hT : IsPreconnected ((fun x : ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) => x.1.1) ⁻¹' W) := by
      rw [← hind.isPreconnected_image, himg]
      exact hWp
    exact IsLocallyConstant.apply_eq_of_isPreconnected k.isLocallyConstant hT ha hb
  have hW : ∀ e : ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U), ∃ W : Set X, IsOpen W ∧ e.1.1 ∈ W ∧ W ⊆ (U : Set X) ∧ IsPreconnected (W ∩ V) := by
    intro e
    obtain ⟨W, hWo, hWe, hWN, hWp⟩ := hV e.1.1 e.1.2 (U : Set X) (U.isOpen.mem_nhds e.2)
    exact ⟨W, hWo, hWe, hWN, hWp⟩
  choose W hWo hWe hWU hWp using hW
  have hz : ∀ e : ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U), ∃ z : ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U), z.1.1 ∈ W e := by
    intro e
    obtain ⟨v, hvW, hvV⟩ := mem_closure_iff.1 e.1.2 (W e) (hWo e) (hWe e)
    exact ⟨⟨⟨v, hvV⟩, hWU e hvW⟩, hvW⟩
  choose z hzW using hz
  have hgloc : IsLocallyConstant (fun e : ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U) => k (z e)) := by
    intro s
    rw [isOpen_iff_forall_mem_open]
    intro e he
    refine ⟨(fun e' : ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U) => e'.1.1) ⁻¹' W e, ?_, ?_, hWe e⟩
    · intro e' he'
      have hkk : k (z e') = k (z e) := by
        obtain ⟨v, ⟨hvWe, hvWe'⟩, hvV⟩ := mem_closure_iff.1 e'.1.2 (W e ∩ W e') ((hWo e).inter (hWo e')) ⟨he', hWe e'⟩
        have k1 := K1 (W e) (hWU e) (hWp e) (z e) ⟨⟨v, hvV⟩, hWU e hvWe⟩ (hzW e) hvWe
        have k2 := K1 (W e') (hWU e') (hWp e') ⟨⟨v, hvV⟩, hWU e hvWe⟩ (z e') hvWe' (hzW e')
        exact (k1.trans k2).symm
      show k (z e') ∈ s
      rw [hkk]
      exact he
    · exact IsOpen.preimage (continuous_subtype_val.comp continuous_subtype_val) (hWo e)
  refine ⟨⟨fun e => k (z e), hgloc⟩, ?_⟩
  ext x
  have hmem : x.1.1 ∈ W (f x) := by
    have h1 := hWe (f x)
    rw [show (f x).1.1 = x.1.1 from congrArg (fun p => p.1.1) (hf x)] at h1
    exact h1
  exact K1 (W (f x)) (hWU (f x)) (hWp (f x)) (z (f x)) x (hzW (f x)) hmem
end N7
theorem restrict_LC_surjective : ∀ {X : TopCat.{u}} (M : Type u) (V : Set X), (∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V)) → ∀ (U : Opens X) (f : ContinuousMap ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U)), (∀ x, f x = ⟨⟨x.1.1, subset_closure x.1.2⟩, x.2⟩) → Function.Surjective (LocallyConstant.comap f : LocallyConstant ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U) M → LocallyConstant ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) M)
  := @N7.restrict_LC_surjective
namespace N4






theorem restriction_LC_bijective : ∀ {X : TopCat.{u}} (M : Type u) (V : Set X), (∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V)) → ∃ r : ∀ U : Opens X, LocallyConstant ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U) M → LocallyConstant ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) M, ∀ U : Opens X, (∀ g x, r U g x = g ⟨⟨x.1.1, subset_closure x.1.2⟩, x.2⟩) ∧ Function.Bijective (r U) := by
  intro X M V hV
  have hf : ∀ U : Opens X, ∃ f : ContinuousMap ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U), ∀ x, f x = ⟨⟨x.1.1, subset_closure x.1.2⟩, x.2⟩ := by
    intro U
    exact ⟨⟨fun x => ⟨⟨x.1.1, subset_closure x.1.2⟩, x.2⟩, Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun x => subset_closure x.1.2)) (fun x => x.2)⟩, fun x => rfl⟩
  choose f hf using hf
  exact ⟨fun U g => LocallyConstant.comap (f U) g, fun U => ⟨fun g x => congrArg g (hf U x), restrict_LC_injective M V U (f U) (hf U), restrict_LC_surjective M V hV U (f U) (hf U)⟩⟩
end N4
theorem restriction_LC_bijective : ∀ {X : TopCat.{u}} (M : Type u) (V : Set X), (∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V)) → ∃ r : ∀ U : Opens X, LocallyConstant ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj U) M → LocallyConstant ↥((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj U) M, ∀ U : Opens X, (∀ g x, r U g x = g ⟨⟨x.1.1, subset_closure x.1.2⟩, x.2⟩) ∧ Function.Bijective (r U)
  := @N4.restriction_LC_bijective
namespace N5
theorem sheaf_morphism_of_natural : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf (Type u) X) (θ : ∀ U : (Opens X)ᵒᵖ, F.obj.obj U → G.obj.obj U), (∀ (U U' : (Opens X)ᵒᵖ) (i : U ⟶ U') (s : F.obj.obj U), G.obj.map i (θ U s) = θ U' (F.obj.map i s)) → ∃ φ : F ⟶ G, ∀ (U : (Opens X)ᵒᵖ) (s : F.obj.obj U), φ.hom.app U s = θ U s := by
  intro X F G θ hθ
  refine ⟨ObjectProperty.homMk
    { app := fun U => TypeCat.ofHom (θ U)
      naturality := fun U U' i => by
        ext s
        exact (hθ U U' i s).symm }, fun U s => rfl⟩
end N5
theorem sheaf_morphism_of_natural : ∀ {X : TopCat.{u}} (F G : TopCat.Sheaf (Type u) X) (θ : ∀ U : (Opens X)ᵒᵖ, F.obj.obj U → G.obj.obj U), (∀ (U U' : (Opens X)ᵒᵖ) (i : U ⟶ U') (s : F.obj.obj U), G.obj.map i (θ U s) = θ U' (F.obj.map i s)) → ∃ φ : F ⟶ G, ∀ (U : (Opens X)ᵒᵖ) (s : F.obj.obj U), φ.hom.app U s = θ U s
  := @N5.sheaf_morphism_of_natural
namespace N2









theorem restriction_bijective : ∀ {X : TopCat.{u}} (M : Type u) (V : Set X), (∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V)) → ∃ φ : (TopCat.Sheaf.pushforward (Type u) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of (closure V))) (Type u)).obj M) ⟶ (TopCat.Sheaf.pushforward (Type u) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of V)) (Type u)).obj M), ∀ U : (Opens X)ᵒᵖ, Function.Bijective (φ.hom.app U) := by
  intro X M V hV
  obtain ⟨eA, heA⟩ := const_sections_LC (TopCat.of (closure V)) M
  obtain ⟨eV, heV⟩ := const_sections_LC (TopCat.of V) M
  set fA : TopCat.of (closure V) ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hfA
  set fV : TopCat.of V ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hfV
  set F := (TopCat.Sheaf.pushforward (Type u) fA).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of (closure V))) (Type u)).obj M) with hF
  set G := (TopCat.Sheaf.pushforward (Type u) fV).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of V)) (Type u)).obj M) with hG
  obtain ⟨r, hr⟩ := restriction_LC_bijective M V hV
  let θ : ∀ U : (Opens X)ᵒᵖ, F.obj.obj U → G.obj.obj U := fun U s => (eV ((Opens.map fV).obj U.unop)).symm (r U.unop (eA ((Opens.map fA).obj U.unop) s))
  have hθe : ∀ (U : (Opens X)ᵒᵖ) (t : F.obj.obj U), eV ((Opens.map fV).obj U.unop) (θ U t) = r U.unop (eA ((Opens.map fA).obj U.unop) t) := fun U t => Equiv.apply_symm_apply _ _
  have nat : ∀ (U U' : (Opens X)ᵒᵖ) (i : U ⟶ U') (s : F.obj.obj U), G.obj.map i (θ U s) = θ U' (F.obj.map i s) := by
    intro U U' i s
    apply (eV ((Opens.map fV).obj U'.unop)).injective
    have hleV := leOfHom ((Opens.map fV).map i.unop)
    have hleA := leOfHom ((Opens.map fA).map i.unop)
    refine (heV _ _ hleV (θ U s)).trans ?_
    rw [hθe U s, hθe U' (F.obj.map i s)]
    rw [show eA ((Opens.map fA).obj U'.unop) (F.obj.map i s) = LocallyConstant.comap ⟨Set.inclusion hleA, continuous_inclusion hleA⟩ (eA ((Opens.map fA).obj U.unop) s) from heA _ _ hleA s]
    ext x
    exact ((hr U.unop).1 _ _).trans (((hr U'.unop).1 (LocallyConstant.comap ⟨Set.inclusion hleA, continuous_inclusion hleA⟩ (eA ((Opens.map fA).obj U.unop) s)) x).symm)
  obtain ⟨φ, hφ⟩ := sheaf_morphism_of_natural F G θ nat
  refine ⟨φ, fun U => ?_⟩
  have hbU : Function.Bijective (θ U) := ((eV _).symm.bijective).comp ((hr U.unop).2.comp (eA _).bijective)
  have h3 : (ConcreteCategory.hom (φ.hom.app U) : F.obj.obj U → G.obj.obj U) = θ U := funext (hφ U)
  rw [h3]
  exact hbU
end N2
theorem restriction_bijective : ∀ {X : TopCat.{u}} (M : Type u) (V : Set X), (∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V)) → ∃ φ : (TopCat.Sheaf.pushforward (Type u) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of (closure V))) (Type u)).obj M) ⟶ (TopCat.Sheaf.pushforward (Type u) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of V)) (Type u)).obj M), ∀ U : (Opens X)ᵒᵖ, Function.Bijective (φ.hom.app U)
  := @N2.restriction_bijective
namespace N0






theorem pushforward_constantSheaf_closure_iso : ∀ {X : TopCat.{u}} (M : Type u) (V : Set X), (∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V)) → Nonempty ((TopCat.Sheaf.pushforward (Type u) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of V)) (Type u)).obj M) ≅ (TopCat.Sheaf.pushforward (Type u) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of (closure V))) (Type u)).obj M)) := by
  intro X M V hV
  obtain ⟨φ, hφ⟩ := restriction_bijective M V hV
  haveI : IsIso φ := sheaf_iso_of_bijective _ _ φ hφ
  exact ⟨(asIso φ).symm⟩
end N0
theorem pushforward_constantSheaf_closure_iso : ∀ {X : TopCat.{u}} (M : Type u) (V : Set X), (∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V)) → Nonempty ((TopCat.Sheaf.pushforward (Type u) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of V)) (Type u)).obj M) ≅ (TopCat.Sheaf.pushforward (Type u) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of (closure V))) (Type u)).obj M))
  := @N0.pushforward_constantSheaf_closure_iso
#print axioms pushforward_constantSheaf_closure_iso
