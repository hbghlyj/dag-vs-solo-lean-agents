import Mathlib

/-! Second target (B: the pushforward of the constant sheaf on V is the pushforward of the constant sheaf on closure V, under a local preconnectedness hypothesis), solo run BS1 (platform v7.1, xhigh), with an informal proof in the prompt.
    Checked on AXLE (Lean 4.36.0 with Mathlib); AXLE adds only the `import Mathlib` line above. -/

open CategoryTheory TopologicalSpace Topology

universe u v w x

namespace N0
theorem lc_const_on {X : TopCat.{u}} {V W O : Set X} (hO : O ⊆ W)
    (hpc : IsPreconnected (O ∩ V)) {M : Type u}
    (g : {v : V // (v : X) ∈ W} → M) (hg : IsLocallyConstant g)
    (v w : {v : V // (v : X) ∈ W}) (hv : (v.1 : X) ∈ O) (hw : (w.1 : X) ∈ O) :
    g v = g w := by
  let T : Set {v : V // (v : X) ∈ W} := {u | (u.1 : X) ∈ O}
  have hind : Topology.IsInducing (fun u : {v : V // (v : X) ∈ W} => (u.1 : X)) :=
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).isInducing
  have himg : (fun u : {v : V // (v : X) ∈ W} => (u.1 : X)) '' T = O ∩ V := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, u.1.2⟩
    · rintro ⟨hxO, hxV⟩
      exact ⟨⟨⟨x, hxV⟩, hO hxO⟩, hxO, rfl⟩
  have hT : IsPreconnected T := by
    rw [← hind.isPreconnected_image, himg]
    exact hpc
  exact IsLocallyConstant.apply_eq_of_isPreconnected hg hT hv hw

def ιW {X : TopCat.{u}} (V W : Set X) : {v : V // (v : X) ∈ W} → {a : closure V // (a : X) ∈ W} :=
  fun v => ⟨⟨v.1.1, subset_closure v.1.2⟩, v.2⟩

theorem ιW_continuous {X : TopCat.{u}} (V W : Set X) : Continuous (ιW V W) := by
  have h1 : Continuous (fun v : {v : V // (v : X) ∈ W} => (⟨v.1.1, subset_closure v.1.2⟩ : closure V)) :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun v => subset_closure v.1.2)
  exact Continuous.subtype_mk h1 (fun v => v.2)

theorem lc_res_bij {X : TopCat.{u}} (M : Type u) (V : Set X)
    (h : ∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V))
    (W : Set X) (hW : IsOpen W) :
    Function.Bijective (fun (f : {f : {a : closure V // (a : X) ∈ W} → M // IsLocallyConstant f}) =>
      (⟨f.1 ∘ ιW V W, f.2.comp_continuous (ιW_continuous V W)⟩ :
        {g : {v : V // (v : X) ∈ W} → M // IsLocallyConstant g})) := by
  classical
  have hdense : ∀ (O : Set {a : closure V // (a : X) ∈ W}), IsOpen O → ∀ a ∈ O, ∃ v, ιW V W v ∈ O := by
    intro O hO a ha
    have hind : Topology.IsInducing (fun b : {a : closure V // (a : X) ∈ W} => (b.1.1 : X)) :=
      (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).isInducing
    obtain ⟨t, ht, rfl⟩ := hind.isOpen_iff.mp hO
    obtain ⟨y, ⟨⟨hyt, hyW⟩, hyV⟩⟩ := mem_closure_iff.mp a.1.2 (t ∩ W) (ht.inter hW) ⟨ha, a.2⟩
    exact ⟨⟨⟨y, hyV⟩, hyW⟩, hyt⟩
  constructor
  · intro f1 f2 hf
    apply Subtype.ext
    funext a
    by_contra hne
    have hD : IsOpen {b : {a : closure V // (a : X) ∈ W} | f1.1 b ≠ f2.1 b} := by
      rw [isOpen_iff_mem_nhds]
      intro b hb
      have e1 := (IsLocallyConstant.iff_eventually_eq _).mp f1.2 b
      have e2 := (IsLocallyConstant.iff_eventually_eq _).mp f2.2 b
      filter_upwards [e1, e2] with c hc1 hc2
      show f1.1 c ≠ f2.1 c
      rw [hc1, hc2]
      exact hb
    obtain ⟨v, hv⟩ := hdense _ hD a hne
    have hEq := congrFun (congrArg Subtype.val hf) v
    exact hv hEq
  · intro g
    have hex : ∀ a : {a : closure V // (a : X) ∈ W}, ∃ (v : {v : V // (v : X) ∈ W}) (O : Set X),
        IsOpen O ∧ (a.1 : X) ∈ O ∧ O ⊆ W ∧ IsPreconnected (O ∩ V) ∧ (v.1 : X) ∈ O := by
      intro a
      obtain ⟨O, hOo, haO, hOW, hpc⟩ := h (a.1 : X) a.1.2 W (hW.mem_nhds a.2)
      obtain ⟨y, hyO, hyV⟩ := mem_closure_iff.mp a.1.2 O hOo haO
      exact ⟨⟨⟨y, hyV⟩, hOW hyO⟩, O, hOo, haO, hOW, hpc, hyO⟩
    choose vf Of hOf using hex
    let f : {a : closure V // (a : X) ∈ W} → M := fun a => g.1 (vf a)
    have hcont : Continuous (fun b : {a : closure V // (a : X) ∈ W} => (b.1 : X)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hfLC : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro a
      have hT : (fun b : {a : closure V // (a : X) ∈ W} => (b.1 : X)) ⁻¹' Of a ∈ 𝓝 a :=
        (hcont.continuousAt (x := a)).preimage_mem_nhds ((hOf a).1.mem_nhds (hOf a).2.1)
      filter_upwards [hT] with b hb
      obtain ⟨y, ⟨⟨hyA, hyB⟩, hyV⟩⟩ :=
        mem_closure_iff.mp b.1.2 (Of a ∩ Of b) ((hOf a).1.inter (hOf b).1) ⟨hb, (hOf b).2.1⟩
      have hyW : (y : X) ∈ W := (hOf a).2.2.1 hyA
      have e1 : g.1 (vf b) = g.1 ⟨⟨y, hyV⟩, hyW⟩ :=
        lc_const_on (hOf b).2.2.1 (hOf b).2.2.2.1 g.1 g.2 (vf b) ⟨⟨y, hyV⟩, hyW⟩
          (hOf b).2.2.2.2 hyB
      have e2 : g.1 (vf a) = g.1 ⟨⟨y, hyV⟩, hyW⟩ :=
        lc_const_on (hOf a).2.2.1 (hOf a).2.2.2.1 g.1 g.2 (vf a) ⟨⟨y, hyV⟩, hyW⟩
          (hOf a).2.2.2.2 hyA
      show g.1 (vf b) = g.1 (vf a)
      rw [e1, e2]
    refine ⟨⟨f, hfLC⟩, Subtype.ext ?_⟩
    funext v
    show g.1 (vf (ιW V W v)) = g.1 v
    obtain ⟨_, h2, h3, h4, h5⟩ := hOf (ιW V W v)
    exact lc_const_on h3 h4 g.1 g.2 (vf (ιW V W v)) v h5 h2

/-- Locally constant functions to `M` on opens of `S`, as a local predicate. -/
def lcPred (S : TopCat.{u}) (M : Type u) : TopCat.LocalPredicate (fun _ : S => M) where
  pred {U} f := IsLocallyConstant f
  res {U V} i f hf := by
    exact hf.comp_continuous (Continuous.subtype_mk continuous_subtype_val _)
  locality {U} f hloc := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨V, hxV, i, hpred⟩ := hloc x
    have hpred' : IsLocallyConstant (fun z => f (i z)) := hpred
    rw [IsLocallyConstant.iff_exists_open] at hpred'
    obtain ⟨O, hO, hxO, hconst⟩ := hpred' ⟨x.1, hxV⟩
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hO
    refine ⟨Subtype.val ⁻¹' (t ∩ (V : Set S)), (ht.inter V.isOpen).preimage continuous_subtype_val,
      ⟨hxO, hxV⟩, ?_⟩
    intro y hy
    exact hconst ⟨y.1, hy.2⟩ hy.1

/-- The sheaf of locally constant functions with values in `M`. -/
def lcSheaf (S : TopCat.{u}) (M : Type u) : TopCat.Sheaf (Type u) S :=
  TopCat.subsheafToTypes (lcPred S M)

/-- The unit: constant functions give locally constant functions. -/
def constToLC (S : TopCat.{u}) (M : Type u) :
    (Functor.const (Opens S)ᵒᵖ).obj M ⟶ (lcSheaf S M).obj where
  app U := TypeCat.ofHom (fun m => ⟨fun _ => m, IsLocallyConstant.of_constant _ (fun _ _ => rfl)⟩)
  naturality U V i := by
    ext m
    rfl

theorem constToLC_injective (S : TopCat.{u}) (M : Type u) :
    CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology S) (constToLC S M) := by
  refine ⟨fun {X} x y hxy => ?_⟩
  rw [Opens.mem_grothendieckTopology S]
  intro p hp
  have hxy' : x = y := congrArg (fun z => z.1 ⟨p, hp⟩) hxy
  exact ⟨X.unop, 𝟙 _, hxy', hp⟩

theorem constToLC_surjective (S : TopCat.{u}) (M : Type u) :
    CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology S) (constToLC S M) := by
  refine ⟨fun {U} s => ?_⟩
  rw [Opens.mem_grothendieckTopology S]
  intro p hp
  have hloc : IsLocallyConstant s.1 := s.2
  rw [IsLocallyConstant.iff_exists_open] at hloc
  obtain ⟨O, hO, hpO, hconst⟩ := hloc ⟨p, hp⟩
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hO
  refine ⟨⟨t ∩ (U : Set S), ht.inter U.isOpen⟩, homOfLE (fun x hx => hx.2), ?_, ⟨hpO, hp⟩⟩
  refine ⟨s.1 ⟨p, hp⟩, ?_⟩
  apply Subtype.ext
  funext x
  exact (hconst ⟨x.1, x.2.2⟩ x.2.1).symm

/-- The constant sheaf on `S` is the sheaf of locally constant functions (as presheaves). -/
noncomputable def ℓIsoLC (S : TopCat.{u}) (M : Type u) :
    ((constantSheaf (Opens.grothendieckTopology S) (Type u)).obj M).obj ≅ (lcSheaf S M).obj := by
  haveI := constToLC_injective S M
  haveI := constToLC_surjective S M
  have hW : (Opens.grothendieckTopology S).W (constToLC S M) :=
    CategoryTheory.GrothendieckTopology.W_of_isLocallyBijective _ _
  have hI := (CategoryTheory.GrothendieckTopology.W_iff (Opens.grothendieckTopology S) _).mp hW
  haveI := hI
  exact asIso ((sheafToPresheaf _ _).map ((presheafToSheaf (Opens.grothendieckTopology S) (Type u)).map
      (constToLC S M))) ≪≫
    (CategoryTheory.isoSheafify (Opens.grothendieckTopology S) (lcSheaf S M).property).symm

/-- Restriction of locally constant functions from `closure V` to `V`, natural in the open `W`. -/
noncomputable def lcRestrictIso {X : TopCat.{u}} (M : Type u) (V : Set X)
    (h : ∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V)) :
    ((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).op ⋙
        (lcSheaf (TopCat.of (closure V)) M).obj) ≅
      ((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).op ⋙
        (lcSheaf (TopCat.of V) M).obj) :=
  NatIso.ofComponents (fun W => Equiv.toIso (Equiv.ofBijective _ (lc_res_bij M V h W.unop W.unop.isOpen)))
    (fun {W W'} i => by
      ext f
      rfl)

theorem pushforward_constantSheaf_closure_iso : ∀ {X : TopCat.{u}} (M : Type u) (V : Set X), (∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V)) → Nonempty ((TopCat.Sheaf.pushforward (Type u) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of V)) (Type u)).obj M) ≅ (TopCat.Sheaf.pushforward (Type u) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of (closure V))) (Type u)).obj M)) := by
  intro X M V h
  refine ⟨(CategoryTheory.fullyFaithfulSheafToPresheaf _ _).preimageIso ?_⟩
  exact (Functor.isoWhiskerLeft ((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).op) (ℓIsoLC (TopCat.of V) M)) ≪≫
    (lcRestrictIso M V h).symm ≪≫
    (Functor.isoWhiskerLeft ((Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).op) (ℓIsoLC (TopCat.of (closure V)) M)).symm
end N0
theorem pushforward_constantSheaf_closure_iso : ∀ {X : TopCat.{u}} (M : Type u) (V : Set X), (∀ x ∈ closure V, ∀ N ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ V)) → Nonempty ((TopCat.Sheaf.pushforward (Type u) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of V)) (Type u)).obj M) ≅ (TopCat.Sheaf.pushforward (Type u) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (closure V) ⟶ X)).obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of (closure V))) (Type u)).obj M))
  := @N0.pushforward_constantSheaf_closure_iso
#print axioms pushforward_constantSheaf_closure_iso
