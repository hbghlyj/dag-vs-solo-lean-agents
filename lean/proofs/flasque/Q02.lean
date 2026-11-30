import Mathlib

/-! Flasque target (flasque sheaves on a compact space are acyclic), team run Q02 (platform v9.2, 4 Haiku workers, medium effort).
    Assembled by the platform from the verified nodes; checked on AXLE (Lean 4.36.0 with Mathlib); AXLE adds only the `import Mathlib` line above. -/

open CategoryTheory Limits TopologicalSpace Opposite

universe u v w x

namespace N15
theorem fs_ax_loc : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → ∀ (q : S.X₃.obj.obj (Opposite.op ⊤)) (x : M), ∃ (V : Opens M), x ∈ V ∧ ∃ (t : S.X₂.obj.obj (Opposite.op V)), (S.g.hom.app (Opposite.op V)) t = S.X₃.obj.map (CategoryTheory.homOfLE (le_top : V ≤ ⊤)).op q := by
  intro M S hS q x
  have hloc : CategoryTheory.Sheaf.IsLocallySurjective S.g :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} S.g).mpr hS.epi_g
  have hmem := (hloc : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology M) S.g.hom).imageSieve_mem q
  obtain ⟨V, f, ⟨t, ht⟩, hxV⟩ := (Opens.mem_grothendieckTopology M).mp hmem x (show x ∈ (⊤ : Opens M) from trivial)
  exact ⟨V, hxV, t, ht⟩
end N15
theorem fs_ax_loc : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → ∀ (q : S.X₃.obj.obj (Opposite.op ⊤)) (x : M), ∃ (V : Opens M), x ∈ V ∧ ∃ (t : S.X₂.obj.obj (Opposite.op V)), (S.g.hom.app (Opposite.op V)) t = S.X₃.obj.map (CategoryTheory.homOfLE (le_top : V ≤ ⊤)).op q
  := @N15.fs_ax_loc
namespace N12
theorem ker_sections : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → ∀ (N : Opens M) (y : S.X₂.obj.obj (Opposite.op N)), S.g.hom.app (Opposite.op N) y = 0 → ∃ z : S.X₁.obj.obj (Opposite.op N), S.f.hom.app (Opposite.op N) z = y := by
  intro M S hS N y hy
  have hk := hS.fIsKernel
  have hk2 := CategoryTheory.Limits.KernelFork.mapIsLimit _ hk (CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology M) AddCommGrpCat.{u})
  have hk3 := CategoryTheory.Limits.KernelFork.mapIsLimit _ hk2 ((CategoryTheory.evaluation _ _).obj (Opposite.op N))
  let k : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ S.X₂.obj.obj (Opposite.op N) := AddCommGrpCat.ofHom ((zmultiplesHom _ y).comp AddEquiv.ulift.toAddMonoidHom)
  have hkc : k ≫ S.g.hom.app (Opposite.op N) = 0 := by
    apply ConcreteCategory.hom_ext
    rintro ⟨n⟩
    change (S.g.hom.app (Opposite.op N)) (n • y) = 0
    rw [map_zsmul, hy, smul_zero]
  obtain ⟨L, hL⟩ := CategoryTheory.Limits.KernelFork.IsLimit.lift' hk3 k hkc
  have h1 := ConcreteCategory.congr_hom hL (ULift.up 1)
  have h2 : (S.f.hom.app (Opposite.op N)) ((ConcreteCategory.hom L) (ULift.up 1)) = (ConcreteCategory.hom k) (ULift.up 1) := h1
  refine ⟨L (ULift.up 1), ?_⟩
  rw [h2]
  change (zmultiplesHom _ y) (1 : ℤ) = y
  rw [zmultiplesHom_apply, one_zsmul]
end N12
theorem ker_sections : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → ∀ (N : Opens M) (y : S.X₂.obj.obj (Opposite.op N)), S.g.hom.app (Opposite.op N) y = 0 → ∃ z : S.X₁.obj.obj (Opposite.op N), S.f.hom.app (Opposite.op N) z = y
  := @N12.ker_sections
namespace N16
theorem fs_ax_ker : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → ∀ (U : Opens M) (d : S.X₂.obj.obj (Opposite.op U)), (S.g.hom.app (Opposite.op U)) d = 0 → ∃ f : S.X₁.obj.obj (Opposite.op U), (S.f.hom.app (Opposite.op U)) f = d := by
  intro M S hS U d hd
  exact ker_sections M S hS U d hd
end N16
theorem fs_ax_ker : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → ∀ (U : Opens M) (d : S.X₂.obj.obj (Opposite.op U)), (S.g.hom.app (Opposite.op U)) d = 0 → ∃ f : S.X₁.obj.obj (Opposite.op U), (S.f.hom.app (Opposite.op U)) f = d
  := @N16.fs_ax_ker
namespace N17

theorem fs_ax_comp : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → ∀ (U : Opens M) (f : S.X₁.obj.obj (Opposite.op U)), (S.g.hom.app (Opposite.op U)) ((S.f.hom.app (Opposite.op U)) f) = 0 := by
  intro M S hS U f
  have h : (S.f ≫ S.g).hom.app (Opposite.op U) f = 0 := by
    rw [S.zero]
    rfl
  exact h
end N17
theorem fs_ax_comp : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → ∀ (U : Opens M) (f : S.X₁.obj.obj (Opposite.op U)), (S.g.hom.app (Opposite.op U)) ((S.f.hom.app (Opposite.op U)) f) = 0
  := @N17.fs_ax_comp
namespace N18
theorem fs_ax_flasque : ∀ (M : TopCat.{u}) (F : TopCat.Sheaf AddCommGrpCat.{u} M), F.IsFlasque → ∀ (V W : Opens M) (h : W ≤ V) (a : F.obj.obj (Opposite.op W)), ∃ b : F.obj.obj (Opposite.op V), (F.obj.map (CategoryTheory.homOfLE h).op) b = a := by
  intro M F hF V W h a
  have hfl : TopCat.Presheaf.IsFlasque F.obj := hF
  exact (AddCommGrpCat.epi_iff_surjective _).mp (TopCat.Presheaf.IsFlasque.epi (F := F.obj) (CategoryTheory.homOfLE h).op) a
end N18
theorem fs_ax_flasque : ∀ (M : TopCat.{u}) (F : TopCat.Sheaf AddCommGrpCat.{u} M), F.IsFlasque → ∀ (V W : Opens M) (h : W ≤ V) (a : F.obj.obj (Opposite.op W)), ∃ b : F.obj.obj (Opposite.op V), (F.obj.map (CategoryTheory.homOfLE h).op) b = a
  := @N18.fs_ax_flasque
namespace N19
theorem fs_ax_glue : ∀ (M : TopCat.{u}) (T : TopCat.Sheaf AddCommGrpCat.{u} M) (ι : Type v) (W : ι → Opens M) (s : ∀ i, T.obj.obj (Opposite.op (W i))), (∀ i j (V' : Opens M) (h1 : V' ≤ W i) (h2 : V' ≤ W j), T.obj.map (CategoryTheory.homOfLE h1).op (s i) = T.obj.map (CategoryTheory.homOfLE h2).op (s j)) → ∃ t : T.obj.obj (Opposite.op (⨆ i, W i)), ∀ i, T.obj.map (CategoryTheory.homOfLE (le_iSup W i)).op t = s i := by
  intro M T ι W s hs
  obtain ⟨g, hg, _⟩ := TopCat.Sheaf.existsUnique_gluing' T W (⨆ i, W i) (fun i => CategoryTheory.homOfLE (le_iSup W i)) le_rfl s (fun i j => hs i j (W i ⊓ W j) inf_le_left inf_le_right)
  exact ⟨g, hg⟩
end N19
theorem fs_ax_glue : ∀ (M : TopCat.{u}) (T : TopCat.Sheaf AddCommGrpCat.{u} M) (ι : Type v) (W : ι → Opens M) (s : ∀ i, T.obj.obj (Opposite.op (W i))), (∀ i j (V' : Opens M) (h1 : V' ≤ W i) (h2 : V' ≤ W j), T.obj.map (CategoryTheory.homOfLE h1).op (s i) = T.obj.map (CategoryTheory.homOfLE h2).op (s j)) → ∃ t : T.obj.obj (Opposite.op (⨆ i, W i)), ∀ i, T.obj.map (CategoryTheory.homOfLE (le_iSup W i)).op t = s i
  := @N19.fs_ax_glue
namespace N20
theorem fs_ax_sep : ∀ (M : TopCat.{u}) (T : TopCat.Sheaf AddCommGrpCat.{u} M) (U : Opens M) (ι : Type v) (W : ι → Opens M), ∀ (hW : ∀ i, W i ≤ U), (∀ x : M, x ∈ U → ∃ i, x ∈ W i) → ∀ (a b : T.obj.obj (Opposite.op U)), (∀ i, T.obj.map (CategoryTheory.homOfLE (hW i)).op a = T.obj.map (CategoryTheory.homOfLE (hW i)).op b) → a = b := by
  intro M T U ι W hW hcov a b hab
  have hcover : U ≤ ⨆ i, W i := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov x hx
    exact (le_iSup W i) hi
  exact TopCat.Sheaf.eq_of_locally_eq' T W U (fun i => CategoryTheory.homOfLE (hW i)) hcover a b hab
end N20
theorem fs_ax_sep : ∀ (M : TopCat.{u}) (T : TopCat.Sheaf AddCommGrpCat.{u} M) (U : Opens M) (ι : Type v) (W : ι → Opens M), ∀ (hW : ∀ i, W i ≤ U), (∀ x : M, x ∈ U → ∃ i, x ∈ W i) → ∀ (a b : T.obj.obj (Opposite.op U)), (∀ i, T.obj.map (CategoryTheory.homOfLE (hW i)).op a = T.obj.map (CategoryTheory.homOfLE (hW i)).op b) → a = b
  := @N20.fs_ax_sep
namespace N21
theorem fs_ax_bot : ∀ (M : TopCat.{u}) (T : TopCat.Sheaf AddCommGrpCat.{u} M), Subsingleton (T.obj.obj (Opposite.op (⊥ : Opens M))) := by
  intro M T
  refine ⟨fun a b => TopCat.Sheaf.eq_of_locally_eq' T (fun i : PEmpty.{1} => (⊥ : Opens M)) (⊥ : Opens M) (fun i => PEmpty.elim i) bot_le a b (fun i => PEmpty.elim i)⟩
end N21
theorem fs_ax_bot : ∀ (M : TopCat.{u}) (T : TopCat.Sheaf AddCommGrpCat.{u} M), Subsingleton (T.obj.obj (Opposite.op (⊥ : Opens M)))
  := @N21.fs_ax_bot
namespace N1





















theorem fs_map_map {M : TopCat.{u}} (T : TopCat.Sheaf AddCommGrpCat.{u} M) {V U Z : Opens M} (h : V ≤ U) (k : U ≤ Z) (x : T.obj.obj (Opposite.op Z)) : T.obj.map (CategoryTheory.homOfLE h).op (T.obj.map (CategoryTheory.homOfLE k).op x) = T.obj.map (CategoryTheory.homOfLE (h.trans k)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun φ => T.obj.map φ x) (Subsingleton.elim _ _)

theorem fs_nat {M : TopCat.{u}} (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)) {V U : Opens M} (h : V ≤ U) (y : S.X₂.obj.obj (Opposite.op U)) : S.X₃.obj.map (CategoryTheory.homOfLE h).op ((S.g.hom.app (Opposite.op U)) y) = (S.g.hom.app (Opposite.op V)) (S.X₂.obj.map (CategoryTheory.homOfLE h).op y) :=
  (ConcreteCategory.congr_hom (S.g.hom.naturality (CategoryTheory.homOfLE h).op) y).symm

theorem fs_natf {M : TopCat.{u}} (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)) {V U : Opens M} (h : V ≤ U) (x : S.X₁.obj.obj (Opposite.op U)) : S.X₂.obj.map (CategoryTheory.homOfLE h).op ((S.f.hom.app (Opposite.op U)) x) = (S.f.hom.app (Opposite.op V)) (S.X₁.obj.map (CategoryTheory.homOfLE h).op x) :=
  (ConcreteCategory.congr_hom (S.f.hom.naturality (CategoryTheory.homOfLE h).op) x).symm

theorem fs_agree {M : TopCat.{u}} (T : TopCat.Sheaf AddCommGrpCat.{u} M) {A B V' : Opens M} (a : T.obj.obj (Opposite.op A)) (b : T.obj.obj (Opposite.op B)) (E : T.obj.map (CategoryTheory.homOfLE (inf_le_left : A ⊓ B ≤ A)).op a = T.obj.map (CategoryTheory.homOfLE (inf_le_right : A ⊓ B ≤ B)).op b) (h1 : V' ≤ A) (h2 : V' ≤ B) : T.obj.map (CategoryTheory.homOfLE h1).op a = T.obj.map (CategoryTheory.homOfLE h2).op b := by
  have hV : V' ≤ A ⊓ B := le_inf h1 h2
  have e1 : (CategoryTheory.homOfLE h1).op = (CategoryTheory.homOfLE (inf_le_left : A ⊓ B ≤ A)).op ≫ (CategoryTheory.homOfLE hV).op := Subsingleton.elim _ _
  have e2 : (CategoryTheory.homOfLE h2).op = (CategoryTheory.homOfLE (inf_le_right : A ⊓ B ≤ B)).op ≫ (CategoryTheory.homOfLE hV).op := Subsingleton.elim _ _
  rw [e1, e2, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, E]

/-- Partial lifts of a fixed section `sq` of the right term: an open with a lift on it. -/
def fsPt {M : TopCat.{u}} (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)) (sq : S.X₃.obj.obj (Opposite.op ⊤)) : Type u :=
  Σ W : Opens M, {t : S.X₂.obj.obj (Opposite.op W) // (S.g.hom.app (Opposite.op W)) t = S.X₃.obj.map (CategoryTheory.homOfLE (le_top : W ≤ ⊤)).op sq}

/-- Extension order on partial lifts. -/
def fsRel {M : TopCat.{u}} {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)} {sq : S.X₃.obj.obj (Opposite.op ⊤)} (a b : fsPt S sq) : Prop :=
  ∃ h : a.1 ≤ b.1, S.X₂.obj.map (CategoryTheory.homOfLE h).op b.2.1 = a.2.1

theorem fsRel_trans {M : TopCat.{u}} {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)} {sq : S.X₃.obj.obj (Opposite.op ⊤)} {a b c : fsPt S sq} (h1 : fsRel a b) (h2 : fsRel b c) : fsRel a c := by
  obtain ⟨hab, eab⟩ := h1
  obtain ⟨hbc, ebc⟩ := h2
  refine ⟨hab.trans hbc, ?_⟩
  rw [← eab, ← ebc]
  exact (fs_map_map S.X₂ hab hbc c.2.1).symm

theorem fs_restr {M : TopCat.{u}} (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)) (sq : S.X₃.obj.obj (Opposite.op ⊤)) {V U : Opens M} (h : V ≤ U) (y : S.X₂.obj.obj (Opposite.op U)) (hy : (S.g.hom.app (Opposite.op U)) y = S.X₃.obj.map (CategoryTheory.homOfLE (le_top : U ≤ ⊤)).op sq) : (S.g.hom.app (Opposite.op V)) (S.X₂.obj.map (CategoryTheory.homOfLE h).op y) = S.X₃.obj.map (CategoryTheory.homOfLE (le_top : V ≤ ⊤)).op sq := by
  rw [← fs_nat S h y, hy, fs_map_map S.X₃ h le_top sq]

theorem fsRel_chain {M : TopCat.{u}} (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)) (sq : S.X₃.obj.obj (Opposite.op ⊤)) (c : Set (fsPt S sq)) (hc : IsChain (fun a b : fsPt S sq => fsRel a b) c) : ∃ ub : fsPt S sq, ∀ a ∈ c, fsRel a ub := by
  haveI := fs_ax_bot M S.X₃
  rcases c.eq_empty_or_nonempty with hcE | ⟨a0, ha0⟩
  · exact ⟨⟨⊥, ⟨0, Subsingleton.elim _ _⟩⟩, fun a ha => by simp [hcE] at ha⟩
  · let W : c → Opens M := fun i => i.1.1
    have compat : ∀ (i j : c) (V' : Opens M) (h1 : V' ≤ W i) (h2 : V' ≤ W j), S.X₂.obj.map (CategoryTheory.homOfLE h1).op i.1.2.1 = S.X₂.obj.map (CategoryTheory.homOfLE h2).op j.1.2.1 := by
      intro i j V' h1 h2
      by_cases hij : i = j
      · subst hij
        exact congrArg (fun φ => S.X₂.obj.map φ i.1.2.1) (Subsingleton.elim _ _)
      · rcases hc i.2 j.2 (fun h => hij (Subtype.ext h)) with ⟨hle, e⟩ | ⟨hle, e⟩
        · rw [← e, fs_map_map S.X₂ h1 hle j.1.2.1]
        · rw [← e, fs_map_map S.X₂ h2 hle i.1.2.1]
    obtain ⟨t, ht⟩ := fs_ax_glue M S.X₂ c W (fun i => i.1.2.1) compat
    have hpt : (S.g.hom.app (Opposite.op (⨆ i : c, W i))) t = S.X₃.obj.map (CategoryTheory.homOfLE (le_top : (⨆ i : c, W i) ≤ ⊤)).op sq := by
      refine fs_ax_sep M S.X₃ (⨆ i : c, W i) c W (fun i => le_iSup W i) ?_ _ _ ?_
      · intro x hx
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
        exact ⟨i, hi⟩
      · intro i
        rw [fs_nat S (le_iSup W i) t, ht i]
        rw [i.1.2.2, fs_map_map S.X₃ (le_iSup W i) le_top sq]
    refine ⟨⟨⨆ i : c, W i, ⟨t, hpt⟩⟩, ?_⟩
    intro a ha
    exact ⟨le_iSup W ⟨a, ha⟩, ht ⟨a, ha⟩⟩

theorem fs_top {M : TopCat.{u}} (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)) (sq : S.X₃.obj.obj (Opposite.op ⊤)) : ∃ m : fsPt S sq, ∀ a, fsRel m a → fsRel a m :=
  exists_maximal_of_chains_bounded (fun c hc => fsRel_chain S sq c hc) (fun h1 h2 => fsRel_trans h1 h2)

/-- Surjectivity of global sections when the left term is flasque. -/
theorem flasque_sections_surj : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → S.X₁.IsFlasque → Function.Surjective (S.g.hom.app (Opposite.op ⊤)) := by
  intro M S hS hF sq
  obtain ⟨m, hm⟩ := fs_top S sq
  have htop : (⊤ : Opens M) ≤ m.1 := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x : M, x ∉ m.1 := by
      by_contra hc
      push_neg at hc
      exact hne (fun y _ => hc y)
    obtain ⟨V, hxV, tV, htV⟩ := fs_ax_loc M S hS sq x
    have ht : (S.g.hom.app (Opposite.op m.1)) m.2.1 = S.X₃.obj.map (CategoryTheory.homOfLE (le_top : m.1 ≤ ⊤)).op sq := m.2.2
    have hdiff : (S.g.hom.app (Opposite.op (V ⊓ m.1))) (S.X₂.obj.map (CategoryTheory.homOfLE (inf_le_right : V ⊓ m.1 ≤ m.1)).op m.2.1 - S.X₂.obj.map (CategoryTheory.homOfLE (inf_le_left : V ⊓ m.1 ≤ V)).op tV) = 0 := by
      rw [map_sub, fs_restr S sq inf_le_right m.2.1 ht, fs_restr S sq inf_le_left tV htV, sub_self]
    obtain ⟨f, hf⟩ := fs_ax_ker M S hS (V ⊓ m.1) _ hdiff
    obtain ⟨f', hf'⟩ := fs_ax_flasque M S.X₁ hF V (V ⊓ m.1) inf_le_left f
    have hgV' : (S.g.hom.app (Opposite.op V)) (tV + (S.f.hom.app (Opposite.op V)) f') = S.X₃.obj.map (CategoryTheory.homOfLE (le_top : V ≤ ⊤)).op sq := by
      rw [map_add, fs_ax_comp M S hS V f', add_zero]
      exact htV
    have hE : S.X₂.obj.map (CategoryTheory.homOfLE (inf_le_left : V ⊓ m.1 ≤ V)).op (tV + (S.f.hom.app (Opposite.op V)) f') = S.X₂.obj.map (CategoryTheory.homOfLE (inf_le_right : V ⊓ m.1 ≤ m.1)).op m.2.1 := by
      rw [map_add, fs_natf S inf_le_left f', hf', hf, add_sub_cancel]
    obtain ⟨tV', htVd⟩ : ∃ y, y = tV + (S.f.hom.app (Opposite.op V)) f' := ⟨_, rfl⟩
    rw [← htVd] at hgV' hE
    have compat : ∀ (i j : Bool) (V' : Opens M) (h1 : V' ≤ (fun b : Bool => cond b V m.1) i) (h2 : V' ≤ (fun b : Bool => cond b V m.1) j), S.X₂.obj.map (CategoryTheory.homOfLE h1).op ((fun b : Bool => (match b with | true => tV' | false => m.2.1 : S.X₂.obj.obj (Opposite.op (cond b V m.1)))) i) = S.X₂.obj.map (CategoryTheory.homOfLE h2).op ((fun b : Bool => (match b with | true => tV' | false => m.2.1 : S.X₂.obj.obj (Opposite.op (cond b V m.1)))) j) := by
      intro i j V' h1 h2
      cases i <;> cases j
      · exact congrArg (fun φ => S.X₂.obj.map φ m.2.1) (Subsingleton.elim _ _)
      · exact (fs_agree S.X₂ tV' m.2.1 hE h2 h1).symm
      · exact fs_agree S.X₂ tV' m.2.1 hE h1 h2
      · exact congrArg (fun φ => S.X₂.obj.map φ tV') (Subsingleton.elim _ _)
    obtain ⟨t'', ht''⟩ := fs_ax_glue M S.X₂ Bool (fun b : Bool => cond b V m.1) (fun b : Bool => (match b with | true => tV' | false => m.2.1 : S.X₂.obj.obj (Opposite.op (cond b V m.1)))) compat
    have hpt'' : (S.g.hom.app (Opposite.op (⨆ b : Bool, cond b V m.1))) t'' = S.X₃.obj.map (CategoryTheory.homOfLE (le_top : (⨆ b : Bool, cond b V m.1) ≤ ⊤)).op sq := by
      refine fs_ax_sep M S.X₃ (⨆ b : Bool, cond b V m.1) Bool (fun b : Bool => cond b V m.1) (fun b => le_iSup (fun b : Bool => cond b V m.1) b) ?_ _ _ ?_
      · intro x hx
        obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hx
        exact ⟨b, hb⟩
      · intro b
        rw [fs_nat S (le_iSup (fun b : Bool => cond b V m.1) b) t'', ht'' b, fs_map_map S.X₃ (le_iSup (fun b : Bool => cond b V m.1) b) le_top sq]
        cases b
        · exact m.2.2
        · exact hgV'
    have hsup : fsRel m ⟨⨆ b : Bool, cond b V m.1, ⟨t'', hpt''⟩⟩ := ⟨le_iSup (fun b : Bool => cond b V m.1) false, ht'' false⟩
    obtain ⟨hle, _⟩ := hm _ hsup
    have hVle : V ≤ m.1 := (le_iSup (fun b : Bool => cond b V m.1) true).trans hle
    exact hx (hVle hxV)
  refine ⟨S.X₂.obj.map (CategoryTheory.homOfLE htop).op m.2.1, ?_⟩
  rw [fs_restr S sq htop m.2.1 m.2.2, Subsingleton.elim (CategoryTheory.homOfLE (le_top : (⊤ : Opens M) ≤ ⊤)).op (𝟙 _), CategoryTheory.Functor.map_id]
  rfl
end N1
theorem flasque_sections_surj : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → S.X₁.IsFlasque → Function.Surjective (S.g.hom.app (Opposite.op ⊤))
  := @N1.flasque_sections_surj
namespace N2
theorem flasque_injective_embedding : ∀ (M : TopCat.{u}) (F : TopCat.Sheaf AddCommGrpCat.{u} M), F.IsFlasque → ∃ (I Q : TopCat.Sheaf AddCommGrpCat.{u} M) (i : F ⟶ I) (p : I ⟶ Q) (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact ∧ Injective I := by
  intro M F _
  obtain ⟨P⟩ := CategoryTheory.EnoughInjectives.presentation (X := F)
  refine ⟨P.J, cokernel P.f, P.f, cokernel.π P.f, cokernel.condition P.f, ?_, P.injective⟩
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel P.f) P.mono inferInstance
end N2
theorem flasque_injective_embedding : ∀ (M : TopCat.{u}) (F : TopCat.Sheaf AddCommGrpCat.{u} M), F.IsFlasque → ∃ (I Q : TopCat.Sheaf AddCommGrpCat.{u} M) (i : F ⟶ I) (p : I ⟶ Q) (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact ∧ Injective I
  := @N2.flasque_injective_embedding
namespace N8
theorem mapDomain_comp_eq {α β γ : Type u} (f : α → β) (g : β → γ) (k : α → γ)
    (hk : ∀ x, g (f x) = k x) (v : α →₀ ℤ) :
    Finsupp.mapDomain k v = Finsupp.mapDomain g (Finsupp.mapDomain f v) := by
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext x
  exact (hk x).symm

theorem mapDomain_comm {α β γ δ : Type u} (f : α → β) (g : β → γ) (f' : α → δ) (g' : δ → γ)
    (hfg : ∀ x, g (f x) = g' (f' x)) (v : α →₀ ℤ) :
    Finsupp.mapDomain g (Finsupp.mapDomain f v) = Finsupp.mapDomain g' (Finsupp.mapDomain f' v) := by
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext x
  exact hfg x

abbrev Ix {M : TopCat.{u}} (V W : Opens M) : Type u := ULift.{u} (PLift (W ≤ V))

def mkIx {M : TopCat.{u}} {V W : Opens M} (p : W ≤ V) : Ix V W := ULift.up (PLift.up p)

noncomputable def frP (M : TopCat.{u}) (V : Opens M) : (Opens M)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj W := AddCommGrpCat.of (Ix V W.unop →₀ ℤ)
  map {W W'} f := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom
    (fun (x : Ix V W.unop) => mkIx (le_trans f.unop.le x.down.down)))
  map_id W := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro v
    exact Finsupp.mapDomain_id
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro v
    change Finsupp.mapDomain _ v = Finsupp.mapDomain _ (Finsupp.mapDomain _ v)
    exact mapDomain_comp_eq _ _ _ (by intro x; rfl) v

noncomputable def frInc (M : TopCat.{u}) (U V : Opens M) (h : V ≤ U) : frP M V ⟶ frP M U where
  app W := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom
    (fun (x : Ix V W.unop) => mkIx (x.down.down.trans h)))
  naturality {W W'} f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro v
    change Finsupp.mapDomain _ (Finsupp.mapDomain _ v) = Finsupp.mapDomain _ (Finsupp.mapDomain _ v)
    exact mapDomain_comm _ _ _ _ (by intro x; rfl) v

noncomputable def mkHom (M : TopCat.{u}) (V : Opens M) (G : TopCat.Sheaf AddCommGrpCat.{u} M)
    (s : G.obj.obj (Opposite.op V)) : frP M V ⟶ G.obj where
  app W := AddCommGrpCat.ofHom (Finsupp.linearCombination ℤ
    (fun (x : Ix V W.unop) => G.obj.map (homOfLE x.down.down).op s)).toAddMonoidHom
  naturality {W W'} f := by
    apply AddCommGrpCat.hom_ext
    refine Finsupp.addHom_ext fun x y => ?_
    change Finsupp.linearCombination ℤ (fun z : Ix V W'.unop => G.obj.map (homOfLE z.down.down).op s)
      (Finsupp.mapDomain (fun z : Ix V W.unop => mkIx (le_trans f.unop.le z.down.down)) (Finsupp.single x y))
      = G.obj.map f (Finsupp.linearCombination ℤ (fun z : Ix V W.unop => G.obj.map (homOfLE z.down.down).op s) (Finsupp.single x y))
    rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_zsmul]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

noncomputable abbrev shV (M : TopCat.{u}) (V : Opens M) : TopCat.Sheaf AddCommGrpCat.{u} M :=
  (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology M) AddCommGrpCat.{u}).obj (frP M V)

noncomputable def evalS (M : TopCat.{u}) (V : Opens M) (G : TopCat.Sheaf AddCommGrpCat.{u} M) (a : shV M V ⟶ G) :
    G.obj.obj (Opposite.op V) :=
  ((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology M) AddCommGrpCat.{u}).homEquiv
    (frP M V) G a).app (Opposite.op V) (Finsupp.single (mkIx (le_refl V)) (1 : ℤ))

theorem ext_zero_sections : ∀ (M : TopCat.{u}) (U V : Opens M) (h : V ≤ U), ∃ (A B : TopCat.Sheaf AddCommGrpCat.{u} M) (m : A ⟶ B) (eU : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} M, (B ⟶ G) → G.obj.obj (Opposite.op U)) (eV : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} M, (A ⟶ G) → G.obj.obj (Opposite.op V)), Mono m ∧ (∀ G : TopCat.Sheaf AddCommGrpCat.{u} M, Function.Surjective (eV G)) ∧ (∀ (G : TopCat.Sheaf AddCommGrpCat.{u} M) (b : B ⟶ G), eV G (m ≫ b) = G.obj.map (homOfLE h).op (eU G b)) := by
  intro M U V h
  refine ⟨shV M V, shV M U, (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology M) AddCommGrpCat.{u}).map (frInc M U V h), fun G b => evalS M U G b, fun G a => evalS M V G a, ?_, ?_, ?_⟩
  · have hm : ∀ W, Mono ((frInc M U V h).app W) := by
      intro W
      have hinj : Function.Injective (fun (x : Ix V W.unop) => mkIx (x.down.down.trans h)) := by
        intro x y _
        rcases x with ⟨⟨p⟩⟩
        rcases y with ⟨⟨q⟩⟩
        rfl
      exact (AddCommGrpCat.mono_iff_injective _).mpr (Finsupp.mapDomain_injective hinj)
    haveI : Mono (frInc M U V h) := (NatTrans.mono_iff_mono_app _).mpr hm
    exact Functor.map_mono _ _
  · intro G s
    refine ⟨((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology M) AddCommGrpCat.{u}).homEquiv (frP M V) G).symm (mkHom M V G s), ?_⟩
    have hφ := Equiv.apply_symm_apply ((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology M) AddCommGrpCat.{u}).homEquiv (frP M V) G) (mkHom M V G s)
    change ((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology M) AddCommGrpCat.{u}).homEquiv (frP M V) G (((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology M) AddCommGrpCat.{u}).homEquiv (frP M V) G).symm (mkHom M V G s))).app (Opposite.op V) (Finsupp.single (mkIx (le_refl V)) (1 : ℤ)) = s
    rw [hφ]
    change (Finsupp.linearCombination ℤ (fun (x : Ix V V) => G.obj.map (homOfLE x.down.down).op s)) (Finsupp.single (mkIx (le_refl V)) (1 : ℤ)) = s
    rw [Finsupp.linearCombination_single, one_smul]
    exact congrArg (fun φ => φ s) (G.obj.map_id (Opposite.op V))
  · intro G b
    have e : (frInc M U V h).app (Opposite.op V) (Finsupp.single (mkIx (le_refl V)) (1 : ℤ))
        = (frP M U).map (homOfLE h).op (Finsupp.single (mkIx (le_refl U)) (1 : ℤ)) := by
      change Finsupp.mapDomain _ (Finsupp.single _ _) = Finsupp.mapDomain _ (Finsupp.single _ _)
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    change ((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology M) AddCommGrpCat.{u}).homEquiv (frP M V) G ((CategoryTheory.presheafToSheaf (Opens.grothendieckTopology M) AddCommGrpCat.{u}).map (frInc M U V h) ≫ b)).app (Opposite.op V) (Finsupp.single (mkIx (le_refl V)) (1 : ℤ)) = G.obj.map (homOfLE h).op (((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology M) AddCommGrpCat.{u}).homEquiv (frP M U) G b).app (Opposite.op U) (Finsupp.single (mkIx (le_refl U)) (1 : ℤ)))
    rw [Adjunction.homEquiv_naturality_left, NatTrans.comp_app]
    have key := ConcreteCategory.congr_hom (((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology M) AddCommGrpCat.{u}).homEquiv (frP M U) G b).naturality (homOfLE h).op) (Finsupp.single (mkIx (le_refl U)) (1 : ℤ))
    exact (congrArg (ConcreteCategory.hom (((CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology M) AddCommGrpCat.{u}).homEquiv (frP M U) G b).app (Opposite.op V))) e).trans key
end N8
theorem ext_zero_sections : ∀ (M : TopCat.{u}) (U V : Opens M) (h : V ≤ U), ∃ (A B : TopCat.Sheaf AddCommGrpCat.{u} M) (m : A ⟶ B) (eU : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} M, (B ⟶ G) → G.obj.obj (Opposite.op U)) (eV : ∀ G : TopCat.Sheaf AddCommGrpCat.{u} M, (A ⟶ G) → G.obj.obj (Opposite.op V)), Mono m ∧ (∀ G : TopCat.Sheaf AddCommGrpCat.{u} M, Function.Surjective (eV G)) ∧ (∀ (G : TopCat.Sheaf AddCommGrpCat.{u} M) (b : B ⟶ G), eV G (m ≫ b) = G.obj.map (homOfLE h).op (eU G b))
  := @N8.ext_zero_sections
namespace N3



theorem injective_sheaf_flasque : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M), Injective I → I.IsFlasque := by
  intro M I hI
  refine ⟨fun {U V} i => ?_⟩
  rw [AddCommGrpCat.epi_iff_surjective]
  obtain ⟨A, B, m, eU, eV, hm, hsurj, hcomp⟩ := ext_zero_sections M U.unop V.unop i.unop.le
  have e : i = (homOfLE i.unop.le).op := rfl
  rw [e]
  intro s
  haveI := hm
  obtain ⟨a, ha⟩ := hsurj I s
  obtain ⟨b, hb⟩ := Injective.factors a m
  refine ⟨eU I b, ?_⟩
  have key := hcomp I b
  rw [hb, ha] at key
  exact key.symm
end N3
theorem injective_sheaf_flasque : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M), Injective I → I.IsFlasque
  := @N3.injective_sheaf_flasque
namespace N13
theorem glue_family : ∀ (M : TopCat.{u}) (G : TopCat.Sheaf AddCommGrpCat.{u} M) (ι : Type u) (W : ι → Opens M) (s : ∀ i : ι, G.obj.obj (Opposite.op (W i))), (∀ i j : ι, G.obj.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (s i) = G.obj.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (s j)) → ∃ g : G.obj.obj (Opposite.op (⨆ i, W i)), (∀ i, G.obj.map (homOfLE (le_iSup W i)).op g = s i) ∧ ∀ g' : G.obj.obj (Opposite.op (⨆ i, W i)), (∀ i, G.obj.map (homOfLE (le_iSup W i)).op g' = s i) → g' = g := by
  intro M G ι W s hs
  obtain ⟨g, hg, hu⟩ := TopCat.Sheaf.existsUnique_gluing' G W (⨆ i, W i) (fun i => homOfLE (le_iSup W i)) le_rfl s hs
  exact ⟨g, hg, fun g' hg' => hu g' hg'⟩
end N13
theorem glue_family : ∀ (M : TopCat.{u}) (G : TopCat.Sheaf AddCommGrpCat.{u} M) (ι : Type u) (W : ι → Opens M) (s : ∀ i : ι, G.obj.obj (Opposite.op (W i))), (∀ i j : ι, G.obj.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (s i) = G.obj.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (s j)) → ∃ g : G.obj.obj (Opposite.op (⨆ i, W i)), (∀ i, G.obj.map (homOfLE (le_iSup W i)).op g = s i) ∧ ∀ g' : G.obj.obj (Opposite.op (⨆ i, W i)), (∀ i, G.obj.map (homOfLE (le_iSup W i)).op g' = s i) → g' = g
  := @N13.glue_family
namespace N11
theorem local_lift : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → ∀ (W : Opens M) (t : S.X₃.obj.obj (Opposite.op W)) (x : M), x ∈ W → ∃ N : Opens M, x ∈ N ∧ ∃ hNW : N ≤ W, ∃ h : S.X₂.obj.obj (Opposite.op N), S.g.hom.app (Opposite.op N) h = S.X₃.obj.map (homOfLE hNW).op t := by
  intro M S hS W t x hx
  have hloc : CategoryTheory.Sheaf.IsLocallySurjective S.g :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u} S.g).mpr hS.epi_g
  have hmem := (hloc : CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology M) S.g.hom).imageSieve_mem t
  obtain ⟨N, f, ⟨h, hh⟩, hxN⟩ := (Opens.mem_grothendieckTopology M).mp hmem x hx
  exact ⟨N, hxN, f.le, h, hh⟩
end N11
theorem local_lift : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → ∀ (W : Opens M) (t : S.X₃.obj.obj (Opposite.op W)) (x : M), x ∈ W → ∃ N : Opens M, x ∈ N ∧ ∃ hNW : N ≤ W, ∃ h : S.X₂.obj.obj (Opposite.op N), S.g.hom.app (Opposite.op N) h = S.X₃.obj.map (homOfLE hNW).op t
  := @N11.local_lift
namespace N14
theorem fs_map_map {M : TopCat.{u}} (T : TopCat.Sheaf AddCommGrpCat.{u} M) {V U Z : Opens M} (h : V ≤ U) (k : U ≤ Z) (x : T.obj.obj (Opposite.op Z)) : T.obj.map (CategoryTheory.homOfLE h).op (T.obj.map (CategoryTheory.homOfLE k).op x) = T.obj.map (CategoryTheory.homOfLE (h.trans k)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun φ => T.obj.map φ x) (Subsingleton.elim _ _)

theorem fs_nat {M : TopCat.{u}} (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)) {V U : Opens M} (h : V ≤ U) (y : S.X₂.obj.obj (Opposite.op U)) : S.X₃.obj.map (CategoryTheory.homOfLE h).op ((S.g.hom.app (Opposite.op U)) y) = (S.g.hom.app (Opposite.op V)) (S.X₂.obj.map (CategoryTheory.homOfLE h).op y) :=
  (ConcreteCategory.congr_hom (S.g.hom.naturality (CategoryTheory.homOfLE h).op) y).symm

theorem fs_natf {M : TopCat.{u}} (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)) {V U : Opens M} (h : V ≤ U) (x : S.X₁.obj.obj (Opposite.op U)) : S.X₂.obj.map (CategoryTheory.homOfLE h).op ((S.f.hom.app (Opposite.op U)) x) = (S.f.hom.app (Opposite.op V)) (S.X₁.obj.map (CategoryTheory.homOfLE h).op x) :=
  (ConcreteCategory.congr_hom (S.f.hom.naturality (CategoryTheory.homOfLE h).op) x).symm

theorem fs_agree {M : TopCat.{u}} (T : TopCat.Sheaf AddCommGrpCat.{u} M) {A B V' : Opens M} (a : T.obj.obj (Opposite.op A)) (b : T.obj.obj (Opposite.op B)) (E : T.obj.map (CategoryTheory.homOfLE (inf_le_left : A ⊓ B ≤ A)).op a = T.obj.map (CategoryTheory.homOfLE (inf_le_right : A ⊓ B ≤ B)).op b) (h1 : V' ≤ A) (h2 : V' ≤ B) : T.obj.map (CategoryTheory.homOfLE h1).op a = T.obj.map (CategoryTheory.homOfLE h2).op b := by
  have hV : V' ≤ A ⊓ B := le_inf h1 h2
  have e1 : (CategoryTheory.homOfLE h1).op = (CategoryTheory.homOfLE (inf_le_left : A ⊓ B ≤ A)).op ≫ (CategoryTheory.homOfLE hV).op := Subsingleton.elim _ _
  have e2 : (CategoryTheory.homOfLE h2).op = (CategoryTheory.homOfLE (inf_le_right : A ⊓ B ≤ B)).op ≫ (CategoryTheory.homOfLE hV).op := Subsingleton.elim _ _
  rw [e1, e2, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, E]


theorem fs_pair_eq {M : TopCat.{u}} (T : TopCat.Sheaf AddCommGrpCat.{u} M) {A B V' W0 : Opens M} (hA : A ≤ W0) (hB : B ≤ W0) (h1 : V' ≤ A) (h2 : V' ≤ B) (t : T.obj.obj (Opposite.op W0)) : T.obj.map (CategoryTheory.homOfLE h1).op (T.obj.map (CategoryTheory.homOfLE hA).op t) = T.obj.map (CategoryTheory.homOfLE h2).op (T.obj.map (CategoryTheory.homOfLE hB).op t) := by
  rw [fs_map_map T h1 hA t, fs_map_map T h2 hB t]


theorem one_step : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → S.X₁.IsFlasque → ∀ (W0 V : Opens M) (t : S.X₃.obj.obj (Opposite.op W0)) (hV : V ≤ W0) (g : S.X₂.obj.obj (Opposite.op V)), S.g.hom.app (Opposite.op V) g = S.X₃.obj.map (CategoryTheory.homOfLE hV).op t → ∀ x : M, x ∈ W0 → x ∉ V → ∃ V' : Opens M, ∃ hlt : V < V', ∃ hV' : V' ≤ W0, ∃ g' : S.X₂.obj.obj (Opposite.op V'), S.g.hom.app (Opposite.op V') g' = S.X₃.obj.map (CategoryTheory.homOfLE hV').op t ∧ S.X₂.obj.map (CategoryTheory.homOfLE hlt.le).op g' = g := by
  intro M S hS hF W0 V t hV g hg x hxW hxV
  obtain ⟨N, hxN, hNW, h, hh⟩ := local_lift M S hS W0 t x hxW
  have hzero : ∀ (U : Opens M) (f : S.X₁.obj.obj (Opposite.op U)), (S.g.hom.app (Opposite.op U)) ((S.f.hom.app (Opposite.op U)) f) = 0 := by
    intro U f
    have h0 : (S.f ≫ S.g).hom.app (Opposite.op U) = (0 : S.X₁ ⟶ S.X₃).hom.app (Opposite.op U) := by
      rw [S.zero]
    have h1 : (S.g.hom.app (Opposite.op U)) ((S.f.hom.app (Opposite.op U)) f) = ((S.f ≫ S.g).hom.app (Opposite.op U)) f := rfl
    rw [h1, h0]
    rfl
  have hdiff : (S.g.hom.app (Opposite.op (V ⊓ N))) (S.X₂.obj.map (CategoryTheory.homOfLE (inf_le_left : V ⊓ N ≤ V)).op g - S.X₂.obj.map (CategoryTheory.homOfLE (inf_le_right : V ⊓ N ≤ N)).op h) = 0 := by
    rw [map_sub, ← fs_nat S (inf_le_left : V ⊓ N ≤ V) g, ← fs_nat S (inf_le_right : V ⊓ N ≤ N) h, hg, hh, fs_map_map S.X₃ _ hV t, fs_map_map S.X₃ _ hNW t]
    exact sub_eq_zero.mpr rfl
  obtain ⟨z, hz⟩ := ker_sections M S hS (V ⊓ N) _ hdiff
  obtain ⟨z', hz'⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (hF.epi (CategoryTheory.homOfLE (inf_le_right : V ⊓ N ≤ N)).op) z
  have hgN : (S.g.hom.app (Opposite.op N)) (h + (S.f.hom.app (Opposite.op N)) z') = S.X₃.obj.map (CategoryTheory.homOfLE hNW).op t := by
    rw [map_add, hzero, add_zero, hh]
  have hagree : S.X₂.obj.map (CategoryTheory.homOfLE (inf_le_right : V ⊓ N ≤ N)).op (h + (S.f.hom.app (Opposite.op N)) z') = S.X₂.obj.map (CategoryTheory.homOfLE (inf_le_left : V ⊓ N ≤ V)).op g := by
    rw [map_add, fs_natf S (inf_le_right : V ⊓ N ≤ N) z', hz', hz]
    abel
  obtain ⟨gl, hgl, huniq⟩ := glue_family M S.X₂ (ULift.{u} Bool) (fun b : ULift.{u} Bool => cond b.down V N) (fun b : ULift.{u} Bool => (match b with | ⟨true⟩ => g | ⟨false⟩ => h + (S.f.hom.app (Opposite.op N)) z' : S.X₂.obj.obj (Opposite.op (cond b.down V N)))) (by
    intro i j
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    cases i <;> cases j
    · exact congrArg (fun φ => S.X₂.obj.map φ (h + (S.f.hom.app (Opposite.op N)) z')) (Subsingleton.elim _ _)
    · exact (fs_agree S.X₂ g (h + (S.f.hom.app (Opposite.op N)) z') hagree.symm (inf_le_right : N ⊓ V ≤ V) (inf_le_left : N ⊓ V ≤ N)).symm
    · exact hagree.symm
    · exact congrArg (fun φ => S.X₂.obj.map φ g) (Subsingleton.elim _ _))
  have hWb : ∀ b : ULift.{u} Bool, cond b.down V N ≤ W0 := fun b => by
    obtain ⟨b⟩ := b
    cases b
    exacts [hNW, hV]
  have hU'W : (⨆ b : ULift.{u} Bool, cond b.down V N) ≤ W0 := iSup_le hWb
  have hVU : V ≤ (⨆ b : ULift.{u} Bool, cond b.down V N) := le_iSup (fun b : ULift.{u} Bool => cond b.down V N) (ULift.up true)
  have hNU : N ≤ (⨆ b : ULift.{u} Bool, cond b.down V N) := le_iSup (fun b : ULift.{u} Bool => cond b.down V N) (ULift.up false)
  have hne : V ≠ (⨆ b : ULift.{u} Bool, cond b.down V N) := fun heq => hxV (by rw [heq]; exact hNU hxN)
  have hpgl : S.g.hom.app (Opposite.op (⨆ b : ULift.{u} Bool, cond b.down V N)) gl = S.X₃.obj.map (CategoryTheory.homOfLE hU'W).op t := by
    obtain ⟨q0, hq0, huq⟩ := glue_family M S.X₃ (ULift.{u} Bool) (fun b : ULift.{u} Bool => cond b.down V N) (fun b : ULift.{u} Bool => S.X₃.obj.map (CategoryTheory.homOfLE (hWb b)).op t) (fun i j => fs_pair_eq S.X₃ (hWb i) (hWb j) inf_le_left inf_le_right t)
    have r1 : ∀ b : ULift.{u} Bool, S.X₃.obj.map (CategoryTheory.homOfLE (le_iSup (fun b : ULift.{u} Bool => cond b.down V N) b)).op ((S.g.hom.app (Opposite.op (⨆ b : ULift.{u} Bool, cond b.down V N))) gl) = S.X₃.obj.map (CategoryTheory.homOfLE (hWb b)).op t := by
      intro b
      rw [fs_nat S (le_iSup (fun b : ULift.{u} Bool => cond b.down V N) b) gl, hgl b]
      obtain ⟨b⟩ := b
      cases b
      · exact hgN
      · exact hg
    have r2 : ∀ b : ULift.{u} Bool, S.X₃.obj.map (CategoryTheory.homOfLE (le_iSup (fun b : ULift.{u} Bool => cond b.down V N) b)).op (S.X₃.obj.map (CategoryTheory.homOfLE hU'W).op t) = S.X₃.obj.map (CategoryTheory.homOfLE (hWb b)).op t := by
      intro b
      exact fs_map_map S.X₃ (le_iSup (fun b : ULift.{u} Bool => cond b.down V N) b) hU'W t
    exact (huq _ r1).trans (huq _ r2).symm
  exact ⟨(⨆ b : ULift.{u} Bool, cond b.down V N), lt_of_le_of_ne hVU hne, hU'W, gl, hpgl, hgl (ULift.up true)⟩
end N14
theorem one_step : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → S.X₁.IsFlasque → ∀ (W0 V : Opens M) (t : S.X₃.obj.obj (Opposite.op W0)) (hV : V ≤ W0) (g : S.X₂.obj.obj (Opposite.op V)), S.g.hom.app (Opposite.op V) g = S.X₃.obj.map (homOfLE hV).op t → ∀ x : M, x ∈ W0 → x ∉ V → ∃ V' : Opens M, ∃ hlt : V < V', ∃ hV' : V' ≤ W0, ∃ g' : S.X₂.obj.obj (Opposite.op V'), S.g.hom.app (Opposite.op V') g' = S.X₃.obj.map (homOfLE hV').op t ∧ S.X₂.obj.map (homOfLE hlt.le).op g' = g
  := @N14.one_step
namespace N10











theorem sections_surj_open : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → S.X₁.IsFlasque → ∀ (W : Opens M), Function.Surjective (S.g.hom.app (Opposite.op W)) := by
  intro M S hS h1 W0 t
  let T := Σ V : {V : Opens M // V ≤ W0}, {g : S.X₂.obj.obj (Opposite.op V.1) // S.g.hom.app (Opposite.op V.1) g = S.X₃.obj.map (homOfLE V.2).op t}
  let r : T → T → Prop := fun a b => ∃ h : a.1.1 ≤ b.1.1, S.X₂.obj.map (homOfLE h).op b.2.1 = a.2.1
  have rtrans : ∀ {a b c : T}, r a b → r b c → r a c := by
    rintro a b c ⟨h1', e1⟩ ⟨h2', e2⟩
    refine ⟨h1'.trans h2', ?_⟩
    rw [← e1, ← e2, ← ConcreteCategory.comp_apply, ← S.X₂.obj.map_comp]
    rfl
  have hub : ∀ c : Set T, IsChain r c → ∃ ub : T, ∀ a ∈ c, r a ub := by
    intro c hc
    let ι := ↥c
    let Wf : ι → Opens M := fun i => i.1.1.1
    let sf : ∀ i : ι, S.X₂.obj.obj (Opposite.op (Wf i)) := fun i => i.1.2.1
    have compat : ∀ i j : ι, S.X₂.obj.map (homOfLE (inf_le_left : Wf i ⊓ Wf j ≤ Wf i)).op (sf i) = S.X₂.obj.map (homOfLE (inf_le_right : Wf i ⊓ Wf j ≤ Wf j)).op (sf j) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rfl
      · rcases hc i.2 j.2 (fun h => hij (Subtype.ext h)) with ⟨h, e⟩ | ⟨h, e⟩
        · show S.X₂.obj.map (homOfLE (inf_le_left : Wf i ⊓ Wf j ≤ Wf i)).op i.1.2.1 = S.X₂.obj.map (homOfLE (inf_le_right : Wf i ⊓ Wf j ≤ Wf j)).op j.1.2.1
          rw [← e, ← ConcreteCategory.comp_apply, ← S.X₂.obj.map_comp]
          rfl
        · show S.X₂.obj.map (homOfLE (inf_le_left : Wf i ⊓ Wf j ≤ Wf i)).op i.1.2.1 = S.X₂.obj.map (homOfLE (inf_le_right : Wf i ⊓ Wf j ≤ Wf j)).op j.1.2.1
          rw [← e, ← ConcreteCategory.comp_apply, ← S.X₂.obj.map_comp]
          rfl
    obtain ⟨g, hg1, hg2⟩ := glue_family M S.X₂ ι Wf sf compat
    let sQ : ∀ i : ι, S.X₃.obj.obj (Opposite.op (Wf i)) := fun i => S.X₃.obj.map (homOfLE i.1.1.2).op t
    have compatQ : ∀ i j : ι, S.X₃.obj.map (homOfLE (inf_le_left : Wf i ⊓ Wf j ≤ Wf i)).op (sQ i) = S.X₃.obj.map (homOfLE (inf_le_right : Wf i ⊓ Wf j ≤ Wf j)).op (sQ j) := by
      intro i j
      show S.X₃.obj.map _ (S.X₃.obj.map (homOfLE i.1.1.2).op t) = S.X₃.obj.map _ (S.X₃.obj.map (homOfLE j.1.1.2).op t)
      rw [← ConcreteCategory.comp_apply, ← S.X₃.obj.map_comp, ← ConcreteCategory.comp_apply, ← S.X₃.obj.map_comp]
      rfl
    obtain ⟨gQ, hgQ1, hgQ2⟩ := glue_family M S.X₃ ι Wf sQ compatQ
    have hle : (⨆ i, Wf i) ≤ W0 := iSup_le (fun i => i.1.1.2)
    have hq : S.g.hom.app (Opposite.op (⨆ i, Wf i)) g = S.X₃.obj.map (homOfLE hle).op t := by
      have hA := hgQ2 (S.g.hom.app (Opposite.op (⨆ i, Wf i)) g) (by
        intro i
        have nat := ConcreteCategory.congr_hom (S.g.hom.naturality (homOfLE (le_iSup Wf i)).op) g
        simp only [ConcreteCategory.comp_apply] at nat
        rw [← nat, hg1 i]
        exact i.1.2.2)
      have hB := hgQ2 (S.X₃.obj.map (homOfLE hle).op t) (by
        intro i
        show S.X₃.obj.map _ (S.X₃.obj.map _ t) = S.X₃.obj.map (homOfLE i.1.1.2).op t
        rw [← ConcreteCategory.comp_apply, ← S.X₃.obj.map_comp]
        rfl)
      exact hA.trans hB.symm
    refine ⟨⟨⟨⨆ i, Wf i, hle⟩, ⟨g, hq⟩⟩, ?_⟩
    intro a ha
    refine ⟨le_iSup Wf ⟨a, ha⟩, ?_⟩
    exact hg1 ⟨a, ha⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hub (fun {a b c} => rtrans)
  have hW : m.1.1 = W0 := by
    by_contra hne
    obtain ⟨x, hxW, hxm⟩ := SetLike.exists_of_lt (lt_of_le_of_ne m.1.2 hne)
    obtain ⟨V', hlt', hV', g', hg'1, hg'2⟩ := one_step M S hS h1 W0 m.1.1 t m.1.2 m.2.1 m.2.2 x hxW hxm
    obtain ⟨hle', _⟩ := hm ⟨⟨V', hV'⟩, ⟨g', hg'1⟩⟩ ⟨hlt'.le, hg'2⟩
    exact hlt'.2 hle'
  obtain ⟨⟨V, hV⟩, ⟨g, hg⟩⟩ := m
  dsimp only at hW
  subst hW
  refine ⟨g, hg.trans ?_⟩
  have hid : (homOfLE hV).op = 𝟙 (Opposite.op V) := rfl
  rw [hid]
  exact congrArg (fun φ => φ t) (S.X₃.obj.map_id (Opposite.op V))
end N10
theorem sections_surj_open : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → S.X₁.IsFlasque → ∀ (W : Opens M), Function.Surjective (S.g.hom.app (Opposite.op W))
  := @N10.sections_surj_open
namespace N4



theorem flasque_quotient_flasque : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → S.X₁.IsFlasque → S.X₂.IsFlasque → S.X₃.IsFlasque := by
  intro M S hS h1 h2
  refine ⟨fun {U V} i => ?_⟩
  rw [AddCommGrpCat.epi_iff_surjective]
  intro s
  obtain ⟨g, hg⟩ := sections_surj_open M S hS h1 V.unop s
  have hfl : TopCat.Presheaf.IsFlasque S.X₂.obj := h2
  obtain ⟨g', hg'⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (TopCat.Presheaf.IsFlasque.epi (F := S.X₂.obj) i) g
  refine ⟨S.g.hom.app U g', ?_⟩
  have nat := ConcreteCategory.congr_hom (S.g.hom.naturality i) g'
  simp only [ConcreteCategory.comp_apply] at nat
  rw [hg'] at nat
  rw [hg] at nat
  exact nat.symm
end N4
theorem flasque_quotient_flasque : ∀ (M : TopCat.{u}) (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → S.X₁.IsFlasque → S.X₂.IsFlasque → S.X₃.IsFlasque
  := @N4.flasque_quotient_flasque
namespace N9
noncomputable def sheafΓ_topMor {M : TopCat.{u}} (U : (Opens M)ᵒᵖ) : Opposite.op (⊤ : Opens M) ⟶ U :=
  (CategoryTheory.homOfLE (le_top : Opposite.unop U ≤ ⊤)).op

theorem sheafΓ_lift {M : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} M) {W : AddCommGrpCat.{u}} (s0 : W ⟶ F.obj.obj (Opposite.op ⊤)) : ∃ t : W ⟶ (CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology M) AddCommGrpCat.{u}).obj F, t ≫ CategoryTheory.Sheaf.ΓRes F (Opposite.op ⊤) = s0 := by
  let c : CategoryTheory.Limits.Cone F.obj :=
    { pt := W
      π := { app := fun U => s0 ≫ F.obj.map (sheafΓ_topMor U)
             naturality := fun U V g => by
               dsimp
               rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.assoc, ← F.obj.map_comp]
               exact congrArg (fun q => s0 ≫ F.obj.map q) (Subsingleton.elim _ _) } }
  refine ⟨(CategoryTheory.Sheaf.isLimitConeΓ F).lift c, ?_⟩
  have h1 := (CategoryTheory.Sheaf.isLimitConeΓ F).fac c (Opposite.op ⊤)
  have h2 : c.π.app (Opposite.op ⊤) = s0 := by
    dsimp [c, sheafΓ_topMor]
    rw [F.obj.map_id]
    rfl
  exact h1.trans h2

theorem sheafΓ_hom_ext {M : TopCat.{u}} (G : TopCat.Sheaf AddCommGrpCat.{u} M) {W : AddCommGrpCat.{u}} (x y : W ⟶ (CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology M) AddCommGrpCat.{u}).obj G) (h : x ≫ CategoryTheory.Sheaf.ΓRes G (Opposite.op ⊤) = y ≫ CategoryTheory.Sheaf.ΓRes G (Opposite.op ⊤)) : x = y := by
  apply (CategoryTheory.Sheaf.isLimitConeΓ G).hom_ext
  intro U
  have hU : ∀ z : W ⟶ (CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology M) AddCommGrpCat.{u}).obj G, z ≫ CategoryTheory.Sheaf.ΓRes G U = z ≫ CategoryTheory.Sheaf.ΓRes G (Opposite.op ⊤) ≫ G.obj.map (sheafΓ_topMor U) := fun z => by
    rw [CategoryTheory.Sheaf.ΓRes_map]
  show x ≫ CategoryTheory.Sheaf.ΓRes G U = y ≫ CategoryTheory.Sheaf.ΓRes G U
  rw [hU, hU, ← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc, h]

theorem sheafΓ_natural {M : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} M} (f : F ⟶ G) : (CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology M) AddCommGrpCat.{u}).map f ≫ CategoryTheory.Sheaf.ΓRes G (Opposite.op ⊤) = CategoryTheory.Sheaf.ΓRes F (Opposite.op ⊤) ≫ f.hom.app (Opposite.op ⊤) :=
  ((CategoryTheory.Sheaf.natTransΓRes (Opens.grothendieckTopology M) AddCommGrpCat.{u} (Opposite.op ⊤)).naturality f)

theorem const_hom_lift : ∀ (M : TopCat.{u}) (F G : TopCat.Sheaf AddCommGrpCat.{u} M) (f : F ⟶ G), Function.Surjective (f.hom.app (Opposite.op ⊤)) → ∀ (h : (CategoryTheory.constantSheaf (Opens.grothendieckTopology M) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ G), ∃ (k : (CategoryTheory.constantSheaf (Opens.grothendieckTopology M) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F), k ≫ f = h := by
  intro M F G f hsurj h
  let adj := CategoryTheory.constantSheafΓAdj (Opens.grothendieckTopology M) AddCommGrpCat.{u}
  let H := adj.homEquiv _ _ h
  let e := H ≫ CategoryTheory.Sheaf.ΓRes G (Opposite.op ⊤)
  obtain ⟨s, hs⟩ := hsurj (ConcreteCategory.hom e (ULift.up 1))
  have hn : ∀ n : ℤ, (ULift.up n : ULift.{u} ℤ) = n • (ULift.up 1 : ULift.{u} ℤ) := fun n => by
    ext
    simp
  let K0 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.obj.obj (Opposite.op ⊤) :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ s).comp AddEquiv.ulift.toAddMonoidHom)
  have h1 : ConcreteCategory.hom K0 (ULift.up.{u} (1 : ℤ)) = s := by
    change (zmultiplesHom _ s) (1 : ℤ) = s
    rw [zmultiplesHom_apply, one_zsmul]
  have hK0 : K0 ≫ f.hom.app (Opposite.op ⊤) = e := by
    apply ConcreteCategory.hom_ext
    rintro ⟨n⟩
    rw [hn n]
    simp only [ConcreteCategory.comp_apply, map_zsmul, h1, hs]
  obtain ⟨t, ht⟩ := sheafΓ_lift F K0
  refine ⟨adj.homEquiv _ _ |>.symm t, ?_⟩
  apply (adj.homEquiv _ _).injective
  rw [CategoryTheory.Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  apply sheafΓ_hom_ext G
  rw [CategoryTheory.Category.assoc, sheafΓ_natural, ← CategoryTheory.Category.assoc, ht]
  exact hK0
end N9
theorem const_hom_lift : ∀ (M : TopCat.{u}) (F G : TopCat.Sheaf AddCommGrpCat.{u} M) (f : F ⟶ G), Function.Surjective (f.hom.app (Opposite.op ⊤)) → ∀ (h : (CategoryTheory.constantSheaf (Opens.grothendieckTopology M) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ G), ∃ (k : (CategoryTheory.constantSheaf (Opens.grothendieckTopology M) AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F), k ≫ f = h
  := @N9.const_hom_lift
namespace N7



theorem ext_zero_lift : ∀ (M : TopCat.{u}) [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} M)] (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → Function.Surjective (S.g.hom.app (Opposite.op ⊤)) → ∀ (x : Sheaf.H S.X₃ 0), ∃ (y : Sheaf.H S.X₂ 0), y.comp (Abelian.Ext.mk₀ S.g) rfl = x := by
  intro M _ S hS hsurj x
  obtain ⟨h, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x
  obtain ⟨k, hk⟩ := const_hom_lift M S.X₂ S.X₃ S.g hsurj h
  exact ⟨Abelian.Ext.mk₀ k, by rw [Abelian.Ext.mk₀_comp_mk₀, hk]⟩
end N7
theorem ext_zero_lift : ∀ (M : TopCat.{u}) [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} M)] (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → Function.Surjective (S.g.hom.app (Opposite.op ⊤)) → ∀ (x : Sheaf.H S.X₃ 0), ∃ (y : Sheaf.H S.X₂ 0), y.comp (Abelian.Ext.mk₀ S.g) rfl = x
  := @N7.ext_zero_lift
namespace N5



theorem ext_one_of_surj : ∀ (M : TopCat.{u}) [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} M)] (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → Injective S.X₂ → Function.Surjective (S.g.hom.app (Opposite.op ⊤)) → Subsingleton (Sheaf.H S.X₁ 1) := by
  intro M _ S hS hinj hsurj
  have key : ∀ x : Sheaf.H S.X₁ 1, x = 0 := by
    intro x
    have hx : x.comp (Abelian.Ext.mk₀ S.f) rfl = 0 := Subsingleton.elim _ _
    obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS (n₀ := 0) x hx rfl
    obtain ⟨y, hy⟩ := ext_zero_lift M S hS hsurj x₃
    rw [← hx₃, ← hy, Abelian.Ext.comp_assoc, ShortComplex.ShortExact.comp_extClass]
    all_goals first | rfl | simp
  exact ⟨fun a b => (key a).trans (key b).symm⟩
end N5
theorem ext_one_of_surj : ∀ (M : TopCat.{u}) [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} M)] (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → Injective S.X₂ → Function.Surjective (S.g.hom.app (Opposite.op ⊤)) → Subsingleton (Sheaf.H S.X₁ 1)
  := @N5.ext_one_of_surj
namespace N6
theorem ext_shift_of_injective : ∀ (M : TopCat.{u}) [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} M)] (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → Injective S.X₂ → ∀ (n : ℕ), Subsingleton (Sheaf.H S.X₃ (n + 1)) → Subsingleton (Sheaf.H S.X₁ (n + 2)) := by
  intro M _ S hS hI n h3
  refine ⟨fun a b => ?_⟩
  have hk : ∀ x : Sheaf.H S.X₁ (n + 2), x.comp (Abelian.Ext.mk₀ S.f) (add_zero _) = 0 :=
    fun x => Subsingleton.elim _ _
  obtain ⟨a₃, ha⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS a (hk a) (n₀ := n + 1) rfl
  obtain ⟨b₃, hb⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS b (hk b) (n₀ := n + 1) rfl
  rw [← ha, ← hb, Subsingleton.elim a₃ b₃]
end N6
theorem ext_shift_of_injective : ∀ (M : TopCat.{u}) [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} M)] (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} M)), S.ShortExact → Injective S.X₂ → ∀ (n : ℕ), Subsingleton (Sheaf.H S.X₃ (n + 1)) → Subsingleton (Sheaf.H S.X₁ (n + 2))
  := @N6.ext_shift_of_injective
namespace N0


















theorem flasque_acyclic : ∀ (M : TopCat.{u}) [CompactSpace M] [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} M)] (F : TopCat.Sheaf AddCommGrpCat.{u} M) [F.IsFlasque], ∀ q : ℕ, 1 ≤ q → Subsingleton (Sheaf.H F q) := by
  intro M _ _ F _ q hq
  have key : ∀ n : ℕ, ∀ F' : TopCat.Sheaf AddCommGrpCat.{u} M, F'.IsFlasque → Subsingleton (Sheaf.H F' (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro F' hF
      obtain ⟨I, Q, i, p, w, hS, hI⟩ := flasque_injective_embedding M F' hF
      exact ext_one_of_surj M (ShortComplex.mk i p w) hS hI (flasque_sections_surj M (ShortComplex.mk i p w) hS hF)
    | succ k ih =>
      intro F' hF
      obtain ⟨I, Q, i, p, w, hS, hI⟩ := flasque_injective_embedding M F' hF
      have hQ : (ShortComplex.mk i p w).X₃.IsFlasque :=
        flasque_quotient_flasque M (ShortComplex.mk i p w) hS hF (injective_sheaf_flasque M I hI)
      exact ext_shift_of_injective M (ShortComplex.mk i p w) hS hI k (ih _ hQ)
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  exact key n F inferInstance
end N0
theorem flasque_acyclic : ∀ (M : TopCat.{u}) [CompactSpace M] [HasExt.{w} (TopCat.Sheaf AddCommGrpCat.{u} M)] (F : TopCat.Sheaf AddCommGrpCat.{u} M) [F.IsFlasque], ∀ q : ℕ, 1 ≤ q → Subsingleton (Sheaf.H F q)
  := @N0.flasque_acyclic
#print axioms flasque_acyclic
