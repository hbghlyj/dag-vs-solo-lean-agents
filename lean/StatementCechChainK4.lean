import Mathlib

/-! Čech-chain target, version 4 (K4): the pinned statement with its preamble. The hypothesis is stated with short exact sequences
    (no cokernel). The preamble builds the sheafified Čech complex of a finite family (𝒞^p(U) = C^p(U ⊓ V), the cocycle sheaf
    𝒵¹ = ker(𝒞¹ → 𝒞²), the augmentation ε and δ⁰ on an open subspace) and proves three general facts about sheaves of abelian
    groups. Checked on AXLE (Lean 4.36.0 with Mathlib). -/
open CategoryTheory Limits TopologicalSpace Opposite

universe u v w x

namespace ChainCech

/-! ## Definitions (part of the pinned statement) -/

variable {X : TopCat.{u}}

/-- `U_σ = U_{σ 0} ∩ ⋯ ∩ U_{σ p}` for a tuple `σ` of indices into a family `U`. -/
def inter {ι : Type v} (U : ι → Opens X) {p : ℕ} (σ : Fin (p + 1) → ι) : Opens X := ⨅ k, U (σ k)

/-- Dropping index `k` from a tuple can only enlarge the intersection. -/
theorem inter_le {ι : Type v} (U : ι → Opens X) {p : ℕ} (σ : Fin (p + 2) → ι) (k : Fin (p + 2)) :
    inter U σ ≤ inter U (σ ∘ k.succAbove) :=
  le_iInf fun i => iInf_le (fun j => U (σ j)) (k.succAbove i)

/-- Alternating Čech `p`-cochains of the presheaf `F` for a family `U` with linearly ordered index type:
a section of `F` over `U_σ` for every strictly increasing tuple `σ : Fin (p+1) → ι`. -/
def AltCochain (F : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type v} [LinearOrder ι] (U : ι → Opens X) (p : ℕ) :
    Type (max u v) :=
  ∀ σ : {σ : Fin (p + 1) → ι // StrictMono σ}, F.obj (op (inter U σ.1))

instance (F : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type v} [LinearOrder ι] (U : ι → Opens X) (p : ℕ) :
    AddCommGroup (AltCochain F U p) := by
  unfold AltCochain; infer_instance

/-- The Čech differential `(dc)_σ = Σ_k (-1)^k c_{σ without k}|_{U_σ}` on alternating cochains. -/
def altD (F : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type v} [LinearOrder ι] (U : ι → Opens X) (p : ℕ) :
    AltCochain F U p → AltCochain F U (p + 1) := fun c σ =>
  ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
    (F.map (homOfLE (inter_le U σ.1 k)).op).hom (c ⟨σ.1 ∘ k.succAbove, σ.2.comp (Fin.strictMono_succAbove k)⟩)

/-- Restriction of an alternating cochain along an order embedding of index types (for example, to a subcover). -/
def AltCochain.restrict (F : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type v} [LinearOrder ι] (U : ι → Opens X)
    {n : ℕ} (s : Fin n ↪o ι) {p : ℕ} (c : AltCochain F U p) : AltCochain F (U ∘ s) p :=
  fun σ => c ⟨s ∘ σ.1, s.strictMono.comp σ.2⟩

/-- The restriction `F|_W` of a sheaf on `X` to the open subspace `W`: its sections over `V ⊆ W` are `F(V)`. -/
def restr (W : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat X).obj W) :=
  ⟨W.isOpenEmbedding.functor.op ⋙ F.1, TopCat.Presheaf.isSheaf_of_isOpenEmbedding _ F.2⟩

/-- `restrictPush F U`: sections over `V` are `F(V ⊓ U)` (the pushforward of `F|_U` along `U → X`). -/
def restrictPush (F : TopCat.Presheaf AddCommGrpCat.{u} X) (U : Opens X) : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj V := F.obj (op (V.unop ⊓ U))
  map {V W} f := F.map (homOfLE (inf_le_inf_right U (leOfHom f.unop))).op
  map_id V := by
    rw [← F.map_id]; rfl
  map_comp f g := by
    rw [← F.map_comp]; rfl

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

theorem restrictPush_isSheaf (F : TopCat.Sheaf AddCommGrpCat.{u} X) (U : Opens X) :
    (restrictPush F.1 U).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_iso (restrictPushIso F.1 U)
    ((TopCat.Sheaf.pushforward _ U.inclusion').obj
      ⟨U.isOpenEmbedding.functor.op ⋙ F.1, TopCat.Presheaf.isSheaf_of_isOpenEmbedding _ F.2⟩).2


/-! ## The sheafified Čech complex of a finite family `V` (K4)
Sections over `U` of `cechC F V p` are the alternating Čech `p`-cochains of the family `U ⊓ V`;
`cechZ1 F V` is the sheaf of Čech 1-cocycles, `ker (𝒞¹ → 𝒞²)`. -/

theorem inter_inf_mono {n : ℕ} (V : Fin n → Opens X) {p : ℕ} (σ : Fin (p + 1) → Fin n) {U U' : Opens X}
    (h : U' ≤ U) : inter (fun k => U' ⊓ V k) σ ≤ inter (fun k => U ⊓ V k) σ :=
  iInf_mono fun _ => inf_le_inf_right _ h

theorem inter_inf_le_self {n : ℕ} (V : Fin n → Opens X) {p : ℕ} (σ : Fin (p + 1) → Fin n) (U : Opens X) :
    inter (fun k => U ⊓ V k) σ ≤ U :=
  (iInf_le _ 0).trans inf_le_left

theorem inter_inf_eq {n : ℕ} (V : Fin n → Opens X) {p : ℕ} (σ : Fin (p + 1) → Fin n) (U : Opens X) :
    U ⊓ inter V σ = inter (fun k => U ⊓ V k) σ :=
  inf_iInf

/-- Restriction of cochains from the family `U ⊓ V` to the family `U' ⊓ V`, for `U' ≤ U`. -/
def cochainRes (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) (p : ℕ)
    {U U' : Opens X} (h : U' ≤ U) :
    AltCochain F (fun k => U ⊓ V k) p →+ AltCochain F (fun k => U' ⊓ V k) p :=
  AddMonoidHom.pi fun σ => (F.map (homOfLE (inter_inf_mono V σ.1 h)).op).hom.comp (Pi.evalAddMonoidHom _ σ)

/-- The Čech differential as an additive map. -/
def altDHom (F : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type v} [LinearOrder ι] (U : ι → Opens X) (p : ℕ) :
    AltCochain F U p →+ AltCochain F U (p + 1) where
  toFun := altD F U p
  map_zero' := by
    funext σ
    simp only [altD, show ∀ τ, (0 : AltCochain F U p) τ = 0 from fun _ => rfl, map_zero, smul_zero,
      Finset.sum_const_zero]
    rfl
  map_add' a b := by
    funext σ
    simp only [altD, show ∀ τ, (a + b) τ = a τ + b τ from fun _ => rfl, map_add, smul_add,
      Finset.sum_add_distrib]
    rfl

theorem cochainRes_apply (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) (p : ℕ)
    {U U' : Opens X} (h : U' ≤ U) (c : AltCochain F (fun k => U ⊓ V k) p) (σ : {σ : Fin (p + 1) → Fin n // StrictMono σ}) :
    cochainRes F V p h c σ = (F.map (homOfLE (inter_inf_mono V σ.1 h)).op).hom (c σ) := rfl

theorem altD_cochainRes (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) (p : ℕ)
    {U U' : Opens X} (h : U' ≤ U) (c : AltCochain F (fun k => U ⊓ V k) p) :
    altD F (fun k => U' ⊓ V k) p (cochainRes F V p h c) = cochainRes F V (p + 1) h (altD F (fun k => U ⊓ V k) p c) := by
  funext σ
  rw [cochainRes_apply]
  simp only [altD, cochainRes_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  change (F.map _ ≫ F.map _).hom _ = (F.map _ ≫ F.map _).hom _
  rw [← F.map_comp, ← F.map_comp]; rfl

/-- `cechC F V p`: sections over `U` are the alternating Čech `p`-cochains of the family `U ⊓ V`. -/
def cechC (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) (p : ℕ) :
    TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := AddCommGrpCat.of (AltCochain F (fun k => U.unop ⊓ V k) p)
  map f := AddCommGrpCat.ofHom (cochainRes F V p (leOfHom f.unop))
  map_id U := by
    refine AddCommGrpCat.ext fun s => funext fun σ => ?_
    change (F.map (𝟙 _)).hom (s σ) = s σ
    rw [F.map_id]; rfl
  map_comp f g := by
    refine AddCommGrpCat.ext fun s => funext fun σ => ?_
    change (F.map _).hom (s σ) = (F.map _ ≫ F.map _).hom (s σ)
    rw [← F.map_comp]; rfl

/-- One factor of `cechC`: `U ↦ F((U ⊓ V)_σ)`. -/
def cechP (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) {p : ℕ} (σ : Fin (p + 1) → Fin n) :
    TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := F.obj (op (inter (fun k => U.unop ⊓ V k) σ))
  map f := F.map (homOfLE (inter_inf_mono V σ (leOfHom f.unop))).op
  map_id U := by rw [← F.map_id]; rfl
  map_comp f g := by rw [← F.map_comp]; rfl

def cechPIso (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) {p : ℕ} (σ : Fin (p + 1) → Fin n) :
    restrictPush F (inter V σ) ≅ cechP F V σ :=
  NatIso.ofComponents
    (fun U => F.mapIso (eqToIso (congrArg op (inter_inf_eq V σ U.unop))))
    (by intros; simp only [Functor.mapIso_hom, cechP, restrictPush]; rw [← F.map_comp]; erw [← F.map_comp]; rfl)

theorem cechP_isSheaf (F : TopCat.Sheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) {p : ℕ}
    (σ : Fin (p + 1) → Fin n) : (cechP F.1 V σ).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_iso (cechPIso F.1 V σ) (restrictPush_isSheaf F (inter V σ))

theorem cechC_isSheaf (F : TopCat.Sheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) (p : ℕ) :
    (cechC F.1 V p).IsSheaf := by
  let J := {σ : Fin (p + 1) → Fin n // StrictMono σ}
  let G : Discrete J ⥤ TopCat.Presheaf AddCommGrpCat.{u} X := Discrete.functor fun σ => cechP F.1 V σ.1
  let π : ∀ σ : J, cechC F.1 V p ⟶ cechP F.1 V σ.1 := fun σ =>
    { app := fun U => AddCommGrpCat.ofHom (Pi.evalAddMonoidHom _ σ)
      naturality := fun _ _ _ => rfl }
  let c : Cone G := Fan.mk (cechC F.1 V p) π
  have hc : IsLimit c := by
    apply evaluationJointlyReflectsLimits
    intro U
    exact
      { lift := fun s => AddCommGrpCat.ofHom (AddMonoidHom.pi fun σ => (s.π.app ⟨σ⟩).hom)
        fac := fun s j => by rcases j with ⟨σ⟩; ext x; rfl
        uniq := fun s m hm => by
          ext x; funext σ
          exact congrArg (fun φ => (ConcreteCategory.hom φ) x) (hm ⟨σ⟩) }
  exact TopCat.isSheaf_of_isLimit G (fun σ => cechP_isSheaf F V σ.as.1) hc

/-- The Čech differential `𝒞^p ⟶ 𝒞^{p+1}` of the sheafified complex. -/
def cechD (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) (p : ℕ) :
    cechC F V p ⟶ cechC F V (p + 1) where
  app U := AddCommGrpCat.ofHom (altDHom F (fun k => U.unop ⊓ V k) p)
  naturality _ _ f := AddCommGrpCat.ext fun c => altD_cochainRes F V p (leOfHom f.unop) c

/-- `cechZ1 F V = ker (𝒞¹ ⟶ 𝒞²)`: sections over `U` are the Čech 1-cocycles of the family `U ⊓ V`. -/
def cechZ1 (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) :
    TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := AddCommGrpCat.of (altDHom F (fun k => U.unop ⊓ V k) 1).ker
  map f := AddCommGrpCat.ofHom (((cochainRes F V 1 (leOfHom f.unop)).comp (AddSubgroup.subtype _)).codRestrict _
    (fun z => AddMonoidHom.mem_ker.mpr (by
      change altD F _ 1 (cochainRes F V 1 (leOfHom f.unop) z.1) = 0
      rw [altD_cochainRes, show altD F _ 1 z.1 = 0 from AddMonoidHom.mem_ker.mp z.2, map_zero])))
  map_id U := by
    refine AddCommGrpCat.ext fun s => Subtype.ext (funext fun σ => ?_)
    change (F.map (𝟙 _)).hom (s.1 σ) = s.1 σ
    rw [F.map_id]; rfl
  map_comp f g := by
    refine AddCommGrpCat.ext fun s => Subtype.ext (funext fun σ => ?_)
    change (F.map _).hom (s.1 σ) = (F.map _ ≫ F.map _).hom (s.1 σ)
    rw [← F.map_comp]; rfl

/-- The inclusion `cechZ1 ⟶ cechC 1`. -/
def cechZ1ι (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) : cechZ1 F V ⟶ cechC F V 1 where
  app _ := AddCommGrpCat.ofHom (AddSubgroup.subtype _)
  naturality _ _ _ := rfl

theorem cechZ1ι_comp (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) :
    cechZ1ι F V ≫ cechD F V 1 = 0 := by
  ext _ z
  exact AddMonoidHom.mem_ker.mp z.2

theorem cechZ1_isSheaf (F : TopCat.Sheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) :
    (cechZ1 F.1 V).IsSheaf := by
  have hc : IsLimit (KernelFork.ofι (cechZ1ι F.1 V) (cechZ1ι_comp F.1 V)) := by
    apply evaluationJointlyReflectsLimits
    intro U
    refine (isLimitMapConeForkEquiv' ((evaluation _ _).obj U) (cechZ1ι_comp F.1 V)).symm ?_
    refine KernelFork.IsLimit.ofι _ _
      (fun {W'} g' eq' => AddCommGrpCat.ofHom (g'.hom.codRestrict _ (fun x => AddMonoidHom.mem_ker.mpr
        (congrArg (fun φ => (ConcreteCategory.hom φ) x) eq'))))
      (fun g' eq' => rfl)
      (fun g' eq' m hm => by
        ext x
        exact Subtype.ext (congrArg (fun φ => (ConcreteCategory.hom φ) x) hm))
  exact TopCat.isSheaf_of_isLimit (parallelPair (cechD F.1 V 1) 0)
    (fun j => by cases j; exacts [cechC_isSheaf F V 1, cechC_isSheaf F V 2]) hc

def cechCSheaf (F : TopCat.Sheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) (p : ℕ) :
    TopCat.Sheaf AddCommGrpCat.{u} X := ⟨cechC F.1 V p, cechC_isSheaf F V p⟩

def cechZ1Sheaf (F : TopCat.Sheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) :
    TopCat.Sheaf AddCommGrpCat.{u} X := ⟨cechZ1 F.1 V, cechZ1_isSheaf F V⟩

/-- `δ ∘ δ = 0` from degree 0 to degree 2. -/
theorem inter_le_two {n : ℕ} (U : Fin n → Opens X) {p : ℕ} (τ : Fin (p + 3) → Fin n) (k : Fin (p + 3)) (j : Fin (p + 2)) :
    inter U τ ≤ inter U (τ ∘ k.succAbove ∘ j.succAbove) :=
  (inter_le U τ k).trans (inter_le U (τ ∘ k.succAbove) j)

theorem altD_altD_apply (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (U : Fin n → Opens X) (p : ℕ)
    (y : AltCochain F U p) (τ : {τ : Fin (p + 3) → Fin n // StrictMono τ}) :
    altD F U (p + 1) (altD F U p y) τ = ∑ k : Fin (p + 3), ∑ j : Fin (p + 2),
      ((-1 : ℤ) ^ (k : ℕ) * (-1 : ℤ) ^ (j : ℕ)) • (F.map (homOfLE (inter_le_two U τ.1 k j)).op).hom
        (y ⟨τ.1 ∘ k.succAbove ∘ j.succAbove, (τ.2.comp (Fin.strictMono_succAbove k)).comp (Fin.strictMono_succAbove j)⟩) := by
  simp only [altD, map_sum, map_zsmul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change (F.map _ ≫ F.map _).hom _ = _
  rw [← F.map_comp]; rfl

theorem altD_altD_zero (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (U : Fin n → Opens X)
    (y : AltCochain F U 0) : altD F U 1 (altD F U 0 y) = 0 := by
  classical
  funext τ
  let Φ : Fin n → F.obj (op (inter U τ.1)) := fun i =>
    if h : inter U τ.1 ≤ inter U (fun _ : Fin (0 + 1) => i) then
      (F.map (homOfLE h).op).hom (y ⟨fun _ => i, fun a b hab => absurd hab (by omega)⟩) else 0
  have hΦ : ∀ (f : Fin (0 + 1) → Fin n) (hf : StrictMono f) (h : inter U τ.1 ≤ inter U f),
      (F.map (homOfLE h).op).hom (y ⟨f, hf⟩) = Φ (f 0) := by
    intro f hf h
    have e : f = fun _ => f 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    have hle : inter U τ.1 ≤ inter U (fun _ : Fin (0 + 1) => f 0) := by rw [← e]; exact h
    simp only [Φ, dite_eq_left_of_eq_true (eq_true hle)]
    have key : ∀ (g g' : Fin (0 + 1) → Fin n), g = g' → ∀ (hg : StrictMono g) (hg' : StrictMono g')
        (h₁ : inter U τ.1 ≤ inter U g) (h₂ : inter U τ.1 ≤ inter U g'),
        (F.map (homOfLE h₁).op).hom (y ⟨g, hg⟩) = (F.map (homOfLE h₂).op).hom (y ⟨g', hg'⟩) := by
      rintro g _ rfl hg hg' h₁ h₂; rfl
    exact key _ _ e _ _ _ _
  change _ = (0 : F.obj (op (inter U τ.1)))
  rw [altD_altD_apply F U 0 y τ]
  simp only [hΦ]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Function.comp_apply, Fin.succAbove_zero,
    Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.val_succ, Fin.val_zero]
  norm_num
  abel

/-- The augmentation `F ⟶ 𝒞⁰`: a section `s` over `U` goes to its restrictions `(s|_{(U ⊓ V)_σ})_σ`. -/
def cechAug (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) : F ⟶ cechC F V 0 where
  app U := AddCommGrpCat.ofHom (AddMonoidHom.pi fun σ => (F.map (homOfLE (inter_inf_le_self V σ.1 U.unop)).op).hom)
  naturality U U' f := by
    refine AddCommGrpCat.ext fun s => funext fun σ => ?_
    change (F.map _ ≫ F.map _).hom s = (F.map _ ≫ F.map _).hom s
    rw [← F.map_comp, ← F.map_comp]; rfl

/-- `δ⁰ : 𝒞⁰ ⟶ 𝒵¹`, the Čech differential, which lands in the cocycles. -/
def cechD0 (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) : cechC F V 0 ⟶ cechZ1 F V where
  app U := AddCommGrpCat.ofHom ((altDHom F (fun k => U.unop ⊓ V k) 0).codRestrict _
    (fun y => AddMonoidHom.mem_ker.mpr (altD_altD_zero F _ y)))
  naturality _ _ f := AddCommGrpCat.ext fun c => Subtype.ext (altD_cochainRes F V 0 (leOfHom f.unop) c)

/-- The augmentation on the open subspace `W`: `restr W F ⟶ restr W 𝒞⁰`. -/
def cechEps (W : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) :
    restr W F ⟶ restr W (cechCSheaf F V 0) :=
  ⟨Functor.whiskerLeft W.isOpenEmbedding.functor.op (cechAug F.1 V)⟩

/-- `δ⁰` on the open subspace `W`: `restr W 𝒞⁰ ⟶ restr W 𝒵¹`. -/
def cechDelta (W : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) :
    restr W (cechCSheaf F V 0) ⟶ restr W (cechZ1Sheaf F V) :=
  ⟨Functor.whiskerLeft W.isOpenEmbedding.functor.op (cechD0 F.1 V)⟩

/-! ## Three general facts about sheaves of abelian groups (not specific to Čech) -/

/-- A morphism of sheaves that is injective on every section is a monomorphism. -/
theorem sheaf_mono_of_injective {Y : TopCat.{u}} {A B : TopCat.Sheaf AddCommGrpCat.{u} Y} (f : A ⟶ B)
    (h : ∀ U : (Opens Y)ᵒᵖ, Function.Injective (f.hom.app U)) : Mono f := by
  apply (sheafToPresheaf _ _).mono_of_mono_map
  have : ∀ U, Mono (((sheafToPresheaf _ _).map f).app U) :=
    fun U => (AddCommGrpCat.mono_iff_injective _).mpr (h U)
  exact NatTrans.mono_of_mono_app _

/-- Exactness of `A ⟶ B ⟶ C` follows from exactness on sections (with `f` injective on sections). -/
theorem sheaf_exact_of_sections {Y : TopCat.{u}} {A B C : TopCat.Sheaf AddCommGrpCat.{u} Y}
    (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
    (hinj : ∀ U : (Opens Y)ᵒᵖ, Function.Injective (f.hom.app U))
    (hex : ∀ (U : (Opens Y)ᵒᵖ) (y : B.1.obj U), g.hom.app U y = 0 → ∃ x, f.hom.app U x = y) :
    (ShortComplex.mk f g w).Exact := by
  have hw : ∀ (U : (Opens Y)ᵒᵖ) (x : A.1.obj U), g.hom.app U (f.hom.app U x) = 0 := fun U x => by
    have := congrArg (fun φ : A ⟶ C => (φ.hom.app U).hom x) w
    simpa using this
  -- the inverse of `f` onto `ker g`, section by section
  let e : ∀ U : (Opens Y)ᵒᵖ, A.1.obj U ≃+ (g.hom.app U).hom.ker := fun U =>
    AddEquiv.ofBijective ((f.hom.app U).hom.codRestrict _ (fun x => AddMonoidHom.mem_ker.mpr (hw U x)))
      ⟨fun x x' h => hinj U (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨x, hx⟩ := hex U y (AddMonoidHom.mem_ker.mp hy)
        exact ⟨x, Subtype.ext hx⟩⟩
  have he : ∀ U (z : (g.hom.app U).hom.ker), f.hom.app U ((e U).symm z) = z.1 := fun U z =>
    congrArg Subtype.val ((e U).apply_symm_apply z)
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _ (fun {Z} k hk => ?_) ?_ ?_)
  · have hk' : ∀ (U : (Opens Y)ᵒᵖ) (z : Z.1.obj U), g.hom.app U (k.hom.app U z) = 0 := fun U z => by
      have := congrArg (fun φ : Z ⟶ C => (φ.hom.app U).hom z) hk
      simpa using this
    let L : ∀ U : (Opens Y)ᵒᵖ, Z.1.obj U →+ A.1.obj U := fun U =>
      (e U).symm.toAddMonoidHom.comp ((k.hom.app U).hom.codRestrict _ (fun z => AddMonoidHom.mem_ker.mpr (hk' U z)))
    have hL : ∀ U z, f.hom.app U (L U z) = k.hom.app U z := fun U z => he U _
    exact ⟨{ app := fun U => AddCommGrpCat.ofHom (L U)
             naturality := fun U U' φ => by
               refine AddCommGrpCat.ext fun z => hinj U' ?_
               change f.hom.app U' (L U' (Z.1.map φ z)) = f.hom.app U' (A.1.map φ (L U z))
               rw [hL]
               have h1 := ConcreteCategory.congr_hom (k.hom.naturality φ) z
               have h2 := ConcreteCategory.congr_hom (f.hom.naturality φ) (L U z)
               change k.hom.app U' (Z.1.map φ z) = B.1.map φ (k.hom.app U z) at h1
               change f.hom.app U' (A.1.map φ (L U z)) = B.1.map φ (f.hom.app U (L U z)) at h2
               rw [h1, h2, hL] }⟩
  · intro Z k hk
    apply Sheaf.hom_ext
    ext U z
    exact he U _
  · intro Z k hk m hm
    apply Sheaf.hom_ext
    ext U z
    apply hinj U
    have := congrArg (fun φ : Z ⟶ B => (φ.hom.app U).hom z) hm
    change f.hom.app U (m.hom.app U z) = k.hom.app U z at this
    rw [this]
    simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [he U]
    rfl

/-- A morphism of sheaves that is locally onto is an epimorphism. -/
theorem sheaf_epi_of_locally_surjective {Y : TopCat.{u}} {B C : TopCat.Sheaf AddCommGrpCat.{u} Y} (g : B ⟶ C)
    (h : ∀ (U : Opens Y) (z : C.1.obj (op U)) (x : Y), x ∈ U →
      ∃ (V : Opens Y) (hVU : V ≤ U), x ∈ V ∧ ∃ y : B.1.obj (op V), g.hom.app (op V) y = C.1.map (homOfLE hVU).op z) :
    Epi g := by
  have : Sheaf.IsLocallySurjective g := by
    constructor
    intro U z
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨V, hVU, hxV, y, hy⟩ := h U z x hx
    exact ⟨V, homOfLE hVU, ⟨y, hy⟩, hxV⟩
  exact Sheaf.epi_of_isLocallySurjective g

end ChainCech

open ChainCech

theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c := by
  sorry
