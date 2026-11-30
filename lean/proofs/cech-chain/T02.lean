import Mathlib

/-! Čech-chain target K4, team run T02 (platform v9.3, 4 Haiku workers, medium effort, the author's outline as hints v4).
    Assembled by the platform from the verified nodes; checked on AXLE (Lean 4.36.0 with Mathlib); AXLE adds only the `import Mathlib` line above. -/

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

namespace N8
theorem altD_aug_zero : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (U : Opens M) (s : I.1.obj (op U)) (τ : {τ : Fin 2 → Fin n // StrictMono τ}),
    altD I.1 (fun k => U ⊓ V k) 0 (fun σ => (I.1.map (homOfLE (inter_inf_le_self V σ.1 U)).op).hom s) τ = 0 := by
  intro M I n V U s τ
  have e : ∀ k : Fin 2, (I.1.map (homOfLE (inter_le (fun k => U ⊓ V k) τ.1 k)).op).hom ((I.1.map (homOfLE (inter_inf_le_self V (τ.1 ∘ k.succAbove) U)).op).hom s) = (I.1.map (homOfLE (inter_inf_le_self V τ.1 U)).op).hom s := by
    intro k
    change (I.1.map (homOfLE (inter_inf_le_self V (τ.1 ∘ k.succAbove) U)).op ≫ I.1.map (homOfLE (inter_le (fun k => U ⊓ V k) τ.1 k)).op).hom s = _
    rw [← I.1.map_comp]
    rfl
  show ∑ k : Fin 2, ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le (fun k => U ⊓ V k) τ.1 k)).op).hom ((I.1.map (homOfLE (inter_inf_le_self V (τ.1 ∘ k.succAbove) U)).op).hom s) = 0
  rw [Fin.sum_univ_two, e 0, e 1]
  simp
end N8
theorem altD_aug_zero : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (U : Opens M) (s : I.1.obj (op U)) (τ : {τ : Fin 2 → Fin n // StrictMono τ}),
    altD I.1 (fun k => U ⊓ V k) 0 (fun σ => (I.1.map (homOfLE (inter_inf_le_self V σ.1 U)).op).hom s) τ = 0
  := @N8.altD_aug_zero
namespace N5




/-- The augmentation followed by the Čech differential is zero, on the open subspace `⨆ V`. -/
theorem cechEps_comp_cechDelta_zero : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M),
    cechEps (⨆ k, V k) I V ≫ cechDelta (⨆ k, V k) I V = 0 := by
  intro M I n V
  apply Sheaf.hom_ext
  ext U z
  apply Subtype.ext
  funext τ
  exact altD_aug_zero I V _ z τ
end N5
theorem cechEps_comp_cechDelta_zero : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M),
    cechEps (⨆ k, V k) I V ≫ cechDelta (⨆ k, V k) I V = 0
  := @N5.cechEps_comp_cechDelta_zero
namespace N9
theorem cechEps_inj : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (U : (Opens ((Opens.toTopCat M).obj (⨆ k, V k)))ᵒᵖ), Function.Injective ((cechEps (⨆ k, V k) I V).hom.app U) := by
  intro M I n V U
  have key : ∀ (U' : Opens M), U' ≤ ⨆ k, V k → ∀ (s t : I.1.obj (op U')),
      (∀ k : Fin n, (I.1.map (homOfLE (inter_inf_le_self V (fun _ : Fin (0 + 1) => k) U')).op).hom s =
        (I.1.map (homOfLE (inter_inf_le_self V (fun _ : Fin (0 + 1) => k) U')).op).hom t) → s = t := by
    intro U' hU'V s t hst
    have hc : ∀ k : Fin n, inter (fun j => U' ⊓ V j) (fun _ : Fin (0 + 1) => k) = U' ⊓ V k := fun k => by
      unfold inter
      exact iInf_const
    have hcov : U' ≤ ⨆ k, inter (fun j => U' ⊓ V j) (fun _ : Fin (0 + 1) => k) :=
      (inf_eq_left.mpr hU'V).symm.le.trans ((le_of_eq (inf_iSup_eq _ _)).trans
        (le_of_eq (iSup_congr fun k => (hc k).symm)))
    exact TopCat.Sheaf.eq_of_locally_eq' I (fun k => inter (fun j => U' ⊓ V j) (fun _ : Fin (0 + 1) => k))
      U' (fun k => homOfLE (inter_inf_le_self V (fun _ : Fin (0 + 1) => k) U')) hcov s t hst
  intro a b hab
  have hU'V : (⨆ k, V k : Opens M).isOpenEmbedding.functor.obj U.unop ≤ ⨆ k, V k := by
    intro x hx
    simp only [Topology.IsOpenEmbedding.functor, IsOpenMap.functor] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  refine key _ hU'V a b (fun k => ?_)
  have hm : StrictMono (fun _ : Fin (0 + 1) => k) := fun i j hij => absurd hij (by omega)
  exact congrFun hab ⟨fun _ => k, hm⟩
end N9
theorem cechEps_inj : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (U : (Opens ((Opens.toTopCat M).obj (⨆ k, V k)))ᵒᵖ), Function.Injective ((cechEps (⨆ k, V k) I V).hom.app U)
  := @N9.cechEps_inj
namespace N10
theorem t02x_res_inj {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {P Q : Opens X}
    (h1 : Q ≤ P) (h2 : P ≤ Q) : Function.Injective (F.map (homOfLE h1).op).hom := by
  have key : ∀ z : F.obj (op P), (F.map (homOfLE h2).op).hom ((F.map (homOfLE h1).op).hom z) = z := by
    intro z
    have e : (homOfLE h1).op ≫ (homOfLE h2).op = 𝟙 (op P) := Subsingleton.elim _ _
    change (F.map (homOfLE h1).op ≫ F.map (homOfLE h2).op).hom z = z
    rw [← F.map_comp, e, F.map_id]
    rfl
  intro a b hab
  have h := congrArg (F.map (homOfLE h2).op).hom hab
  rwa [key, key] at h

theorem t02x_res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (z : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom z)
      = (F.map (homOfLE (hAB.trans hBC)).op).hom z := by
  have e : (homOfLE hBC).op ≫ (homOfLE hAB).op = (homOfLE (hAB.trans hBC)).op :=
    Subsingleton.elim _ _
  change (F.map (homOfLE hBC).op ≫ F.map (homOfLE hAB).op).hom z = _
  rw [← F.map_comp, e]

theorem t02x_const_mono {n : ℕ} (k : Fin n) : StrictMono (fun _ : Fin (0 + 1) => k) :=
  fun a b hab => absurd hab (by omega)

theorem t02x_single_le {M : TopCat.{u}} {n : ℕ} (V : Fin n → Opens M) (U' : Opens M) (k : Fin n) :
    U' ⊓ V k ≤ inter (fun j => U' ⊓ V j) (fun _ : Fin (0 + 1) => k) :=
  le_iInf fun _ => le_rfl

theorem t02x_transport {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ}
    (U : Fin n → Opens M) (y : AltCochain F U 0)
    (k : Fin n) (τ : {σ : Fin (0 + 1) → Fin n // StrictMono σ}) (hτ : τ.1 = fun _ => k)
    (h : inter U τ.1 ≤ inter U (fun _ => k)) :
    (F.map (homOfLE h).op).hom (y ⟨fun _ => k, t02x_const_mono k⟩) = y τ := by
  obtain ⟨τf, hτs⟩ := τ
  change τf = fun _ => k at hτ
  subst hτ
  have e : homOfLE h = 𝟙 _ := Subsingleton.elim _ _
  rw [e, op_id, F.map_id]
  rfl

theorem t02x_term {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ}
    (U : Fin n → Opens M) (y : AltCochain F U 0) (f : Fin 2 → Fin n) (hf : StrictMono f)
    (m : Fin 2) (k : Fin n) (hk : f ∘ m.succAbove = fun _ => k)
    (h : inter U f ≤ inter U (fun _ => k)) :
    (F.map (homOfLE (inter_le U f m)).op).hom (y ⟨f ∘ m.succAbove, hf.comp (Fin.strictMono_succAbove m)⟩)
      = (F.map (homOfLE h).op).hom (y ⟨fun _ => k, t02x_const_mono k⟩) := by
  have h' : inter U (f ∘ m.succAbove) ≤ inter U (fun _ => k) := le_of_eq (congrArg (inter U) hk)
  have key := t02x_transport F U y k ⟨f ∘ m.succAbove, hf.comp (Fin.strictMono_succAbove m)⟩ hk h'
  rw [← key, t02x_res_comp F (inter_le U f m) h']

theorem t02x_alt1 {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ}
    (U : Fin n → Opens M) (y : AltCochain F U 0) (f : Fin 2 → Fin n) (hf : StrictMono f) :
    altD F U 0 y ⟨f, hf⟩
      = (F.map (homOfLE (inter_le U f 0)).op).hom (y ⟨f ∘ Fin.succAbove 0, hf.comp (Fin.strictMono_succAbove 0)⟩)
        + (-1 : ℤ) • (F.map (homOfLE (inter_le U f 1)).op).hom
            (y ⟨f ∘ Fin.succAbove 1, hf.comp (Fin.strictMono_succAbove 1)⟩) := by
  simp only [altD, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, pow_zero, pow_one, one_smul,
    Fin.val_zero, Fin.val_one, Fin.succ_zero_eq_one]

theorem t02x_cocycle {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ}
    (U : Fin n → Opens M) (y : AltCochain I.1 U 0) (hy : altD I.1 U 0 y = 0)
    (i j : Fin n) (hij : i < j)
    (h1 : inter U ![i, j] ≤ inter U (fun _ => j)) (h2 : inter U ![i, j] ≤ inter U (fun _ => i)) :
    (I.1.map (homOfLE h1).op).hom (y ⟨fun _ => j, t02x_const_mono j⟩)
      = (I.1.map (homOfLE h2).op).hom (y ⟨fun _ => i, t02x_const_mono i⟩) := by
  have hσ : StrictMono (![i, j] : Fin 2 → Fin n) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have h0 : altD I.1 U 0 y ⟨![i, j], hσ⟩ = 0 := congrArg (fun c => c ⟨![i, j], hσ⟩) hy
  rw [t02x_alt1] at h0
  have e0 := t02x_term I.1 U y ![i, j] hσ 0 j (by funext a; fin_cases a; rfl) h1
  have e1 := t02x_term I.1 U y ![i, j] hσ 1 i (by funext a; fin_cases a; rfl) h2
  rw [e0, e1] at h0
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)

theorem t02x_core {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (U' : Opens M)
    (y : AltCochain I.1 (fun k => U' ⊓ V k) 0) (hy : altD I.1 (fun k => U' ⊓ V k) 0 y = 0)
    (sec : ∀ k : Fin n, I.1.obj (op (U' ⊓ V k)))
    (hsec : ∀ k : Fin n, sec k = (I.1.map (homOfLE (t02x_single_le V U' k)).op).hom
      (y ⟨fun _ => k, t02x_const_mono k⟩))
    (i j : Fin n) (hij : i < j) (P : Opens M) (hP1 : P ≤ U' ⊓ V i) (hP2 : P ≤ U' ⊓ V j)
    (hQP : inter (fun k => U' ⊓ V k) ![i, j] ≤ P) :
    (I.1.map (homOfLE hP1).op).hom (sec i) = (I.1.map (homOfLE hP2).op).hom (sec j) := by
  have hPQ : P ≤ inter (fun k => U' ⊓ V k) ![i, j] :=
    le_iInf fun k => by fin_cases k; exacts [hP1, hP2]
  apply t02x_res_inj I.1 hQP hPQ
  rw [hsec i, hsec j, t02x_res_comp I.1 hP1 (t02x_single_le V U' i),
    t02x_res_comp I.1 hP2 (t02x_single_le V U' j),
    t02x_res_comp I.1 hQP (hP1.trans (t02x_single_le V U' i)),
    t02x_res_comp I.1 hQP (hP2.trans (t02x_single_le V U' j))]
  exact (t02x_cocycle I (fun k => U' ⊓ V k) y hy i j hij
    (hQP.trans (hP2.trans (t02x_single_le V U' j)))
    (hQP.trans (hP1.trans (t02x_single_le V U' i)))).symm

theorem t02x_exact_aux {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (U' : Opens M) (hU : U' ≤ ⨆ k, V k) (y : AltCochain I.1 (fun k => U' ⊓ V k) 0)
    (hy : altD I.1 (fun k => U' ⊓ V k) 0 y = 0) :
    ∃ x : I.1.obj (op U'), ∀ σ : {σ : Fin (0 + 1) → Fin n // StrictMono σ},
      (I.1.map (homOfLE (inter_inf_le_self V σ.1 U')).op).hom x = y σ := by
  obtain ⟨sec, hsec⟩ : ∃ sec : ∀ k : Fin n, I.1.obj (op (U' ⊓ V k)),
      ∀ k : Fin n, sec k = (I.1.map (homOfLE (t02x_single_le V U' k)).op).hom
        (y ⟨fun _ => k, t02x_const_mono k⟩) :=
    ⟨fun k => (I.1.map (homOfLE (t02x_single_le V U' k)).op).hom (y ⟨fun _ => k, t02x_const_mono k⟩),
      fun k => rfl⟩
  have hcov : U' ≤ ⨆ k, U' ⊓ V k :=
    (le_of_eq (inf_eq_left.mpr hU).symm).trans (le_of_eq (inf_iSup_eq U' V))
  have hcompat : TopCat.Presheaf.IsCompatible I.1 (fun k => U' ⊓ V k) sec := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact t02x_core I V U' y hy sec hsec i j h ((U' ⊓ V i) ⊓ (U' ⊓ V j)) inf_le_left inf_le_right
        (le_inf (iInf_le _ 0) (iInf_le _ 1))
    · rfl
    · exact (t02x_core I V U' y hy sec hsec j i h ((U' ⊓ V i) ⊓ (U' ⊓ V j)) inf_le_right inf_le_left
        (le_inf (iInf_le _ 1) (iInf_le _ 0))).symm
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' I (fun k => U' ⊓ V k) U'
    (fun k => homOfLE (inf_le_left : U' ⊓ V k ≤ U')) hcov sec hcompat
  refine ⟨s, fun σ => ?_⟩
  have hτ : σ.1 = fun _ => σ.1 0 := funext fun a => by rw [Fin.fin_one_eq_zero a]
  have hAB : inter (fun k => U' ⊓ V k) σ.1 ≤ U' ⊓ V (σ.1 0) := iInf_le _ 0
  calc (I.1.map (homOfLE (inter_inf_le_self V σ.1 U')).op).hom s
      = (I.1.map (homOfLE hAB).op).hom ((I.1.map (homOfLE (inf_le_left : U' ⊓ V (σ.1 0) ≤ U')).op).hom s) :=
        (t02x_res_comp I.1 hAB inf_le_left s).symm
    _ = (I.1.map (homOfLE hAB).op).hom (sec (σ.1 0)) := by rw [hs (σ.1 0)]
    _ = (I.1.map (homOfLE (hAB.trans (t02x_single_le V U' (σ.1 0)))).op).hom
          (y ⟨fun _ => σ.1 0, t02x_const_mono _⟩) := by
        rw [hsec, t02x_res_comp]
    _ = y σ := t02x_transport I.1 (fun k => U' ⊓ V k) y (σ.1 0) σ hτ _

theorem cechEps_exact_on_sections : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ}
    (V : Fin n → Opens M) (U : (Opens ((Opens.toTopCat M).obj (⨆ k, V k)))ᵒᵖ)
    (y : (restr (⨆ k, V k) (cechCSheaf I V 0)).1.obj U),
    (cechDelta (⨆ k, V k) I V).hom.app U y = 0 → ∃ x, (cechEps (⨆ k, V k) I V).hom.app U x = y := by
  intro M I n V U y hy
  have hU : (⨆ k, V k).isOpenEmbedding.functor.obj U.unop ≤ ⨆ k, V k := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := hx
    exact t.2
  have hy' : altD I.1 (fun k => (⨆ k, V k).isOpenEmbedding.functor.obj U.unop ⊓ V k) 0 y = 0 :=
    congrArg Subtype.val hy
  obtain ⟨x, hx⟩ := t02x_exact_aux I V _ hU y hy'
  exact ⟨x, funext hx⟩
end N10
theorem cechEps_exact_on_sections : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (U : (Opens ((Opens.toTopCat M).obj (⨆ k, V k)))ᵒᵖ) (y : (restr (⨆ k, V k) (cechCSheaf I V 0)).1.obj U), (cechDelta (⨆ k, V k) I V).hom.app U y = 0 → ∃ x, (cechEps (⨆ k, V k) I V).hom.app U x = y
  := @N10.cechEps_exact_on_sections
namespace N12
def lo_rsF {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B : Opens M} (h : A ≤ B)
    (x : F.obj (op B)) : F.obj (op A) :=
  (F.map (homOfLE h).op).hom x

theorem lo_rsF_self {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A : Opens M}
    (h : A ≤ A) (x : F.obj (op A)) : lo_rsF F h x = x := by
  have e : homOfLE h = 𝟙 A := rfl
  unfold lo_rsF
  rw [e, op_id, F.map_id]
  rfl

theorem lo_rsF_comp {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B C : Opens M}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    lo_rsF F h1 (lo_rsF F h2 x) = lo_rsF F (h1.trans h2) x := by
  unfold lo_rsF
  change (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x = _
  rw [← F.map_comp]
  rfl

theorem lo_rsF_neg {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B : Opens M} (h : A ≤ B)
    (x : F.obj (op B)) : lo_rsF F h (-x) = -lo_rsF F h x :=
  map_neg (F.map (homOfLE h).op).hom x

theorem lo_rsF_sub {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B : Opens M} (h : A ≤ B)
    (x y : F.obj (op B)) : lo_rsF F h (x - y) = lo_rsF F h x - lo_rsF F h y :=
  map_sub (F.map (homOfLE h).op).hom x y

theorem lo_rsF_add {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B : Opens M} (h : A ≤ B)
    (x y : F.obj (op B)) : lo_rsF F h (x + y) = lo_rsF F h x + lo_rsF F h y :=
  map_add (F.map (homOfLE h).op).hom x y

theorem lo_rsF_zero {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B : Opens M} (h : A ≤ B) :
    lo_rsF F h 0 = 0 :=
  map_zero (F.map (homOfLE h).op).hom

theorem lo_comb1 {G : Type*} [AddCommGroup G] {A B Z : G} (h : Z - A + B = 0) : A - B = Z := by
  rw [← sub_eq_zero, show A - B - Z = -(Z - A + B) by abel, h, neg_zero]

theorem lo_comb2 {G : Type*} [AddCommGroup G] {A B Z : G} (h : A - Z + B = 0) : A - -B = Z := by
  rw [← sub_eq_zero, show A - -B - Z = A - Z + B by abel, h]

theorem lo_comb3 {G : Type*} [AddCommGroup G] {A B Z : G} (h : A - B + Z = 0) : -A - -B = Z := by
  rw [← sub_eq_zero, show -A - -B - Z = -(A - B + Z) by abel, h, neg_zero]

theorem lo_pair_le {M : TopCat.{u}} {n : ℕ} (H : Fin n → Opens M) (x y : Fin n) :
    H x ⊓ H y ≤ inter H ![x, y] := by
  unfold inter
  refine le_iInf fun k => ?_
  fin_cases k
  · exact inf_le_left
  · exact inf_le_right

theorem lo_inter_le_apply {M : TopCat.{u}} {n : ℕ} (H : Fin n → Opens M) {p : ℕ} (τ : Fin (p + 1) → Fin n)
    (k : Fin (p + 1)) : inter H τ ≤ H (τ k) :=
  iInf_le (fun j => H (τ j)) k

theorem lo_inter_le_inter_of {M : TopCat.{u}} {n : ℕ} (H : Fin n → Opens M) {p q : ℕ} (τ : Fin (p + 1) → Fin n)
    (σ : Fin (q + 1) → Fin n) (h : ∀ k, ∃ j, H (τ j) ≤ H (σ k)) : inter H τ ≤ inter H σ := by
  unfold inter
  refine le_iInf fun k => ?_
  obtain ⟨j, hj⟩ := h k
  exact (iInf_le (fun i => H (τ i)) j).trans hj

theorem lo_mono2 {n : ℕ} {x y : Fin n} (h : x < y) : StrictMono ![x, y] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem lo_mono3 {n : ℕ} {x y w : Fin n} (h1 : x < y) (h2 : y < w) : StrictMono ![x, y, w] := by
  have h3 : x < w := h1.trans h2
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

def lo_coneG {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (H : Fin n → Opens M) (a : Fin n)
    (hH : ∀ k, H k ≤ H a) (z : AltCochain I.1 H 1) (γ : Fin n) : I.1.obj (op (H γ)) :=
  if h : a < γ then
    lo_rsF I.1 (le_inf (hH γ) le_rfl) (lo_rsF I.1 (lo_pair_le H a γ) (z ⟨![a, γ], lo_mono2 h⟩))
  else if h' : γ < a then
    -lo_rsF I.1 (le_inf le_rfl (hH γ)) (lo_rsF I.1 (lo_pair_le H γ a) (z ⟨![γ, a], lo_mono2 h'⟩))
  else 0

theorem lo_coneG_gt {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (H : Fin n → Opens M)
    (a : Fin n) (hH : ∀ k, H k ≤ H a) (z : AltCochain I.1 H 1) {γ : Fin n} (h : a < γ) :
    lo_coneG I H a hH z γ
      = lo_rsF I.1 (le_inf (hH γ) le_rfl) (lo_rsF I.1 (lo_pair_le H a γ) (z ⟨![a, γ], lo_mono2 h⟩)) :=
  dif_pos h

theorem lo_coneG_lt {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (H : Fin n → Opens M)
    (a : Fin n) (hH : ∀ k, H k ≤ H a) (z : AltCochain I.1 H 1) {γ : Fin n} (h : γ < a) :
    lo_coneG I H a hH z γ
      = -lo_rsF I.1 (le_inf le_rfl (hH γ)) (lo_rsF I.1 (lo_pair_le H γ a) (z ⟨![γ, a], lo_mono2 h⟩)) := by
  unfold lo_coneG
  rw [dif_neg (not_lt.mpr h.le), dif_pos h]

theorem lo_coneG_eq {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (H : Fin n → Opens M)
    (a : Fin n) (hH : ∀ k, H k ≤ H a) (z : AltCochain I.1 H 1) {γ : Fin n} (h : a = γ) :
    lo_coneG I H a hH z γ = 0 := by
  subst h
  unfold lo_coneG
  rw [dif_neg (lt_irrefl a), dif_neg (lt_irrefl a)]

theorem lo_collapse_gt {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (H : Fin n → Opens M)
    (a : Fin n) (hH : ∀ k, H k ≤ H a) (z : AltCochain I.1 H 1) {γ : Fin n} (h : a < γ) {T : Opens M}
    (hT : T ≤ H γ) :
    lo_rsF I.1 hT (lo_coneG I H a hH z γ)
      = lo_rsF I.1 (hT.trans ((le_inf (hH γ) le_rfl).trans (lo_pair_le H a γ))) (z ⟨![a, γ], lo_mono2 h⟩) := by
  rw [lo_coneG_gt I H a hH z h, lo_rsF_comp, lo_rsF_comp]

theorem lo_collapse_lt {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (H : Fin n → Opens M)
    (a : Fin n) (hH : ∀ k, H k ≤ H a) (z : AltCochain I.1 H 1) {γ : Fin n} (h : γ < a) {T : Opens M}
    (hT : T ≤ H γ) :
    lo_rsF I.1 hT (lo_coneG I H a hH z γ)
      = -lo_rsF I.1 (hT.trans ((le_inf le_rfl (hH γ)).trans (lo_pair_le H γ a))) (z ⟨![γ, a], lo_mono2 h⟩) := by
  rw [lo_coneG_lt I H a hH z h, lo_rsF_neg, lo_rsF_comp, lo_rsF_comp]

theorem lo_zc_eq {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (H : Fin n → Opens M)
    (z : AltCochain I.1 H 1) (τ τ' : Fin 2 → Fin n) (p : StrictMono τ) (p' : StrictMono τ') (hτ : τ = τ')
    {T : Opens M} (h : T ≤ inter H τ) (h' : T ≤ inter H τ') :
    lo_rsF I.1 h (z ⟨τ, p⟩) = lo_rsF I.1 h' (z ⟨τ', p'⟩) := by
  subst hτ
  rfl

theorem lo_tri {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (H : Fin n → Opens M)
    (z : AltCochain I.1 H 1) (hz : altD I.1 H 1 z = 0) (σ : Fin 3 → Fin n) (hσ : StrictMono σ) :
    lo_rsF I.1 (inter_le H σ 0) (z ⟨σ ∘ Fin.succAbove 0, hσ.comp (Fin.strictMono_succAbove 0)⟩)
      - lo_rsF I.1 (inter_le H σ 1) (z ⟨σ ∘ Fin.succAbove 1, hσ.comp (Fin.strictMono_succAbove 1)⟩)
      + lo_rsF I.1 (inter_le H σ 2) (z ⟨σ ∘ Fin.succAbove 2, hσ.comp (Fin.strictMono_succAbove 2)⟩) = 0 := by
  have h : ∑ k : Fin (1 + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      lo_rsF I.1 (inter_le H σ k) (z ⟨σ ∘ Fin.succAbove k, hσ.comp (Fin.strictMono_succAbove k)⟩) = 0 :=
    congrFun hz ⟨σ, hσ⟩
  rw [Fin.sum_univ_three] at h
  norm_num at h
  simpa [sub_eq_add_neg] using h

theorem lo_altD0 {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (H : Fin n → Opens M)
    (b : AltCochain I.1 H 0) (τ : Fin 2 → Fin n) (p : StrictMono τ) :
    altD I.1 H 0 b ⟨τ, p⟩
      = lo_rsF I.1 (inter_le H τ 0) (b ⟨τ ∘ Fin.succAbove 0, p.comp (Fin.strictMono_succAbove 0)⟩)
        - lo_rsF I.1 (inter_le H τ 1) (b ⟨τ ∘ Fin.succAbove 1, p.comp (Fin.strictMono_succAbove 1)⟩) := by
  have h : ∑ k : Fin (0 + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      lo_rsF I.1 (inter_le H τ k) (b ⟨τ ∘ Fin.succAbove k, p.comp (Fin.strictMono_succAbove k)⟩)
        = altD I.1 H 0 b ⟨τ, p⟩ := rfl
  rw [← h, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

theorem lo_key_pair {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (H : Fin n → Opens M)
    (a : Fin n) (hH : ∀ k, H k ≤ H a) (z : AltCochain I.1 H 1) (hz : altD I.1 H 1 z = 0)
    (τ : Fin 2 → Fin n) (p : StrictMono τ) :
    lo_rsF I.1 (lo_inter_le_apply H τ 1) (lo_coneG I H a hH z (τ 1))
      - lo_rsF I.1 (lo_inter_le_apply H τ 0) (lo_coneG I H a hH z (τ 0)) = z ⟨τ, p⟩ := by
  have hβγ : τ 0 < τ 1 := p (by decide)
  rcases lt_trichotomy a (τ 0) with h0 | h0 | h0
  · -- a < τ 0 < τ 1
    have h1 : a < τ 1 := h0.trans hβγ
    rw [lo_collapse_gt I H a hH z h1 (lo_inter_le_apply H τ 1),
      lo_collapse_gt I H a hH z h0 (lo_inter_le_apply H τ 0)]
    have hA1 : inter H τ ≤ inter H ![a, τ 1] :=
      lo_inter_le_inter_of H τ _ (fun k => by fin_cases k; exacts [⟨0, hH _⟩, ⟨1, le_rfl⟩])
    have hA0 : inter H τ ≤ inter H ![a, τ 0] :=
      lo_inter_le_inter_of H τ _ (fun k => by fin_cases k; exacts [⟨0, hH _⟩, ⟨0, le_rfl⟩])
    have hle : inter H τ ≤ inter H ![a, τ 0, τ 1] :=
      lo_inter_le_inter_of H τ _ (fun k => by fin_cases k; exacts [⟨0, hH _⟩, ⟨0, le_rfl⟩, ⟨1, le_rfl⟩])
    have E := congrArg (lo_rsF I.1 hle) (lo_tri I H z hz ![a, τ 0, τ 1] (lo_mono3 h0 hβγ))
    rw [lo_rsF_zero, lo_rsF_add, lo_rsF_sub, lo_rsF_comp, lo_rsF_comp, lo_rsF_comp] at E
    rw [lo_zc_eq I H z (![a, τ 0, τ 1] ∘ Fin.succAbove 0) τ _ p
      (by funext i; fin_cases i <;> rfl) _ (le_refl (inter H τ)), lo_rsF_self] at E
    rw [lo_zc_eq I H z (![a, τ 0, τ 1] ∘ Fin.succAbove 1) (![a, τ 1]) _ (lo_mono2 h1)
      (by funext i; fin_cases i <;> rfl) _ hA1] at E
    rw [lo_zc_eq I H z (![a, τ 0, τ 1] ∘ Fin.succAbove 2) (![a, τ 0]) _ (lo_mono2 h0)
      (by funext i; fin_cases i <;> rfl) _ hA0] at E
    exact lo_comb1 E
  · -- a = τ 0
    rw [lo_coneG_eq I H a hH z h0, lo_rsF_zero, sub_zero,
      lo_collapse_gt I H a hH z (by rw [h0]; exact hβγ) (lo_inter_le_apply H τ 1)]
    exact (lo_zc_eq I H z (![a, τ 1]) τ (lo_mono2 (by rw [h0]; exact hβγ)) p
      (by funext i; fin_cases i <;> simp [h0]) _ (le_refl _)).trans (lo_rsF_self I.1 _ _)
  · rcases lt_trichotomy a (τ 1) with h1 | h1 | h1
    · -- τ 0 < a < τ 1
      rw [lo_collapse_gt I H a hH z h1 (lo_inter_le_apply H τ 1),
        lo_collapse_lt I H a hH z h0 (lo_inter_le_apply H τ 0)]
      have hσ : StrictMono ![τ 0, a, τ 1] := lo_mono3 h0 h1
      have hle : inter H τ ≤ inter H ![τ 0, a, τ 1] :=
        lo_inter_le_inter_of H τ _ (fun k => by fin_cases k; exacts [⟨0, le_rfl⟩, ⟨0, hH _⟩, ⟨1, le_rfl⟩])
      have hA1 : inter H τ ≤ inter H ![a, τ 1] :=
        lo_inter_le_inter_of H τ _ (fun k => by fin_cases k; exacts [⟨0, hH _⟩, ⟨1, le_rfl⟩])
      have hB : inter H τ ≤ inter H ![τ 0, a] :=
        lo_inter_le_inter_of H τ _ (fun k => by fin_cases k; exacts [⟨0, le_rfl⟩, ⟨0, hH _⟩])
      have E := congrArg (lo_rsF I.1 hle) (lo_tri I H z hz ![τ 0, a, τ 1] hσ)
      rw [lo_rsF_zero, lo_rsF_add, lo_rsF_sub, lo_rsF_comp, lo_rsF_comp, lo_rsF_comp] at E
      rw [lo_zc_eq I H z (![τ 0, a, τ 1] ∘ Fin.succAbove 0) (![a, τ 1]) _ (lo_mono2 h1)
        (by funext i; fin_cases i <;> rfl) _ hA1] at E
      rw [lo_zc_eq I H z (![τ 0, a, τ 1] ∘ Fin.succAbove 1) τ _ p
        (by funext i; fin_cases i <;> rfl) _ (le_refl (inter H τ)), lo_rsF_self] at E
      rw [lo_zc_eq I H z (![τ 0, a, τ 1] ∘ Fin.succAbove 2) (![τ 0, a]) _ (lo_mono2 h0)
        (by funext i; fin_cases i <;> rfl) _ hB] at E
      exact lo_comb2 E
    · -- a = τ 1
      rw [lo_coneG_eq I H a hH z h1, lo_rsF_zero, zero_sub,
        lo_collapse_lt I H a hH z h0 (lo_inter_le_apply H τ 0), neg_neg]
      exact (lo_zc_eq I H z (![τ 0, a]) τ (lo_mono2 h0) p
        (by funext i; fin_cases i <;> simp [h1]) _ (le_refl _)).trans (lo_rsF_self I.1 _ _)
    · -- τ 0 < τ 1 < a
      rw [lo_collapse_lt I H a hH z h1 (lo_inter_le_apply H τ 1),
        lo_collapse_lt I H a hH z h0 (lo_inter_le_apply H τ 0)]
      have hσ : StrictMono ![τ 0, τ 1, a] := lo_mono3 hβγ h1
      have hle : inter H τ ≤ inter H ![τ 0, τ 1, a] :=
        lo_inter_le_inter_of H τ _ (fun k => by fin_cases k; exacts [⟨0, le_rfl⟩, ⟨1, le_rfl⟩, ⟨0, hH _⟩])
      have hC1 : inter H τ ≤ inter H ![τ 1, a] :=
        lo_inter_le_inter_of H τ _ (fun k => by fin_cases k; exacts [⟨1, le_rfl⟩, ⟨1, hH _⟩])
      have hC0 : inter H τ ≤ inter H ![τ 0, a] :=
        lo_inter_le_inter_of H τ _ (fun k => by fin_cases k; exacts [⟨0, le_rfl⟩, ⟨0, hH _⟩])
      have E := congrArg (lo_rsF I.1 hle) (lo_tri I H z hz ![τ 0, τ 1, a] hσ)
      rw [lo_rsF_zero, lo_rsF_add, lo_rsF_sub, lo_rsF_comp, lo_rsF_comp, lo_rsF_comp] at E
      rw [lo_zc_eq I H z (![τ 0, τ 1, a] ∘ Fin.succAbove 0) (![τ 1, a]) _ (lo_mono2 h1)
        (by funext i; fin_cases i <;> rfl) _ hC1] at E
      rw [lo_zc_eq I H z (![τ 0, τ 1, a] ∘ Fin.succAbove 1) (![τ 0, a]) _ (lo_mono2 h0)
        (by funext i; fin_cases i <;> rfl) _ hC0] at E
      rw [lo_zc_eq I H z (![τ 0, τ 1, a] ∘ Fin.succAbove 2) τ _ p
        (by funext i; fin_cases i <;> rfl) _ (le_refl (inter H τ)), lo_rsF_self] at E
      exact lo_comb3 E

theorem lo_cone_aux {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (H : Fin n → Opens M)
    (a : Fin n) (hH : ∀ k, H k ≤ H a) (z : AltCochain I.1 H 1) (hz : altD I.1 H 1 z = 0) :
    ∃ b : AltCochain I.1 H 0, altD I.1 H 0 b = z := by
  let b : AltCochain I.1 H 0 := fun σ => lo_rsF I.1 (lo_inter_le_apply H σ.1 0) (lo_coneG I H a hH z (σ.1 0))
  refine ⟨b, ?_⟩
  funext σ
  obtain ⟨τ, p⟩ := σ
  rw [lo_altD0 I H b τ p]
  show lo_rsF I.1 (inter_le H τ 0)
      (lo_rsF I.1 (lo_inter_le_apply H (τ ∘ Fin.succAbove 0) 0) (lo_coneG I H a hH z ((τ ∘ Fin.succAbove 0) 0)))
    - lo_rsF I.1 (inter_le H τ 1)
      (lo_rsF I.1 (lo_inter_le_apply H (τ ∘ Fin.succAbove 1) 0) (lo_coneG I H a hH z ((τ ∘ Fin.succAbove 1) 0)))
    = z ⟨τ, p⟩
  rw [lo_rsF_comp, lo_rsF_comp]
  exact lo_key_pair I H a hH z hz τ p

theorem cech_locally_onto : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (U : Opens ((Opens.toTopCat M).obj (⨆ k, V k))) (z : (restr (⨆ k, V k) (cechZ1Sheaf I V)).1.obj (op U)) (x : ↑((Opens.toTopCat M).obj (⨆ k, V k))), x ∈ U → ∃ (V' : Opens ↑((Opens.toTopCat M).obj (⨆ k, V k))) (hVU : V' ≤ U), x ∈ V' ∧ ∃ y : (restr (⨆ k, V k) (cechCSheaf I V 0)).1.obj (op V'), (cechDelta (⨆ k, V k) I V).hom.app (op V') y = (restr (⨆ k, V k) (cechZ1Sheaf I V)).1.map (homOfLE hVU).op z := by
  intro M I n V U z x hx
  obtain ⟨a, ha⟩ := (Opens.mem_iSup).mp x.2
  obtain ⟨V', hV'⟩ : ∃ V' : Opens ↑((Opens.toTopCat M).obj (⨆ k, V k)),
      V' = U ⊓ ⟨Subtype.val ⁻¹' (V a : Set M), (V a).isOpen.preimage continuous_subtype_val⟩ := ⟨_, rfl⟩
  have hVU : V' ≤ U := by
    rw [hV']
    exact inf_le_left
  have hxV' : x ∈ V' := by
    rw [hV']
    exact ⟨hx, ha⟩
  have hQ : (⨆ k, V k : Opens M).isOpenEmbedding.functor.obj V' ≤ V a := by
    intro m hm
    simp only [Topology.IsOpenEmbedding.functor, IsOpenMap.functor] at hm
    obtain ⟨y, hy, rfl⟩ := hm
    rw [hV'] at hy
    exact hy.2
  have h1 : (⨆ k, V k : Opens M).isOpenEmbedding.functor.obj V'
      ≤ (⨆ k, V k : Opens M).isOpenEmbedding.functor.obj U :=
    leOfHom ((⨆ k, V k : Opens M).isOpenEmbedding.functor.map (homOfLE hVU))
  have hz : altD I.1 (fun k => (⨆ k, V k : Opens M).isOpenEmbedding.functor.obj U ⊓ V k) 1
      (Subtype.val z) = 0 :=
    AddMonoidHom.mem_ker.mp (Subtype.property z)
  have hz' : altD I.1 (fun k => (⨆ k, V k : Opens M).isOpenEmbedding.functor.obj V' ⊓ V k) 1
      (cochainRes I.1 V 1 h1 (Subtype.val z)) = 0 := by
    rw [altD_cochainRes, hz, map_zero]
  have hH : ∀ k, (fun k => (⨆ k, V k : Opens M).isOpenEmbedding.functor.obj V' ⊓ V k) k
      ≤ (fun k => (⨆ k, V k : Opens M).isOpenEmbedding.functor.obj V' ⊓ V k) a :=
    fun k => le_inf inf_le_left (inf_le_left.trans hQ)
  obtain ⟨b, hb⟩ := lo_cone_aux I (fun k => (⨆ k, V k : Opens M).isOpenEmbedding.functor.obj V' ⊓ V k) a hH
    (cochainRes I.1 V 1 h1 (Subtype.val z)) hz'
  refine ⟨V', hVU, hxV', b, ?_⟩
  exact Subtype.ext hb
end N12
theorem cech_locally_onto : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (U : Opens ((Opens.toTopCat M).obj (⨆ k, V k))) (z : (restr (⨆ k, V k) (cechZ1Sheaf I V)).1.obj (op U)) (x : ↑((Opens.toTopCat M).obj (⨆ k, V k))), x ∈ U →
    ∃ (V' : Opens ↑((Opens.toTopCat M).obj (⨆ k, V k))) (hVU : V' ≤ U), x ∈ V' ∧
      ∃ y : (restr (⨆ k, V k) (cechCSheaf I V 0)).1.obj (op V'),
        (cechDelta (⨆ k, V k) I V).hom.app (op V') y = (restr (⨆ k, V k) (cechZ1Sheaf I V)).1.map (homOfLE hVU).op z
  := @N12.cech_locally_onto
namespace N11






/-- The Čech differential `restr W 𝒞⁰ ⟶ restr W 𝒵¹` is an epimorphism of sheaves, for `W = ⨆ V`: it is locally onto. -/
theorem cechDelta_epi : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M), Epi (cechDelta (⨆ k, V k) I V) := by
  intro M I n V
  exact sheaf_epi_of_locally_surjective (cechDelta (⨆ k, V k) I V) (cech_locally_onto I V)
end N11
theorem cechDelta_epi : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M), Epi (cechDelta (⨆ k, V k) I V)
  := @N11.cechDelta_epi
namespace N6









theorem cechSeq_shortExact : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (w : cechEps (⨆ k, V k) I V ≫ cechDelta (⨆ k, V k) I V = 0), (ShortComplex.mk (cechEps (⨆ k, V k) I V) (cechDelta (⨆ k, V k) I V) w).ShortExact := by
  intro M I n V w
  exact ShortComplex.ShortExact.mk' (sheaf_exact_of_sections _ _ w (cechEps_inj I V) (cechEps_exact_on_sections I V)) (sheaf_mono_of_injective _ (cechEps_inj I V)) (cechDelta_epi I V)
end N6
theorem cechSeq_shortExact : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (w : cechEps (⨆ k, V k) I V ≫ cechDelta (⨆ k, V k) I V = 0),
    (ShortComplex.mk (cechEps (⨆ k, V k) I V) (cechDelta (⨆ k, V k) I V) w).ShortExact
  := @N6.cechSeq_shortExact
namespace N7
theorem cech_surj_to_coboundary : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M), Function.Surjective ((cechDelta (⨆ k, V k) I V).hom.app (op ⊤)) → ∀ (c : AltCochain I.1 V 1), altD I.1 V 1 c = 0 → ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c := by
  intro M I n V hsurj
  have hE : (⨆ j, V j : Opens M).isOpenEmbedding.functor.obj ⊤ = ⨆ j, V j := by
    ext x
    simp only [Topology.IsOpenEmbedding.functor, IsOpenMap.functor]
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
  have hfam : (fun k => (⨆ j, V j : Opens M).isOpenEmbedding.functor.obj ⊤ ⊓ V k) = V := by
    funext k
    rw [hE]
    exact inf_eq_right.mpr (le_iSup V k)
  have transfer : ∀ (G : Fin n → Opens M), G = V →
      (∀ z : AltCochain I.1 G 1, altD I.1 G 1 z = 0 → ∃ b : AltCochain I.1 G 0, altD I.1 G 0 b = z) →
      ∀ c : AltCochain I.1 V 1, altD I.1 V 1 c = 0 → ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c := by
    rintro G rfl H c hc
    exact H c hc
  apply transfer (fun k => (⨆ j, V j : Opens M).isOpenEmbedding.functor.obj ⊤ ⊓ V k) hfam
  intro z hz
  obtain ⟨y, hy⟩ := hsurj ⟨z, AddMonoidHom.mem_ker.mpr hz⟩
  exact ⟨y, congrArg Subtype.val hy⟩
end N7
theorem cech_surj_to_coboundary : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M),
    Function.Surjective ((cechDelta (⨆ k, V k) I V).hom.app (op ⊤)) →
    ∀ (c : AltCochain I.1 V 1), altD I.1 V 1 c = 0 → ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c
  := @N7.cech_surj_to_coboundary
namespace N1














/-- Step 1 (Ȟ¹ vanishes on every finite family): under the surjectivity hypothesis on sections, every 1-cocycle of a finite family of opens is the coboundary of a 0-cochain of that family. -/
theorem cech_H1_finite : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M),
    (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) →
    ∀ {n : ℕ} (V : Fin n → Opens M) (c : AltCochain I.1 V 1), altD I.1 V 1 c = 0 →
    ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c := by
  intro M I hH n V c hc
  exact cech_surj_to_coboundary I V (hH _ _ _ _ _ (cechEps_comp_cechDelta_zero I V) (cechSeq_shortExact I V (cechEps_comp_cechDelta_zero I V))) c hc
end N1
theorem cech_H1_finite : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M),
    (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) →
    ∀ {n : ℕ} (V : Fin n → Opens M) (c : AltCochain I.1 V 1), altD I.1 V 1 c = 0 →
    ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c
  := @N1.cech_H1_finite
namespace N13
theorem cechA2_inter_link_le_cons : ∀ {M : TopCat.{u}} {n q : ℕ} (V : Fin (n + 1) → Opens M) (τ : Fin (q + 2) → Fin n), inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter V (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1)) := by
  intro M n q V τ
  unfold inter
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    exact (iInf_le _ 0).trans inf_le_left
  | succ j =>
    simp only [Fin.cons_succ]
    exact (iInf_le _ j).trans inf_le_right
end N13
theorem cechA2_inter_link_le_cons : ∀ {M : TopCat.{u}} {n q : ℕ} (V : Fin (n + 1) → Opens M) (τ : Fin (q + 2) → Fin n),
    inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤
      inter V (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1))
  := @N13.cechA2_inter_link_le_cons
namespace N14
theorem cechA2_inter_link_le_tail : ∀ {M : TopCat.{u}} {n q : ℕ} (V : Fin (n + 1) → Opens M) (τ : Fin (q + 2) → Fin n), inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter (V ∘ Fin.succOrderEmb n) τ := by
  intro M n q V τ
  unfold inter
  refine le_iInf fun j => ?_
  exact (iInf_le _ j).trans inf_le_right
end N14
theorem cechA2_inter_link_le_tail : ∀ {M : TopCat.{u}} {n q : ℕ} (V : Fin (n + 1) → Opens M) (τ : Fin (q + 2) → Fin n),
    inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter (V ∘ Fin.succOrderEmb n) τ
  := @N14.cechA2_inter_link_le_tail
namespace N15
theorem cechA2_cons_strictMono : ∀ {n q : ℕ} {τ : Fin (q + 2) → Fin n}, StrictMono τ → StrictMono (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1)) := by
  intro n q τ hτ a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ b' => simp
  | succ a' =>
    cases b using Fin.cases with
    | zero => simp at hab
    | succ b' =>
      simp only [Fin.cons_succ]
      exact Fin.succ_lt_succ_iff.mpr (hτ (Fin.succ_lt_succ_iff.mp hab))
end N15
theorem cechA2_cons_strictMono : ∀ {n q : ℕ} {τ : Fin (q + 2) → Fin n}, StrictMono τ →
    StrictMono (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1))
  := @N15.cechA2_cons_strictMono
namespace N16
theorem t02x_res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (hAB : A ≤ B) (hBC : B ≤ C) (z : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom z)
      = (F.map (homOfLE (hAB.trans hBC)).op).hom z := by
  have e : (homOfLE hBC).op ≫ (homOfLE hAB).op = (homOfLE (hAB.trans hBC)).op :=
    Subsingleton.elim _ _
  change (F.map (homOfLE hBC).op ≫ F.map (homOfLE hAB).op).hom z = _
  rw [← F.map_comp, e]

theorem t02x_restr_alt {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {N p : ℕ}
    (W : Fin N → Opens M) (d : AltCochain F W p) (f : Fin (p + 2) → Fin N) (hf : StrictMono f)
    {A : Opens M} (hA : A ≤ inter W f) :
    (F.map (homOfLE hA).op).hom (altD F W p d ⟨f, hf⟩)
      = ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
          (F.map (homOfLE (hA.trans (inter_le W f k))).op).hom
            (d ⟨f ∘ k.succAbove, hf.comp (Fin.strictMono_succAbove k)⟩) := by
  simp only [altD]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, t02x_res_comp F hA (inter_le W f k)]

theorem t02x_cons_comp {n m : ℕ} (σ : Fin (m + 1) → Fin n) (i : Fin (m + 1)) :
    (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (m + 1) => (σ j).succ)
        : Fin (m + 2) → Fin (n + 1)) ∘ (Fin.succ i).succAbove
      = (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1))
          (fun j : Fin m => ((σ ∘ i.succAbove) j).succ) : Fin (m + 1) → Fin (n + 1)) := by
  funext j
  refine Fin.cases ?_ (fun j' => ?_) j
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem t02x_cochain_eq {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {N p : ℕ}
    (V : Fin N → Opens M) (d : AltCochain F V p) (f g : Fin (p + 1) → Fin N)
    (hf : StrictMono f) (hg : StrictMono g) (X : inter V f ≤ inter V g) (h : f = g) :
    (F.map (homOfLE X).op).hom (d ⟨g, hg⟩) = d ⟨f, hf⟩ := by
  subst h
  have e : homOfLE X = 𝟙 _ := Subsingleton.elim _ _
  rw [e, op_id, F.map_id]
  rfl

theorem t02x_sign {G : Type u} [AddCommGroup G] {m : ℕ} (Y : G) (X : Fin m → G)
    (h : 0 = Y + ∑ i : Fin m, ((-1 : ℤ) ^ ((i : ℕ) + 1)) • X i) :
    ∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ)) • X i = Y := by
  have key : ∑ i : Fin m, ((-1 : ℤ) ^ ((i : ℕ) + 1)) • X i
      = -∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ)) • X i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_succ, mul_smul]
  rw [key] at h
  exact (add_neg_eq_zero.mp h.symm).symm

theorem t02x_link_sum {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n q : ℕ}
    (V : Fin (n + 1) → Opens M)
    (eC : ∀ τ : Fin (q + 2) → Fin n, inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter V (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1)))
    (sC : ∀ {τ : Fin (q + 2) → Fin n}, StrictMono τ → StrictMono (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1)))
    (c : AltCochain F V (q + 2)) (hc : altD F V (q + 2) c = 0)
    (σ : {σ : Fin (q + 3) → Fin n // StrictMono σ}) :
    ∑ k : Fin (q + 3), ((-1 : ℤ) ^ (k : ℕ)) •
        (F.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 k)).op).hom
          ((F.map (homOfLE (eC (σ.1 ∘ k.succAbove))).op).hom
            (c ⟨Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1))
                (fun j => ((σ.1 ∘ k.succAbove) j).succ), sC (σ.2.comp (Fin.strictMono_succAbove k))⟩))
      = (F.map (homOfLE (cechA2_inter_link_le_tail V σ.1)).op).hom
          (AltCochain.restrict F V (Fin.succOrderEmb n) c σ) := by
  have hLc := cechA2_inter_link_le_cons V σ.1
  have hτ0 := cechA2_cons_strictMono σ.2
  have E1 : (F.map (homOfLE hLc).op).hom (altD F V (q + 2) c ⟨_, hτ0⟩) = 0 := by
    rw [hc]
    exact map_zero _
  rw [t02x_restr_alt F V c _ hτ0 hLc, Fin.sum_univ_succ] at E1
  have hT : ∀ i : Fin (q + 3),
      (F.map (homOfLE (hLc.trans (inter_le V _ i.succ))).op).hom
        (c ⟨(Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 3) => (σ.1 j).succ)
              : Fin (q + 4) → Fin (n + 1)) ∘ (Fin.succ i).succAbove,
            hτ0.comp (Fin.strictMono_succAbove (Fin.succ i))⟩)
        = (F.map (homOfLE ((inter_le (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 i).trans
              (eC (σ.1 ∘ i.succAbove)))).op).hom
            (c ⟨Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1))
                (fun j => ((σ.1 ∘ i.succAbove) j).succ), sC (σ.2.comp (Fin.strictMono_succAbove i))⟩) := by
    intro i
    have hfun := t02x_cons_comp σ.1 i
    have e := t02x_cochain_eq F V c _ _ (hτ0.comp (Fin.strictMono_succAbove (Fin.succ i)))
      (sC (σ.2.comp (Fin.strictMono_succAbove i)))
      (le_of_eq (congrArg (inter V) hfun)) hfun
    rw [← e, t02x_res_comp F (hLc.trans (inter_le V _ i.succ)) (le_of_eq (congrArg (inter V) hfun))]
  simp only [hT, Fin.val_zero, pow_zero, one_smul, Fin.val_succ] at E1
  have key := t02x_sign _ _ E1.symm
  simp only [t02x_res_comp]
  exact key.trans rfl

theorem t02x_base_sum {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n q : ℕ}
    (V : Fin (n + 1) → Opens M)
    (eT : ∀ τ : Fin (q + 2) → Fin n, inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter (V ∘ Fin.succOrderEmb n) τ)
    (c : AltCochain F V (q + 2))
    (b' : AltCochain F (V ∘ Fin.succOrderEmb n) (q + 1))
    (hb' : altD F (V ∘ Fin.succOrderEmb n) (q + 1) b' = AltCochain.restrict F V (Fin.succOrderEmb n) c)
    (σ : {σ : Fin (q + 3) → Fin n // StrictMono σ}) :
    ∑ k : Fin (q + 3), ((-1 : ℤ) ^ (k : ℕ)) •
        (F.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 k)).op).hom
          ((F.map (homOfLE (eT (σ.1 ∘ k.succAbove))).op).hom
            (b' ⟨σ.1 ∘ k.succAbove, σ.2.comp (Fin.strictMono_succAbove k)⟩))
      = (F.map (homOfLE (cechA2_inter_link_le_tail V σ.1)).op).hom
          (AltCochain.restrict F V (Fin.succOrderEmb n) c σ) := by
  rw [← hb']
  have hsum := t02x_restr_alt F (V ∘ Fin.succOrderEmb n) b' σ.1 σ.2
    (cechA2_inter_link_le_tail V σ.1)
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [t02x_res_comp F (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 k) (eT (σ.1 ∘ k.succAbove))]

theorem cechA2_link_exists : ∀ {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n q : ℕ} (V : Fin (n + 1) → Opens M) (eC : ∀ τ : Fin (q + 2) → Fin n, inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter V (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1))) (eT : ∀ τ : Fin (q + 2) → Fin n, inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter (V ∘ Fin.succOrderEmb n) τ) (sC : ∀ {τ : Fin (q + 2) → Fin n}, StrictMono τ → StrictMono (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1))) (c : AltCochain F V (q + 2)) (hc : altD F V (q + 2) c = 0) (b' : AltCochain F (V ∘ Fin.succOrderEmb n) (q + 1)) (hb' : altD F (V ∘ Fin.succOrderEmb n) (q + 1) b' = AltCochain.restrict F V (Fin.succOrderEmb n) c), ∃ G : AltCochain F (fun i : Fin n => V 0 ⊓ V i.succ) (q + 1), (∀ τ : {τ : Fin (q + 2) → Fin n // StrictMono τ}, G τ = (F.map (homOfLE (eC τ.1)).op).hom (c ⟨Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ.1 j).succ), sC τ.2⟩) - (F.map (homOfLE (eT τ.1)).op).hom (b' τ)) ∧ altD F (fun i : Fin n => V 0 ⊓ V i.succ) (q + 1) G = 0 := by
  intro M F n q V eC eT sC c hc b' hb'
  refine ⟨fun τ => (F.map (homOfLE (eC τ.1)).op).hom
      (c ⟨Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ.1 j).succ), sC τ.2⟩)
      - (F.map (homOfLE (eT τ.1)).op).hom (b' τ), fun τ => rfl, ?_⟩
  funext σ
  have hL := t02x_link_sum F V eC sC c hc σ
  have hB := t02x_base_sum F V eT c b' hb' σ
  simp only [altD, map_sub, smul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
  rw [hL, hB, sub_self]
  rfl
end N16
theorem cechA2_link_exists : ∀ {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n q : ℕ} (V : Fin (n + 1) → Opens M)
    (eC : ∀ τ : Fin (q + 2) → Fin n,
      inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤
        inter V (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1)))
    (eT : ∀ τ : Fin (q + 2) → Fin n, inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter (V ∘ Fin.succOrderEmb n) τ)
    (sC : ∀ {τ : Fin (q + 2) → Fin n}, StrictMono τ →
      StrictMono (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1)))
    (c : AltCochain F V (q + 2)) (hc : altD F V (q + 2) c = 0)
    (b' : AltCochain F (V ∘ Fin.succOrderEmb n) (q + 1))
    (hb' : altD F (V ∘ Fin.succOrderEmb n) (q + 1) b' = AltCochain.restrict F V (Fin.succOrderEmb n) c),
    ∃ G : AltCochain F (fun i : Fin n => V 0 ⊓ V i.succ) (q + 1),
      (∀ τ : {τ : Fin (q + 2) → Fin n // StrictMono τ},
        G τ = (F.map (homOfLE (eC τ.1)).op).hom
                (c ⟨Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ.1 j).succ), sC τ.2⟩)
          - (F.map (homOfLE (eT τ.1)).op).hom (b' τ)) ∧
      altD F (fun i : Fin n => V 0 ⊓ V i.succ) (q + 1) G = 0
  := @N16.cechA2_link_exists
namespace N17
def lo_rsF {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B : Opens M} (h : A ≤ B)
    (x : F.obj (op B)) : F.obj (op A) :=
  (F.map (homOfLE h).op).hom x

theorem lo_rsF_self {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A : Opens M}
    (h : A ≤ A) (x : F.obj (op A)) : lo_rsF F h x = x := by
  have e : homOfLE h = 𝟙 A := rfl
  unfold lo_rsF
  rw [e, op_id, F.map_id]
  rfl

theorem lo_rsF_comp {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B C : Opens M}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    lo_rsF F h1 (lo_rsF F h2 x) = lo_rsF F (h1.trans h2) x := by
  unfold lo_rsF
  change (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x = _
  rw [← F.map_comp]
  rfl

theorem lo_rsF_neg {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B : Opens M} (h : A ≤ B)
    (x : F.obj (op B)) : lo_rsF F h (-x) = -lo_rsF F h x :=
  map_neg (F.map (homOfLE h).op).hom x

theorem lo_rsF_sub {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B : Opens M} (h : A ≤ B)
    (x y : F.obj (op B)) : lo_rsF F h (x - y) = lo_rsF F h x - lo_rsF F h y :=
  map_sub (F.map (homOfLE h).op).hom x y

theorem lo_rsF_add {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B : Opens M} (h : A ≤ B)
    (x y : F.obj (op B)) : lo_rsF F h (x + y) = lo_rsF F h x + lo_rsF F h y :=
  map_add (F.map (homOfLE h).op).hom x y

theorem lo_rsF_zero {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B : Opens M} (h : A ≤ B) :
    lo_rsF F h 0 = 0 :=
  map_zero (F.map (homOfLE h).op).hom

theorem gl_ne_succ {n m : ℕ} {σ : Fin (m + 1) → Fin (n + 1)} (hσ : StrictMono σ) (h0 : σ 0 = 0)
    (j : Fin m) : σ j.succ ≠ 0 := by
  have h1 := hσ (Fin.succ_pos j)
  rw [h0] at h1
  exact h1.ne'

theorem gl_ne_all {n m : ℕ} {σ : Fin (m + 1) → Fin (n + 1)} (hσ : StrictMono σ) (h0 : σ 0 ≠ 0)
    (j : Fin (m + 1)) : σ j ≠ 0 := by
  intro e
  apply h0
  have h1 := hσ.monotone (Fin.zero_le j)
  rw [e] at h1
  exact le_antisymm h1 (Fin.zero_le _)

theorem gl_pred_strict {n k : ℕ} {f : Fin k → Fin (n + 1)} (hf : StrictMono f) (hne : ∀ j, f j ≠ 0) :
    StrictMono (fun j => (f j).pred (hne j)) := by
  intro i j hij
  have h1 := Fin.lt_iff_val_lt_val.mp (hf hij)
  have p1 : 0 < (f i).val := Nat.pos_of_ne_zero (fun e => hne i (Fin.ext e))
  show (f i).pred (hne i) < (f j).pred (hne j)
  rw [Fin.lt_iff_val_lt_val, Fin.coe_pred, Fin.coe_pred]
  omega

def gl_tail {n m : ℕ} (σ : Fin (m + 1) → Fin (n + 1)) (hσ : StrictMono σ) (h0 : σ 0 = 0) : Fin m → Fin n :=
  fun j => (σ j.succ).pred (gl_ne_succ hσ h0 j)

theorem gl_tail_strict {n m : ℕ} {σ : Fin (m + 1) → Fin (n + 1)} (hσ : StrictMono σ) (h0 : σ 0 = 0) :
    StrictMono (gl_tail σ hσ h0) :=
  gl_pred_strict (f := σ ∘ Fin.succ) (hσ.comp (Fin.strictMono_succ)) (gl_ne_succ hσ h0)

def gl_head {n m : ℕ} (σ : Fin (m + 1) → Fin (n + 1)) (hσ : StrictMono σ) (h0 : σ 0 ≠ 0) :
    Fin (m + 1) → Fin n :=
  fun j => (σ j).pred (gl_ne_all hσ h0 j)

theorem gl_head_strict {n m : ℕ} {σ : Fin (m + 1) → Fin (n + 1)} (hσ : StrictMono σ) (h0 : σ 0 ≠ 0) :
    StrictMono (gl_head σ hσ h0) :=
  gl_pred_strict hσ (gl_ne_all hσ h0)

theorem gl_ineq_zero {M : TopCat.{u}} {n m : ℕ} (V : Fin (n + 1) → Opens M) {σ : Fin (m + 2) → Fin (n + 1)}
    (hσ : StrictMono σ) (h0 : σ 0 = 0) :
    inter V σ ≤ inter (fun i : Fin n => V 0 ⊓ V i.succ) (gl_tail (n := n) (m := m + 1) σ hσ h0) := by
  unfold inter
  refine le_iInf fun j => ?_
  refine le_inf ?_ ?_
  · exact (iInf_le (fun i => V (σ i)) 0).trans (le_of_eq (congrArg V h0))
  · exact (iInf_le (fun i => V (σ i)) j.succ).trans
      (le_of_eq (congrArg V (Fin.succ_pred (σ j.succ) (gl_ne_succ hσ h0 j)).symm))

theorem gl_ineq_one {M : TopCat.{u}} {n m : ℕ} (V : Fin (n + 1) → Opens M) {σ : Fin (m + 1) → Fin (n + 1)}
    (hσ : StrictMono σ) (h0 : σ 0 ≠ 0) :
    inter V σ ≤ inter (V ∘ Fin.succOrderEmb n) (gl_head σ hσ h0) := by
  unfold inter
  refine le_iInf fun j => ?_
  exact (iInf_le (fun i => V (σ i)) j).trans
    (le_of_eq (congrArg V (Fin.succ_pred (σ j) (gl_ne_all hσ h0 j)).symm))

def gl_B {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n q : ℕ} (V : Fin (n + 1) → Opens M)
    (h : AltCochain F (fun i : Fin n => V 0 ⊓ V i.succ) q) (b' : AltCochain F (V ∘ Fin.succOrderEmb n) (q + 1))
    : AltCochain F V (q + 1) := fun σ =>
  if h0 : σ.1 0 = 0 then
    -lo_rsF F (gl_ineq_zero (m := q) V σ.2 h0) (h ⟨gl_tail (n := n) (m := q + 1) σ.1 σ.2 h0, gl_tail_strict σ.2 h0⟩)
  else
    lo_rsF F (gl_ineq_one V σ.2 h0) (b' ⟨gl_head σ.1 σ.2 h0, gl_head_strict σ.2 h0⟩)

theorem gl_B_zero {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n q : ℕ} (V : Fin (n + 1) → Opens M)
    (h : AltCochain F (fun i : Fin n => V 0 ⊓ V i.succ) q) (b' : AltCochain F (V ∘ Fin.succOrderEmb n) (q + 1))
    (σ : {σ : Fin (q + 2) → Fin (n + 1) // StrictMono σ}) (h0 : σ.1 0 = 0) :
    gl_B F V h b' σ = -lo_rsF F (gl_ineq_zero (m := q) V σ.2 h0) (h ⟨gl_tail σ.1 σ.2 h0, gl_tail_strict σ.2 h0⟩) :=
  dif_pos h0

theorem gl_B_neg {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n q : ℕ} (V : Fin (n + 1) → Opens M)
    (h : AltCochain F (fun i : Fin n => V 0 ⊓ V i.succ) q) (b' : AltCochain F (V ∘ Fin.succOrderEmb n) (q + 1))
    (σ : {σ : Fin (q + 2) → Fin (n + 1) // StrictMono σ}) (h0 : σ.1 0 ≠ 0) :
    gl_B F V h b' σ = lo_rsF F (gl_ineq_one V σ.2 h0) (b' ⟨gl_head σ.1 σ.2 h0, gl_head_strict σ.2 h0⟩) :=
  dif_neg h0

theorem gl_altD_apply {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {m p : ℕ} (W : Fin m → Opens M)
    (c : AltCochain F W p) (σ : Fin (p + 2) → Fin m) (hσ : StrictMono σ) :
    altD F W p c ⟨σ, hσ⟩ = ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      lo_rsF F (inter_le W σ k) (c ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩) :=
  rfl

theorem gl_zc {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {m p : ℕ} (W : Fin m → Opens M)
    (c : AltCochain F W p) (τ τ' : Fin (p + 1) → Fin m) (hτ : StrictMono τ) (hτ' : StrictMono τ')
    (heq : τ = τ') {T : Opens M} (h : T ≤ inter W τ) (h' : T ≤ inter W τ') :
    lo_rsF F h (c ⟨τ, hτ⟩) = lo_rsF F h' (c ⟨τ', hτ'⟩) := by
  subst heq
  rfl


theorem lo_rsF_zsmul {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B : Opens M} (h : A ≤ B)
    (r : ℤ) (x : F.obj (op B)) : lo_rsF F h (r • x) = r • lo_rsF F h x :=
  map_zsmul (F.map (homOfLE h).op).hom r x

theorem lo_rsF_sum {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B : Opens M} (h : A ≤ B)
    {ι : Type} (s : Finset ι) (x : ι → F.obj (op B)) :
    lo_rsF F h (∑ k ∈ s, x k) = ∑ k ∈ s, lo_rsF F h (x k) :=
  map_sum (F.map (homOfLE h).op).hom x s

theorem gl_sign {G : Type*} [AddCommGroup G] (j : ℕ) (x : G) :
    ((-1 : ℤ) ^ (j + 1)) • (-x) = ((-1 : ℤ) ^ j) • x := by
  rw [pow_succ, mul_zsmul]
  simp


theorem gl_head_succAbove0 {n m : ℕ} {σ : Fin (m + 2) → Fin (n + 1)} (hσ : StrictMono σ) (h0 : σ 0 = 0)
    (hs : (σ ∘ Fin.succAbove 0) 0 ≠ 0) :
    gl_head (σ ∘ Fin.succAbove 0) (hσ.comp (Fin.strictMono_succAbove 0)) hs = gl_tail σ hσ h0 := by
  funext j
  apply Fin.ext
  have hA : Fin.succAbove (0 : Fin (m + 2)) j = j.succ := rfl
  simp only [gl_head, gl_tail, Function.comp_apply, hA, Fin.coe_pred]

theorem gl_head_comp {n m : ℕ} {σ : Fin (m + 2) → Fin (n + 1)} (hσ : StrictMono σ) (h0 : σ 0 ≠ 0)
    (k : Fin (m + 2)) (hk : (σ ∘ k.succAbove) 0 ≠ 0) :
    gl_head (σ ∘ k.succAbove) (hσ.comp (Fin.strictMono_succAbove k)) hk = gl_head σ hσ h0 ∘ k.succAbove := by
  funext j
  apply Fin.ext
  simp only [gl_head, Function.comp_apply, Fin.coe_pred]

theorem gl_tail_comp {n m : ℕ} {σ : Fin (m + 2) → Fin (n + 1)} (hσ : StrictMono σ) (h0 : σ 0 = 0)
    (j : Fin (m + 1)) (h0' : (σ ∘ (Fin.succ j).succAbove) 0 = 0) :
    gl_tail (σ ∘ (Fin.succ j).succAbove) (hσ.comp (Fin.strictMono_succAbove _)) h0'
      = gl_tail σ hσ h0 ∘ j.succAbove := by
  funext i
  apply Fin.ext
  simp only [gl_tail, Function.comp_apply, Fin.succ_succAbove_succ, Fin.coe_pred]

theorem cechA2_glue : ∀ {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n q : ℕ} (V : Fin (n + 1) → Opens M) (eC : ∀ τ : Fin (q + 2) → Fin n, inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter V (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1))) (eT : ∀ τ : Fin (q + 2) → Fin n, inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter (V ∘ Fin.succOrderEmb n) τ) (sC : ∀ {τ : Fin (q + 2) → Fin n}, StrictMono τ → StrictMono (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1))) (c : AltCochain F V (q + 2)) (b' : AltCochain F (V ∘ Fin.succOrderEmb n) (q + 1)) (hb' : altD F (V ∘ Fin.succOrderEmb n) (q + 1) b' = AltCochain.restrict F V (Fin.succOrderEmb n) c) (G : AltCochain F (fun i : Fin n => V 0 ⊓ V i.succ) (q + 1)) (hG : ∀ τ : {τ : Fin (q + 2) → Fin n // StrictMono τ}, G τ = (F.map (homOfLE (eC τ.1)).op).hom (c ⟨Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ.1 j).succ), sC τ.2⟩) - (F.map (homOfLE (eT τ.1)).op).hom (b' τ)) (h : AltCochain F (fun i : Fin n => V 0 ⊓ V i.succ) q) (hh : altD F (fun i : Fin n => V 0 ⊓ V i.succ) q h = G), ∃ b : AltCochain F V (q + 1), altD F V (q + 1) b = c := by
  intro M F n q V eC eT sC c b' hb' G hG h hh
  refine ⟨gl_B F V h b', ?_⟩
  funext σ'
  obtain ⟨σ, hσ⟩ := σ'
  rw [gl_altD_apply]
  by_cases h0 : σ 0 = 0
  · have hT : StrictMono (gl_tail σ hσ h0) := gl_tail_strict hσ h0
    have ineq : inter V σ ≤ inter (fun i : Fin n => V 0 ⊓ V i.succ) (gl_tail σ hσ h0) :=
      gl_ineq_zero V hσ h0
    have hs0 : (σ ∘ Fin.succAbove 0) 0 ≠ 0 := gl_ne_succ hσ h0 0
    have T0 : (-1 : ℤ) ^ ((0 : Fin (q + 1 + 1 + 1)) : ℕ) •
        lo_rsF F (inter_le V σ 0) (gl_B F V h b' ⟨σ ∘ Fin.succAbove 0, hσ.comp (Fin.strictMono_succAbove 0)⟩)
        = lo_rsF F (ineq.trans (eT (gl_tail σ hσ h0))) (b' ⟨gl_tail σ hσ h0, hT⟩) := by
      rw [gl_B_neg F V h b' ⟨σ ∘ Fin.succAbove 0, hσ.comp (Fin.strictMono_succAbove 0)⟩ hs0, lo_rsF_comp]
      simp only [Fin.val_zero, pow_zero, one_zsmul]
      exact gl_zc F (V ∘ Fin.succOrderEmb n) b' _ _ _ _ (gl_head_succAbove0 hσ h0 hs0) _ _
    have Ti : ∀ j : Fin (q + 2), (-1 : ℤ) ^ ((Fin.succ j : Fin (q + 1 + 1 + 1)) : ℕ) •
        lo_rsF F (inter_le V σ (Fin.succ j))
          (gl_B F V h b' ⟨σ ∘ (Fin.succ j).succAbove, hσ.comp (Fin.strictMono_succAbove _)⟩)
        = (-1 : ℤ) ^ (j : ℕ) • lo_rsF F (ineq.trans (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) (gl_tail σ hσ h0) j))
            (h ⟨(gl_tail σ hσ h0) ∘ j.succAbove, (gl_tail_strict hσ h0).comp (Fin.strictMono_succAbove j)⟩) := by
      intro j
      have hω : (Fin.succ j).succAbove (0 : Fin (q + 1 + 1)) = 0 := by
        rw [Fin.succAbove_of_castSucc_lt (Fin.succ j) 0 (by simp [Fin.lt_def]), Fin.castSucc_zero]
      have h0ω : (σ ∘ (Fin.succ j).succAbove) 0 = 0 := by
        show σ ((Fin.succ j).succAbove 0) = 0
        rw [hω, h0]
      rw [gl_B_zero F V h b' ⟨σ ∘ (Fin.succ j).succAbove, hσ.comp (Fin.strictMono_succAbove _)⟩ h0ω,
        Fin.val_succ, lo_rsF_neg, lo_rsF_comp, gl_sign]
      congr 1
      exact gl_zc F (fun i : Fin n => V 0 ⊓ V i.succ) h _ _ _ _ (gl_tail_comp hσ h0 j h0ω) _ _
    have hcons : (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1))
        (fun j : Fin (q + 2) => (gl_tail σ hσ h0 j).succ) : Fin (q + 3) → Fin (n + 1)) = σ := by
      funext i
      induction i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact h0.symm
      | succ j => rw [Fin.cons_succ]; exact Fin.succ_pred (σ j.succ) (gl_ne_succ hσ h0 j)
    have hY : ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
        lo_rsF F (ineq.trans (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) (gl_tail σ hσ h0) j))
          (h ⟨(gl_tail σ hσ h0) ∘ j.succAbove, (gl_tail_strict hσ h0).comp (Fin.strictMono_succAbove j)⟩)
        = lo_rsF F ineq (altD F (fun i : Fin n => V 0 ⊓ V i.succ) q h ⟨gl_tail σ hσ h0, hT⟩) := by
      rw [gl_altD_apply F _ h (gl_tail σ hσ h0) hT, lo_rsF_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [lo_rsF_zsmul, lo_rsF_comp]
    have hG' : G ⟨gl_tail σ hσ h0, hT⟩
        = lo_rsF F (eC (gl_tail σ hσ h0)) (c ⟨Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1))
            (fun j : Fin (q + 2) => (gl_tail σ hσ h0 j).succ), sC hT⟩)
          - lo_rsF F (eT (gl_tail σ hσ h0)) (b' ⟨gl_tail σ hσ h0, hT⟩) :=
      hG ⟨gl_tail σ hσ h0, hT⟩
    have hA : lo_rsF F ineq (altD F (fun i : Fin n => V 0 ⊓ V i.succ) q h ⟨gl_tail σ hσ h0, hT⟩)
        = lo_rsF F ineq (lo_rsF F (eC (gl_tail σ hσ h0)) (c ⟨Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1))
            (fun j : Fin (q + 2) => (gl_tail σ hσ h0 j).succ), sC hT⟩))
          - lo_rsF F ineq (lo_rsF F (eT (gl_tail σ hσ h0)) (b' ⟨gl_tail σ hσ h0, hT⟩)) := by
      rw [congrFun hh ⟨gl_tail σ hσ h0, hT⟩, hG', lo_rsF_sub]
    have hX : lo_rsF F (ineq.trans (eT (gl_tail σ hσ h0))) (b' ⟨gl_tail σ hσ h0, hT⟩)
        = lo_rsF F ineq (lo_rsF F (eT (gl_tail σ hσ h0)) (b' ⟨gl_tail σ hσ h0, hT⟩)) :=
      (lo_rsF_comp F ineq (eT (gl_tail σ hσ h0)) _).symm
    have hC : lo_rsF F ineq (lo_rsF F (eC (gl_tail σ hσ h0)) (c ⟨Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1))
            (fun j : Fin (q + 2) => (gl_tail σ hσ h0 j).succ), sC hT⟩)) = c ⟨σ, hσ⟩ := by
      rw [lo_rsF_comp]
      exact (gl_zc F V c _ _ _ _ hcons _ (le_refl _)).trans (lo_rsF_self F _ _)
    rw [Fin.sum_univ_succ, T0, Finset.sum_congr rfl (fun j _ => Ti j), hY, hX, hA, hC]
    abel
  · have hρ : StrictMono (gl_head σ hσ h0) := gl_head_strict hσ h0
    have hk : ∀ k : Fin (q + 1 + 2), (-1 : ℤ) ^ (k : ℕ) •
        lo_rsF F (inter_le V σ k) (gl_B F V h b' ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩)
        = lo_rsF F (gl_ineq_one V hσ h0) ((-1 : ℤ) ^ (k : ℕ) •
            lo_rsF F (inter_le (V ∘ Fin.succOrderEmb n) (gl_head σ hσ h0) k)
              (b' ⟨gl_head σ hσ h0 ∘ k.succAbove, hρ.comp (Fin.strictMono_succAbove k)⟩)) := by
      intro k
      have hnz : (σ ∘ k.succAbove) 0 ≠ 0 := gl_ne_all hσ h0 (k.succAbove 0)
      rw [gl_B_neg F V h b' ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩ hnz,
        lo_rsF_zsmul, lo_rsF_comp, lo_rsF_comp]
      congr 1
    rw [Finset.sum_congr rfl (fun k _ => hk k), ← lo_rsF_sum,
      ← gl_altD_apply F _ b' (gl_head σ hσ h0) hρ, congrFun hb' ⟨gl_head σ hσ h0, hρ⟩]
    have hs : Fin.succOrderEmb n ∘ gl_head σ hσ h0 = σ := by
      funext j
      exact Fin.succ_pred (σ j) (gl_ne_all hσ h0 j)
    exact (gl_zc F V c _ _ _ _ hs (gl_ineq_one V hσ h0) (le_refl _)).trans (lo_rsF_self F _ _)
end N17
theorem cechA2_glue : ∀ {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n q : ℕ} (V : Fin (n + 1) → Opens M)
    (eC : ∀ τ : Fin (q + 2) → Fin n,
      inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤
        inter V (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1)))
    (eT : ∀ τ : Fin (q + 2) → Fin n, inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter (V ∘ Fin.succOrderEmb n) τ)
    (sC : ∀ {τ : Fin (q + 2) → Fin n}, StrictMono τ →
      StrictMono (Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ j).succ) : Fin (q + 3) → Fin (n + 1)))
    (c : AltCochain F V (q + 2))
    (b' : AltCochain F (V ∘ Fin.succOrderEmb n) (q + 1))
    (hb' : altD F (V ∘ Fin.succOrderEmb n) (q + 1) b' = AltCochain.restrict F V (Fin.succOrderEmb n) c)
    (G : AltCochain F (fun i : Fin n => V 0 ⊓ V i.succ) (q + 1))
    (hG : ∀ τ : {τ : Fin (q + 2) → Fin n // StrictMono τ},
        G τ = (F.map (homOfLE (eC τ.1)).op).hom
                (c ⟨Fin.cons (α := fun _ => Fin (n + 1)) (0 : Fin (n + 1)) (fun j : Fin (q + 2) => (τ.1 j).succ), sC τ.2⟩)
          - (F.map (homOfLE (eT τ.1)).op).hom (b' τ))
    (h : AltCochain F (fun i : Fin n => V 0 ⊓ V i.succ) q)
    (hh : altD F (fun i : Fin n => V 0 ⊓ V i.succ) q h = G),
    ∃ b : AltCochain F V (q + 1), altD F V (q + 1) b = c
  := @N17.cechA2_glue
namespace N18
theorem cechA2_restrict_cocycle : ∀ {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n m q : ℕ} (V : Fin m → Opens M) (s : Fin n ↪o Fin m) (c : AltCochain F V q), altD F V q c = 0 → altD F (V ∘ s) q (AltCochain.restrict F V s c) = 0 := by
  intro M F n m q V s c hc
  funext τ
  exact congrFun hc ⟨s ∘ τ.1, s.strictMono.comp τ.2⟩
end N18
theorem cechA2_restrict_cocycle : ∀ {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n m q : ℕ} (V : Fin m → Opens M)
    (s : Fin n ↪o Fin m) (c : AltCochain F V q), altD F V q c = 0 → altD F (V ∘ s) q (AltCochain.restrict F V s c) = 0
  := @N18.cechA2_restrict_cocycle
namespace N2























































set_option maxHeartbeats 1000000 in
/-- Step 2 of the hint: if every 1-cocycle of every finite family is a coboundary, so is every cocycle of positive degree, by induction on the size of the family. -/
theorem cech_all_degrees : ∀ {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M), (∀ (n : ℕ) (V : Fin n → Opens M) (c : AltCochain F V 1), altD F V 1 c = 0 → ∃ b : AltCochain F V 0, altD F V 0 b = c) → ∀ (n : ℕ) (V : Fin n → Opens M) (p : ℕ) (c : AltCochain F V (p + 1)), altD F V (p + 1) c = 0 → ∃ b : AltCochain F V p, altD F V p b = c := by
  intro M F H1 n
  induction n with
  | zero =>
    intro V p c _
    exact ⟨fun σ => (σ.1 0).elim0, funext fun σ => (σ.1 0).elim0⟩
  | succ n ih =>
    intro V p c hc
    cases p with
    | zero => exact H1 (n + 1) V c hc
    | succ q =>
      obtain ⟨b', hb'⟩ := ih (V ∘ Fin.succOrderEmb n) (q + 1) (AltCochain.restrict F V (Fin.succOrderEmb n) c)
        (cechA2_restrict_cocycle F V (Fin.succOrderEmb n) c hc)
      obtain ⟨G, hG, hGc⟩ := cechA2_link_exists F V (fun τ => cechA2_inter_link_le_cons V τ)
        (fun τ => cechA2_inter_link_le_tail V τ) (fun hτ => cechA2_cons_strictMono hτ) c hc b' hb'
      obtain ⟨h, hh⟩ := ih (fun i : Fin n => V 0 ⊓ V i.succ) q G hGc
      exact cechA2_glue F V (fun τ => cechA2_inter_link_le_cons V τ)
        (fun τ => cechA2_inter_link_le_tail V τ) (fun hτ => cechA2_cons_strictMono hτ) c b' hb' G hG h hh
end N2
theorem cech_all_degrees : ∀ {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M),
    (∀ (n : ℕ) (V : Fin n → Opens M) (c : AltCochain F V 1), altD F V 1 c = 0 → ∃ b : AltCochain F V 0, altD F V 0 b = c) →
    ∀ (n : ℕ) (V : Fin n → Opens M) (p : ℕ) (c : AltCochain F V (p + 1)), altD F V (p + 1) c = 0 →
    ∃ b : AltCochain F V p, altD F V p b = c
  := @N2.cech_all_degrees
namespace N3
theorem altD_restrict_zero : ∀ {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M) {n : ℕ} (s : Fin n ↪o ι) (q : ℕ) (c : AltCochain F 𝔘 q), altD F 𝔘 q c = 0 → altD F (𝔘 ∘ s) q (AltCochain.restrict F 𝔘 s c) = 0 := by
  intro M F ι _ 𝔘 n s q c hc
  funext σ
  exact congrArg (fun f : AltCochain F 𝔘 (q + 1) => f ⟨s ∘ σ.1, s.strictMono.comp σ.2⟩) hc
end N3
theorem altD_restrict_zero : ∀ {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M) {n : ℕ} (s : Fin n ↪o ι) (q : ℕ) (c : AltCochain F 𝔘 q),
    altD F 𝔘 q c = 0 → altD F (𝔘 ∘ s) q (AltCochain.restrict F 𝔘 s c) = 0
  := @N3.altD_restrict_zero
namespace N4
theorem finite_subcover : ∀ {M : TopCat.{u}} [CompactSpace M] {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∃ (n : ℕ) (s : Fin n ↪o ι), ⨆ k, 𝔘 (s k) = ⊤ := by
  intro M _ ι _ 𝔘 h
  have hcov : (Set.univ : Set M) ⊆ ⋃ i, ((𝔘 i : Opens M) : Set M) := by
    intro x _
    have hx : x ∈ (⨆ i, 𝔘 i : Opens M) := by
      rw [h]
      trivial
    obtain ⟨i, hi⟩ := (Opens.mem_iSup).mp hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => ((𝔘 i : Opens M) : Set M))
    (fun i => (𝔘 i).isOpen) hcov
  refine ⟨t.card, t.orderEmbOfFin rfl, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx := ht (Set.mem_univ x)
  simp only [Set.mem_iUnion] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  have hr : i ∈ Set.range (t.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨k, rfl⟩ := hr
  exact Opens.mem_iSup.mpr ⟨k, hxi⟩
end N4
theorem finite_subcover : ∀ {M : TopCat.{u}} [CompactSpace M] {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M),
    (⨆ i, 𝔘 i = ⊤) → ∃ (n : ℕ) (s : Fin n ↪o ι), ⨆ k, 𝔘 (s k) = ⊤
  := @N4.finite_subcover
namespace N0




















theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c := by
  intro M _ I hH ι _ 𝔘 hcov p c hc
  obtain ⟨n, s, hs⟩ := finite_subcover 𝔘 hcov
  refine ⟨n, s, hs, ?_⟩
  exact cech_all_degrees I.1 (fun n V c hc => cech_H1_finite I hH V c hc) n (𝔘 ∘ s) p
    (AltCochain.restrict I.1 𝔘 s c) (altD_restrict_zero I.1 𝔘 s (p + 1) c hc)
end N0
theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c
  := @N0.cech_acyclic_of_surjective_sections
#print axioms cech_acyclic_of_surjective_sections
