import Mathlib

/-! Čech-chain target K4, team run T01 (platform v9.3, 4 Haiku workers, medium effort, the author's outline as hints v4).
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

namespace N6
theorem altD_cechAug_zero {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) (U : Opens X) (x : F.obj (op U)) :
    altD F (fun k => U ⊓ V k) 0 (fun σ => (F.map (homOfLE (inter_inf_le_self V σ.1 U)).op).hom x) = 0 := by
  funext σ
  have key : ∀ j : Fin 2, (F.map (homOfLE (inter_le (fun k => U ⊓ V k) σ.1 j)).op).hom ((F.map (homOfLE (inter_inf_le_self V (σ.1 ∘ j.succAbove) U)).op).hom x) = (F.map (homOfLE (inter_inf_le_self V σ.1 U)).op).hom x := by
    intro j
    change (F.map _ ≫ F.map _).hom x = _
    rw [← F.map_comp]
    rfl
  simp only [altD, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rw [key 0, key 1]
  norm_num
  rfl

theorem cechEps_delta_zero : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (W : Opens M) {n : ℕ} (V : Fin n → Opens M), cechEps W I V ≫ cechDelta W I V = 0 := by
  intro M I W n V
  apply Sheaf.hom_ext
  ext U x
  apply Subtype.ext
  exact altD_cechAug_zero I.1 V (W.isOpenEmbedding.functor.obj U.unop) x
end N6
theorem cechEps_delta_zero : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (W : Opens M) {n : ℕ} (V : Fin n → Opens M), cechEps W I V ≫ cechDelta W I V = 0
  := @N6.cechEps_delta_zero
namespace N9
theorem functor_top_eq {M : TopCat.{u}} (W : Opens M) : W.isOpenEmbedding.functor.obj ⊤ = W := by
  ext x
  constructor
  · rintro ⟨y, -, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, trivial, rfl⟩

theorem fam_transfer {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (U V : Fin n → Opens M) (h : U = V) :
    ∀ (z : AltCochain F V 1), altD F V 1 z = 0 → ∃ zz : AltCochain F U 1, altD F U 1 zz = 0 ∧
      ∀ y : AltCochain F U 0, altD F U 0 y = zz → ∃ yy : AltCochain F V 0, altD F V 0 yy = z := by
  subst h
  intro z hz
  exact ⟨z, hz, fun y hy => ⟨y, hy⟩⟩

theorem cech_top_section : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (z : AltCochain I.1 V 1), altD I.1 V 1 z = 0 → ∃ zz : (restr (⨆ k, V k) (cechZ1Sheaf I V)).1.obj (op ⊤), ∀ y : (restr (⨆ k, V k) (cechCSheaf I V 0)).1.obj (op ⊤), (cechDelta (⨆ k, V k) I V).hom.app (op ⊤) y = zz → ∃ yy : AltCochain I.1 V 0, altD I.1 V 0 yy = z := by
  intro M I n V z hz
  have hfam : (fun k => (⨆ j, V j : Opens M).isOpenEmbedding.functor.obj ⊤ ⊓ V k) = V := by
    funext k
    rw [functor_top_eq]
    exact inf_eq_right.mpr (le_iSup V k)
  obtain ⟨zz, hzz, hy⟩ := fam_transfer I.1 _ V hfam z hz
  refine ⟨⟨zz, hzz⟩, fun y hδ => hy y (congrArg Subtype.val hδ)⟩
end N9
theorem cech_top_section : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (z : AltCochain I.1 V 1), altD I.1 V 1 z = 0 → ∃ zz : (restr (⨆ k, V k) (cechZ1Sheaf I V)).1.obj (op ⊤), ∀ y : (restr (⨆ k, V k) (cechCSheaf I V 0)).1.obj (op ⊤), (cechDelta (⨆ k, V k) I V).hom.app (op ⊤) y = zz → ∃ yy : AltCochain I.1 V 0, altD I.1 V 0 yy = z
  := @N9.cech_top_section
namespace N10
theorem cechEps_mono_top : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M), Mono (cechEps (⨆ k, V k) I V) := by
  intro M I n V
  apply sheaf_mono_of_injective
  intro U s t hst
  have hUW : (⨆ k, V k).isOpenEmbedding.functor.obj U.unop ≤ ⨆ k, V k := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have hcov : (⨆ k, V k).isOpenEmbedding.functor.obj U.unop ≤
      ⨆ i : Fin n, inter (fun k => (⨆ k, V k).isOpenEmbedding.functor.obj U.unop ⊓ V k) (fun _ : Fin (0 + 1) => i) := by
    have e : ∀ i : Fin n, inter (fun k => (⨆ k, V k).isOpenEmbedding.functor.obj U.unop ⊓ V k) (fun _ : Fin (0 + 1) => i)
        = (⨆ k, V k).isOpenEmbedding.functor.obj U.unop ⊓ V i := fun i => iInf_const
    simp only [e]
    exact le_of_eq ((inf_eq_left.mpr hUW).symm.trans (inf_iSup_eq _ _))
  refine TopCat.Sheaf.eq_of_locally_eq' I
    (fun i : Fin n => inter (fun k => (⨆ k, V k).isOpenEmbedding.functor.obj U.unop ⊓ V k) (fun _ : Fin (0 + 1) => i))
    _ (fun i => homOfLE (inter_inf_le_self V (fun _ : Fin (0 + 1) => i) _)) hcov s t ?_
  intro i
  have h2 := congrArg (fun c => c ⟨fun _ => i, fun a b hab => absurd hab (by omega)⟩) hst
  exact h2
end N10
theorem cechEps_mono_top : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M), Mono (cechEps (⨆ k, V k) I V)
  := @N10.cechEps_mono_top
namespace N11
theorem T01w_inter_le_pt {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {p : ℕ}
    (σ : Fin (p + 1) → ι) (k : Fin (p + 1)) : inter U σ ≤ U (σ k) :=
  iInf_le (fun j => U (σ j)) k

theorem T01w_le_inter_pt {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {p : ℕ}
    (σ : Fin (p + 1) → ι) (c : Opens X) (h : ∀ k, c ≤ U (σ k)) : c ≤ inter U σ :=
  le_iInf h

theorem T01w_inter_pair {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] (U : ι → Opens X) (a b : ι) :
    inter U ![a, b] = inter U (fun _ : Fin 1 => a) ⊓ inter U (fun _ : Fin 1 => b) := by
  apply le_antisymm
  · exact le_inf (T01w_le_inter_pt U _ _ fun _ => T01w_inter_le_pt U _ 0)
      (T01w_le_inter_pt U _ _ fun _ => T01w_inter_le_pt U _ 1)
  · exact T01w_le_inter_pt U _ _ fun k => by
      fin_cases k
      exacts [inf_le_left.trans (T01w_inter_le_pt U _ 0), inf_le_right.trans (T01w_inter_le_pt U _ 0)]

theorem T01w_sm_const {ι : Type v} [LinearOrder ι] (k : ι) : StrictMono (fun _ : Fin 1 => k) :=
  fun x y hxy => absurd hxy (by rw [Subsingleton.elim x y]; exact lt_irrefl _)

theorem T01w_sm_pair {ι : Type v} [LinearOrder ι] {a b : ι} (hab : a < b) :
    StrictMono (![a, b] : Fin 2 → ι) := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;>
    first
    | exact hab
    | exact absurd hxy (by decide)
    | exact absurd hxy (lt_irrefl _)

theorem T01w_f0 {ι : Type v} (a b : ι) :
    (![a, b] : Fin 2 → ι) ∘ Fin.succAbove 0 = fun _ : Fin 1 => b := by
  funext x
  fin_cases x
  rfl

theorem T01w_f1 {ι : Type v} (a b : ι) :
    (![a, b] : Fin 2 → ι) ∘ Fin.succAbove 1 = fun _ : Fin 1 => a := by
  funext x
  fin_cases x
  rfl

theorem T01w_le_b {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) (a b : ι) :
    inter U ![a, b] ≤ inter U (fun _ : Fin 1 => b) :=
  (inter_le U ![a, b] 0).trans (le_of_eq (congrArg (inter U) (T01w_f0 a b)))

theorem T01w_le_a {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) (a b : ι) :
    inter U ![a, b] ≤ inter U (fun _ : Fin 1 => a) :=
  (inter_le U ![a, b] 1).trans (le_of_eq (congrArg (inter U) (T01w_f1 a b)))

theorem T01w_cochain_eq {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) (y : AltCochain F U 0) {S : Opens X} {f g : Fin 1 → ι} (hf : StrictMono f)
    (hg : StrictMono g) (hfg : f = g) (h1 : S ≤ inter U f) (h2 : S ≤ inter U g) :
    (F.map (homOfLE h1).op).hom (y ⟨f, hf⟩) = (F.map (homOfLE h2).op).hom (y ⟨g, hg⟩) := by
  subst hfg
  rfl

theorem T01w_res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) =
      (F.map (homOfLE (h1.trans h2)).op).hom x := by
  change (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x = _
  rw [← F.map_comp]
  rfl

theorem T01w_eq_of_res {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {S T : Opens X}
    (e : S = T) (x y : F.obj (op T))
    (h : (F.map (homOfLE (le_of_eq e)).op).hom x = (F.map (homOfLE (le_of_eq e)).op).hom y) :
    x = y := by
  subst e
  have h0 : ∀ z : F.obj (op S), (F.map (homOfLE (le_refl S)).op).hom z = z := fun z => by
    rw [show homOfLE (le_refl S) = 𝟙 S from rfl]
    simp
  exact (h0 x).symm.trans (h.trans (h0 y))

theorem T01w_pair {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) (y : AltCochain F U 0) (hy : altD F U 0 y = 0) {a b : ι} (hab : a < b) :
    (F.map (homOfLE (T01w_le_b U a b)).op).hom (y ⟨fun _ => b, T01w_sm_const b⟩) =
      (F.map (homOfLE (T01w_le_a U a b)).op).hom (y ⟨fun _ => a, T01w_sm_const a⟩) := by
  have hσ : StrictMono (![a, b] : Fin 2 → ι) := T01w_sm_pair hab
  have hX : (F.map (homOfLE (inter_le U ![a, b] 0)).op).hom
      (y ⟨![a, b] ∘ Fin.succAbove 0, hσ.comp (Fin.strictMono_succAbove 0)⟩) =
      (F.map (homOfLE (inter_le U ![a, b] 1)).op).hom
      (y ⟨![a, b] ∘ Fin.succAbove 1, hσ.comp (Fin.strictMono_succAbove 1)⟩) := by
    have h : altD F U 0 y ⟨![a, b], hσ⟩ = 0 := congrArg (fun c => c ⟨![a, b], hσ⟩) hy
    simpa [altD, Fin.sum_univ_succ, Fin.sum_univ_zero, sub_eq_add_neg,
      add_neg_eq_zero] using h
  exact (T01w_cochain_eq F U y (T01w_sm_const b) (hσ.comp (Fin.strictMono_succAbove 0))
      (T01w_f0 a b).symm (T01w_le_b U a b) (inter_le U ![a, b] 0)).trans
    (hX.trans (T01w_cochain_eq F U y (hσ.comp (Fin.strictMono_succAbove 1)) (T01w_sm_const a)
      (T01w_f1 a b) (inter_le U ![a, b] 1) (T01w_le_a U a b)))

theorem T01w_compat_lt {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) (y : AltCochain F U 0) (hy : altD F U 0 y = 0) {a b : ι} (hab : a < b)
    {T : Opens X} (hTa : T ≤ inter U (fun _ : Fin 1 => a)) (hTb : T ≤ inter U (fun _ : Fin 1 => b))
    (hT : inter U (fun _ : Fin 1 => a) ⊓ inter U (fun _ : Fin 1 => b) ≤ T) :
    (F.map (homOfLE hTa).op).hom (y ⟨fun _ => a, T01w_sm_const a⟩) =
      (F.map (homOfLE hTb).op).hom (y ⟨fun _ => b, T01w_sm_const b⟩) := by
  have e : inter U ![a, b] = T := (T01w_inter_pair U a b).trans (le_antisymm hT (le_inf hTa hTb))
  refine T01w_eq_of_res F e _ _ ?_
  rw [T01w_res_comp, T01w_res_comp]
  exact (T01w_pair F U y hy hab).symm

theorem T01w_cover {X : TopCat.{u}} {n : ℕ} (V : Fin n → Opens X) (V' : Opens X)
    (hV : V' ≤ ⨆ k, V k) : V' ≤ ⨆ k : Fin n, inter (fun j => V' ⊓ V j) (fun _ : Fin 1 => k) := by
  intro x hx
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hV hx)
  exact Opens.mem_iSup.mpr ⟨k, T01w_le_inter_pt (fun j => V' ⊓ V j) (fun _ : Fin 1 => k)
    (V' ⊓ V k) (fun _ => le_rfl) ⟨hx, hk⟩⟩

theorem T01w_hle {M : TopCat.{u}} (W : Opens M) (U : Opens ((Opens.toTopCat M).obj W)) :
    W.isOpenEmbedding.functor.obj U ≤ W := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2

theorem T01w_glue {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (V' : Opens M) (hV : V' ≤ ⨆ k, V k)
    (y : AltCochain I.1 (fun j => V' ⊓ V j) 0) (hy : altD I.1 (fun j => V' ⊓ V j) 0 y = 0) :
    ∃ s : I.1.obj (op V'), ∀ (f : Fin 1 → Fin n) (hf : StrictMono f),
      (I.1.map (homOfLE (inter_inf_le_self V f V')).op).hom s = y ⟨f, hf⟩ := by
  have hcompat : TopCat.Presheaf.IsCompatible I.1
      (fun k : Fin n => inter (fun j => V' ⊓ V j) (fun _ : Fin 1 => k))
      (fun k : Fin n => y ⟨fun _ => k, T01w_sm_const k⟩) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact T01w_compat_lt I.1 (fun j => V' ⊓ V j) y hy h _ _ le_rfl
    · rfl
    · exact (T01w_compat_lt I.1 (fun j => V' ⊓ V j) y hy h _ _ (inf_comm _ _).le).symm
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' I
    (fun k : Fin n => inter (fun j => V' ⊓ V j) (fun _ : Fin 1 => k)) V'
    (fun k => homOfLE (inter_inf_le_self V (fun _ : Fin 1 => k) V'))
    (T01w_cover V V' hV) (fun k : Fin n => y ⟨fun _ => k, T01w_sm_const k⟩) hcompat
  refine ⟨s, fun f hf => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, f = fun _ => k := ⟨f 0, funext fun x => congrArg f (Subsingleton.elim x 0)⟩
  exact hs k

theorem T01w_inj {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (V' : Opens M) (hV : V' ≤ ⨆ k, V k) (s t : I.1.obj (op V'))
    (h : ∀ k : Fin n, (I.1.map (homOfLE (inter_inf_le_self V (fun _ : Fin 1 => k) V')).op).hom s =
      (I.1.map (homOfLE (inter_inf_le_self V (fun _ : Fin 1 => k) V')).op).hom t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' I (fun k : Fin n => inter (fun j => V' ⊓ V j) (fun _ : Fin 1 => k)) V'
    (fun k => homOfLE (inter_inf_le_self V (fun _ : Fin 1 => k) V')) (T01w_cover V V' hV) s t h

theorem cechSeq_exact_top (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ}
    (V : Fin n → Opens M)
    (w : cechEps (⨆ k, V k) I V ≫ cechDelta (⨆ k, V k) I V = 0) :
    (ShortComplex.mk (cechEps (⨆ k, V k) I V) (cechDelta (⨆ k, V k) I V) w).Exact := by
  apply sheaf_exact_of_sections
  · intro U s t hst
    refine T01w_inj I V _ (T01w_hle (⨆ k, V k) U.unop) s t (fun k => ?_)
    exact congrArg (fun φ => φ ⟨fun _ => k, T01w_sm_const k⟩) hst
  · intro U y hy
    obtain ⟨s, hs⟩ := T01w_glue I V _ (T01w_hle (⨆ k, V k) U.unop) y (congrArg Subtype.val hy)
    refine ⟨s, ?_⟩
    funext σ
    obtain ⟨f, hf⟩ := σ
    exact hs f hf
end N11
theorem cechSeq_exact_top : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (w : cechEps (⨆ k, V k) I V ≫ cechDelta (⨆ k, V k) I V = 0), (ShortComplex.mk (cechEps (⨆ k, V k) I V) (cechDelta (⨆ k, V k) I V) w).Exact
  := @N11.cechSeq_exact_top
namespace N12
theorem ep_rr {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {X Y Z : Opens M}
    (h1 : X ≤ Y) (h2 : Y ≤ Z) (s : F.obj (op Z)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom s) = (F.map (homOfLE (h1.trans h2)).op).hom s := by
  change (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom s = (F.map (homOfLE (h1.trans h2)).op).hom s
  rw [← F.map_comp]
  rfl

theorem ep_restr_pair {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (Ũ : Opens M) (z : AltCochain F (fun k => Ũ ⊓ V k) 1) {X Y : Opens M} (f g : Fin (1 + 1) → Fin n)
    (hf : StrictMono f) (hg : StrictMono g) (e : f = g) (hXY : X ≤ Y)
    (hYf : Y ≤ inter (fun k => Ũ ⊓ V k) f) (hYg : Y ≤ inter (fun k => Ũ ⊓ V k) g) :
    (F.map (homOfLE hXY).op).hom ((F.map (homOfLE hYf).op).hom (z ⟨f, hf⟩))
      = (F.map (homOfLE (hXY.trans hYg)).op).hom (z ⟨g, hg⟩) := by
  subst e
  rw [ep_rr]

theorem ep_cong {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (Ũ : Opens M) (z : AltCochain F (fun k => Ũ ⊓ V k) 1) {Y : Opens M} (f g : Fin (1 + 1) → Fin n)
    (hf : StrictMono f) (hg : StrictMono g) (e : f = g)
    (h : Y ≤ inter (fun k => Ũ ⊓ V k) f) (h' : Y ≤ inter (fun k => Ũ ⊓ V k) g) :
    (F.map (homOfLE h).op).hom (z ⟨f, hf⟩) = (F.map (homOfLE h').op).hom (z ⟨g, hg⟩) := by
  subst e
  rfl

theorem ep_hV {M : TopCat.{u}} {n : ℕ} {V : Fin n → Opens M} {X : Opens M} {p q : Fin n}
    (hp : X ≤ V p) (hq : X ≤ V q) : ∀ k : Fin 2, X ≤ V (![p, q] k) := by
  intro k
  fin_cases k
  exacts [hp, hq]

theorem ep_hV3 {M : TopCat.{u}} {n : ℕ} {V : Fin n → Opens M} {X : Opens M} {p q r : Fin n}
    (hp : X ≤ V p) (hq : X ≤ V q) (hr : X ≤ V r) : ∀ k : Fin 3, X ≤ V (![p, q, r] k) := by
  intro k
  fin_cases k
  exacts [hp, hq, hr]

theorem ep_le_inter {M : TopCat.{u}} {Ũ X : Opens M} {n : ℕ} {V : Fin n → Opens M} {p : ℕ}
    (σ : Fin (p + 1) → Fin n) (hU : X ≤ Ũ) (hV : ∀ k, X ≤ V (σ k)) :
    X ≤ inter (fun k => Ũ ⊓ V k) σ :=
  le_iInf fun k => le_inf hU (hV k)

theorem ep_sm2 {n : ℕ} {a b : Fin n} (h : a < b) : StrictMono ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem ep_sm3 {n : ℕ} {a b c : Fin n} (h1 : a < b) (h2 : b < c) : StrictMono ![a, b, c] := by
  have h3 := lt_trans h1 h2
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem ep_pair_sm {n : ℕ} {τ : Fin 3 → Fin n} (hτ : StrictMono τ) {i j : Fin 3} (hij : i < j) :
    StrictMono ![τ i, τ j] := by
  have h := hτ hij
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem ep_expand {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (Ũ : Opens M) (z : AltCochain F (fun k => Ũ ⊓ V k) 1) (τ : Fin 3 → Fin n) (hτ : StrictMono τ) :
    altD F (fun k => Ũ ⊓ V k) 1 z ⟨τ, hτ⟩ =
      (F.map (homOfLE (inter_le (fun k => Ũ ⊓ V k) τ 0)).op).hom (z ⟨τ ∘ Fin.succAbove 0, hτ.comp (Fin.strictMono_succAbove 0)⟩)
      - (F.map (homOfLE (inter_le (fun k => Ũ ⊓ V k) τ 1)).op).hom (z ⟨τ ∘ Fin.succAbove 1, hτ.comp (Fin.strictMono_succAbove 1)⟩)
      + (F.map (homOfLE (inter_le (fun k => Ũ ⊓ V k) τ 2)).op).hom (z ⟨τ ∘ Fin.succAbove 2, hτ.comp (Fin.strictMono_succAbove 2)⟩) := by
  show ∑ k : Fin 3, ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (inter_le (fun k => Ũ ⊓ V k) τ k)).op).hom
    (z ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul]
  norm_num
  rw [sub_eq_add_neg]


theorem ep_sorted {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (Ũ : Opens M) (z : AltCochain F (fun k => Ũ ⊓ V k) 1) (hz : altD F (fun k => Ũ ⊓ V k) 1 z = 0)
    {p0 p1 p2 : Fin n} (h01 : p0 < p1) (h12 : p1 < p2) {X : Opens M} (hXU : X ≤ Ũ)
    (h0 : X ≤ V p0) (h1 : X ≤ V p1) (h2 : X ≤ V p2) :
    (F.map (homOfLE (ep_le_inter ![p1, p2] hXU (ep_hV h1 h2))).op).hom (z ⟨![p1, p2], ep_sm2 h12⟩)
      - (F.map (homOfLE (ep_le_inter ![p0, p2] hXU (ep_hV h0 h2))).op).hom (z ⟨![p0, p2], ep_sm2 (h01.trans h12)⟩)
      + (F.map (homOfLE (ep_le_inter ![p0, p1] hXU (ep_hV h0 h1))).op).hom (z ⟨![p0, p1], ep_sm2 h01⟩) = 0 := by
  have hτ : StrictMono ![p0, p1, p2] := ep_sm3 h01 h12
  have hXτ : X ≤ inter (fun k => Ũ ⊓ V k) ![p0, p1, p2] :=
    ep_le_inter _ hXU (ep_hV3 h0 h1 h2)
  have hz0 : altD F (fun k => Ũ ⊓ V k) 1 z ⟨![p0, p1, p2], hτ⟩ = 0 := by
    rw [hz]
    rfl
  rw [ep_expand] at hz0
  have hres := congrArg (fun s => (F.map (homOfLE hXτ).op).hom s) hz0
  simp only [map_add, map_sub, map_zero] at hres
  have e0 : ![p0, p1, p2] ∘ Fin.succAbove 0 = ![p1, p2] := by
    funext i
    fin_cases i <;> rfl
  have e1 : ![p0, p1, p2] ∘ Fin.succAbove 1 = ![p0, p2] := by
    funext i
    fin_cases i <;> rfl
  have e2 : ![p0, p1, p2] ∘ Fin.succAbove 2 = ![p0, p1] := by
    funext i
    fin_cases i <;> rfl
  rw [ep_restr_pair F V Ũ z _ _ _ _ e0 hXτ (inter_le (fun k => Ũ ⊓ V k) ![p0, p1, p2] 0)
    (by rw [← e0]; exact inter_le (fun k => Ũ ⊓ V k) ![p0, p1, p2] 0)] at hres
  rw [ep_restr_pair F V Ũ z _ _ _ _ e1 hXτ (inter_le (fun k => Ũ ⊓ V k) ![p0, p1, p2] 1)
    (by rw [← e1]; exact inter_le (fun k => Ũ ⊓ V k) ![p0, p1, p2] 1)] at hres
  rw [ep_restr_pair F V Ũ z _ _ _ _ e2 hXτ (inter_le (fun k => Ũ ⊓ V k) ![p0, p1, p2] 2)
    (by rw [← e2]; exact inter_le (fun k => Ũ ⊓ V k) ![p0, p1, p2] 2)] at hres
  exact hres

def ep_YV {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (Ũ : Opens M) (a : Fin n) (z : AltCochain F (fun k => Ũ ⊓ V k) 1) (p : Fin n) :
    F.obj (op ((Ũ ⊓ V a) ⊓ V p)) :=
  if h : a < p then
    (F.map (homOfLE (ep_le_inter ![a, p] (inf_le_left.trans inf_le_left)
      (ep_hV (inf_le_left.trans inf_le_right) inf_le_right))).op).hom (z ⟨![a, p], ep_sm2 h⟩)
  else if h' : p < a then
    -(F.map (homOfLE (ep_le_inter ![p, a] (inf_le_left.trans inf_le_left)
      (ep_hV inf_le_right (inf_le_left.trans inf_le_right)))).op).hom (z ⟨![p, a], ep_sm2 h'⟩)
  else 0

def ep_y {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (Ũ : Opens M) (a : Fin n) (z : AltCochain F (fun k => Ũ ⊓ V k) 1) :
    AltCochain F (fun k => (Ũ ⊓ V a) ⊓ V k) 0 :=
  fun σ => (F.map (homOfLE (iInf_le (fun k => (Ũ ⊓ V a) ⊓ V (σ.1 k)) 0)).op).hom (ep_YV F V Ũ a z (σ.1 0))

theorem ep_key {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (Ũ : Opens M) (a : Fin n) (z : AltCochain F (fun k => Ũ ⊓ V k) 1) (hz : altD F (fun k => Ũ ⊓ V k) 1 z = 0)
    {β γ : Fin n} (hβγ : β < γ) {X : Opens M} (hXU : X ≤ Ũ) (hXa : X ≤ V a) (hXβ : X ≤ V β) (hXγ : X ≤ V γ) :
    (F.map (homOfLE (le_inf (le_inf hXU hXa) hXγ)).op).hom (ep_YV F V Ũ a z γ)
      - (F.map (homOfLE (le_inf (le_inf hXU hXa) hXβ)).op).hom (ep_YV F V Ũ a z β)
      = (F.map (homOfLE (ep_le_inter ![β, γ] hXU (ep_hV hXβ hXγ))).op).hom (z ⟨![β, γ], ep_sm2 hβγ⟩) := by
  rcases lt_trichotomy a β with h1 | rfl | h1
  · have hae : a < γ := h1.trans hβγ
    simp only [ep_YV, dif_pos h1, dif_pos hae, ep_rr]
    have hs := ep_sorted F V Ũ z hz h1 hβγ hXU hXa hXβ hXγ
    rw [← sub_eq_zero, ← neg_eq_zero, ← hs]
    abel
  · simp only [ep_YV, dif_pos hβγ, dif_neg (lt_irrefl a), map_zero, sub_zero, ep_rr]
  · rcases lt_trichotomy a γ with h2 | rfl | h2
    · simp only [ep_YV, dif_pos h2, dif_neg (not_lt.mpr h1.le), dif_pos h1, ep_rr, map_neg,
        sub_neg_eq_add]
      have hs := ep_sorted F V Ũ z hz h1 h2 hXU hXβ hXa hXγ
      rw [← sub_eq_zero, ← hs]
      abel
    · simp only [ep_YV, dif_neg (lt_irrefl a), dif_pos h1, dif_neg (not_lt.mpr h1.le), ep_rr, map_neg,
        map_zero, zero_sub, neg_neg]
    · simp only [ep_YV, dif_neg (not_lt.mpr h2.le), dif_pos h2, dif_neg (not_lt.mpr h1.le), dif_pos h1,
        ep_rr, map_neg]
      have hs := ep_sorted F V Ũ z hz hβγ h2 hXU hXβ hXγ hXa
      rw [← sub_eq_zero, ← neg_eq_zero, ← hs]
      abel

theorem ep_expand2 {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (O : Opens M) (c : AltCochain F (fun k => O ⊓ V k) 0) (σ : Fin 2 → Fin n) (hσ : StrictMono σ) :
    altD F (fun k => O ⊓ V k) 0 c ⟨σ, hσ⟩ =
      (F.map (homOfLE (inter_le (fun k => O ⊓ V k) σ 0)).op).hom (c ⟨σ ∘ Fin.succAbove 0, hσ.comp (Fin.strictMono_succAbove 0)⟩)
      - (F.map (homOfLE (inter_le (fun k => O ⊓ V k) σ 1)).op).hom (c ⟨σ ∘ Fin.succAbove 1, hσ.comp (Fin.strictMono_succAbove 1)⟩) := by
  show ∑ k : Fin 2, ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (inter_le (fun k => O ⊓ V k) σ k)).op).hom
    (c ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul]
  norm_num
  rw [sub_eq_add_neg]

theorem ep_core {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (Ũ : Opens M) (a : Fin n) (z : AltCochain F (fun k => Ũ ⊓ V k) 1) (hz : altD F (fun k => Ũ ⊓ V k) 1 z = 0) :
    altD F (fun k => (Ũ ⊓ V a) ⊓ V k) 0 (ep_y F V Ũ a z) = cochainRes F V 1 (inf_le_left : Ũ ⊓ V a ≤ Ũ) z := by
  funext σ
  rcases σ with ⟨σ, hσ⟩
  refine (ep_expand2 F V (Ũ ⊓ V a) (ep_y F V Ũ a z) σ hσ).trans ?_
  have hXH : inter (fun k => (Ũ ⊓ V a) ⊓ V k) σ ≤ (Ũ ⊓ V a) ⊓ V (σ 0) :=
    iInf_le (fun k => (Ũ ⊓ V a) ⊓ V (σ k)) 0
  have hXH1 : inter (fun k => (Ũ ⊓ V a) ⊓ V k) σ ≤ (Ũ ⊓ V a) ⊓ V (σ 1) :=
    iInf_le (fun k => (Ũ ⊓ V a) ⊓ V (σ k)) 1
  have hXU := hXH.trans (inf_le_left.trans inf_le_left)
  have hXa := hXH.trans (inf_le_left.trans inf_le_right)
  have hXβ := hXH.trans inf_le_right
  have hXγ := hXH1.trans inf_le_right
  have hβγ : σ 0 < σ 1 := hσ (by decide)
  have key := ep_key F V Ũ a z hz hβγ hXU hXa hXβ hXγ
  have e' : ![σ 0, σ 1] = σ := by
    funext i
    fin_cases i <;> rfl
  have hc := ep_cong F V Ũ z (![σ 0, σ 1]) σ (ep_sm2 hβγ) hσ e'
    (ep_le_inter ![σ 0, σ 1] hXU (ep_hV hXβ hXγ)) (inter_inf_mono V σ inf_le_left)
  simp only [ep_y]
  erw [ep_rr, ep_rr]
  exact key.trans hc

theorem ep_transfer {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (Ũ : Opens M) (a : Fin n) (z : AltCochain F (fun k => Ũ ⊓ V k) 1)
    (hz : altD F (fun k => Ũ ⊓ V k) 1 z = 0) (O : Opens M) (e : O = Ũ ⊓ V a) :
    ∃ y : AltCochain F (fun k => O ⊓ V k) 0,
      altD F (fun k => O ⊓ V k) 0 y = cochainRes F V 1 (e.le.trans inf_le_left) z := by
  subst e
  exact ⟨ep_y F V Ũ a z, ep_core F V Ũ a z hz⟩

theorem ep_functor_comap {M : TopCat.{u}} (W Wv : Opens M) (h : Wv ≤ W) :
    W.isOpenEmbedding.functor.obj (Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ Wv) = Wv := by
  ext m
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hm
    exact ⟨⟨m, h hm⟩, hm, rfl⟩

theorem ep_comap_le {M : TopCat.{u}} (W : Opens M) (U : Opens ↥W) (Wv : Opens M)
    (h : Wv ≤ W.isOpenEmbedding.functor.obj U) :
    Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ Wv ≤ U := by
  intro y hy
  obtain ⟨u, hu, hue⟩ := h hy
  have huy : u = y := Subtype.ext hue
  rw [← huy]
  exact hu

theorem ep_functor_le {M : TopCat.{u}} (W : Opens M) (U : Opens ↥W) :
    W.isOpenEmbedding.functor.obj U ≤ W := by
  intro m hm
  obtain ⟨y, -, rfl⟩ := hm
  exact y.2

theorem cechDelta_epi_top : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ}
    (V : Fin n → Opens M), Epi (cechDelta (⨆ k, V k) I V) := by
  intro M I n V
  apply sheaf_epi_of_locally_surjective
  intro U z x hx
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp x.2
  have hxU : x.1 ∈ (⨆ k, V k : Opens M).isOpenEmbedding.functor.obj U := ⟨x, hx, rfl⟩
  have hz : altD I.1 (fun k => (⨆ k, V k : Opens M).isOpenEmbedding.functor.obj U ⊓ V k) 1 z.1 = 0 :=
    AddMonoidHom.mem_ker.mp z.2
  have hWvW : (⨆ k, V k : Opens M).isOpenEmbedding.functor.obj U ⊓ V a ≤ (⨆ k, V k : Opens M) :=
    inf_le_left.trans (ep_functor_le _ _)
  have hfun := ep_functor_comap (⨆ k, V k : Opens M) _ hWvW
  obtain ⟨y, hy⟩ := ep_transfer I.1 V _ a z.1 hz _ hfun
  refine ⟨Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ _, ep_comap_le _ U _ inf_le_left, ⟨hxU, ha⟩, ⟨y, ?_⟩⟩
  apply Subtype.ext
  exact hy
end N12
theorem cechDelta_epi_top : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M), Epi (cechDelta (⨆ k, V k) I V)
  := @N12.cechDelta_epi_top
namespace N1









theorem step1_H1 : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M),
    (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) →
    ∀ {n : ℕ} (V : Fin n → Opens M) (z : AltCochain I.1 V 1), altD I.1 V 1 z = 0 → ∃ y : AltCochain I.1 V 0, altD I.1 V 0 y = z := by
  intro M I hyp n V z hz
  have hex := ShortComplex.ShortExact.mk' (cechSeq_exact_top M I V (cechEps_delta_zero M I (⨆ k, V k) V)) (cechEps_mono_top M I V) (cechDelta_epi_top M I V)
  obtain ⟨zz, hzz⟩ := cech_top_section M I V z hz
  obtain ⟨y, hy⟩ := hyp (⨆ k, V k) (restr (⨆ k, V k) (cechCSheaf I V 0)) (restr (⨆ k, V k) (cechZ1Sheaf I V)) (cechEps (⨆ k, V k) I V) (cechDelta (⨆ k, V k) I V) (cechEps_delta_zero M I (⨆ k, V k) V) hex zz
  exact hzz y hy
end N1
theorem step1_H1 : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M),
    (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) →
    ∀ {n : ℕ} (V : Fin n → Opens M) (z : AltCochain I.1 V 1), altD I.1 V 1 z = 0 → ∃ y : AltCochain I.1 V 0, altD I.1 V 0 y = z
  := @N1.step1_H1
namespace N13
theorem T02_le_pt {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {p : ℕ}
    (σ : Fin (p + 1) → ι) (k : Fin (p + 1)) : inter U σ ≤ U (σ k) :=
  iInf_le (fun j => U (σ j)) k

theorem T02_le_of_pt {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {p : ℕ}
    (σ : Fin (p + 1) → ι) (c : Opens X) (h : ∀ k, c ≤ U (σ k)) : c ≤ inter U σ :=
  le_iInf h

theorem T02_res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) =
      (F.map (homOfLE (h1.trans h2)).op).hom x := by
  change (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x = _
  rw [← F.map_comp]
  rfl

theorem T02_cochain_eq {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] {p : ℕ} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) (c : AltCochain F U p) {S : Opens X} {f g : Fin (p + 1) → ι}
    (hf : StrictMono f) (hg : StrictMono g) (hfg : f = g) (h1 : S ≤ inter U f) (h2 : S ≤ inter U g) :
    (F.map (homOfLE h1).op).hom (c ⟨f, hf⟩) = (F.map (homOfLE h2).op).hom (c ⟨g, hg⟩) := by
  subst hfg
  rfl

theorem T02_cons_sm {n m : ℕ} (τ : Fin (m + 1) → Fin n) (hτ : StrictMono τ) :
    StrictMono (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ j)) : Fin (m + 2) → Fin (n + 1)) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
    exact Fin.succ_pos _
  | succ j =>
    have e : Fin.castSucc (Fin.succ j) = Fin.succ (Fin.castSucc j) := Fin.ext (by simp)
    rw [e, Fin.cons_succ, Fin.cons_succ]
    exact Fin.succ_lt_succ_iff.mpr (hτ Fin.castSucc_lt_succ)

theorem T02_le_cons {X : TopCat.{u}} {n m : ℕ} (U : Fin (n + 1) → Opens X) (τ : Fin (m + 1) → Fin n) :
    inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤
      inter U (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ j)) : Fin (m + 2) → Fin (n + 1)) := by
  apply T02_le_of_pt
  intro k
  induction k using Fin.cases with
  | zero => exact (T02_le_pt (fun i : Fin n => U 0 ⊓ U i.succ) τ 0).trans inf_le_left
  | succ j => exact (T02_le_pt (fun i : Fin n => U 0 ⊓ U i.succ) τ j).trans inf_le_right

theorem T02_le_T {X : TopCat.{u}} {n m : ℕ} (U : Fin (n + 1) → Opens X) (τ : Fin (m + 1) → Fin n) :
    inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤ inter (fun j : Fin n => U j.succ) τ := by
  apply T02_le_of_pt
  intro k
  exact (T02_le_pt (fun i : Fin n => U 0 ⊓ U i.succ) τ k).trans inf_le_right

theorem T02_cons_sa0 {n m : ℕ} (t : Fin (m + 1) → Fin n) :
    (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (t j)) : Fin (m + 2) → Fin (n + 1)) ∘
      Fin.succAbove 0 = fun i => Fin.succ (t i) := by
  funext i
  simp [Fin.succAbove_zero]

theorem T02_cons_sa_succ {n m : ℕ} (t : Fin (m + 1) → Fin n) (j : Fin (m + 1)) :
    (Fin.cons (0 : Fin (n + 1)) (fun k => Fin.succ (t k)) : Fin (m + 2) → Fin (n + 1)) ∘
      Fin.succAbove (Fin.succ j) =
      (Fin.cons (0 : Fin (n + 1)) (fun k => Fin.succ (t (Fin.succAbove j k))) : Fin (m + 1) → Fin (n + 1)) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [Fin.succ_succAbove_zero]
  | succ k => simp [Fin.succ_succAbove_succ]

theorem T02_cons_le_succ {X : TopCat.{u}} {n m : ℕ} (U : Fin (n + 1) → Opens X) (t : Fin (m + 1) → Fin n) :
    inter U (Fin.cons (0 : Fin (n + 1)) (fun k => Fin.succ (t k)) : Fin (m + 2) → Fin (n + 1)) ≤
      inter U (fun i => Fin.succ (t i)) :=
  (inter_le U (Fin.cons (0 : Fin (n + 1)) (fun k => Fin.succ (t k)) : Fin (m + 2) → Fin (n + 1)) 0).trans
    (le_of_eq (congrArg (inter U) (T02_cons_sa0 t)))

theorem T02_cons_le_cons {X : TopCat.{u}} {n m : ℕ} (U : Fin (n + 1) → Opens X) (t : Fin (m + 1) → Fin n)
    (j : Fin (m + 1)) :
    inter U (Fin.cons (0 : Fin (n + 1)) (fun k => Fin.succ (t k)) : Fin (m + 2) → Fin (n + 1)) ≤
      inter U (Fin.cons (0 : Fin (n + 1)) (fun k => Fin.succ (t (Fin.succAbove j k))) : Fin (m + 1) → Fin (n + 1)) :=
  (inter_le U (Fin.cons (0 : Fin (n + 1)) (fun k => Fin.succ (t k)) : Fin (m + 2) → Fin (n + 1)) (Fin.succ j)).trans
    (le_of_eq (congrArg (inter U) (T02_cons_sa_succ t j)))

/-- The cocycle identity of c at the tuple (0, succ ∘ t), in the form used for the link cocycle. -/
theorem T02_S1 {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n f : ℕ}
    (U : Fin (n + 1) → Opens X) (c : AltCochain F U (f + 1 + 1)) (hc : altD F U (f + 1 + 1) c = 0)
    (t : Fin (f + 1 + 1 + 1) → Fin n) (ht : StrictMono t) :
    (F.map (homOfLE (T02_cons_le_succ U t)).op).hom
        (c ⟨fun i => Fin.succ (t i), Fin.strictMono_succ.comp ht⟩) =
      ∑ j : Fin (f + 1 + 1 + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        (F.map (homOfLE (T02_cons_le_cons U t j)).op).hom
          (c ⟨Fin.cons (0 : Fin (n + 1)) (fun k => Fin.succ (t (Fin.succAbove j k))),
            T02_cons_sm (fun k => t (Fin.succAbove j k)) (ht.comp (Fin.strictMono_succAbove j))⟩) := by
  have h0 := congrFun hc ⟨Fin.cons (0 : Fin (n + 1)) (fun k => Fin.succ (t k)), T02_cons_sm t ht⟩
  have hz : ∀ τ, (0 : AltCochain F U (f + 1 + 1 + 1)) τ = 0 := fun _ => rfl
  rw [hz] at h0
  simp only [altD] at h0
  rw [Fin.sum_univ_succ] at h0
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib] at h0
  have e0 := T02_cochain_eq F U c ((T02_cons_sm t ht).comp (Fin.strictMono_succAbove 0))
    (Fin.strictMono_succ.comp ht) (T02_cons_sa0 t)
    (inter_le U (Fin.cons (0 : Fin (n + 1)) (fun k => Fin.succ (t k)) : Fin (f + 1 + 1 + 1 + 1) → Fin (n + 1)) 0)
    (T02_cons_le_succ U t)
  have ej := fun j : Fin (f + 1 + 1 + 1) => T02_cochain_eq F U c
    ((T02_cons_sm t ht).comp (Fin.strictMono_succAbove (Fin.succ j)))
    (T02_cons_sm (fun k => t (Fin.succAbove j k)) (ht.comp (Fin.strictMono_succAbove j)))
    (T02_cons_sa_succ t j)
    (inter_le U (Fin.cons (0 : Fin (n + 1)) (fun k => Fin.succ (t k)) : Fin (f + 1 + 1 + 1 + 1) → Fin (n + 1)) (Fin.succ j))
    (T02_cons_le_cons U t j)
  simp only [e0, ej] at h0
  exact add_neg_eq_zero.mp h0

theorem T02_link_cocycle {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    {n f : ℕ} (U : Fin (n + 1) → Opens X) (c : AltCochain F U (f + 1 + 1)) (hc : altD F U (f + 1 + 1) c = 0)
    (cT : AltCochain F (fun j : Fin n => U j.succ) (f + 1 + 1))
    (hcT : ∀ τ : {τ : Fin (f + 1 + 1 + 1) → Fin n // StrictMono τ}, cT τ = c ⟨fun i => Fin.succ (τ.1 i), Fin.strictMono_succ.comp τ.2⟩)
    (bp : AltCochain F (fun j : Fin n => U j.succ) (f + 1))
    (hbp : altD F (fun j : Fin n => U j.succ) (f + 1) bp = cT)
    (le1 : ∀ τ : Fin (f + 1 + 1) → Fin n, inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤
      inter U (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ j)) : Fin (f + 1 + 1 + 1) → Fin (n + 1)))
    (le2 : ∀ τ : Fin (f + 1 + 1) → Fin n, inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤
      inter (fun j : Fin n => U j.succ) τ)
    (sm : ∀ τ : {τ : Fin (f + 1 + 1) → Fin n // StrictMono τ},
      StrictMono (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ.1 j)) : Fin (f + 1 + 1 + 1) → Fin (n + 1)))
    (g : AltCochain F (fun i : Fin n => U 0 ⊓ U i.succ) (f + 1))
    (hg : ∀ τ : {τ : Fin (f + 1 + 1) → Fin n // StrictMono τ}, g τ =
      (F.map (homOfLE (le1 τ.1)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ.1 j)), sm τ⟩) -
        (F.map (homOfLE (le2 τ.1)).op).hom (bp τ)) :
    altD F (fun i : Fin n => U 0 ⊓ U i.succ) (f + 1) g = 0 := by
  funext ⟨σ, hσ⟩
  have hS1 := T02_S1 F U c hc σ hσ
  have s1 : (∑ k : Fin (f + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.map (homOfLE (inter_le (fun i : Fin n => U 0 ⊓ U i.succ) σ k)).op).hom
        ((F.map (homOfLE (le1 (σ ∘ k.succAbove))).op).hom
          (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ ((σ ∘ k.succAbove) j)),
            sm ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩⟩)))
      = ∑ k : Fin (f + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
        (F.map (homOfLE ((T02_le_cons U σ).trans (T02_cons_le_cons U σ k))).op).hom
          (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ ((σ ∘ k.succAbove) j)),
            sm ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩⟩) :=
    Finset.sum_congr rfl fun k _ => by rw [T02_res_comp]
  have s2 : (∑ k : Fin (f + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
        (F.map (homOfLE ((T02_le_cons U σ).trans (T02_cons_le_cons U σ k))).op).hom
          (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ ((σ ∘ k.succAbove) j)),
            sm ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩⟩))
      = (F.map (homOfLE (T02_le_cons U σ)).op).hom
          (∑ k : Fin (f + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
            (F.map (homOfLE (T02_cons_le_cons U σ k)).op).hom
              (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ ((σ ∘ k.succAbove) j)),
                sm ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩⟩)) := by
    simp only [map_sum, map_zsmul, T02_res_comp]
  have hX : (∑ k : Fin (f + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.map (homOfLE (inter_le (fun i : Fin n => U 0 ⊓ U i.succ) σ k)).op).hom
        ((F.map (homOfLE (le1 (σ ∘ k.succAbove))).op).hom
          (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ ((σ ∘ k.succAbove) j)),
            sm ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩⟩)))
      = (F.map (homOfLE ((T02_le_cons U σ).trans (T02_cons_le_succ U σ))).op).hom
          (c ⟨fun i => Fin.succ (σ i), Fin.strictMono_succ.comp hσ⟩) := by
    rw [s1, s2]
    exact (congrArg (F.map (homOfLE (T02_le_cons U σ)).op).hom hS1).symm.trans
      (T02_res_comp F (T02_le_cons U σ) (T02_cons_le_succ U σ) _)
  have hY : (∑ k : Fin (f + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
      (F.map (homOfLE (inter_le (fun i : Fin n => U 0 ⊓ U i.succ) σ k)).op).hom
        ((F.map (homOfLE (le2 (σ ∘ k.succAbove))).op).hom
          (bp ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩)))
      = (F.map (homOfLE (T02_le_T U σ)).op).hom
          (c ⟨fun i => Fin.succ (σ i), Fin.strictMono_succ.comp hσ⟩) := by
    have t1 : (∑ k : Fin (f + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
        (F.map (homOfLE (inter_le (fun i : Fin n => U 0 ⊓ U i.succ) σ k)).op).hom
          ((F.map (homOfLE (le2 (σ ∘ k.succAbove))).op).hom
            (bp ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩)))
        = ∑ k : Fin (f + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
          (F.map (homOfLE (T02_le_T U σ)).op).hom
            ((F.map (homOfLE (inter_le (fun j : Fin n => U j.succ) σ k)).op).hom
              (bp ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩)) :=
      Finset.sum_congr rfl fun k _ => by rw [T02_res_comp, T02_res_comp]
    have t2 : (∑ k : Fin (f + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
          (F.map (homOfLE (T02_le_T U σ)).op).hom
            ((F.map (homOfLE (inter_le (fun j : Fin n => U j.succ) σ k)).op).hom
              (bp ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩)))
        = (F.map (homOfLE (T02_le_T U σ)).op).hom
          (∑ k : Fin (f + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
            (F.map (homOfLE (inter_le (fun j : Fin n => U j.succ) σ k)).op).hom
              (bp ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩)) := by
      simp only [map_sum, map_zsmul]
    have t3 : (F.map (homOfLE (T02_le_T U σ)).op).hom
          (∑ k : Fin (f + 1 + 1 + 1), ((-1 : ℤ) ^ (k : ℕ)) •
            (F.map (homOfLE (inter_le (fun j : Fin n => U j.succ) σ k)).op).hom
              (bp ⟨σ ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩))
        = (F.map (homOfLE (T02_le_T U σ)).op).hom
          (altD F (fun j : Fin n => U j.succ) (f + 1) bp ⟨σ, hσ⟩) := rfl
    rw [t1, t2, t3, congrFun hbp ⟨σ, hσ⟩, hcT ⟨σ, hσ⟩]
  simp only [altD, hg, map_sub, smul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (hX.trans hY.symm)
end N13
theorem T02_link_cocycle : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n f : ℕ}
    (U : Fin (n + 1) → Opens X) (c : AltCochain F U (f + 1 + 1)) (hc : altD F U (f + 1 + 1) c = 0)
    (cT : AltCochain F (fun j : Fin n => U j.succ) (f + 1 + 1))
    (hcT : ∀ τ : {τ : Fin (f + 1 + 1 + 1) → Fin n // StrictMono τ}, cT τ = c ⟨fun i => Fin.succ (τ.1 i), Fin.strictMono_succ.comp τ.2⟩)
    (bp : AltCochain F (fun j : Fin n => U j.succ) (f + 1))
    (hbp : altD F (fun j : Fin n => U j.succ) (f + 1) bp = cT)
    (le1 : ∀ τ : Fin (f + 1 + 1) → Fin n, inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤
      inter U (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ j)) : Fin (f + 1 + 1 + 1) → Fin (n + 1)))
    (le2 : ∀ τ : Fin (f + 1 + 1) → Fin n, inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤
      inter (fun j : Fin n => U j.succ) τ)
    (sm : ∀ τ : {τ : Fin (f + 1 + 1) → Fin n // StrictMono τ},
      StrictMono (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ.1 j)) : Fin (f + 1 + 1 + 1) → Fin (n + 1)))
    (g : AltCochain F (fun i : Fin n => U 0 ⊓ U i.succ) (f + 1))
    (hg : ∀ τ : {τ : Fin (f + 1 + 1) → Fin n // StrictMono τ}, g τ =
      (F.map (homOfLE (le1 τ.1)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ.1 j)), sm τ⟩) -
        (F.map (homOfLE (le2 τ.1)).op).hom (bp τ)),
    altD F (fun i : Fin n => U 0 ⊓ U i.succ) (f + 1) g = 0
  := @N13.T02_link_cocycle
namespace N14
theorem t14_ne_lo {n m : ℕ} (σ : Fin (m + 2) → Fin (n + 1)) (hs : StrictMono σ) (h0 : σ 0 = 0)
    (i : Fin (m + 1)) : σ i.succ ≠ 0 := by
  intro e
  have h := hs (Fin.succ_pos i)
  rw [h0, e] at h
  exact lt_irrefl _ h

def t14_lo {n m : ℕ} (σ : Fin (m + 2) → Fin (n + 1)) (hs : StrictMono σ) (h0 : σ 0 = 0) :
    Fin (m + 1) → Fin n :=
  fun i => Fin.pred (σ i.succ) (t14_ne_lo σ hs h0 i)

theorem t14_lo_sm {n m : ℕ} (σ : Fin (m + 2) → Fin (n + 1)) (hs : StrictMono σ) (h0 : σ 0 = 0) :
    StrictMono (t14_lo σ hs h0) := by
  intro i j hij
  have h1 := hs (Fin.succ_lt_succ_iff.mpr hij)
  have a1 := Nat.pos_of_ne_zero (fun e => t14_ne_lo σ hs h0 i (Fin.ext e))
  have a2 := Nat.pos_of_ne_zero (fun e => t14_ne_lo σ hs h0 j (Fin.ext e))
  rw [Fin.lt_def] at h1 ⊢
  simp only [t14_lo, Fin.val_pred]
  omega

theorem t14_ne_hi {n m : ℕ} (σ : Fin (m + 1) → Fin (n + 1)) (hs : StrictMono σ) (h0 : σ 0 ≠ 0)
    (i : Fin (m + 1)) : σ i ≠ 0 := by
  intro e
  have h := hs.monotone (Fin.zero_le i)
  rw [e] at h
  exact h0 (le_antisymm h (Fin.zero_le _))

def t14_hi {n m : ℕ} (σ : Fin (m + 1) → Fin (n + 1)) (hs : StrictMono σ) (h0 : σ 0 ≠ 0) :
    Fin (m + 1) → Fin n :=
  fun i => Fin.pred (σ i) (t14_ne_hi σ hs h0 i)

theorem t14_hi_sm {n m : ℕ} (σ : Fin (m + 1) → Fin (n + 1)) (hs : StrictMono σ) (h0 : σ 0 ≠ 0) :
    StrictMono (t14_hi σ hs h0) := by
  intro i j hij
  have h1 := hs hij
  have a1 := Nat.pos_of_ne_zero (fun e => t14_ne_hi σ hs h0 i (Fin.ext e))
  have a2 := Nat.pos_of_ne_zero (fun e => t14_ne_hi σ hs h0 j (Fin.ext e))
  rw [Fin.lt_def] at h1 ⊢
  simp only [t14_hi, Fin.val_pred]
  omega

theorem t14_le_lo {X : TopCat.{u}} {n m : ℕ} (U : Fin (n + 1) → Opens X) (σ : Fin (m + 2) → Fin (n + 1))
    (hs : StrictMono σ) (h0 : σ 0 = 0) :
    inter U σ ≤ inter (fun i : Fin n => U 0 ⊓ U i.succ) (t14_lo σ hs h0) := by
  unfold inter
  refine le_iInf fun i => le_inf ?_ ?_
  · have h := iInf_le (fun j => U (σ j)) 0
    rw [h0] at h
    exact h
  · have h := iInf_le (fun j => U (σ j)) i.succ
    have e : (t14_lo σ hs h0 i).succ = σ i.succ := Fin.succ_pred _ _
    show _ ≤ U (t14_lo σ hs h0 i).succ
    rw [e]
    exact h

theorem t14_le_hi {X : TopCat.{u}} {n m : ℕ} (U : Fin (n + 1) → Opens X) (σ : Fin (m + 1) → Fin (n + 1))
    (hs : StrictMono σ) (h0 : σ 0 ≠ 0) :
    inter U σ ≤ inter (fun j : Fin n => U j.succ) (t14_hi σ hs h0) := by
  unfold inter
  refine le_iInf fun k => ?_
  have e : (t14_hi σ hs h0 k).succ = σ k := Fin.succ_pred _ _
  show _ ≤ U (t14_hi σ hs h0 k).succ
  rw [e]
  exact iInf_le (fun j => U (σ j)) k
theorem t14_rr {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (s : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom s) = (F.map (homOfLE (h1.trans h2)).op).hom s := by
  change (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom s = (F.map (homOfLE (h1.trans h2)).op).hom s
  rw [← F.map_comp]
  rfl

theorem t14_cong {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {m p : ℕ} (U : Fin m → Opens X)
    (c : AltCochain F U p) (f g : Fin (p + 1) → Fin m) (hf : StrictMono f) (hg : StrictMono g) (e : f = g)
    {Y : Opens X} (h : Y ≤ inter U f) (h' : Y ≤ inter U g) :
    (F.map (homOfLE h).op).hom (c ⟨f, hf⟩) = (F.map (homOfLE h').op).hom (c ⟨g, hg⟩) := by
  subst e
  rfl

theorem t14_refl {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {Y : Opens X}
    (s : F.obj (op Y)) (h : Y ≤ Y) : (F.map (homOfLE h).op).hom s = s := by
  have e : homOfLE h = 𝟙 Y := rfl
  rw [e]
  simp

def t14_b {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n f : ℕ} (U : Fin (n + 1) → Opens X)
    (bp : AltCochain F (fun j : Fin n => U j.succ) (f + 1))
    (h : AltCochain F (fun i : Fin n => U 0 ⊓ U i.succ) f) : AltCochain F U (f + 1) :=
  fun σ =>
    if h0 : σ.1 0 = 0 then
      -(F.map (homOfLE (t14_le_lo (m := f) U σ.1 σ.2 h0)).op).hom
        (h ⟨t14_lo (m := f) σ.1 σ.2 h0, t14_lo_sm (m := f) σ.1 σ.2 h0⟩)
    else
      (F.map (homOfLE (t14_le_hi (m := f + 1) U σ.1 σ.2 h0)).op).hom
        (bp ⟨t14_hi (m := f + 1) σ.1 σ.2 h0, t14_hi_sm (m := f + 1) σ.1 σ.2 h0⟩)

theorem t14_b_hi {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n f : ℕ} (U : Fin (n + 1) → Opens X)
    (bp : AltCochain F (fun j : Fin n => U j.succ) (f + 1))
    (h : AltCochain F (fun i : Fin n => U 0 ⊓ U i.succ) f)
    (ρ : {ρ : Fin (f + 1 + 1) → Fin (n + 1) // StrictMono ρ}) (h0 : ρ.1 0 ≠ 0) :
    t14_b F U bp h ρ = (F.map (homOfLE (t14_le_hi (m := f + 1) U ρ.1 ρ.2 h0)).op).hom
      (bp ⟨t14_hi (m := f + 1) ρ.1 ρ.2 h0, t14_hi_sm (m := f + 1) ρ.1 ρ.2 h0⟩) := by
  simp only [t14_b, dif_neg h0]

theorem t14_b_lo {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n f : ℕ} (U : Fin (n + 1) → Opens X)
    (bp : AltCochain F (fun j : Fin n => U j.succ) (f + 1))
    (h : AltCochain F (fun i : Fin n => U 0 ⊓ U i.succ) f)
    (ρ : {ρ : Fin (f + 1 + 1) → Fin (n + 1) // StrictMono ρ}) (h0 : ρ.1 0 = 0) :
    t14_b F U bp h ρ = -(F.map (homOfLE (t14_le_lo (m := f) U ρ.1 ρ.2 h0)).op).hom
      (h ⟨t14_lo (m := f) ρ.1 ρ.2 h0, t14_lo_sm (m := f) ρ.1 ρ.2 h0⟩) := by
  simp only [t14_b, dif_pos h0]

theorem T02_extend {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n f : ℕ} (U : Fin (n + 1) → Opens X)
    (c : AltCochain F U (f + 1 + 1))
    (cT : AltCochain F (fun j : Fin n => U j.succ) (f + 1 + 1))
    (hcT : ∀ τ : {τ : Fin (f + 1 + 1 + 1) → Fin n // StrictMono τ}, cT τ = c ⟨fun i => Fin.succ (τ.1 i), Fin.strictMono_succ.comp τ.2⟩)
    (bp : AltCochain F (fun j : Fin n => U j.succ) (f + 1))
    (hbp : altD F (fun j : Fin n => U j.succ) (f + 1) bp = cT)
    (le1 : ∀ τ : Fin (f + 1 + 1) → Fin n, inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤ inter U (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ j)) : Fin (f + 1 + 1 + 1) → Fin (n + 1)))
    (le2 : ∀ τ : Fin (f + 1 + 1) → Fin n, inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤ inter (fun j : Fin n => U j.succ) τ)
    (sm : ∀ τ : {τ : Fin (f + 1 + 1) → Fin n // StrictMono τ}, StrictMono (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ.1 j)) : Fin (f + 1 + 1 + 1) → Fin (n + 1)))
    (g : AltCochain F (fun i : Fin n => U 0 ⊓ U i.succ) (f + 1))
    (hg : ∀ τ : {τ : Fin (f + 1 + 1) → Fin n // StrictMono τ}, g τ = (F.map (homOfLE (le1 τ.1)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ.1 j)), sm τ⟩) - (F.map (homOfLE (le2 τ.1)).op).hom (bp τ))
    (h : AltCochain F (fun i : Fin n => U 0 ⊓ U i.succ) f)
    (hh : altD F (fun i : Fin n => U 0 ⊓ U i.succ) f h = g) :
    ∃ b : AltCochain F U (f + 1), altD F U (f + 1) b = c := by
  refine ⟨t14_b F U bp h, ?_⟩
  funext σ
  rcases eq_or_ne (σ.1 0) 0 with h0 | h0
  · -- lo case: the k = 0 term is in the hi branch, the others in the lo branch
    set τ0 := t14_lo (m := f + 1) σ.1 σ.2 h0 with hτ0def
    have hs0 : StrictMono τ0 := t14_lo_sm (m := f + 1) σ.1 σ.2 h0
    have R_L : inter U σ.1 ≤ inter (fun i : Fin n => U 0 ⊓ U i.succ) τ0 :=
      t14_le_lo (m := f + 1) U σ.1 σ.2 h0
    have Eσ0 : σ.1 = Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ0 j)) := by
      funext i
      induction i using Fin.cases with
      | zero => simpa using h0
      | succ j =>
        simp only [Fin.cons_succ]
        exact (Fin.succ_pred _ _).symm
    have hA0 : (F.map (homOfLE (inter_le U σ.1 (0 : Fin (f + 1 + 2)))).op).hom
        (t14_b F U bp h ⟨σ.1 ∘ (0 : Fin (f + 1 + 2)).succAbove, σ.2.comp (Fin.strictMono_succAbove 0)⟩)
        = (F.map (homOfLE (R_L.trans (le2 τ0))).op).hom (bp ⟨τ0, hs0⟩) := by
      have hk : (σ.1 ∘ (0 : Fin (f + 1 + 2)).succAbove) 0 ≠ 0 := by
        show σ.1 ((0 : Fin (f + 1 + 2)).succAbove 0) ≠ 0
        rw [Fin.succAbove_zero]
        exact t14_ne_lo σ.1 σ.2 h0 0
      rw [t14_b_hi F U bp h ⟨σ.1 ∘ (0 : Fin (f + 1 + 2)).succAbove, σ.2.comp (Fin.strictMono_succAbove 0)⟩ hk,
        t14_rr F]
      try rfl
    have hB : ∀ j : Fin (f + 2),
        (F.map (homOfLE (inter_le U σ.1 (Fin.succ j))).op).hom
          (t14_b F U bp h ⟨σ.1 ∘ (Fin.succ j).succAbove, σ.2.comp (Fin.strictMono_succAbove _)⟩)
        = -(F.map (homOfLE (R_L.trans (inter_le (fun i : Fin n => U 0 ⊓ U i.succ) τ0 j))).op).hom
          (h ⟨τ0 ∘ j.succAbove, hs0.comp (Fin.strictMono_succAbove j)⟩) := by
      intro j
      have hz : (σ.1 ∘ (Fin.succ j).succAbove) 0 = 0 := by
        show σ.1 ((Fin.succ j).succAbove 0) = 0
        rw [Fin.succ_succAbove_zero]
        exact h0
      rw [t14_b_lo F U bp h ⟨σ.1 ∘ (Fin.succ j).succAbove, σ.2.comp (Fin.strictMono_succAbove _)⟩ hz,
        map_neg, t14_rr F]
      congr 1
      have e2 : t14_lo (m := f) (σ.1 ∘ (Fin.succ j).succAbove)
          (σ.2.comp (Fin.strictMono_succAbove _)) hz = τ0 ∘ j.succAbove := by
        funext i
        rw [hτ0def]
        dsimp only [t14_lo, Function.comp]
        congr 1
        rw [Fin.succ_succAbove_succ]
      exact t14_cong F (fun i : Fin n => U 0 ⊓ U i.succ) h
        (t14_lo (m := f) (σ.1 ∘ (Fin.succ j).succAbove) (σ.2.comp (Fin.strictMono_succAbove _)) hz)
        (τ0 ∘ j.succAbove)
        (t14_lo_sm (m := f) (σ.1 ∘ (Fin.succ j).succAbove) (σ.2.comp (Fin.strictMono_succAbove _)) hz)
        (hs0.comp (Fin.strictMono_succAbove j)) e2 _ _
    have hC : ∑ j : Fin (f + 2),
        ((-1 : ℤ) ^ ((Fin.succ j : Fin (f + 1 + 2)) : ℕ)) •
          (F.map (homOfLE (inter_le U σ.1 (Fin.succ j))).op).hom
            (t14_b F U bp h ⟨σ.1 ∘ (Fin.succ j).succAbove, σ.2.comp (Fin.strictMono_succAbove _)⟩)
        = (F.map (homOfLE R_L).op).hom
            (altD F (fun i : Fin n => U 0 ⊓ U i.succ) f h ⟨τ0, hs0⟩) := by
      unfold altD
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, hB j, t14_rr F]
      simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, smul_neg, neg_neg]
    have hhτ : altD F (fun i : Fin n => U 0 ⊓ U i.succ) f h ⟨τ0, hs0⟩ = g ⟨τ0, hs0⟩ := by
      rw [hh]
    have hgτ : g ⟨τ0, hs0⟩ = (F.map (homOfLE (le1 τ0)).op).hom
        (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ0 j)), sm ⟨τ0, hs0⟩⟩)
        - (F.map (homOfLE (le2 τ0)).op).hom (bp ⟨τ0, hs0⟩) := hg ⟨τ0, hs0⟩
    have hR1 : (F.map (homOfLE R_L).op).hom
        ((F.map (homOfLE (le1 τ0)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ0 j)), sm ⟨τ0, hs0⟩⟩))
        = c σ := by
      rw [t14_rr F]
      exact (t14_cong F U c (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ0 j))) σ.1 (sm ⟨τ0, hs0⟩) σ.2
        Eσ0.symm (R_L.trans (le1 τ0)) le_rfl).trans (t14_refl F _ le_rfl)
    have hR2 : (F.map (homOfLE R_L).op).hom ((F.map (homOfLE (le2 τ0)).op).hom (bp ⟨τ0, hs0⟩))
        = (F.map (homOfLE (R_L.trans (le2 τ0))).op).hom (bp ⟨τ0, hs0⟩) := t14_rr F _ _ _
    unfold altD
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul]
    rw [hA0, hC, hhτ, hgτ, map_sub, hR1, hR2]
    abel
  · -- hi case: every tuple of the boundary is in the hi branch
    set τ1 := t14_hi (m := f + 2) σ.1 σ.2 h0 with hτ1def
    have hs1 : StrictMono τ1 := t14_hi_sm (m := f + 2) σ.1 σ.2 h0
    have R_I : inter U σ.1 ≤ inter (fun j : Fin n => U j.succ) τ1 :=
      t14_le_hi (m := f + 2) U σ.1 σ.2 h0
    have Eσ1 : σ.1 = fun i => Fin.succ (τ1 i) := by
      funext i
      exact (Fin.succ_pred _ _).symm
    have H1 : altD F (fun j : Fin n => U j.succ) (f + 1) bp ⟨τ1, hs1⟩
        = c ⟨fun i => Fin.succ (τ1 i), Fin.strictMono_succ.comp hs1⟩ := by
      rw [hbp]
      exact hcT ⟨τ1, hs1⟩
    have hterm : ∀ k : Fin (f + 1 + 2),
        (F.map (homOfLE (inter_le U σ.1 k)).op).hom
          (t14_b F U bp h ⟨σ.1 ∘ k.succAbove, σ.2.comp (Fin.strictMono_succAbove k)⟩)
        = (F.map (homOfLE R_I).op).hom
          ((F.map (homOfLE (inter_le (fun j : Fin n => U j.succ) τ1 k)).op).hom
            (bp ⟨τ1 ∘ k.succAbove, hs1.comp (Fin.strictMono_succAbove k)⟩)) := by
      intro k
      have hk : (σ.1 ∘ k.succAbove) 0 ≠ 0 := t14_ne_hi σ.1 σ.2 h0 (k.succAbove 0)
      rw [t14_b_hi F U bp h ⟨σ.1 ∘ k.succAbove, σ.2.comp (Fin.strictMono_succAbove k)⟩ hk,
        t14_rr F, t14_rr F]
      try rfl
    have hsum : altD F U (f + 1) (t14_b F U bp h) σ
        = (F.map (homOfLE R_I).op).hom (altD F (fun j : Fin n => U j.succ) (f + 1) bp ⟨τ1, hs1⟩) := by
      unfold altD
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, hterm k]
    rw [hsum, H1]
    exact (t14_cong F U c (fun i => Fin.succ (τ1 i)) σ.1 (Fin.strictMono_succ.comp hs1) σ.2
      Eσ1.symm R_I le_rfl).trans (t14_refl F _ le_rfl)
end N14
theorem T02_extend : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n f : ℕ}
    (U : Fin (n + 1) → Opens X) (c : AltCochain F U (f + 1 + 1))
    (cT : AltCochain F (fun j : Fin n => U j.succ) (f + 1 + 1))
    (hcT : ∀ τ : {τ : Fin (f + 1 + 1 + 1) → Fin n // StrictMono τ}, cT τ = c ⟨fun i => Fin.succ (τ.1 i), Fin.strictMono_succ.comp τ.2⟩)
    (bp : AltCochain F (fun j : Fin n => U j.succ) (f + 1))
    (hbp : altD F (fun j : Fin n => U j.succ) (f + 1) bp = cT)
    (le1 : ∀ τ : Fin (f + 1 + 1) → Fin n, inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤
      inter U (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ j)) : Fin (f + 1 + 1 + 1) → Fin (n + 1)))
    (le2 : ∀ τ : Fin (f + 1 + 1) → Fin n, inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤
      inter (fun j : Fin n => U j.succ) τ)
    (sm : ∀ τ : {τ : Fin (f + 1 + 1) → Fin n // StrictMono τ},
      StrictMono (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ.1 j)) : Fin (f + 1 + 1 + 1) → Fin (n + 1)))
    (g : AltCochain F (fun i : Fin n => U 0 ⊓ U i.succ) (f + 1))
    (hg : ∀ τ : {τ : Fin (f + 1 + 1) → Fin n // StrictMono τ}, g τ =
      (F.map (homOfLE (le1 τ.1)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ.1 j)), sm τ⟩) -
        (F.map (homOfLE (le2 τ.1)).op).hom (bp τ))
    (h : AltCochain F (fun i : Fin n => U 0 ⊓ U i.succ) f)
    (hh : altD F (fun i : Fin n => U 0 ⊓ U i.succ) f h = g),
    ∃ b : AltCochain F U (f + 1), altD F U (f + 1) b = c
  := @N14.T02_extend
namespace N2
theorem T02_le_pt {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {p : ℕ}
    (σ : Fin (p + 1) → ι) (k : Fin (p + 1)) : inter U σ ≤ U (σ k) :=
  iInf_le (fun j => U (σ j)) k

theorem T02_le_of_pt {X : TopCat.{u}} {ι : Type v} (U : ι → Opens X) {p : ℕ}
    (σ : Fin (p + 1) → ι) (c : Opens X) (h : ∀ k, c ≤ U (σ k)) : c ≤ inter U σ :=
  le_iInf h

theorem T02_cons_sm {n m : ℕ} (τ : Fin (m + 1) → Fin n) (hτ : StrictMono τ) :
    StrictMono (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ j)) : Fin (m + 2) → Fin (n + 1)) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  induction i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
    exact Fin.succ_pos _
  | succ j =>
    have e : Fin.castSucc (Fin.succ j) = Fin.succ (Fin.castSucc j) := Fin.ext (by simp)
    rw [e, Fin.cons_succ, Fin.cons_succ]
    exact Fin.succ_lt_succ_iff.mpr (hτ Fin.castSucc_lt_succ)

theorem T02_le_cons {X : TopCat.{u}} {n m : ℕ} (U : Fin (n + 1) → Opens X) (τ : Fin (m + 1) → Fin n) :
    inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤
      inter U (Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ j)) : Fin (m + 2) → Fin (n + 1)) := by
  apply T02_le_of_pt
  intro k
  induction k using Fin.cases with
  | zero => exact (T02_le_pt (fun i : Fin n => U 0 ⊓ U i.succ) τ 0).trans inf_le_left
  | succ j => exact (T02_le_pt (fun i : Fin n => U 0 ⊓ U i.succ) τ j).trans inf_le_right

theorem T02_le_T {X : TopCat.{u}} {n m : ℕ} (U : Fin (n + 1) → Opens X) (τ : Fin (m + 1) → Fin n) :
    inter (fun i : Fin n => U 0 ⊓ U i.succ) τ ≤ inter (fun j : Fin n => U j.succ) τ := by
  apply T02_le_of_pt
  intro k
  exact (T02_le_pt (fun i : Fin n => U 0 ⊓ U i.succ) τ k).trans inf_le_right









































theorem step2_all_degrees {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (hyp1 : ∀ {n : ℕ} (V : Fin n → Opens X) (z : AltCochain F V 1), altD F V 1 z = 0 →
      ∃ y : AltCochain F V 0, altD F V 0 y = z) :
    ∀ {n : ℕ} (U : Fin n → Opens X) (p : ℕ) (c : AltCochain F U (p + 1)), altD F U (p + 1) c = 0 →
      ∃ b : AltCochain F U p, altD F U p b = c := by
  intro n
  induction n with
  | zero =>
    intro U p c _
    exact ⟨fun σ => (σ.1 0).elim0, funext fun σ => (σ.1 0).elim0⟩
  | succ n ih =>
    intro U p c hc
    rcases p with _ | f
    · exact hyp1 U c hc
    · set cT : AltCochain F (fun j : Fin n => U j.succ) (f + 1 + 1) :=
        fun τ => c ⟨fun i => Fin.succ (τ.1 i), Fin.strictMono_succ.comp τ.2⟩ with hcT_def
      have hcT : ∀ τ : {τ : Fin (f + 1 + 1 + 1) → Fin n // StrictMono τ},
          cT τ = c ⟨fun i => Fin.succ (τ.1 i), Fin.strictMono_succ.comp τ.2⟩ := fun τ => rfl
      have hcTc : altD F (fun j : Fin n => U j.succ) (f + 1 + 1) cT = 0 := by
        funext τ
        exact congrFun hc ⟨fun i => Fin.succ (τ.1 i), Fin.strictMono_succ.comp τ.2⟩
      obtain ⟨bp, hbp⟩ := ih (fun j : Fin n => U j.succ) (f + 1) cT hcTc
      obtain ⟨g, hg⟩ : ∃ g : AltCochain F (fun i : Fin n => U 0 ⊓ U i.succ) (f + 1),
          ∀ τ : {τ : Fin (f + 1 + 1) → Fin n // StrictMono τ}, g τ =
            (F.map (homOfLE (T02_le_cons U τ.1)).op).hom
                (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ.1 j)), T02_cons_sm τ.1 τ.2⟩) -
              (F.map (homOfLE (T02_le_T U τ.1)).op).hom (bp τ) :=
        ⟨fun τ => (F.map (homOfLE (T02_le_cons U τ.1)).op).hom
                (c ⟨Fin.cons (0 : Fin (n + 1)) (fun j => Fin.succ (τ.1 j)), T02_cons_sm τ.1 τ.2⟩) -
              (F.map (homOfLE (T02_le_T U τ.1)).op).hom (bp τ), fun τ => rfl⟩
      have hgc := T02_link_cocycle F U c hc cT hcT bp hbp (fun τ => T02_le_cons U τ) (fun τ => T02_le_T U τ)
        (fun τ => T02_cons_sm τ.1 τ.2) g hg
      obtain ⟨h, hh⟩ := ih (fun i : Fin n => U 0 ⊓ U i.succ) f g hgc
      exact T02_extend F U c cT hcT bp hbp (fun τ => T02_le_cons U τ) (fun τ => T02_le_T U τ)
        (fun τ => T02_cons_sm τ.1 τ.2) g hg h hh
end N2
theorem step2_all_degrees : ∀ {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X),
    (∀ {n : ℕ} (V : Fin n → Opens X) (z : AltCochain F V 1), altD F V 1 z = 0 → ∃ y : AltCochain F V 0, altD F V 0 y = z) →
    ∀ {n : ℕ} (U : Fin n → Opens X) (p : ℕ) (c : AltCochain F U (p + 1)), altD F U (p + 1) c = 0 → ∃ b : AltCochain F U p, altD F U p b = c
  := @N2.step2_all_degrees
namespace N3
theorem finite_subcover : ∀ (M : TopCat.{u}) [CompactSpace M] {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∃ (n : ℕ) (s : Fin n ↪o ι), ⨆ k, 𝔘 (s k) = ⊤ := by
  intro M _ ι _ 𝔘 h
  have hcov : (Set.univ : Set M) ⊆ ⋃ i, (𝔘 i : Set M) := by
    intro x _
    have hx : x ∈ (⨆ i, 𝔘 i) := by
      rw [h]
      trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (𝔘 i : Set M)) (fun i => (𝔘 i).isOpen) hcov
  refine ⟨t.card, t.orderEmbOfFin rfl, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  have hr : i ∈ Set.range (t.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨k, hk⟩ := hr
  refine Opens.mem_iSup.mpr ⟨k, ?_⟩
  rw [hk]
  exact hx
end N3
theorem finite_subcover : ∀ (M : TopCat.{u}) [CompactSpace M] {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) →
    ∃ (n : ℕ) (s : Fin n ↪o ι), ⨆ k, 𝔘 (s k) = ⊤
  := @N3.finite_subcover
namespace N4
theorem restrict_altD_zero : ∀ (M : TopCat.{u}) {ι : Type u} [LinearOrder ι] (F : TopCat.Presheaf AddCommGrpCat.{u} M) (U : ι → Opens M) {n : ℕ} (s : Fin n ↪o ι) (p : ℕ) (c : AltCochain F U (p + 1)), altD F U (p + 1) c = 0 → altD F (U ∘ s) (p + 1) (AltCochain.restrict F U s c) = 0 := by
  intro M ι _ F U n s p c hc
  have key : altD F (U ∘ s) (p + 1) (AltCochain.restrict F U s c) = AltCochain.restrict F U s (altD F U (p + 1) c) := rfl
  rw [key, hc]
  funext σ
  rfl
end N4
theorem restrict_altD_zero : ∀ (M : TopCat.{u}) {ι : Type u} [LinearOrder ι] (F : TopCat.Presheaf AddCommGrpCat.{u} M) (U : ι → Opens M) {n : ℕ} (s : Fin n ↪o ι) (p : ℕ) (c : AltCochain F U (p + 1)),
    altD F U (p + 1) c = 0 → altD F (U ∘ s) (p + 1) (AltCochain.restrict F U s c) = 0
  := @N4.restrict_altD_zero
namespace N0


















theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c := by
  intro M _ I hyp ι _ 𝔘 hcov p c hc
  obtain ⟨n, s, hs⟩ := finite_subcover M 𝔘 hcov
  obtain ⟨b, hb⟩ := step2_all_degrees I.1 (step1_H1 M I hyp) (𝔘 ∘ s) p (AltCochain.restrict I.1 𝔘 s c) (restrict_altD_zero M I.1 𝔘 s p c hc)
  exact ⟨n, s, hs, b, hb⟩
end N0
theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c
  := @N0.cech_acyclic_of_surjective_sections
#print axioms cech_acyclic_of_surjective_sections
