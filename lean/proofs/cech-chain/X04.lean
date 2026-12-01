import Mathlib

/-! Čech-chain target K4, team run X04 (platform v9.3, 4 Haiku workers, medium effort, hints v4, framing R: resolution only).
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

namespace N7
theorem cech_restrict_altD : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M) {n : ℕ} (s : Fin n ↪o ι) (p : ℕ) (c : AltCochain I.1 𝔘 p), AltCochain.restrict I.1 𝔘 s (altD I.1 𝔘 p c) = altD I.1 (𝔘 ∘ s) p (AltCochain.restrict I.1 𝔘 s c) := by
  intro M I ι _ 𝔘 n s p c
  funext σ
  rfl
end N7
theorem cech_restrict_altD : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M) {n : ℕ} (s : Fin n ↪o ι) (p : ℕ) (c : AltCochain I.1 𝔘 p),
    AltCochain.restrict I.1 𝔘 s (altD I.1 𝔘 p c) = altD I.1 (𝔘 ∘ s) p (AltCochain.restrict I.1 𝔘 s c)
  := @N7.cech_restrict_altD
namespace N8
theorem cech_finite_subcover : ∀ {M : TopCat.{u}} [CompactSpace M] {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M) (hcov : ⨆ i, 𝔘 i = ⊤), ∃ (n : ℕ) (s : Fin n ↪o ι), ⨆ k, 𝔘 (s k) = ⊤ := by
  intro M _ ι _ 𝔘 hcov
  have hU : (Set.univ : Set M) ⊆ ⋃ i, ((𝔘 i : Opens M) : Set M) := by
    intro x _
    have hx : x ∈ (⨆ i, 𝔘 i : Opens M) := by
      rw [hcov]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => ((𝔘 i : Opens M) : Set M)) (fun i => (𝔘 i).isOpen) hU
  refine ⟨t.card, t.orderEmbOfFin rfl, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  have hmem : i ∈ Set.range (t.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨k, hk⟩ := hmem
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, by rw [hk]; exact hxi⟩
end N8
theorem cech_finite_subcover : ∀ {M : TopCat.{u}} [CompactSpace M] {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M) (hcov : ⨆ i, 𝔘 i = ⊤),
    ∃ (n : ℕ) (s : Fin n ↪o ι), ⨆ k, 𝔘 (s k) = ⊤
  := @N8.cech_finite_subcover
namespace N9
theorem cech_Q_zero : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (V : Fin 0 → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 1)) (hc : altD I.1 V (p + 1) c = 0), ∃ b : AltCochain I.1 V p, altD I.1 V p b = c := by
  intro M I V p c hc
  refine ⟨0, ?_⟩
  funext σ
  exact (σ.1 0).elim0
end N9
theorem cech_Q_zero : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (V : Fin 0 → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 1)) (hc : altD I.1 V (p + 1) c = 0),
    ∃ b : AltCochain I.1 V p, altD I.1 V p b = c
  := @N9.cech_Q_zero
namespace N1
theorem cech_eps_comp_delta : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M), cechEps (⨆ k, V k) I V ≫ cechDelta (⨆ k, V k) I V = 0 := by
  intro M I n V
  have hcomp : ∀ (a b c : Opens M) (h : a ≤ b) (h' : b ≤ c) (s : I.1.obj (op c)),
      (I.1.map (homOfLE h).op).hom ((I.1.map (homOfLE h').op).hom s) = (I.1.map (homOfLE (h.trans h')).op).hom s := by
    intro a b c h h' s
    show (I.1.map (homOfLE h').op ≫ I.1.map (homOfLE h).op).hom s = _
    rw [← I.1.map_comp]
    rfl
  apply Sheaf.hom_ext
  ext U z
  refine Subtype.ext ?_
  funext τ
  show altD I.1 _ 0 (fun σ => (I.1.map (homOfLE (inter_inf_le_self V σ.1 _)).op).hom z) τ = 0
  simp only [altD, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  erw [hcomp, hcomp]
  simp
end N1
theorem cech_eps_comp_delta : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M),
    cechEps (⨆ k, V k) I V ≫ cechDelta (⨆ k, V k) I V = 0
  := @N1.cech_eps_comp_delta
namespace N2
theorem cech_eps_mono : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M), Mono (cechEps (⨆ k, V k) I V) := by
  intro M I n V
  apply sheaf_mono_of_injective
  intro U s t hst
  set U' := (⨆ k, V k).isOpenEmbedding.functor.obj U.unop with hU'
  have hle : U' ≤ ⨆ k, V k := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  have h1 : ∀ k : Fin n, inter (fun j => U' ⊓ V j) (fun _ : Fin 1 => k) = U' ⊓ V k :=
    fun k => by
      haveI : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun i => Fin.fin_one_eq_zero i⟩
      exact iInf_unique _
  have hcover : U' ≤ ⨆ k, inter (fun j => U' ⊓ V j) (fun _ : Fin 1 => k) := by
    rw [iSup_congr h1]
    exact (le_inf le_rfl hle).trans (inf_iSup_eq _ _).le
  apply TopCat.Sheaf.eq_of_locally_eq' I (fun k : Fin n => inter (fun j => U' ⊓ V j) (fun _ : Fin 1 => k)) U'
    (fun k => homOfLE (inter_inf_le_self V (fun _ : Fin 1 => k) U')) hcover s t
  intro k
  exact congrArg (fun φ : AltCochain I.1 (fun j => U' ⊓ V j) 0 => φ ⟨fun _ : Fin 1 => k, fun a b hab => absurd hab (by omega)⟩) hst
end N2
theorem cech_eps_mono : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M),
    Mono (cechEps (⨆ k, V k) I V)
  := @N2.cech_eps_mono
namespace N3
theorem ch_sm1 {α : Type v} [LinearOrder α] (f : Fin (0 + 1) → α) : StrictMono f := by
  intro a b hab
  have h1 : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
  subst h1
  exact (lt_irrefl _ hab).elim

theorem ch_transport {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type v} [LinearOrder ι]
    (U : ι → Opens X) {p : ℕ} (g h : Fin (p + 1) → ι) (hg : StrictMono g) (hh : StrictMono h) (e : g = h)
    (A : Opens X) (hA : A ≤ inter U g) (hB : A ≤ inter U h) (c : AltCochain F U p) :
    (F.map (homOfLE hA).op).hom (c ⟨g, hg⟩) = (F.map (homOfLE hB).op).hom (c ⟨h, hh⟩) := by
  subst e
  rfl

theorem ch_id {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A : Opens X} (h : A ≤ A)
    (z : F.obj (op A)) : (F.map (homOfLE h).op).hom z = z := by
  show (F.map (𝟙 (op A))).hom z = z
  rw [F.map_id]
  rfl

theorem ch_rel {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type v} [LinearOrder ι]
    (U : ι → Opens X) (y : AltCochain F U 0) (hy : altD F U 0 y = 0) (τ : Fin 2 → ι) (hτ : StrictMono τ) :
    (F.map (homOfLE (inter_le U τ 0)).op).hom (y ⟨τ ∘ Fin.succAbove 0, hτ.comp (Fin.strictMono_succAbove 0)⟩) =
      (F.map (homOfLE (inter_le U τ 1)).op).hom (y ⟨τ ∘ Fin.succAbove 1, hτ.comp (Fin.strictMono_succAbove 1)⟩) := by
  have h := congrArg (fun c => c ⟨τ, hτ⟩) hy
  simp only [altD, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, zero_add, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_one, one_smul, neg_one_smul, Pi.zero_apply] at h
  exact add_neg_eq_zero.mp h

theorem ch_image_le {M : TopCat.{u}} (W : Opens M) (U : Opens ((Opens.toTopCat M).obj W)) :
    W.isOpenEmbedding.functor.obj U ≤ W := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2

theorem ch_aug_inj {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (U : Opens M) (hU : U ≤ ⨆ k, V k) :
    Function.Injective ((cechAug I.1 V).app (op U)).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let Uk : Fin n → Opens M := fun k => inter (fun j => U ⊓ V j) (fun _ : Fin 1 => k)
  have hUk : ∀ k, Uk k ≤ U := fun k => inter_inf_le_self V (fun _ : Fin 1 => k) U
  have hcov : U ≤ ⨆ k, Uk k := by
    calc U = U ⊓ ⨆ k, V k := (inf_eq_left.mpr hU).symm
      _ = ⨆ k, U ⊓ V k := inf_iSup_eq _ _
      _ ≤ ⨆ k, Uk k := iSup_mono fun k => le_iInf fun _ => le_rfl
  have hk : ∀ k, (I.1.map (homOfLE (hUk k)).op).hom x = 0 := fun k =>
    congrFun hx ⟨fun _ => k, ch_sm1 _⟩
  refine TopCat.Sheaf.eq_of_locally_eq' I Uk U (fun k => homOfLE (hUk k)) hcov x 0 (fun k => ?_)
  rw [map_zero]
  exact hk k

theorem ch_glue {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (U : Opens M) (hU : U ≤ ⨆ k, V k) (y : AltCochain I.1 (fun k => U ⊓ V k) 0)
    (hy : altD I.1 (fun k => U ⊓ V k) 0 y = 0) :
    ∃ x : I.1.obj (op U), ∀ σ : {σ : Fin (0 + 1) → Fin n // StrictMono σ},
      (I.1.map (homOfLE (inter_inf_le_self V σ.1 U)).op).hom x = y σ := by
  let Uk : Fin n → Opens M := fun k => inter (fun j => U ⊓ V j) (fun _ : Fin 1 => k)
  have hUk : ∀ k, Uk k ≤ U := fun k => inter_inf_le_self V (fun _ : Fin 1 => k) U
  have hcov : U ≤ ⨆ k, Uk k := by
    calc U = U ⊓ ⨆ k, V k := (inf_eq_left.mpr hU).symm
      _ = ⨆ k, U ⊓ V k := inf_iSup_eq _ _
      _ ≤ ⨆ k, Uk k := iSup_mono fun k => le_iInf fun _ => le_rfl
  let ys : ∀ k, I.1.obj (op (Uk k)) := fun k => y ⟨fun _ => k, ch_sm1 _⟩
  have hAP : ∀ i j : Fin n, Uk i ⊓ Uk j = inter (fun t => U ⊓ V t) ![i, j] := by
    intro i j
    apply le_antisymm
    · refine le_iInf fun t => ?_
      fin_cases t
      · exact inf_le_left.trans (iInf_le (fun _ : Fin 1 => U ⊓ V i) 0)
      · exact inf_le_right.trans (iInf_le (fun _ : Fin 1 => U ⊓ V j) 0)
    · exact le_inf (le_iInf fun _ => iInf_le (fun t => U ⊓ V (![i, j] t)) 0)
        (le_iInf fun _ => iInf_le (fun t => U ⊓ V (![i, j] t)) 1)
  have hpair : ∀ i j : Fin n, i < j → ∀ (A : Opens M) (hAi : A ≤ Uk i) (hAj : A ≤ Uk j),
      A = inter (fun t => U ⊓ V t) ![i, j] →
      (I.1.map (homOfLE hAi).op).hom (ys i) = (I.1.map (homOfLE hAj).op).hom (ys j) := by
    intro i j hij A hAi hAj hA
    subst hA
    have hs : StrictMono (![i, j] : Fin 2 → Fin n) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have R := ch_rel I.1 (fun t => U ⊓ V t) y hy ![i, j] hs
    have e0 : (![i, j] : Fin 2 → Fin n) ∘ Fin.succAbove 0 = fun _ : Fin 1 => j := by
      funext x; fin_cases x; rfl
    have e1 : (![i, j] : Fin 2 → Fin n) ∘ Fin.succAbove 1 = fun _ : Fin 1 => i := by
      funext x; fin_cases x; rfl
    have hPj : inter (fun t => U ⊓ V t) ![i, j] ≤ inter (fun t => U ⊓ V t) (fun _ : Fin 1 => j) :=
      le_iInf fun _ => iInf_le (fun t => U ⊓ V (![i, j] t)) 1
    have hPi : inter (fun t => U ⊓ V t) ![i, j] ≤ inter (fun t => U ⊓ V t) (fun _ : Fin 1 => i) :=
      le_iInf fun _ => iInf_le (fun t => U ⊓ V (![i, j] t)) 0
    have Ti := ch_transport I.1 (fun t => U ⊓ V t) _ _ (hs.comp (Fin.strictMono_succAbove 1)) (ch_sm1 _) e1
      (inter (fun t => U ⊓ V t) ![i, j]) (inter_le _ _ 1) hPi y
    have Tj := ch_transport I.1 (fun t => U ⊓ V t) _ _ (hs.comp (Fin.strictMono_succAbove 0)) (ch_sm1 _) e0
      (inter (fun t => U ⊓ V t) ![i, j]) (inter_le _ _ 0) hPj y
    exact Ti.symm.trans (R.symm.trans Tj)
  have hcompat : TopCat.Presheaf.IsCompatible I.1 Uk ys := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact hpair i j h _ _ _ (hAP i j)
    · rfl
    · exact (hpair j i h (Uk i ⊓ Uk j) inf_le_right inf_le_left ((inf_comm _ _).trans (hAP j i))).symm
  obtain ⟨x, hx, -⟩ := TopCat.Sheaf.existsUnique_gluing' I Uk U (fun k => homOfLE (hUk k)) hcov ys hcompat
  have hx' : ∀ k, (I.1.map (homOfLE (hUk k)).op).hom x = ys k := hx
  refine ⟨x, fun σ => ?_⟩
  have hsub : inter (fun t => U ⊓ V t) σ.1 ≤ Uk (σ.1 0) :=
    le_iInf fun _ => iInf_le (fun t : Fin 1 => U ⊓ V (σ.1 t)) 0
  have hcomp : I.1.map (homOfLE (inter_inf_le_self V σ.1 U)).op =
      I.1.map (homOfLE (hUk (σ.1 0))).op ≫ I.1.map (homOfLE hsub).op :=
    I.1.map_comp (homOfLE (hUk (σ.1 0))).op (homOfLE hsub).op
  have e : σ.1 = fun _ : Fin 1 => σ.1 0 := funext fun t => by rw [Fin.fin_one_eq_zero t]
  have T := ch_transport I.1 (fun t => U ⊓ V t) σ.1 (fun _ : Fin 1 => σ.1 0) σ.2 (ch_sm1 _) e
    (inter (fun t => U ⊓ V t) σ.1) le_rfl hsub y
  rw [ch_id] at T
  rw [hcomp]
  change (I.1.map (homOfLE hsub).op).hom ((I.1.map (homOfLE (hUk (σ.1 0))).op).hom x) = y σ
  rw [hx' (σ.1 0)]
  exact T.symm

theorem cech_exact_mid : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (w : cechEps (⨆ k, V k) I V ≫ cechDelta (⨆ k, V k) I V = 0), (ShortComplex.mk (cechEps (⨆ k, V k) I V) (cechDelta (⨆ k, V k) I V) w).Exact := by
  intro M I n V w
  refine sheaf_exact_of_sections _ _ w ?_ ?_
  · intro A
    exact ch_aug_inj I V _ (ch_image_le _ A.unop)
  · intro A y hy
    have hy' : altD I.1 (fun k => (⨆ k, V k).isOpenEmbedding.functor.obj A.unop ⊓ V k) 0 y = 0 :=
      congrArg Subtype.val hy
    obtain ⟨x, hx⟩ := ch_glue I V _ (ch_image_le _ A.unop) y hy'
    exact ⟨x, funext hx⟩
end N3
theorem cech_exact_mid : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (w : cechEps (⨆ k, V k) I V ≫ cechDelta (⨆ k, V k) I V = 0),
    (ShortComplex.mk (cechEps (⨆ k, V k) I V) (cechDelta (⨆ k, V k) I V) w).Exact
  := @N3.cech_exact_mid
namespace N11
theorem cq_pair_sm {n : ℕ} {p q : Fin n} (h : p < q) : StrictMono ![p, q] := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all

theorem cq_triple_sm {n : ℕ} {i j k : Fin n} (h1 : i < j) (h2 : j < k) : StrictMono ![i, j, k] := by
  have h3 := h1.trans h2
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all

theorem cq_le_inter {M : TopCat.{u}} {n m : ℕ} (U : Opens M) (V : Fin n → Opens M) (f : Fin (m + 1) → Fin n)
    (Q : Opens M) (hQU : Q ≤ U) (hQV : ∀ t, Q ≤ V (f t)) : Q ≤ inter (fun k => U ⊓ V k) f :=
  le_iInf fun t => le_inf hQU (hQV t)

theorem cq_le_pair_of {M : TopCat.{u}} {n : ℕ} (U : Opens M) (V : Fin n → Opens M) {p q : Fin n}
    (Q : Opens M) (hQU : Q ≤ U) (hp : Q ≤ V p) (hq : Q ≤ V q) : Q ≤ inter (fun k => U ⊓ V k) ![p, q] :=
  cq_le_inter U V ![p, q] Q hQU (fun t => by fin_cases t; exacts [hp, hq])

theorem cq_congr {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n p : ℕ} (W : Fin n → Opens M)
    (c : AltCochain F W p) {f g : Fin (p + 1) → Fin n} (hf : StrictMono f) (hg : StrictMono g) (hfg : f = g)
    (Q : Opens M) (hQf : Q ≤ inter W f) (hQg : Q ≤ inter W g) :
    (F.map (homOfLE hQf).op).hom (c ⟨f, hf⟩) = (F.map (homOfLE hQg).op).hom (c ⟨g, hg⟩) := by
  subst hfg; rfl

theorem cq_comp {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A B C : Opens M}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = (F.map (homOfLE (h1.trans h2)).op).hom x := by
  show (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x = _
  rw [← F.map_comp]; rfl

theorem cq_res_self {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {A : Opens M} (h : A ≤ A)
    (x : F.obj (op A)) : (F.map (homOfLE h).op).hom x = x := by
  have e : homOfLE h = 𝟙 A := rfl
  rw [e]
  show (F.map (𝟙 (op A))).hom x = x
  rw [F.map_id]; rfl

theorem cq_sub_of_three {A : Type*} [AddCommGroup A] {X Y Z : A} (h : Z - X + Y = 0) : X - Y = Z := by
  have h2 : X - Y - Z = -(Z - X + Y) := by abel
  rw [h, neg_zero] at h2
  exact sub_eq_zero.mp h2

theorem cq_add_of_three {A : Type*} [AddCommGroup A] {X Y Z : A} (h : X - Y + Z = 0) : X + Z = Y := by
  have h2 : X + Z - Y = X - Y + Z := by abel
  rw [h] at h2
  exact sub_eq_zero.mp h2

theorem cq_neg_of_three {A : Type*} [AddCommGroup A] {X Y Z : A} (h : X - Y + Z = 0) : -X + Y = Z := by
  have h2 : -X + Y - Z = -(X - Y + Z) := by abel
  rw [h, neg_zero] at h2
  exact sub_eq_zero.mp h2

theorem cq_altD_one {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (W : Fin n → Opens M)
    (z : AltCochain F W 1) (σ : {σ : Fin 3 → Fin n // StrictMono σ}) :
    altD F W 1 z σ = (F.map (homOfLE (inter_le W σ.1 0)).op).hom (z ⟨σ.1 ∘ Fin.succAbove 0, σ.2.comp (Fin.strictMono_succAbove 0)⟩)
      - (F.map (homOfLE (inter_le W σ.1 1)).op).hom (z ⟨σ.1 ∘ Fin.succAbove 1, σ.2.comp (Fin.strictMono_succAbove 1)⟩)
      + (F.map (homOfLE (inter_le W σ.1 2)).op).hom (z ⟨σ.1 ∘ Fin.succAbove 2, σ.2.comp (Fin.strictMono_succAbove 2)⟩) := by
  simp [altD, Fin.sum_univ_succ, sub_eq_add_neg, add_assoc]

theorem cq_altD_zero {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (W : Fin n → Opens M)
    (y : AltCochain F W 0) (σ : {σ : Fin 2 → Fin n // StrictMono σ}) :
    altD F W 0 y σ = (F.map (homOfLE (inter_le W σ.1 0)).op).hom (y ⟨σ.1 ∘ Fin.succAbove 0, σ.2.comp (Fin.strictMono_succAbove 0)⟩)
      - (F.map (homOfLE (inter_le W σ.1 1)).op).hom (y ⟨σ.1 ∘ Fin.succAbove 1, σ.2.comp (Fin.strictMono_succAbove 1)⟩) := by
  simp [altD, Fin.sum_univ_succ, sub_eq_add_neg]

theorem cq_triple_id {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (U : Opens M) (z : AltCochain F (fun k => U ⊓ V k) 1) (hz : altD F (fun k => U ⊓ V k) 1 z = 0)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) (Q : Opens M)
    (h1 : Q ≤ inter (fun k => U ⊓ V k) ![j, k]) (h2 : Q ≤ inter (fun k => U ⊓ V k) ![i, k])
    (h3 : Q ≤ inter (fun k => U ⊓ V k) ![i, j]) :
    (F.map (homOfLE h1).op).hom (z ⟨![j, k], cq_pair_sm hjk⟩)
      - (F.map (homOfLE h2).op).hom (z ⟨![i, k], cq_pair_sm (hij.trans hjk)⟩)
      + (F.map (homOfLE h3).op).hom (z ⟨![i, j], cq_pair_sm hij⟩) = 0 := by
  have hQU : Q ≤ U := h3.trans ((iInf_le _ 0).trans inf_le_left)
  have hQi : Q ≤ V i := (h3.trans (iInf_le _ 0)).trans inf_le_right
  have hQj : Q ≤ V j := (h3.trans (iInf_le _ 1)).trans inf_le_right
  have hQk : Q ≤ V k := (h2.trans (iInf_le _ 1)).trans inf_le_right
  have hQt : Q ≤ inter (fun k => U ⊓ V k) ![i, j, k] :=
    cq_le_inter U V ![i, j, k] Q hQU (fun t => by fin_cases t <;> assumption)
  have key : (F.map (homOfLE hQt).op).hom (altD F (fun k => U ⊓ V k) 1 z ⟨![i, j, k], cq_triple_sm hij hjk⟩) = 0 := by
    rw [hz]; exact map_zero _
  rw [cq_altD_one, map_add, map_sub] at key
  have f0 : ![i, j, k] ∘ Fin.succAbove 0 = ![j, k] := by funext t; fin_cases t <;> rfl
  have f1 : ![i, j, k] ∘ Fin.succAbove 1 = ![i, k] := by funext t; fin_cases t <;> rfl
  have f2 : ![i, j, k] ∘ Fin.succAbove 2 = ![i, j] := by funext t; fin_cases t <;> rfl
  have e0 : (F.map (homOfLE hQt).op).hom ((F.map (homOfLE (inter_le (fun k => U ⊓ V k) ![i, j, k] 0)).op).hom
      (z ⟨![i, j, k] ∘ Fin.succAbove 0, (cq_triple_sm hij hjk).comp (Fin.strictMono_succAbove 0)⟩))
      = (F.map (homOfLE h1).op).hom (z ⟨![j, k], cq_pair_sm hjk⟩) := by
    rw [cq_comp]; exact cq_congr F _ z _ _ f0 Q _ _
  have e1 : (F.map (homOfLE hQt).op).hom ((F.map (homOfLE (inter_le (fun k => U ⊓ V k) ![i, j, k] 1)).op).hom
      (z ⟨![i, j, k] ∘ Fin.succAbove 1, (cq_triple_sm hij hjk).comp (Fin.strictMono_succAbove 1)⟩))
      = (F.map (homOfLE h2).op).hom (z ⟨![i, k], cq_pair_sm (hij.trans hjk)⟩) := by
    rw [cq_comp]; exact cq_congr F _ z _ _ f1 Q _ _
  have e2 : (F.map (homOfLE hQt).op).hom ((F.map (homOfLE (inter_le (fun k => U ⊓ V k) ![i, j, k] 2)).op).hom
      (z ⟨![i, j, k] ∘ Fin.succAbove 2, (cq_triple_sm hij hjk).comp (Fin.strictMono_succAbove 2)⟩))
      = (F.map (homOfLE h3).op).hom (z ⟨![i, j], cq_pair_sm hij⟩) := by
    rw [cq_comp]; exact cq_congr F _ z _ _ f2 Q _ _
  rw [e0, e1, e2] at key
  exact key


def cqZr {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (U : Opens M)
    (a : Fin n) (hUa : U ≤ V a) (z : AltCochain F (fun k => U ⊓ V k) 1) (q : Fin n) : F.obj (op (U ⊓ V q)) :=
  if h : a < q then
    (F.map (homOfLE (cq_le_pair_of U V (U ⊓ V q) inf_le_left (inf_le_left.trans hUa) inf_le_right)).op).hom
      (z ⟨![a, q], cq_pair_sm h⟩)
  else if h' : q < a then
    -(F.map (homOfLE (cq_le_pair_of U V (U ⊓ V q) inf_le_left inf_le_right (inf_le_left.trans hUa))).op).hom
      (z ⟨![q, a], cq_pair_sm h'⟩)
  else 0

theorem cqZr_pos {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (U : Opens M) (a : Fin n) (hUa : U ≤ V a) (z : AltCochain F (fun k => U ⊓ V k) 1) {q : Fin n} (h : a < q) :
    cqZr F V U a hUa z q = (F.map (homOfLE (cq_le_pair_of U V (U ⊓ V q) inf_le_left (inf_le_left.trans hUa) inf_le_right)).op).hom
      (z ⟨![a, q], cq_pair_sm h⟩) := by
  unfold cqZr; exact dif_pos h

theorem cqZr_neg {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (U : Opens M) (a : Fin n) (hUa : U ≤ V a) (z : AltCochain F (fun k => U ⊓ V k) 1) {q : Fin n}
    (h1 : ¬ a < q) (h2 : q < a) :
    cqZr F V U a hUa z q = -(F.map (homOfLE (cq_le_pair_of U V (U ⊓ V q) inf_le_left inf_le_right (inf_le_left.trans hUa))).op).hom
      (z ⟨![q, a], cq_pair_sm h2⟩) := by
  unfold cqZr; rw [dif_neg h1, dif_pos h2]

theorem cqZr_self {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (U : Opens M) (a : Fin n) (hUa : U ≤ V a) (z : AltCochain F (fun k => U ⊓ V k) 1) :
    cqZr F V U a hUa z a = 0 := by
  unfold cqZr; rw [dif_neg (lt_irrefl a), dif_neg (lt_irrefl a)]

theorem cq_pair_identity {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (U : Opens M) (a : Fin n) (hUa : U ≤ V a) (z : AltCochain F (fun k => U ⊓ V k) 1)
    (hz : altD F (fun k => U ⊓ V k) 1 z = 0) {β γ : Fin n} (hβγ : β < γ) :
    (F.map (homOfLE (show inter (fun k => U ⊓ V k) ![β, γ] ≤ U ⊓ V γ from iInf_le _ 1)).op).hom (cqZr F V U a hUa z γ)
      - (F.map (homOfLE (show inter (fun k => U ⊓ V k) ![β, γ] ≤ U ⊓ V β from iInf_le _ 0)).op).hom (cqZr F V U a hUa z β)
      = z ⟨![β, γ], cq_pair_sm hβγ⟩ := by
  have hIU : inter (fun k => U ⊓ V k) ![β, γ] ≤ U := (iInf_le _ 0).trans inf_le_left
  have hIa : inter (fun k => U ⊓ V k) ![β, γ] ≤ V a := hIU.trans hUa
  have hIβ : inter (fun k => U ⊓ V k) ![β, γ] ≤ V β := (iInf_le _ 0).trans inf_le_right
  have hIγ : inter (fun k => U ⊓ V k) ![β, γ] ≤ V γ := (iInf_le _ 1).trans inf_le_right
  have hI_aγ := cq_le_pair_of U V (inter (fun k => U ⊓ V k) ![β, γ]) hIU hIa hIγ
  have hI_aβ := cq_le_pair_of U V (inter (fun k => U ⊓ V k) ![β, γ]) hIU hIa hIβ
  have hI_βa := cq_le_pair_of U V (inter (fun k => U ⊓ V k) ![β, γ]) hIU hIβ hIa
  have hI_γa := cq_le_pair_of U V (inter (fun k => U ⊓ V k) ![β, γ]) hIU hIγ hIa
  rcases lt_trichotomy a β with hab | hab | hab
  · have haγ : a < γ := hab.trans hβγ
    rw [cqZr_pos F V U a hUa z hab, cqZr_pos F V U a hUa z haγ, cq_comp, cq_comp]
    have h := cq_triple_id F V U z hz hab hβγ _ le_rfl hI_aγ hI_aβ
    rw [cq_res_self] at h
    exact cq_sub_of_three h
  · subst hab
    rw [cqZr_self, map_zero, sub_zero, cqZr_pos F V U a hUa z hβγ, cq_comp, cq_res_self]
  · rcases lt_trichotomy a γ with hag | hag | hag
    · rw [cqZr_pos F V U a hUa z hag, cqZr_neg F V U a hUa z (not_lt.mpr hab.le) hab, map_neg,
        sub_neg_eq_add, cq_comp, cq_comp]
      have h := cq_triple_id F V U z hz hab hag _ hI_aγ le_rfl hI_βa
      rw [cq_res_self] at h
      exact cq_add_of_three h
    · subst hag
      rw [cqZr_self, map_zero, zero_sub, cqZr_neg F V U a hUa z (not_lt.mpr hab.le) hab, map_neg, neg_neg,
        cq_comp, cq_res_self]
    · rw [cqZr_neg F V U a hUa z (not_lt.mpr hag.le) hag, cqZr_neg F V U a hUa z (not_lt.mpr hab.le) hab,
        map_neg, map_neg, sub_neg_eq_add, cq_comp, cq_comp]
      have h := cq_triple_id F V U z hz hβγ hag _ hI_γa hI_βa le_rfl
      rw [cq_res_self] at h
      exact cq_neg_of_three h

theorem cq_inter0 {M : TopCat.{u}} {n m : ℕ} (U : Opens M) (V : Fin n → Opens M) (f : Fin (m + 1) → Fin n) :
    inter (fun k => U ⊓ V k) f ≤ U ⊓ V (f 0) := iInf_le _ 0

theorem cech_cocycle_extend : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (U : Opens M) (a : Fin n), U ≤ V a → ∀ (z : AltCochain I.1 (fun k => U ⊓ V k) 1), altD I.1 (fun k => U ⊓ V k) 1 z = 0 → ∃ y : AltCochain I.1 (fun k => U ⊓ V k) 0, altD I.1 (fun k => U ⊓ V k) 0 y = z := by
  intro M I n V U a hUa z hz
  refine ⟨fun σ => (I.1.map (homOfLE (cq_inter0 U V σ.1)).op).hom (cqZr I.1 V U a hUa z (σ.1 0)), ?_⟩
  funext σ
  obtain ⟨f, hf⟩ := σ
  obtain ⟨β, γ, rfl⟩ : ∃ β γ, f = ![β, γ] := ⟨f 0, f 1, by funext t; fin_cases t <;> rfl⟩
  have hβγ : β < γ := hf (show (0 : Fin 2) < 1 by decide)
  refine (cq_altD_zero I.1 (fun k => U ⊓ V k) _ ⟨![β, γ], hf⟩).trans ?_
  dsimp only
  rw [cq_comp, cq_comp]
  exact cq_pair_identity I.1 V U a hUa z hz hβγ
end N11
theorem cech_cocycle_extend : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (U : Opens M) (a : Fin n),
    U ≤ V a → ∀ (z : AltCochain I.1 (fun k => U ⊓ V k) 1), altD I.1 (fun k => U ⊓ V k) 1 z = 0 →
    ∃ y : AltCochain I.1 (fun k => U ⊓ V k) 0, altD I.1 (fun k => U ⊓ V k) 0 y = z
  := @N11.cech_cocycle_extend
namespace N12


theorem cech_local_surj : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (U : Opens ((Opens.toTopCat M).obj (⨆ k, V k))) (z : (restr (⨆ k, V k) (cechZ1Sheaf I V)).1.obj (op U)) (x : (Opens.toTopCat M).obj (⨆ k, V k)), x ∈ U → ∃ (Vo : Opens ((Opens.toTopCat M).obj (⨆ k, V k))) (hVU : Vo ≤ U), x ∈ Vo ∧ ∃ y : (restr (⨆ k, V k) (cechCSheaf I V 0)).1.obj (op Vo), (cechDelta (⨆ k, V k) I V).hom.app (op Vo) y = (restr (⨆ k, V k) (cechZ1Sheaf I V)).1.map (homOfLE hVU).op z := by
  intro M I n V U z x hxU
  obtain ⟨a, ha⟩ := (TopologicalSpace.Opens.mem_iSup).1 x.2
  let W : Opens M := ⨆ k, V k
  let f : C(↥W, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let Vo : Opens ↥W := U ⊓ Opens.comap f (V a)
  have hVU : Vo ≤ U := inf_le_left
  have hxVo : x ∈ Vo := ⟨hxU, ha⟩
  let E := W.isOpenEmbedding.functor
  have hU'U : E.obj Vo ≤ E.obj U := leOfHom (E.map (homOfLE hVU))
  have hU'a : E.obj Vo ≤ V a := by
    rintro m ⟨w, hw, rfl⟩
    exact hw.2
  have hz0 : altD I.1 (fun k => E.obj U ⊓ V k) 1 z.1 = 0 := AddMonoidHom.mem_ker.mp z.2
  have hz : altD I.1 (fun k => E.obj Vo ⊓ V k) 1 (cochainRes I.1 V 1 hU'U z.1) = 0 := by
    rw [altD_cochainRes, hz0, map_zero]
  obtain ⟨y, hy⟩ := cech_cocycle_extend I V (E.obj Vo) a hU'a (cochainRes I.1 V 1 hU'U z.1) hz
  refine ⟨Vo, hVU, hxVo, y, ?_⟩
  apply Subtype.ext
  exact hy
end N12
theorem cech_local_surj : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (U : Opens ((Opens.toTopCat M).obj (⨆ k, V k)))
    (z : (restr (⨆ k, V k) (cechZ1Sheaf I V)).1.obj (op U))
    (x : (Opens.toTopCat M).obj (⨆ k, V k)), x ∈ U →
    ∃ (Vo : Opens ((Opens.toTopCat M).obj (⨆ k, V k))) (hVU : Vo ≤ U), x ∈ Vo ∧
      ∃ y : (restr (⨆ k, V k) (cechCSheaf I V 0)).1.obj (op Vo),
        (cechDelta (⨆ k, V k) I V).hom.app (op Vo) y = (restr (⨆ k, V k) (cechZ1Sheaf I V)).1.map (homOfLE hVU).op z
  := @N12.cech_local_surj
namespace N4














theorem cech_delta_epi : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M), Epi (cechDelta (⨆ k, V k) I V) := by
  intro M I n V
  exact sheaf_epi_of_locally_surjective _ (cech_local_surj I V)
end N4
theorem cech_delta_epi : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M),
    Epi (cechDelta (⨆ k, V k) I V)
  := @N4.cech_delta_epi
namespace N5
theorem cech_delta_surj : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M)
    (hyp : ∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤)))
    {n : ℕ} (V : Fin n → Opens M),
    Function.Surjective ((cechDelta (⨆ k, V k) I V).hom.app (op ⊤)) := by
  intro M I hyp n V
  exact hyp (⨆ k, V k) _ _ (cechEps (⨆ k, V k) I V) (cechDelta (⨆ k, V k) I V) (cech_eps_comp_delta I V)
    (ShortComplex.ShortExact.mk' (cech_exact_mid I V (cech_eps_comp_delta I V)) (cech_eps_mono I V) (cech_delta_epi I V))
end N5
theorem cech_delta_surj : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (hyp : ∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) {n : ℕ} (V : Fin n → Opens M),
    Function.Surjective ((cechDelta (⨆ k, V k) I V).hom.app (op ⊤))
  := @N5.cech_delta_surj
namespace N6
theorem cech_H1 : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M)
    (hyp : ∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤)))
    {n : ℕ} (V : Fin n → Opens M) (c : AltCochain I.1 V 1) (hc : altD I.1 V 1 c = 0),
    ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c := by
  intro M I hyp n V c hc
  have hsurj := cech_delta_surj I hyp V
  let tr : ∀ (F G : Fin n → Opens M), F = G → ∀ (p : ℕ), AltCochain I.1 G p → AltCochain I.1 F p :=
    fun F G h p x => h ▸ x
  have tr_altD : ∀ (F G : Fin n → Opens M) (h : F = G) (p : ℕ) (x : AltCochain I.1 G p),
      altD I.1 F p (tr F G h p x) = tr F G h (p + 1) (altD I.1 G p x) := by
    intro F G h p x
    subst h
    rfl
  have tr_zero : ∀ (F G : Fin n → Opens M) (h : F = G) (p : ℕ), tr F G h p 0 = 0 := by
    intro F G h p
    subst h
    rfl
  have tr_tr : ∀ (F G : Fin n → Opens M) (h : F = G) (p : ℕ) (x : AltCochain I.1 F p),
      tr F G h p (tr G F h.symm p x) = x := by
    intro F G h p x
    subst h
    rfl
  have hX : ∀ k, V k ≤ (⨆ k, V k).isOpenEmbedding.functor.obj ⊤ := by
    intro k x hx
    exact ⟨⟨x, le_iSup V k hx⟩, trivial, rfl⟩
  have hfam : (fun k => (⨆ k, V k).isOpenEmbedding.functor.obj ⊤ ⊓ V k) = V :=
    funext fun k => inf_eq_right.mpr (hX k)
  have hz0 : altD I.1 (fun k => (⨆ k, V k).isOpenEmbedding.functor.obj ⊤ ⊓ V k) 1 (tr _ V hfam 1 c) = 0 :=
    (tr_altD _ _ hfam 1 c).trans ((congrArg (tr _ _ hfam (1 + 1)) hc).trans (tr_zero _ _ hfam _))
  let z : (altDHom I.1 (fun k => (⨆ k, V k).isOpenEmbedding.functor.obj ⊤ ⊓ V k) 1).ker :=
    ⟨tr _ V hfam 1 c, AddMonoidHom.mem_ker.mpr hz0⟩
  obtain ⟨y, hy⟩ := hsurj z
  have hy' : altD I.1 (fun k => (⨆ k, V k).isOpenEmbedding.functor.obj ⊤ ⊓ V k) 0 y = tr _ V hfam 1 c :=
    congrArg Subtype.val hy
  exact ⟨tr V _ hfam.symm 0 y, (tr_altD _ _ hfam.symm 0 y).trans
    ((congrArg (tr _ _ hfam.symm (0 + 1)) hy').trans (tr_tr _ _ hfam.symm 1 c))⟩
end N6
theorem cech_H1 : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (hyp : ∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) {n : ℕ} (V : Fin n → Opens M) (c : AltCochain I.1 V 1) (hc : altD I.1 V 1 c = 0),
    ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c
  := @N6.cech_H1
namespace N13
theorem cq_inter_link_le {X : TopCat.{u}} {n : ℕ} (V : Fin (n+1) → Opens X) {q : ℕ} (σ : Fin (q+1) → Fin n) :
    inter (fun i : Fin n => V 0 ⊓ V i.succ) σ ≤ inter V (Fin.cons (0 : Fin (n+1)) (fun i => (σ i).succ) : Fin (q+1+1) → Fin (n+1)) := by
  refine le_iInf fun j => ?_
  induction j using Fin.cases with
  | zero => exact (iInf_le _ 0).trans inf_le_left
  | succ i => exact (iInf_le _ i).trans inf_le_right

theorem cq_inter_link_le_tail {X : TopCat.{u}} {n : ℕ} (V : Fin (n+1) → Opens X) {q : ℕ} (σ : Fin (q+1) → Fin n) :
    inter (fun i : Fin n => V 0 ⊓ V i.succ) σ ≤ inter (V ∘ Fin.succOrderEmb n) σ :=
  le_iInf fun i => (iInf_le _ i).trans inf_le_right

theorem cq_strictMono_cons {n q : ℕ} (σ : Fin (q+1) → Fin n) (hσ : StrictMono σ) :
    StrictMono (Fin.cons (0 : Fin (n+1)) (fun i => (σ i).succ) : Fin (q+1+1) → Fin (n+1)) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ j => exact Fin.succ_pos _
  | succ i =>
    induction b using Fin.cases with
    | zero => exact absurd hab (by simp)
    | succ j => exact Fin.succ_lt_succ_iff.mpr (hσ (Fin.succ_lt_succ_iff.mp hab))

theorem cq_cons_comp {n q : ℕ} (τ : Fin (q+1) → Fin n) (j : Fin (q+1)) :
    (Fin.cons (0 : Fin (n+1)) (fun i => (τ i).succ) : Fin (q+1+1) → Fin (n+1)) ∘ j.succ.succAbove
      = (Fin.cons (0 : Fin (n+1)) (fun i => ((τ ∘ j.succAbove) i).succ) : Fin (q+1) → Fin (n+1)) := by
  funext i
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp [Fin.succ_succAbove_succ]

theorem cq_res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X} (hAB : A ≤ B) (hBC : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x) = (F.map (homOfLE (hAB.trans hBC)).op).hom x := by
  show (F.map (homOfLE hBC).op ≫ F.map (homOfLE hAB).op).hom x = _
  rw [← F.map_comp]; rfl

theorem cq_cochain_eq {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type} [LinearOrder ι] {U : ι → Opens X} {p : ℕ} (c : AltCochain F U p) {f g : Fin (p+1) → ι} (hf : StrictMono f) (hg : StrictMono g) (h : f = g) (W : Opens X) (h1 : W ≤ inter U f) (h2 : W ≤ inter U g) :
    (F.map (homOfLE h1).op).hom (c ⟨f, hf⟩) = (F.map (homOfLE h2).op).hom (c ⟨g, hg⟩) := by
  subst h; rfl

theorem cq_link_cocycle : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (r : ℕ) (c : AltCochain I.1 V (r + 1 + 1)), altD I.1 V (r + 1 + 1) c = 0 → ∀ (b' : AltCochain I.1 (V ∘ Fin.succOrderEmb n) (r + 1)), altD I.1 (V ∘ Fin.succOrderEmb n) (r + 1) b' = AltCochain.restrict I.1 V (Fin.succOrderEmb n) c → ∀ (g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) (r + 1)), (∀ (σ : {σ : Fin (r + 1 + 1) → Fin n // StrictMono σ}) (hA : inter (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ) : Fin (r + 1 + 1 + 1) → Fin (n + 1))) (hB : inter (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 ≤ inter (V ∘ Fin.succOrderEmb n) σ.1) (hC : StrictMono (Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ) : Fin (r + 1 + 1 + 1) → Fin (n + 1))), g σ = (I.1.map (homOfLE hA).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ), hC⟩) - (I.1.map (homOfLE hB).op).hom (b' σ)) → altD I.1 (fun i : Fin n => V 0 ⊓ V i.succ) (r + 1) g = 0 := by
  intro M I n V r c hc b' hb' g hg
  funext τ
  change (∑ k : Fin (r+1+2), ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 k)).op).hom (g ⟨τ.1 ∘ k.succAbove, τ.2.comp (Fin.strictMono_succAbove k)⟩)) = 0
  have hρ := cq_strictMono_cons τ.1 τ.2
  have hTV := cq_inter_link_le V τ.1
  have hTB := cq_inter_link_le_tail V τ.1
  have step1 : ∀ k : Fin (r+1+2), (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 k)).op).hom (g ⟨τ.1 ∘ k.succAbove, τ.2.comp (Fin.strictMono_succAbove k)⟩) = (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 k)).op).hom ((I.1.map (homOfLE (cq_inter_link_le V (τ.1 ∘ k.succAbove))).op).hom (c ⟨Fin.cons (0 : Fin (n+1)) (fun i => ((τ.1 ∘ k.succAbove) i).succ), cq_strictMono_cons _ (τ.2.comp (Fin.strictMono_succAbove k))⟩)) - (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 k)).op).hom ((I.1.map (homOfLE (cq_inter_link_le_tail V (τ.1 ∘ k.succAbove))).op).hom (b' ⟨τ.1 ∘ k.succAbove, τ.2.comp (Fin.strictMono_succAbove k)⟩)) := by
    intro k
    rw [hg ⟨τ.1 ∘ k.succAbove, τ.2.comp (Fin.strictMono_succAbove k)⟩ (cq_inter_link_le V (τ.1 ∘ k.succAbove)) (cq_inter_link_le_tail V (τ.1 ∘ k.succAbove)) (cq_strictMono_cons _ (τ.2.comp (Fin.strictMono_succAbove k))), map_sub] <;> rfl
  have hY : ∑ k : Fin (r+1+2), ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 k)).op).hom ((I.1.map (homOfLE (cq_inter_link_le_tail V (τ.1 ∘ k.succAbove))).op).hom (b' ⟨τ.1 ∘ k.succAbove, τ.2.comp (Fin.strictMono_succAbove k)⟩)) = (I.1.map (homOfLE hTB).op).hom (altD I.1 (V ∘ Fin.succOrderEmb n) (r+1) b' τ) := by
    show _ = (I.1.map (homOfLE hTB).op).hom (∑ k : Fin (r+1+2), ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le (V ∘ Fin.succOrderEmb n) τ.1 k)).op).hom (b' ⟨τ.1 ∘ k.succAbove, τ.2.comp (Fin.strictMono_succAbove k)⟩))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, cq_res_comp I.1, cq_res_comp I.1]
  have hX0 : (I.1.map (homOfLE hTV).op).hom ((I.1.map (homOfLE (inter_le V (Fin.cons (0 : Fin (n+1)) (fun i => (τ.1 i).succ) : Fin (r+1+1+1+1) → Fin (n+1)) (0 : Fin (r+1+1+1+1)))).op).hom (c ⟨(Fin.cons (0 : Fin (n+1)) (fun i => (τ.1 i).succ) : Fin (r+1+1+1+1) → Fin (n+1)) ∘ (0 : Fin (r+1+1+1+1)).succAbove, hρ.comp (Fin.strictMono_succAbove 0)⟩)) = (I.1.map (homOfLE hTB).op).hom (AltCochain.restrict I.1 V (Fin.succOrderEmb n) c τ) := by
    rw [cq_res_comp I.1]
    exact cq_cochain_eq I.1 c (hρ.comp (Fin.strictMono_succAbove 0)) ((Fin.succOrderEmb n).strictMono.comp τ.2) (by funext i; simp [Fin.succAbove_zero, Fin.succOrderEmb]) _ _ _
  have hXj : ∀ j : Fin (r+1+1+1), (I.1.map (homOfLE hTV).op).hom ((I.1.map (homOfLE (inter_le V (Fin.cons (0 : Fin (n+1)) (fun i => (τ.1 i).succ) : Fin (r+1+1+1+1) → Fin (n+1)) j.succ)).op).hom (c ⟨(Fin.cons (0 : Fin (n+1)) (fun i => (τ.1 i).succ) : Fin (r+1+1+1+1) → Fin (n+1)) ∘ j.succ.succAbove, hρ.comp (Fin.strictMono_succAbove j.succ)⟩)) = (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 j)).op).hom ((I.1.map (homOfLE (cq_inter_link_le V (τ.1 ∘ j.succAbove))).op).hom (c ⟨Fin.cons (0 : Fin (n+1)) (fun i => ((τ.1 ∘ j.succAbove) i).succ), cq_strictMono_cons _ (τ.2.comp (Fin.strictMono_succAbove j))⟩)) := by
    intro j
    rw [cq_res_comp I.1, cq_res_comp I.1]
    exact cq_cochain_eq I.1 c _ _ (cq_cons_comp τ.1 j) _ _ _
  have hX : ∑ k : Fin (r+1+2), ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 k)).op).hom ((I.1.map (homOfLE (cq_inter_link_le V (τ.1 ∘ k.succAbove))).op).hom (c ⟨Fin.cons (0 : Fin (n+1)) (fun i => ((τ.1 ∘ k.succAbove) i).succ), cq_strictMono_cons _ (τ.2.comp (Fin.strictMono_succAbove k))⟩)) = (I.1.map (homOfLE hTB).op).hom (AltCochain.restrict I.1 V (Fin.succOrderEmb n) c τ) := by
    have hcρ : (I.1.map (homOfLE hTV).op).hom (altD I.1 V (r+1+1) c ⟨_, hρ⟩) = 0 := by
      rw [hc]; exact map_zero _
    simp only [altD, map_sum, map_zsmul] at hcρ
    rw [Fin.sum_univ_succ] at hcρ
    simp only [Fin.val_succ, Fin.val_zero, pow_zero, one_smul, hX0, hXj, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib] at hcρ
    exact (add_neg_eq_zero.mp hcρ).symm
  simp only [step1, smul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (hX.trans ((congrArg (fun x => (I.1.map (homOfLE hTB).op).hom (x τ)) hb').symm.trans hY.symm))
end N13
theorem cq_link_cocycle : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (r : ℕ) (c : AltCochain I.1 V (r + 1 + 1)), altD I.1 V (r + 1 + 1) c = 0 → ∀ (b' : AltCochain I.1 (V ∘ Fin.succOrderEmb n) (r + 1)), altD I.1 (V ∘ Fin.succOrderEmb n) (r + 1) b' = AltCochain.restrict I.1 V (Fin.succOrderEmb n) c → ∀ (g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) (r + 1)), (∀ (σ : {σ : Fin (r + 1 + 1) → Fin n // StrictMono σ}) (hA : inter (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ) : Fin (r + 1 + 1 + 1) → Fin (n + 1))) (hB : inter (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 ≤ inter (V ∘ Fin.succOrderEmb n) σ.1) (hC : StrictMono (Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ) : Fin (r + 1 + 1 + 1) → Fin (n + 1))), g σ = (I.1.map (homOfLE hA).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ), hC⟩) - (I.1.map (homOfLE hB).op).hom (b' σ)) → altD I.1 (fun i : Fin n => V 0 ⊓ V i.succ) (r + 1) g = 0
  := @N13.cq_link_cocycle
namespace N14
theorem cq_inter_link_le {X : TopCat.{u}} {n : ℕ} (V : Fin (n+1) → Opens X) {q : ℕ} (σ : Fin (q+1) → Fin n) :
    inter (fun i : Fin n => V 0 ⊓ V i.succ) σ ≤ inter V (Fin.cons (0 : Fin (n+1)) (fun i => (σ i).succ) : Fin (q+1+1) → Fin (n+1)) := by
  refine le_iInf fun j => ?_
  induction j using Fin.cases with
  | zero => exact (iInf_le _ 0).trans inf_le_left
  | succ i => exact (iInf_le _ i).trans inf_le_right

theorem cq_inter_link_le_tail {X : TopCat.{u}} {n : ℕ} (V : Fin (n+1) → Opens X) {q : ℕ} (σ : Fin (q+1) → Fin n) :
    inter (fun i : Fin n => V 0 ⊓ V i.succ) σ ≤ inter (V ∘ Fin.succOrderEmb n) σ :=
  le_iInf fun i => (iInf_le _ i).trans inf_le_right

theorem cq_strictMono_cons {n q : ℕ} (σ : Fin (q+1) → Fin n) (hσ : StrictMono σ) :
    StrictMono (Fin.cons (0 : Fin (n+1)) (fun i => (σ i).succ) : Fin (q+1+1) → Fin (n+1)) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ j => exact Fin.succ_pos _
  | succ i =>
    induction b using Fin.cases with
    | zero => exact absurd hab (by simp)
    | succ j => exact Fin.succ_lt_succ_iff.mpr (hσ (Fin.succ_lt_succ_iff.mp hab))

theorem cq_cons_comp {n q : ℕ} (τ : Fin (q+1) → Fin n) (j : Fin (q+1)) :
    (Fin.cons (0 : Fin (n+1)) (fun i => (τ i).succ) : Fin (q+1+1) → Fin (n+1)) ∘ j.succ.succAbove
      = (Fin.cons (0 : Fin (n+1)) (fun i => ((τ ∘ j.succAbove) i).succ) : Fin (q+1) → Fin (n+1)) := by
  funext i
  induction i using Fin.cases with
  | zero => simp
  | succ i => simp [Fin.succ_succAbove_succ]

theorem cq_res_comp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X} (hAB : A ≤ B) (hBC : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x) = (F.map (homOfLE (hAB.trans hBC)).op).hom x := by
  show (F.map (homOfLE hBC).op ≫ F.map (homOfLE hAB).op).hom x = _
  rw [← F.map_comp]; rfl

theorem cq_cochain_eq {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {ι : Type} [LinearOrder ι] {U : ι → Opens X} {p : ℕ} (c : AltCochain F U p) {f g : Fin (p+1) → ι} (hf : StrictMono f) (hg : StrictMono g) (h : f = g) (W : Opens X) (h1 : W ≤ inter U f) (h2 : W ≤ inter U g) :
    (F.map (homOfLE h1).op).hom (c ⟨f, hf⟩) = (F.map (homOfLE h2).op).hom (c ⟨g, hg⟩) := by
  subst h; rfl

theorem cq_res_refl {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (A : Opens X) (x : F.obj (op A)) :
    (F.map (homOfLE (le_refl A)).op).hom x = x := by
  have e : (homOfLE (le_refl A)).op = 𝟙 (op A) := rfl
  rw [e, F.map_id]; rfl

theorem cqg_ne_of_pos {m n : ℕ} (σ : Fin (m+1) → Fin (n+1)) (hσ : StrictMono σ) (h0 : ¬ σ 0 = 0) (i : Fin (m+1)) : σ i ≠ 0 := by
  intro hi
  apply h0
  have hle := hσ.monotone (Fin.zero_le i)
  rw [hi] at hle
  exact Fin.le_zero_iff.mp hle

theorem cqg_succ_ne {m n : ℕ} (σ : Fin (m+2) → Fin (n+1)) (hσ : StrictMono σ) (h0 : σ 0 = 0) (i : Fin (m+1)) : σ i.succ ≠ 0 := by
  intro hi
  have hlt := hσ (Fin.succ_pos i)
  rw [h0, hi] at hlt
  exact lt_irrefl _ hlt

def cqg_TA {m n : ℕ} (σ : Fin (m+1) → Fin (n+1)) (hσ : StrictMono σ) (h0 : ¬ σ 0 = 0) : Fin (m+1) → Fin n :=
  fun i => (σ i).pred (cqg_ne_of_pos σ hσ h0 i)

def cqg_TB {m n : ℕ} (σ : Fin (m+2) → Fin (n+1)) (hσ : StrictMono σ) (h0 : σ 0 = 0) : Fin (m+1) → Fin n :=
  fun i => (σ i.succ).pred (cqg_succ_ne σ hσ h0 i)

theorem cqg_TA_strict {m n : ℕ} (σ : Fin (m+1) → Fin (n+1)) (hσ : StrictMono σ) (h0 : ¬ σ 0 = 0) :
    StrictMono (cqg_TA σ hσ h0) := by
  intro i j hij
  have h1 : σ i < σ j := hσ hij
  have hi0 : (σ i).val ≠ 0 := fun h => cqg_ne_of_pos σ hσ h0 i (Fin.ext h)
  show (σ i).pred _ < (σ j).pred _
  rw [Fin.lt_iff_val_lt_val, Fin.coe_pred, Fin.coe_pred]
  rw [Fin.lt_iff_val_lt_val] at h1
  omega

theorem cqg_TB_strict {m n : ℕ} (σ : Fin (m+2) → Fin (n+1)) (hσ : StrictMono σ) (h0 : σ 0 = 0) :
    StrictMono (cqg_TB σ hσ h0) := by
  intro i j hij
  have h1 : σ i.succ < σ j.succ := hσ (Fin.succ_lt_succ_iff.mpr hij)
  have hi0 : (σ i.succ).val ≠ 0 := fun h => cqg_succ_ne σ hσ h0 i (Fin.ext h)
  show (σ i.succ).pred _ < (σ j.succ).pred _
  rw [Fin.lt_iff_val_lt_val, Fin.coe_pred, Fin.coe_pred]
  rw [Fin.lt_iff_val_lt_val] at h1
  omega

theorem cqg_TA_eq {m n : ℕ} (σ : Fin (m+1) → Fin (n+1)) (hσ : StrictMono σ) (h0 : ¬ σ 0 = 0) :
    σ = fun i => (cqg_TA σ hσ h0 i).succ := by
  funext i
  exact (Fin.succ_pred _ _).symm

theorem cqg_TB_eq {m n : ℕ} (σ : Fin (m+2) → Fin (n+1)) (hσ : StrictMono σ) (h0 : σ 0 = 0) :
    σ = (Fin.cons (0 : Fin (n+1)) (fun i => (cqg_TB σ hσ h0 i).succ) : Fin (m+1+1) → Fin (n+1)) := by
  funext i
  induction i using Fin.cases with
  | zero => exact h0
  | succ i => exact (Fin.succ_pred (σ i.succ) (cqg_succ_ne σ hσ h0 i)).symm

theorem cqg_inter_ge {M : TopCat.{u}} {n m : ℕ} (V : Fin (n+1) → Opens M) (τ : Fin (m+1) → Fin n) :
    inter V (Fin.cons (0 : Fin (n+1)) (fun i => (τ i).succ) : Fin (m+1+1) → Fin (n+1)) ≤ inter (fun i : Fin n => V 0 ⊓ V i.succ) τ := by
  refine le_iInf fun i => le_inf ?_ ?_
  · exact iInf_le _ 0
  · exact iInf_le _ i.succ

def cqg_b {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n+1) → Opens M) {r : ℕ}
    (b' : AltCochain I.1 (V ∘ Fin.succOrderEmb n) (r+1))
    (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) r) : AltCochain I.1 V (r+1) :=
  fun σ =>
    if h0 : σ.1 0 = 0 then
      (I.1.map (homOfLE (le_trans (le_of_eq (congrArg (fun t : Fin (r+1+1) → Fin (n+1) => inter V t) (cqg_TB_eq (m := r) σ.1 σ.2 h0)))
          (cqg_inter_ge V (cqg_TB (m := r) σ.1 σ.2 h0)))).op).hom
        (-(h ⟨cqg_TB (m := r) σ.1 σ.2 h0, cqg_TB_strict (m := r) σ.1 σ.2 h0⟩))
    else
      (I.1.map (homOfLE (le_of_eq (congrArg (fun t : Fin (r+1+1) → Fin (n+1) => inter V t) (cqg_TA_eq (m := r+1) σ.1 σ.2 h0)))).op).hom
        (b' ⟨cqg_TA (m := r+1) σ.1 σ.2 h0, cqg_TA_strict (m := r+1) σ.1 σ.2 h0⟩)

theorem cqg_charA {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n+1) → Opens M) {r : ℕ}
    (b' : AltCochain I.1 (V ∘ Fin.succOrderEmb n) (r+1))
    (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) r)
    (τ : Fin (r+1+1) → Fin n) (hτ : StrictMono τ)
    (hs : StrictMono (fun i => (τ i).succ : Fin (r+1+1) → Fin (n+1))) :
    cqg_b I V b' h ⟨fun i => (τ i).succ, hs⟩ = b' ⟨τ, hτ⟩ := by
  unfold cqg_b
  dsimp only
  split_ifs with h0
  · exact absurd h0 (Fin.succ_ne_zero _)
  · exact cq_res_refl I.1 _ _

theorem cqg_charB {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n+1) → Opens M) {r : ℕ}
    (b' : AltCochain I.1 (V ∘ Fin.succOrderEmb n) (r+1))
    (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) r)
    (τ : Fin (r+1) → Fin n) (hτ : StrictMono τ)
    (hs : StrictMono (Fin.cons (0 : Fin (n+1)) (fun i => (τ i).succ) : Fin (r+1+1) → Fin (n+1))) :
    cqg_b I V b' h ⟨Fin.cons (0 : Fin (n+1)) (fun i => (τ i).succ), hs⟩
      = (I.1.map (homOfLE (cqg_inter_ge V τ)).op).hom (-(h ⟨τ, hτ⟩)) := by
  unfold cqg_b
  dsimp only
  split_ifs with h0
  · rfl
  · exact absurd rfl h0

theorem cq_glue_caseA {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n+1) → Opens M) {r : ℕ}
    (c : AltCochain I.1 V (r+1+1))
    (b' : AltCochain I.1 (V ∘ Fin.succOrderEmb n) (r+1))
    (hb' : altD I.1 (V ∘ Fin.succOrderEmb n) (r+1) b' = AltCochain.restrict I.1 V (Fin.succOrderEmb n) c)
    (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) r)
    (τ : Fin (r+1+1+1) → Fin n) (hτ : StrictMono τ)
    (hs : StrictMono (fun i => (τ i).succ : Fin (r+1+1+1) → Fin (n+1))) :
    altD I.1 V (r+1) (cqg_b I V b' h) ⟨fun i => (τ i).succ, hs⟩ = c ⟨fun i => (τ i).succ, hs⟩ := by
  have hk : ∀ k : Fin (r+1+2), (I.1.map (homOfLE (inter_le V (fun i => (τ i).succ) k)).op).hom (cqg_b I V b' h ⟨(fun i => (τ i).succ) ∘ k.succAbove, hs.comp (Fin.strictMono_succAbove k)⟩)
      = (I.1.map (homOfLE (inter_le V (fun i => (τ i).succ) k)).op).hom (b' ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩) := by
    intro k
    exact congrArg (fun x => (I.1.map (homOfLE (inter_le V (fun i => (τ i).succ) k)).op).hom x)
      (cqg_charA I V b' h (τ ∘ k.succAbove) (hτ.comp (Fin.strictMono_succAbove k)) (hs.comp (Fin.strictMono_succAbove k)))
  have Lsτ : inter V (fun i => (τ i).succ) ≤ inter (V ∘ Fin.succOrderEmb n) τ := le_refl _
  have hYs : ∑ k : Fin (r+1+2), ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le V (fun i => (τ i).succ) k)).op).hom (b' ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩)
      = (I.1.map (homOfLE Lsτ).op).hom (altD I.1 (V ∘ Fin.succOrderEmb n) (r+1) b' ⟨τ, hτ⟩) := by
    show _ = (I.1.map (homOfLE Lsτ).op).hom (∑ k : Fin (r+1+2), ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le (V ∘ Fin.succOrderEmb n) τ k)).op).hom (b' ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, cq_res_comp I.1]
    rfl
  have hfin : (I.1.map (homOfLE Lsτ).op).hom (altD I.1 (V ∘ Fin.succOrderEmb n) (r+1) b' ⟨τ, hτ⟩) = c ⟨fun i => (τ i).succ, hs⟩ := by
    rw [hb']
    exact cq_res_refl I.1 _ _
  change (∑ k : Fin (r+1+2), ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le V (fun i => (τ i).succ) k)).op).hom (cqg_b I V b' h ⟨(fun i => (τ i).succ) ∘ k.succAbove, hs.comp (Fin.strictMono_succAbove k)⟩)) = c ⟨fun i => (τ i).succ, hs⟩
  simp only [hk]
  exact hYs.trans hfin

theorem cq_glue_caseB {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n+1) → Opens M) {r : ℕ}
    (c : AltCochain I.1 V (r+1+1))
    (b' : AltCochain I.1 (V ∘ Fin.succOrderEmb n) (r+1))
    (hb' : altD I.1 (V ∘ Fin.succOrderEmb n) (r+1) b' = AltCochain.restrict I.1 V (Fin.succOrderEmb n) c)
    (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) r)
    (s : Fin (r+1+1+1) → Fin (n+1)) (hs : StrictMono s)
    (τ : Fin (r+1+1) → Fin n) (hτ : StrictMono τ) (hseq : s = (Fin.cons (0 : Fin (n+1)) (fun i => (τ i).succ) : Fin (r+1+1+1) → Fin (n+1)))
    (hgτ : altD I.1 (fun i : Fin n => V 0 ⊓ V i.succ) r h ⟨τ, hτ⟩ = (I.1.map (homOfLE (cq_inter_link_le V τ)).op).hom (c ⟨Fin.cons (0 : Fin (n+1)) (fun i => (τ i).succ), cq_strictMono_cons τ hτ⟩) - (I.1.map (homOfLE (cq_inter_link_le_tail V τ)).op).hom (b' ⟨τ, hτ⟩)) :
    altD I.1 V (r+1) (cqg_b I V b' h) ⟨s, hs⟩ = c ⟨s, hs⟩ := by
  have hcons : StrictMono (Fin.cons (0 : Fin (n+1)) (fun i => (τ i).succ) : Fin (r+1+1+1) → Fin (n+1)) := cq_strictMono_cons τ hτ
  have hsucc : StrictMono (fun i => (τ i).succ : Fin (r+1+1) → Fin (n+1)) := fun a b hab => Fin.succ_lt_succ_iff.mpr (hτ hab)
  have Lτ : inter V s ≤ inter (fun i : Fin n => V 0 ⊓ V i.succ) τ :=
    (le_of_eq (congrArg (fun t : Fin (r+1+1+1) → Fin (n+1) => inter V t) hseq)).trans (cqg_inter_ge V τ)
  have hB := cq_inter_link_le_tail V τ
  have hA := cq_inter_link_le V τ
  -- term k = 0
  have hf0 : s ∘ (0 : Fin (r+1+2)).succAbove = fun i => (τ i).succ := by
    rw [hseq]; funext i; simp [Fin.succAbove_zero]
  have hk0 : (I.1.map (homOfLE (inter_le V s 0)).op).hom (cqg_b I V b' h ⟨s ∘ (0 : Fin (r+1+2)).succAbove, hs.comp (Fin.strictMono_succAbove 0)⟩)
      = (I.1.map (homOfLE (Lτ.trans hB)).op).hom (b' ⟨τ, hτ⟩) := by
    have e1 := cq_cochain_eq I.1 (cqg_b I V b' h) (hs.comp (Fin.strictMono_succAbove 0)) hsucc hf0 (inter V s) (inter_le V s 0)
      ((inter_le V s 0).trans (le_of_eq (congrArg (fun t : Fin (r+1+1) → Fin (n+1) => inter V t) hf0)))
    rw [cqg_charA I V b' h τ hτ hsucc] at e1
    exact e1
  -- term k = succ j
  have hkj : ∀ j : Fin (r+1+1), (I.1.map (homOfLE (inter_le V s (Fin.succ j))).op).hom (cqg_b I V b' h ⟨s ∘ (Fin.succ j).succAbove, hs.comp (Fin.strictMono_succAbove (Fin.succ j))⟩)
      = -(I.1.map (homOfLE (Lτ.trans (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) τ j))).op).hom (h ⟨τ ∘ j.succAbove, hτ.comp (Fin.strictMono_succAbove j)⟩) := by
    intro j
    have hf : s ∘ (Fin.succ j).succAbove = (Fin.cons (0 : Fin (n+1)) (fun i => ((τ ∘ j.succAbove) i).succ) : Fin (r+1+1) → Fin (n+1)) := by
      rw [hseq]; exact cq_cons_comp τ j
    have e2 := cq_cochain_eq I.1 (cqg_b I V b' h) (hs.comp (Fin.strictMono_succAbove (Fin.succ j)))
      (cq_strictMono_cons (τ ∘ j.succAbove) (hτ.comp (Fin.strictMono_succAbove j))) hf (inter V s) (inter_le V s (Fin.succ j))
      ((inter_le V s (Fin.succ j)).trans (le_of_eq (congrArg (fun t : Fin (r+1+1) → Fin (n+1) => inter V t) hf)))
    rw [cqg_charB I V b' h (τ ∘ j.succAbove) (hτ.comp (Fin.strictMono_succAbove j)) (cq_strictMono_cons (τ ∘ j.succAbove) (hτ.comp (Fin.strictMono_succAbove j)))] at e2
    rw [cq_res_comp I.1, map_neg] at e2
    exact e2
  -- link sum
  have hsumh : ∑ j : Fin (r+1+1), ((-1 : ℤ) ^ (j : ℕ)) • (I.1.map (homOfLE (Lτ.trans (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) τ j))).op).hom (h ⟨τ ∘ j.succAbove, hτ.comp (Fin.strictMono_succAbove j)⟩)
      = (I.1.map (homOfLE Lτ).op).hom (altD I.1 (fun i : Fin n => V 0 ⊓ V i.succ) r h ⟨τ, hτ⟩) := by
    show _ = (I.1.map (homOfLE Lτ).op).hom (∑ j : Fin (r+1+1), ((-1 : ℤ) ^ (j : ℕ)) • (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) τ j)).op).hom (h ⟨τ ∘ j.succAbove, hτ.comp (Fin.strictMono_succAbove j)⟩))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, cq_res_comp I.1]
  have hFc : (I.1.map (homOfLE Lτ).op).hom ((I.1.map (homOfLE hA).op).hom (c ⟨Fin.cons (0 : Fin (n+1)) (fun i => (τ i).succ), hcons⟩)) = c ⟨s, hs⟩ := by
    rw [cq_res_comp I.1]
    exact ((cq_cochain_eq I.1 c hs hcons hseq (inter V s) (le_refl _) (Lτ.trans hA)).symm).trans (cq_res_refl I.1 _ _)
  have hFb : (I.1.map (homOfLE Lτ).op).hom ((I.1.map (homOfLE hB).op).hom (b' ⟨τ, hτ⟩)) = (I.1.map (homOfLE (Lτ.trans hB)).op).hom (b' ⟨τ, hτ⟩) :=
    cq_res_comp I.1 Lτ hB _
  change (∑ k : Fin (r+1+2), ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le V s k)).op).hom (cqg_b I V b' h ⟨s ∘ k.succAbove, hs.comp (Fin.strictMono_succAbove k)⟩)) = c ⟨s, hs⟩
  rw [Fin.sum_univ_succ]
  simp only [hk0, hkj, Fin.val_succ, Fin.val_zero, pow_zero, one_smul, pow_succ, mul_neg, mul_one, neg_smul, smul_neg, neg_neg]
  rw [hsumh, hgτ, map_sub, hFc, hFb]
  abel

theorem cq_glue : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (r : ℕ) (c : AltCochain I.1 V (r + 1 + 1)) (b' : AltCochain I.1 (V ∘ Fin.succOrderEmb n) (r + 1)), altD I.1 (V ∘ Fin.succOrderEmb n) (r + 1) b' = AltCochain.restrict I.1 V (Fin.succOrderEmb n) c → ∀ (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) r) (g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) (r + 1)), altD I.1 (fun i : Fin n => V 0 ⊓ V i.succ) r h = g → (∀ (σ : {σ : Fin (r + 1 + 1) → Fin n // StrictMono σ}) (hA : inter (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ) : Fin (r + 1 + 1 + 1) → Fin (n + 1))) (hB : inter (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 ≤ inter (V ∘ Fin.succOrderEmb n) σ.1) (hC : StrictMono (Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ) : Fin (r + 1 + 1 + 1) → Fin (n + 1))), g σ = (I.1.map (homOfLE hA).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ), hC⟩) - (I.1.map (homOfLE hB).op).hom (b' σ)) → ∃ b : AltCochain I.1 V (r + 1), altD I.1 V (r + 1) b = c := by
  intro M I n V r c b' hb' h g hhg hg
  refine ⟨cqg_b I V b' h, ?_⟩
  funext σ
  have hgτ : ∀ (τ : Fin (r+1+1) → Fin n) (hτ : StrictMono τ), altD I.1 (fun i : Fin n => V 0 ⊓ V i.succ) r h ⟨τ, hτ⟩ = (I.1.map (homOfLE (cq_inter_link_le V τ)).op).hom (c ⟨Fin.cons (0 : Fin (n+1)) (fun i => (τ i).succ), cq_strictMono_cons τ hτ⟩) - (I.1.map (homOfLE (cq_inter_link_le_tail V τ)).op).hom (b' ⟨τ, hτ⟩) := by
    intro τ hτ
    rw [hhg]
    exact hg ⟨τ, hτ⟩ (cq_inter_link_le V τ) (cq_inter_link_le_tail V τ) (cq_strictMono_cons τ hτ)
  by_cases h0 : σ.1 0 = 0
  · exact cq_glue_caseB I V c b' hb' h σ.1 σ.2 (cqg_TB (m := r+1) σ.1 σ.2 h0) (cqg_TB_strict (m := r+1) σ.1 σ.2 h0)
      (cqg_TB_eq (m := r+1) σ.1 σ.2 h0) (hgτ _ _)
  · have hsm : StrictMono (fun i => (cqg_TA (m := r+2) σ.1 σ.2 h0 i).succ) := by
      rw [← cqg_TA_eq (m := r+2) σ.1 σ.2 h0]; exact σ.2
    have hσeq : σ = ⟨fun i => (cqg_TA (m := r+2) σ.1 σ.2 h0 i).succ, hsm⟩ :=
      Subtype.ext (cqg_TA_eq (m := r+2) σ.1 σ.2 h0)
    rw [hσeq]
    exact cq_glue_caseA I V c b' hb' h (cqg_TA (m := r+2) σ.1 σ.2 h0) (cqg_TA_strict (m := r+2) σ.1 σ.2 h0) hsm
end N14
theorem cq_glue : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (r : ℕ) (c : AltCochain I.1 V (r + 1 + 1)) (b' : AltCochain I.1 (V ∘ Fin.succOrderEmb n) (r + 1)), altD I.1 (V ∘ Fin.succOrderEmb n) (r + 1) b' = AltCochain.restrict I.1 V (Fin.succOrderEmb n) c → ∀ (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) r) (g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) (r + 1)), altD I.1 (fun i : Fin n => V 0 ⊓ V i.succ) r h = g → (∀ (σ : {σ : Fin (r + 1 + 1) → Fin n // StrictMono σ}) (hA : inter (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ) : Fin (r + 1 + 1 + 1) → Fin (n + 1))) (hB : inter (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 ≤ inter (V ∘ Fin.succOrderEmb n) σ.1) (hC : StrictMono (Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ) : Fin (r + 1 + 1 + 1) → Fin (n + 1))), g σ = (I.1.map (homOfLE hA).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ), hC⟩) - (I.1.map (homOfLE hB).op).hom (b' σ)) → ∃ b : AltCochain I.1 V (r + 1), altD I.1 V (r + 1) b = c
  := @N14.cq_glue
namespace N10






theorem cq_cons_sm {n s : ℕ} (τ : Fin (s + 1) → Fin n) (hτ : StrictMono τ) :
    StrictMono (Fin.cons (0 : Fin (n + 1)) (fun i => (τ i).succ) : Fin (s + 2) → Fin (n + 1)) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  induction i using Fin.cases with
  | zero => simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]; exact Fin.succ_pos _
  | succ i =>
    rw [← Fin.succ_castSucc]
    simp only [Fin.cons_succ]
    exact Fin.succ_lt_succ_iff.2 (hτ Fin.castSucc_lt_succ)

theorem cq_le_cons {M : TopCat.{u}} {n s : ℕ} (V : Fin (n + 1) → Opens M) (τ : Fin (s + 1) → Fin n) :
    inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤
      inter V (Fin.cons (0 : Fin (n + 1)) (fun i => (τ i).succ) : Fin (s + 2) → Fin (n + 1)) := by
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact (iInf_le _ 0).trans inf_le_left
  | succ j => simp only [Fin.cons_succ]; exact (iInf_le _ j).trans inf_le_right

theorem cq_le_T {M : TopCat.{u}} {n s : ℕ} (V : Fin (n + 1) → Opens M) (τ : Fin (s + 1) → Fin n) :
    inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter (V ∘ Fin.succOrderEmb n) τ :=
  iInf_mono fun _ => inf_le_right

theorem cq_restrict_altD {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ}
    (V : Fin (n + 1) → Opens M) (p : ℕ) (c : AltCochain F V p) :
    AltCochain.restrict F V (Fin.succOrderEmb n) (altD F V p c) = altD F (V ∘ Fin.succOrderEmb n) p (AltCochain.restrict F V (Fin.succOrderEmb n) c) := rfl

theorem cech_Q_succ : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (hyp : ∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) (n : ℕ) (ih : ∀ (V : Fin n → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 1)), altD I.1 V (p + 1) c = 0 → ∃ b : AltCochain I.1 V p, altD I.1 V p b = c), ∀ (V : Fin (n + 1) → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 1)), altD I.1 V (p + 1) c = 0 → ∃ b : AltCochain I.1 V p, altD I.1 V p b = c := by
  intro M I hyp n ih V p c hc
  cases p with
  | zero => exact cech_H1 I hyp V c hc
  | succ r =>
    have hcT : altD I.1 (V ∘ Fin.succOrderEmb n) (r + 1 + 1) (AltCochain.restrict I.1 V (Fin.succOrderEmb n) c) = 0 := by
      rw [← cq_restrict_altD I.1 V (r + 1 + 1) c, hc] <;> rfl
    obtain ⟨b', hb'⟩ := ih (V ∘ Fin.succOrderEmb n) (r + 1) _ hcT
    obtain ⟨g, hg⟩ : ∃ g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) (r + 1), ∀ (σ : {σ : Fin (r + 1 + 1) → Fin n // StrictMono σ}) (hA : inter (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ) : Fin (r + 1 + 1 + 1) → Fin (n + 1))) (hB : inter (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 ≤ inter (V ∘ Fin.succOrderEmb n) σ.1) (hC : StrictMono (Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ) : Fin (r + 1 + 1 + 1) → Fin (n + 1))), g σ = (I.1.map (homOfLE hA).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ), hC⟩) - (I.1.map (homOfLE hB).op).hom (b' σ) :=
      ⟨fun σ => (I.1.map (homOfLE (cq_le_cons V σ.1)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (fun i => (σ.1 i).succ), cq_cons_sm σ.1 σ.2⟩) - (I.1.map (homOfLE (cq_le_T V σ.1)).op).hom (b' σ), fun σ hA hB hC => rfl⟩
    have hgc := cq_link_cocycle I n V r c hc b' hb' g hg
    obtain ⟨h, hh⟩ := ih (fun i : Fin n => V 0 ⊓ V i.succ) r g hgc
    exact cq_glue I n V r c b' hb' h g hh hg
end N10
theorem cech_Q_succ : ∀ {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (hyp : ∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) (n : ℕ) (ih : ∀ (V : Fin n → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 1)), altD I.1 V (p + 1) c = 0 → ∃ b : AltCochain I.1 V p, altD I.1 V p b = c),
    ∀ (V : Fin (n + 1) → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 1)), altD I.1 V (p + 1) c = 0 → ∃ b : AltCochain I.1 V p, altD I.1 V p b = c
  := @N10.cech_Q_succ
namespace N0









































theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c := by
  intro M _ I hyp ι _ 𝔘 hcov p c hc
  obtain ⟨n, s, hs⟩ := cech_finite_subcover 𝔘 hcov
  have hQ : ∀ n : ℕ, ∀ (V : Fin n → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 1)), altD I.1 V (p + 1) c = 0 → ∃ b : AltCochain I.1 V p, altD I.1 V p b = c := by
    intro n
    induction n with
    | zero => exact fun V p c hc => cech_Q_zero I V p c hc
    | succ n ih => exact cech_Q_succ I hyp n ih
  refine ⟨n, s, hs, ?_⟩
  apply hQ n (𝔘 ∘ s) p (AltCochain.restrict I.1 𝔘 s c)
  rw [← cech_restrict_altD I 𝔘 s (p + 1) c, hc]
  rfl
end N0
theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c
  := @N0.cech_acyclic_of_surjective_sections
#print axioms cech_acyclic_of_surjective_sections
