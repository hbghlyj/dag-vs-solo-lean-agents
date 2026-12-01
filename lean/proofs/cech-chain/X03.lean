import Mathlib

/-! Čech-chain target K4, team run X03 (platform v9.3, 4 Haiku workers, medium effort, hints v4, framing R: resolution only).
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

-- added by X03z
/-- The order embedding `Fin n ↪o Fin (n+1)` given by `Fin.succ`: it drops index `0` from a family. -/
def cechSucc (n : ℕ) : Fin n ↪o Fin (n + 1) := OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ

/-- Prepends index `0` to a strictly increasing tuple `τ` of indices of `Fin n` (shifted by `Fin.succ`): the tuple `(0, succ ∘ τ)` of `Fin (n+1)`. -/
def consSigma {n p : ℕ} (τ : {τ : Fin (p + 1) → Fin n // StrictMono τ}) :
    {σ : Fin (p + 2) → Fin (n + 1) // StrictMono σ} :=
  ⟨Fin.cons 0 (Fin.succ ∘ τ.1), by
    intro a b hab
    induction a using Fin.cases <;> induction b using Fin.cases
    · exact absurd hab (lt_irrefl _)
    · simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
      exact Fin.succ_pos _
    · exact absurd hab (not_lt.mpr (Fin.zero_le _))
    · simp only [Fin.cons_succ, Function.comp_apply, Fin.succ_lt_succ_iff] at hab ⊢
      exact τ.2 hab⟩

-- added by X03z
/-- The restriction from the link family `U 0 ⊓ U (succ i)` of `τ` to the full tuple `(0, succ ∘ τ)`: the two opens are equal. -/
def consLE {M : TopCat.{u}} {n q : ℕ} (U : Fin (n + 1) → Opens M) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}) :
    inter (fun i => U 0 ⊓ U (cechSucc n i)) τ.1 ≤ inter U (consSigma τ).1 := by
  unfold inter
  refine le_iInf fun j => ?_
  refine Fin.cases ?_ (fun k => ?_) j
  · have h0 : (consSigma τ).1 0 = 0 := by first | rfl | simp [consSigma]
    show _ ≤ U ((consSigma τ).1 0)
    rw [h0]
    exact (iInf_le (fun k => U 0 ⊓ U (cechSucc n (τ.1 k))) 0).trans inf_le_left
  · have hk : (consSigma τ).1 k.succ = cechSucc n (τ.1 k) := by first | rfl | simp [consSigma, cechSucc]
    show _ ≤ U ((consSigma τ).1 k.succ)
    rw [hk]
    exact (iInf_le (fun k' => U 0 ⊓ U (cechSucc n (τ.1 k'))) k).trans inf_le_right

/-- The inclusion of the link family's intersection `U 0 ⊓ (⋂ U (succ i))` into the tail family's intersection along `τ`. -/
def linkLE {M : TopCat.{u}} {n q : ℕ} (U : Fin (n + 1) → Opens M) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}) :
    inter (fun i => U 0 ⊓ U (cechSucc n i)) τ.1 ≤ inter (fun i => U (cechSucc n i)) τ.1 := by
  unfold inter
  exact iInf_mono fun _ => inf_le_right

-- added by X03y
/-- For a tuple starting at index 0, the tuple of predecessors of its tail (the entries after the leading 0, each minus one). -/
def cechPredTail {n p : ℕ} (σ : {σ : Fin (p + 2) → Fin (n + 1) // StrictMono σ}) (h0 : σ.1 0 = 0) :
    {τ : Fin (p + 1) → Fin n // StrictMono τ} :=
  ⟨fun j => Fin.pred (σ.1 j.succ) (by
      intro hj
      have := σ.2 (Fin.succ_pos j)
      rw [h0, hj] at this
      exact absurd this (not_lt.mpr (Fin.zero_le _))), by
    intro a b hab
    have hab' := σ.2 (Fin.succ_lt_succ_iff.mpr hab)
    exact Fin.pred_lt_pred_iff.mpr hab'⟩

/-- For a tuple avoiding index 0, the tuple of predecessors of all its entries. -/
def cechHeadTail {n p : ℕ} (σ : {σ : Fin (p + 2) → Fin (n + 1) // StrictMono σ}) (h0 : σ.1 0 ≠ 0) :
    {τ : Fin (p + 2) → Fin n // StrictMono τ} :=
  ⟨fun j => Fin.pred (σ.1 j) (by
      intro hj
      exact h0 (Fin.le_zero_iff.mp (hj ▸ σ.2.monotone (Fin.zero_le j)))), by
    intro a b hab
    have hab' := σ.2 hab
    exact Fin.pred_lt_pred_iff.mpr hab'⟩

/-- The gluing cochain: b(τ) = b'(τ) on tuples avoiding 0, and b(σ) = −h(σ without its leading 0) on tuples starting at 0. -/
def cechGlueB {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n q : ℕ} (U : Fin (n + 1) → Opens M)
    (b' : AltCochain F (U ∘ cechSucc n) (q + 1))
    (h : AltCochain F (fun i => U 0 ⊓ U (cechSucc n i)) q) : AltCochain F U (q + 1) :=
  fun σ => if h0 : σ.1 0 = 0 then
    (F.map (homOfLE (by
      unfold inter
      refine le_iInf fun i => le_inf ?_ ?_
      · have := iInf_le (fun k => U (σ.1 k)) 0
        rw [h0] at this
        exact this
      · have hne : σ.1 i.succ ≠ 0 := by
          intro hj
          have := σ.2 (Fin.succ_pos i)
          rw [h0, hj] at this
          exact absurd this (not_lt.mpr (Fin.zero_le _))
        have e : cechSucc n ((cechPredTail σ h0).1 i) = σ.1 i.succ := by
          exact Fin.succ_pred _ hne
        show _ ≤ U (cechSucc n ((cechPredTail σ h0).1 i))
        rw [e]
        exact iInf_le (fun k => U (σ.1 k)) i.succ)).op).hom (-(h (cechPredTail σ h0)))
  else
    (F.map (homOfLE (by
      unfold inter
      refine le_iInf fun j => ?_
      have hne : σ.1 j ≠ 0 := by
        intro hj
        exact h0 (Fin.le_zero_iff.mp (hj ▸ σ.2.monotone (Fin.zero_le j)))
      have e : cechSucc n ((cechHeadTail σ h0).1 j) = σ.1 j := by
        exact Fin.succ_pred _ hne
      show _ ≤ U (cechSucc n ((cechHeadTail σ h0).1 j))
      rw [e]
      exact iInf_le (fun k => U (σ.1 k)) j)).op).hom (b' (cechHeadTail σ h0))

namespace N1
theorem cech_restrict_altD : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) {ι : Type u} [LinearOrder ι] (U : ι → Opens M) {n : ℕ} (s : Fin n ↪o ι) (p : ℕ) (c : AltCochain F U p), altD F (U ∘ s) p (AltCochain.restrict F U s c) = AltCochain.restrict F U s (altD F U p c) := by
  intro M F ι _ U n s p c
  funext σ
  rfl
end N1
theorem cech_restrict_altD : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) {ι : Type u} [LinearOrder ι] (U : ι → Opens M) {n : ℕ} (s : Fin n ↪o ι) (p : ℕ) (c : AltCochain F U p), altD F (U ∘ s) p (AltCochain.restrict F U s c) = AltCochain.restrict F U s (altD F U p c)
  := @N1.cech_restrict_altD
namespace N2
theorem cech_finite_subcover : ∀ (M : TopCat.{u}) [CompactSpace M] {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i) = ⊤ → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k)) = ⊤ := by
  intro M _ ι _ 𝔘 h
  have hcov : (Set.univ : Set M) ⊆ ⋃ i, (𝔘 i : Set M) := by
    intro x _
    have hx : x ∈ (⨆ i, 𝔘 i : Opens M) := by
      rw [h]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (𝔘 i : Set M)) (fun i => (𝔘 i).isOpen) hcov
  refine ⟨t.card, t.orderEmbOfFin rfl, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  have hmem : i ∈ Set.range (t.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨k, hk⟩ := hmem
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, by rw [hk]; exact hx⟩
end N2
theorem cech_finite_subcover : ∀ (M : TopCat.{u}) [CompactSpace M] {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i) = ⊤ → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k)) = ⊤
  := @N2.cech_finite_subcover
namespace N11
theorem cech_restrict_altD_fin : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (m n : ℕ) (U : Fin m → Opens M) (s : Fin n ↪o Fin m) (p : ℕ) (c : AltCochain F U p), altD F (U ∘ s) p (AltCochain.restrict F U s c) = AltCochain.restrict F U s (altD F U p c) := by
  intro M F m n U s p c
  funext σ
  rfl
end N11
theorem cech_restrict_altD_fin : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (m n : ℕ) (U : Fin m → Opens M) (s : Fin n ↪o Fin m) (p : ℕ) (c : AltCochain F U p), altD F (U ∘ s) p (AltCochain.restrict F U s c) = AltCochain.restrict F U s (altD F U p c)
  := @N11.cech_restrict_altD_fin
namespace N14
theorem cech_link_c_part : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (n q : ℕ) (U : Fin (n + 1) → Opens M) (c : AltCochain F U (q + 2)), altD F U (q + 2) c = 0 → ∀ ρ : {ρ : Fin (q + 3) → Fin n // StrictMono ρ}, ∑ k : Fin (q + 3), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (inter_le (fun i => U 0 ⊓ U (cechSucc n i)) ρ.1 k)).op).hom ((F.map (homOfLE (consLE U ⟨ρ.1 ∘ k.succAbove, ρ.2.comp (Fin.strictMono_succAbove k)⟩)).op).hom (c (consSigma ⟨ρ.1 ∘ k.succAbove, ρ.2.comp (Fin.strictMono_succAbove k)⟩))) = (F.map (homOfLE (linkLE U ρ)).op).hom (c ⟨cechSucc n ∘ ρ.1, (cechSucc n).strictMono.comp ρ.2⟩) := by
  intro M F n q U c hc ρ
  have comp : ∀ {A B C : Opens M} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)), (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) = (F.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    change (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom x = _
    rw [← F.map_comp]
    rfl
  have key : ∀ (A : Opens M) (σ σ' : {σ : Fin (q + 3) → Fin (n + 1) // StrictMono σ}) (h : A ≤ inter U σ.1) (h' : A ≤ inter U σ'.1), σ.1 = σ'.1 → (F.map (homOfLE h).op).hom (c σ) = (F.map (homOfLE h').op).hom (c σ') := by
    rintro A ⟨σ, hσ⟩ ⟨σ', hσ'⟩ h h' e
    obtain rfl : σ = σ' := e
    rfl
  have alt : ∀ (m : ℕ) (f : Fin (m + 1) → F.obj (op (inter (fun i => U 0 ⊓ U (cechSucc n i)) ρ.1))), ∑ j : Fin (m + 1), ((-1 : ℤ) ^ (j : ℕ)) • f j = 0 → f 0 = ∑ k : Fin m, ((-1 : ℤ) ^ (k : ℕ)) • f k.succ := by
    intro m f h
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib] at h
    exact add_neg_eq_zero.mp h
  have hc0 : ∑ j : Fin (q + 2 + 2), ((-1 : ℤ) ^ (j : ℕ)) • (F.map (homOfLE (inter_le U (consSigma ρ).1 j)).op).hom (c ⟨(consSigma ρ).1 ∘ j.succAbove, (consSigma ρ).2.comp (Fin.strictMono_succAbove j)⟩) = 0 :=
    congrArg (fun f : AltCochain F U (q + 2 + 1) => f (consSigma ρ)) hc
  have hG := congrArg (F.map (homOfLE (consLE U ρ)).op).hom hc0
  simp only [map_sum, map_zero, map_zsmul, comp] at hG
  have hA := alt (q + 2 + 1) _ hG
  beta_reduce at hA
  have hfun0 : (cechSucc n ∘ ρ.1) = (consSigma ρ).1 ∘ (0 : Fin (q + 4)).succAbove := by
    funext i
    rw [Fin.succAbove_zero]
    rfl
  have hE : (F.map (homOfLE (linkLE U ρ)).op).hom (c ⟨cechSucc n ∘ ρ.1, (cechSucc n).strictMono.comp ρ.2⟩) = (F.map (homOfLE ((consLE U ρ).trans (inter_le U (consSigma ρ).1 0))).op).hom (c ⟨(consSigma ρ).1 ∘ (0 : Fin (q + 4)).succAbove, (consSigma ρ).2.comp (Fin.strictMono_succAbove 0)⟩) :=
    key (inter (fun i => U 0 ⊓ U (cechSucc n i)) ρ.1) ⟨cechSucc n ∘ ρ.1, (cechSucc n).strictMono.comp ρ.2⟩ ⟨(consSigma ρ).1 ∘ (0 : Fin (q + 4)).succAbove, (consSigma ρ).2.comp (Fin.strictMono_succAbove 0)⟩ (linkLE U ρ) ((consLE U ρ).trans (inter_le U (consSigma ρ).1 0)) hfun0
  have hk : ∀ k : Fin (q + 3), (consSigma ⟨ρ.1 ∘ k.succAbove, ρ.2.comp (Fin.strictMono_succAbove k)⟩).1 = (consSigma ρ).1 ∘ k.succ.succAbove := by
    intro k
    funext i
    induction i using Fin.cases with
    | zero => simp [consSigma]
    | succ i => simp [consSigma, Fin.succ_succAbove_succ]
  rw [hE, hA]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine congrArg (fun x => ((-1 : ℤ) ^ (k : ℕ)) • x) ?_
  rw [comp]
  exact key (inter (fun i => U 0 ⊓ U (cechSucc n i)) ρ.1) (consSigma ⟨ρ.1 ∘ k.succAbove, ρ.2.comp (Fin.strictMono_succAbove k)⟩) ⟨(consSigma ρ).1 ∘ k.succ.succAbove, (consSigma ρ).2.comp (Fin.strictMono_succAbove k.succ)⟩ ((inter_le (fun i => U 0 ⊓ U (cechSucc n i)) ρ.1 k).trans (consLE U ⟨ρ.1 ∘ k.succAbove, ρ.2.comp (Fin.strictMono_succAbove k)⟩)) ((consLE U ρ).trans (inter_le U (consSigma ρ).1 k.succ)) (hk k)
end N14
theorem cech_link_c_part : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (n q : ℕ) (U : Fin (n + 1) → Opens M) (c : AltCochain F U (q + 2)), altD F U (q + 2) c = 0 → ∀ ρ : {ρ : Fin (q + 3) → Fin n // StrictMono ρ}, ∑ k : Fin (q + 3), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (inter_le (fun i => U 0 ⊓ U (cechSucc n i)) ρ.1 k)).op).hom ((F.map (homOfLE (consLE U ⟨ρ.1 ∘ k.succAbove, ρ.2.comp (Fin.strictMono_succAbove k)⟩)).op).hom (c (consSigma ⟨ρ.1 ∘ k.succAbove, ρ.2.comp (Fin.strictMono_succAbove k)⟩))) = (F.map (homOfLE (linkLE U ρ)).op).hom (c ⟨cechSucc n ∘ ρ.1, (cechSucc n).strictMono.comp ρ.2⟩)
  := @N14.cech_link_c_part
namespace N15
theorem cech_link_b_part : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (n q : ℕ) (U : Fin (n + 1) → Opens M) (c : AltCochain F U (q + 2)) (b' : AltCochain F (U ∘ cechSucc n) (q + 1)), altD F (U ∘ cechSucc n) (q + 1) b' = AltCochain.restrict F U (cechSucc n) c → ∀ ρ : {ρ : Fin (q + 3) → Fin n // StrictMono ρ}, ∑ k : Fin (q + 3), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (inter_le (fun i => U 0 ⊓ U (cechSucc n i)) ρ.1 k)).op).hom ((F.map (homOfLE (linkLE U ⟨ρ.1 ∘ k.succAbove, ρ.2.comp (Fin.strictMono_succAbove k)⟩)).op).hom (b' ⟨ρ.1 ∘ k.succAbove, ρ.2.comp (Fin.strictMono_succAbove k)⟩)) = (F.map (homOfLE (linkLE U ρ)).op).hom (c ⟨cechSucc n ∘ ρ.1, (cechSucc n).strictMono.comp ρ.2⟩) := by
  intro M F n q U c b' hb' ρ
  have key : altD F (U ∘ cechSucc n) (q + 1) b' ρ = c ⟨cechSucc n ∘ ρ.1, (cechSucc n).strictMono.comp ρ.2⟩ := congrFun hb' ρ
  have h2 : (F.map (homOfLE (linkLE U ρ)).op).hom (c ⟨cechSucc n ∘ ρ.1, (cechSucc n).strictMono.comp ρ.2⟩) = (F.map (homOfLE (linkLE U ρ)).op).hom (altD F (U ∘ cechSucc n) (q + 1) b' ρ) := by
    rw [key]
  rw [h2]
  unfold altD
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  change (F.map _ ≫ F.map _).hom _ = (F.map _ ≫ F.map _).hom _
  rw [← F.map_comp, ← F.map_comp]
  rfl
end N15
theorem cech_link_b_part : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (n q : ℕ) (U : Fin (n + 1) → Opens M) (c : AltCochain F U (q + 2)) (b' : AltCochain F (U ∘ cechSucc n) (q + 1)), altD F (U ∘ cechSucc n) (q + 1) b' = AltCochain.restrict F U (cechSucc n) c → ∀ ρ : {ρ : Fin (q + 3) → Fin n // StrictMono ρ}, ∑ k : Fin (q + 3), ((-1 : ℤ) ^ (k : ℕ)) • (F.map (homOfLE (inter_le (fun i => U 0 ⊓ U (cechSucc n i)) ρ.1 k)).op).hom ((F.map (homOfLE (linkLE U ⟨ρ.1 ∘ k.succAbove, ρ.2.comp (Fin.strictMono_succAbove k)⟩)).op).hom (b' ⟨ρ.1 ∘ k.succAbove, ρ.2.comp (Fin.strictMono_succAbove k)⟩)) = (F.map (homOfLE (linkLE U ρ)).op).hom (c ⟨cechSucc n ∘ ρ.1, (cechSucc n).strictMono.comp ρ.2⟩)
  := @N15.cech_link_b_part
namespace N12






theorem cech_link_cocycle : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (n q : ℕ) (U : Fin (n + 1) → Opens M) (c : AltCochain F U (q + 2)), altD F U (q + 2) c = 0 → ∀ b' : AltCochain F (U ∘ cechSucc n) (q + 1), altD F (U ∘ cechSucc n) (q + 1) b' = AltCochain.restrict F U (cechSucc n) c → altD F (fun i => U 0 ⊓ U (cechSucc n i)) (q + 1) (fun (τ : {τ : Fin (q + 1 + 1) → Fin n // StrictMono τ}) => (F.map (homOfLE (consLE U τ)).op).hom (c (consSigma τ)) - (F.map (homOfLE (linkLE U τ)).op).hom (b' τ)) = 0 := by
  intro M F n q U c hc b' hb'
  funext ρ
  dsimp only [altD]
  simp only [map_sub, smul_sub, Finset.sum_sub_distrib]
  rw [cech_link_c_part M F n q U c hc ρ, cech_link_b_part M F n q U c b' hb' ρ, sub_self]
  rfl
end N12
theorem cech_link_cocycle : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (n q : ℕ) (U : Fin (n + 1) → Opens M) (c : AltCochain F U (q + 2)), altD F U (q + 2) c = 0 → ∀ b' : AltCochain F (U ∘ cechSucc n) (q + 1), altD F (U ∘ cechSucc n) (q + 1) b' = AltCochain.restrict F U (cechSucc n) c → altD F (fun i => U 0 ⊓ U (cechSucc n i)) (q + 1) (fun (τ : {τ : Fin (q + 1 + 1) → Fin n // StrictMono τ}) => (F.map (homOfLE (consLE U τ)).op).hom (c (consSigma τ)) - (F.map (homOfLE (linkLE U τ)).op).hom (b' τ)) = 0
  := @N12.cech_link_cocycle
namespace N16
theorem r_comp {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) (A B C : Opens M)
    (hAB : A ≤ B) (hBC : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE hAB).op).hom ((F.map (homOfLE hBC).op).hom x) =
      (F.map (homOfLE (hAB.trans hBC)).op).hom x := by
  change (F.map (homOfLE hBC).op ≫ F.map (homOfLE hAB).op).hom x = _
  rw [← F.map_comp]
  rfl

theorem r_self {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) (Z : Opens M) (h : Z ≤ Z)
    (x : F.obj (op Z)) : (F.map (homOfLE h).op).hom x = x := by
  show (F.map (𝟙 (op Z))).hom x = x
  rw [F.map_id]
  rfl

theorem sub_key {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {ι : Type v} [LinearOrder ι]
    (U : ι → Opens M) {p : ℕ} (B : AltCochain F U p) (x y : {σ : Fin (p + 1) → ι // StrictMono σ})
    (hxy : x = y) (Z : Opens M) (h1 : Z ≤ inter U x.1) (h2 : Z ≤ inter U y.1) :
    (F.map (homOfLE h1).op).hom (B x) = (F.map (homOfLE h2).op).hom (B y) := by
  subst hxy
  rfl

theorem sgn_neg {A : Type*} [AddCommGroup A] (x : A) (j : ℕ) :
    (-1 : ℤ) ^ (j + 1) • -x = (-1 : ℤ) ^ j • x := by
  rw [pow_succ, mul_neg_one, neg_smul, smul_neg, neg_neg]

theorem sLL {M : TopCat.{u}} {n p : ℕ} (U : Fin (n + 1) → Opens M)
    (τ : {τ : Fin (p + 1) → Fin n // StrictMono τ}) :
    inter U (consSigma τ).1 ≤ inter (fun i => U 0 ⊓ U (cechSucc n i)) τ.1 := by
  unfold inter
  refine le_iInf fun i => le_inf ?_ ?_
  · exact iInf_le (fun k => U ((consSigma τ).1 k)) 0
  · exact iInf_le (fun k => U ((consSigma τ).1 k)) (Fin.succ i)

theorem glue_cons {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n q : ℕ}
    (U : Fin (n + 1) → Opens M) (b' : AltCochain F (U ∘ cechSucc n) (q + 1))
    (h : AltCochain F (fun i => U 0 ⊓ U (cechSucc n i)) q)
    (ρ : {ρ : Fin (q + 1) → Fin n // StrictMono ρ}) :
    cechGlueB F U b' h (consSigma ρ) = (F.map (homOfLE (sLL U ρ)).op).hom (-(h ρ)) := by
  dsimp only [cechGlueB]
  rw [dif_pos (show (consSigma ρ).1 0 = 0 from rfl)]
  rfl

theorem glue_avoid {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n q : ℕ}
    (U : Fin (n + 1) → Opens M) (b' : AltCochain F (U ∘ cechSucc n) (q + 1))
    (h : AltCochain F (fun i => U 0 ⊓ U (cechSucc n i)) q)
    (ρ : {ρ : Fin (q + 1 + 1) → Fin n // StrictMono ρ}) :
    cechGlueB F U b' h ⟨fun j => cechSucc n (ρ.1 j), (cechSucc n).strictMono.comp ρ.2⟩ = b' ρ := by
  have hne : ¬ (fun j => cechSucc n (ρ.1 j)) 0 = 0 := fun hc => Fin.succ_ne_zero _ hc
  dsimp only [cechGlueB]
  rw [dif_neg hne]
  exact r_self F _ _ _

theorem cech_glue_start : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (n q : ℕ) (U : Fin (n + 1) → Opens M) (c : AltCochain F U (q + 2)) (b' : AltCochain F (U ∘ cechSucc n) (q + 1)), altD F (U ∘ cechSucc n) (q + 1) b' = AltCochain.restrict F U (cechSucc n) c → ∀ h : AltCochain F (fun i => U 0 ⊓ U (cechSucc n i)) q, altD F (fun i => U 0 ⊓ U (cechSucc n i)) q h = (fun (τ : {τ : Fin (q + 1 + 1) → Fin n // StrictMono τ}) => (F.map (homOfLE (consLE U τ)).op).hom (c (consSigma τ)) - (F.map (homOfLE (linkLE U τ)).op).hom (b' τ)) → ∀ σ : {σ : Fin (q + 3) → Fin (n + 1) // StrictMono σ}, σ.1 0 = 0 → altD F U (q + 1) (cechGlueB F U b' h) σ = c σ := by
  intro M F n q U c b' _ h hh σ h0
  have main : ∀ τ : {τ : Fin (q + 1 + 1) → Fin n // StrictMono τ},
      altD F U (q + 1) (cechGlueB F U b' h) (consSigma τ) = c (consSigma τ) := by
    intro τ
    have hA : altD F (fun i => U 0 ⊓ U (cechSucc n i)) q h τ =
        (F.map (homOfLE (consLE U τ)).op).hom (c (consSigma τ)) -
          (F.map (homOfLE (linkLE U τ)).op).hom (b' τ) := congrFun hh τ
    have hfin : (F.map (homOfLE (sLL U τ)).op).hom (altD F (fun i => U 0 ⊓ U (cechSucc n i)) q h τ) =
        c (consSigma τ) - (F.map (homOfLE ((sLL U τ).trans (linkLE U τ))).op).hom (b' τ) := by
      rw [hA, map_sub, r_comp, r_self, r_comp]
    have hAlt : altD F (fun i => U 0 ⊓ U (cechSucc n i)) q h τ =
        ∑ j : Fin (q + 1 + 1), ((-1 : ℤ) ^ (j : ℕ)) •
          (F.map (homOfLE (inter_le (fun i => U 0 ⊓ U (cechSucc n i)) τ.1 j)).op).hom
            (h ⟨τ.1 ∘ j.succAbove, τ.2.comp (Fin.strictMono_succAbove j)⟩) := rfl
    have hsum : ∑ j : Fin (q + 1 + 1), ((-1 : ℤ) ^ (j : ℕ)) •
          (F.map (homOfLE ((sLL U τ).trans (inter_le (fun i => U 0 ⊓ U (cechSucc n i)) τ.1 j))).op).hom
            (h ⟨τ.1 ∘ j.succAbove, τ.2.comp (Fin.strictMono_succAbove j)⟩) =
        (F.map (homOfLE (sLL U τ)).op).hom (altD F (fun i => U 0 ⊓ U (cechSucc n i)) q h τ) := by
      rw [hAlt, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, r_comp]
    have hsum' := hsum.trans hfin
    have T0 : ((-1 : ℤ) ^ ((0 : Fin (q + 1 + 2)) : ℕ)) •
        (F.map (homOfLE (inter_le U (consSigma τ).1 0)).op).hom
          (cechGlueB F U b' h ⟨(consSigma τ).1 ∘ (0 : Fin (q + 1 + 2)).succAbove,
            (consSigma τ).2.comp (Fin.strictMono_succAbove 0)⟩) =
        (F.map (homOfLE ((sLL U τ).trans (linkLE U τ))).op).hom (b' τ) := by
      rw [Fin.val_zero, pow_zero, one_smul]
      have e0 : (consSigma τ).1 ∘ (0 : Fin (q + 1 + 2)).succAbove = fun i => cechSucc n (τ.1 i) :=
        funext fun i => by
          show (consSigma τ).1 (Fin.succAbove 0 i) = cechSucc n (τ.1 i)
          rw [Fin.zero_succAbove]
          rfl
      have hX := sub_key F U (cechGlueB F U b' h)
        ⟨(consSigma τ).1 ∘ (0 : Fin (q + 1 + 2)).succAbove, (consSigma τ).2.comp (Fin.strictMono_succAbove 0)⟩
        ⟨fun i => cechSucc n (τ.1 i), (cechSucc n).strictMono.comp τ.2⟩ (Subtype.ext e0)
        (inter U (consSigma τ).1) (inter_le U (consSigma τ).1 0)
        ((inter_le U (consSigma τ).1 0).trans (le_of_eq (congrArg (fun g => inter U g) e0)))
      rw [glue_avoid F U b' h τ] at hX
      exact hX
    have Tj : ∀ j : Fin (q + 1 + 1), ((-1 : ℤ) ^ ((Fin.succ j : Fin (q + 1 + 2)) : ℕ)) •
        (F.map (homOfLE (inter_le U (consSigma τ).1 (Fin.succ j))).op).hom
          (cechGlueB F U b' h ⟨(consSigma τ).1 ∘ (Fin.succ j).succAbove,
            (consSigma τ).2.comp (Fin.strictMono_succAbove (Fin.succ j))⟩) =
        ((-1 : ℤ) ^ (j : ℕ)) •
          (F.map (homOfLE ((sLL U τ).trans (inter_le (fun i => U 0 ⊓ U (cechSucc n i)) τ.1 j))).op).hom
            (h ⟨τ.1 ∘ j.succAbove, τ.2.comp (Fin.strictMono_succAbove j)⟩) := by
      intro j
      have e_j : (consSigma τ).1 ∘ (Fin.succ j).succAbove =
          (consSigma (⟨τ.1 ∘ j.succAbove, τ.2.comp (Fin.strictMono_succAbove j)⟩ :
            {ρ : Fin (q + 1) → Fin n // StrictMono ρ})).1 := by
        funext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · show (consSigma τ).1 ((Fin.succ j).succAbove 0) = (consSigma _).1 0
          rw [Fin.succ_succAbove_zero]
          rfl
        · show (consSigma τ).1 ((Fin.succ j).succAbove (Fin.succ i')) = (consSigma _).1 (Fin.succ i')
          rw [Fin.succ_succAbove_succ]
          rfl
      have s1 := sub_key F U (cechGlueB F U b' h)
        ⟨(consSigma τ).1 ∘ (Fin.succ j).succAbove, (consSigma τ).2.comp (Fin.strictMono_succAbove (Fin.succ j))⟩
        (consSigma (⟨τ.1 ∘ j.succAbove, τ.2.comp (Fin.strictMono_succAbove j)⟩ :
            {ρ : Fin (q + 1) → Fin n // StrictMono ρ}))
        (Subtype.ext e_j) (inter U (consSigma τ).1) (inter_le U (consSigma τ).1 (Fin.succ j))
        ((inter_le U (consSigma τ).1 (Fin.succ j)).trans (le_of_eq (congrArg (fun g => inter U g) e_j)))
      rw [glue_cons F U b' h ⟨τ.1 ∘ j.succAbove, τ.2.comp (Fin.strictMono_succAbove j)⟩, r_comp] at s1
      rw [s1, map_neg, Fin.val_succ, sgn_neg]
    simp only [altD]
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl (fun j _ => Tj j), T0, hsum']
    abel
  have e : consSigma (cechPredTail σ h0) = σ := Subtype.ext (funext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · show (0 : Fin (n + 1)) = σ.1 0
      exact h0.symm
    · show Fin.succ ((cechPredTail σ h0).1 j) = σ.1 j.succ
      have hne : σ.1 j.succ ≠ 0 := by
        intro hj
        have hlt := σ.2 (Fin.succ_pos j)
        rw [h0, hj] at hlt
        exact lt_irrefl _ hlt
      exact Fin.succ_pred _ hne)
  have := main (cechPredTail σ h0)
  rw [e] at this
  exact this
end N16
theorem cech_glue_start : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (n q : ℕ) (U : Fin (n + 1) → Opens M) (c : AltCochain F U (q + 2)) (b' : AltCochain F (U ∘ cechSucc n) (q + 1)), altD F (U ∘ cechSucc n) (q + 1) b' = AltCochain.restrict F U (cechSucc n) c → ∀ h : AltCochain F (fun i => U 0 ⊓ U (cechSucc n i)) q, altD F (fun i => U 0 ⊓ U (cechSucc n i)) q h = (fun (τ : {τ : Fin (q + 1 + 1) → Fin n // StrictMono τ}) => (F.map (homOfLE (consLE U τ)).op).hom (c (consSigma τ)) - (F.map (homOfLE (linkLE U τ)).op).hom (b' τ)) → ∀ σ : {σ : Fin (q + 3) → Fin (n + 1) // StrictMono σ}, σ.1 0 = 0 → altD F U (q + 1) (cechGlueB F U b' h) σ = c σ
  := @N16.cech_glue_start
namespace N17
theorem cech_glue_avoid : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (n q : ℕ) (U : Fin (n + 1) → Opens M) (c : AltCochain F U (q + 2)) (b' : AltCochain F (U ∘ cechSucc n) (q + 1)), altD F (U ∘ cechSucc n) (q + 1) b' = AltCochain.restrict F U (cechSucc n) c → ∀ h : AltCochain F (fun i => U 0 ⊓ U (cechSucc n i)) q, altD F (fun i => U 0 ⊓ U (cechSucc n i)) q h = (fun (τ : {τ : Fin (q + 1 + 1) → Fin n // StrictMono τ}) => (F.map (homOfLE (consLE U τ)).op).hom (c (consSigma τ)) - (F.map (homOfLE (linkLE U τ)).op).hom (b' τ)) → ∀ σ : {σ : Fin (q + 3) → Fin (n + 1) // StrictMono σ}, σ.1 0 ≠ 0 → altD F U (q + 1) (cechGlueB F U b' h) σ = c σ := by
  intro M F n q U c b' hb' h hh σ h0
  have hne : ∀ j, σ.1 j ≠ 0 := fun j hj => h0 (Fin.le_zero_iff.mp (hj ▸ σ.2.monotone (Fin.zero_le j)))
  obtain ⟨τ, rfl⟩ : ∃ τ : {τ : Fin (q + 3) → Fin n // StrictMono τ}, σ = ⟨cechSucc n ∘ τ.1, (cechSucc n).strictMono.comp τ.2⟩ :=
    ⟨cechHeadTail σ h0, Subtype.ext (funext fun j => (Fin.succ_pred (σ.1 j) (hne j)).symm)⟩
  have hc : c ⟨cechSucc n ∘ τ.1, (cechSucc n).strictMono.comp τ.2⟩ = altD F (U ∘ cechSucc n) (q + 1) b' τ := (congrFun hb' τ).symm
  have B_val : ∀ (s : {s : Fin (q + 2) → Fin (n + 1) // StrictMono s}) (ρ : {ρ : Fin (q + 2) → Fin n // StrictMono ρ}) (hs : s.1 = cechSucc n ∘ ρ.1) (hle : inter U s.1 ≤ inter (U ∘ cechSucc n) ρ.1), cechGlueB F U b' h s = (F.map (homOfLE hle).op).hom (b' ρ) := by
    intro s ρ hs hle
    obtain rfl : s = ⟨cechSucc n ∘ ρ.1, (cechSucc n).strictMono.comp ρ.2⟩ := Subtype.ext hs
    unfold cechGlueB
    dsimp only
    rw [dif_neg]
    · rfl
    · exact Fin.succ_ne_zero _
  rw [hc]
  unfold altD
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [B_val ⟨(cechSucc n ∘ τ.1) ∘ k.succAbove, ((cechSucc n).strictMono.comp τ.2).comp (Fin.strictMono_succAbove k)⟩ ⟨τ.1 ∘ k.succAbove, τ.2.comp (Fin.strictMono_succAbove k)⟩ rfl (le_refl _)]
  change (F.map _ ≫ F.map _).hom _ = _
  rw [← F.map_comp]
  rfl
end N17
theorem cech_glue_avoid : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (n q : ℕ) (U : Fin (n + 1) → Opens M) (c : AltCochain F U (q + 2)) (b' : AltCochain F (U ∘ cechSucc n) (q + 1)), altD F (U ∘ cechSucc n) (q + 1) b' = AltCochain.restrict F U (cechSucc n) c → ∀ h : AltCochain F (fun i => U 0 ⊓ U (cechSucc n i)) q, altD F (fun i => U 0 ⊓ U (cechSucc n i)) q h = (fun (τ : {τ : Fin (q + 1 + 1) → Fin n // StrictMono τ}) => (F.map (homOfLE (consLE U τ)).op).hom (c (consSigma τ)) - (F.map (homOfLE (linkLE U τ)).op).hom (b' τ)) → ∀ σ : {σ : Fin (q + 3) → Fin (n + 1) // StrictMono σ}, σ.1 0 ≠ 0 → altD F U (q + 1) (cechGlueB F U b' h) σ = c σ
  := @N17.cech_glue_avoid
namespace N13






theorem cech_glue : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (n q : ℕ) (U : Fin (n + 1) → Opens M) (c : AltCochain F U (q + 2)) (b' : AltCochain F (U ∘ cechSucc n) (q + 1)), altD F (U ∘ cechSucc n) (q + 1) b' = AltCochain.restrict F U (cechSucc n) c → ∀ h : AltCochain F (fun i => U 0 ⊓ U (cechSucc n i)) q, altD F (fun i => U 0 ⊓ U (cechSucc n i)) q h = (fun (τ : {τ : Fin (q + 1 + 1) → Fin n // StrictMono τ}) => (F.map (homOfLE (consLE U τ)).op).hom (c (consSigma τ)) - (F.map (homOfLE (linkLE U τ)).op).hom (b' τ)) → ∃ b : AltCochain F U (q + 1), altD F U (q + 1) b = c := by
  intro M F n q U c b' hb' h hh
  refine ⟨cechGlueB F U b' h, ?_⟩
  funext σ
  by_cases h0 : σ.1 0 = 0
  · exact cech_glue_start M F n q U c b' hb' h hh σ h0
  · exact cech_glue_avoid M F n q U c b' hb' h hh σ h0
end N13
theorem cech_glue : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) (n q : ℕ) (U : Fin (n + 1) → Opens M) (c : AltCochain F U (q + 2)) (b' : AltCochain F (U ∘ cechSucc n) (q + 1)), altD F (U ∘ cechSucc n) (q + 1) b' = AltCochain.restrict F U (cechSucc n) c → ∀ h : AltCochain F (fun i => U 0 ⊓ U (cechSucc n i)) q, altD F (fun i => U 0 ⊓ U (cechSucc n i)) q h = (fun (τ : {τ : Fin (q + 1 + 1) → Fin n // StrictMono τ}) => (F.map (homOfLE (consLE U τ)).op).hom (c (consSigma τ)) - (F.map (homOfLE (linkLE U τ)).op).hom (b' τ)) → ∃ b : AltCochain F U (q + 1), altD F U (q + 1) b = c
  := @N13.cech_glue
namespace N3









theorem cech_all_degrees : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M), (∀ (n : ℕ) (V : Fin n → Opens M) (c : AltCochain F V 1), altD F V 1 c = 0 → ∃ b : AltCochain F V 0, altD F V 0 b = c) → ∀ (n q : ℕ) (U : Fin n → Opens M) (c : AltCochain F U (q + 1)), altD F U (q + 1) c = 0 → ∃ b : AltCochain F U q, altD F U q b = c := by
  intro M F H1 n
  induction n with
  | zero =>
    intro q U c _
    exact ⟨0, funext fun σ => (σ.1 0).elim0⟩
  | succ n ih =>
    intro q U c hc
    cases q with
    | zero => exact H1 (n + 1) U c hc
    | succ p =>
      have hcT : altD F (U ∘ cechSucc n) (p + 1 + 1) (AltCochain.restrict F U (cechSucc n) c) = 0 := by
        have hr := cech_restrict_altD_fin M F (n + 1) n U (cechSucc n) (p + 1 + 1) c
        rw [hc] at hr
        exact hr.trans (funext fun σ => rfl)
      obtain ⟨b', hb'⟩ := ih (p + 1) (U ∘ cechSucc n) (AltCochain.restrict F U (cechSucc n) c) hcT
      obtain ⟨h, hh⟩ := ih p _ _ (cech_link_cocycle M F n p U c hc b' hb')
      obtain ⟨b, hb⟩ := cech_glue M F n p U c b' hb' h hh
      exact ⟨b, hb⟩
end N3
theorem cech_all_degrees : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M), (∀ (n : ℕ) (V : Fin n → Opens M) (c : AltCochain F V 1), altD F V 1 c = 0 → ∃ b : AltCochain F V 0, altD F V 0 b = c) → ∀ (n q : ℕ) (U : Fin n → Opens M) (c : AltCochain F U (q + 1)), altD F U (q + 1) c = 0 → ∃ b : AltCochain F U q, altD F U q b = c
  := @N3.cech_all_degrees
namespace N5
theorem n5_aug_altD {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (V' : Opens M) (s : F.obj (op V')) :
    altD F (fun k => V' ⊓ V k) 0 (fun σ => (F.map (homOfLE (inter_inf_le_self V σ.1 V')).op).hom s) = 0 := by
  funext τ
  have e : ∀ j : Fin (0 + 2), (F.map (homOfLE (inter_le (fun k => V' ⊓ V k) τ.1 j)).op).hom ((F.map (homOfLE (inter_inf_le_self V (τ.1 ∘ j.succAbove) V')).op).hom s) = (F.map (homOfLE (inter_inf_le_self V τ.1 V')).op).hom s := fun j => by
    change (F.map _ ≫ F.map _).hom s = _
    rw [← F.map_comp]
    rfl
  simp only [altD, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Pi.zero_apply, e]
  norm_num
  rfl

theorem n5_aug_D0 {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (V' : Opens M) (s : F.obj (op V')) :
    (cechD0 F V).app (op V') ((cechAug F V).app (op V') s) = 0 := by
  apply Subtype.ext
  exact n5_aug_altD F V V' s

theorem cech_eps_delta_zero : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (W : Opens M) {n : ℕ} (V : Fin n → Opens M), cechEps W I V ≫ cechDelta W I V = 0 := by
  intro M I W n V
  apply Sheaf.hom_ext
  ext U z
  exact n5_aug_D0 I.1 V (W.isOpenEmbedding.functor.obj U.unop) z
end N5
theorem cech_eps_delta_zero : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (W : Opens M) {n : ℕ} (V : Fin n → Opens M), cechEps W I V ≫ cechDelta W I V = 0
  := @N5.cech_eps_delta_zero
namespace N6
theorem cech_eps_mono : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (W : Opens M) {n : ℕ} (V : Fin n → Opens M), (⨆ k, V k) = W → Mono (cechEps W I V) := by
  intro M I W n V hW
  apply sheaf_mono_of_injective
  intro U a b hab
  set Ub : Opens M := W.isOpenEmbedding.functor.obj U.unop with hUb
  have hUW : Ub ≤ W := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hcov : Ub ≤ ⨆ k, Ub ⊓ V k := by
    rw [← inf_iSup_eq, hW]
    exact le_inf le_rfl hUW
  have hσ : ∀ k : Fin n, StrictMono (fun _ : Fin (0 + 1) => k) := fun k a b hab => absurd hab (by omega)
  have hsub : ∀ k : Fin n, Ub ⊓ V k ≤ inter (fun j => Ub ⊓ V j) (fun _ : Fin (0 + 1) => k) :=
    fun k => le_iInf fun _ => le_rfl
  have hloc : ∀ k : Fin n, I.1.map (homOfLE (inter_inf_le_self V (fun _ : Fin (0 + 1) => k) Ub)).op a
      = I.1.map (homOfLE (inter_inf_le_self V (fun _ : Fin (0 + 1) => k) Ub)).op b := by
    intro k
    have h := congrArg (fun x => x ⟨fun _ => k, hσ k⟩) hab
    exact h
  exact TopCat.Sheaf.eq_of_locally_eq' I (fun k : Fin n => inter (fun j => Ub ⊓ V j) (fun _ : Fin (0 + 1) => k))
    Ub (fun k => homOfLE (inter_inf_le_self V (fun _ : Fin (0 + 1) => k) Ub)) (hcov.trans (iSup_mono hsub))
    a b hloc
end N6
theorem cech_eps_mono : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (W : Opens M) {n : ℕ} (V : Fin n → Opens M), (⨆ k, V k) = W → Mono (cechEps W I V)
  := @N6.cech_eps_mono
namespace N7
theorem img_le {M : TopCat.{u}} (W : Opens M) (U : Opens ((Opens.toTopCat M).obj W)) :
    W.isOpenEmbedding.functor.obj U ≤ W := by
  rintro x ⟨y, _, rfl⟩
  exact y.2

theorem const_strictMono {n : ℕ} (a : Fin n) : StrictMono (fun _ : Fin 1 => a) :=
  fun i j h => absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)

theorem inter_const' {n : ℕ} {M : TopCat.{u}} (U : Fin n → Opens M) (a : Fin n) :
    inter U (fun _ : Fin 1 => a) = U a := by
  unfold inter
  exact le_antisymm (iInf_le _ 0) (le_iInf fun _ => le_rfl)

theorem cover_le {n : ℕ} {M : TopCat.{u}} (V : Fin n → Opens M) (U' : Opens M) (hU : U' ≤ ⨆ k, V k) :
    U' ≤ ⨆ a : Fin n, inter (fun k => U' ⊓ V k) (fun _ : Fin 1 => a) := by
  simp only [inter_const']
  have e2 : U' ⊓ ⨆ k, V k = U' := inf_eq_left.mpr hU
  have e : U' ⊓ ⨆ k, V k = ⨆ k, U' ⊓ V k := inf_iSup_eq _ _
  exact le_of_eq (e2.symm.trans e)

theorem ua_le {n : ℕ} {M : TopCat.{u}} (U : Fin n → Opens M) (a : Fin n) :
    inter U (fun _ : Fin 1 => a) ≤ U a := (inter_const' U a).le

theorem le_ua {n : ℕ} {M : TopCat.{u}} (U : Fin n → Opens M) (a : Fin n) :
    U a ≤ inter U (fun _ : Fin 1 => a) := (inter_const' U a).ge

theorem res_comp {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (A B C : Opens M)
    (hAB : A ≤ B) (hBC : B ≤ C) (x : I.1.obj (op C)) :
    (I.1.map (homOfLE hAB).op).hom ((I.1.map (homOfLE hBC).op).hom x) =
      (I.1.map (homOfLE (hAB.trans hBC)).op).hom x := by
  change (I.1.map (homOfLE hBC).op ≫ I.1.map (homOfLE hAB).op).hom x = _
  rw [← I.1.map_comp]
  rfl

theorem sec_key {n : ℕ} {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (U : Fin n → Opens M)
    (y : AltCochain I.1 U 0) (T : Opens M) (g c : Fin 1 → Fin n) (hg : StrictMono g) (hc : StrictMono c)
    (hgc : g = c) (h₁ : T ≤ inter U g) (h₂ : T ≤ inter U c) :
    (I.1.map (homOfLE h₁).op).hom (y ⟨g, hg⟩) = (I.1.map (homOfLE h₂).op).hom (y ⟨c, hc⟩) := by
  subst hgc
  rfl

theorem pair_comp {n : ℕ} {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (U' : Opens M)
    (V : Fin n → Opens M) (y : AltCochain I.1 (fun k => U' ⊓ V k) 0)
    (hy : altD I.1 (fun k => U' ⊓ V k) 0 y = 0) (a b : Fin n) (hab : a < b) (X : Opens M)
    (h1 : X ≤ inter (fun k => U' ⊓ V k) (fun _ : Fin 1 => a))
    (h2 : X ≤ inter (fun k => U' ⊓ V k) (fun _ : Fin 1 => b))
    (hXT : X ≤ inter (fun k => U' ⊓ V k) ![a, b])
    (hTX : inter (fun k => U' ⊓ V k) ![a, b] ≤ X) :
    (I.1.map (homOfLE h1).op).hom (y ⟨fun _ => a, const_strictMono a⟩) =
      (I.1.map (homOfLE h2).op).hom (y ⟨fun _ => b, const_strictMono b⟩) := by
  have hτ : StrictMono ![a, b] := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i
    simpa using hab
  have hexp : (I.1.map (homOfLE (inter_le (fun k => U' ⊓ V k) ![a, b] 0)).op).hom
      (y ⟨![a, b] ∘ Fin.succAbove 0, hτ.comp (Fin.strictMono_succAbove 0)⟩) +
      -(I.1.map (homOfLE (inter_le (fun k => U' ⊓ V k) ![a, b] 1)).op).hom
      (y ⟨![a, b] ∘ Fin.succAbove 1, hτ.comp (Fin.strictMono_succAbove 1)⟩) = 0 := by
    have h := congrArg (fun c => c ⟨![a, b], hτ⟩) hy
    simp only [altD, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_succ, Fin.val_zero,
      zero_add, pow_zero, pow_one, one_smul, neg_smul] at h
    exact h
  have h2c := add_neg_eq_zero.mp hexp
  have eA : ![a, b] ∘ Fin.succAbove 1 = fun _ : Fin 1 => a := by
    funext i; fin_cases i; rfl
  have eB : ![a, b] ∘ Fin.succAbove 0 = fun _ : Fin 1 => b := by
    funext i; fin_cases i; rfl
  have s1 := sec_key I (fun k => U' ⊓ V k) y _ _ _ (hτ.comp (Fin.strictMono_succAbove 1))
    (const_strictMono a) eA (inter_le _ ![a, b] 1) (hTX.trans h1)
  have s0 := sec_key I (fun k => U' ⊓ V k) y _ _ _ (hτ.comp (Fin.strictMono_succAbove 0))
    (const_strictMono b) eB (inter_le _ ![a, b] 0) (hTX.trans h2)
  have chainA := s1.symm.trans (h2c.symm.trans s0)
  refine TopCat.Sheaf.eq_of_locally_eq' I (fun _ : Unit => inter (fun k => U' ⊓ V k) ![a, b]) X
    (fun _ => homOfLE hTX) (hXT.trans (le_iSup (fun _ : Unit => inter (fun k => U' ⊓ V k) ![a, b]) ())) _ _ ?_
  intro _
  exact (res_comp I _ _ _ hTX h1 _).trans (chainA.trans (res_comp I _ _ _ hTX h2 _).symm)

theorem eps_inj_aux {n : ℕ} {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (V : Fin n → Opens M)
    (U' : Opens M) (hU : U' ≤ ⨆ k, V k) :
    Function.Injective (fun s : I.1.obj (op U') => ((cechAug I.1 V).app (op U')).hom s) := by
  intro s t hst
  have hst' : ((cechAug I.1 V).app (op U')).hom s = ((cechAug I.1 V).app (op U')).hom t := hst
  refine TopCat.Sheaf.eq_of_locally_eq' I (fun a : Fin n => inter (fun k => U' ⊓ V k) (fun _ : Fin 1 => a))
    U' (fun a => homOfLE (inter_inf_le_self V (fun _ : Fin 1 => a) U')) (cover_le V U' hU) s t ?_
  intro a
  exact congrFun hst' ⟨fun _ => a, const_strictMono a⟩

theorem eps_surj_aux {n : ℕ} {M : TopCat.{u}} (I : TopCat.Sheaf AddCommGrpCat.{u} M) (V : Fin n → Opens M)
    (U' : Opens M) (hU : U' ≤ ⨆ k, V k)
    (y : AltCochain I.1 (fun k => U' ⊓ V k) 0) (hy : altD I.1 (fun k => U' ⊓ V k) 0 y = 0) :
    ∃ s : I.1.obj (op U'), ((cechAug I.1 V).app (op U')).hom s = y := by
  let Ua : Fin n → Opens M := fun a => inter (fun k => U' ⊓ V k) (fun _ : Fin 1 => a)
  let sec : ∀ a : Fin n, I.1.obj (op (Ua a)) := fun a => y ⟨fun _ => a, const_strictMono a⟩
  have hcompat : ∀ a b : Fin n,
      (I.1.map (homOfLE (inf_le_left : Ua a ⊓ Ua b ≤ Ua a)).op).hom (sec a) =
        (I.1.map (homOfLE (inf_le_right : Ua a ⊓ Ua b ≤ Ua b)).op).hom (sec b) := by
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · exact pair_comp I U' V y hy a b h (Ua a ⊓ Ua b) inf_le_left inf_le_right
        (le_iInf fun k => by
          fin_cases k
          exacts [inf_le_left.trans (ua_le (fun k => U' ⊓ V k) a), inf_le_right.trans (ua_le (fun k => U' ⊓ V k) b)])
        (le_inf ((iInf_le _ 0).trans (le_ua (fun k => U' ⊓ V k) a))
          ((iInf_le _ 1).trans (le_ua (fun k => U' ⊓ V k) b)))
    · rfl
    · exact (pair_comp I U' V y hy b a h (Ua a ⊓ Ua b) inf_le_right inf_le_left
        (le_iInf fun k => by
          fin_cases k
          exacts [inf_le_right.trans (ua_le (fun k => U' ⊓ V k) b), inf_le_left.trans (ua_le (fun k => U' ⊓ V k) a)])
        (le_inf ((iInf_le _ 1).trans (le_ua (fun k => U' ⊓ V k) a))
          ((iInf_le _ 0).trans (le_ua (fun k => U' ⊓ V k) b)))).symm
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' I Ua U'
    (fun a => homOfLE (inter_inf_le_self V (fun _ : Fin 1 => a) U')) (cover_le V U' hU) sec hcompat
  refine ⟨s, ?_⟩
  funext σ
  obtain ⟨g, hg⟩ := σ
  have claim : ∀ (g' : Fin 1 → Fin n) (hg' : StrictMono g') (a : Fin n) (hga : g' = fun _ => a)
      (h : inter (fun k => U' ⊓ V k) g' ≤ U'), (I.1.map (homOfLE h).op).hom s = y ⟨g', hg'⟩ := by
    rintro g' hg' a rfl h
    exact hs a
  exact claim g hg (g 0) (funext fun i => congrArg g (Fin.fin_one_eq_zero i)) (inter_inf_le_self V g U')

theorem cech_eps_delta_exact : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (W : Opens M) {n : ℕ} (V : Fin n → Opens M), (⨆ k, V k) = W → ∀ (h : cechEps W I V ≫ cechDelta W I V = 0), (ShortComplex.mk (cechEps W I V) (cechDelta W I V) h).Exact := by
  intro M I W n V hW h
  have hsub : ∀ U : (Opens ((Opens.toTopCat M).obj W))ᵒᵖ, W.isOpenEmbedding.functor.obj U.unop ≤ ⨆ k, V k :=
    fun U => by
      rw [hW]
      exact img_le W U.unop
  refine sheaf_exact_of_sections (cechEps W I V) (cechDelta W I V) h
    (fun U => eps_inj_aux I V _ (hsub U)) (fun U y hy => ?_)
  obtain ⟨s, hs⟩ := eps_surj_aux I V _ (hsub U) y (congrArg Subtype.val hy)
  exact ⟨s, hs⟩
end N7
theorem cech_eps_delta_exact : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (W : Opens M) {n : ℕ} (V : Fin n → Opens M), (⨆ k, V k) = W → ∀ (h : cechEps W I V ≫ cechDelta W I V = 0), (ShortComplex.mk (cechEps W I V) (cechDelta W I V) h).Exact
  := @N7.cech_eps_delta_exact
namespace N8
section DeltaEpi
variable {M : TopCat.{u}}

theorem pairA_le (Ub : Opens M) {n : ℕ} (V : Fin n → Opens M) (x y : Fin n) :
    Ub ⊓ V x ⊓ V y ≤ inter (fun k => Ub ⊓ V k) ![x, y] := by
  refine le_iInf fun k => ?_
  fin_cases k
  · exact le_inf (le_trans inf_le_left inf_le_left) (le_trans inf_le_left inf_le_right)
  · exact le_inf (le_trans inf_le_left inf_le_left) inf_le_right

theorem pairB_le (Ub : Opens M) {n : ℕ} (V : Fin n → Opens M) (x y : Fin n) :
    Ub ⊓ V x ⊓ V y ≤ inter (fun k => Ub ⊓ V k) ![y, x] := by
  refine le_iInf fun k => ?_
  fin_cases k
  · exact le_inf (le_trans inf_le_left inf_le_left) inf_le_right
  · exact le_inf (le_trans inf_le_left inf_le_left) (le_trans inf_le_left inf_le_right)

theorem strictMono_pair {n : ℕ} {x y : Fin n} (h : x < y) : StrictMono ![x, y] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

def Zp {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) (x y : Fin n) : F.obj (op (Ub ⊓ V x ⊓ V y)) :=
  if h : x < y then (F.map (homOfLE (pairA_le Ub V x y)).op).hom (z ⟨![x, y], strictMono_pair h⟩)
  else if h' : y < x then -(F.map (homOfLE (pairB_le Ub V x y)).op).hom (z ⟨![y, x], strictMono_pair h'⟩)
  else 0

theorem rs_comp {F : TopCat.Presheaf AddCommGrpCat.{u} M} {A B C : Opens M} (h1 : A ≤ B) (h2 : B ≤ C)
    (s : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom s) = (F.map (homOfLE (h1.trans h2)).op).hom s := by
  change (F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op).hom s = _
  rw [← F.map_comp]; rfl

theorem res_congr {F : TopCat.Presheaf AddCommGrpCat.{u} M} {ι : Type v} [LinearOrder ι] {U : ι → Opens M}
    (z : AltCochain F U 1) {f g : Fin 2 → ι} (hf : StrictMono f) (hg : StrictMono g) (h : f = g)
    {T : Opens M} (hTf : T ≤ inter U f) (hTg : T ≤ inter U g) :
    (F.map (homOfLE hTf).op).hom (z ⟨f, hf⟩) = (F.map (homOfLE hTg).op).hom (z ⟨g, hg⟩) := by
  subst h; rfl



theorem le_inter_pair {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M} {T : Opens M} {a b : Fin n}
    (ha : T ≤ Ub ⊓ V a) (hb : T ≤ Ub ⊓ V b) : T ≤ inter (fun k => Ub ⊓ V k) ![a, b] := by
  refine le_iInf fun k => ?_
  fin_cases k
  · exact ha
  · exact hb

theorem le_inter_triple {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M} {T : Opens M} {a b c : Fin n}
    (ha : T ≤ Ub ⊓ V a) (hb : T ≤ Ub ⊓ V b) (hc : T ≤ Ub ⊓ V c) :
    T ≤ inter (fun k => Ub ⊓ V k) ![a, b, c] := by
  refine le_iInf fun k => ?_
  fin_cases k
  · exact ha
  · exact hb
  · exact hc

theorem grp_helper {G : Type*} [AddCommGroup G] {A B C : G} (h : A + (-B + C) = 0) : A - B + C = 0 := by
  rwa [show A - B + C = A + (-B + C) by abel]

theorem three_term {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) (hz : altD F (fun k => Ub ⊓ V k) 1 z = 0)
    {p q r : Fin n} (hpq : p < q) (hqr : q < r) {T : Opens M}
    (hp : T ≤ Ub ⊓ V p) (hq : T ≤ Ub ⊓ V q) (hr : T ≤ Ub ⊓ V r) :
    (F.map (homOfLE (le_inter_pair hq hr)).op).hom (z ⟨![q, r], strictMono_pair hqr⟩)
      - (F.map (homOfLE (le_inter_pair hp hr)).op).hom (z ⟨![p, r], strictMono_pair (hpq.trans hqr)⟩)
      + (F.map (homOfLE (le_inter_pair hp hq)).op).hom (z ⟨![p, q], strictMono_pair hpq⟩) = 0 := by
  have hpr := hpq.trans hqr
  have hT : T ≤ inter (fun k => Ub ⊓ V k) ![p, q, r] := le_inter_triple hp hq hr
  have hsm : StrictMono ![p, q, r] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h := congrArg (fun c => (F.map (homOfLE hT).op).hom (c ⟨![p, q, r], hsm⟩)) hz
  simp only [altD, Fin.sum_univ_succ, Fin.sum_univ_zero, map_add, map_zsmul, add_zero] at h
  simp only [rs_comp] at h
  have h0 : ((0 : AltCochain F (fun k => Ub ⊓ V k) (1 + 1)) ⟨![p, q, r], hsm⟩) = 0 := rfl
  rw [h0, map_zero] at h
  have f0 : (![p, q, r] ∘ Fin.succAbove (0 : Fin 3)) = ![q, r] := by funext i; fin_cases i <;> rfl
  have f1 : (![p, q, r] ∘ (Fin.succ 0).succAbove) = ![p, r] := by funext i; fin_cases i <;> rfl
  have f2 : (![p, q, r] ∘ (Fin.succ 0).succ.succAbove) = ![p, q] := by funext i; fin_cases i <;> rfl
  have e0 := res_congr z (hsm.comp (Fin.strictMono_succAbove (0 : Fin 3))) (strictMono_pair hqr) f0
    (hT.trans (inter_le _ _ (0 : Fin 3))) (le_inter_pair hq hr)
  have e1 := res_congr z (hsm.comp (Fin.strictMono_succAbove (Fin.succ 0))) (strictMono_pair hpr) f1
    (hT.trans (inter_le _ _ (Fin.succ 0))) (le_inter_pair hp hr)
  have e2 := res_congr z (hsm.comp (Fin.strictMono_succAbove (Fin.succ 0).succ)) (strictMono_pair hpq) f2
    (hT.trans (inter_le _ _ (Fin.succ 0).succ)) (le_inter_pair hp hq)
  rw [e0, e1, e2] at h
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, pow_one, one_smul, neg_one_smul, neg_one_sq,
    Nat.reduceAdd, zero_add] at h
  exact grp_helper h



theorem Zp_lt {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) {x y : Fin n} (h : x < y) :
    Zp z x y = (F.map (homOfLE (pairA_le Ub V x y)).op).hom (z ⟨![x, y], strictMono_pair h⟩) := by
  unfold Zp; rw [dif_pos h]

theorem Zp_gt {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) {x y : Fin n} (h : y < x) :
    Zp z x y = -(F.map (homOfLE (pairB_le Ub V x y)).op).hom (z ⟨![y, x], strictMono_pair h⟩) := by
  unfold Zp; rw [dif_neg (lt_asymm h), dif_pos h]

theorem Zp_self {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) (x : Fin n) : Zp z x x = 0 := by
  unfold Zp; rw [dif_neg (lt_irrefl x), dif_neg (lt_irrefl x)]

/-- The value of the cocycle on the ordered pair `(x, y)`, restricted to `T`. -/
def Rz {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) {T : Opens M} {x y : Fin n}
    (hx : T ≤ Ub ⊓ V x) (hy : T ≤ Ub ⊓ V y) : F.obj (op T) :=
  (F.map (homOfLE (le_inf hx (le_trans hy inf_le_right))).op).hom (Zp z x y)

theorem Rz_lt {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) {T : Opens M} {x y : Fin n} (h : x < y)
    (hx : T ≤ Ub ⊓ V x) (hy : T ≤ Ub ⊓ V y) :
    Rz z hx hy = (F.map (homOfLE (le_inter_pair hx hy)).op).hom (z ⟨![x, y], strictMono_pair h⟩) := by
  unfold Rz; rw [Zp_lt z h, rs_comp]

theorem Rz_self {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) {T : Opens M} {x : Fin n} (hx : T ≤ Ub ⊓ V x) :
    Rz z hx hx = 0 := by
  unfold Rz; rw [Zp_self, map_zero]

theorem Rz_swap {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) {T : Opens M} {x y : Fin n}
    (hx : T ≤ Ub ⊓ V x) (hy : T ≤ Ub ⊓ V y) : Rz z hy hx = -Rz z hx hy := by
  rcases lt_trichotomy x y with h | rfl | h
  · unfold Rz
    rw [Zp_gt z h, Zp_lt z h, map_neg, rs_comp, rs_comp]
  · rw [Rz_self, neg_zero]
  · unfold Rz
    rw [Zp_lt z h, Zp_gt z h, map_neg, rs_comp, rs_comp, neg_neg]

theorem three_Rz {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) (hz : altD F (fun k => Ub ⊓ V k) 1 z = 0)
    {p q r : Fin n} (hpq : p < q) (hqr : q < r) {T : Opens M}
    (hp : T ≤ Ub ⊓ V p) (hq : T ≤ Ub ⊓ V q) (hr : T ≤ Ub ⊓ V r) :
    Rz z hq hr - Rz z hp hr + Rz z hp hq = 0 := by
  rw [Rz_lt z hqr hq hr, Rz_lt z (hpq.trans hqr) hp hr, Rz_lt z hpq hp hq]
  exact three_term z hz hpq hqr hp hq hr

theorem Rz_key {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) (hz : altD F (fun k => Ub ⊓ V k) 1 z = 0)
    {x w a : Fin n} (hxw : x < w) {T : Opens M}
    (ha : T ≤ Ub ⊓ V a) (hx : T ≤ Ub ⊓ V x) (hw : T ≤ Ub ⊓ V w) :
    Rz z ha hw = Rz z ha hx + Rz z hx hw := by
  rcases lt_trichotomy a x with hax | rfl | hax
  · have h := three_Rz z hz hax hxw ha hx hw
    have h2 : Rz z ha hw - (Rz z ha hx + Rz z hx hw)
        = -(Rz z hx hw - Rz z ha hw + Rz z ha hx) := by abel
    rw [← sub_eq_zero, h2, h, neg_zero]
  · rw [Rz_self, zero_add]
  · rcases lt_trichotomy a w with haw | rfl | haw
    · have h := three_Rz z hz hax haw hx ha hw
      have h2 : Rz z ha hw - (Rz z ha hx + Rz z hx hw)
          = Rz z ha hw - Rz z hx hw + Rz z hx ha := by rw [Rz_swap z ha hx]; abel
      rw [← sub_eq_zero, h2, h]
    · rw [Rz_self, Rz_swap z hx hw, neg_add_cancel]
    · have h := three_Rz z hz hxw haw hx hw ha
      have h2 : Rz z ha hw - (Rz z ha hx + Rz z hx hw)
          = -(Rz z hw ha - Rz z hx ha + Rz z hx hw) := by
        rw [Rz_swap z ha hw, Rz_swap z ha hx]; abel
      rw [← sub_eq_zero, h2, h, neg_zero]



theorem inter_le_pt {Uc : Opens M} {n : ℕ} {V : Fin n → Opens M} {m : ℕ} (σ : Fin (m + 1) → Fin n) (j : Fin (m + 1)) :
    inter (fun k => Uc ⊓ V k) σ ≤ Uc ⊓ V (σ j) := by
  unfold inter; exact iInf_le _ j

/-- The 0-cochain `y^a` with components `y^a_γ := z_{aγ}`, restricted to `Uc`. -/
def ycoch {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) (a : Fin n) {Uc : Opens M} (hUcVa : Uc ≤ Ub ⊓ V a) :
    AltCochain F (fun k => Uc ⊓ V k) 0 :=
  fun σ => (F.map (homOfLE ((inter_le_pt σ.1 0).trans (inf_le_inf_right (V (σ.1 0)) hUcVa))).op).hom
    (Zp z a (σ.1 0))

theorem altD_ycoch {F : TopCat.Presheaf AddCommGrpCat.{u} M} {Ub : Opens M} {n : ℕ} {V : Fin n → Opens M}
    (z : AltCochain F (fun k => Ub ⊓ V k) 1) (hz : altD F (fun k => Ub ⊓ V k) 1 z = 0)
    {Uc : Opens M} (hUcUb : Uc ≤ Ub) (a : Fin n) (hUcVa : Uc ≤ Ub ⊓ V a) :
    altD F (fun k => Uc ⊓ V k) 0 (ycoch z a hUcVa) = cochainRes F V 1 hUcUb z := by
  funext σ
  obtain ⟨σf, hσ⟩ := σ
  have hxw : σf 0 < σf 1 := hσ (by decide)
  have hσe : σf = ![σf 0, σf 1] := by funext i; fin_cases i <;> rfl
  have hQx : inter (fun k => Uc ⊓ V k) σf ≤ Ub ⊓ V (σf 0) :=
    (inter_le_pt σf 0).trans (le_inf (inf_le_left.trans hUcUb) inf_le_right)
  have hQw : inter (fun k => Uc ⊓ V k) σf ≤ Ub ⊓ V (σf 1) :=
    (inter_le_pt σf 1).trans (le_inf (inf_le_left.trans hUcUb) inf_le_right)
  have hQa : inter (fun k => Uc ⊓ V k) σf ≤ Ub ⊓ V a :=
    (inter_le_pt σf 0).trans (inf_le_left.trans hUcVa)
  have key := Rz_key z hz hxw hQa hQx hQw
  have hR : (F.map (homOfLE (inter_inf_mono V σf hUcUb)).op).hom (z ⟨σf, hσ⟩) = Rz z hQx hQw := by
    rw [Rz_lt z hxw hQx hQw]
    exact res_congr z hσ (strictMono_pair hxw) hσe (inter_inf_mono V σf hUcUb) (le_inter_pair hQx hQw)
  have hT0 : (F.map (homOfLE (inter_le (fun k => Uc ⊓ V k) σf 0)).op).hom
      (ycoch z a hUcVa ⟨σf ∘ Fin.succAbove 0, hσ.comp (Fin.strictMono_succAbove 0)⟩) = Rz z hQa hQw := by
    unfold ycoch Rz
    rw [rs_comp]
    rfl
  have hT1 : (F.map (homOfLE (inter_le (fun k => Uc ⊓ V k) σf (Fin.succ 0))).op).hom
      (ycoch z a hUcVa ⟨σf ∘ (Fin.succ 0).succAbove, hσ.comp (Fin.strictMono_succAbove (Fin.succ 0))⟩)
      = Rz z hQa hQx := by
    unfold ycoch Rz
    rw [rs_comp]
    rfl
  unfold altD
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rw [cochainRes_apply, hT0, hT1, hR, key]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, pow_one, one_smul, neg_one_smul, neg_one_sq,
    Nat.reduceAdd, zero_add]
  abel

theorem mem_fun {M : TopCat.{u}} {W : Opens M} (O : Opens W) (t : M) :
    t ∈ W.isOpenEmbedding.functor.obj O ↔ ∃ s : W, s ∈ O ∧ s.1 = t := Iff.rfl

theorem mem_fun' {M : TopCat.{u}} {W : Opens M} (O : Opens W) (s : W) :
    s.1 ∈ W.isOpenEmbedding.functor.obj O ↔ s ∈ O := by
  rw [mem_fun]
  constructor
  · rintro ⟨s', hs', e⟩
    have : s' = s := Subtype.ext e
    rw [this] at hs'
    exact hs'
  · intro hs
    exact ⟨s, hs, rfl⟩

end DeltaEpi

theorem cech_delta_epi : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (W : Opens M) {n : ℕ} (V : Fin n → Opens M), (⨆ k, V k) = W → Epi (cechDelta W I V) := by
  intro M I W n V hW
  apply sheaf_epi_of_locally_surjective
  intro U z x hx
  have hxW : (x.1 : M) ∈ ⨆ k, V k := by rw [hW]; exact x.2
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hxW
  let Ub : Opens M := W.isOpenEmbedding.functor.obj U
  let Vsub : Opens W := (Opens.comap (⟨Subtype.val, continuous_subtype_val⟩ : C(W, M))) (Ub ⊓ V a)
  let Uc : Opens M := W.isOpenEmbedding.functor.obj Vsub
  have hUcUb : Uc ≤ Ub := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := (mem_fun Vsub t).mp ht
    exact hs.1
  have hUcVa : Uc ≤ Ub ⊓ V a := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := (mem_fun Vsub t).mp ht
    exact hs
  have hVsubU : Vsub ≤ U := by
    intro s hs
    exact (mem_fun' U s).mp hs.1
  have hxVsub : x ∈ Vsub := ⟨(mem_fun' U x).mpr hx, ha⟩
  have hz : altD I.1 (fun k => Ub ⊓ V k) 1 z.1 = 0 := AddMonoidHom.mem_ker.mp z.2
  refine ⟨Vsub, hVsubU, hxVsub, ycoch z.1 a hUcVa, ?_⟩
  apply Subtype.ext
  exact altD_ycoch z.1 hz hUcUb a hUcVa
end N8
theorem cech_delta_epi : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (W : Opens M) {n : ℕ} (V : Fin n → Opens M), (⨆ k, V k) = W → Epi (cechDelta W I V)
  := @N8.cech_delta_epi
namespace N9
theorem cech_family_top : ∀ (M : TopCat.{u}) (W : Opens M) {n : ℕ} (V : Fin n → Opens M), (⨆ k, V k) = W → (fun k => (W.isOpenEmbedding.functor.obj ⊤) ⊓ V k) = V := by
  intro M W n V hW
  have hT : W.isOpenEmbedding.functor.obj ⊤ = W := by
    ext x
    simp only [Topology.IsOpenEmbedding.functor, IsOpenMap.functor]
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
  funext k
  show W.isOpenEmbedding.functor.obj ⊤ ⊓ V k = V k
  rw [hT]
  apply inf_eq_right.mpr
  rw [← hW]
  exact le_iSup V k
end N9
theorem cech_family_top : ∀ (M : TopCat.{u}) (W : Opens M) {n : ℕ} (V : Fin n → Opens M), (⨆ k, V k) = W → (fun k => (W.isOpenEmbedding.functor.obj ⊤) ⊓ V k) = V
  := @N9.cech_family_top
namespace N10
theorem cech_H1_transport : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (U₁ U₂ : Fin n → Opens M), U₁ = U₂ → (∀ c : AltCochain F U₁ 1, altD F U₁ 1 c = 0 → ∃ b : AltCochain F U₁ 0, altD F U₁ 0 b = c) → ∀ c : AltCochain F U₂ 1, altD F U₂ 1 c = 0 → ∃ b : AltCochain F U₂ 0, altD F U₂ 0 b = c := by
  intro M F n U₁ U₂ h hP
  subst h
  exact hP
end N10
theorem cech_H1_transport : ∀ (M : TopCat.{u}) (F : TopCat.Presheaf AddCommGrpCat.{u} M) {n : ℕ} (U₁ U₂ : Fin n → Opens M), U₁ = U₂ → (∀ c : AltCochain F U₁ 1, altD F U₁ 1 c = 0 → ∃ b : AltCochain F U₁ 0, altD F U₁ 0 b = c) → ∀ c : AltCochain F U₂ 1, altD F U₂ 1 c = 0 → ∃ b : AltCochain F U₂ 0, altD F U₂ 0 b = c
  := @N10.cech_H1_transport
namespace N4


















theorem cech_H1_finite : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → ∀ (n : ℕ) (V : Fin n → Opens M) (c : AltCochain I.1 V 1), altD I.1 V 1 c = 0 → ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c := by
  intro M I hH n V c hc
  have hses : (ShortComplex.mk (cechEps (⨆ k, V k) I V) (cechDelta (⨆ k, V k) I V) (cech_eps_delta_zero M I (⨆ k, V k) V)).ShortExact :=
    ShortComplex.ShortExact.mk' (cech_eps_delta_exact M I (⨆ k, V k) V rfl (cech_eps_delta_zero M I (⨆ k, V k) V)) (cech_eps_mono M I (⨆ k, V k) V rfl) (cech_delta_epi M I (⨆ k, V k) V rfl)
  have hsurj := hH (⨆ k, V k) (restr (⨆ k, V k) (cechCSheaf I V 0)) (restr (⨆ k, V k) (cechZ1Sheaf I V)) (cechEps (⨆ k, V k) I V) (cechDelta (⨆ k, V k) I V) (cech_eps_delta_zero M I (⨆ k, V k) V) hses
  have hP : ∀ c' : AltCochain I.1 (fun k => ((⨆ k, V k).isOpenEmbedding.functor.obj ⊤) ⊓ V k) 1, altD I.1 (fun k => ((⨆ k, V k).isOpenEmbedding.functor.obj ⊤) ⊓ V k) 1 c' = 0 → ∃ b : AltCochain I.1 (fun k => ((⨆ k, V k).isOpenEmbedding.functor.obj ⊤) ⊓ V k) 0, altD I.1 (fun k => ((⨆ k, V k).isOpenEmbedding.functor.obj ⊤) ⊓ V k) 0 b = c' := by
    intro c' hc'
    obtain ⟨y, hy⟩ := hsurj ⟨c', hc'⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  exact cech_H1_transport M I.1 _ V (cech_family_top M (⨆ k, V k) V rfl) hP c hc
end N4
theorem cech_H1_finite : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → ∀ (n : ℕ) (V : Fin n → Opens M) (c : AltCochain I.1 V 1), altD I.1 V 1 c = 0 → ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c
  := @N4.cech_H1_finite
namespace N0












theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i) = ⊤ → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k)) = ⊤ ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c := by
  intro M hM I hH ι hι 𝔘 hcov p c hc
  obtain ⟨n, s, hs⟩ := cech_finite_subcover M 𝔘 hcov
  have hc' : altD I.1 (𝔘 ∘ s) (p + 1) (AltCochain.restrict I.1 𝔘 s c) = 0 := by
    rw [cech_restrict_altD M I.1 𝔘 s (p + 1) c, hc]
    funext σ
    rfl
  obtain ⟨b, hb⟩ := cech_all_degrees M I.1 (cech_H1_finite M I hH) n p (𝔘 ∘ s) (AltCochain.restrict I.1 𝔘 s c) hc'
  exact ⟨n, s, hs, b, hb⟩
end N0
theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F G : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) (q : F ⟶ G) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact → Function.Surjective (q.hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c
  := @N0.cech_acyclic_of_surjective_sections
#print axioms cech_acyclic_of_surjective_sections
