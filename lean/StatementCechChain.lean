import Mathlib

/-! Čech-chain target, version 3 (K3): the pinned statement with its preamble (the alternating Čech complex, restriction to an
    open subspace, the Čech 0-cochain sheaf, the augmentation, and two proved lemmas about it). Checked on AXLE (Lean 4.36.0 with Mathlib). -/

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

/-- The Čech 0-cochain presheaf of a finite family `V`: sections over `U` are `∏ₖ F(U ⊓ V k)`. -/
def cech0 (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := AddCommGrpCat.of (∀ k, F.obj (op (U.unop ⊓ V k)))
  map {U U'} f := AddCommGrpCat.ofHom (AddMonoidHom.pi fun k =>
    ((restrictPush F (V k)).map f).hom.comp (Pi.evalAddMonoidHom (fun k => F.obj (op (U.unop ⊓ V k))) k))
  map_id U := by
    refine AddCommGrpCat.ext fun s => funext fun k => ?_
    exact congrArg (fun φ => (ConcreteCategory.hom φ) (s k)) ((restrictPush F (V k)).map_id U)
  map_comp {U U' U''} f g := by
    refine AddCommGrpCat.ext fun s => funext fun k => ?_
    exact congrArg (fun φ => (ConcreteCategory.hom φ) (s k)) ((restrictPush F (V k)).map_comp f g)

/-- The projection of the 0-cochains to the `k`-th factor. -/
def cech0π (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) (k : Fin n) :
    cech0 F V ⟶ restrictPush F (V k) where
  app U := AddCommGrpCat.ofHom (Pi.evalAddMonoidHom _ k)
  naturality U U' f := by ext s; rfl

theorem cech0_isSheaf (F : TopCat.Sheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) : (cech0 F.1 V).IsSheaf := by
  let G : Discrete (Fin n) ⥤ TopCat.Presheaf AddCommGrpCat.{u} X := Discrete.functor fun k => restrictPush F.1 (V k)
  let c : Cone G := Fan.mk (cech0 F.1 V) (fun k => cech0π F.1 V k)
  have hc : IsLimit c := by
    apply evaluationJointlyReflectsLimits
    intro U
    exact
      { lift := fun s => AddCommGrpCat.ofHom (AddMonoidHom.pi fun k => (s.π.app ⟨k⟩).hom)
        fac := fun s j => by rcases j with ⟨k⟩; ext x; rfl
        uniq := fun s m hm => by
          ext x; funext k
          have := congrArg (fun φ => (ConcreteCategory.hom φ) x) (hm ⟨k⟩)
          exact this }
  exact TopCat.isSheaf_of_isLimit G (fun k => restrictPush_isSheaf F (V k.as)) hc


/-- The Čech 0-cochain sheaf of a finite family `V` (sections over `U` are `∏ₖ F(U ⊓ V k)`). -/
def cech0Sheaf (F : TopCat.Sheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨cech0 F.1 V, cech0_isSheaf F V⟩

/-- The augmentation `F ⟶ C⁰`: a section `s` over `U` goes to `(s|_{U ⊓ V k})ₖ`. -/
def cechUnit (F : TopCat.Presheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) : F ⟶ cech0 F V where
  app U := AddCommGrpCat.ofHom (AddMonoidHom.pi fun k => (F.map (homOfLE (inf_le_left : U.unop ⊓ V k ≤ U.unop)).op).hom)
  naturality U U' f := by
    refine AddCommGrpCat.ext fun s => funext fun k => ?_
    change (F.map _ ≫ F.map _).hom s = (F.map _ ≫ F.map _).hom s
    rw [← F.map_comp, ← F.map_comp]; rfl

/-- The augmentation on the open subspace `W`: `restr W F ⟶ restr W (cech0Sheaf F V)`. -/
def cechEps (W : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X) :
    restr W F ⟶ restr W (cech0Sheaf F V) :=
  ⟨Functor.whiskerLeft W.isOpenEmbedding.functor.op (cechUnit F.1 V)⟩

/-- The augmentation is a monomorphism when the family covers `W` (sheaf separation). -/
theorem cechEps_mono (W : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X)
    (hW : W ≤ ⨆ k, V k) : Mono (cechEps W F V) := by
  apply (sheafToPresheaf _ _).mono_of_mono_map
  haveI : ∀ U, Mono (((sheafToPresheaf _ _).map (cechEps W F V)).app U) := by
    intro U
    rw [AddCommGrpCat.mono_iff_injective]
    intro s t hst
    refine TopCat.Sheaf.eq_of_locally_eq' F (fun k => W.isOpenEmbedding.functor.obj U.unop ⊓ V k)
      (W.isOpenEmbedding.functor.obj U.unop) (fun k => homOfLE inf_le_left) ?_ s t ?_
    · intro x hx
      have hxW : x ∈ W := by obtain ⟨y, _, rfl⟩ := hx; exact y.2
      obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hW hxW)
      exact Opens.mem_iSup.mpr ⟨k, ⟨hx, hk⟩⟩
    · intro k
      exact congrFun hst k
  exact NatTrans.mono_of_mono_app _

/-- On sections, the kernel of the cokernel map of the augmentation is its image. -/
theorem cechEps_ker (W : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{u} X) {n : ℕ} (V : Fin n → Opens X)
    (hW : W ≤ ⨆ k, V k) (U : Opens ((Opens.toTopCat X).obj W))
    (y : (restr W (cech0Sheaf F V)).1.obj (op U))
    (hy : (cokernel.π (cechEps W F V)).hom.app (op U) y = 0) :
    ∃ s : (restr W F).1.obj (op U), (cechEps W F V).hom.app (op U) s = y := by
  have := cechEps_mono W F V hW
  have hk := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel (cechEps W F V))
  let G := sheafToPresheaf (Opens.grothendieckTopology ((Opens.toTopCat X).obj W)) AddCommGrpCat.{u} ⋙
    (evaluation _ AddCommGrpCat.{u}).obj (op U)
  have hG := isLimitForkMapOfIsLimit' G _ hk
  let S := ShortComplex.mk (G.map (cechEps W F V)) (G.map (cokernel.π (cechEps W F V)))
    (by rw [← G.map_comp, cokernel.condition, G.map_zero])
  have hS : S.Exact := S.exact_of_f_is_kernel hG
  exact (ShortComplex.ab_exact_iff S).mp hS y hy

end ChainCech

open ChainCech

theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c := by
  sorry
