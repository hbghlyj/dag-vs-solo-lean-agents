import Mathlib

/-! Čech-chain target K3, team run V01 (platform v9.3, 4 Haiku workers, medium effort, the author's outline as hints v3).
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

namespace N8
theorem cech_H1_z : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (c : AltCochain I.1 V 1) (hc : altD I.1 V 1 c = 0),
    ∃ z : (∀ i j : Fin n, I.1.obj (op (V i ⊓ V j))),
      (∀ (i j : Fin n) (h : i < j) (hm : StrictMono (![i, j] : Fin 2 → Fin n)) (h1 : V i ⊓ V j ≤ inter V ![i, j]),
          z i j = (I.1.map (homOfLE h1).op).hom (c ⟨![i, j], hm⟩)) ∧
      (∀ (i j k : Fin n) (h1 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V j) (h2 : V i ⊓ V j ⊓ V k ≤ V j ⊓ V k) (h3 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V k),
          (I.1.map (homOfLE h1).op).hom (z i j) + (I.1.map (homOfLE h2).op).hom (z j k) = (I.1.map (homOfLE h3).op).hom (z i k)) := by
  intro M I n V c hc
  have hpair : ∀ a b : Fin n, V a ⊓ V b ≤ inter V ![a, b] := by
    intro a b
    unfold inter
    exact le_iInf fun k => by
      fin_cases k
      exacts [inf_le_left, inf_le_right]
  have htri : ∀ a b d : Fin n, V a ⊓ V b ⊓ V d ≤ inter V ![a, b, d] := by
    intro a b d
    unfold inter
    exact le_iInf fun k => by
      fin_cases k
      exacts [inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_right, inf_le_right]
  have pairSM : ∀ a b : Fin n, a < b → StrictMono (![a, b] : Fin 2 → Fin n) := by
    intro a b h
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exact h
  have triSM : ∀ a b d : Fin n, a < b → b < d → StrictMono (![a, b, d] : Fin 3 → Fin n) := by
    intro a b d h1 h2
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact h1
    · exact h2
  have rescomp : ∀ (X Y Z : Opens M) (h1 : X ≤ Y) (h2 : Y ≤ Z) (x : I.1.obj (op Z)),
      (I.1.map (homOfLE h1).op).hom ((I.1.map (homOfLE h2).op).hom x) = (I.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro X Y Z h1 h2 x
    have e : I.1.map (homOfLE h2).op ≫ I.1.map (homOfLE h1).op = I.1.map (homOfLE (h1.trans h2)).op := by
      rw [← I.1.map_comp]
      rfl
    exact congrArg (fun φ => φ.hom x) e
  have tr2 : ∀ (f g : Fin 2 → Fin n) (hf : StrictMono f) (hg : StrictMono g), f = g → ∀ (X : Opens M)
      (h1 : X ≤ inter V f) (h2 : X ≤ inter V g),
      (I.1.map (homOfLE h1).op).hom (c ⟨f, hf⟩) = (I.1.map (homOfLE h2).op).hom (c ⟨g, hg⟩) := by
    intro f g hf hg hfg X h1 h2
    subst hfg
    rfl
  have key0 : ∀ (X : Opens M) (x y z : I.1.obj (op X)), y + -z + x = 0 → x + y = z := by
    intro X x y z h
    have e : x + y - z = y + -z + x := by abel
    rw [← sub_eq_zero, e, h]
  have key1 : ∀ (X : Opens M) (x y z : I.1.obj (op X)), x + y = z → -x + z = y := by
    intro X x y z h
    rw [← h]
    abel
  have key2 : ∀ (X : Opens M) (x y z : I.1.obj (op X)), x + y = z → z + -y = x := by
    intro X x y z h
    rw [← h]
    abel
  let s : ∀ i j : Fin n, I.1.obj (op (V i ⊓ V j)) := fun i j =>
    if h : i < j then (I.1.map (homOfLE (hpair i j)).op).hom (c ⟨![i, j], pairSM i j h⟩)
    else if h' : j < i then -(I.1.map (homOfLE ((inf_comm (V i) (V j)).le.trans (hpair j i))).op).hom (c ⟨![j, i], pairSM j i h'⟩)
    else 0
  have hs_lt : ∀ (i j : Fin n) (h : i < j) (hm : StrictMono (![i, j] : Fin 2 → Fin n)) (h1 : V i ⊓ V j ≤ inter V ![i, j]),
      s i j = (I.1.map (homOfLE h1).op).hom (c ⟨![i, j], hm⟩) := by
    intro i j h hm h1
    simp only [s, dif_pos h]
  have hs_gt : ∀ (i j : Fin n) (h : j < i) (hm : StrictMono (![j, i] : Fin 2 → Fin n)) (h1 : V i ⊓ V j ≤ inter V ![j, i]),
      s i j = -(I.1.map (homOfLE h1).op).hom (c ⟨![j, i], hm⟩) := by
    intro i j h hm h1
    have hn : ¬ i < j := not_lt.mpr h.le
    simp only [s, dif_neg hn, dif_pos h]
  have hs_eq : ∀ i : Fin n, s i i = 0 := by
    intro i
    simp [s]
  have hanti : ∀ (a b : Fin n) (h1 : V a ⊓ V b ≤ V b ⊓ V a),
      (I.1.map (homOfLE h1).op).hom (s b a) = -s a b := by
    intro a b h1
    rcases lt_trichotomy a b with hab | hab | hab
    · rw [hs_gt b a hab (pairSM a b hab) ((inf_comm (V b) (V a)).le.trans (hpair a b)),
        hs_lt a b hab (pairSM a b hab) (hpair a b), map_neg, rescomp]
    · subst hab
      simp [hs_eq]
    · rw [hs_lt b a hab (pairSM b a hab) (hpair b a),
        hs_gt a b hab (pairSM b a hab) ((inf_comm (V a) (V b)).le.trans (hpair b a)), rescomp, neg_neg]
  have hneg : ∀ (X : Opens M) (a b : Fin n) (hX : X ≤ V b ⊓ V a) (hX' : X ≤ V a ⊓ V b) (e : V a ⊓ V b ≤ V b ⊓ V a),
      (I.1.map (homOfLE hX).op).hom (s b a) = -(I.1.map (homOfLE hX').op).hom (s a b) := by
    intro X a b hX hX' e
    rw [show (I.1.map (homOfLE hX).op).hom (s b a)
        = (I.1.map (homOfLE hX').op).hom ((I.1.map (homOfLE e).op).hom (s b a)) from (rescomp _ _ _ hX' e (s b a)).symm,
      hanti a b e, map_neg]
  -- swap of the first two indices
  have swap12 : ∀ (i j k : Fin n),
      (∀ (h1 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V j) (h2 : V i ⊓ V j ⊓ V k ≤ V j ⊓ V k) (h3 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V k),
        (I.1.map (homOfLE h1).op).hom (s i j) + (I.1.map (homOfLE h2).op).hom (s j k) = (I.1.map (homOfLE h3).op).hom (s i k)) →
      (∀ (h1 : V j ⊓ V i ⊓ V k ≤ V j ⊓ V i) (h2 : V j ⊓ V i ⊓ V k ≤ V i ⊓ V k) (h3 : V j ⊓ V i ⊓ V k ≤ V j ⊓ V k),
        (I.1.map (homOfLE h1).op).hom (s j i) + (I.1.map (homOfLE h2).op).hom (s i k) = (I.1.map (homOfLE h3).op).hom (s j k)) := by
    intro i j k hT h1 h2 h3
    have hX1 : V j ⊓ V i ⊓ V k ≤ V i ⊓ V j ⊓ V k :=
      le_inf (le_inf (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_left)) inf_le_right
    have H := congrArg (fun x => (I.1.map (homOfLE hX1).op).hom x)
      (hT inf_le_left (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
    simp only [map_add, rescomp] at H
    have hn := hneg (V j ⊓ V i ⊓ V k) i j h1 (hX1.trans inf_le_left) (inf_comm (V i) (V j)).le
    rw [hn]
    exact key1 _ _ _ _ H
  -- swap of the last two indices
  have swap23 : ∀ (i j k : Fin n),
      (∀ (h1 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V j) (h2 : V i ⊓ V j ⊓ V k ≤ V j ⊓ V k) (h3 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V k),
        (I.1.map (homOfLE h1).op).hom (s i j) + (I.1.map (homOfLE h2).op).hom (s j k) = (I.1.map (homOfLE h3).op).hom (s i k)) →
      (∀ (g1 : V i ⊓ V k ⊓ V j ≤ V i ⊓ V k) (g2 : V i ⊓ V k ⊓ V j ≤ V k ⊓ V j) (g3 : V i ⊓ V k ⊓ V j ≤ V i ⊓ V j),
        (I.1.map (homOfLE g1).op).hom (s i k) + (I.1.map (homOfLE g2).op).hom (s k j) = (I.1.map (homOfLE g3).op).hom (s i j)) := by
    intro i j k hT g1 g2 g3
    have hX2 : V i ⊓ V k ⊓ V j ≤ V i ⊓ V j ⊓ V k :=
      le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (inf_le_left.trans inf_le_right)
    have H := congrArg (fun x => (I.1.map (homOfLE hX2).op).hom x)
      (hT inf_le_left (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
    simp only [map_add, rescomp] at H
    have hBk : V i ⊓ V k ⊓ V j ≤ V j ⊓ V k := le_inf inf_le_right (inf_le_left.trans inf_le_right)
    have hn := hneg (V i ⊓ V k ⊓ V j) j k g2 hBk (inf_comm (V j) (V k)).le
    rw [hn]
    exact key2 _ _ _ _ H
  -- degenerate triples
  have hdeg : ∀ (i j k : Fin n), (i = j ∨ j = k ∨ i = k) →
      ∀ (h1 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V j) (h2 : V i ⊓ V j ⊓ V k ≤ V j ⊓ V k) (h3 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V k),
        (I.1.map (homOfLE h1).op).hom (s i j) + (I.1.map (homOfLE h2).op).hom (s j k) = (I.1.map (homOfLE h3).op).hom (s i k) := by
    intro i j k hor h1 h2 h3
    rcases hor with h | h | h
    · subst h
      rw [hs_eq, map_zero, zero_add]
    · subst h
      rw [hs_eq, map_zero, add_zero]
    · subst h
      rw [hs_eq, map_zero]
      have hn := hneg (V i ⊓ V j ⊓ V i) i j h2 h1 (inf_comm (V i) (V j)).le
      rw [hn]
      simp
  -- sorted triples: this is the only place where the alternating cocycle condition is used
  have hsorted : ∀ (a b d : Fin n), a < b → b < d →
      ∀ (h1 : V a ⊓ V b ⊓ V d ≤ V a ⊓ V b) (h2 : V a ⊓ V b ⊓ V d ≤ V b ⊓ V d) (h3 : V a ⊓ V b ⊓ V d ≤ V a ⊓ V d),
        (I.1.map (homOfLE h1).op).hom (s a b) + (I.1.map (homOfLE h2).op).hom (s b d) = (I.1.map (homOfLE h3).op).hom (s a d) := by
    intro a b d hab hbd h1 h2 h3
    have hm3 := triSM a b d hab hbd
    have hc3 : ∑ k : Fin 3, ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le V ![a, b, d] k)).op).hom
        (c ⟨![a, b, d] ∘ k.succAbove, hm3.comp (Fin.strictMono_succAbove k)⟩) = 0 :=
      congrArg (fun φ => φ ⟨![a, b, d], hm3⟩) hc
    rw [Fin.sum_univ_three] at hc3
    have t0 : (![a, b, d] : Fin 3 → Fin n) ∘ (0 : Fin 3).succAbove = ![b, d] := by
      funext i
      fin_cases i <;> rfl
    have t1 : (![a, b, d] : Fin 3 → Fin n) ∘ (1 : Fin 3).succAbove = ![a, d] := by
      funext i
      fin_cases i <;> rfl
    have t2 : (![a, b, d] : Fin 3 → Fin n) ∘ (2 : Fin 3).succAbove = ![a, b] := by
      funext i
      fin_cases i <;> rfl
    have hS0 : inter V ![a, b, d] ≤ inter V ![b, d] := by
      have h := inter_le V ![a, b, d] 0
      rw [t0] at h
      exact h
    have hS1 : inter V ![a, b, d] ≤ inter V ![a, d] := by
      have h := inter_le V ![a, b, d] 1
      rw [t1] at h
      exact h
    have hS2 : inter V ![a, b, d] ≤ inter V ![a, b] := by
      have h := inter_le V ![a, b, d] 2
      rw [t2] at h
      exact h
    rw [tr2 _ _ (hm3.comp (Fin.strictMono_succAbove (0 : Fin 3))) (pairSM b d hbd) t0 _ (inter_le V ![a, b, d] 0) hS0,
      tr2 _ _ (hm3.comp (Fin.strictMono_succAbove (1 : Fin 3))) (pairSM a d (hab.trans hbd)) t1 _ (inter_le V ![a, b, d] 1) hS1,
      tr2 _ _ (hm3.comp (Fin.strictMono_succAbove (2 : Fin 3))) (pairSM a b hab) t2 _ (inter_le V ![a, b, d] 2) hS2] at hc3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, one_smul, neg_smul] at hc3
    have hE := congrArg (fun x => (I.1.map (homOfLE (htri a b d)).op).hom x) hc3
    simp only [map_add, map_neg, map_zero, rescomp] at hE
    rw [hs_lt a b hab (pairSM a b hab) (hpair a b), hs_lt b d hbd (pairSM b d hbd) (hpair b d),
      hs_lt a d (hab.trans hbd) (pairSM a d (hab.trans hbd)) (hpair a d)]
    simp only [rescomp]
    exact key0 _ _ _ _ hE
  -- all triples
  have hT : ∀ (i j k : Fin n) (h1 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V j) (h2 : V i ⊓ V j ⊓ V k ≤ V j ⊓ V k)
      (h3 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V k),
      (I.1.map (homOfLE h1).op).hom (s i j) + (I.1.map (homOfLE h2).op).hom (s j k) = (I.1.map (homOfLE h3).op).hom (s i k) := by
    intro i j k h1 h2 h3
    by_cases hij : i = j
    · exact hdeg i j k (Or.inl hij) h1 h2 h3
    by_cases hjk : j = k
    · exact hdeg i j k (Or.inr (Or.inl hjk)) h1 h2 h3
    by_cases hik : i = k
    · exact hdeg i j k (Or.inr (Or.inr hik)) h1 h2 h3
    rcases lt_or_gt_of_ne hij with p1 | p1 <;> rcases lt_or_gt_of_ne hjk with p2 | p2 <;>
      rcases lt_or_gt_of_ne hik with p3 | p3
    all_goals first
      | exact hsorted i j k p1 p2 h1 h2 h3
      | exact absurd (p1.trans p2) (not_lt.mpr p3.le)
      | exact swap23 i k j (hsorted i k j p3 p2) h1 h2 h3
      | exact swap23 i k j (swap12 k i j (hsorted k i j p3 p1)) h1 h2 h3
      | exact swap12 j i k (hsorted j i k p1 p3) h1 h2 h3
      | exact swap12 j i k (swap23 j k i (hsorted j k i p2 p3)) h1 h2 h3
      | exact absurd (p1.trans p3) (not_lt.mpr p2.le)
      | exact swap12 j i k (swap23 j k i (swap12 k j i (hsorted k j i p2 p1))) h1 h2 h3
  exact ⟨s, fun i j h hm h1 => hs_lt i j h hm h1, fun i j k h1 h2 h3 => hT i j k h1 h2 h3⟩
end N8
theorem cech_H1_z : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (c : AltCochain I.1 V 1) (hc : altD I.1 V 1 c = 0),
    ∃ z : (∀ i j : Fin n, I.1.obj (op (V i ⊓ V j))),
      (∀ (i j : Fin n) (h : i < j) (hm : StrictMono (![i, j] : Fin 2 → Fin n)) (h1 : V i ⊓ V j ≤ inter V ![i, j]),
          z i j = (I.1.map (homOfLE h1).op).hom (c ⟨![i, j], hm⟩)) ∧
      (∀ (i j k : Fin n) (h1 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V j) (h2 : V i ⊓ V j ⊓ V k ≤ V j ⊓ V k) (h3 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V k),
          (I.1.map (homOfLE h1).op).hom (z i j) + (I.1.map (homOfLE h2).op).hom (z j k) = (I.1.map (homOfLE h3).op).hom (z i k))
  := @N8.cech_H1_z
namespace N9
theorem cech_H1_main : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M)
    (hyp : ∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤)))
    {n : ℕ} (V : Fin n → Opens M) (c : AltCochain I.1 V 1) (hc : altD I.1 V 1 c = 0)
    (z : ∀ i j : Fin n, I.1.obj (op (V i ⊓ V j)))
    (hz1 : ∀ (i j : Fin n) (h : i < j) (hm : StrictMono (![i, j] : Fin 2 → Fin n)) (h1 : V i ⊓ V j ≤ inter V ![i, j]),
          z i j = (I.1.map (homOfLE h1).op).hom (c ⟨![i, j], hm⟩))
    (hz2 : ∀ (i j k : Fin n) (h1 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V j) (h2 : V i ⊓ V j ⊓ V k ≤ V j ⊓ V k) (h3 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V k),
          (I.1.map (homOfLE h1).op).hom (z i j) + (I.1.map (homOfLE h2).op).hom (z j k) = (I.1.map (homOfLE h3).op).hom (z i k)),
    ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c := by
  intro M I hyp n V c hc z hz1 hz2
  -- restriction along inclusions of opens
  have hinj : ∀ (A B : Opens M) (f : B ≤ A) (g : A ≤ B) (x : I.1.obj (op A)),
      (I.1.map (homOfLE g).op).hom ((I.1.map (homOfLE f).op).hom x) = x := by
    intro A B f g x
    have e : (homOfLE f).op ≫ (homOfLE g).op = 𝟙 (op A) := Subsingleton.elim _ _
    have h2 : I.1.map (homOfLE f).op ≫ I.1.map (homOfLE g).op = 𝟙 (I.1.obj (op A)) := by
      rw [← CategoryTheory.Functor.map_comp, e, CategoryTheory.Functor.map_id]
    exact congrArg (fun φ => (φ : I.1.obj (op A) ⟶ I.1.obj (op A)).hom x) h2
  have hrs : ∀ (A B C : Opens M) (h1 : C ≤ B) (h2 : B ≤ A) (x : I.1.obj (op A)),
      (I.1.map (homOfLE h1).op).hom ((I.1.map (homOfLE h2).op).hom x)
        = (I.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro A B C h1 h2 x
    have e : (homOfLE h2).op ≫ (homOfLE h1).op = (homOfLE (h1.trans h2)).op := by
      rw [← op_comp, homOfLE_comp]
    have h3 := congrArg (fun φ => (I.1.map φ).hom x) e
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using h3
  have hpair : ∀ a b : Fin n, V a ⊓ V b ≤ inter V ![a, b] := by
    intro a b
    unfold inter
    exact le_iInf fun k => by
      fin_cases k
      exacts [inf_le_left, inf_le_right]
  have hsub : ∀ a b : Fin n, inter V ![a, b] ≤ V a ⊓ V b := by
    intro a b
    unfold inter
    exact le_inf (iInf_le _ 0) (iInf_le _ 1)
  have hi0 : ∀ σ : Fin 1 → Fin n, inter V σ ≤ V (σ 0) := fun σ => by
    unfold inter
    exact iInf_le _ 0
  -- the diagonal values vanish
  have hzd : ∀ i : Fin n, z i i = 0 := by
    intro i
    have key := hz2 i i i inf_le_left inf_le_left inf_le_left
    have hm0 : (I.1.map (homOfLE (inf_le_left : V i ⊓ V i ⊓ V i ≤ V i ⊓ V i)).op).hom (z i i) = 0 := by
      have h' : (I.1.map (homOfLE (inf_le_left : V i ⊓ V i ⊓ V i ≤ V i ⊓ V i)).op).hom (z i i)
          + (I.1.map (homOfLE (inf_le_left : V i ⊓ V i ⊓ V i ≤ V i ⊓ V i)).op).hom (z i i)
          = (I.1.map (homOfLE (inf_le_left : V i ⊓ V i ⊓ V i ≤ V i ⊓ V i)).op).hom (z i i) + 0 := by
        rw [add_zero]; exact key
      exact add_left_cancel h'
    calc z i i = (I.1.map (homOfLE (le_inf (le_inf inf_le_left inf_le_right) inf_le_left : V i ⊓ V i ≤ V i ⊓ V i ⊓ V i)).op).hom
          ((I.1.map (homOfLE (inf_le_left : V i ⊓ V i ⊓ V i ≤ V i ⊓ V i)).op).hom (z i i)) :=
          (hinj (V i ⊓ V i) (V i ⊓ V i ⊓ V i) inf_le_left (le_inf (le_inf inf_le_left inf_le_right) inf_le_left) (z i i)).symm
      _ = 0 := by rw [hm0, map_zero]
  -- the subspace W = ⨆ V k and its opens
  obtain ⟨W, hW⟩ : ∃ W : Opens M, W = ⨆ k, V k := ⟨_, rfl⟩
  have hVW : ∀ k, V k ≤ W := fun k => by rw [hW]; exact le_iSup V k
  have hWsup : W ≤ ⨆ k, V k := le_of_eq (by rw [hW])
  haveI hmono : Mono (cechEps W I V) := cechEps_mono W I V hWsup
  obtain ⟨Us, hUs⟩ : ∃ Us : Fin n → Opens ((Opens.toTopCat M).obj W),
      ∀ (a : Fin n) (x : (Opens.toTopCat M).obj W), x ∈ Us a ↔ (Subtype.val x : M) ∈ V a :=
    ⟨fun a => ⟨Subtype.val ⁻¹' (V a : Set M), (V a).isOpen.preimage continuous_subtype_val⟩,
      fun a x => Iff.rfl⟩
  have hΦle : ∀ a : Fin n, W.isOpenEmbedding.functor.obj (Us a) ≤ V a := by
    intro a x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hUs a y).mp hy
  have hΦge : ∀ a : Fin n, V a ≤ W.isOpenEmbedding.functor.obj (Us a) := by
    intro a x hx
    exact ⟨⟨x, hVW a hx⟩, (hUs a _).mpr hx, rfl⟩
  have hΦtop : ∀ k : Fin n, V k ≤ W.isOpenEmbedding.functor.obj ⊤ := by
    intro k x hx
    exact ⟨⟨x, hVW k hx⟩, trivial, rfl⟩
  have hΦtopmono : ∀ U : Opens ((Opens.toTopCat M).obj W),
      W.isOpenEmbedding.functor.obj U ≤ W.isOpenEmbedding.functor.obj ⊤ := by
    intro U x hx
    obtain ⟨y, _, rfl⟩ := hx
    exact ⟨y, trivial, rfl⟩
  have hΦmon : ∀ (U U' : Opens ((Opens.toTopCat M).obj W)), U ≤ U' →
      W.isOpenEmbedding.functor.obj U ≤ W.isOpenEmbedding.functor.obj U' := by
    intro U U' h x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, h hy, rfl⟩
  have hΦab : ∀ a b : Fin n, W.isOpenEmbedding.functor.obj (Us a ⊓ Us b) ≤ V a ⊓ V b := by
    intro a b x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨(hUs a y).mp hy.1, (hUs b y).mp hy.2⟩
  have hTop : (⊤ : Opens ((Opens.toTopCat M).obj W)) ≤ ⨆ a, Us a := by
    intro x _
    have hx : (Subtype.val x : M) ∈ ⨆ k, V k := by rw [← hW]; exact x.2
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨a, (hUs a x).mpr ha⟩
  -- gluing in a sheaf on the subspace
  have glue : ∀ (Q' : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W))
      (U : Fin n → Opens ((Opens.toTopCat M).obj W)),
      (⊤ : Opens ((Opens.toTopCat M).obj W)) ≤ ⨆ i, U i →
      ∀ sf : (i : Fin n) → Q'.1.obj (op (U i)),
      TopCat.Presheaf.IsCompatible Q'.1 U sf →
      ∃ σ : Q'.1.obj (op ⊤), ∀ i, Q'.1.map (homOfLE (le_top : U i ≤ ⊤)).op σ = sf i := by
    intro Q' U hU sf hc'
    obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' Q' U ⊤ (fun i => homOfLE le_top) hU sf hc'
    exact ⟨s, hs⟩
  -- local sections of the Čech 0-cochains
  let hYA : ∀ (a k : Fin n), I.1.obj (op (W.isOpenEmbedding.functor.obj (Us a) ⊓ V k)) := fun a k =>
    (I.1.map (homOfLE (inf_le_inf_right (V k) (hΦle a))).op).hom (z a k)
  let YA : ∀ a : Fin n, (restr W (cech0Sheaf I V)).1.obj (op (Us a)) := fun a => hYA a
  have hnat : ∀ (A B : Opens ((Opens.toTopCat M).obj W)) (f : B ≤ A)
      (s : (restr W (cech0Sheaf I V)).1.obj (op A)),
      (cokernel (cechEps W I V)).1.map (homOfLE f).op ((cokernel.π (cechEps W I V)).hom.app (op A) s)
        = (cokernel.π (cechEps W I V)).hom.app (op B) ((restr W (cech0Sheaf I V)).1.map (homOfLE f).op s) := by
    intro A B f s
    have h := ConcreteCategory.congr_hom ((cokernel.π (cechEps W I V)).hom.naturality (homOfLE f).op) s
    exact h.symm
  have hπ0 : ∀ (U : Opens ((Opens.toTopCat M).obj W)) (t : (restr W I).1.obj (op U)),
      (cokernel.π (cechEps W I V)).hom.app (op U) ((cechEps W I V).hom.app (op U) t) = 0 := by
    intro U t
    exact congrArg (fun φ => φ.hom.app (op U) t) (cokernel.condition (cechEps W I V))
  -- the difference of two local sections lies in the image of the augmentation
  let TT : ∀ a b : Fin n, (restr W I).1.obj (op (Us a ⊓ Us b)) :=
    fun a b => (I.1.map (homOfLE (hΦab a b)).op).hom (z a b)
  have hkey : ∀ a b : Fin n,
      (restr W (cech0Sheaf I V)).1.map (homOfLE (inf_le_left : Us a ⊓ Us b ≤ Us a)).op (YA a)
        - (restr W (cech0Sheaf I V)).1.map (homOfLE (inf_le_right : Us a ⊓ Us b ≤ Us b)).op (YA b)
        = (cechEps W I V).hom.app (op (Us a ⊓ Us b)) (TT a b) := by
    intro a b
    apply funext
    intro k
    show (I.1.map (homOfLE (inf_le_inf_right (V k) (hΦmon _ _ (inf_le_left : Us a ⊓ Us b ≤ Us a)))).op).hom (hYA a k)
        - (I.1.map (homOfLE (inf_le_inf_right (V k) (hΦmon _ _ (inf_le_right : Us a ⊓ Us b ≤ Us b)))).op).hom (hYA b k)
        = (I.1.map (homOfLE (inf_le_left : W.isOpenEmbedding.functor.obj (Us a ⊓ Us b) ⊓ V k
            ≤ W.isOpenEmbedding.functor.obj (Us a ⊓ Us b))).op).hom ((I.1.map (homOfLE (hΦab a b)).op).hom (z a b))
    simp only [hYA]
    rw [hrs, hrs, hrs]
    have hz := congrArg (fun x => (I.1.map (homOfLE (inf_le_inf_right (V k) (hΦab a b))).op).hom x)
      (hz2 a b k inf_le_left (inf_le_inf_right (V k) (inf_le_right : V a ⊓ V b ≤ V b))
        (inf_le_inf_right (V k) (inf_le_left : V a ⊓ V b ≤ V a)))
    rw [map_add, hrs, hrs, hrs] at hz
    rw [← hz, add_sub_cancel_right]
  have hcompat : ∀ a b : Fin n,
      (cokernel (cechEps W I V)).1.map (homOfLE (inf_le_left : Us a ⊓ Us b ≤ Us a)).op
          ((cokernel.π (cechEps W I V)).hom.app (op (Us a)) (YA a))
        = (cokernel (cechEps W I V)).1.map (homOfLE (inf_le_right : Us a ⊓ Us b ≤ Us b)).op
          ((cokernel.π (cechEps W I V)).hom.app (op (Us b)) (YA b)) := by
    intro a b
    rw [hnat, hnat, ← sub_eq_zero, ← map_sub, hkey a b, hπ0]
  -- glue the local sections in the cokernel, then use surjectivity
  obtain ⟨σ, hσ⟩ := glue (cokernel (cechEps W I V)) Us hTop
    (fun a => (cokernel.π (cechEps W I V)).hom.app (op (Us a)) (YA a)) hcompat
  obtain ⟨y, hy⟩ := hyp W (restr W (cech0Sheaf I V)) (cechEps W I V) σ
  have hres : ∀ a : Fin n, (cokernel.π (cechEps W I V)).hom.app (op (Us a))
      ((restr W (cech0Sheaf I V)).1.map (homOfLE (le_top : Us a ≤ ⊤)).op y)
        = (cokernel.π (cechEps W I V)).hom.app (op (Us a)) (YA a) := by
    intro a
    rw [← hnat, hy, hσ a]
  have hdiff : ∀ a : Fin n, (cokernel.π (cechEps W I V)).hom.app (op (Us a))
      ((restr W (cech0Sheaf I V)).1.map (homOfLE (le_top : Us a ≤ ⊤)).op y - YA a) = 0 := by
    intro a
    rw [map_sub, hres a, sub_self]
  choose t ht using fun a => cechEps_ker W I V hWsup (Us a) _ (hdiff a)
  -- the section y in components
  let yy : ∀ k : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj ⊤ ⊓ V k)) := y
  have hcomp : ∀ (a k : Fin n),
      (I.1.map (homOfLE (inf_le_left : W.isOpenEmbedding.functor.obj (Us a) ⊓ V k
          ≤ W.isOpenEmbedding.functor.obj (Us a))).op).hom (t a)
        = (I.1.map (homOfLE (inf_le_inf_right (V k) (hΦtopmono (Us a)))).op).hom (yy k)
          - (I.1.map (homOfLE (inf_le_inf_right (V k) (hΦle a))).op).hom (z a k) := by
    intro a k
    have h := congrArg (fun s : (∀ k' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj (Us a) ⊓ V k'))) => s k) (ht a)
    exact h
  have hcres : ∀ (a k : Fin n) (S : Opens M) (hS : S ≤ W.isOpenEmbedding.functor.obj (Us a) ⊓ V k),
      (I.1.map (homOfLE hS).op).hom ((I.1.map (homOfLE (inf_le_left : W.isOpenEmbedding.functor.obj (Us a) ⊓ V k
          ≤ W.isOpenEmbedding.functor.obj (Us a))).op).hom (t a))
        = (I.1.map (homOfLE (hS.trans (inf_le_inf_right (V k) (hΦtopmono (Us a))))).op).hom (yy k)
          - (I.1.map (homOfLE (hS.trans (inf_le_inf_right (V k) (hΦle a)))).op).hom (z a k) := by
    intro a k S hS
    rw [hcomp a k, map_sub, hrs, hrs]
  -- the cocycle identity on the pair a < β, in the intersection
  have hE : ∀ a β : Fin n,
      (I.1.map (homOfLE (le_inf (((hsub a β).trans inf_le_left).trans (hΦtop a))
          ((hsub a β).trans inf_le_right) : inter V ![a, β] ≤ W.isOpenEmbedding.functor.obj ⊤ ⊓ V β)).op).hom (yy β)
        - (I.1.map (homOfLE (le_inf (((hsub a β).trans inf_le_left).trans (hΦtop a))
          ((hsub a β).trans inf_le_left) : inter V ![a, β] ≤ W.isOpenEmbedding.functor.obj ⊤ ⊓ V a)).op).hom (yy a)
        = (I.1.map (homOfLE (hsub a β)).op).hom (z a β) := by
    intro a β
    have hSa1 : inter V ![a, β] ≤ W.isOpenEmbedding.functor.obj (Us a) ⊓ V a :=
      le_inf (((hsub a β).trans inf_le_left).trans (hΦge a)) ((hsub a β).trans inf_le_left)
    have hSβ1 : inter V ![a, β] ≤ W.isOpenEmbedding.functor.obj (Us a) ⊓ V β :=
      le_inf (((hsub a β).trans inf_le_left).trans (hΦge a)) ((hsub a β).trans inf_le_right)
    have hE1 := hcres a a (inter V ![a, β]) hSa1
    have hE2 := hcres a β (inter V ![a, β]) hSβ1
    rw [hrs _ _ _ hSa1 inf_le_left (t a)] at hE1
    rw [hrs _ _ _ hSβ1 inf_le_left (t a)] at hE2
    rw [hzd a, map_zero, sub_zero] at hE1
    rw [hE1] at hE2
    rw [hE2, sub_sub_cancel]
  -- the cochain b
  have hbs : ∀ σ' : Fin 1 → Fin n, inter V σ' ≤ W.isOpenEmbedding.functor.obj ⊤ ⊓ V (σ' 0) :=
    fun σ' => le_inf ((hi0 σ').trans (hΦtop _)) (hi0 σ')
  let b : AltCochain I.1 V 0 := fun σ' => (I.1.map (homOfLE (hbs σ'.1)).op).hom (yy (σ'.1 0))
  refine ⟨b, ?_⟩
  funext σ2
  obtain ⟨τ, hτ⟩ := σ2
  obtain ⟨a, β, hab, rfl⟩ : ∃ a β : Fin n, a < β ∧ τ = ![a, β] :=
    ⟨τ 0, τ 1, hτ (by decide), funext fun i => by fin_cases i <;> rfl⟩
  have hcz : c ⟨![a, β], hτ⟩ = (I.1.map (homOfLE (hsub a β)).op).hom (z a β) := by
    rw [hz1 a β hab hτ (hpair a β)]
    exact (hinj _ _ (hpair a β) (hsub a β) _).symm
  simp only [altD, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change ((-1 : ℤ) ^ 0) • (I.1.map (homOfLE (inter_le V ![a, β] 0)).op).hom
      ((I.1.map (homOfLE (hbs (![a, β] ∘ (0 : Fin 2).succAbove))).op).hom
        (yy ((![a, β] ∘ (0 : Fin 2).succAbove) 0)))
    + ((-1 : ℤ) ^ 1) • (I.1.map (homOfLE (inter_le V ![a, β] 1)).op).hom
      ((I.1.map (homOfLE (hbs (![a, β] ∘ (1 : Fin 2).succAbove))).op).hom
        (yy ((![a, β] ∘ (1 : Fin 2).succAbove) 0)))
    = c ⟨![a, β], hτ⟩
  rw [hrs, hrs, hcz, pow_zero, pow_one, one_zsmul]
  change (I.1.map (homOfLE (le_inf (((hsub a β).trans inf_le_left).trans (hΦtop a))
      ((hsub a β).trans inf_le_right) : inter V ![a, β] ≤ W.isOpenEmbedding.functor.obj ⊤ ⊓ V β)).op).hom (yy β)
    + (-1 : ℤ) • (I.1.map (homOfLE (le_inf (((hsub a β).trans inf_le_left).trans (hΦtop a))
      ((hsub a β).trans inf_le_left) : inter V ![a, β] ≤ W.isOpenEmbedding.functor.obj ⊤ ⊓ V a)).op).hom (yy a)
    = (I.1.map (homOfLE (hsub a β)).op).hom (z a β)
  rw [← hE a β]
  abel
end N9
theorem cech_H1_main : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M)
    (hyp : ∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤)))
    {n : ℕ} (V : Fin n → Opens M) (c : AltCochain I.1 V 1) (hc : altD I.1 V 1 c = 0)
    (z : ∀ i j : Fin n, I.1.obj (op (V i ⊓ V j)))
    (hz1 : ∀ (i j : Fin n) (h : i < j) (hm : StrictMono (![i, j] : Fin 2 → Fin n)) (h1 : V i ⊓ V j ≤ inter V ![i, j]),
          z i j = (I.1.map (homOfLE h1).op).hom (c ⟨![i, j], hm⟩))
    (hz2 : ∀ (i j k : Fin n) (h1 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V j) (h2 : V i ⊓ V j ⊓ V k ≤ V j ⊓ V k) (h3 : V i ⊓ V j ⊓ V k ≤ V i ⊓ V k),
          (I.1.map (homOfLE h1).op).hom (z i j) + (I.1.map (homOfLE h2).op).hom (z j k) = (I.1.map (homOfLE h3).op).hom (z i k)),
    ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c
  := @N9.cech_H1_main
namespace N1



















theorem cech_H1 : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (hyp : ∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤))) {n : ℕ} (V : Fin n → Opens M) (c : AltCochain I.1 V 1) (hc : altD I.1 V 1 c = 0), ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c := by
  intro M I hyp n V c hc
  obtain ⟨z, hz1, hz2⟩ := cech_H1_z M I V c hc
  exact cech_H1_main M I hyp V c hc z hz1 hz2
end N1
theorem cech_H1 : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M)
    (hyp : ∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤)))
    {n : ℕ} (V : Fin n → Opens M) (c : AltCochain I.1 V 1) (hc : altD I.1 V 1 c = 0),
    ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c
  := @N1.cech_H1
namespace N5
theorem restrict_cocycle_succ : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n + 1) → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 1)) (hc : altD I.1 V (p + 1) c = 0), altD I.1 (V ∘ Fin.succ) (p + 1) (AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ) c) = 0 := by
  intro M I n V p c hc
  have h1 : altD I.1 (V ∘ Fin.succ) (p + 1) (AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ) c) = AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ) (altD I.1 V (p + 1) c) := rfl
  exact h1.trans (congrArg (AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ)) hc)
end N5
theorem restrict_cocycle_succ : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n + 1) → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 1)) (hc : altD I.1 V (p + 1) c = 0), altD I.1 (V ∘ Fin.succ) (p + 1) (AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ) c) = 0
  := @N5.restrict_cocycle_succ
namespace N6
theorem cech_link : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n + 1) → Opens M) (q : ℕ) (c : AltCochain I.1 V (q + 1)) (hc : altD I.1 V (q + 1) c = 0) (b' : AltCochain I.1 (V ∘ Fin.succ) q) (hb' : altD I.1 (V ∘ Fin.succ) q b' = AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ) c), ∃ g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) q, altD I.1 (fun i : Fin n => V 0 ⊓ V i.succ) q g = 0 ∧ ∀ (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}) (hm : StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (h1 : inter (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (h2 : inter (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 ≤ inter (V ∘ Fin.succ) τ.1), g τ = (I.1.map (homOfLE h1).op).hom (c ⟨_, hm⟩) - (I.1.map (homOfLE h2).op).hom (b' τ) := by
  intro M I n V q c hc b' hb'
  have hcons : ∀ (m : ℕ) (τ : Fin (m + 1) → Fin n), StrictMono τ → StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (m + 2) → Fin (n + 1)) := by
    intro m τ hτ i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j' =>
        simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
        exact Fin.succ_pos _
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' =>
        simp only [Fin.cons_succ, Function.comp_apply]
        exact Fin.succ_lt_succ_iff.mpr (hτ (Fin.succ_lt_succ_iff.mp hij))
  have hle1 : ∀ (m : ℕ) (τ : Fin (m + 1) → Fin n), inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (m + 2) → Fin (n + 1)) := by
    intro m τ
    unfold inter
    refine le_iInf fun j => ?_
    induction j using Fin.cases with
    | zero => exact (iInf_le _ 0).trans inf_le_left
    | succ k => exact (iInf_le _ k).trans inf_le_right
  have hle2 : ∀ (m : ℕ) (τ : Fin (m + 1) → Fin n), inter (fun i : Fin n => V 0 ⊓ V i.succ) τ ≤ inter (V ∘ Fin.succ) τ := by
    intro m τ
    unfold inter
    exact le_iInf fun k => (iInf_le _ k).trans inf_le_right
  have rescomp : ∀ (X Y Z : Opens M) (h1 : X ≤ Y) (h2 : Y ≤ Z) (x : I.1.obj (op Z)), (I.1.map (homOfLE h1).op).hom ((I.1.map (homOfLE h2).op).hom x) = (I.1.map (homOfLE (h1.trans h2)).op).hom x := by
    intro X Y Z h1 h2 x
    have e : I.1.map (homOfLE h2).op ≫ I.1.map (homOfLE h1).op = I.1.map (homOfLE (h1.trans h2)).op := by
      rw [← I.1.map_comp]
      rfl
    exact congrArg (fun φ => φ.hom x) e
  have transc : ∀ (f g : Fin (q + 2) → Fin (n + 1)) (hf : StrictMono f) (hg : StrictMono g), f = g → ∀ (X : Opens M) (h1 : X ≤ inter V f) (h2 : X ≤ inter V g), (I.1.map (homOfLE h1).op).hom (c ⟨f, hf⟩) = (I.1.map (homOfLE h2).op).hom (c ⟨g, hg⟩) := by
    intro f g hf hg hfg X h1 h2
    subst hfg
    rfl
  have hP : ∀ σ : {σ : Fin (q + 2) → Fin n // StrictMono σ}, ∑ k : Fin (q + 2), ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 k)).op).hom ((I.1.map (homOfLE (hle1 q (σ.1 ∘ k.succAbove))).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ (σ.1 ∘ k.succAbove)), hcons q _ (σ.2.comp (Fin.strictMono_succAbove k))⟩)) = (I.1.map (homOfLE (hle2 (q + 1) σ.1)).op).hom (c ⟨Fin.succ ∘ σ.1, Fin.strictMono_succ.comp σ.2⟩) := by
    intro σ
    obtain ⟨W, hWdef⟩ : ∃ W : Fin (q + 3) → Fin (n + 1), W = Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ σ.1) := ⟨_, rfl⟩
    have hWm : StrictMono W := by
      rw [hWdef]
      exact hcons (q + 1) σ.1 σ.2
    have hc3 : ∑ j : Fin (q + 3), ((-1 : ℤ) ^ (j : ℕ)) • (I.1.map (homOfLE (inter_le V W j)).op).hom (c ⟨W ∘ j.succAbove, hWm.comp (Fin.strictMono_succAbove j)⟩) = 0 :=
      congrArg (fun φ => φ ⟨W, hWm⟩) hc
    have hW0 : W ∘ (0 : Fin (q + 3)).succAbove = Fin.succ ∘ σ.1 := by
      rw [hWdef]
      rfl
    have hWk : ∀ k : Fin (q + 2), W ∘ (Fin.succ k).succAbove = Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ (σ.1 ∘ k.succAbove)) := by
      intro k
      rw [hWdef]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [Fin.succ_succAbove_succ]
    have hLW : inter (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 ≤ inter V W := by
      rw [hWdef]
      exact hle1 (q + 1) σ.1
    have hE : ∀ k : Fin (q + 2), (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 k)).op).hom ((I.1.map (homOfLE (hle1 q (σ.1 ∘ k.succAbove))).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ (σ.1 ∘ k.succAbove)), hcons q _ (σ.2.comp (Fin.strictMono_succAbove k))⟩)) = (I.1.map (homOfLE hLW).op).hom ((I.1.map (homOfLE (inter_le V W (Fin.succ k))).op).hom (c ⟨W ∘ (Fin.succ k).succAbove, hWm.comp (Fin.strictMono_succAbove _)⟩)) := by
      intro k
      rw [rescomp, rescomp]
      exact transc _ _ _ _ (hWk k).symm _ _ _
    have hS : ∑ k : Fin (q + 2), ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le V W (Fin.succ k))).op).hom (c ⟨W ∘ (Fin.succ k).succAbove, hWm.comp (Fin.strictMono_succAbove _)⟩) = (I.1.map (homOfLE (inter_le V W 0)).op).hom (c ⟨W ∘ (0 : Fin (q + 3)).succAbove, hWm.comp (Fin.strictMono_succAbove 0)⟩) := by
      rw [Fin.sum_univ_succ] at hc3
      simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_smul, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib] at hc3
      exact (add_neg_eq_zero.mp hc3).symm
    have hS' := congrArg (fun x => (I.1.map (homOfLE hLW).op).hom x) hS
    simp only [map_sum, map_zsmul] at hS'
    simp only [hE]
    rw [hS', rescomp]
    exact transc _ _ _ _ hW0 _ _ _
  have hQ : ∀ σ : {σ : Fin (q + 2) → Fin n // StrictMono σ}, ∑ k : Fin (q + 2), ((-1 : ℤ) ^ (k : ℕ)) • (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 k)).op).hom ((I.1.map (homOfLE (hle2 q (σ.1 ∘ k.succAbove))).op).hom (b' ⟨σ.1 ∘ k.succAbove, σ.2.comp (Fin.strictMono_succAbove k)⟩)) = (I.1.map (homOfLE (hle2 (q + 1) σ.1)).op).hom (c ⟨Fin.succ ∘ σ.1, Fin.strictMono_succ.comp σ.2⟩) := by
    intro σ
    have hb3 : altD I.1 (V ∘ Fin.succ) q b' σ = c ⟨Fin.succ ∘ σ.1, Fin.strictMono_succ.comp σ.2⟩ := congrArg (fun φ => φ σ) hb'
    have step : ∀ k : Fin (q + 2), (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) σ.1 k)).op).hom ((I.1.map (homOfLE (hle2 q (σ.1 ∘ k.succAbove))).op).hom (b' ⟨σ.1 ∘ k.succAbove, σ.2.comp (Fin.strictMono_succAbove k)⟩)) = (I.1.map (homOfLE (hle2 (q + 1) σ.1)).op).hom ((I.1.map (homOfLE (inter_le (V ∘ Fin.succ) σ.1 k)).op).hom (b' ⟨σ.1 ∘ k.succAbove, σ.2.comp (Fin.strictMono_succAbove k)⟩)) := by
      intro k
      rw [rescomp, rescomp]
    simp only [step]
    have key2 := congrArg (fun x => (I.1.map (homOfLE (hle2 (q + 1) σ.1)).op).hom x) hb3
    simp only [altD, map_sum, map_zsmul] at key2
    exact key2
  refine ⟨fun τ => (I.1.map (homOfLE (hle1 q τ.1)).op).hom (c ⟨_, hcons q τ.1 τ.2⟩) - (I.1.map (homOfLE (hle2 q τ.1)).op).hom (b' τ), ?_, ?_⟩
  · apply funext
    intro σ
    simp only [altD, map_sub, smul_sub, Finset.sum_sub_distrib]
    rw [hP σ, hQ σ, sub_self]
    rfl
  · intro τ hm h1 h2
    rfl
end N6
theorem cech_link : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n + 1) → Opens M) (q : ℕ) (c : AltCochain I.1 V (q + 1)) (hc : altD I.1 V (q + 1) c = 0) (b' : AltCochain I.1 (V ∘ Fin.succ) q) (hb' : altD I.1 (V ∘ Fin.succ) q b' = AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ) c), ∃ g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) q, altD I.1 (fun i : Fin n => V 0 ⊓ V i.succ) q g = 0 ∧ ∀ (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}) (hm : StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (h1 : inter (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (h2 : inter (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 ≤ inter (V ∘ Fin.succ) τ.1), g τ = (I.1.map (homOfLE h1).op).hom (c ⟨_, hm⟩) - (I.1.map (homOfLE h2).op).hom (b' τ)
  := @N6.cech_link
namespace N7
theorem cg_succ_inj {k n : ℕ} {x y : Fin k → Fin n}
    (h : (Fin.succ ∘ x : Fin k → Fin (n + 1)) = Fin.succ ∘ y) : x = y := by
  funext j
  exact Fin.succ_injective _ (congrFun h j)

theorem cg_cons_inj {k n : ℕ} {x y : Fin k → Fin n}
    (h : (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ x) : Fin (k + 1) → Fin (n + 1)) =
      Fin.cons 0 (Fin.succ ∘ y)) : x = y := by
  apply cg_succ_inj
  funext j
  have := congrFun h j.succ
  simpa using this

theorem cg_sign {A : Type*} [AddCommGroup A] (j : ℕ) (y : A) :
    ((-1 : ℤ) ^ (j + 1)) • (-y) = ((-1 : ℤ) ^ j) • y := by
  rw [pow_succ, mul_neg_one, neg_smul, smul_neg, neg_neg]

theorem cg_transport {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {ι : Type}
    [LinearOrder ι] {m : ℕ} (G : (Fin m → ι) → Opens M)
    (f : ∀ T : {τ : Fin m → ι // StrictMono τ}, F.obj (op (G T.1)))
    (U : Opens M) (T T' : {τ : Fin m → ι // StrictMono τ}) (e : T = T')
    (h1 : U ≤ G T.1) (h2 : U ≤ G T'.1) :
    (F.map (homOfLE h1).op).hom (f T) = (F.map (homOfLE h2).op).hom (f T') := by
  subst e
  rfl

theorem cg_res_self {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) (U : Opens M)
    (h : U ≤ U) (x : F.obj (op U)) : (F.map (homOfLE h).op).hom x = x := by
  have e : homOfLE h = 𝟙 U := rfl
  rw [e, op_id, F.map_id] <;> rfl

theorem cg_res_comp {M : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} M) {U V W : Opens M}
    (h1 : U ≤ V) (h2 : V ≤ W) (x : F.obj (op W)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) =
      (F.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op = F.map (homOfLE (h1.trans h2)).op := by
    rw [← F.map_comp]
    rfl
  exact congrArg (fun φ : F.obj (op W) ⟶ F.obj (op U) => φ.hom x) e

theorem cg_inter_cons_le {M : TopCat.{u}} {n m : ℕ} (V : Fin (n + 1) → Opens M)
    (x : Fin (m + 1 + 1) → Fin (n + 1)) (T : {τ : Fin (m + 1) → Fin n // StrictMono τ})
    (hxT : x = Fin.cons 0 (Fin.succ ∘ T.1)) :
    inter V x ≤ inter (fun i : Fin n => V 0 ⊓ V i.succ) T.1 := by
  subst hxT
  unfold inter
  refine le_iInf fun j => le_inf ?_ ?_
  · exact (iInf_le (fun k : Fin (m + 1 + 1) => V ((Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ T.1) : Fin (m + 1 + 1) → Fin (n + 1)) k)) 0).trans
      (le_of_eq (by simp))
  · exact (iInf_le (fun k : Fin (m + 1 + 1) => V ((Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ T.1) : Fin (m + 1 + 1) → Fin (n + 1)) k)) j.succ).trans
      (le_of_eq (by simp))

theorem cg_L_le_cons {M : TopCat.{u}} {n m : ℕ} (V : Fin (n + 1) → Opens M) (T : Fin (m + 1) → Fin n) :
    inter (fun i : Fin n => V 0 ⊓ V i.succ) T ≤
      inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ T) : Fin (m + 1 + 1) → Fin (n + 1)) := by
  unfold inter
  refine le_iInf fun k => ?_
  induction k using Fin.cases with
  | zero => exact (iInf_le _ 0).trans (inf_le_left.trans (le_of_eq (by simp)))
  | succ l => exact (iInf_le _ l).trans (inf_le_right.trans (le_of_eq (by simp)))

theorem cg_L_le_Q {M : TopCat.{u}} {n m : ℕ} (V : Fin (n + 1) → Opens M) (T : Fin (m + 1) → Fin n) :
    inter (fun i : Fin n => V 0 ⊓ V i.succ) T ≤ inter (V ∘ Fin.succ) T := by
  unfold inter
  exact le_iInf fun j => (iInf_le _ j).trans inf_le_right

theorem cg_inter_tail {M : TopCat.{u}} {n m : ℕ} (V : Fin (n + 1) → Opens M)
    (x : Fin (m + 1) → Fin (n + 1)) (T : {τ : Fin (m + 1) → Fin n // StrictMono τ})
    (hxT : x = Fin.succ ∘ T.1) : inter V x ≤ inter (V ∘ Fin.succ) T.1 := by
  subst hxT
  exact le_rfl
theorem cg_split_zero {m n : ℕ} (x : Fin (m + 1) → Fin (n + 1)) (hx : StrictMono x)
    (h0 : x 0 = 0) :
    ∃ T : {τ : Fin m → Fin n // StrictMono τ}, x = Fin.cons 0 (Fin.succ ∘ T.1) := by
  have hpos : ∀ j : Fin m, 0 < (x j.succ).val := by
    intro j
    have h1 : x 0 < x j.succ := hx (Fin.succ_pos j)
    rw [h0] at h1
    exact Fin.lt_def.mp h1
  have hlt : ∀ j : Fin m, (x j.succ).val - 1 < n := by
    intro j
    have := hpos j
    have := (x j.succ).isLt
    omega
  refine ⟨⟨fun j => ⟨(x j.succ).val - 1, hlt j⟩, ?_⟩, ?_⟩
  · intro a b hab
    have h1 := hx (Fin.succ_lt_succ_iff.mpr hab)
    rw [Fin.lt_def] at h1
    rw [Fin.lt_def]
    have := hpos a
    have := hpos b
    dsimp only
    omega
  · funext j
    induction j using Fin.cases with
    | zero => simp [h0]
    | succ i =>
      simp only [Fin.cons_succ, Function.comp_apply]
      apply Fin.ext
      have := hpos i
      simp only [Fin.val_succ, Fin.val_mk]
      omega

theorem cg_split_succ {m n : ℕ} (x : Fin (m + 1) → Fin (n + 1)) (hx : StrictMono x)
    (h0 : x 0 ≠ 0) :
    ∃ T : {τ : Fin (m + 1) → Fin n // StrictMono τ}, x = Fin.succ ∘ T.1 := by
  have hpos : ∀ j : Fin (m + 1), 0 < (x j).val := by
    intro j
    have h1 : x 0 ≤ x j := hx.monotone (Fin.zero_le j)
    have h2 : 0 < (x 0).val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
    have h3 : (x 0).val ≤ (x j).val := h1
    omega
  have hlt : ∀ j : Fin (m + 1), (x j).val - 1 < n := by
    intro j
    have := hpos j
    have := (x j).isLt
    omega
  refine ⟨⟨fun j => ⟨(x j).val - 1, hlt j⟩, ?_⟩, ?_⟩
  · intro a b hab
    have h1 := hx hab
    rw [Fin.lt_def] at h1
    rw [Fin.lt_def]
    have := hpos a
    have := hpos b
    dsimp only
    omega
  · funext j
    apply Fin.ext
    simp only [Function.comp_apply, Fin.val_succ, Fin.val_mk]
    have := hpos j
    omega
theorem cech_glue : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n + 1) → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 1 + 1)) (b' : AltCochain I.1 (V ∘ Fin.succ) (p + 1)) (hb' : altD I.1 (V ∘ Fin.succ) (p + 1) b' = AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ) c) (g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) (p + 1)) (hpt : ∀ (τ : {τ : Fin (p + 1 + 1) → Fin n // StrictMono τ}) (hm : StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (p + 1 + 2) → Fin (n + 1))) (h1 : inter (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (p + 1 + 2) → Fin (n + 1))) (h2 : inter (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 ≤ inter (V ∘ Fin.succ) τ.1), g τ = (I.1.map (homOfLE h1).op).hom (c ⟨_, hm⟩) - (I.1.map (homOfLE h2).op).hom (b' τ)) (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) p) (hh : altD I.1 (fun i : Fin n => V 0 ⊓ V i.succ) p h = g), ∃ b : AltCochain I.1 V (p + 1), altD I.1 V (p + 1) b = c := by
  intro M I n V p c b' hb' g hpt h hh
  have hsB : ∀ σ : {σ : Fin (p + 1 + 1) → Fin (n + 1) // StrictMono σ}, σ.1 0 = 0 →
      ∃ T : {τ : Fin (p + 1) → Fin n // StrictMono τ}, σ.1 = Fin.cons 0 (Fin.succ ∘ T.1) :=
    fun σ h0 => cg_split_zero σ.1 σ.2 h0
  have hsA : ∀ σ : {σ : Fin (p + 1 + 1) → Fin (n + 1) // StrictMono σ}, σ.1 0 ≠ 0 →
      ∃ T : {τ : Fin (p + 1 + 1) → Fin n // StrictMono τ}, σ.1 = Fin.succ ∘ T.1 :=
    fun σ h0 => cg_split_succ σ.1 σ.2 h0
  choose Bt hBt using hsB
  choose At hAt using hsA
  have hex : ∃ b : AltCochain I.1 V (p + 1),
      (∀ (x : Fin (p + 1 + 1) → Fin (n + 1)) (hx : StrictMono x)
        (T : {τ : Fin (p + 1 + 1) → Fin n // StrictMono τ}) (hxT : x = Fin.succ ∘ T.1)
        (hle : inter V x ≤ inter (V ∘ Fin.succ) T.1),
        b ⟨x, hx⟩ = (I.1.map (homOfLE hle).op).hom (b' T)) ∧
      (∀ (x : Fin (p + 1 + 1) → Fin (n + 1)) (hx : StrictMono x)
        (T : {τ : Fin (p + 1) → Fin n // StrictMono τ}) (hxT : x = Fin.cons 0 (Fin.succ ∘ T.1))
        (hle : inter V x ≤ inter (fun i : Fin n => V 0 ⊓ V i.succ) T.1),
        b ⟨x, hx⟩ = -(I.1.map (homOfLE hle).op).hom (h T)) := by
    refine ⟨fun σ => if h0 : σ.1 0 = 0 then
        -(I.1.map (homOfLE (cg_inter_cons_le V σ.1 (Bt σ h0) (hBt σ h0))).op).hom (h (Bt σ h0))
      else (I.1.map (homOfLE (cg_inter_tail V σ.1 (At σ h0) (hAt σ h0))).op).hom (b' (At σ h0)), ?_, ?_⟩
    · intro x hx T hxT hle
      have hne : x 0 ≠ 0 := by
        rw [hxT]
        exact Fin.succ_ne_zero _
      have e : At ⟨x, hx⟩ hne = T := Subtype.ext (cg_succ_inj ((hAt ⟨x, hx⟩ hne).symm.trans hxT))
      dsimp only
      rw [dif_neg hne]
      exact cg_transport I.1 (fun τ => inter (V ∘ Fin.succ) τ) b' (inter V x) _ _ e _ hle
    · intro x hx T hxT hle
      have h0 : x 0 = 0 := by
        rw [hxT]
        simp
      have e : Bt ⟨x, hx⟩ h0 = T := Subtype.ext (cg_cons_inj ((hBt ⟨x, hx⟩ h0).symm.trans hxT))
      dsimp only
      rw [dif_pos h0]
      congr 1
      exact cg_transport I.1 (fun τ => inter (fun i : Fin n => V 0 ⊓ V i.succ) τ) h (inter V x) _ _ e _ hle
  obtain ⟨b, hA, hB⟩ := hex
  refine ⟨b, ?_⟩
  funext σ
  obtain ⟨x, hx⟩ := σ
  simp only [altD]
  by_cases h0 : x 0 = 0
  · obtain ⟨T, rfl⟩ := cg_split_zero x hx h0
    have hz : (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ T.1) : Fin (p + 1 + 1 + 1) → Fin (n + 1)) ∘
        Fin.succAbove 0 = Fin.succ ∘ T.1 := by
      rw [Fin.succAbove_zero] <;> rfl
    have hB0 := hA _ (hx.comp (Fin.strictMono_succAbove 0)) T hz (cg_inter_tail V _ _ hz)
    have hzi : ∀ i : Fin (p + 1 + 1),
        (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ T.1) : Fin (p + 1 + 1 + 1) → Fin (n + 1)) ∘
          Fin.succAbove i.succ = Fin.cons 0 (Fin.succ ∘ (T.1 ∘ Fin.succAbove i)) := by
      intro i
      funext l
      induction l using Fin.cases with
      | zero =>
        have h0lt : (0 : Fin (p + 1 + 1)).castSucc < i.succ := by
          rw [Fin.castSucc_zero]
          exact Fin.succ_pos i
        simp [Fin.succAbove_of_castSucc_lt i.succ (0 : Fin (p + 1 + 1)) h0lt]
      | succ l =>
        simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]
    have hBi : ∀ i : Fin (p + 1 + 1),
        b ⟨(Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ T.1) : Fin (p + 1 + 1 + 1) → Fin (n + 1)) ∘
            Fin.succAbove i.succ, hx.comp (Fin.strictMono_succAbove i.succ)⟩ =
          -(I.1.map (homOfLE (cg_inter_cons_le V
              ((Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ T.1) : Fin (p + 1 + 1 + 1) → Fin (n + 1)) ∘
                Fin.succAbove i.succ) ⟨T.1 ∘ Fin.succAbove i, T.2.comp (Fin.strictMono_succAbove i)⟩
              (hzi i))).op).hom
            (h ⟨T.1 ∘ Fin.succAbove i, T.2.comp (Fin.strictMono_succAbove i)⟩) :=
      fun i => hB _ _ _ (hzi i) _
    have hgT : g T = ∑ i : Fin (p + 1 + 1), ((-1 : ℤ) ^ (i : ℕ)) •
        (I.1.map (homOfLE (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) T.1 i)).op).hom
          (h ⟨T.1 ∘ Fin.succAbove i, T.2.comp (Fin.strictMono_succAbove i)⟩) := by
      rw [← hh]
      rfl
    have hσL : inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ T.1) : Fin (p + 1 + 1 + 1) → Fin (n + 1))
        ≤ inter (fun i : Fin n => V 0 ⊓ V i.succ) T.1 := cg_inter_cons_le V _ T rfl
    have hsum : ∑ i : Fin (p + 1 + 1), ((-1 : ℤ) ^ (i : ℕ)) •
        (I.1.map (homOfLE (hσL.trans (inter_le (fun i : Fin n => V 0 ⊓ V i.succ) T.1 i))).op).hom
          (h ⟨T.1 ∘ Fin.succAbove i, T.2.comp (Fin.strictMono_succAbove i)⟩) =
        (I.1.map (homOfLE hσL).op).hom (g T) := by
      rw [hgT, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_zsmul, cg_res_comp]
    have hc : (I.1.map (homOfLE (hσL.trans (cg_L_le_cons V T.1))).op).hom
        (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ T.1), hx⟩) =
        c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ T.1), hx⟩ :=
      cg_res_self I.1 _ _ _
    have hgT2 := hpt T hx (cg_L_le_cons V T.1) (cg_L_le_Q V T.1)
    rw [Fin.sum_univ_succ]
    rw [hB0, cg_res_comp]
    simp only [Fin.val_zero, pow_zero, one_smul]
    simp only [hBi, map_neg, Fin.val_succ, cg_sign, cg_res_comp]
    rw [hsum, hgT2, map_sub, cg_res_comp, cg_res_comp, hc]
    abel
  · obtain ⟨T, rfl⟩ := cg_split_succ x hx h0
    have hterm : ∀ k : Fin (p + 1 + 1 + 1),
        (I.1.map (homOfLE (inter_le V (Fin.succ ∘ T.1) k)).op).hom
            (b ⟨(Fin.succ ∘ T.1) ∘ k.succAbove, hx.comp (Fin.strictMono_succAbove k)⟩) =
          (I.1.map (homOfLE (inter_le (V ∘ Fin.succ) T.1 k)).op).hom
            (b' ⟨T.1 ∘ k.succAbove, T.2.comp (Fin.strictMono_succAbove k)⟩) := by
      intro k
      rw [hA _ (hx.comp (Fin.strictMono_succAbove k))
        ⟨T.1 ∘ k.succAbove, T.2.comp (Fin.strictMono_succAbove k)⟩ rfl
        (cg_inter_tail V _ _ rfl)]
      exact cg_res_comp I.1 _ _ _
    simp only [hterm]
    have hbT := congrArg (fun φ => φ ⟨T.1, T.2⟩) hb'
    simp only [altD, AltCochain.restrict] at hbT
    exact hbT
end N7
theorem cech_glue : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n + 1) → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 1 + 1)) (b' : AltCochain I.1 (V ∘ Fin.succ) (p + 1)) (hb' : altD I.1 (V ∘ Fin.succ) (p + 1) b' = AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ) c) (g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) (p + 1)) (hpt : ∀ (τ : {τ : Fin (p + 1 + 1) → Fin n // StrictMono τ}) (hm : StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (p + 1 + 2) → Fin (n + 1))) (h1 : inter (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (p + 1 + 2) → Fin (n + 1))) (h2 : inter (fun i : Fin n => V 0 ⊓ V i.succ) τ.1 ≤ inter (V ∘ Fin.succ) τ.1), g τ = (I.1.map (homOfLE h1).op).hom (c ⟨_, hm⟩) - (I.1.map (homOfLE h2).op).hom (b' τ)) (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V i.succ) p) (hh : altD I.1 (fun i : Fin n => V 0 ⊓ V i.succ) p h = g), ∃ b : AltCochain I.1 V (p + 1), altD I.1 V (p + 1) b = c
  := @N7.cech_glue
namespace N2









/-- Step 2: every alternating cocycle of positive degree on a finite family of opens of M is a coboundary, by induction on the family size. -/
theorem cech_all_degrees : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (hyp : ∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤))) {n : ℕ} (V : Fin n → Opens M) (q : ℕ) (c : AltCochain I.1 V (q + 1)) (hc : altD I.1 V (q + 1) c = 0), ∃ b : AltCochain I.1 V q, altD I.1 V q b = c := by
  intro M I hyp n
  induction n with
  | zero =>
    intro V q c hc
    refine ⟨0, ?_⟩
    funext σ
    exact (σ.1 0).elim0
  | succ n ih =>
    intro V q
    cases q with
    | zero =>
      intro c hc
      exact cech_H1 M I hyp V c hc
    | succ p =>
      intro c hc
      obtain ⟨b1, hb1⟩ := ih (V ∘ Fin.succ) (p + 1) (AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono Fin.succ Fin.strictMono_succ) c) (restrict_cocycle_succ M I V (p + 1) c hc)
      obtain ⟨g, hg, hgpt⟩ := cech_link M I V (p + 1) c hc b1 hb1
      obtain ⟨h, hh⟩ := ih (fun i : Fin n => V 0 ⊓ V i.succ) p g hg
      exact cech_glue M I V p c b1 hb1 g hgpt h hh
end N2
theorem cech_all_degrees : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M)
    (hyp : ∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤)))
    {n : ℕ} (V : Fin n → Opens M) (q : ℕ) (c : AltCochain I.1 V (q + 1)) (hc : altD I.1 V (q + 1) c = 0),
    ∃ b : AltCochain I.1 V q, altD I.1 V q b = c
  := @N2.cech_all_degrees
namespace N3
theorem restrict_cocycle : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M) {n : ℕ} (s : Fin n ↪o ι) (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)) (hc : altD I.1 𝔘 (p + 1) c = 0), altD I.1 (𝔘 ∘ s) (p + 1) (AltCochain.restrict I.1 𝔘 s c) = 0 := by
  intro M I ι _ 𝔘 n s p c hc
  funext σ
  exact congrFun hc ⟨s ∘ σ.1, s.strictMono.comp σ.2⟩
end N3
theorem restrict_cocycle : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {ι : Type u} [LinearOrder ι]
    (𝔘 : ι → Opens M) {n : ℕ} (s : Fin n ↪o ι) (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1))
    (hc : altD I.1 𝔘 (p + 1) c = 0),
    altD I.1 (𝔘 ∘ s) (p + 1) (AltCochain.restrict I.1 𝔘 s c) = 0
  := @N3.restrict_cocycle
namespace N4
theorem finite_subcover_fin : ∀ (M : TopCat.{u}) [CompactSpace M] {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M) (h : ⨆ i, 𝔘 i = ⊤), ∃ (n : ℕ) (s : Fin n ↪o ι), ⨆ k, 𝔘 (s k) = ⊤ := by
  intro M _ ι _ 𝔘 h
  have hcov : (Set.univ : Set M) ⊆ ⋃ i, (𝔘 i : Set M) := by
    intro x _
    have hx : x ∈ (⨆ i, 𝔘 i : Opens M) := by simp [h]
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (𝔘 i : Set M)) (fun i => (𝔘 i).isOpen) hcov
  refine ⟨t.card, t.orderEmbOfFin rfl, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨i, hit, hxi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  have hr : i ∈ Set.range (t.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin t rfl]; exact hit
  obtain ⟨k, rfl⟩ := hr
  exact Opens.mem_iSup.mpr ⟨k, hxi⟩
end N4
theorem finite_subcover_fin : ∀ (M : TopCat.{u}) [CompactSpace M] {ι : Type u} [LinearOrder ι]
    (𝔘 : ι → Opens M) (h : ⨆ i, 𝔘 i = ⊤),
    ∃ (n : ℕ) (s : Fin n ↪o ι), ⨆ k, 𝔘 (s k) = ⊤
  := @N4.finite_subcover_fin
namespace N0























theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c := by
  intro M _ I hyp ι _ 𝔘 hcov p c hc
  obtain ⟨n, s, hs⟩ := finite_subcover_fin M 𝔘 hcov
  obtain ⟨b, hb⟩ := cech_all_degrees M I hyp (𝔘 ∘ s) p (AltCochain.restrict I.1 𝔘 s c) (restrict_cocycle M I 𝔘 s p c hc)
  exact ⟨n, s, hs, b, hb⟩
end N0
theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c
  := @N0.cech_acyclic_of_surjective_sections
#print axioms cech_acyclic_of_surjective_sections
