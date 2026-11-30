import Mathlib

/-! Čech-chain target K3, team run V02 (platform v9.3, 4 Haiku workers, medium effort, the author's outline as hints v3).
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

namespace N18
theorem h1_zdata : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (c : AltCochain I.1 V 1) (hc : altD I.1 V 1 c = 0)
    (hi : ∀ α γ : Fin n, V α ⊓ V γ ≤ ChainCech.inter V ![α, γ])
    (hs : ∀ α γ : Fin n, α < γ → StrictMono (![α, γ] : Fin 2 → Fin n)),
    ∃ z : ∀ α γ : Fin n, I.1.obj (op (V α ⊓ V γ)),
      (∀ α, z α α = 0) ∧
      (∀ α γ, (I.1.map (homOfLE (le_of_eq (inf_comm (V α) (V γ)))).op) (z γ α) = -z α γ) ∧
      (∀ α β γ,
        (I.1.map (homOfLE (show V α ⊓ V β ⊓ V γ ≤ V α ⊓ V γ from le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op) (z α γ)
          = (I.1.map (homOfLE (show V α ⊓ V β ⊓ V γ ≤ V α ⊓ V β from inf_le_left)).op) (z α β)
            + (I.1.map (homOfLE (show V α ⊓ V β ⊓ V γ ≤ V β ⊓ V γ from le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op) (z β γ)) ∧
      (∀ α γ (h : α < γ), (I.1.map (homOfLE (hi α γ)).op) (c ⟨![α, γ], hs α γ h⟩) = z α γ) := by
  intro M I n V c hc hi hs
  have comp : ∀ (O P Q : Opens M) (h1 : O ≤ P) (h2 : P ≤ Q) (x : I.1.obj (op Q)),
      I.1.map (homOfLE h1).op (I.1.map (homOfLE h2).op x) = I.1.map (homOfLE (h1.trans h2)).op x :=
    fun O P Q h1 h2 x => (ConcreteCategory.congr_hom (I.1.map_comp (homOfLE h2).op (homOfLE h1).op) x).symm
  let z : ∀ x y : Fin n, I.1.obj (op (V x ⊓ V y)) := fun x y =>
    if h : x < y then I.1.map (homOfLE (hi x y)).op (c ⟨![x, y], hs x y h⟩)
    else if h' : y < x then
      -I.1.map (homOfLE (le_trans (le_of_eq (inf_comm (V x) (V y))) (hi y x))).op (c ⟨![y, x], hs y x h'⟩)
    else 0
  have hz_lt : ∀ x y (h : x < y), z x y = I.1.map (homOfLE (hi x y)).op (c ⟨![x, y], hs x y h⟩) :=
    fun x y h => dif_pos h
  have hz_gt : ∀ x y (h : y < x), z x y =
      -I.1.map (homOfLE (le_trans (le_of_eq (inf_comm (V x) (V y))) (hi y x))).op (c ⟨![y, x], hs y x h⟩) := by
    intro x y h
    show (if h1 : x < y then _ else if h' : y < x then _ else _) = _
    rw [dif_neg (not_lt.mpr h.le), dif_pos h]
  have hz_eq : ∀ x, z x x = 0 := by
    intro x
    show (if h1 : x < x then _ else if h' : x < x then _ else _) = _
    rw [dif_neg (lt_irrefl x), dif_neg (lt_irrefl x)]
  have anti : ∀ x y, (I.1.map (homOfLE (le_of_eq (inf_comm (V x) (V y)))).op) (z y x) = -z x y := by
    intro x y
    rcases lt_trichotomy x y with h | rfl | h
    · rw [hz_gt y x h, map_neg, comp _ _ _ _ _ _, hz_lt x y h]
    · rw [hz_eq, map_zero, neg_zero]
    · rw [hz_lt y x h, hz_gt x y h, neg_neg, comp _ _ _ _ _ _]
  let rzO : ∀ (O : Opens M) (x y : Fin n), O ≤ V x → O ≤ V y → I.1.obj (op O) :=
    fun O x y hx hy => I.1.map (homOfLE (le_inf hx hy)).op (z x y)
  have rzA : ∀ (O : Opens M) (x y : Fin n) (hx : O ≤ V x) (hy : O ≤ V y),
      rzO O y x hy hx = -rzO O x y hx hy := by
    intro O x y hx hy
    show I.1.map (homOfLE (le_inf hy hx)).op (z y x) = -I.1.map (homOfLE (le_inf hx hy)).op (z x y)
    calc I.1.map (homOfLE (le_inf hy hx)).op (z y x)
        = I.1.map (homOfLE (le_inf hx hy)).op
            (I.1.map (homOfLE (le_of_eq (inf_comm (V x) (V y)))).op (z y x)) :=
          (comp _ _ _ (le_inf hx hy) (le_of_eq (inf_comm (V x) (V y))) _).symm
      _ = I.1.map (homOfLE (le_inf hx hy)).op (-z x y) := by rw [anti x y]
      _ = -I.1.map (homOfLE (le_inf hx hy)).op (z x y) := map_neg _ _
  have rzD : ∀ (O : Opens M) (x : Fin n) (hx hy : O ≤ V x), rzO O x x hx hy = 0 := by
    intro O x hx hy
    show I.1.map (homOfLE (le_inf hx hy)).op (z x x) = 0
    rw [hz_eq, map_zero]
  have hE : ∀ (O : Opens M) (x y : Fin n) (hxy : x < y) (hx : O ≤ V x) (hy : O ≤ V y),
      rzO O x y hx hy = I.1.map (homOfLE ((le_inf hx hy).trans (hi x y))).op (c ⟨![x, y], hs x y hxy⟩) := by
    intro O x y hxy hx hy
    show I.1.map (homOfLE (le_inf hx hy)).op (z x y) = _
    rw [hz_lt x y hxy]
    exact comp _ _ _ _ _ _
  have alg : ∀ {A : Type u} [AddCommGroup A] (p q r : A), q - r + p = 0 → r = p + q := by
    intro A _ p q r h
    have h2 : r - (p + q) = -(q - r + p) := by abel
    rw [h, neg_zero] at h2
    exact sub_eq_zero.mp h2
  have sm_tri : ∀ p q r : Fin n, p < q → q < r → StrictMono (![p, q, r] : Fin 3 → Fin n) := by
    intro p q r hpq hqr
    refine Fin.strictMono_iff_lt_succ.2 (fun i => ?_)
    fin_cases i
    · exact hpq
    · exact hqr
  have rzS : ∀ (p q r : Fin n), p < q → q < r → ∀ (O : Opens M) (hp : O ≤ V p) (hq : O ≤ V q) (hr : O ≤ V r),
      rzO O p r hp hr = rzO O p q hp hq + rzO O q r hq hr := by
    intro p q r hpq hqr O hp hq hr
    have hO : O ≤ ChainCech.inter V ![p, q, r] := le_iInf fun k => by
      fin_cases k
      · exact hp
      · exact hq
      · exact hr
    have expand3 : ∀ (σ : {σ : Fin 3 → Fin n // StrictMono σ}), altD I.1 V 1 c σ =
        (I.1.map (homOfLE (ChainCech.inter_le V σ.1 0)).op).hom (c ⟨σ.1 ∘ Fin.succAbove 0, σ.2.comp (Fin.strictMono_succAbove 0)⟩)
        - (I.1.map (homOfLE (ChainCech.inter_le V σ.1 1)).op).hom (c ⟨σ.1 ∘ Fin.succAbove 1, σ.2.comp (Fin.strictMono_succAbove 1)⟩)
        + (I.1.map (homOfLE (ChainCech.inter_le V σ.1 2)).op).hom (c ⟨σ.1 ∘ Fin.succAbove 2, σ.2.comp (Fin.strictMono_succAbove 2)⟩) := by
      intro σ
      simp [altD, Fin.sum_univ_three, sub_eq_add_neg]
    have key_face : ∀ (k : Fin 3) (f : Fin 2 → Fin n) (pf : StrictMono f) (e : ![p, q, r] ∘ k.succAbove = f)
        (hO' : O ≤ ChainCech.inter V f),
        (I.1.map (homOfLE hO).op).hom ((I.1.map (homOfLE (ChainCech.inter_le V ![p, q, r] k)).op).hom
          (c ⟨![p, q, r] ∘ k.succAbove, (sm_tri p q r hpq hqr).comp (Fin.strictMono_succAbove k)⟩))
          = I.1.map (homOfLE hO').op (c ⟨f, pf⟩) := by
      intro k f pf e hO'
      subst e
      exact comp _ _ _ _ _ _
    have e0 : ![p, q, r] ∘ (0 : Fin 3).succAbove = ![q, r] := by
      funext i; fin_cases i <;> rfl
    have e1 : ![p, q, r] ∘ (1 : Fin 3).succAbove = ![p, r] := by
      funext i; fin_cases i <;> rfl
    have e2 : ![p, q, r] ∘ (2 : Fin 3).succAbove = ![p, q] := by
      funext i; fin_cases i <;> rfl
    have H : altD I.1 V 1 c ⟨![p, q, r], sm_tri p q r hpq hqr⟩ = 0 :=
      congrArg (fun f : AltCochain I.1 V (1 + 1) => f ⟨![p, q, r], sm_tri p q r hpq hqr⟩) hc
    rw [expand3] at H
    dsimp only at H
    have H2 := congrArg (I.1.map (homOfLE hO).op).hom H
    simp only [map_add, map_sub, map_zero] at H2
    rw [key_face 0 ![q, r] (hs q r hqr) e0 ((le_inf hq hr).trans (hi q r)),
      key_face 1 ![p, r] (hs p r (hpq.trans hqr)) e1 ((le_inf hp hr).trans (hi p r)),
      key_face 2 ![p, q] (hs p q hpq) e2 ((le_inf hp hq).trans (hi p q))] at H2
    rw [hE O p r (hpq.trans hqr) hp hr, hE O p q hpq hp hq, hE O q r hqr hq hr]
    exact alg _ _ _ H2
  have Kz : ∀ (O : Opens M) (α β γ : Fin n) (hα : O ≤ V α) (hβ : O ≤ V β) (hγ : O ≤ V γ),
      rzO O α γ hα hγ = rzO O α β hα hβ + rzO O β γ hβ hγ := by
    intro O α β γ hα hβ hγ
    rcases lt_trichotomy α β with h1 | h1 | h1 <;> rcases lt_trichotomy β γ with h2 | h2 | h2 <;>
      rcases lt_trichotomy α γ with h3 | h3 | h3
    · exact rzS α β γ h1 h2 O hα hβ hγ
    · exact absurd h3 (ne_of_lt (h1.trans h2))
    · exact (lt_asymm (h1.trans h2) h3).elim
    · subst h2; rw [rzD O β hβ hγ, add_zero]
    · exact absurd h1 (by rw [h2, ← h3]; exact lt_irrefl _)
    · exact (lt_asymm h1 (by rw [h2]; exact h3)).elim
    · rw [rzA O γ β hγ hβ, rzS α γ β h3 h2 O hα hγ hβ]; abel
    · subst h3; rw [rzD O α hα hγ, rzA O α β hα hβ]; abel
    · rw [rzA O γ α hγ hα, rzA O γ β hγ hβ, rzS γ α β h3 h1 O hγ hα hβ]; abel
    · subst h1; rw [rzD O α hα hβ, zero_add]
    · exact absurd h2 (by rw [← h1, h3]; exact lt_irrefl _)
    · exact (lt_asymm h2 (by rw [← h1]; exact h3)).elim
    · exact absurd h3 (by rw [h1, h2]; exact lt_irrefl _)
    · subst h1; subst h2; simp only [rzD, add_zero]
    · exact absurd h3 (by rw [h1, h2]; exact lt_irrefl _)
    · exact (lt_asymm h3 (by rw [h1]; exact h2)).elim
    · subst h1; subst h3; simp only [rzD, add_zero]
    · subst h1; simp only [rzD, zero_add]
    · rw [rzA O β α hβ hα, rzS β α γ h1 h3 O hβ hα hγ]; abel
    · subst h3; rw [rzD O α hα hγ, rzA O α β hα hβ]; abel
    · rw [rzA O γ α hγ hα, rzA O β α hβ hα, rzS β γ α h2 h3 O hβ hγ hα]; abel
    · exact (lt_asymm h1 (by rw [h2]; exact h3)).elim
    · exact absurd h1 (by rw [h2, ← h3]; exact lt_irrefl _)
    · subst h2; simp only [rzD, add_zero]
    · exact (lt_asymm (h2.trans h1) h3).elim
    · exact (lt_irrefl γ (by have := h2.trans h1; rw [h3] at this; exact this)).elim
    · rw [rzA O γ α hγ hα, rzA O β α hβ hα, rzA O γ β hγ hβ, rzS γ β α h2 h1 O hγ hβ hα]; abel
  have Ococ : ∀ (α β γ : Fin n) (O : Opens M) (h1 : O ≤ V α ⊓ V γ) (h2 : O ≤ V α ⊓ V β) (h3 : O ≤ V β ⊓ V γ),
      I.1.map (homOfLE h1).op (z α γ) = I.1.map (homOfLE h2).op (z α β) + I.1.map (homOfLE h3).op (z β γ) :=
    fun α β γ O h1 h2 h3 => Kz O α β γ (h1.trans inf_le_left) (h2.trans inf_le_right) (h1.trans inf_le_right)
  refine ⟨z, hz_eq, anti, fun α β γ => Ococ α β γ _ _ _ _, fun α γ h => (hz_lt α γ h).symm⟩
end N18
theorem h1_zdata : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (c : AltCochain I.1 V 1) (hc : altD I.1 V 1 c = 0)
    (hi : ∀ α γ : Fin n, V α ⊓ V γ ≤ ChainCech.inter V ![α, γ])
    (hs : ∀ α γ : Fin n, α < γ → StrictMono (![α, γ] : Fin 2 → Fin n)),
    ∃ z : ∀ α γ : Fin n, I.1.obj (op (V α ⊓ V γ)),
      (∀ α, z α α = 0) ∧
      (∀ α γ, (I.1.map (homOfLE (le_of_eq (inf_comm (V α) (V γ)))).op) (z γ α) = -z α γ) ∧
      (∀ α β γ,
        (I.1.map (homOfLE (show V α ⊓ V β ⊓ V γ ≤ V α ⊓ V γ from le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op) (z α γ)
          = (I.1.map (homOfLE (show V α ⊓ V β ⊓ V γ ≤ V α ⊓ V β from inf_le_left)).op) (z α β)
            + (I.1.map (homOfLE (show V α ⊓ V β ⊓ V γ ≤ V β ⊓ V γ from le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op) (z β γ)) ∧
      (∀ α γ (h : α < γ), (I.1.map (homOfLE (hi α γ)).op) (c ⟨![α, γ], hs α γ h⟩) = z α γ)
  := @N18.h1_zdata
namespace N20
theorem h1_assemble : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (c : AltCochain I.1 V 1)
    (z : ∀ α γ : Fin n, I.1.obj (op (V α ⊓ V γ))) (hz_diag : ∀ α, z α α = 0)
    (hi : ∀ α γ : Fin n, V α ⊓ V γ ≤ ChainCech.inter V ![α, γ])
    (hs : ∀ α γ : Fin n, α < γ → StrictMono (![α, γ] : Fin 2 → Fin n))
    (hz_c : ∀ α γ (h : α < γ), (I.1.map (homOfLE (hi α γ)).op) (c ⟨![α, γ], hs α γ h⟩) = z α γ)
    (W : Opens M) (Vs : Fin n → Opens ↑((Opens.toTopCat M).obj W))
    (hle : ∀ α γ : Fin n, V α ⊓ V γ ≤ W.isOpenEmbedding.functor.obj (Vs α) ⊓ V γ)
    (y : ∀ α : Fin n, (restr W (cech0Sheaf I V)).1.obj (op (Vs α)))
    (hy_comp : ∀ α γ, (I.1.map (homOfLE (hle α γ)).op)
          ((y α : ∀ γ' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj (Vs α) ⊓ V γ'))) γ) = z α γ)
    (y0 : (restr W (cech0Sheaf I V)).1.obj (op ⊤))
    (t : ∀ α : Fin n, (restr W I).1.obj (op (Vs α)))
    (ht : ∀ α : Fin n, (cechEps W I V).hom.app (op (Vs α)) (t α) =
      (restr W (cech0Sheaf I V)).1.map (homOfLE (le_top : Vs α ≤ ⊤)).op y0 - y α),
    ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c := by
  intro M I n V c z hz_diag hi hs hz_c W Vs hle y hy_comp y0 t ht
  have comp : ∀ (O P Q : Opens M) (h1 : O ≤ P) (h2 : P ≤ Q) (x : I.1.obj (op Q)),
      I.1.map (homOfLE h1).op (I.1.map (homOfLE h2).op x) = I.1.map (homOfLE (h1.trans h2)).op x :=
    fun O P Q h1 h2 x => (ConcreteCategory.congr_hom (I.1.map_comp (homOfLE h2).op (homOfLE h1).op) x).symm
  have hid : ∀ (A : Opens M) (h : A ≤ A) (x : I.1.obj (op A)), I.1.map (homOfLE h).op x = x :=
    fun A h x => ConcreteCategory.congr_hom (I.1.map_id (op A)) x
  have inj : ∀ (P Q : Opens M) (h1 : Q ≤ P) (h2 : P ≤ Q) (x x' : I.1.obj (op Q)),
      I.1.map (homOfLE h2).op x = I.1.map (homOfLE h2).op x' → x = x' := by
    intro P Q h1 h2 x x' hxx
    have e1 : ∀ w : I.1.obj (op Q), I.1.map (homOfLE h1).op (I.1.map (homOfLE h2).op w) = w :=
      fun w => by rw [comp Q P Q h1 h2 w]; exact hid Q (h1.trans h2) w
    calc x = I.1.map (homOfLE h1).op (I.1.map (homOfLE h2).op x) := (e1 x).symm
      _ = I.1.map (homOfLE h1).op (I.1.map (homOfLE h2).op x') := by rw [hxx]
      _ = x' := e1 x'
  have hVF : ∀ x : Fin n, V x ≤ W.isOpenEmbedding.functor.obj (Vs x) :=
    fun x => (le_inf le_rfl le_rfl).trans ((hle x x).trans inf_le_left)
  have hVT : ∀ x : Fin n, V x ≤ W.isOpenEmbedding.functor.obj ⊤ :=
    fun x => (hVF x).trans (leOfHom (W.isOpenEmbedding.functor.map (homOfLE (le_top : Vs x ≤ ⊤))))
  have hVT2 : ∀ x : Fin n, V x ≤ W.isOpenEmbedding.functor.obj ⊤ ⊓ V x :=
    fun x => le_inf (hVT x) le_rfl
  let y0c : ∀ x : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj ⊤ ⊓ V x)) :=
    fun x => (y0 : ∀ γ' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj ⊤ ⊓ V γ'))) x
  let yy : ∀ (x : Fin n) (O : Opens M), O ≤ V x → I.1.obj (op O) :=
    fun x O h => I.1.map (homOfLE (h.trans (hVT2 x))).op (y0c x)
  let tt : ∀ (x : Fin n) (O : Opens M), O ≤ V x → I.1.obj (op O) :=
    fun x O h => I.1.map (homOfLE (h.trans (hVF x))).op (t x)
  have yy_res : ∀ (x : Fin n) (O O' : Opens M) (hOO : O' ≤ O) (h : O ≤ V x),
      I.1.map (homOfLE hOO).op (yy x O h) = yy x O' (hOO.trans h) :=
    fun x O O' hOO h => comp O' O _ hOO (h.trans (hVT2 x)) (y0c x)
  have hcomp : ∀ (x γ : Fin n) (O : Opens M) (h1 : O ≤ V x) (h2 : O ≤ V γ),
      tt x O h1 = yy γ O h2 - I.1.map (homOfLE (le_inf h1 h2)).op (z x γ) := by
    intro x γ O h1 h2
    let yx : ∀ γ' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj (Vs x) ⊓ V γ')) := y x
    let rR : I.1.obj (op (W.isOpenEmbedding.functor.obj (Vs x) ⊓ V γ)) :=
      I.1.map (homOfLE (inf_le_inf_right (V γ) (leOfHom (W.isOpenEmbedding.functor.map
          (homOfLE (le_top : Vs x ≤ ⊤)))))).op (y0c γ)
    have hc1 : I.1.map (homOfLE (inf_le_left : W.isOpenEmbedding.functor.obj (Vs x) ⊓ V γ ≤
          W.isOpenEmbedding.functor.obj (Vs x))).op (t x) =
        rR - yx γ :=
      congrArg (fun s : (restr W (cech0Sheaf I V)).1.obj (op (Vs x)) =>
        (s : ∀ γ' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj (Vs x) ⊓ V γ'))) γ) (ht x)
    have hO3 : O ≤ W.isOpenEmbedding.functor.obj (Vs x) ⊓ V γ := le_inf (h1.trans (hVF x)) h2
    have hc2 := congrArg (I.1.map (homOfLE hO3).op) hc1
    rw [map_sub] at hc2
    calc tt x O h1 = I.1.map (homOfLE hO3).op (I.1.map (homOfLE (inf_le_left : W.isOpenEmbedding.functor.obj (Vs x) ⊓ V γ ≤
          W.isOpenEmbedding.functor.obj (Vs x))).op (t x)) := (comp _ _ _ _ _ _).symm
      _ = I.1.map (homOfLE hO3).op rR - I.1.map (homOfLE hO3).op (yx γ) := hc2
      _ = yy γ O h2 - I.1.map (homOfLE (le_inf h1 h2)).op (z x γ) := by
        congr 1
        · exact comp _ _ _ _ _ _
        · rw [← hy_comp x γ, comp _ _ _ _ _ _]
  have hdiag : ∀ (x : Fin n) (O : Opens M) (h : O ≤ V x), tt x O h = yy x O h := by
    intro x O h
    rw [hcomp x x O h h, hz_diag, map_zero, sub_zero]
  let b : AltCochain I.1 V 0 := fun σ => yy (σ.1 0) (ChainCech.inter V σ.1) (iInf_le (fun k => V (σ.1 k)) 0)
  have hI : ∀ (α γ : Fin n), ChainCech.inter V ![α, γ] ≤ V α ⊓ V γ :=
    fun α γ => le_inf (iInf_le (fun k => V (![α, γ] k)) 0) (iInf_le (fun k => V (![α, γ] k)) 1)
  have hD : ∀ (α γ : Fin n) (h : α < γ),
      I.1.map (homOfLE (hi α γ)).op (altD I.1 V 0 b ⟨![α, γ], hs α γ h⟩) =
        yy γ (V α ⊓ V γ) inf_le_right - yy α (V α ⊓ V γ) inf_le_left := by
    intro α γ h
    unfold altD
    rw [Fin.sum_univ_two]
    simp only [b, Fin.val_zero, Fin.val_one, pow_zero, pow_one, neg_smul, one_smul, map_add, map_neg]
    rw [comp (V α ⊓ V γ) (ChainCech.inter V ![α, γ]) (ChainCech.inter V (![α, γ] ∘ Fin.succAbove 0))
          (hi α γ) (inter_le V ![α, γ] 0),
      comp (V α ⊓ V γ) (ChainCech.inter V ![α, γ]) (ChainCech.inter V (![α, γ] ∘ Fin.succAbove 1))
          (hi α γ) (inter_le V ![α, γ] 1)]
    rw [yy_res, yy_res, sub_eq_add_neg]
    all_goals first | rfl | exact iInf_le _ 0 | exact iInf_le _ 1
  have key : ∀ (α γ : Fin n) (h : α < γ),
      altD I.1 V 0 b ⟨![α, γ], hs α γ h⟩ = c ⟨![α, γ], hs α γ h⟩ := by
    intro α γ h
    apply inj (V α ⊓ V γ) (ChainCech.inter V ![α, γ]) (hI α γ) (hi α γ)
    rw [hz_c α γ h, hD α γ h]
    have hc := hcomp α γ (V α ⊓ V γ) inf_le_left inf_le_right
    rw [hdiag α (V α ⊓ V γ) inf_le_left] at hc
    rw [hc, hid (V α ⊓ V γ) (le_inf inf_le_left inf_le_right), sub_sub_cancel]
  refine ⟨b, ?_⟩
  funext σ
  obtain ⟨s, hs2⟩ := σ
  have hsf : s = ![s 0, s 1] := by
    funext i
    fin_cases i <;> rfl
  have e : (⟨s, hs2⟩ : {σ : Fin (0 + 1 + 1) → Fin n // StrictMono σ}) =
      ⟨![s 0, s 1], hs (s 0) (s 1) (hs2 (show (0 : Fin (0 + 1 + 1)) < 1 by decide))⟩ :=
    Subtype.ext hsf
  rw [e]
  exact key (s 0) (s 1) (hs2 (show (0 : Fin (0 + 1 + 1)) < 1 by decide))
end N20
theorem h1_assemble : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (c : AltCochain I.1 V 1)
    (z : ∀ α γ : Fin n, I.1.obj (op (V α ⊓ V γ))) (hz_diag : ∀ α, z α α = 0)
    (hi : ∀ α γ : Fin n, V α ⊓ V γ ≤ ChainCech.inter V ![α, γ])
    (hs : ∀ α γ : Fin n, α < γ → StrictMono (![α, γ] : Fin 2 → Fin n))
    (hz_c : ∀ α γ (h : α < γ), (I.1.map (homOfLE (hi α γ)).op) (c ⟨![α, γ], hs α γ h⟩) = z α γ)
    (W : Opens M) (Vs : Fin n → Opens ↑((Opens.toTopCat M).obj W))
    (hle : ∀ α γ : Fin n, V α ⊓ V γ ≤ W.isOpenEmbedding.functor.obj (Vs α) ⊓ V γ)
    (y : ∀ α : Fin n, (restr W (cech0Sheaf I V)).1.obj (op (Vs α)))
    (hy_comp : ∀ α γ, (I.1.map (homOfLE (hle α γ)).op)
          ((y α : ∀ γ' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj (Vs α) ⊓ V γ'))) γ) = z α γ)
    (y0 : (restr W (cech0Sheaf I V)).1.obj (op ⊤))
    (t : ∀ α : Fin n, (restr W I).1.obj (op (Vs α)))
    (ht : ∀ α : Fin n, (cechEps W I V).hom.app (op (Vs α)) (t α) =
      (restr W (cech0Sheaf I V)).1.map (homOfLE (le_top : Vs α ≤ ⊤)).op y0 - y α),
    ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c
  := @N20.h1_assemble
namespace N21
theorem h1_sections2 : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M) (z : ∀ α γ : Fin n, I.1.obj (op (V α ⊓ V γ))) (hz_diag : ∀ α, z α α = 0) (hz_anti : ∀ α γ, (I.1.map (homOfLE (le_of_eq (inf_comm (V α) (V γ)))).op) (z γ α) = -z α γ) (hz_cocycle : ∀ α β γ, (I.1.map (homOfLE (show V α ⊓ V β ⊓ V γ ≤ V α ⊓ V γ from le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op) (z α γ) = (I.1.map (homOfLE (show V α ⊓ V β ⊓ V γ ≤ V α ⊓ V β from inf_le_left)).op) (z α β) + (I.1.map (homOfLE (show V α ⊓ V β ⊓ V γ ≤ V β ⊓ V γ from le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op) (z β γ)) (W : Opens M) (Vs : Fin n → Opens ↑((Opens.toTopCat M).obj W)) (hle : ∀ α γ : Fin n, V α ⊓ V γ ≤ W.isOpenEmbedding.functor.obj (Vs α) ⊓ V γ) (hVs : ∀ α : Fin n, W.isOpenEmbedding.functor.obj (Vs α) = V α), ∃ y : ∀ α : Fin n, (restr W (cech0Sheaf I V)).1.obj (op (Vs α)), (∀ i j, (cokernel.π (cechEps W I V)).hom.app (op (Vs i ⊓ Vs j)) ((restr W (cech0Sheaf I V)).1.map (homOfLE inf_le_left).op (y i)) = (cokernel.π (cechEps W I V)).hom.app (op (Vs i ⊓ Vs j)) ((restr W (cech0Sheaf I V)).1.map (homOfLE inf_le_right).op (y j))) ∧ (∀ α γ, (I.1.map (homOfLE (hle α γ)).op) ((y α : ∀ γ' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj (Vs α) ⊓ V γ'))) γ) = z α γ) := by
  intro M I n V z hz_diag hz_anti hz_cocycle W Vs hle hVs
  have comp : ∀ (O P Q : Opens M) (h1 : O ≤ P) (h2 : P ≤ Q) (x : I.1.obj (op Q)),
      I.1.map (homOfLE h1).op (I.1.map (homOfLE h2).op x) = I.1.map (homOfLE (h1.trans h2)).op x :=
    fun O P Q h1 h2 x => (ConcreteCategory.congr_hom (I.1.map_comp (homOfLE h2).op (homOfLE h1).op) x).symm
  have hid : ∀ (A : Opens M) (h : A ≤ A) (x : I.1.obj (op A)), I.1.map (homOfLE h).op x = x :=
    fun A h x => ConcreteCategory.congr_hom (I.1.map_id (op A)) x
  have hW : ∀ (α γ : Fin n), W.isOpenEmbedding.functor.obj (Vs α) ⊓ V γ ≤ V α ⊓ V γ :=
    fun α γ => inf_le_inf_right (V γ) (hVs α).le
  let y : ∀ α : Fin n, (restr W (cech0Sheaf I V)).1.obj (op (Vs α)) :=
    fun α => (fun γ' : Fin n => I.1.map (homOfLE (hW α γ')).op (z α γ') :
      ∀ γ' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj (Vs α) ⊓ V γ')))
  have hyk : ∀ (α k : Fin n),
      (y α : ∀ γ' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj (Vs α) ⊓ V γ'))) k =
        I.1.map (homOfLE (hW α k)).op (z α k) := fun _ _ => rfl
  have hadd_k : ∀ (A : Opens ((Opens.toTopCat M).obj W)) (s t : (restr W (cech0Sheaf I V)).1.obj (op A)) (k : Fin n),
      ((s + t : (restr W (cech0Sheaf I V)).1.obj (op A)) :
          ∀ k' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj A ⊓ V k'))) k =
        ((s : ∀ k' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj A ⊓ V k'))) k) +
          ((t : ∀ k' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj A ⊓ V k'))) k) :=
    fun _ _ _ _ => rfl
  have hres_k : ∀ (A B : Opens ((Opens.toTopCat M).obj W)) (h : A ≤ B) (k : Fin n)
      (s : (restr W (cech0Sheaf I V)).1.obj (op B)),
      (((restr W (cech0Sheaf I V)).1.map (homOfLE h).op s : (restr W (cech0Sheaf I V)).1.obj (op A)) :
          ∀ k' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj A ⊓ V k'))) k =
        I.1.map (homOfLE (inf_le_inf_right (V k) (leOfHom (W.isOpenEmbedding.functor.map (homOfLE h))))).op
          ((s : ∀ k' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj B ⊓ V k'))) k) :=
    fun _ _ _ _ _ => rfl
  have hε_k : ∀ (U : Opens ((Opens.toTopCat M).obj W)) (k : Fin n) (w : (restr W I).1.obj (op U)),
      (((cechEps W I V).hom.app (op U) w : (restr W (cech0Sheaf I V)).1.obj (op U)) :
          ∀ k' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj U ⊓ V k'))) k =
        I.1.map (homOfLE (inf_le_left : W.isOpenEmbedding.functor.obj U ⊓ V k ≤ W.isOpenEmbedding.functor.obj U)).op w :=
    fun _ _ _ => rfl
  have hzero : ∀ (U : Opens ((Opens.toTopCat M).obj W)) (w : (restr W I).1.obj (op U)),
      (cokernel.π (cechEps W I V)).hom.app (op U) ((cechEps W I V).hom.app (op U) w) = 0 := by
    intro U w
    let G := sheafToPresheaf (Opens.grothendieckTopology ((Opens.toTopCat M).obj W)) AddCommGrpCat.{u} ⋙
      (evaluation _ AddCommGrpCat.{u}).obj (op U)
    have hG : G.map (cechEps W I V) ≫ G.map (cokernel.π (cechEps W I V)) = 0 := by
      rw [← G.map_comp, cokernel.condition, G.map_zero]
    exact ConcreteCategory.congr_hom hG w
  refine ⟨y, fun i j => ?_, fun α γ => ?_⟩
  · have hUV : W.isOpenEmbedding.functor.obj (Vs i ⊓ Vs j) ≤ V i ⊓ V j :=
      le_inf ((leOfHom (W.isOpenEmbedding.functor.map (homOfLE (inf_le_left : Vs i ⊓ Vs j ≤ Vs i)))).trans (hVs i).le)
        ((leOfHom (W.isOpenEmbedding.functor.map (homOfLE (inf_le_right : Vs i ⊓ Vs j ≤ Vs j)))).trans (hVs j).le)
    have hk : ∀ k : Fin n,
        I.1.map (homOfLE (le_inf ((inf_le_left.trans hUV).trans inf_le_left) inf_le_right :
          W.isOpenEmbedding.functor.obj (Vs i ⊓ Vs j) ⊓ V k ≤ V i ⊓ V k)).op (z i k) =
        I.1.map (homOfLE (le_inf ((inf_le_left.trans hUV).trans inf_le_right) inf_le_right :
          W.isOpenEmbedding.functor.obj (Vs i ⊓ Vs j) ⊓ V k ≤ V j ⊓ V k)).op (z j k) +
        I.1.map (homOfLE (inf_le_left.trans hUV : W.isOpenEmbedding.functor.obj (Vs i ⊓ Vs j) ⊓ V k ≤ V i ⊓ V j)).op
          (z i j) := by
      intro k
      have cyc := congrArg (I.1.map (homOfLE (le_inf (inf_le_left.trans hUV) inf_le_right :
          W.isOpenEmbedding.functor.obj (Vs i ⊓ Vs j) ⊓ V k ≤ V i ⊓ V j ⊓ V k)).op) (hz_cocycle i j k)
      rw [map_add, comp _ _ _ _ _ _, comp _ _ _ _ _ _, comp _ _ _ _ _ _] at cyc
      rw [cyc, add_comm]
    have hcl : (restr W (cech0Sheaf I V)).1.map (homOfLE (inf_le_left : Vs i ⊓ Vs j ≤ Vs i)).op (y i) =
        (restr W (cech0Sheaf I V)).1.map (homOfLE (inf_le_right : Vs i ⊓ Vs j ≤ Vs j)).op (y j) +
        (cechEps W I V).hom.app (op (Vs i ⊓ Vs j)) (I.1.map (homOfLE hUV).op (z i j)) := by
      funext k
      rw [hadd_k, hres_k, hres_k, hε_k (Vs i ⊓ Vs j) k (I.1.map (homOfLE hUV).op (z i j) :
        (restr W I).1.obj (op (Vs i ⊓ Vs j))), hyk, hyk, comp _ _ _ _ _ _, comp _ _ _ _ _ _,
        comp _ _ _ _ _ _]
      exact hk k
    have hπ := hzero (Vs i ⊓ Vs j) (I.1.map (homOfLE hUV).op (z i j))
    rw [hcl, map_add, hπ, add_zero]
  · show I.1.map (homOfLE (hle α γ)).op (I.1.map (homOfLE (hW α γ)).op (z α γ)) = z α γ
    rw [comp _ _ _ _ _ _, hid _ _ _]
end N21
theorem h1_sections2 : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin n → Opens M)
    (z : ∀ α γ : Fin n, I.1.obj (op (V α ⊓ V γ)))
    (hz_diag : ∀ α, z α α = 0)
    (hz_anti : ∀ α γ, (I.1.map (homOfLE (le_of_eq (inf_comm (V α) (V γ)))).op) (z γ α) = -z α γ)
    (hz_cocycle : ∀ α β γ,
        (I.1.map (homOfLE (show V α ⊓ V β ⊓ V γ ≤ V α ⊓ V γ from le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op) (z α γ)
          = (I.1.map (homOfLE (show V α ⊓ V β ⊓ V γ ≤ V α ⊓ V β from inf_le_left)).op) (z α β)
            + (I.1.map (homOfLE (show V α ⊓ V β ⊓ V γ ≤ V β ⊓ V γ from le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op) (z β γ))
    (W : Opens M) (Vs : Fin n → Opens ↑((Opens.toTopCat M).obj W))
    (hle : ∀ α γ : Fin n, V α ⊓ V γ ≤ W.isOpenEmbedding.functor.obj (Vs α) ⊓ V γ)
    (hVs : ∀ α : Fin n, W.isOpenEmbedding.functor.obj (Vs α) = V α),
    ∃ y : ∀ α : Fin n, (restr W (cech0Sheaf I V)).1.obj (op (Vs α)),
      (∀ i j, (cokernel.π (cechEps W I V)).hom.app (op (Vs i ⊓ Vs j))
          ((restr W (cech0Sheaf I V)).1.map (homOfLE inf_le_left).op (y i)) =
        (cokernel.π (cechEps W I V)).hom.app (op (Vs i ⊓ Vs j))
          ((restr W (cech0Sheaf I V)).1.map (homOfLE inf_le_right).op (y j))) ∧
      (∀ α γ, (I.1.map (homOfLE (hle α γ)).op)
          ((y α : ∀ γ' : Fin n, I.1.obj (op (W.isOpenEmbedding.functor.obj (Vs α) ⊓ V γ'))) γ) = z α γ)
  := @N21.h1_sections2
namespace N1
theorem exact_gen {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (ε : A ⟶ B) [Mono ε]
    (U : Opens X) (y : B.1.obj (op U)) (hy : (cokernel.π ε).hom.app (op U) y = 0) :
    ∃ s : A.1.obj (op U), (ε.hom.app (op U)) s = y := by
  have hk := Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel ε)
  let G := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    (evaluation _ AddCommGrpCat.{u}).obj (op U)
  have hG := isLimitForkMapOfIsLimit' G _ hk
  let S := ShortComplex.mk (G.map ε) (G.map (cokernel.π ε))
    (by rw [← G.map_comp, cokernel.condition, G.map_zero])
  have hS : S.Exact := S.exact_of_f_is_kernel hG
  exact (ShortComplex.ab_exact_iff S).mp hS y hy

theorem inter2 {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] (U : ι → Opens X) (a b : ι) :
    ChainCech.inter U ![a, b] = U a ⊓ U b := by
  unfold ChainCech.inter
  apply le_antisymm
  · exact le_inf (iInf_le _ 0) (iInf_le _ 1)
  · exact le_iInf fun k => by fin_cases k <;> simp

theorem sm2 {ι : Type v} [LinearOrder ι] {a b : ι} (h : a < b) : StrictMono (![a, b] : Fin 2 → ι) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem glue_gen {X : TopCat.{u}} (A B : TopCat.Sheaf AddCommGrpCat.{u} X) (ε : A ⟶ B) [Mono ε]
    {n : ℕ} (U : Fin n → Opens X) (hU : ⨆ k, U k = ⊤)
    (hsurj : Function.Surjective ((cokernel.π ε).hom.app (op ⊤)))
    (y : ∀ k, B.1.obj (op (U k)))
    (hy : ∀ i j, (cokernel.π ε).hom.app (op (U i ⊓ U j)) (B.1.map (homOfLE inf_le_left).op (y i)) =
      (cokernel.π ε).hom.app (op (U i ⊓ U j)) (B.1.map (homOfLE inf_le_right).op (y j))) :
    ∃ y0 : B.1.obj (op ⊤), ∀ k, ∃ t : A.1.obj (op (U k)),
      (ε.hom.app (op (U k))) t = B.1.map (homOfLE (le_top : U k ≤ ⊤)).op y0 - y k := by
  have hcompat : TopCat.Presheaf.IsCompatible (cokernel ε).1 U
      (fun k => (cokernel.π ε).hom.app (op (U k)) (y k)) := by
    intro i j
    have h1 := (ConcreteCategory.congr_hom
      ((cokernel.π ε).hom.naturality ((U i).infLELeft (U j)).op) (y i)).symm
    have h2 := (ConcreteCategory.congr_hom
      ((cokernel.π ε).hom.naturality ((U i).infLERight (U j)).op) (y j)).symm
    exact h1.trans ((hy i j).trans h2.symm)
  obtain ⟨σ, hσ⟩ := (TopCat.Sheaf.existsUnique_gluing' (cokernel ε) U ⊤
    (fun k => homOfLE (le_top : U k ≤ ⊤)) (le_of_eq hU.symm) _ hcompat).exists
  obtain ⟨y0, hy0⟩ := hsurj σ
  refine ⟨y0, fun k => ?_⟩
  have hnat : (cokernel.π ε).hom.app (op (U k)) (B.1.map (homOfLE (le_top : U k ≤ ⊤)).op y0) =
      (cokernel ε).1.map (homOfLE (le_top : U k ≤ ⊤)).op ((cokernel.π ε).hom.app (op ⊤) y0) :=
    ConcreteCategory.congr_hom
      ((cokernel.π ε).hom.naturality (homOfLE (le_top : U k ≤ ⊤)).op) y0
  have hd : (cokernel.π ε).hom.app (op (U k))
      (B.1.map (homOfLE (le_top : U k ≤ ⊤)).op y0 - y k) = 0 := by
    rw [map_sub, hnat, hy0, sub_eq_zero]
    exact hσ k
  obtain ⟨t, ht⟩ := exact_gen A B ε (U k) _ hd
  exact ⟨t, ht⟩





















































theorem h1_vanish : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤))) → ∀ {n : ℕ} (V : Fin n → Opens M) (c : AltCochain I.1 V 1), altD I.1 V 1 c = 0 → ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c := by
  intro M I hyp n V c hc
  obtain ⟨W, hW⟩ : ∃ W : Opens M, W = ⨆ k, V k := ⟨_, rfl⟩
  have hVW : ∀ k, V k ≤ W := fun k => by rw [hW]; exact le_iSup V k
  let Vs : Fin n → Opens ↑((Opens.toTopCat M).obj W) := fun k =>
    ⟨Subtype.val ⁻¹' (V k : Set M), (V k).isOpen.preimage continuous_subtype_val⟩
  have hVs : ∀ k, W.isOpenEmbedding.functor.obj (Vs k) = V k := by
    intro k
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hVW k hx⟩, hx, rfl⟩
  have hcov : ⨆ k, Vs k = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have hxW : x.1 ∈ ⨆ k, V k := by rw [← hW]; exact x.2
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hxW
    exact Opens.mem_iSup.mpr ⟨k, hk⟩
  have hmono : Mono (cechEps W I V) := cechEps_mono W I V (le_of_eq hW)
  have := hmono
  have hsurj := hyp W (restr W (cech0Sheaf I V)) (cechEps W I V)
  have hi : ∀ α γ : Fin n, V α ⊓ V γ ≤ ChainCech.inter V ![α, γ] :=
    fun α γ => le_of_eq (inter2 V α γ).symm
  have hs : ∀ α γ : Fin n, α < γ → StrictMono (![α, γ] : Fin 2 → Fin n) :=
    fun α γ h => sm2 h
  have hle : ∀ α γ : Fin n, V α ⊓ V γ ≤ W.isOpenEmbedding.functor.obj (Vs α) ⊓ V γ :=
    fun α γ => le_of_eq (by rw [hVs α])
  obtain ⟨z, hz_diag, hz_anti, hz_cocycle, hz_c⟩ := h1_zdata M I V c hc hi hs
  obtain ⟨y, hy_compat, hy_comp⟩ := h1_sections2 M I V z hz_diag hz_anti hz_cocycle W Vs hle hVs
  obtain ⟨y0, hy0⟩ := glue_gen (restr W I) (restr W (cech0Sheaf I V)) (cechEps W I V) Vs hcov hsurj y hy_compat
  choose t ht using hy0
  exact h1_assemble M I V c z hz_diag hi hs hz_c W Vs hle y hy_comp y0 t ht
end N1
theorem h1_vanish : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M),
    (∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i],
      Function.Surjective ((cokernel.π i).hom.app (op ⊤))) →
    ∀ {n : ℕ} (V : Fin n → Opens M) (c : AltCochain I.1 V 1), altD I.1 V 1 c = 0 →
    ∃ b : AltCochain I.1 V 0, altD I.1 V 0 b = c
  := @N1.h1_vanish
namespace N5
theorem restrict_zero_tail : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n + 1) → Opens M) (p : ℕ),
    AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ) (0 : AltCochain I.1 V p) = 0 := by
  intro M I n V p
  funext σ
  rfl
end N5
theorem restrict_zero_tail : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n + 1) → Opens M) (p : ℕ),
    AltCochain.restrict I.1 V ((OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (0 : AltCochain I.1 V p) = 0
  := @N5.restrict_zero_tail
namespace N6
theorem altD_restrict_tail : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n + 1) → Opens M) (p : ℕ) (c : AltCochain I.1 V p),
    altD I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) p (AltCochain.restrict I.1 V ((OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) c) = AltCochain.restrict I.1 V ((OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (altD I.1 V p c) := by
  intro M I n V p c
  funext σ
  rfl
end N6
theorem altD_restrict_tail : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {n : ℕ} (V : Fin (n + 1) → Opens M) (p : ℕ) (c : AltCochain I.1 V p),
    altD I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) p (AltCochain.restrict I.1 V ((OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) c) = AltCochain.restrict I.1 V ((OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (altD I.1 V p c)
  := @N6.altD_restrict_tail
namespace N8
theorem fact_cons : ∀ (n : ℕ) (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}),
    StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1)) := by
  intro n q τ a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ j => simpa using Fin.succ_pos (τ.1 j)
  | succ i =>
    cases b using Fin.cases with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ j =>
      simp only [Fin.cons_succ, Function.comp_apply]
      exact Fin.succ_lt_succ_iff.mpr (τ.2 (Fin.succ_lt_succ_iff.mp hab))
end N8
theorem fact_cons : ∀ (n : ℕ) (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}),
    StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))
  := @N8.fact_cons
namespace N9
theorem fact_succ : ∀ (n : ℕ) (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}),
    StrictMono (Fin.succ ∘ τ.1 : Fin (q + 1) → Fin (n + 1)) := by
  intro n q τ a b hab
  exact Fin.succ_lt_succ_iff.mpr (τ.2 hab)
end N9
theorem fact_succ : ∀ (n : ℕ) (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}),
    StrictMono (Fin.succ ∘ τ.1 : Fin (q + 1) → Fin (n + 1))
  := @N9.fact_succ
namespace N10
theorem fact_Lc : ∀ (M : TopCat.{u}) (n : ℕ) (V : Fin (n + 1) → Opens M) (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}),
    inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1)) := by
  intro M n V q τ
  unfold inter
  refine le_iInf fun k => ?_
  cases k using Fin.cases with
  | zero => exact (iInf_le _ 0).trans inf_le_left
  | succ i => exact (iInf_le _ i).trans inf_le_right
end N10
theorem fact_Lc : ∀ (M : TopCat.{u}) (n : ℕ) (V : Fin (n + 1) → Opens M) (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}),
    inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))
  := @N10.fact_Lc
namespace N11
theorem fact_Lb : ∀ (M : TopCat.{u}) (n : ℕ) (V : Fin (n + 1) → Opens M) (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1 := by
  intro M n V q τ
  unfold inter
  exact iInf_mono fun k => inf_le_right
end N11
theorem fact_Lb : ∀ (M : TopCat.{u}) (n : ℕ) (V : Fin (n + 1) → Opens M) (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}),
    inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1
  := @N11.fact_Lb
namespace N12
theorem fact_Tb : ∀ (M : TopCat.{u}) (n : ℕ) (V : Fin (n + 1) → Opens M) (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter V (Fin.succ ∘ τ.1 : Fin (q + 1) → Fin (n + 1)) ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1 := by
  intro M n V q τ
  exact le_rfl
end N12
theorem fact_Tb : ∀ (M : TopCat.{u}) (n : ℕ) (V : Fin (n + 1) → Opens M) (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}),
    inter V (Fin.succ ∘ τ.1 : Fin (q + 1) → Fin (n + 1)) ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1
  := @N12.fact_Tb
namespace N13
theorem fact_Ab : ∀ (M : TopCat.{u}) (n : ℕ) (V : Fin (n + 1) → Opens M) (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}),
    inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1)) ≤ inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 := by
  intro M n V q τ
  unfold inter
  refine le_iInf fun j => le_inf ?_ ?_
  · exact iInf_le _ 0
  · exact iInf_le _ (Fin.succ j)
end N13
theorem fact_Ab : ∀ (M : TopCat.{u}) (n : ℕ) (V : Fin (n + 1) → Opens M) (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}),
    inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1)) ≤ inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1
  := @N13.fact_Ab
namespace N14
theorem link_cochain_exists : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 2)) (b' : AltCochain I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1)) (hcons : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (hLc : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (hLb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1), ∃ g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) (p + 1), ∀ τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}, g ⟨τ.1, τ.2⟩ = (I.1.map (homOfLE (hLc (p + 1) τ)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1), hcons (p + 1) τ⟩) - (I.1.map (homOfLE (hLb (p + 1) τ)).op).hom (b' ⟨τ.1, τ.2⟩) := by
  intro M I n V p c b' hcons hLc hLb
  exact ⟨fun σ => (I.1.map (homOfLE (hLc (p + 1) σ)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ σ.1), hcons (p + 1) σ⟩) - (I.1.map (homOfLE (hLb (p + 1) σ)).op).hom (b' ⟨σ.1, σ.2⟩), fun τ => rfl⟩
end N14
theorem link_cochain_exists : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (p : ℕ)
    (c : AltCochain I.1 V (p + 2)) (b' : AltCochain I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1))
    (hcons : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1)))
    (hLc : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1)))
    (hLb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1),
    ∃ g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) (p + 1),
      ∀ τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}, g ⟨τ.1, τ.2⟩ =
        (I.1.map (homOfLE (hLc (p + 1) τ)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1), hcons (p + 1) τ⟩)
          - (I.1.map (homOfLE (hLb (p + 1) τ)).op).hom (b' ⟨τ.1, τ.2⟩)
  := @N14.link_cochain_exists
namespace N15
theorem gi_rcomp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) =
      (F.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op = F.map (homOfLE (h1.trans h2)).op := by
    rw [← F.map_comp]; rfl
  exact congrArg (fun φ => φ.hom x) e

theorem gi_rid {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (A : Opens X)
    (h : A ≤ A) (x : F.obj (op A)) : (F.map (homOfLE h).op).hom x = x := by
  have e : F.map (homOfLE h).op = 𝟙 (F.obj (op A)) := F.map_id (op A)
  rw [e]; rfl

theorem gi_UL (M : TopCat.{u}) (n : ℕ) (V : Fin (n + 1) → Opens M) (p : ℕ)
    (τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}) :
    inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (p + 3) → Fin (n + 1)) ≤
      inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 := by
  unfold inter
  exact le_iInf fun j => le_inf (iInf_le _ 0) (iInf_le _ (Fin.succ j))

theorem gi_decomp (n m : ℕ) (σ : Fin (m + 1) → Fin (n + 1)) (hσ : StrictMono σ) :
    (∃ τ : Fin m → Fin n, StrictMono τ ∧ σ = Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ)) ∨
      (∃ τ : Fin (m + 1) → Fin n, StrictMono τ ∧ σ = Fin.succ ∘ τ) := by
  by_cases h0 : σ 0 = 0
  · left
    have hpos : ∀ j : Fin m, 0 < (σ j.succ).val := fun j => by
      have h1 : σ 0 < σ j.succ := hσ (Fin.succ_pos j)
      rw [h0] at h1
      exact h1
    refine ⟨fun j => ⟨(σ j.succ).val - 1, ?_⟩, ?_, ?_⟩
    · have := (σ j.succ).isLt
      have := hpos j
      omega
    · intro a b hab
      have h1 : σ a.succ < σ b.succ := hσ (Fin.succ_lt_succ_iff.mpr hab)
      have h2 : (σ a.succ).val < (σ b.succ).val := h1
      have := hpos a
      show (σ a.succ).val - 1 < (σ b.succ).val - 1
      omega
    · funext i
      induction i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact h0
      | succ j =>
        rw [Fin.cons_succ]
        apply Fin.ext
        show (σ j.succ).val = ((σ j.succ).val - 1) + 1
        have := hpos j
        omega
  · right
    have hpos : ∀ j : Fin (m + 1), 0 < (σ j).val := fun j => by
      have h1 : σ 0 ≤ σ j := hσ.monotone (Fin.zero_le j)
      have h2 : (σ 0).val ≠ 0 := fun h => h0 (Fin.ext h)
      have h3 : (σ 0).val ≤ (σ j).val := h1
      omega
    refine ⟨fun j => ⟨(σ j).val - 1, ?_⟩, ?_, ?_⟩
    · have := (σ j).isLt
      have := hpos j
      omega
    · intro a b hab
      have h1 : σ a < σ b := hσ hab
      have h2 : (σ a).val < (σ b).val := h1
      have := hpos a
      show (σ a).val - 1 < (σ b).val - 1
      omega
    · funext i
      apply Fin.ext
      show (σ i).val = ((σ i).val - 1) + 1
      have := hpos i
      omega
theorem gi_sign {X : Type _} [AddCommGroup X] (j : ℕ) (y : X) :
    ((-1 : ℤ) ^ (j + 1)) • (-y) = ((-1 : ℤ) ^ j) • y := by
  rw [pow_succ, mul_smul, neg_one_smul, neg_neg]

theorem gi_heq {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) {q : ℕ} (c : AltCochain F U q) (f g : Fin (q + 1) → ι) (hf : StrictMono f)
    (hg : StrictMono g) (e : f = g) : HEq (c ⟨f, hf⟩) (c ⟨g, hg⟩) := by
  subst e; rfl

theorem gi_cast {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {U A B : Opens X}
    (hUA : U ≤ A) (hUB : U ≤ B) (hAB : A = B) (x : F.obj (op A)) (y : F.obj (op B))
    (hxy : HEq x y) :
    (F.map (homOfLE hUA).op).hom x = (F.map (homOfLE hUB).op).hom y := by
  subst hAB
  rw [eq_of_heq hxy]

theorem gi_sg {X : Type _} [AddCommGroup X] (j : ℕ) (x : X) :
    ((-1 : ℤ) ^ (j + 1)) • x = -(((-1 : ℤ) ^ j) • x) := by
  rw [pow_succ, mul_smul, neg_one_smul, smul_neg]

theorem link_cocycle : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 2)) (hc : altD I.1 V (p + 2) c = 0) (b' : AltCochain I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1)) (hb' : altD I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1) b' = AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ) c) (hcons : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (hLc : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (hLb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1) (g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) (p + 1)) (hg : ∀ τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}, g ⟨τ.1, τ.2⟩ = (I.1.map (homOfLE (hLc (p + 1) τ)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1), hcons (p + 1) τ⟩) - (I.1.map (homOfLE (hLb (p + 1) τ)).op).hom (b' ⟨τ.1, τ.2⟩)), altD I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) (p + 1) g = 0 := by
  intro M I n V p c hc b' hb' hcons hLc hLb g hg
  apply funext
  rintro ⟨τ, hτ⟩
  have hcτ : StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 4) → Fin (n + 1)) :=
    hcons (p + 2) ⟨τ, hτ⟩
  have hgk : ∀ k : Fin (p + 3), g ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩ =
      (I.1.map (homOfLE (hLc (p + 1) ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩)).op).hom
        (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ (τ ∘ k.succAbove)),
          hcons (p + 1) ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩⟩) -
      (I.1.map (homOfLE (hLb (p + 1) ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩)).op).hom
        (b' ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩) :=
    fun k => hg ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩
  -- the b'-side: restrict the identity altD b' = restrict c at τ
  have hB : ∑ k : Fin (p + 3), ((-1 : ℤ) ^ (k : ℕ)) •
      (I.1.map (homOfLE ((inter_le (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ k).trans
        (hLb (p + 1) ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩))).op).hom
        (b' ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩) =
      (I.1.map (homOfLE (hLb (p + 2) ⟨τ, hτ⟩)).op).hom
        (AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ) c ⟨τ, hτ⟩) := by
    have h1 := congrArg (fun x => (I.1.map (homOfLE (hLb (p + 2) ⟨τ, hτ⟩)).op).hom x)
      (congrFun hb' ⟨τ, hτ⟩)
    dsimp only [altD] at h1
    simp only [map_sum, map_zsmul, gi_rcomp] at h1
    exact h1
  -- the c-side: the cocycle condition of c at cons 0 (succ ∘ τ), restricted to the link
  have htj : ∀ j : Fin (p + 3),
      (I.1.map (homOfLE ((hLc (p + 2) ⟨τ, hτ⟩).trans
          (inter_le V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 4) → Fin (n + 1)) (Fin.succ j)))).op).hom
        (c ⟨(Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 4) → Fin (n + 1)) ∘ (Fin.succ j).succAbove,
          hcτ.comp (Fin.strictMono_succAbove (Fin.succ j))⟩) =
      (I.1.map (homOfLE ((inter_le (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ j).trans
          (hLc (p + 1) ⟨τ ∘ j.succAbove, hτ.comp (Fin.strictMono_succAbove j)⟩))).op).hom
        (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ (τ ∘ j.succAbove)),
          hcons (p + 1) ⟨τ ∘ j.succAbove, hτ.comp (Fin.strictMono_succAbove j)⟩⟩) := by
    intro j
    have hfun : (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 4) → Fin (n + 1)) ∘ (Fin.succ j).succAbove =
        Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ (τ ∘ j.succAbove)) := by
      funext x
      induction x using Fin.cases with
      | zero => simp
      | succ x' => simp [Fin.succ_succAbove_succ]
    have hAB := congrArg (ChainCech.inter V) hfun
    exact gi_cast I.1 _ _ hAB _ _ (gi_heq I.1 V c _ _ (hcτ.comp (Fin.strictMono_succAbove (Fin.succ j)))
      (hcons (p + 1) ⟨τ ∘ j.succAbove, hτ.comp (Fin.strictMono_succAbove j)⟩) hfun)
  -- the c-side, as a sum over the cocycle condition
  have hz : (∑ k : Fin (p + 4), ((-1 : ℤ) ^ (k : ℕ)) •
      (I.1.map (homOfLE (inter_le V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 4) → Fin (n + 1)) k)).op).hom
        (c ⟨(Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 4) → Fin (n + 1)) ∘ k.succAbove,
          hcτ.comp (Fin.strictMono_succAbove k)⟩)) = 0 :=
    congrFun hc ⟨_, hcτ⟩
  have hz2 := congrArg (fun x => (I.1.map (homOfLE (hLc (p + 2) ⟨τ, hτ⟩)).op).hom x) hz
  simp only [map_sum, map_zsmul, map_zero, gi_rcomp] at hz2
  rw [Fin.sum_univ_succ] at hz2
  have t0 : (I.1.map (homOfLE ((hLc (p + 2) ⟨τ, hτ⟩).trans
        (inter_le V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 4) → Fin (n + 1)) 0))).op).hom
        (c ⟨(Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 4) → Fin (n + 1)) ∘ (0 : Fin (p + 4)).succAbove,
          hcτ.comp (Fin.strictMono_succAbove 0)⟩) =
      (I.1.map (homOfLE (hLb (p + 2) ⟨τ, hτ⟩)).op).hom
        (AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ) c ⟨τ, hτ⟩) :=
    rfl
  have hA : ∑ k : Fin (p + 3), ((-1 : ℤ) ^ (k : ℕ)) •
      (I.1.map (homOfLE ((inter_le (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ k).trans
        (hLc (p + 1) ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩))).op).hom
        (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ (τ ∘ k.succAbove)),
          hcons (p + 1) ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩⟩) =
      (I.1.map (homOfLE (hLb (p + 2) ⟨τ, hτ⟩)).op).hom
        (AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ) c ⟨τ, hτ⟩) := by
    simp only [htj, t0, Fin.val_zero, Fin.val_succ, pow_zero, one_smul, gi_sg, Finset.sum_neg_distrib] at hz2
    exact (add_neg_eq_zero.mp hz2).symm
  dsimp only [altD]
  simp only [hgk, smul_sub, map_sub, Finset.sum_sub_distrib, gi_rcomp]
  exact sub_eq_zero.mpr (hA.trans hB.symm)
end N15
theorem link_cocycle : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (p : ℕ)
    (c : AltCochain I.1 V (p + 2)) (hc : altD I.1 V (p + 2) c = 0)
    (b' : AltCochain I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1))
    (hb' : altD I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1) b' = AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ) c)
    (hcons : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (hLc : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (hLb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1)
    (g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) (p + 1))
    (hg : ∀ τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}, g ⟨τ.1, τ.2⟩ =
        (I.1.map (homOfLE (hLc (p + 1) τ)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1), hcons (p + 1) τ⟩)
          - (I.1.map (homOfLE (hLb (p + 1) τ)).op).hom (b' ⟨τ.1, τ.2⟩)),
    altD I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) (p + 1) g = 0
  := @N15.link_cocycle
namespace N16
theorem gi_decomp (n m : ℕ) (σ : Fin (m + 1) → Fin (n + 1)) (hσ : StrictMono σ) :
    (∃ τ : Fin m → Fin n, StrictMono τ ∧ σ = Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ)) ∨
      (∃ τ : Fin (m + 1) → Fin n, StrictMono τ ∧ σ = Fin.succ ∘ τ) := by
  by_cases h0 : σ 0 = 0
  · left
    have hpos : ∀ j : Fin m, 0 < (σ j.succ).val := fun j => by
      have h1 : σ 0 < σ j.succ := hσ (Fin.succ_pos j)
      rw [h0] at h1
      exact h1
    refine ⟨fun j => ⟨(σ j.succ).val - 1, ?_⟩, ?_, ?_⟩
    · have := (σ j.succ).isLt
      have := hpos j
      omega
    · intro a b hab
      have h1 : σ a.succ < σ b.succ := hσ (Fin.succ_lt_succ_iff.mpr hab)
      have h2 : (σ a.succ).val < (σ b.succ).val := h1
      have := hpos a
      show (σ a.succ).val - 1 < (σ b.succ).val - 1
      omega
    · funext i
      induction i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact h0
      | succ j =>
        rw [Fin.cons_succ]
        apply Fin.ext
        show (σ j.succ).val = ((σ j.succ).val - 1) + 1
        have := hpos j
        omega
  · right
    have hpos : ∀ j : Fin (m + 1), 0 < (σ j).val := fun j => by
      have h1 : σ 0 ≤ σ j := hσ.monotone (Fin.zero_le j)
      have h2 : (σ 0).val ≠ 0 := fun h => h0 (Fin.ext h)
      have h3 : (σ 0).val ≤ (σ j).val := h1
      omega
    refine ⟨fun j => ⟨(σ j).val - 1, ?_⟩, ?_, ?_⟩
    · have := (σ j).isLt
      have := hpos j
      omega
    · intro a b hab
      have h1 : σ a < σ b := hσ hab
      have h2 : (σ a).val < (σ b).val := h1
      have := hpos a
      show (σ a).val - 1 < (σ b).val - 1
      omega
    · funext i
      apply Fin.ext
      show (σ i).val = ((σ i).val - 1) + 1
      have := hpos i
      omega

theorem glue_exists : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (p : ℕ) (b' : AltCochain I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1)) (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) p) (hsucc : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), StrictMono (Fin.succ ∘ τ.1 : Fin (q + 1) → Fin (n + 1))) (hcons : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (hTb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter V (Fin.succ ∘ τ.1 : Fin (q + 1) → Fin (n + 1)) ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1) (hAb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1)) ≤ inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1), ∃ b : AltCochain I.1 V (p + 1), (∀ τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}, b ⟨Fin.succ ∘ τ.1, hsucc (p + 1) τ⟩ = (I.1.map (homOfLE (hTb (p + 1) τ)).op).hom (b' ⟨τ.1, τ.2⟩)) ∧ (∀ τ : {τ : Fin (p + 1) → Fin n // StrictMono τ}, b ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1), hcons p τ⟩ = -(I.1.map (homOfLE (hAb p τ)).op).hom (h ⟨τ.1, τ.2⟩)) := by
  intro M I n V p b' h hsucc hcons hTb hAb
  have decC : ∀ σ : {σ : Fin (p + 2) → Fin (n + 1) // StrictMono σ}, σ.1 0 = 0 →
      ∃ τ : {τ : Fin (p + 1) → Fin n // StrictMono τ}, σ.1 = Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) := by
    intro σ h0
    rcases gi_decomp n (p + 1) σ.1 σ.2 with ⟨τ, hτ, e⟩ | ⟨τ, hτ, e⟩
    · exact ⟨⟨τ, hτ⟩, e⟩
    · exfalso
      apply Fin.succ_ne_zero (τ 0)
      calc Fin.succ (τ 0) = (Fin.succ ∘ τ) 0 := rfl
        _ = σ.1 0 := by rw [e]
        _ = 0 := h0
  have decT : ∀ σ : {σ : Fin (p + 2) → Fin (n + 1) // StrictMono σ}, ¬ σ.1 0 = 0 →
      ∃ τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}, σ.1 = Fin.succ ∘ τ.1 := by
    intro σ h0
    rcases gi_decomp n (p + 1) σ.1 σ.2 with ⟨τ, hτ, e⟩ | ⟨τ, hτ, e⟩
    · exfalso
      apply h0
      rw [e]
      exact Fin.cons_zero _ _
    · exact ⟨⟨τ, hτ⟩, e⟩
  have transB : ∀ (A : Opens M) (τ1 τ2 : {τ : Fin (p + 2) → Fin n // StrictMono τ}), τ1 = τ2 →
      ∀ (hle1 : A ≤ ChainCech.inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ1.1)
        (hle2 : A ≤ ChainCech.inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ2.1),
      I.1.map (homOfLE hle1).op (b' τ1) = I.1.map (homOfLE hle2).op (b' τ2) := by
    intro A τ1 τ2 e hle1 hle2
    subst e
    rfl
  have transH : ∀ (A : Opens M) (τ1 τ2 : {τ : Fin (p + 1) → Fin n // StrictMono τ}), τ1 = τ2 →
      ∀ (hle1 : A ≤ ChainCech.inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ1.1)
        (hle2 : A ≤ ChainCech.inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ2.1),
      I.1.map (homOfLE hle1).op (h τ1) = I.1.map (homOfLE hle2).op (h τ2) := by
    intro A τ1 τ2 e hle1 hle2
    subst e
    rfl
  have hAσ : ∀ (σ : {σ : Fin (p + 2) → Fin (n + 1) // StrictMono σ}) (h0 : σ.1 0 = 0),
      ChainCech.inter V σ.1 ≤ ChainCech.inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) (Classical.choose (decC σ h0)).1 :=
    fun σ h0 => (le_of_eq (congrArg (ChainCech.inter V) (Classical.choose_spec (decC σ h0)))).trans (hAb p _)
  have hTσ : ∀ (σ : {σ : Fin (p + 2) → Fin (n + 1) // StrictMono σ}) (h0 : ¬ σ.1 0 = 0),
      ChainCech.inter V σ.1 ≤ ChainCech.inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (Classical.choose (decT σ h0)).1 :=
    fun σ h0 => (le_of_eq (congrArg (ChainCech.inter V) (Classical.choose_spec (decT σ h0)))).trans (hTb (p + 1) _)
  obtain ⟨b, hbdef⟩ : ∃ b : AltCochain I.1 V (p + 1), ∀ σ : {σ : Fin (p + 2) → Fin (n + 1) // StrictMono σ},
      b σ = if h0 : σ.1 0 = 0 then
          -(I.1.map (homOfLE (hAσ σ h0)).op) (h (Classical.choose (decC σ h0)))
        else (I.1.map (homOfLE (hTσ σ h0)).op) (b' (Classical.choose (decT σ h0))) :=
    ⟨fun σ => if h0 : σ.1 0 = 0 then
          -(I.1.map (homOfLE (hAσ σ h0)).op) (h (Classical.choose (decC σ h0)))
        else (I.1.map (homOfLE (hTσ σ h0)).op) (b' (Classical.choose (decT σ h0))), fun σ => rfl⟩
  refine ⟨b, fun τ => ?_, fun τ => ?_⟩
  · have hne : ¬ (Fin.succ ∘ τ.1 : Fin (p + 2) → Fin (n + 1)) 0 = 0 := Fin.succ_ne_zero (τ.1 0)
    rw [hbdef]
    dsimp only
    rw [dif_neg hne]
    have e : Classical.choose (decT ⟨Fin.succ ∘ τ.1, hsucc (p + 1) τ⟩ hne) = τ :=
      Subtype.ext (funext fun j => Fin.succ_injective _
        (congrFun (Classical.choose_spec (decT ⟨Fin.succ ∘ τ.1, hsucc (p + 1) τ⟩ hne)).symm j))
    exact transB _ _ _ e _ _
  · have hpos : (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (p + 2) → Fin (n + 1)) 0 = 0 :=
      Fin.cons_zero _ _
    rw [hbdef]
    dsimp only
    rw [dif_pos hpos]
    congr 1
    have e : Classical.choose (decC ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1), hcons p τ⟩ hpos) = τ :=
      Subtype.ext (funext fun j => Fin.succ_injective _ (by
        have := congrFun (Classical.choose_spec (decC ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1), hcons p τ⟩ hpos)) j.succ
        simp only [Fin.cons_succ, Function.comp] at this
        exact this.symm))
    exact transH _ _ _ e _ _
end N16
theorem glue_exists : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (p : ℕ)
    (b' : AltCochain I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1))
    (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) p)
    (hsucc : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), StrictMono (Fin.succ ∘ τ.1 : Fin (q + 1) → Fin (n + 1)))
    (hcons : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1)))
    (hTb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter V (Fin.succ ∘ τ.1 : Fin (q + 1) → Fin (n + 1)) ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1)
    (hAb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1)) ≤ inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1),
    ∃ b : AltCochain I.1 V (p + 1),
      (∀ τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}, b ⟨Fin.succ ∘ τ.1, hsucc (p + 1) τ⟩ =
          (I.1.map (homOfLE (hTb (p + 1) τ)).op).hom (b' ⟨τ.1, τ.2⟩)) ∧
      (∀ τ : {τ : Fin (p + 1) → Fin n // StrictMono τ}, b ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1), hcons p τ⟩ =
          -(I.1.map (homOfLE (hAb p τ)).op).hom (h ⟨τ.1, τ.2⟩))
  := @N16.glue_exists
namespace N17
theorem gi_rcomp {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj (op C)) :
    (F.map (homOfLE h1).op).hom ((F.map (homOfLE h2).op).hom x) =
      (F.map (homOfLE (h1.trans h2)).op).hom x := by
  have e : F.map (homOfLE h2).op ≫ F.map (homOfLE h1).op = F.map (homOfLE (h1.trans h2)).op := by
    rw [← F.map_comp]; rfl
  exact congrArg (fun φ => φ.hom x) e

theorem gi_rid {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) (A : Opens X)
    (h : A ≤ A) (x : F.obj (op A)) : (F.map (homOfLE h).op).hom x = x := by
  have e : F.map (homOfLE h).op = 𝟙 (F.obj (op A)) := F.map_id (op A)
  rw [e]; rfl

theorem gi_UL (M : TopCat.{u}) (n : ℕ) (V : Fin (n + 1) → Opens M) (p : ℕ)
    (τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}) :
    inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (p + 3) → Fin (n + 1)) ≤
      inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 := by
  unfold inter
  exact le_iInf fun j => le_inf (iInf_le _ 0) (iInf_le _ (Fin.succ j))

theorem gi_decomp (n m : ℕ) (σ : Fin (m + 1) → Fin (n + 1)) (hσ : StrictMono σ) :
    (∃ τ : Fin m → Fin n, StrictMono τ ∧ σ = Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ)) ∨
      (∃ τ : Fin (m + 1) → Fin n, StrictMono τ ∧ σ = Fin.succ ∘ τ) := by
  by_cases h0 : σ 0 = 0
  · left
    have hpos : ∀ j : Fin m, 0 < (σ j.succ).val := fun j => by
      have h1 : σ 0 < σ j.succ := hσ (Fin.succ_pos j)
      rw [h0] at h1
      exact h1
    refine ⟨fun j => ⟨(σ j.succ).val - 1, ?_⟩, ?_, ?_⟩
    · have := (σ j.succ).isLt
      have := hpos j
      omega
    · intro a b hab
      have h1 : σ a.succ < σ b.succ := hσ (Fin.succ_lt_succ_iff.mpr hab)
      have h2 : (σ a.succ).val < (σ b.succ).val := h1
      have := hpos a
      show (σ a.succ).val - 1 < (σ b.succ).val - 1
      omega
    · funext i
      induction i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact h0
      | succ j =>
        rw [Fin.cons_succ]
        apply Fin.ext
        show (σ j.succ).val = ((σ j.succ).val - 1) + 1
        have := hpos j
        omega
  · right
    have hpos : ∀ j : Fin (m + 1), 0 < (σ j).val := fun j => by
      have h1 : σ 0 ≤ σ j := hσ.monotone (Fin.zero_le j)
      have h2 : (σ 0).val ≠ 0 := fun h => h0 (Fin.ext h)
      have h3 : (σ 0).val ≤ (σ j).val := h1
      omega
    refine ⟨fun j => ⟨(σ j).val - 1, ?_⟩, ?_, ?_⟩
    · have := (σ j).isLt
      have := hpos j
      omega
    · intro a b hab
      have h1 : σ a < σ b := hσ hab
      have h2 : (σ a).val < (σ b).val := h1
      have := hpos a
      show (σ a).val - 1 < (σ b).val - 1
      omega
    · funext i
      apply Fin.ext
      show (σ i).val = ((σ i).val - 1) + 1
      have := hpos i
      omega
theorem gi_sign {X : Type _} [AddCommGroup X] (j : ℕ) (y : X) :
    ((-1 : ℤ) ^ (j + 1)) • (-y) = ((-1 : ℤ) ^ j) • y := by
  rw [pow_succ, mul_smul, neg_one_smul, neg_neg]

theorem gi_heq {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : ι → Opens X) {q : ℕ} (c : AltCochain F U q) (f g : Fin (q + 1) → ι) (hf : StrictMono f)
    (hg : StrictMono g) (e : f = g) : HEq (c ⟨f, hf⟩) (c ⟨g, hg⟩) := by
  subst e; rfl

theorem gi_cast {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) {U A B : Opens X}
    (hUA : U ≤ A) (hUB : U ≤ B) (hAB : A = B) (x : F.obj (op A)) (y : F.obj (op B))
    (hxy : HEq x y) :
    (F.map (homOfLE hUA).op).hom x = (F.map (homOfLE hUB).op).hom y := by
  subst hAB
  rw [eq_of_heq hxy]
theorem glue_identity : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (p : ℕ) (c : AltCochain I.1 V (p + 2)) (b' : AltCochain I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1)) (hb' : altD I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1) b' = AltCochain.restrict I.1 V ((OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) c) (hcons : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (hsucc : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), StrictMono (Fin.succ ∘ τ.1 : Fin (q + 1) → Fin (n + 1))) (hLc : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (hLb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1) (hTb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter V (Fin.succ ∘ τ.1 : Fin (q + 1) → Fin (n + 1)) ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1) (hAb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1)) ≤ inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1) (g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) (p + 1)) (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) p) (hh : altD I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) p h = g) (hg : ∀ τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}, g ⟨τ.1, τ.2⟩ = (I.1.map (homOfLE (hLc (p + 1) τ)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1), hcons (p + 1) τ⟩) - (I.1.map (homOfLE (hLb (p + 1) τ)).op).hom (b' ⟨τ.1, τ.2⟩)) (b : AltCochain I.1 V (p + 1)) (hbS : ∀ τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}, b ⟨Fin.succ ∘ τ.1, hsucc (p + 1) τ⟩ = (I.1.map (homOfLE (hTb (p + 1) τ)).op).hom (b' ⟨τ.1, τ.2⟩)) (hbC : ∀ τ : {τ : Fin (p + 1) → Fin n // StrictMono τ}, b ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1), hcons p τ⟩ = -(I.1.map (homOfLE (hAb p τ)).op).hom (h ⟨τ.1, τ.2⟩)), altD I.1 V (p + 1) b = c := by
  intro M I n V p c b' hb' hcons hsucc hLc hLb hTb hAb g h hh hg b hbS hbC
  apply funext
  rintro ⟨σ, hσ⟩
  rcases gi_decomp n (p + 2) σ hσ with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
  · -- cons case: σ = 0 :: succ ∘ τ
    have hUL := gi_UL M n V p ⟨τ, hτ⟩
    have hULc := hLc (p + 1) ⟨τ, hτ⟩
    dsimp only [altD]
    rw [Fin.sum_univ_succ]
    have hb0 : b ⟨(Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 3) → Fin (n + 1)) ∘
        Fin.succAbove (0 : Fin (p + 3)), hσ.comp (Fin.strictMono_succAbove _)⟩ =
        (I.1.map (homOfLE (hTb (p + 1) ⟨τ, hτ⟩)).op).hom (b' ⟨τ, hτ⟩) := hbS ⟨τ, hτ⟩
    have t0 : (I.1.map (homOfLE (inter_le V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 3) → Fin (n + 1)) 0)).op).hom
        (b ⟨(Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 3) → Fin (n + 1)) ∘
          Fin.succAbove (0 : Fin (p + 3)), hσ.comp (Fin.strictMono_succAbove _)⟩) =
        (I.1.map (homOfLE (le_trans (inter_le V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 3) → Fin (n + 1)) 0)
          (hTb (p + 1) ⟨τ, hτ⟩))).op).hom (b' ⟨τ, hτ⟩) := by
      rw [hb0]
      exact gi_rcomp I.1 _ _ _
    rw [t0]
    have ti : ∀ i : Fin (p + 2),
        ((-1 : ℤ) ^ ((Fin.succ i : Fin (p + 3)) : ℕ)) •
          (I.1.map (homOfLE (inter_le V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 3) → Fin (n + 1)) (Fin.succ i))).op).hom
            (b ⟨(Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 3) → Fin (n + 1)) ∘ (Fin.succ i).succAbove,
              hσ.comp (Fin.strictMono_succAbove _)⟩) =
        ((-1 : ℤ) ^ (i : ℕ)) •
          (I.1.map (homOfLE (hUL.trans (inter_le (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ i))).op).hom
            (h ⟨τ ∘ i.succAbove, hτ.comp (Fin.strictMono_succAbove i)⟩) := by
      intro i
      have hfun : (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 3) → Fin (n + 1)) ∘
          (Fin.succ i).succAbove = Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ (τ ∘ i.succAbove)) := by
        funext x
        induction x using Fin.cases with
        | zero => simp
        | succ x' => simp [Fin.succ_succAbove_succ]
      have hA := congrArg (inter V) hfun
      have hUB := le_of_le_of_eq
        (inter_le V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 3) → Fin (n + 1)) (Fin.succ i)) hA
      rw [gi_cast I.1 (inter_le V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ) : Fin (p + 3) → Fin (n + 1))
        (Fin.succ i)) hUB hA _ _
        (gi_heq I.1 V b _ _ (hσ.comp (Fin.strictMono_succAbove (Fin.succ i)))
          (hcons p ⟨τ ∘ i.succAbove, hτ.comp (Fin.strictMono_succAbove i)⟩) hfun)]
      have hbCi := hbC ⟨τ ∘ i.succAbove, hτ.comp (Fin.strictMono_succAbove i)⟩
      dsimp only at hbCi
      rw [hbCi, map_neg, Fin.val_succ, gi_sign]
      congr 1
      exact gi_rcomp I.1 _ _ _
    rw [Finset.sum_congr rfl (fun i _ => ti i)]
    simp only [Fin.val_zero, pow_zero, one_smul]
    have hE := congrFun hh ⟨τ, hτ⟩
    rw [hg ⟨τ, hτ⟩] at hE
    have A1 : (I.1.map (homOfLE hUL).op).hom (altD I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) p h ⟨τ, hτ⟩) =
        ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
          (I.1.map (homOfLE (hUL.trans (inter_le (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ k))).op).hom
            (h ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩) := by
      dsimp only [altD]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_zsmul]
      congr 1
      exact gi_rcomp I.1 _ _ _
    have A2 : (I.1.map (homOfLE hUL).op).hom ((I.1.map (homOfLE hULc).op).hom
        (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ), hcons (p + 1) ⟨τ, hτ⟩⟩)) =
        c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ), hσ⟩ := by
      exact (gi_rcomp I.1 _ _ _).trans (gi_rid I.1 _ (le_refl _) _)
    have A3 : (I.1.map (homOfLE hUL).op).hom ((I.1.map (homOfLE (hLb (p + 1) ⟨τ, hτ⟩)).op).hom (b' ⟨τ, hτ⟩)) =
        (I.1.map (homOfLE (hUL.trans (hLb (p + 1) ⟨τ, hτ⟩))).op).hom (b' ⟨τ, hτ⟩) :=
      gi_rcomp I.1 _ _ _
    have A4 : ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) •
          (I.1.map (homOfLE (hUL.trans (inter_le (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ k))).op).hom
            (h ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩) =
        c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ), hσ⟩ -
          (I.1.map (homOfLE (hUL.trans (hLb (p + 1) ⟨τ, hτ⟩))).op).hom (b' ⟨τ, hτ⟩) := by
      rw [← A1, hE, map_sub, A2, A3]
    rw [A4]
    abel
  · -- avoid case: σ = succ ∘ τ, τ : Fin (p+3) → Fin n
    have hk : ∀ k : Fin (p + 3),
        ((-1 : ℤ) ^ (k : ℕ)) •
          (I.1.map (homOfLE (inter_le V (Fin.succ ∘ τ) k)).op).hom
            (b ⟨(Fin.succ ∘ τ) ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩) =
        ((-1 : ℤ) ^ (k : ℕ)) •
          (I.1.map (homOfLE (le_trans (inter_le V (Fin.succ ∘ τ) k)
            (hTb (p + 1) ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩))).op).hom
            (b' ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩) := by
      intro k
      have hbk : b ⟨(Fin.succ ∘ τ) ∘ k.succAbove, hσ.comp (Fin.strictMono_succAbove k)⟩ =
          (I.1.map (homOfLE (hTb (p + 1) ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩)).op).hom
            (b' ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩) :=
        hbS ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩
      rw [hbk]
      congr 1
      exact gi_rcomp I.1 _ _ _
    dsimp only [altD]
    rw [Finset.sum_congr rfl (fun k _ => hk k)]
    have key : altD I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1) b'
        ⟨τ, hτ⟩ = AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ) c ⟨τ, hτ⟩ :=
      congrFun hb' ⟨τ, hτ⟩
    have A5 : (I.1.map (homOfLE (hTb (p + 2) ⟨τ, hτ⟩)).op).hom (altD I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1) b' ⟨τ, hτ⟩) =
        ∑ k : Fin (p + 3), ((-1 : ℤ) ^ (k : ℕ)) •
          (I.1.map (homOfLE (le_trans (hTb (p + 2) ⟨τ, hτ⟩) (inter_le (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ k))).op).hom
            (b' ⟨τ ∘ k.succAbove, hτ.comp (Fin.strictMono_succAbove k)⟩) := by
      dsimp only [altD]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_zsmul]
      congr 1
      exact gi_rcomp I.1 _ _ _
    have A6 : (I.1.map (homOfLE (hTb (p + 2) ⟨τ, hτ⟩)).op).hom (AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ) c ⟨τ, hτ⟩) =
        c ⟨Fin.succ ∘ τ, hσ⟩ :=
      gi_rid I.1 _ (le_refl _) _
    rw [← A5, key, A6]
end N17
theorem glue_identity : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (p : ℕ)
    (c : AltCochain I.1 V (p + 2))
    (b' : AltCochain I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1))
    (hb' : altD I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1) b' = AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ) c)
    (hcons : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), StrictMono (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (hsucc : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), StrictMono (Fin.succ ∘ τ.1 : Fin (q + 1) → Fin (n + 1))) (hLc : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1))) (hLb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1 ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1) (hTb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter V (Fin.succ ∘ τ.1 : Fin (q + 1) → Fin (n + 1)) ≤ inter (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) τ.1) (hAb : ∀ (q : ℕ) (τ : {τ : Fin (q + 1) → Fin n // StrictMono τ}), inter V (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1) : Fin (q + 2) → Fin (n + 1)) ≤ inter (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) τ.1)
    (g : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) (p + 1))
    (h : AltCochain I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) p) (hh : altD I.1 (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) p h = g)
    (hg : ∀ τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}, g ⟨τ.1, τ.2⟩ =
        (I.1.map (homOfLE (hLc (p + 1) τ)).op).hom (c ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1), hcons (p + 1) τ⟩)
          - (I.1.map (homOfLE (hLb (p + 1) τ)).op).hom (b' ⟨τ.1, τ.2⟩))
    (b : AltCochain I.1 V (p + 1))
    (hbS : ∀ τ : {τ : Fin (p + 2) → Fin n // StrictMono τ}, b ⟨Fin.succ ∘ τ.1, hsucc (p + 1) τ⟩ =
          (I.1.map (homOfLE (hTb (p + 1) τ)).op).hom (b' ⟨τ.1, τ.2⟩))
    (hbC : ∀ τ : {τ : Fin (p + 1) → Fin n // StrictMono τ}, b ⟨Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ τ.1), hcons p τ⟩ =
          -(I.1.map (homOfLE (hAb p τ)).op).hom (h ⟨τ.1, τ.2⟩)),
    altD I.1 V (p + 1) b = c
  := @N17.glue_identity
namespace N7















































































theorem link_glue : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (p : ℕ)
    (c : AltCochain I.1 V (p + 2)) (hc : altD I.1 V (p + 2) c = 0)
    (b' : AltCochain I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1))
    (hb' : altD I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1) b' = AltCochain.restrict I.1 V (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ) c)
    (IH : ∀ (W : Fin n → Opens M) (q : ℕ) (d : AltCochain I.1 W (q + 1)), altD I.1 W (q + 1) d = 0 → ∃ e : AltCochain I.1 W q, altD I.1 W q e = d),
    ∃ b : AltCochain I.1 V (p + 1), altD I.1 V (p + 1) b = c := by
  intro M I n V p c hc b' hb' IH
  obtain ⟨g, hg⟩ := link_cochain_exists M I n V p c b' (fact_cons n) (fact_Lc M n V) (fact_Lb M n V)
  have hgc := link_cocycle M I n V p c hc b' hb' (fact_cons n) (fact_Lc M n V) (fact_Lb M n V) g hg
  obtain ⟨h, hh⟩ := IH (fun i : Fin n => V 0 ⊓ V (Fin.succ i)) p g hgc
  obtain ⟨b, hbS, hbC⟩ := glue_exists M I n V p b' h (fact_succ n) (fact_cons n) (fact_Tb M n V) (fact_Ab M n V)
  exact ⟨b, glue_identity M I n V p c b' hb' (fact_cons n) (fact_succ n) (fact_Lc M n V) (fact_Lb M n V) (fact_Tb M n V) (fact_Ab M n V) g h hh hg b hbS hbC⟩
end N7
theorem link_glue : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) (n : ℕ) (V : Fin (n + 1) → Opens M) (p : ℕ)
    (c : AltCochain I.1 V (p + 2)) (hc : altD I.1 V (p + 2) c = 0)
    (b' : AltCochain I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1))
    (hb' : altD I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1) b' = AltCochain.restrict I.1 V ((OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) c)
    (IH : ∀ (W : Fin n → Opens M) (q : ℕ) (d : AltCochain I.1 W (q + 1)), altD I.1 W (q + 1) d = 0 → ∃ e : AltCochain I.1 W q, altD I.1 W q e = d),
    ∃ b : AltCochain I.1 V (p + 1), altD I.1 V (p + 1) b = c
  := @N7.link_glue
namespace N4



















theorem h_succ : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤))) → ∀ (n : ℕ), (∀ (V : Fin n → Opens M) (q : ℕ) (c : AltCochain I.1 V (q + 1)), altD I.1 V (q + 1) c = 0 → ∃ b : AltCochain I.1 V q, altD I.1 V q b = c) → ∀ (V : Fin (n + 1) → Opens M) (q : ℕ) (c : AltCochain I.1 V (q + 1)), altD I.1 V (q + 1) c = 0 → ∃ b : AltCochain I.1 V q, altD I.1 V q b = c := by
  intro M I hI n IH V q c hc
  cases q with
  | zero => exact h1_vanish M I hI V c hc
  | succ p =>
    have hc' : altD I.1 (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1 + 1) (AltCochain.restrict I.1 V ((OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) c) = 0 := by
      rw [altD_restrict_tail, hc, restrict_zero_tail]
    obtain ⟨b', hb'⟩ := IH (V ∘ (OrderEmbedding.ofStrictMono (Fin.succ : Fin n → Fin (n + 1)) Fin.strictMono_succ)) (p + 1) _ hc'
    obtain ⟨b, hb⟩ := link_glue M I n V p c hc b' hb' IH
    exact ⟨b, hb⟩
end N4
theorem h_succ : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M),
    (∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i],
      Function.Surjective ((cokernel.π i).hom.app (op ⊤))) →
    ∀ (n : ℕ),
    (∀ (V : Fin n → Opens M) (q : ℕ) (c : AltCochain I.1 V (q + 1)), altD I.1 V (q + 1) c = 0 →
      ∃ b : AltCochain I.1 V q, altD I.1 V q b = c) →
    ∀ (V : Fin (n + 1) → Opens M) (q : ℕ) (c : AltCochain I.1 V (q + 1)), altD I.1 V (q + 1) c = 0 →
      ∃ b : AltCochain I.1 V q, altD I.1 V q b = c
  := @N4.h_succ
namespace N2










theorem h_induct : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤))) → ∀ (n : ℕ) (V : Fin n → Opens M) (q : ℕ) (c : AltCochain I.1 V (q + 1)), altD I.1 V (q + 1) c = 0 → ∃ b : AltCochain I.1 V q, altD I.1 V q b = c := by
  intro M I hI n
  induction n with
  | zero =>
    intro V q c hc
    refine ⟨0, ?_⟩
    funext σ
    exact Fin.elim0 (σ.1 0)
  | succ n ih =>
    exact h_succ M I hI n ih
end N2
theorem h_induct : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M),
    (∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i],
      Function.Surjective ((cokernel.π i).hom.app (op ⊤))) →
    ∀ (n : ℕ) (V : Fin n → Opens M) (q : ℕ) (c : AltCochain I.1 V (q + 1)), altD I.1 V (q + 1) c = 0 →
    ∃ b : AltCochain I.1 V q, altD I.1 V q b = c
  := @N2.h_induct
namespace N3
theorem altD_restrict : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M) {n : ℕ} (s : Fin n ↪o ι) (p : ℕ) (c : AltCochain I.1 𝔘 p), altD I.1 (𝔘 ∘ s) p (AltCochain.restrict I.1 𝔘 s c) = AltCochain.restrict I.1 𝔘 s (altD I.1 𝔘 p c) := by
  intro M I ι _ 𝔘 n s p c
  funext σ
  rfl
end N3
theorem altD_restrict : ∀ (M : TopCat.{u}) (I : TopCat.Sheaf AddCommGrpCat.{u} M) {ι : Type u} [LinearOrder ι]
    (𝔘 : ι → Opens M) {n : ℕ} (s : Fin n ↪o ι) (p : ℕ) (c : AltCochain I.1 𝔘 p),
    altD I.1 (𝔘 ∘ s) p (AltCochain.restrict I.1 𝔘 s c) = AltCochain.restrict I.1 𝔘 s (altD I.1 𝔘 p c)
  := @N3.altD_restrict
namespace N0



















theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c := by
  intro M _ I hI ι _ 𝔘 hcov p c hc
  have hcover : (Set.univ : Set M) ⊆ ⋃ i, ((𝔘 i : Opens M) : Set M) := by
    intro x _
    have hx : x ∈ (⨆ i, 𝔘 i) := by
      rw [hcov]
      simp
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => ((𝔘 i : Opens M) : Set M))
    (fun i => (𝔘 i).isOpen) hcover
  obtain ⟨s, hs⟩ : ∃ s : Fin t.card ↪o ι, Set.range s = (t : Set ι) :=
    ⟨t.orderEmbOfFin rfl, Finset.range_orderEmbOfFin t rfl⟩
  have htop : (⨆ k, 𝔘 (s k)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    have hmem : i ∈ Set.range s := by
      rw [hs]
      exact Finset.mem_coe.mpr hi
    obtain ⟨k, rfl⟩ := hmem
    exact Opens.mem_iSup.mpr ⟨k, hxi⟩
  have hres : altD I.1 (𝔘 ∘ s) (p + 1) (AltCochain.restrict I.1 𝔘 s c) = 0 := by
    rw [altD_restrict, hc]
    rfl
  obtain ⟨b, hb⟩ := h_induct M I hI t.card (𝔘 ∘ s) p (AltCochain.restrict I.1 𝔘 s c) hres
  exact ⟨t.card, s, htop, b, hb⟩
end N0
theorem cech_acyclic_of_surjective_sections : ∀ (M : TopCat.{u}) [CompactSpace M] (I : TopCat.Sheaf AddCommGrpCat.{u} M), (∀ (W : Opens M) (F : TopCat.Sheaf AddCommGrpCat.{u} ((Opens.toTopCat M).obj W)) (i : restr W I ⟶ F) [Mono i], Function.Surjective ((cokernel.π i).hom.app (op ⊤))) → ∀ {ι : Type u} [LinearOrder ι] (𝔘 : ι → Opens M), (⨆ i, 𝔘 i = ⊤) → ∀ (p : ℕ) (c : AltCochain I.1 𝔘 (p + 1)), altD I.1 𝔘 (p + 1) c = 0 → ∃ (n : ℕ) (s : Fin n ↪o ι), (⨆ k, 𝔘 (s k) = ⊤) ∧ ∃ b : AltCochain I.1 (𝔘 ∘ s) p, altD I.1 (𝔘 ∘ s) p b = AltCochain.restrict I.1 𝔘 s c
  := @N0.cech_acyclic_of_surjective_sections
#print axioms cech_acyclic_of_surjective_sections
