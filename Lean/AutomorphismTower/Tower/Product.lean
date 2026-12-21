import Tower.Recurrence

/-!
# Products of factors with distinguished normal subgroups

A normal p-subgroup in one factor has trivial projection onto each of
the other factors, because their distinguished normal subgroups are
self-centralizing and have relatively prime order to it. This yields
the automorphism product decomposition and four binary coordinates.
-/
namespace Tower.Product
open Subgroup

/-- Data needed from an individual affine or dihedral factor. -/
structure Factor (p : ℕ) (G : Type) [Group G] where
  T : Subgroup G
  normal : T.Normal
  pgroup : IsPGroup p T
  self : Subgroup.centralizer (T : Set G) = T
  centerless : Subgroup.center G = ⊥
  χ : G → Bool
  unit : χ 1 = false
  product : ∀ x y, χ (x*y) = (χ x ^^ χ y)
  fixed : ∀ (σ : MulAut G) x, χ (σ x) = χ x
  lift : G
  dual : χ lift = true
  generate : Subgroup.closure ({lift} ∪ {x : G | ∃ n : ℕ, x^(2*n+1) = 1}) = ⊤

section OnePrime
variable {p q : ℕ} {G : Type} [Group G] (d : Factor p G)

theorem Factor.comm {x y : G} (hx : x ∈ d.T) (hy : y ∈ d.T) :
    x*y = y*x := by
  apply mem_centralizer_iff.mp (show y ∈ Subgroup.centralizer (d.T : Set G) from d.self.symm ▸ hy)
  exact hx

/-- A self-centralizing normal p-subgroup excludes every other prime
from the set of nontrivial normal prime-power subgroups. -/
theorem Factor.other_prime (d : Factor p G) [Fact p.Prime] [Fact q.Prime] (h : p ≠ q) :
    Split.TrivialCore q G := by
  intro H hn hp
  have hd := IsPGroup.disjoint_of_ne p q h d.T H d.pgroup hp
  apply (eq_bot_iff_forall H).mpr
  intro x hx
  refine disjoint_def.mp hd ?_ hx
  rw [← d.self, mem_centralizer_iff]
  intro t ht
  exact (commute_of_normal_of_disjoint _ _ d.normal hn hd t x ht hx).eq
end OnePrime

section Product
variable {ι : Type} [DecidableEq ι] {p : ι → ℕ} {F : ι → Type} [∀ i, Group (F i)]
variable (d : ∀ i, Factor (p i) (F i))

/-- The embedded translation group of coordinate i. -/
def translations (i : ι) : Subgroup (∀ i, F i) :=
  (d i).T.map (MonoidHom.mulSingle F i)

theorem translations_normal (i : ι) : (translations d i).Normal := by
  constructor
  rintro _ ⟨t,ht,rfl⟩ x
  refine ⟨x i * t * (x i)⁻¹, (d i).normal.conj_mem t ht (x i), ?_⟩
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.mulSingle_eq_of_ne h]

theorem translations_pgroup (i : ι) : IsPGroup (p i) (translations d i) :=
  (d i).pgroup.map _

theorem centralizer_at (i : ι) (x : ∀ i, F i)
    (hx : x ∈ Subgroup.centralizer (translations d i : Set (∀ i, F i))) :
    x i ∈ (d i).T := by
  rw [← (d i).self, mem_centralizer_iff]
  intro t ht
  have he := mem_centralizer_iff.mp hx _ (mem_map_of_mem (MonoidHom.mulSingle F i) ht)
  simpa using congrFun he i

theorem centralizer_abelian (x y : ∀ i, F i)
    (hx : ∀ i, x ∈ Subgroup.centralizer (translations d i : Set (∀ i, F i)))
    (hy : ∀ i, y ∈ Subgroup.centralizer (translations d i : Set (∀ i, F i))) :
    x*y = y*x := funext fun i =>
  (d i).comm (centralizer_at d i x (hx i)) (centralizer_at d i y (hy i))

include d in
theorem centerless : center (∀ i, F i) = ⊥ := by
  apply (eq_bot_iff_forall _).mpr
  intro x hx
  funext i
  apply mem_bot.mp
  rw [← (d i).centerless, mem_center_iff]
  intro y
  simpa using congrFun (mem_center_iff.mp hx (Pi.mulSingle i y)) i

private theorem commute_single {i : ι} {x : ∀ i, F i} (hx : x i = 1) (y : F i) :
    Pi.mulSingle (M := F) i y * x = x * Pi.mulSingle i y := by
  funext j
  by_cases h : j = i
  · subst j
    simp [hx]
  · simp [Pi.mulSingle_eq_of_ne h]

variable (prime : ∀ i, (p i).Prime) (inj : Function.Injective p)

include d prime inj

/-- Characteristicity is needed only in the following weaker form.
The image of an element of the i-th translation group is supported at i. -/
theorem supported (α : MulAut (∀ i, F i)) {i j : ι} (h : j ≠ i)
    {t : F i} (ht : t ∈ (d i).T) : α (Pi.mulSingle i t) j = 1 := by
  haveI : Fact (p i).Prime := ⟨prime i⟩
  haveI : Fact (p j).Prime := ⟨prime j⟩
  let g := (Pi.evalMonoidHom F j).comp α.toMonoidHom
  have hg : Function.Surjective g := by
    intro a
    refine ⟨α.symm (Pi.mulSingle j a), ?_⟩
    change α (α.symm _) j = a
    rw [α.apply_symm_apply, Pi.mulSingle_eq_same]
  have hb := (d j).other_prime (show p j ≠ p i from fun eq => h (inj eq))
    _ ((translations_normal d i).map g hg) ((translations_pgroup d i).map g)
  have hx := mem_map_of_mem g
    (show Pi.mulSingle i t ∈ translations d i from
      mem_map_of_mem (MonoidHom.mulSingle F i) ht)
  rw [hb, mem_bot] at hx
  exact hx

/-- Every element supported away from i maps in coordinate i into Tᵢ.
We first use the inverse automorphism on Tᵢ and then apply α. -/
theorem off_in_T (α : MulAut (∀ i, F i)) {i : ι} {x : ∀ i, F i} (hx : x i = 1) :
    α x i ∈ (d i).T := by
  rw [← (d i).self, mem_centralizer_iff]
  intro t ht
  have he : α.symm (Pi.mulSingle i t) * x = x * α.symm (Pi.mulSingle i t) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [hx]
    · rw [Pi.mul_apply, Pi.mul_apply, supported d prime inj α.symm h ht, one_mul, mul_one]
  have eh := congrArg α he
  rw [map_mul, map_mul, α.apply_symm_apply] at eh
  simpa using congrFun eh i

/-- Consequently the off-diagonal image commutes with all off-diagonal
images. It also commutes with the image of the i-th factor. -/
theorem off_eq_one (α : MulAut (∀ i, F i)) {i : ι} {x : ∀ i, F i} (hx : x i = 1) :
    α x i = 1 := by
  apply mem_bot.mp
  rw [← (d i).centerless, mem_center_iff]
  intro a
  obtain ⟨z,hz⟩ := α.surjective (Pi.mulSingle i a)
  let u := Pi.mulSingle (M := F) i (z i)
  let v := u⁻¹ * z
  have hv : v i = 1 := by simp [v,u]
  have hu : α u i * α x i = α x i * α u i := by
    have he := congrArg α (commute_single hx (z i))
    rw [map_mul, map_mul] at he
    exact congrFun he i
  have hv' := (d i).comm (off_in_T d prime inj α hv) (off_in_T d prime inj α hx)
  have ha : α u i * α v i = a := by
    rw [← Pi.mul_apply, ← map_mul, show u*v = z by simp [v], hz, Pi.mulSingle_eq_same]
  rw [← ha, mul_assoc, hv', ← mul_assoc, hu, mul_assoc]

theorem coordinate (α : MulAut (∀ i, F i)) (i : ι) (x : ∀ i, F i) :
    α x i = α (Pi.mulSingle i (x i)) i := by
  let y := Pi.mulSingle (M := F) i (x i)
  have h : (x * y⁻¹) i = 1 := by simp [y]
  have hh := off_eq_one d prime inj α h
  rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, mul_inv_eq_one] at hh
  exact hh

/-- The induced automorphism of one coordinate. -/
def restriction (d : ∀ i, Factor (p i) (F i)) (prime : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (α : MulAut (∀ i, F i)) (i : ι) : MulAut (F i) where
  toFun x := α (Pi.mulSingle i x) i
  invFun x := α.symm (Pi.mulSingle i x) i
  left_inv x := by
    dsimp only
    rw [← coordinate d prime inj α.symm i (α (Pi.mulSingle i x)), α.symm_apply_apply,
      Pi.mulSingle_eq_same]
  right_inv x := by
    dsimp only
    rw [← coordinate d prime inj α i (α.symm (Pi.mulSingle i x)), α.apply_symm_apply,
      Pi.mulSingle_eq_same]
  map_mul' x y := by rw [Pi.mulSingle_mul, map_mul, Pi.mul_apply]

/-- Every automorphism acts coordinatewise, and all coordinatewise
automorphisms occur. No finiteness assumption on the index set is needed. -/
def automorphisms (d : ∀ i, Factor (p i) (F i)) (prime : ∀ i, (p i).Prime)
    (inj : Function.Injective p) :
    MulAut (∀ i, F i) ≃* (∀ i, MulAut (F i)) where
  toFun α i := restriction d prime inj α i
  invFun σ := MulEquiv.piCongrRight σ
  left_inv α := by
    apply MulEquiv.ext
    intro x
    funext i
    exact (coordinate d prime inj α i x).symm
  right_inv σ := by
    funext i
    apply MulEquiv.ext
    intro x
    change σ i (Pi.mulSingle (M := F) i x i) = σ i x
    rw [Pi.mulSingle_eq_same]
  map_mul' α β := by
    funext i
    apply MulEquiv.ext
    intro x
    exact coordinate d prime inj α i (β (Pi.mulSingle i x))
end Product

section Generation
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p : ι → ℕ}
  {F : ι → Type} [∀ i, Group (F i)] (d : ∀ i, Factor (p i) (F i))

def lift (i : ι) : ∀ j, F j := Pi.mulSingle i (d i).lift

/-- A lift on each coordinate together with all odd-order elements
generates the full product. -/
theorem generate : Subgroup.closure
    (Set.range (lift d) ∪ {x : ∀ i, F i | ∃ n : ℕ, x^(2*n+1) = 1}) = ⊤ := by
  let H := Subgroup.closure
    (Set.range (lift d) ∪ {x : ∀ i, F i | ∃ n : ℕ, x^(2*n+1) = 1})
  have hi (i : ι) : ⊤ ≤ H.comap (MonoidHom.mulSingle F i) := by
    rw [← (d i).generate, Subgroup.closure_le]
    rintro y (hy | ⟨n,hy⟩)
    · change y = (d i).lift at hy
      subst y
      exact Subgroup.subset_closure (Or.inl ⟨i,rfl⟩)
    · apply Subgroup.subset_closure
      right
      refine ⟨n, ?_⟩
      change (MonoidHom.mulSingle F i y) ^ (2*n+1) = 1
      rw [← map_pow, hy, map_one]
  apply top_unique
  intro x _
  rw [← Finset.noncommProd_mul_single x]
  apply H.noncommProd_mem
  intro i _
  exact hi i (mem_top (x i))
end Generation

section Four
variable {p : Fin 4 → ℕ} {F : Fin 4 → Type} [∀ i, Group (F i)]
  (d : ∀ i, Factor (p i) (F i)) (prime : ∀ i, (p i).Prime) (inj : Function.Injective p)

/-- Four binary characters on a product of four factors. -/
def basis : Split.BinaryBasis (∀ i, F i) where
  χ i x := (d i).χ (x i)
  unit i := (d i).unit
  product i x y := (d i).product (x i) (y i)
  fixed i σ x := by
    rw [coordinate d prime inj σ i x]
    exact (d i).fixed (restriction d prime inj σ i) (x i)
  lifts := lift d
  dual i j := by
    by_cases h : i = j
    · subst j
      simp [lift, (d i).dual]
    · simp [lift, (d i).unit, h]
  generate := generate d

variable {K : Fin 4 → Type} [∀ i, Group (K i)]
  (κ : ∀ i, K i ≃* MulAut (F i))

/-- The product of the given component automorphism calculations. -/
def identify : MulAut (∀ i, F i) ≃* (∀ i, K i) :=
  (automorphisms d prime inj).trans (MulEquiv.piCongrRight fun i => (κ i).symm)

/-- Application to the product decomposition of the tower. -/
noncomputable def split {A : Type} [Group A]
    (ht : ∀ i, Split.TrivialCore (p i) A) (h₂ : ∀ z : center A, z^2 = 1) :
    MulAut ((∀ i, F i) × A) ≃* ((∀ i, K i) × F4 A) :=
  Split.splitWithCores p (translations d) (translations_normal d)
    (translations_pgroup d) (centralizer_abelian d) (centerless d)
    (basis d prime inj) (identify d prime inj κ) ht h₂

/-- The same calculation, bundled in the form used by the iteration theorem. -/
def fixed : Iteration.FixedFactor p (∀ i, F i) (∀ i, K i) where
  N := translations d
  normal := translations_normal d
  primary := translations_pgroup d
  commuting := centralizer_abelian d
  centerless := centerless d
  chars := basis d prime inj
  iso := identify d prime inj κ

/-- Assemble the fixed part of the iteration from the two lists of
factor data. The only assumptions about the initial variable group
are its 2-group property and the order and exponent of its center. -/
def start (dK : ∀ i, Factor (p i) (K i)) (later : ∀ i, K i ≃* MulAut (K i))
    (odd : ∀ i, Odd (p i)) (order : ∀ i, Nat.card (F i) ∣ Nat.card (K i))
    {A : Type} [Group A] (small : IsPGroup 2 A) (size : Nat.card (center A) = 32)
    (exp : ∀ z : center A, z^2 = 1) : Iteration.Start (∀ i, F i) (∀ i, K i) A where
  p := p
  prime := prime
  odd := odd
  first := fixed d prime inj κ
  later := fixed dK prime inj later
  order := by
    rw [Nat.card_pi, Nat.card_pi]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => order i)
  small := small
  size := size
  exp := exp

end Four
end Tower.Product
