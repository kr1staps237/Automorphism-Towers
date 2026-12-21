import Mathlib.Algebra.Group.Action.End
import Mathlib.Basic.Finite.Prod
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Basic.Countable.Basic

/-!
# The first limit of an automorphism tower

We use the genuine direct limit of the conjugation maps. The finite-stage
universality hypothesis is the last assertion of Theorem 1 in the paper.
All groups below live in universe zero.
-/

noncomputable section
namespace Tower.Limit

variable {G : ℕ → Type} [∀ i, Group (G i)]
variable (e : ∀ i, G (i + 1) ≃* MulAut (G i))

/-- The canonical conjugation map in the chosen coordinates. -/
def step (i : ℕ) : G i →* G (i + 1) :=
  ((e i).symm.toMonoidHom).comp MulAut.conj

/-- The connecting homomorphism from one finite stage to another. -/
def transition (i j : ℕ) (h : i ≤ j) : G i →* G j where
  toFun x := Nat.leRecOn (motive := G) h (fun {k} => step e k) x
  map_one' := by
    induction h with
    | refl => exact Nat.leRecOn_self _
    | step h ih => rw [Nat.leRecOn_succ h, ih, map_one]
  map_mul' x y := by
    induction h with
    | refl => simp only [Nat.leRecOn_self]
    | step h ih =>
      rw [Nat.leRecOn_succ h, Nat.leRecOn_succ h, Nat.leRecOn_succ h, ih, map_mul]

instance directed : DirectedSystem G (transition e · · ·) where
  map_self _ x := Nat.leRecOn_self (motive := G) (next := fun {k} => step e k) x
  map_map _ _ _ hij hjk x :=
    (Nat.leRecOn_trans (motive := G) hij hjk (next := fun {k} => step e k) x).symm

/-- The first limit group. -/
abbrev Omega := DirectLimit G (transition e)

/-- The canonical homomorphism to the first limit. -/
def stage (i : ℕ) : G i →* Omega e where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def (f := transition e) i).symm
  map_mul' x y := (DirectLimit.mul_def (f := transition e) i x y).symm

theorem stage_compat {i j : ℕ} (h : i ≤ j) (x : G i) :
    stage e j (transition e i j h x) = stage e i x :=
  (DirectLimit.eq_of_le (f := transition e) ⟨i,x⟩ j h).symm

theorem range_mono {i j : ℕ} (h : i ≤ j) : (stage e i).range ≤ (stage e j).range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, stage_compat e h x⟩

theorem exists_stage (x : Omega e) : ∃ i, x ∈ (stage e i).range := by
  obtain ⟨i, y, rfl⟩ := DirectLimit.exists_eq_mk (transition e) x
  exact ⟨i, y, rfl⟩

/-- Every finite subset of the limit is contained in a single stage image. -/
theorem common_stage {s : Set (Omega e)} (hs : s.Finite) :
    ∃ i, s ⊆ (stage e i).range := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := exists_stage e a
    refine ⟨max i j, Set.insert_subset ?_ ?_⟩
    · exact range_mono e (le_max_right i j) hj
    · exact fun _ h => range_mono e (le_max_left i j) (hi h)

theorem countable [∀ i, Finite (G i)] : Countable (Omega e) := by
  exact Function.Surjective.countable (f := Quotient.mk (DirectLimit.setoid (transition e))) Quotient.mk_surjective

theorem locallyFinite [∀ i, Finite (G i)] {s : Set (Omega e)} (hs : s.Finite) :
    Finite (Subgroup.closure s) := by
  obtain ⟨i, hi⟩ := common_stage e hs
  have h := (Subgroup.closure_le _).mpr hi
  have : Finite (stage e i).range :=
    Finite.of_surjective _ (stage e i).rangeRestrict_surjective
  exact Finite.of_injective _ (Subgroup.inclusion_injective h)

variable {A : Type} [Group A]

/-- A conjugation map is injective on any centerless subgroup. -/
theorem step_injective (hA : Subgroup.center A = ⊥) {i : ℕ}
    (f : A →* G i) (hf : Function.Injective f) :
    Function.Injective ((step e i).comp f) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  have hc : MulAut.conj (f a) = 1 := by
    apply (e i).symm.injective
    rw [map_one]
    exact ha
  suffices a ∈ Subgroup.center A by rwa [hA, Subgroup.mem_bot] at this
  apply Subgroup.mem_center_iff.mpr
  intro x
  have hx := DFunLike.congr_fun hc (f x)
  change f a * f x * (f a)⁻¹ = f x at hx
  apply hf
  rw [map_mul, map_mul]
  exact (mul_inv_eq_iff_eq_mul.mp hx).symm

theorem transition_injective (hA : Subgroup.center A = ⊥) {i j : ℕ}
    (f : A →* G i) (hf : Function.Injective f) (h : i ≤ j) :
    Function.Injective ((transition e i j h).comp f) := by
  induction h with
  | refl =>
    have h0 : transition e i i le_rfl = MonoidHom.id (G i) := by
      ext x
      exact DirectedSystem.map_self' (transition e) x
    rw [h0]
    exact hf
  | @step j h ih =>
    have h1 : transition e i (j+1) (Nat.le.step h) =
        (step e j).comp (transition e i j h) := by
      ext x
      exact Nat.leRecOn_succ (motive := G) h (next := fun {k} => step e k) x
    rw [h1]
    exact step_injective e hA _ ih

/-- No subsequent composite, including the map to the limit, identifies
distinct elements of a centerless subgroup. -/
theorem stage_injective (hA : Subgroup.center A = ⊥) {i : ℕ}
    (f : A →* G i) (hf : Function.Injective f) :
    Function.Injective ((stage e i).comp f) := by
  intro a b h
  change (⟦⟨i, f a⟩⟧ : Omega e) = ⟦⟨i, f b⟩⟧ at h
  obtain ⟨j, hij, _, h'⟩ := Quotient.eq.mp h
  exact transition_injective e hA f hf (j := j) hij h'

/-- Embed a group in a symmetric group, adding two fixed points to ensure the
ambient symmetric group has trivial center even for very small groups. -/
def regular (A : Type) [Group A] : A →* Equiv.Perm (A ⊕ Bool) :=
  (Equiv.Perm.sumCongrHom A Bool).comp
    ((MulAction.toPermHom A A).prod (1 : A →* Equiv.Perm Bool))

theorem regular_injective (A : Type) [Group A] : Function.Injective (regular A) := by
  intro a b h
  have he := DFunLike.congr_fun h (Sum.inl 1)
  change Sum.inl (a * 1) = (Sum.inl (b * 1) : A ⊕ Bool) at he
  simpa using he

private theorem third_point (x y : A ⊕ Bool) :
    ∃ z, x ≠ z ∧ y ≠ z := by
  cases x with
  | inl a =>
    cases y with
    | inl b => exact ⟨Sum.inr true, by simp⟩
    | inr b => exact ⟨Sum.inr (!b), by cases b <;> simp⟩
  | inr a =>
    cases y with
    | inl b => exact ⟨Sum.inr (!a), by cases a <;> simp⟩
    | inr b => exact ⟨Sum.inl 1, by simp⟩

theorem perm_center (A : Type) [Group A] :
    Subgroup.center (Equiv.Perm (A ⊕ Bool)) = ⊥ := by
  classical
  apply eq_bot_iff.mpr
  intro σ hσ
  apply Subgroup.mem_bot.mpr
  apply Equiv.Perm.ext
  intro x
  change σ x = x
  by_contra h
  obtain ⟨z, hz, hx⟩ := third_point (σ x) x
  have he := DFunLike.congr_fun (Subgroup.mem_center_iff.mp hσ (Equiv.swap x z)) x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne h hz, Equiv.swap_apply_left] at he
  exact hx (σ.injective he)

/-- Universality at finite stages, with the finite stage allowed to depend on
the group. This is implied by the last assertion of Theorem 1. -/
def FiniteStageUniversal (G : ℕ → Type) [∀ i, Group (G i)] : Prop :=
  ∀ (A : Type) [Group A] [Finite A], ∃ i, ∃ f : A →* G i, Function.Injective f

/-- The limit contains a copy of every finite group. -/
theorem universal (hG : FiniteStageUniversal G) (A : Type) [Group A] [Finite A] :
    ∃ f : A →* Omega e, Function.Injective f := by
  obtain ⟨i, f, hf⟩ := hG (Equiv.Perm (A ⊕ Bool))
  exact ⟨((stage e i).comp f).comp (regular A),
    (stage_injective e (perm_center A) f hf).comp (regular_injective A)⟩

theorem infinite (hG : FiniteStageUniversal G) : Infinite (Omega e) := by
  classical
  constructor
  intro hfin
  let n := Nat.card (Omega e)
  obtain ⟨f, hf⟩ := universal e hG (Equiv.Perm (Fin (n+1)))
  let g : Fin (n+1) → Equiv.Perm (Fin (n+1)) := fun i => Equiv.swap 0 i
  have hg : Function.Injective g := by
    intro a b h
    have he := DFunLike.congr_fun h 0
    simpa [g] using he
  have h := Nat.card_le_card_of_injective (f ∘ g) (hf.comp hg)
  rw [Nat.card_fin] at h
  exact (Nat.not_succ_le_self n) h

/-- The corollary on the first limit stage. -/
theorem first_limit [∀ i, Finite (G i)] (hG : FiniteStageUniversal G) :
    Countable (Omega e) ∧ Infinite (Omega e) ∧
    (∀ s : Set (Omega e), s.Finite → Finite (Subgroup.closure s)) ∧
    (∀ (A : Type) [Group A] [Finite A], ∃ f : A →* Omega e, Function.Injective f) :=
  ⟨countable e, infinite e hG, fun _ hs => locallyFinite e hs, universal e hG⟩


/-! ## The cardinality of the successor of the first limit

We work first with an arbitrary group exhausted by subgroups. At each stage
we need an element centralizing the preceding stage and moving an element
of the current stage. This avoids any appeal to topological completions.
-/

variable {L : Type} [Group L]

structure Exhaustion (L : Type) [Group L] where
  E : ℕ → Subgroup L
  mono : Monotone E
  cover : ∀ y, ∃ n, y ∈ E n
  x : ℕ → L
  x_mem : ∀ n, x n ∈ E n
  prev : ∀ n, ∀ y ∈ E n, Commute (x (n+1)) y
  moves : ∀ n, ∃ y ∈ E n, ¬ Commute (x n) y

namespace Exhaustion
open Classical
variable (d : Exhaustion L)

private def partialProd (S : Set ℕ) : ℕ → L
  | 0 => 1
  | n+1 => partialProd S n * if n ∈ S then d.x n else 1

private theorem partial_mem (S : Set ℕ) (n : ℕ) :
    d.partialProd S (n+1) ∈ d.E n := by
  induction n with
  | zero =>
    rw [partialProd, partialProd, one_mul]
    split
    · exact d.x_mem 0
    · exact (d.E 0).one_mem
  | succ n ih =>
    rw [partialProd]
    refine (d.E (n+1)).mul_mem (d.mono (Nat.le_succ n) ih) ?_
    split
    · exact d.x_mem (n+1)
    · exact (d.E (n+1)).one_mem

private theorem stable (S : Set ℕ) {n m : ℕ} (h : n ≤ m) {y : L} (hy : y ∈ d.E n) :
    MulAut.conj (d.partialProd S (m+1)) y = MulAut.conj (d.partialProd S (n+1)) y := by
  induction h with
  | refl => rfl
  | @step m h ih =>
    rw [partialProd, map_mul, MulAut.mul_apply]
    have hc : Commute (if m+1 ∈ S then d.x (m+1) else 1) y := by
      split
      · exact d.prev m y (d.mono h hy)
      · exact Commute.one_left y
    rw [MulAut.conj_apply _ y, hc.eq, mul_inv_cancel_right]
    exact ih

private def limitMap (S : Set ℕ) (y : L) : L :=
  MulAut.conj (d.partialProd S ((d.cover y).choose + 1)) y

private theorem limitMap_eq (S : Set ℕ) {n : ℕ} {y : L} (hy : y ∈ d.E n) :
    d.limitMap S y = MulAut.conj (d.partialProd S (n+1)) y := by
  let k := (d.cover y).choose
  exact (d.stable S (le_max_left k n) (d.cover y).choose_spec).symm.trans
    (d.stable S (le_max_right k n) hy)

private def limitHom (S : Set ℕ) : L →* L where
  toFun := d.limitMap S
  map_one' := by rw [d.limitMap_eq S ((d.E 0).one_mem), map_one]
  map_mul' y z := by
    obtain ⟨i, hi⟩ := d.cover y
    obtain ⟨j, hj⟩ := d.cover z
    have hy := d.mono (le_max_left i j) hi
    have hz := d.mono (le_max_right i j) hj
    rw [d.limitMap_eq S ((d.E _).mul_mem hy hz), d.limitMap_eq S hy,
      d.limitMap_eq S hz, map_mul]

private theorem limit_bijective (S : Set ℕ) : Function.Bijective (d.limitHom S) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro y hy
    obtain ⟨n, hn⟩ := d.cover y
    change d.limitMap S y = 1 at hy
    rw [d.limitMap_eq S hn] at hy
    exact (injective_iff_map_eq_one _).mp (MulAut.conj (d.partialProd S (n+1))).injective y hy
  · intro y
    obtain ⟨n, hn⟩ := d.cover y
    let p := d.partialProd S (n+1)
    have hp : p ∈ d.E n := d.partial_mem S n
    have hpre : MulAut.conj p⁻¹ y ∈ d.E n := by
      rw [MulAut.conj_apply, inv_inv]
      exact (d.E n).mul_mem ((d.E n).mul_mem ((d.E n).inv_mem hp) hn) hp
    refine ⟨MulAut.conj p⁻¹ y, ?_⟩
    change d.limitMap S _ = y
    rw [d.limitMap_eq S hpre, map_inv]
    exact MulAut.apply_inv_self L _ _

/-- Pointwise stabilized conjugation for each subset of the indices. -/
def aut (S : Set ℕ) : MulAut L :=
  MulEquiv.ofBijective (d.limitHom S) (d.limit_bijective S)

theorem aut_injective : Function.Injective d.aut := by
  intro S T h
  have same (n : ℕ) (hp : d.partialProd S n = d.partialProd T n) :
      n ∈ S ↔ n ∈ T := by
    obtain ⟨y, hy, hxy⟩ := d.moves n
    have he := DFunLike.congr_fun h y
    change d.limitMap S y = d.limitMap T y at he
    rw [d.limitMap_eq S hy, d.limitMap_eq T hy, partialProd, partialProd, hp,
      map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply] at he
    have hv := (MulAut.conj (d.partialProd T n)).injective he
    have hne : MulAut.conj (d.x n) y ≠ y := by
      rw [MulAut.conj_apply]
      exact fun eq => hxy (mul_inv_eq_iff_eq_mul.mp eq)
    by_cases hs : n ∈ S <;> by_cases ht : n ∈ T
    · exact iff_of_true hs ht
    · rw [ite_eq_left hs, ite_eq_right ht, map_one, MulAut.one_apply] at hv
      exact (hne hv).elim
    · rw [ite_eq_right hs, ite_eq_left ht, map_one, MulAut.one_apply] at hv
      exact (hne hv.symm).elim
    · exact iff_of_false hs ht
  have agree (n : ℕ) : d.partialProd S n = d.partialProd T n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [partialProd, partialProd, ih]
      simp only [same n ih]
  exact Set.ext (fun n => same n (agree n))

/-- A countable group with this exhaustion has continuum many automorphisms. -/
theorem continuum [Countable L] (d : Exhaustion L) : Nonempty (MulAut L ≃ Set ℕ) := by
  obtain ⟨code, hc⟩ := Countable.exists_injective_nat (L × L)
  let graph : MulAut L → Set (L × L) := fun f => {p | f p.1 = p.2}
  have hg : Function.Injective graph := by
    intro f g h
    apply MulEquiv.ext
    intro x
    have hx : (x, f x) ∈ graph g := by rw [← h]; rfl
    exact Eq.symm hx
  exact Function.Embedding.antisymm
    ⟨Set.image code ∘ graph, (Set.image_injective.mpr hc).comp hg⟩ ⟨d.aut, d.aut_injective⟩

end Exhaustion

/-- The hypothesis from the paper only needs to be checked at odd indices.
The image of the group two steps earlier centralizes the given subgroup. -/
def TwoStepLag (C : ∀ n, Subgroup (G (2*n+1))) : Prop :=
  ∀ n (a : C (n+1)) (y : G (2*n+1)),
    Commute (a : G (2*(n+1)+1)) (transition e (2*n+1) (2*(n+1)+1) (by omega) y)

/-- The order of the first limit's full automorphism group. The hypotheses
specify finite-stage subgroups and their actual conjugation maps. -/
theorem successor_first_limit [∀ i, Finite (G i)]
    (C : ∀ n, Subgroup (G (2*n+1))) [∀ n, Nontrivial (C n)]
    (hc : ∀ n, Subgroup.center (C n) = ⊥) (hlag : TwoStepLag e C) :
    Nonempty (MulAut (Omega e) ≃ Set ℕ) := by
  let : Countable (Omega e) := countable e
  let f := fun n => (stage e (2*n+1)).comp (C n).subtype
  have hf (n : ℕ) : Function.Injective (f n) :=
    stage_injective e (hc n) _ (C n).subtype_injective
  have mov (n : ℕ) : ∃ x : C n, ∃ y : C n, ¬Commute (f n x) (f n y) := by
    obtain ⟨x, hx⟩ := exists_ne (1 : C n)
    refine ⟨x, ?_⟩
    by_contra hm
    apply hx
    suffices x ∈ Subgroup.center (C n) by rwa [hc n, Subgroup.mem_bot] at this
    apply Subgroup.mem_center_iff.mpr
    intro y
    have h : Commute (f n x) (f n y) := by
      by_contra h'
      exact hm ⟨y, h'⟩
    apply hf n
    rw [map_mul, map_mul, h.eq]
  let x := fun n => (mov n).choose
  refine Exhaustion.continuum {
    E := fun n => (stage e (2*n+1)).range
    mono := fun i j h => range_mono e (by omega)
    cover := ?_
    x := fun n => f n (x n)
    x_mem := fun n => ⟨(x n).val, rfl⟩
    prev := ?_
    moves := ?_
  }
  · intro y
    obtain ⟨n, hn⟩ := exists_stage e y
    exact ⟨n, range_mono e (show n ≤ 2*n+1 by omega) hn⟩
  · rintro n _ ⟨y, rfl⟩
    let a := x (n+1)
    let st := stage e (2*(n+1)+1)
    change Commute (st a.val) (stage e (2*n+1) y)
    rw [← stage_compat e (show 2*n+1 ≤ 2*(n+1)+1 by omega) y]
    have h := congrArg st (hlag n a y).eq
    rw [map_mul, map_mul] at h
    exact h
  · intro n
    obtain ⟨y, hy⟩ := (mov n).choose_spec
    exact ⟨f n y, ⟨y.val, rfl⟩, hy⟩

end Tower.Limit
