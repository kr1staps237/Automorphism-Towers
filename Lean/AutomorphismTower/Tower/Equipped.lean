import Tower.Construction

/-!
# Realizing groups of normalized automorphisms

A system consists of compatible automorphisms of M and C indexed by N.
The elements j(c) induce the inner actions associated with the coefficient
group. This gives the next datum and the homomorphism to the automorphism
group used in the calculation of stabilizers in the article.
-/
namespace Tower.Equipped

open Construction Cohom Linear SemidirectProduct

variable {M C N : Type} [Group M] [CommGroup C] [Group N]
  {d : Datum M C} {ι : Type} [Fintype ι] [DecidableEq ι]

structure System (d : Datum M C) (N : Type) [Group N] where
  η : N →* MulAut M
  f : N →* MulAut C
  square : ∀ n c, η n (d.j c) = d.j (f n c)
  intertwine : ∀ n m c, f n (d.ρ m c) = d.ρ (η n m) (f n c)
  faithful : ∀ n, η n = 1 → f n = 1 → n = 1
  j : C →* N
  inner : ∀ c, η (j c) = MulAut.conj (d.j c)
  trivial : ∀ c, f (j c) = 1

/-- Change of coordinates carries inner automorphisms to inner automorphisms. -/
theorem conj_natural {G : Type} [Group G] (α : MulAut G) (x : G) :
    α * MulAut.conj x * α⁻¹ = MulAut.conj (α x) := by
  apply MulEquiv.ext
  intro y
  simp [MulAut.mul_apply, MulAut.conj_apply]

namespace System
variable (S : System d N)

theorem joint {x y : N} (hη : S.η x = S.η y) (hf : S.f x = S.f y) : x = y := by
  apply mul_inv_eq_one.mp
  apply S.faithful <;> rw [map_mul, map_inv, mul_inv_eq_one]
  · exact hη
  · exact hf

/-- The induced datum on the group of compatible pairs. -/
def datum : Datum N C where
  exp := d.exp
  ρ := S.f
  j := S.j
  equiv n c := by
    apply S.joint
    · rw [map_mul, map_mul, map_inv, S.inner, S.inner, conj_natural, S.square]
    · rw [map_mul, map_mul, map_inv, S.trivial, S.trivial, mul_one, mul_inv_cancel]
  trivial := S.trivial

def pair (n : N) : Pair d d where
  η := S.η n
  f := S.f n
  square := S.square n
  intertwine := S.intertwine n

/-- The normalized automorphisms act on the coefficients and middle group
while fixing rows and linear maps pointwise. -/
def lift (ι : Type) [Fintype ι] [DecidableEq ι] : N →* MulAut (Total ι d) where
  toFun n := (S.pair n).total ι
  map_one' := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl
    · funext i
      change S.f 1 (x.left.left i) = x.left.left i
      rw [map_one]; rfl
    · change S.η 1 x.left.right = x.left.right
      rw [map_one]; rfl
  map_mul' n m := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl
    · funext i
      change S.f (n*m) (x.left.left i) = S.f n (S.f m (x.left.left i))
      rw [map_mul]; rfl
    · change S.η (n*m) x.left.right = S.η n (S.η m x.left.right)
      rw [map_mul]; rfl

theorem lift_pair (n : N) :
    S.lift ι n = (S.pair n).total ι := rfl

theorem lift_inr (n : N) (p : Parabolic ι) : S.lift ι n (inr p) = inr p :=
  SemidirectProduct.ext (map_one ((S.pair n).base ι)) rfl

theorem lift_commutes (n : N) (p : Parabolic ι) :
    Commute (S.lift ι n) (MulAut.conj (inr p)) := by
  have h := conj_natural (S.lift ι n) (inr p)
  rw [S.lift_inr, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- The lift of j(c) is conjugation by the old j(c). -/
theorem lift_j (ι : Type) [Fintype ι] [DecidableEq ι] (c : C) :
    S.lift ι (S.j c) = MulAut.conj (mid d (d.j c)) := by
  apply MulEquiv.ext
  intro x
  rw [MulAut.conj_apply, eq_mul_inv_iff_mul_eq, S.lift_pair]
  apply SemidirectProduct.ext
  · rw [mul_left, mul_left, mid_left, mid_right, action_mid, map_one, MulAut.one_apply]
    apply SemidirectProduct.ext
    · funext i
      rw [mul_left, mul_left, Pi.mul_apply, Pi.mul_apply, left_inr, right_inr, baseAct_j,
        map_one, Pi.one_apply, mul_one, one_mul, MulAut.one_apply, Pair.total_vec_coord]
      change S.f (S.j c) _ = _
      rw [S.trivial]; rfl
    · rw [mul_right, mul_right, right_inr, Pair.total_mid_coord]
      change S.η (S.j c) _ * d.j c = _
      rw [S.inner, MulAut.conj_apply, inv_mul_cancel_right]
  · rw [mul_right, mul_right, mid_right, Pair.total_right, one_mul, mul_one]

theorem lower_compat (n : N) (v : ι → C) :
    MulAut.conj (vec d (baseAct ι S.datum n v)) =
      S.lift ι n * MulAut.conj (vec d v) * (S.lift ι n)⁻¹ := by
  rw [conj_natural]
  exact congrArg MulAut.conj ((S.pair n).total_vec v).symm

/-- The tensor subgroup acts by conjugation, and N acts by compatible pairs. -/
def lower (ι : Type) [Fintype ι] [DecidableEq ι] : Base ι S.datum →* MulAut (Total ι d) :=
  SemidirectProduct.lift (MulAut.conj.comp (vec d)) (S.lift ι)
    (fun n => MonoidHom.ext fun v => S.lower_compat n v)

/-- Conjugation by a parabolic element sends the tensor subgroup into
the tensor subgroup times the inner automorphisms supplied by j. -/
theorem para_vec (p : Parabolic ι) (v : ι → C) :
    (inr p : Total ι d) * vec d v * (inr p)⁻¹ =
      vec d (tensor d.exp p.right v) * mid d (d.j (dot p.left.toAdd (tensor d.exp p.right v))) := by
  change inr p * inl (inl v) * (inr p)⁻¹ = inl (inl _) * inl (inr _)
  rw [← map_inv, ← inl_aut, ← map_mul]
  apply congrArg inl
  apply SemidirectProduct.ext
  · simp
  · simp

theorem compat_lower (p : Parabolic ι) (x : Base ι S.datum) :
    S.lower ι (Construction.action S.datum p x) =
      MulAut.conj (inr p) * S.lower ι x * (MulAut.conj (inr p))⁻¹ := by
  change MulAut.conj (vec d (tensor d.exp p.right x.left)) *
    S.lift ι (S.j (dot p.left.toAdd (tensor d.exp p.right x.left)) * x.right) =
    MulAut.conj (inr p) * (MulAut.conj (vec d x.left) * S.lift ι x.right) *
      (MulAut.conj (inr p))⁻¹
  rw [map_mul, S.lift_j, ← mul_assoc, ← map_mul, ← para_vec (d := d)]
  rw [map_mul, map_mul, map_inv]
  simp only [mul_assoc, (S.lift_commutes x.right p).inv_right.eq]

/-- The homomorphism from the new total group to the old automorphism group. -/
def realize (ι : Type) [Fintype ι] [DecidableEq ι] :
    Total ι S.datum →* MulAut (Total ι d) :=
  SemidirectProduct.lift (S.lower ι) (MulAut.conj.comp inr)
    (fun p => MonoidHom.ext fun x => S.compat_lower p x)

theorem unroll (x : Total ι S.datum) :
    S.realize ι x = MulAut.conj (vec d x.left.left) * (S.pair x.left.right).total ι *
      MulAut.conj (inr x.right) := rfl

@[simp] theorem realize_vec (v : ι → C) :
    S.realize ι (vec S.datum v) = MulAut.conj (vec d v) := by
  change S.realize ι (inl (inl v)) = _
  rw [realize, lift_inl, lower, lift_inl]
  rfl

@[simp] theorem realize_mid (ι : Type) [Fintype ι] [DecidableEq ι] (n : N) :
    S.realize ι (mid S.datum n) = (S.pair n).total ι := by
  change S.realize ι (inl (inr n)) = _
  rw [realize, lift_inl, lower, SemidirectProduct.lift_inr]
  rfl

@[simp] theorem realize_row (w : W ι) :
    S.realize ι (row S.datum w) = MulAut.conj (row d w) := by
  change S.realize ι (inr (inl w)) = _
  rw [realize, SemidirectProduct.lift_inr]
  rfl

@[simp] theorem realize_mat (k : G₂ ι) :
    S.realize ι (mat S.datum k) = MulAut.conj (mat d k) := by
  change S.realize ι (inr (inr k)) = _
  rw [realize, SemidirectProduct.lift_inr]
  rfl

/-- Equivalent order of the factors, putting the normalized automorphism last. -/
theorem normalized_form (x : Total ι S.datum) :
    S.realize ι x =
      MulAut.conj (vec d x.left.left * inr x.right) * S.lift ι x.left.right := by
  change MulAut.conj (vec d x.left.left) * S.lift ι x.left.right *
      MulAut.conj (inr x.right) = _
  rw [map_mul, mul_assoc, (S.lift_commutes x.left.right x.right).eq, mul_assoc]

theorem lift_one [Nonempty ι] (n : N) (h : S.lift ι n = 1) : n = 1 := by
  apply S.faithful
  · apply MulEquiv.ext
    intro m
    have he := DFunLike.congr_fun h (mid d m)
    exact congrArg (fun y => y.left.right) he
  · obtain ⟨i⟩ := ‹Nonempty ι›
    apply MulEquiv.ext
    intro c
    have he := DFunLike.congr_fun h (vec d (fun _ => c))
    exact congrArg (fun y => y.left.left i) he

/-- The inner part of a normalized expression centralizes all linear
transformations if the expression acts trivially. It therefore belongs
to the old middle group. Its middle coordinate is one, so it vanishes. -/
theorem realize_injective (hd : 4 ≤ Fintype.card ι) : Function.Injective (S.realize ι) := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι from by omega)
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx
  rw [MonoidHom.mem_ker, S.normalized_form] at hx
  let y : Total ι d := vec d x.left.left * inr x.right
  have hc (k : G₂ ι) : mat d k * y = y * mat d k := by
    have h := DFunLike.congr_fun hx (mat d k)
    change MulAut.conj y (S.lift ι x.left.right (inr (inr k))) = mat d k at h
    rw [S.lift_inr] at h
    change y * mat d k * y⁻¹ = mat d k at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have hy := centralizer_mat d hd y hc
  have hyl : y.left = inl x.left.left := by simp [y]
  have hyr : y.right = x.right := by simp [y]
  rw [hyl, right_inl, map_one] at hy
  change MulAut.conj y * S.lift ι x.left.right = 1 at hx
  rw [hy, map_one, one_mul] at hx
  apply SemidirectProduct.ext
  · apply SemidirectProduct.ext
    · have h := congrArg SemidirectProduct.left hyl
      rw [hy, one_left, one_left, left_inl] at h
      exact h.symm
    · exact S.lift_one x.left.right hx
  · rw [← hyr, hy, one_right, one_right]

end System
end Tower.Equipped
