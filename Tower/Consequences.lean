import Tower.Divergence

/-!
# Nonisomorphism and the elementary abelian centers
-/

noncomputable section
namespace Tower.Proof
open Iteration Affine Subgroup

/-- Distinct terms in the finite tower are never isomorphic. -/
theorem nonisomorphic {m n : ℕ} (hmn : m ≠ n) :
    ¬ Nonempty ((tower G₀ m).obj ≃* (tower G₀ n).obj) := by
  rintro ⟨e⟩
  have h : StrictMono (fun i => Nat.card (tower G₀ i).obj) :=
    strictMono_nat_of_lt_succ (fun i => (strict_orders i).2)
  exact hmn (h.injective (Nat.card_congr e.toEquiv))

private theorem product_center_exp {J A : Type} [Group J] [Group A]
    (hj : center J = ⊥) (ha : ∀ a : center A, a^2 = 1) (z : center (J × A)) :
    z^2 = 1 := by
  have hz : z.val.1 ∈ center J := (centerProduct J A z).1.property
  rw [hj, mem_bot] at hz
  have ht : z.val.2 ^ 2 = 1 := congrArg Subtype.val (ha (centerProduct J A z).2)
  apply Subtype.ext
  change (z.val ^ 2 : J × A) = 1
  rw [Prod.pow_def, hz, ht, one_pow]
  rfl

/-- Together with the exact cardinalities in centers, this gives all the
elementary abelian ranks. -/
theorem center_exponent (m : ℕ) (z : center (tower G₀ m).obj) : z^2 = 1 := by
  let e := centerCongr (identify Affine.start recurrence m)
  apply e.injective
  rw [map_pow, map_one]
  generalize e z = w
  clear e z
  cases m with
  | zero => exact product_center_exp Affine.start.first.centerless Affine.start.exp w
  | succ i =>
    exact product_center_exp Affine.start.later.centerless
      (recurrence.data i).input.center_exponent w

end Tower.Proof
end
