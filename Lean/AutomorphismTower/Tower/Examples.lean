import Tower.Orders

/-!
# Computing the orders without constructing permutations

The function order evaluates the two size recurrences. The theorem correct
identifies it with the order of the actual iterate for every index.
-/

namespace Tower.Compute
open Iteration Proof Cohom

def columns (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => columns d j * (2^d - 2^j)

private theorem product (d j : ℕ) :
    columns d j = ∏ k ∈ Finset.range j, (2^d - 2^k : ℕ) := by
  induction j with
  | zero => simp [columns]
  | succ j h => rw [columns, h, Finset.prod_range_succ]

theorem linear_order (d : ℕ) : Nat.card (G₂ (Fin d)) = columns d d := by
  rw [Matrix.card_GL_field (𝔽 := ZMod 2) d, ZMod.card, product]
  exact Fin.prod_univ_eq_prod_range (fun k => (2^d - 2^k : ℕ)) d

def aux : ℕ → ℕ
  | 0 => 1
  | i+1 => 2^(1+dim i*(3+Estimate.h i)) * columns (dim i) (dim i) * aux i

theorem aux_correct (i : ℕ) : auxOrder i = aux i := by
  induction i with
  | zero => change Nat.card Unit = 1; simp
  | succ i ih => rw [aux_recurrence, ih, linear_order, aux]

def order : ℕ → ℕ
  | 0 => 9461760
  | i+1 => 554400 * 2^((dim i+1)*copies i + dim i*(3+Estimate.h i)) *
      columns (dim i) (dim i) * (if i = 0 then 64 else 32 * aux i)

theorem correct (m : ℕ) : Nat.card (tower Affine.G₀ m).obj = order m := by
  cases m with
  | zero => exact Affine.card_G₀
  | succ i =>
    change ordersG (i+1) = _
    rw [order_recurrence, aux_correct, linear_order, order]

theorem first_orders :
    Nat.card (tower Affine.G₀ 1).obj = 3072229002052632576000 ∧
    Nat.card (tower Affine.G₀ 2).obj = 532027362974235358996049134878720000 := by
  rw [correct, correct]
  decide

def hasBits (x b : ℕ) : Prop := 2^(b-1) ≤ x ∧ x < 2^b

set_option exponentiation.threshold 512 in
theorem bit_lengths :
    hasBits (Nat.card (tower Affine.G₀ 0).obj) 24 ∧
    hasBits (Nat.card (tower Affine.G₀ 1).obj) 72 ∧
    hasBits (Nat.card (tower Affine.G₀ 2).obj) 119 ∧
    hasBits (Nat.card (tower Affine.G₀ 3).obj) 183 ∧
    hasBits (Nat.card (tower Affine.G₀ 4).obj) 254 ∧
    hasBits (Nat.card (tower Affine.G₀ 5).obj) 350 ∧
    hasBits (Nat.card (tower Affine.G₀ 6).obj) 476 := by
  simp only [correct, hasBits]
  decide

end Tower.Compute
