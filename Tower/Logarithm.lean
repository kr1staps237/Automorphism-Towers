import Tower.Orders
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith

/-! # Cubic asymptotics for the logarithm of the tower order -/

namespace Tower.Proof
open Filter Asymptotics Iteration

private theorem log_error {n m : ℕ}
    (hl : 2^(2*m^3) ≤ n^3) (hu : n^3 ≤ 2^(2*m^3 + 300*m^2)) :
    0 ≤ Real.logb 2 n - (2/3 : ℝ)*m^3 ∧
      Real.logb 2 n - (2/3 : ℝ)*m^3 ≤ 100*(m : ℝ)^2 := by
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have a : (2 : ℝ)^(2*m^3 : ℕ) ≤ (n : ℝ)^3 := by exact_mod_cast hl
  have b : (n : ℝ)^3 ≤ (2 : ℝ)^(2*m^3 + 300*m^2 : ℕ) := by exact_mod_cast hu
  have hp : (0 : ℝ) < 2^(2*m^3 : ℕ) := pow_pos (by norm_num) _
  have lo := Real.logb_le_logb_of_le h₂ hp a
  have hi := Real.logb_le_logb_of_le h₂ (hp.trans_le a) b
  simp only [Real.logb_pow, Real.logb_self_eq_one h₂, mul_one,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at lo hi
  constructor <;> linarith only [lo, hi]

/-- The base-two logarithm of the order differs from the leading cubic
by at most one hundred times the square of the index, starting at one. -/
theorem log_order_bound (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ Real.logb 2 (Nat.card (tower Affine.G₀ m).obj) - (2/3 : ℝ)*m^3 ∧
      Real.logb 2 (Nat.card (tower Affine.G₀ m).obj) - (2/3 : ℝ)*m^3 ≤ 100*(m : ℝ)^2 :=
  log_error (growth m hm).1 (growth m hm).2

/-- The asymptotic order estimate in Theorem 1. -/
theorem log_order_asymptotic :
    (fun m : ℕ => Real.logb 2 (Nat.card (tower Affine.G₀ m).obj) - (2/3 : ℝ)*m^3)
      =O[atTop] (fun m : ℕ => (m : ℝ)^2) := by
  apply IsBigO.of_bound 100
  refine (eventually_ge_atTop (1 : ℕ)).mono ?_
  intro m hm
  obtain ⟨hl,hu⟩ := log_order_bound m hm
  simpa only [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg (sq_nonneg (m : ℝ))] using hu

end Tower.Proof
