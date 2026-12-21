import Mathlib.Algebra.Group.Action.End
import Mathlib.SetTheory.Cardinal.NatCard

/- The statement for independent review. The placeholder belongs only to
   the challenge. The solution has a separate proof with the same name. -/
theorem divergent_automorphism_tower :
    ∃ (G : ℕ → Type) (_ : ∀ m, Group (G m)),
      (∀ m, Finite (G m)) ∧
      Nat.card (G 0) = 9461760 ∧
      (∀ x y u v : G 0, Commute (x * y * x⁻¹ * y⁻¹) (u * v * u⁻¹ * v⁻¹)) ∧
      (∀ m, Nonempty (G (m + 1) ≃* MulAut (G m))) ∧
      ∀ B : ℕ, ∃ N : ℕ, ∀ m ≥ N, B < Nat.card (G m) := by
  sorry
