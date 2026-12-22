import FinitePeriods
import Tower.Divergence

theorem divergent_automorphism_tower :
    ∃ (G : ℕ → Type) (_ : ∀ m, Group (G m)),
      (∀ m, Finite (G m)) ∧
      Nat.card (G 0) = 9461760 ∧
      (∀ x y u v : G 0, Commute (x * y * x⁻¹ * y⁻¹) (u * v * u⁻¹ * v⁻¹)) ∧
      (∀ m, Nonempty (G (m + 1) ≃* MulAut (G m))) ∧
      ∀ B : ℕ, ∃ N : ℕ, ∀ m ≥ N, B < Nat.card (G m) := by
  let G := Tower.Iteration.tower Tower.Affine.G₀
  exact ⟨fun m => (G m).obj, fun m => (G m).grp, fun m => (G m).fin,
    Tower.Affine.card_G₀, Tower.Affine.metabelian,
    fun m => ⟨MulEquiv.refl (MulAut (G m).obj)⟩, Tower.Proof.divergence⟩

/- FinitePeriods supplies both unrestricted periodicity theorems
   and imports the auxiliary obstruction FromRestriction.no_tower. -/
