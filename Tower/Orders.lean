import Tower.Divergence
import Tower.Asymptotic

/-!
# Exact sizes and the leading term of the logarithm

Here we derive the two recurrences of Estimate.quantitative from the groups
constructed in the proof. All exponents and both bounds are natural numbers.
-/
noncomputable section
namespace Tower.Proof
open Aux Iteration Extend Construction Natural Affine Cohom

def auxOrder (i : ℕ) := Nat.card (states i).Y
def ordersG (m : ℕ) := Nat.card (tower G₀ m).obj

private theorem c2 : Nat.card C₂ = 2 :=
  (Nat.card_congr (Multiplicative.toAdd (α := F))).trans (Nat.card_zmod 2)

theorem cardH (i : ℕ) : Nat.card (states i).H = 2 ^ Estimate.h i := by
  cases i with
  | zero => change Nat.card Unit = 2^0; simp
  | succ i =>
    change Nat.card (Fin (dim i) → C₂) = 2 ^ dim i
    rw [Nat.card_fun,Nat.card_fin,c2]

theorem cardCoef (i : ℕ) : Nat.card (Coef (states i).H) = 2^(2+Estimate.h i) := by
  unfold Coef Aux.S
  rw [Nat.card_prod, Nat.card_prod, cardH, c2, pow_add]
  rfl

theorem cardR (i : ℕ) : Nat.card (states i).R = 2^(2+Estimate.h i) := by
  cases i with
  | zero => exact XGroup.card_D
  | succ i => exact cardCoef (i+1)

theorem cardQ (i : ℕ) : Nat.card (states i).Q = if i = 0 then 64 else 32 * auxOrder i := by
  cases i with
  | zero => exact XGroup.card
  | succ i =>
    change Nat.card (Qnext (states i).y (Fin (dim i))) =
      32 * Nat.card (Ynext (states i).y (Fin (dim i)))
    unfold Qnext Ynext
    rw [total_card, total_card, cardCoef, Nat.card_prod, Nat.card_prod, XGroup.card, c2]
    rw [show (64 : ℕ) = 32 * 2 by decide]
    ac_rfl

private theorem expon (d h : ℕ) :
    (2^(2+h))^d * 2^d = 2^(d*(3+h)) := by
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

theorem aux_recurrence (i : ℕ) :
    auxOrder (i+1) = 2^(1+dim i*(3+Estimate.h i)) * Nat.card (G₂ (Fin (dim i))) * auxOrder i := by
  change Nat.card (Ynext (states i).y (Fin (dim i))) = _
  unfold Ynext
  rw [total_card, cardCoef, Nat.card_prod, Nat.card_fin, c2, pow_add 2 1, pow_one, ← expon]
  unfold auxOrder
  ac_rfl

theorem cardV (i : ℕ) : Nat.card (V (Fin (dim i))) = 2^(dim i+1) := by
  change Nat.card ((Fin (dim i) → F) × F) = _
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, pow_succ]
  unfold F
  rw [Nat.card_zmod]

theorem order_recurrence (i : ℕ) : ordersG (i+1) =
    554400 * 2^((dim i+1)*copies i + dim i*(3+Estimate.h i)) *
    Nat.card (G₂ (Fin (dim i))) * (if i = 0 then 64 else 32*auxOrder i) := by
  unfold ordersG
  rw [Iteration.orders Affine.start recurrence (i+1)]
  change Nat.card (Affine.K × Graph.H (copies i) (onTotal (Fin (dim i)) (states i).q)) = _
  rw [Nat.card_prod, Affine.card_K, SemidirectProduct.card, Nat.card_fun,
    cardV, total_card, cardR, cardQ, Nat.card_fin, Nat.card_fin, pow_add 2 ((dim i+1)*copies i),
    pow_mul 2 (dim i+1), ← expon]
  ac_rfl

theorem growth (m : ℕ) (hm : 1 ≤ m) :
    2^(2*m^3) ≤ Nat.card (tower G₀ m).obj ^ 3 ∧
    Nat.card (tower G₀ m).obj ^ 3 ≤ 2^(2*m^3 + 300*m^2) := by
  apply Estimate.quantitative auxOrder ordersG _ aux_recurrence order_recurrence m hm
  change Nat.card Unit = 1
  simp

end Tower.Proof
end
