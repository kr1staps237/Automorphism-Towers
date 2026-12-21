import Tower.Divergence

/-!
# Changing the four primes

The variable groups do not depend on the four distinct odd primes. The
products of affine groups and of dihedral groups give the same tower
from the first automorphism group onwards.
-/

noncomputable section
namespace Tower.Family
open Affine Iteration

structure Degrees where
  p : Fin 4 → ℕ
  prime : ∀ i, (p i).Prime
  odd : ∀ i, Odd (p i)
  inj : Function.Injective p

variable (d : Degrees)
instance isPrime (i : Fin 4) : Fact (d.p i).Prime := ⟨d.prime i⟩
abbrev D := ∀ i, Dihedral (d.p i)
abbrev A := ∀ i, Full (d.p i)
abbrev seed := D d × Start.Hseed
abbrev affineSeed := A d × Start.Hseed

theorem multiplier : Nat.card (A d) =
    Nat.card (D d) * ∏ i, ((d.p i - 1) / 2) := by
  unfold A D
  rw [Nat.card_pi, Nat.card_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [card_full, card_dihedral (d.odd i), mul_assoc]
  have h := full_even (d.odd i)
  rw [card_units_top] at h
  rw [Nat.mul_div_cancel' h]

def fromDihedral : Iteration.Start (D d) (A d) Start.Hseed :=
  Product.start (F := fun i => Dihedral (d.p i)) (K := fun i => Full (d.p i))
    (fun i => signFactor (d.odd i)) d.prime d.inj (fun i => signEquiv (d.odd i))
    (fun i => fullFactor (d.odd i)) (fun i => fullEquiv (d.odd i)) d.odd
    (fun i => by
      rw [card_dihedral (d.odd i), card_full]
      apply Nat.mul_dvd_mul_left
      have h := full_even (d.odd i)
      rwa [card_units_top] at h)
    Start.two_group Start.card_center Start.center_exponent

def fromAffine : Iteration.Start (A d) (A d) Start.Hseed :=
  { fromDihedral d with first := (fromDihedral d).later, order := dvd_rfl }

theorem divergence : Diverges (seed d) := tower_diverges (fromDihedral d) Proof.recurrence

theorem affine_divergence : Diverges (affineSeed d) :=
  tower_diverges (fromAffine d) Proof.recurrence

theorem strict_orders (m : ℕ) :
    Nat.card (tower (seed d) m).obj ∣ Nat.card (tower (seed d) (m+1)).obj ∧
    Nat.card (tower (seed d) m).obj < Nat.card (tower (seed d) (m+1)).obj :=
  tower_steps (fromDihedral d) Proof.recurrence m

theorem centers (m : ℕ) :
    Nat.card (Subgroup.center (tower (seed d) m).obj) = 2 ^ rank m :=
  tower_centers (fromDihedral d) Proof.recurrence m

def same_tail (i : ℕ) :
    (tower (seed d) (i+1)).obj ≃* (tower (affineSeed d) (i+1)).obj :=
  (identify (fromDihedral d) Proof.recurrence (i+1)).trans
    (identify (fromAffine d) Proof.recurrence (i+1)).symm

end Tower.Family
end
