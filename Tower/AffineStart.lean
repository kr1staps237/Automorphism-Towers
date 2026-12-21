import Tower.Affine
import Tower.StartBlock
import Tower.Bits

set_option maxHeartbeats 4000000

/-!
# The concrete starting group and the first two full automorphisms

The four primes and both products of factors are explicit. This file
discharges every field of Iteration.Start and applies the direct product
calculation twice. The final result isolates the remaining recurrence
for the variable groups.
-/

noncomputable section
namespace Tower.Affine

def degrees : Fin 4 → ℕ := ![3, 5, 7, 11]

theorem degrees_prime : ∀ i, (degrees i).Prime := by decide

theorem degrees_odd : ∀ i, Odd (degrees i) := by
  intro i
  exact (degrees_prime i).odd_of_ne_two
    ((show ∀ j, degrees j ≠ 2 from by decide) i)

theorem degrees_inj : Function.Injective degrees := by
  intro i j h
  exact (show ∀ k l, degrees k = degrees l → k = l from by decide) i j h

instance prime_degree (i : Fin 4) : Fact (degrees i).Prime := ⟨degrees_prime i⟩

abbrev K₀ := ∀ i : Fin 4, Dihedral (degrees i)
abbrev K := ∀ i : Fin 4, Full (degrees i)
abbrev G₀ := K₀ × Start.Hseed

theorem card_K₀ : Nat.card K₀ = 18480 := by
  rw [Nat.card_pi, Fin.prod_univ_four]
  rw [card_dihedral (degrees_odd 0), card_dihedral (degrees_odd 1),
      card_dihedral (degrees_odd 2), card_dihedral (degrees_odd 3)]
  decide

theorem card_K : Nat.card K = 554400 := by
  rw [Nat.card_pi, Fin.prod_univ_four]
  simp only [card_full]
  decide

theorem card_G₀ : Nat.card G₀ = 9461760 := by
  rw [Nat.card_prod, card_K₀, Start.card_Hseed]

/-- The fixed factors in the first step and all later steps. -/
def start : Iteration.Start K₀ K Start.Hseed :=
  Product.start (F := fun i => Dihedral (degrees i)) (K := fun i => Full (degrees i))
    (fun i => signFactor (degrees_odd i)) degrees_prime degrees_inj
    (fun i => signEquiv (degrees_odd i))
    (fun i => fullFactor (degrees_odd i))
    (fun i => fullEquiv (degrees_odd i)) degrees_odd
    (fun i => by
      rw [card_dihedral (degrees_odd i), card_full]
      apply Nat.mul_dvd_mul_left
      have h := full_even (degrees_odd i)
      rwa [card_units_top] at h)
    Start.two_group Start.card_center Start.center_exponent

def first : MulAut G₀ ≃* K × F4 Start.Hseed :=
  start.first.apply (fun j => Split.trivialCore_of_two_group (start.odd j) start.small)
    start.exp

def firstBlock : MulAut G₀ ≃* K × Start.block.H :=
  first.trans (MulEquiv.prodCongr (MulEquiv.refl K) Start.init)

def second : MulAut (MulAut G₀) ≃* K × F4 (F4 Start.Hseed) :=
  (MulAut.congr first).trans (start.later.apply
    (fun j => letI : Fact (start.p j).Prime := ⟨start.prime j⟩; Split.trivialCore_F4 (start.odd j)
      (Split.trivialCore_of_two_group (start.odd j) start.small) start.exp)
    Start.first_exponent)

open Subgroup

theorem center_G₀ : Nat.card (center G₀) = 32 := by
  rw [Nat.card_congr (centerProduct K₀ Start.Hseed), Nat.card_prod,
      card_eq_one.mpr start.first.centerless, start.size]

theorem center_first : Nat.card (center (MulAut G₀)) = 32 := by
  rw [Nat.card_congr (centerCongr first).toEquiv, Nat.card_congr (centerProduct K _),
      Nat.card_prod, card_eq_one.mpr start.later.centerless, Start.first_center]

theorem grows_first :
    Nat.card G₀ ∣ Nat.card (MulAut G₀) ∧ Nat.card G₀ < Nat.card (MulAut G₀) := by
  rw [Nat.card_congr first.toEquiv, Nat.card_prod (α := K₀), Nat.card_prod (α := K)]
  have hh := proper_F4 Start.Hseed (by rw [Start.card_center]; decide)
  exact ⟨Nat.mul_dvd_mul start.order hh.1,
    (Nat.mul_lt_mul_of_pos_left hh.2 Nat.card_pos).trans_le
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd Nat.card_pos start.order))⟩

theorem grows_second :
    Nat.card (MulAut G₀) ∣ Nat.card (MulAut (MulAut G₀)) ∧
    Nat.card (MulAut G₀) < Nat.card (MulAut (MulAut G₀)) := by
  let : Finite (F4 Start.Hseed) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  rw [Nat.card_congr second.toEquiv, Nat.card_congr first.toEquiv,
      Nat.card_prod, Nat.card_prod]
  have hh := proper_F4 (F4 Start.Hseed) (by rw [Start.first_center]; decide)
  exact ⟨Nat.mul_dvd_mul_left _ hh.1, Nat.mul_lt_mul_of_pos_left hh.2 Nat.card_pos⟩

private theorem derived_commute {p : ℕ} [Fact p.Prime] {C : Subgroup (ZMod p)ˣ}
    (x y u w : G C) :
    Commute (x * y * x⁻¹ * y⁻¹) (u * w * u⁻¹ * w⁻¹) := by
  have h (m n : G C) : m * n * m⁻¹ * n⁻¹ ∈ trans C := by
    change (m * n * m⁻¹ * n⁻¹).right = 1
    simp [mul_assoc]
  have h' : u * w * u⁻¹ * w⁻¹ ∈ centralizer (trans C : Set (G C)) := by
    rw [centralizer_trans]
    exact h _ _
  exact mem_centralizer_iff.mp h' _ (h x y)

private theorem seed_derived (x y : PGroup) :
    (x * y * x⁻¹ * y⁻¹).val &&& 24 = 0 := by
  change Seed.mul (Seed.mul (Seed.mul x.val y.val) (Seed.inv x.val)) (Seed.inv y.val) &&& 24 = 0
  unfold Seed.inv Seed.mul Seed.rotate Seed.jordan Seed.P
  tower_bits

/-- The metabelian law holds in the specified starting group. -/
theorem metabelian (x y u w : G₀) :
    Commute (x * y * x⁻¹ * y⁻¹) (u * w * u⁻¹ * w⁻¹) := by
  apply Prod.ext
  · exact funext fun i => derived_commute (x.1 i) (y.1 i) (u.1 i) (w.1 i)
  apply Prod.ext
  · exact mul_comm _ _
  · have h (s t : Seed.P) (hs : s &&& 24 = 0) (ht : t &&& 24 = 0) :
        Seed.mul s t = Seed.mul t s := by
      unfold Seed.mul Seed.rotate Seed.jordan Seed.P at *
      tower_bits
    exact PGroup.ext (h _ _ (seed_derived x.2.2 y.2.2) (seed_derived u.2.2 w.2.2))

theorem diverges_of_recurrence (r : Iteration.Recurrence Start.Hseed) :
    Iteration.Diverges G₀ :=
  Iteration.tower_diverges start r

end Tower.Affine
