import ChallengeTower
import Mathlib.GroupTheory.Nilpotent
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

/-!
# Comparator challenge for the conditional result of Section 4

This file records the target proposition and all of its project-specific definitions.
It imports only mathlib. The solution module is compiled separately, and must prove
the same proposition without relying on the placeholder below. This challenge makes
no assertion that the three local hypotheses have been proved.
-/

namespace CoreDisplacement

open Subgroup

variable {P Q : Type*} [Group P] [Group Q] {p : ℕ}

/-- An abelian subgroup of exponent dividing p. -/
structure Elementary (p : ℕ) (A : Subgroup P) : Prop where
  comm : ∀ x ∈ A, ∀ y ∈ A, Commute x y
  power : ∀ x ∈ A, x ^ p = 1

/-- An elementary abelian subgroup of largest order in its ambient group. -/
def Largest (p : ℕ) (A : Subgroup P) : Prop :=
  Elementary p A ∧ ∀ K : Subgroup P, Elementary p K → Nat.card K ≤ Nat.card A

variable {E : Subgroup P}

variable (E)

/-- The intersection of all conjugates of E in P. -/
abbrev F := E.normalCore
/-- The normal closure of E in P. -/
abbrev L := normalClosure (E : Set P)
/-- The product of the core F with the commutator subgroup [P,L]. -/
def B := F E ⊔ ⁅(⊤ : Subgroup P),L E⁆

instance B_normal (E : Subgroup P) : (B E).Normal := by
  unfold B
  infer_instance

/-- The kernel of the conjugation action of P/B on F, for abelian E. -/
def K (E : Subgroup P) : Subgroup (P ⧸ B E) :=
  (centralizer (F E : Set P)).map (QuotientGroup.mk' (B E))

end CoreDisplacement

namespace CorePropagation

open Subgroup

universe u v

variable {P : ℕ → Type u} [∀ i, Group (P i)]

/-- Composite from the initial group to the nth vertex. -/
def through (u : ∀ i, P i →* P (i+1)) : ∀ n, P 0 →* P n
  | 0 => MonoidHom.id _
  | n + 1 => (u n).comp (through u n)

end CorePropagation

namespace CoreTower

open Subgroup CoreDisplacement

universe u v

section Step

variable {P Q : Type*} [Group P] [Group Q] {p : ℕ} {E : Subgroup P}

/-- Conjugation followed by the specified identification of the next group. -/
def inner (j : MulAut P ≃* Q) : P →* Q := j.toMonoidHom.comp MulAut.conj

end Step

end CoreTower

namespace CentralLift

open Subgroup

variable {p : ℕ} {G : Type*} [Group G]

variable {P : Type*} [Group P]

/-- A crossed map with values in E for the conjugation action of P. -/
structure Crossed (E : Subgroup P) (δ : P → P) : Prop where
  mem : ∀ x, δ x ∈ E
  mul : ∀ x y, δ (x * y) = δ x * (x * δ y * x⁻¹)

/-- The two inputs from transfer, in multiplicative notation. For a map on
P/E the crossed identity is tested on its pullback to P. -/
structure Transfer (E : Subgroup P) [E.Normal] : Prop where
  range : ∀ d : P ⧸ E → P, Crossed E (fun x => d x) →
    ∀ g, d g ∈ ⁅E, (⊤ : Subgroup P)⁆
  lift : ∀ s : E →* P, (∀ e, s e ∈ E ⊓ center P) →
    (∀ w : E, w.val ∈ center P → s w = 1) →
    (∀ (x : P) (e : E), s (MulAut.conjNormal x e) = x * s e * x⁻¹) →
    ∃ δ : P → P, Crossed E δ ∧ ∀ e : E, δ e = s e

end CentralLift

namespace Derivations
open Subgroup CoreDisplacement CentralLift

variable {P : Type*} [Group P] {E : Subgroup P}

/-- Use the coset space as domain. Normality of B ensures that this is a group
in the application, but the cardinality argument works on the coset space. -/
def Z (E : Subgroup P) :=
  {d : P ⧸ B E → P // Crossed (F E) (fun x : P => d x)}

end Derivations

namespace FixedSpace
open Subgroup CoreDisplacement CoreTower

variable {P : Type*} [Group P] {p : ℕ} {E : Subgroup P}

/-- V is the kernel on F of the action of the chosen conjugate X. -/
def V (E X : Subgroup P) := X ⊓ centralizer (F E : Set P)

/-- The fixed-space dimension of F on X, multiplied by the order
of the acting group X/V, is the dimension of F. -/
def Dimensions (p : ℕ) (E : Subgroup P) : Prop :=
  ∀ a : MulAut P, let X := E.map a.toMonoidHom
    ∃ r : ℕ, 0 < r ∧ Nat.card (F E ⊓ centralizer (X : Set P) : Subgroup P) = p ^ r ∧
      Nat.card (F E) = p ^ ((V E X).relIndex X * r)

end FixedSpace

namespace KernelCounting

open Subgroup CoreDisplacement

variable {p : ℕ} [Fact p.Prime] {G A : Type*} [Group G] [Group A]

/-- Restriction at the subgroup K acting trivially on F, after taking
powers of p and clearing denominators. -/
def Inequality (E : Subgroup G) : Prop :=
  Nat.card (K E →* F E) * Nat.card (F E) ^ (K E).index ≤
    Nat.card (F E) * Nat.card (Derivations.Z E) ^ (K E).index

end KernelCounting

namespace FromRestriction

open Subgroup CoreDisplacement
open CentralLift (Transfer)

universe u v

variable {p : ℕ} {G : Type*} [Group G] {E : Subgroup G}

/-- Three local inputs. Z is the actual set of crossed maps out of P/B.
The dimension formula in the second field says that the dimension of F
is its fixed-space dimension times the size of the action image. -/
structure RestrictionInputs (p : ℕ) {G : Type*} [Group G] (A : Subgroup G) : Prop where
  count : KernelCounting.Inequality A
  free : Nontrivial (K A) → IsCyclic (K A) →
    Nat.card (Derivations.Z A) = Nat.card (F A) → FixedSpace.Dimensions p A
  transfer : ∀ [_h : A.Characteristic], Nontrivial (K A) → IsCyclic (K A) →
    Nat.card (Derivations.Z A) = Nat.card (F A) →
    ¬ IsCyclic (G ⧸ A) → Transfer A

/-- The conditional obstruction to a tower of finite p-groups whose centers
have exponent greater than p. The count, freeness and transfer properties
in RestrictionInputs are assumptions. See the draft, page 17. -/
theorem no_tower {P : ℕ → Type u} [∀ i, Group (P i)] [∀ i, Finite (P i)] [Fact p.Prime]
    (j : ∀ i, MulAut (P i) ≃* P (i+1))
    (hp : ∀ i, IsPGroup p (P i)) (hz : ∀ i, ∃ z ∈ center (P i), z ^ p ≠ 1)
    (E₀ : Subgroup (P 0)) (h0 : Elementary p E₀)
    (hmax : ∀ i, ∀ A : Subgroup (P i), Elementary p A → Nat.card A ≤ Nat.card E₀)
    {S : Type v} [Group S] [IsCyclic S] (q : P 0 →* S)
    (hdies : ∀ x ∈ q.ker, ∃ n, CorePropagation.through (fun i => CoreTower.inner (j i)) n x = 1)
    (hlocal : ∀ i, ∀ A : Subgroup (P i), Largest p A → RestrictionInputs p A) : False := by
  sorry

end FromRestriction

/-!
# Unrestricted finite periods

The tower is specified in ChallengeTower.lean without importing any proofs.
-/

theorem no_nontrivial_finite_periods
    (G : Type) [Group G] [Finite G] (n : ℕ) (hn : 0 < n)
    (hr : Nonempty ((Tower.Iteration.tower G n).obj ≃* G)) :
    Nonempty (MulAut G ≃* G) := by
  sorry

theorem finite_automorphism_cycle {P : ℕ → Type*} [∀ i, Group (P i)] [Finite (P 0)]
    (n : ℕ) (hn : 0 < n) (step : ∀ i < n, Nonempty (MulAut (P i) ≃* P (i+1)))
    (hr : Nonempty (P n ≃* P 0)) : Nonempty (MulAut (P 0) ≃* P 0) := by
  sorry
