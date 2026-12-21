import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Group

/-!
# Cardinalities in the finite tower

All automorphisms here are actual multiplicative equivalences.  The calculation
of the multiplier uses the kernel of conjugation and Lagrange's theorem.
-/
namespace Tower
open Subgroup

variable {A B Q : Type} [Group A] [Group B] [Group Q]

def transportAut (e : A ≃* B) : MulAut A ≃* MulAut B where
  toFun f := (e.symm.trans f).trans e
  invFun f := (e.trans f).trans e.symm
  left_inv f := by ext; simp
  right_inv f := by ext; simp
  map_mul' f g := by ext; simp

/-- A diagonal action on functions, including the powers of the center. -/
def diagonal (n : ℕ) (ρ : Q →* MulAut A) : Q →* MulAut (Fin n → A) where
  toFun g := {
    toFun := fun x i => ρ g (x i)
    invFun := fun x i => (ρ g).symm (x i)
    left_inv := by intro x; funext i; exact (ρ g).symm_apply_apply _
    right_inv := by intro x; funext i; exact (ρ g).apply_symm_apply _
    map_mul' := by intro x y; funext i; exact map_mul _ _ _ }
  map_one' := by ext x i; change ρ 1 (x i) = x i; rw [map_one]; rfl
  map_mul' := by
    intro g h
    ext x i
    change ρ (g*h) (x i) = ρ g (ρ h (x i))
    rw [map_mul]; rfl

def centerAction (A : Type) [Group A] : MulAut A →* MulAut (center A) where
  toFun e := centerCongr e
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

abbrev F4 (A : Type) [Group A] :=
  (Fin 4 → center A) ⋊[diagonal 4 (centerAction A)] MulAut A

theorem ker_conj (A : Type) [Group A] : (MulAut.conj (G := A)).ker = center A := by
  ext a
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro h b
    have he := DFunLike.congr_fun h b
    change a * b * a⁻¹ = b at he
    exact ((mul_inv_eq_iff_eq_mul).mp he).symm
  · intro h
    ext b
    change a * b * a⁻¹ = b
    exact (mul_inv_eq_iff_eq_mul).mpr (h b).symm

theorem outer_multiplier (A : Type) [Group A] [Finite A] :
    Nat.card (F4 A) =
      Nat.card A * (Nat.card (center A)^3 * (MulAut.conj (G := A)).range.index) := by
  have hk := (MulAut.conj (G := A)).ker.card_mul_index
  rw [Subgroup.index_ker, ker_conj] at hk
  rw [SemidirectProduct.card, Nat.card_fun, Nat.card_fin,
      ← (MulAut.conj (G := A)).range.card_mul_index]
  conv => rhs; rw [← hk]
  rw [show 4 = 3 + 1 from rfl, pow_succ]
  ac_rfl

theorem proper_F4 (A : Type) [Group A] [Finite A] (h : 1 < Nat.card (center A)) :
    Nat.card A ∣ Nat.card (F4 A) ∧ Nat.card A < Nat.card (F4 A) := by
  rw [outer_multiplier]
  refine ⟨dvd_mul_right _ _, ?_⟩
  have hi : 0 < (MulAut.conj (G := A)).range.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hp : 1 < Nat.card (center A)^3 := by
    simpa using Nat.pow_lt_pow_right h (show 0 < 3 by decide)
  have hh := Nat.le_mul_of_pos_right (Nat.card (center A)^3) hi
  simpa using Nat.mul_lt_mul_of_pos_left (hp.trans_le hh) (Nat.card_pos (α := A))

def centerProduct (A B : Type) [Group A] [Group B] :
    center (A × B) ≃ (center A × center B) where
  toFun x := (⟨x.val.1, mem_center_iff.mpr fun a =>
    congrArg Prod.fst (mem_center_iff.mp x.property (a,1))⟩,
    ⟨x.val.2, mem_center_iff.mpr fun b =>
    congrArg Prod.snd (mem_center_iff.mp x.property (1,b))⟩)
  invFun x := ⟨(x.1.val,x.2.val), mem_center_iff.mpr fun g =>
    Prod.ext (mem_center_iff.mp x.1.property g.1) (mem_center_iff.mp x.2.property g.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Center
variable {V : Type} [CommGroup V] (n : ℕ) (ρ : Q →* MulAut V)

abbrev Fixed := {v : V // ∀ g, ρ g v = v}

/-- The center calculation of (5), separating the action hypotheses from
the description of the group acting. -/
def centerDiagonal (hz : ∀ z : center Q, ρ z.val = 1) :
    center ((Fin n → V) ⋊[diagonal n ρ] Q) ≃ ((Fin n → Fixed ρ) × center Q) where
  toFun x := (fun i => ⟨x.val.left i, fun g => by
    have h := congrArg (fun y => y.left i)
      (mem_center_iff.mp x.property (SemidirectProduct.inr g))
    change 1 * ρ g (x.val.left i) = x.val.left i * ρ x.val.right 1 at h
    simpa using h⟩, ⟨x.val.right, mem_center_iff.mpr fun g =>
      congrArg SemidirectProduct.right (mem_center_iff.mp x.property (SemidirectProduct.inr g))⟩)
  invFun x := ⟨⟨fun i => (x.1 i).val, x.2.val⟩, mem_center_iff.mpr fun g => by
    refine SemidirectProduct.ext ?_ (mem_center_iff.mp x.2.property _)
    funext i
    change g.left i * ρ g.right (x.1 i).val = (x.1 i).val * ρ x.2.val (g.left i)
    rw [(x.1 i).property, hz x.2, MulAut.one_apply, mul_comm]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem center_size (hz : ∀ z : center Q, ρ z.val = 1)
    (hf : Nat.card (Fixed ρ) = 2) (hq : Nat.card (center Q) = 2) :
    Nat.card (center ((Fin n → V) ⋊[diagonal n ρ] Q)) = 2 ^ (n+1) := by
  rw [Nat.card_congr (centerDiagonal n ρ hz), Nat.card_prod, Nat.card_fun, hf, hq,
    Nat.card_fin, pow_succ]
end Center
end Tower
