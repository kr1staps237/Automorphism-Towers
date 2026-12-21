import Tower.Recurrence
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Ring

/-!
# Cubic growth of the logarithms of the orders

We work with integer powers throughout. The main estimate places the cube
of the order between 2^(2m³) and 2^(2m³ + 300m²) for m at least one.
The hypotheses are the two size recurrences in the article.
-/

namespace Tower.Estimate
open Tower.Cohom Tower.Iteration

/-- The dimension of the marked subgroup of the auxiliary group. -/
def h : ℕ → ℕ
  | 0 => 0
  | i+1 => dim i

/-- Bound each factor of the exact order formula for the binary general
linear group between half the size of the vector space and its full size. -/
theorem gl_bounds (d : ℕ) : 2 ^ (d * (d - 1)) ≤ Nat.card (G₂ (Fin d)) ∧
    Nat.card (G₂ (Fin d)) ≤ 2 ^ (d ^ 2) := by
  have count : Nat.card (G₂ (Fin d)) = ∏ j : Fin d, (2 ^ d - 2 ^ j.val) := by
    rw [Matrix.card_GL_field (𝔽 := ZMod 2) d, ZMod.card]
  rw [count]
  constructor
  · have hl (j : Fin d) : 2 ^ (d-1) ≤ 2 ^ d - 2 ^ j.val := by
      have hjpos := j.isLt
      have hj : 2 ^ j.val ≤ 2 ^ (d-1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hh : 2 ^ d = 2 ^ (d-1) * 2 := by
        conv => lhs; rw [show d = (d-1)+1 by omega, pow_succ]
      omega
    calc
      2 ^ (d * (d-1)) = ∏ _j : Fin d, 2 ^ (d-1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.mul_comm, pow_mul]
      _ ≤ _ := Finset.prod_le_prod' (fun j _ => hl j)
  · calc
      _ ≤ ∏ _j : Fin d, 2 ^ d := Finset.prod_le_prod' (fun _ _ => Nat.sub_le _ _)
      _ = 2 ^ (d^2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sq, pow_mul]

theorem dim_bounds (i : ℕ) : i+2 ≤ dim i ∧ dim i ≤ i+4 := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | i+3 => simp only [dim, copies, extra]; omega

theorem copies_bound (i : ℕ) : copies i ≤ i+4 := by
  match i with
  | 0 => decide
  | 1 => decide
  | i+2 => simp only [copies, extra]; omega

theorem h_bounds (i : ℕ) : i ≤ h i ∧ h i ≤ i+4 := by
  match i with
  | 0 => decide
  | i+1 =>
    have := dim_bounds i
    rw [h]
    omega

private theorem step_lower (i : ℕ) :
    2*(i+1)^3 ≤ (1 + dim i*(3+h i) + dim i*(dim i-1))*3 + 2*i^3 := by
  have hd := (dim_bounds i).1
  have hh := (h_bounds i).1
  calc
    _ ≤ (1 + (i+2)*(3+i) + (i+2)*(i+1))*3 + 2*i^3 := by ring_nf; omega
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.add_le_add le_rfl (Nat.mul_le_mul hd (Nat.add_le_add le_rfl hh)))
      (Nat.mul_le_mul hd (by omega)))) le_rfl

private theorem step_upper (i : ℕ) :
    (1 + dim i*(3+h i) + (dim i)^2)*3 + (2*i^3 + 140*i^2) ≤
      2*(i+1)^3 + 140*(i+1)^2 := by
  have hd := (dim_bounds i).2
  have hh := (h_bounds i).2
  calc
    _ ≤ (1 + (i+4)*(3+(i+4)) + (i+4)^2)*3 + (2*i^3 + 140*i^2) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add
        (Nat.add_le_add le_rfl (Nat.mul_le_mul hd (Nat.add_le_add le_rfl hh)))
        (Nat.pow_le_pow_left hd 2))) le_rfl
    _ ≤ _ := by ring_nf; omega

private theorem combine (a b c : ℕ) :
    (2^a * 2^b)^3 * 2^c = 2^((a+b)*3 + c) := by
  rw [← pow_add, ← pow_mul, ← pow_add]

/-- The contribution of the successive centerless auxiliary groups. -/
theorem auxiliary (y : ℕ → ℕ) (h₀ : y 0 = 1)
    (hy : ∀ i, y (i+1) = 2^(1+dim i*(3+h i)) * Nat.card (G₂ (Fin (dim i))) * y i)
    (m : ℕ) : 2^(2*m^3) ≤ y m ^ 3 ∧ y m ^ 3 ≤ 2^(2*m^3 + 140*m^2) := by
  induction m with
  | zero => simp [h₀]
  | succ i ih =>
    rw [hy, mul_pow]
    have hg := gl_bounds (dim i)
    constructor
    · calc
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (step_lower i)
        _ = _ := (combine _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul le_rfl hg.1) _) ih.1
    · calc
        _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul le_rfl hg.2) _) ih.2
        _ = _ := combine _ _ _
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (step_upper i)

/-- At a fixed index the two recurrences share the same large factors. -/
private theorem compare (p t z a L : ℕ) (hl : a ≤ z) (hu : z ≤ 64*a) :
    2^(1+t)*L*a ≤ 554400 * 2^(p+t)*L*z ∧
    554400 * 2^(p+t)*L*z ≤ 2^(26+p) * (2^(1+t)*L*a) := by
  constructor
  · rw [pow_add 2 1, pow_one, pow_add 2 p]
    have hp : 2 ≤ 554400 * 2^p :=
      (show 2 ≤ 554400 by decide).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    rw [← mul_assoc 554400]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp le_rfl) le_rfl) hl
  · calc
      _ ≤ 554400 * 2^(p+t)*L*(64*a) := Nat.mul_le_mul_left _ hu
      _ = (554400*64) * 2^p * 2^t * L * a := by rw [pow_add]; ac_rfl
      _ ≤ (2^26 * 2) * 2^p * 2^t * L * a :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (by decide))))
      _ = _ := by rw [pow_add 2 26, pow_add 2 1, pow_one]; ac_rfl

private theorem remaining (i : ℕ) :
    (26 + (dim i + 1) * copies i)*3 + (2*(i+1)^3 + 140*(i+1)^2) ≤
      2*(i+1)^3 + 300*(i+1)^2 := by
  have hd := (dim_bounds i).2
  have hn := copies_bound i
  calc
    _ ≤ (26 + ((i+4) + 1) * (i+4))*3 + (2*(i+1)^3 + 140*(i+1)^2) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl
        (Nat.mul_le_mul (Nat.add_le_add hd le_rfl) hn))) le_rfl
    _ ≤ _ := by ring_nf; omega

/-- An explicit bound, valid beginning with the first automorphism group. -/
theorem quantitative (y g : ℕ → ℕ) (h₀ : y 0 = 1)
    (hy : ∀ i, y (i+1) = 2^(1+dim i*(3+h i)) * Nat.card (G₂ (Fin (dim i))) * y i)
    (hg : ∀ i, g (i+1) = 554400 * 2^((dim i+1)*copies i + dim i*(3+h i)) *
      Nat.card (G₂ (Fin (dim i))) * (if i = 0 then 64 else 32*y i))
    (m : ℕ) (hm : 1 ≤ m) :
    2^(2*m^3) ≤ g m ^ 3 ∧ g m ^ 3 ≤ 2^(2*m^3 + 300*m^2) := by
  cases m with
  | zero => omega
  | succ i =>
    have hl : y i ≤ (if i = 0 then 64 else 32*y i) := by
      split
      · subst i; rw [h₀]; decide
      · exact Nat.le_mul_of_pos_left _ (by decide)
    have hu : (if i = 0 then 64 else 32*y i) ≤ 64*y i := by
      split
      · subst i; rw [h₀, mul_one]
      · exact Nat.mul_le_mul_right _ (by decide)
    have hs : y (i+1) ≤ g (i+1) ∧
        g (i+1) ≤ 2^(26 + (dim i + 1) * copies i) * y (i+1) := by
      rw [hy, hg]
      exact compare _ _ _ _ _ hl hu
    have aux := auxiliary y h₀ hy (i+1)
    constructor
    · exact aux.1.trans (Nat.pow_le_pow_left hs.1 3)
    · calc
        _ ≤ _ := Nat.pow_le_pow_left hs.2 3
        _ = _ := mul_pow _ _ _
        _ ≤ _ := Nat.mul_le_mul le_rfl aux.2
        _ = 2^((26 + (dim i + 1) * copies i)*3 + (2*(i+1)^3 + 140*(i+1)^2)) := by
          rw [← pow_mul, ← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (remaining i)

/-- An integer formulation of the claimed asymptotic estimate. -/
theorem estimate (y g : ℕ → ℕ) (h₀ : y 0 = 1)
    (hy : ∀ i, y (i+1) = 2^(1+dim i*(3+h i)) * Nat.card (G₂ (Fin (dim i))) * y i)
    (hg : ∀ i, g (i+1) = 554400 * 2^((dim i+1)*copies i + dim i*(3+h i)) *
      Nat.card (G₂ (Fin (dim i))) * (if i = 0 then 64 else 32*y i)) :
    ∃ C : ℕ, ∀ m : ℕ, 2 ≤ m →
      2^(2*m^3) ≤ g m ^ 3 * 2^(C*m^2) ∧ g m ^ 3 ≤ 2^(2*m^3 + C*m^2) := by
  refine ⟨300,?_⟩
  intro m hm
  obtain ⟨hl,hu⟩ := quantitative y g h₀ hy hg m (by omega)
  exact ⟨hl.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))),hu⟩

end Tower.Estimate
