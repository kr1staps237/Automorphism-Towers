import Tower.QStep
import Tower.FirstLink
import Tower.AffineStart

/-!
# An explicit divergent tower

All four groups in the induction vary with the index. The record below
stores the groups together with their current hypotheses. No existence
or recurrence hypothesis is required by the final theorem.
-/
noncomputable section
namespace Tower.Proof
open Aux Iteration Extend Construction Natural
open Affine

structure State (m : ℕ) where
  Q : Type
  R : Type
  Y : Type
  H : Type
  [gQ : Group Q]
  [gR : CommGroup R]
  [gY : Group Y]
  [gH : CommGroup H]
  [finQ : Finite Q]
  [finR : Finite R]
  [finY : Finite Y]
  [finH : Finite H]
  q : Datum Q R
  y : Datum Y H
  z : R
  valid : Valid q z
  good : Good y
  chars : (Y →* C₂) ≃* E m
  link : Link q z y (extra m)

attribute [instance] State.gQ State.gR State.gY State.gH
attribute [instance] State.finQ State.finR State.finY State.finH

local instance finiteSDP {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    {φ : B →* MulAut A} : Finite (A ⋊[φ] B) :=
  Finite.of_equiv (A × B) SemidirectProduct.equivProd.symm

def initial : State 0 where
  Q := XGroup
  R := SeedIso.D
  Y := Unit
  H := Unit
  q := SeedIso.d₀
  y := trivialY
  z := SeedIso.z
  valid := seedValid
  good := trivialGood
  chars := {
    toFun := fun _ => 1
    invFun := fun _ => 1
    left_inv := by
      intro x
      apply MonoidHom.ext
      intro u
      have h : u = 1 := Subsingleton.elim _ _
      rw [h]; exact (map_one x).symm
    right_inv := fun v => funext fun j => Fin.elim0 j
    map_mul' := fun _ _ => (one_mul _).symm }
  link := firstLink

def advance {m : ℕ} (s : State m) : State (m+1) where
  Q := Qnext s.y (Fin (dim m))
  R := Coef (Hnext (Fin (dim m)))
  Y := Ynext s.y (Fin (dim m))
  H := Hnext (Fin (dim m))
  q := nextQ s.y _
  y := nextY s.y _
  z := (f,1)
  valid := nextValid s.good (dim_ge m)
  good := good_nextY s.good (dim_ge m)
  chars := nextY_rank s.good (dim_ge m) s.chars
  link := nextLink s.good (dim_ge m)
    ((MulEquiv.prodCongr (MulEquiv.refl C₂) s.chars).trans (prepend_bit m))

def states : ∀ m, State m
  | 0 => initial
  | m+1 => advance (states m)

def recurrence : Iteration.Recurrence Start.Hseed where
  data i := (states i).valid.block i
  init := SeedIso.init
  next i := Link.advance (m := i) (states i).link (states i).valid

/-- Short's problem, in the equivalent form of divergence of the orders. -/
theorem divergence : Iteration.Diverges Affine.G₀ :=
  Affine.diverges_of_recurrence recurrence

theorem strict_orders (m : ℕ) :
    Nat.card (tower G₀ m).obj ∣ Nat.card (tower G₀ (m+1)).obj ∧
    Nat.card (tower G₀ m).obj < Nat.card (tower G₀ (m+1)).obj :=
  tower_steps Affine.start recurrence m

theorem centers (m : ℕ) :
    Nat.card (Subgroup.center (tower G₀ m).obj) = 2 ^ rank m :=
  tower_centers Affine.start recurrence m

theorem embeds (A : Type) [Group A] [Finite A] (i : ℕ) (h : Nat.card A ≤ i) :
    ∃ f : A →* (tower G₀ (i+1)).obj, Function.Injective f :=
  tower_embeds Affine.start recurrence A i h

end Tower.Proof
end
