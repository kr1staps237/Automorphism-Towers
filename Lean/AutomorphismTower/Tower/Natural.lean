import Tower.Construction
import Tower.CohomBridge

/-!
# The natural module for the parabolic group

We obtain the action from the same semidirect product construction, using
a single binary coefficient. This fixes the order of the matrix and row
actions for both the center and the next semidirect product.
-/
namespace Tower.Natural
open Construction Cohom Linear Multiplicative SemidirectProduct
abbrev C₂ := Multiplicative F

def scalar : Datum C₂ C₂ where
  exp := binary_exp
  ρ := 1
  j := MonoidHom.id _
  equiv := by intro m x; change x = m*x*m⁻¹; rw [mul_comm m, mul_inv_cancel_right]
  trivial := by intro; rfl

def plane (ι : Type) : Base ι scalar ≃* V ι where
  toFun x := ofAdd (fun i => (x.left i).toAdd, x.right.toAdd)
  invFun x := ⟨fun i => ofAdd (x.toAdd.1 i), ofAdd x.toAdd.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def natural (ι : Type) [Fintype ι] [DecidableEq ι] : Parabolic ι →* MulAut (V ι) :=
  (MulAut.congr (plane ι)).toMonoidHom.comp (Construction.action scalar)

theorem formula (p : Parabolic ι) (v : V ι) :
    natural ι p v = ofAdd
      (act p.right v.toAdd.1, (∑ i, p.left.toAdd i * act p.right v.toAdd.1 i) + v.toAdd.2) := by
  change plane ι (Construction.action scalar p ((plane ι).symm v)) = _
  let u := act p.right v.toAdd.1
  have hl : tensor scalar.exp p.right ((plane ι).symm v).left = binaryCoords (ofAdd u) :=
    (tensor_binary p.right (ofAdd v.toAdd.1)).symm
  apply toAdd.injective
  apply Prod.ext
  · exact funext fun i => congrArg toAdd (congrFun hl i)
  · change (dot p.left.toAdd (tensor scalar.exp p.right ((plane ι).symm v).left)).toAdd +
      v.toAdd.2 = _
    rw [hl, dot_binary]; rfl

theorem formula_row (w : W ι) (v : V ι) :
    natural ι (inl w) v =
      ofAdd (v.toAdd.1, (∑ i, w.toAdd i * v.toAdd.1 i) + v.toAdd.2) := by
  rw [formula, right_inl, act_one, left_inl]

theorem formula_mat (k : G₂ ι) (v : V ι) :
    natural ι (inr k) v = ofAdd (linear k v.toAdd) := by
  rw [formula, left_inr, right_inr]
  simp [linear]

theorem fixes (p : Parabolic ι) : natural ι p b = b := by
  rw [formula]
  simp [b,line,act]

theorem faithful (p : Parabolic ι) (hp : natural ι p = 1) : p = 1 := by
  have hk : p.right = 1 := by
    apply act_ext
    intro x
    rw [act_one]
    have hh := DFunLike.congr_fun hp (ofAdd (x,0))
    rw [formula] at hh
    exact congrArg (fun y => (toAdd y).1) hh
  apply SemidirectProduct.ext _ hk
  apply toAdd.injective
  funext i
  have hh := DFunLike.congr_fun hp (ofAdd (Pi.single i 1,0))
  rw [formula,hk,act_one,MulAut.one_apply] at hh
  have hh' := congrArg (fun y => (toAdd y).2) hh
  simp [Pi.single_apply] at hh'
  exact hh'

def onTotal {M C : Type} [Group M] [CommGroup C] (ι : Type) [Fintype ι] [DecidableEq ι]
    (d : Datum M C) : Total ι d →* MulAut (V ι) :=
  (natural ι).comp (proj d)

theorem actionHyp {M C : Type} [Group M] [CommGroup C] (d : Datum M C) :
    ActionHyp (onTotal ι d) where
  fixes p := fixes p.right
  shears j := by
    refine ⟨row d (ofAdd (Pi.single j 1)),?_⟩
    intro x
    change natural ι (inl (ofAdd (Pi.single j 1))) (ofAdd x) = _
    rw [formula_row]
    simp [shear, Pi.single_apply, add_comm]
  changes k := ⟨mat d k,fun x => formula_mat k (ofAdd x)⟩

end Tower.Natural
