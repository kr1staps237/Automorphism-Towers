import Tower.Marked
import Tower.CoreGroup

/-!
# Coefficient systems for the two auxiliary groups

S is the plane spanned by t,f. Its coordinates are ordered (t,f).
Multiplication denotes addition in every binary vector space.
-/
noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup
abbrev S := C₂ × C₂
def bit : C₂ := ofAdd (1 : F)
def t : S := (bit,1)
def f : S := (1,bit)

theorem cases₂ (a : C₂) : a = 1 ∨ a = bit :=
  (show ∀ x : F, ofAdd x = (1 : C₂) ∨ ofAdd x = bit by decide) a.toAdd

theorem bit_ne : bit ≠ 1 := by decide
theorem expS (s : S) : s*s = 1 := Prod.ext (binary_exp _) (binary_exp _)

def rho : C₂ →* MulAut S where
  toFun p := {
    toFun x := (x.1,x.2 * mask p.toAdd x.1)
    invFun x := (x.1,x.2 * mask p.toAdd x.1)
    left_inv x := Prod.ext rfl (by change x.2 * mask _ _ * mask _ _ = x.2; rw [mul_assoc,binary_exp,mul_one])
    right_inv x := Prod.ext rfl (by change x.2 * mask _ _ * mask _ _ = x.2; rw [mul_assoc,binary_exp,mul_one])
    map_mul' x y := by
      refine Prod.ext rfl ?_
      change x.2 * y.2 * mask p.toAdd (x.1 * y.1) = x.2 * mask p.toAdd x.1 * (y.2 * mask p.toAdd y.1)
      by_cases h : p.toAdd = 0 <;> simp [mask,h,mul_comm,mul_left_comm] }
  map_one' := MulEquiv.ext fun x => Prod.ext rfl (show x.2 * mask 0 x.1 = x.2 by simp [mask])
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    refine Prod.ext rfl ?_
    change x.2 * mask (a.toAdd + b.toAdd) x.1 = x.2 * mask b.toAdd x.1 * mask a.toAdd x.1
    rw [mask_add binary_exp]; ac_rfl

def alpha : XGroup →* C₂ where
  toFun x := if Core.α x.val then bit else 1
  map_one' := rfl
  map_mul' x y := by
    change (if Core.α (Core.mul x.val y.val) then bit else 1 : C₂) = _
    rw [Core.character]
    cases Core.α x.val <;> cases Core.α y.val <;> decide

def zpow : C₂ →* XGroup where
  toFun x := if x = 1 then 1 else XGroup.z
  map_one' := rfl
  map_mul' x y := by
    rcases cases₂ x with rfl|rfl <;> rcases cases₂ y with rfl|rfl <;> decide

theorem alpha_zpow (c : C₂) : alpha (zpow c) = 1 := by
  rcases cases₂ c with rfl|rfl <;> rfl

theorem zpow_cent (c : C₂) : zpow c ∈ center XGroup := by
  rw [XGroup.mem_center]
  rcases cases₂ c with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zpow_inj : Function.Injective zpow := by
  intro a b
  rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl <;> decide

structure Good {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H) : Prop where
  inj : Function.Injective y.j
  cent : center Y = ⊥
  coinv : ∀ u : H →* C₂, (∀ m h, u (y.ρ m h) = u h) → u = 1
  inner : ∀ τ : MulAut Y, (∀ x, τ x ∈ y.j.range ↔ x ∈ y.j.range) →
    ∃ a, τ = MulAut.conj a

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H)
abbrev Coef (H : Type) := S × H

def combine (M : Type) [Group M] (χ : M →* C₂) : M × Y →* MulAut (Coef H) where
  toFun p := MulEquiv.prodCongr (rho (χ p.1)) (y.ρ p.2)
  map_one' := by
    apply MulEquiv.ext
    intro c
    exact Prod.ext (DFunLike.congr_fun (map_one (rho.comp χ)) c.1)
      (DFunLike.congr_fun (map_one y.ρ) c.2)
  map_mul' a b := by
    apply MulEquiv.ext
    intro c
    exact Prod.ext (DFunLike.congr_fun (map_mul (rho.comp χ) a.1 b.1) c.1)
      (DFunLike.congr_fun (map_mul y.ρ a.2 b.2) c.2)

def dY : Datum (C₂ × Y) (Coef H) where
  exp c := Prod.ext (expS c.1) (y.exp c.2)
  ρ := combine y C₂ (MonoidHom.id _)
  j := MonoidHom.mk' (fun c => (1,y.j c.2)) (fun a b => Prod.ext (one_mul _).symm (map_mul _ _ _))
  equiv m c := Prod.ext (show 1 = m.1 * 1 * m.1⁻¹ by simp) (y.equiv _ _)
  trivial c := MulEquiv.ext fun v => Prod.ext (DFunLike.congr_fun (map_one rho) v.1)
    (DFunLike.congr_fun (y.trivial c.2) v.2)

def dQ : Datum (XGroup × Y) (Coef H) where
  exp c := Prod.ext (expS c.1) (y.exp c.2)
  ρ := combine y XGroup alpha
  j := MonoidHom.mk' (fun c => (zpow c.1.1,y.j c.2))
    (fun a b => Prod.ext (map_mul _ _ _) (map_mul _ _ _))
  equiv m c := Prod.ext
    (show zpow c.1.1 = m.1 * zpow c.1.1 * m.1⁻¹ by
      rw [mem_center_iff.mp (zpow_cent _) _,mul_inv_cancel_right]) (y.equiv _ _)
  trivial c := MulEquiv.ext fun v => Prod.ext
    (DFunLike.congr_fun (show rho (alpha (zpow c.1.1)) = 1 by rw [alpha_zpow, map_one]) v.1)
    (DFunLike.congr_fun (y.trivial c.2) v.2)

end Tower.Aux
end
