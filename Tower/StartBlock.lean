import Tower.Start
import Tower.Recurrence

/-!
# Initialization of the recurrence

The object block contains the representation Γ → Aut(B), an explicit copy
of the binary general linear group and all hypotheses for the automorphism
calculation. Initialization is the change of coordinates on the four copies
of the center.
-/
noncomputable section
namespace Tower.Start
open Cohom Subgroup

def generalLinear : G₂ I →* Γ where
  toFun := linearLift
  map_one' := by
    apply MulEquiv.ext
    intro p
    refine Prod.ext ?_ rfl
    change Multiplicative.ofAdd (act 1 p.1.toAdd) = p.1
    rw [act_one]; rfl
  map_mul' k l := by
    apply MulEquiv.ext
    intro p
    refine Prod.ext ?_ rfl
    exact congrArg Multiplicative.ofAdd (act_mul k l p.1.toAdd)

theorem generalLinear_injective : Function.Injective generalLinear := by
  intro k l h
  apply Cohom.act_ext
  intro v
  have he := DFunLike.congr_fun h (Multiplicative.ofAdd v, 1)
  exact congrArg (fun p : Hseed => p.1.toAdd) he

def block : Iteration.Block 0 where
  Γ := Γ
  σ := σ
  input := input
  linear := generalLinear
  inj := generalLinear_injective

def centerVec : (Fin 4 → center Hseed) ≃* (Fin 4 → V I) where
  toFun p j := centerEquiv.symm (p j)
  invFun w j := centerEquiv (w j)
  left_inv p := funext (fun j => centerEquiv.apply_symm_apply (p j))
  right_inv w := funext (fun j => centerEquiv.symm_apply_apply (w j))
  map_mul' p q := funext (fun j => map_mul centerEquiv.symm (p j) (q j))

/-- The initialization isomorphism from the article. -/
def init : F4 Hseed ≃* block.H := by
  change F4 Hseed ≃* Graph.H 4 σ
  apply SemidirectProduct.congr centerVec (MulEquiv.refl Γ)
  intro g
  apply MulEquiv.ext
  intro p
  funext j
  change centerEquiv.symm (centerAction Hseed g (p j)) =
    σ g (centerEquiv.symm (p j))
  apply C_inj
  rw [C_action]
  have he (a : center Hseed) : C (centerEquiv.symm a) = a.val :=
    congrArg Subtype.val (centerEquiv.apply_symm_apply a)
  rw [he, he]
  rfl

theorem first_center : Nat.card (center (F4 Hseed)) = 32 :=
  (Nat.card_congr (centerCongr init).toEquiv).trans input.center_order

theorem first_exponent (z : center (F4 Hseed)) : z^2 = 1 := by
  apply (centerCongr init).injective
  rw [map_pow, map_one]
  exact input.center_exponent _

end Tower.Start
