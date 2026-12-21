import Tower.StartBlock
import Tower.Marked

/-!
# Binary characters of P and the designated subgroup of X

The character attached to c in D is recovered from the central
displacement of the corresponding automorphism of P. The construction
is equivariant for conjugation by X.
-/
noncomputable section
namespace Tower.SeedIso
open Start Construction Cohom Linear Multiplicative Subgroup

abbrev D := ↥XGroup.D

instance : CommGroup D where
  __ := (inferInstance : Group D)
  mul_comm a b := Subtype.ext (XGroup.D_commute a.property b.property)

def z : D := ⟨XGroup.z, XGroup.center_le_D ((XGroup.mem_center _).mpr (Or.inr rfl))⟩

def rho : XGroup →* MulAut D where
  toFun x :=
    { toFun c := ⟨MulAut.conj x c.val, (inferInstance : XGroup.D.Normal).conj_mem _ c.property x⟩
      invFun c := ⟨MulAut.conj x⁻¹ c.val, (inferInstance : XGroup.D.Normal).conj_mem _ c.property x⁻¹⟩
      left_inv c := Subtype.ext (by simp; group)
      right_inv c := Subtype.ext (by simp; group)
      map_mul' a b := Subtype.ext (map_mul (MulAut.conj x) a.val b.val) }
  map_one' := MulEquiv.ext fun c => Subtype.ext (by simp)
  map_mul' _ _ := MulEquiv.ext fun c => Subtype.ext (by simp)

def d₀ : Datum XGroup D where
  exp c := Subtype.ext (XGroup.D_square c.property)
  ρ := rho
  j := XGroup.D.subtype
  equiv _ _ := rfl
  trivial c := by
    apply MulEquiv.ext
    intro v
    apply Subtype.ext
    change c.val * v.val * c.val⁻¹ = v.val
    rw [XGroup.D_commute c.property v.property, mul_inv_cancel_right]

theorem d_inj : Function.Injective d₀.j := Subtype.val_injective
theorem d_center (x : XGroup) : x ∈ center XGroup ↔ x = 1 ∨ x = d₀.j z := XGroup.mem_center x
theorem d_nonzero : z ≠ 1 := fun h => XGroup.involution.1 (congrArg Subtype.val h)
theorem d_comm : ∃ a b : XGroup, a*b = d₀.j z * (b*a) := by
  obtain ⟨p,q,h⟩ := XGroup.involution.2.2
  have h' := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_iff_eq_mul.mp h)
  rw [mul_assoc] at h'
  exact ⟨p,q,h'⟩

abbrev T := Total I d₀
abbrev Two := Multiplicative F

/-- The binary value of the displacement of p under c. -/
def value (p : PGroup) (c : D) : Two :=
  ofAdd (if PGroup.autEquiv c.val p = p then 0 else 1)

theorem eval_eq (p : PGroup) (c : D) :
    PGroup.autEquiv c.val p = p * zz (value p c).toAdd := by
  have hh := (PGroup.mem_shears _).mp ((PGroup.marked c.val).mpr c.property) p
  change _ = p * zz (if PGroup.autEquiv c.val p = p then 0 else 1)
  split
  · simpa using ‹PGroup.autEquiv c.val p = p›
  · simpa using hh.resolve_left ‹PGroup.autEquiv c.val p ≠ p›

theorem fix_zz (g : MulAut PGroup) (s : F) : g (zz s) = zz s := by
  rcases binary s with rfl|rfl <;> simp [fix_z]

theorem val_mul (p q : PGroup) (c : D) : value (p*q) c = value p c * value q c := by
  apply toAdd.injective
  apply zz_inj
  apply mul_left_cancel (a := p*q)
  change p*q * zz (value (p*q) c).toAdd =
    p*q * zz ((value p c).toAdd + (value q c).toAdd)
  rw [← eval_eq, map_mul, eval_eq p, eval_eq q, zz_add, mul_assoc,
    ← mul_assoc (zz _) q, ← mem_center_iff.mp (zz_center _) q]
  simp only [mul_assoc]

def ev (p : PGroup) : D →* Two := MonoidHom.mk' (value p) (by
  intro a b
  apply toAdd.injective
  apply zz_inj
  apply mul_left_cancel (a := p)
  change p * zz (value p (a*b)).toAdd = p * zz ((value p a).toAdd + (value p b).toAdd)
  rw [← eval_eq, zz_add]
  change PGroup.autEquiv (a.val*b.val) p = _
  rw [map_mul, MulAut.mul_apply, eval_eq p b, map_mul, fix_zz, eval_eq p a, mul_assoc])

theorem ev_z (c : D) : ev PGroup.z c = 1 := by
  change value PGroup.z c = 1
  unfold value
  rw [fix_z, ite_eq_left rfl]
  rfl

theorem ev_one (c : D) : ev 1 c = 1 := by
  change value 1 c = 1
  unfold value
  rw [map_one, ite_eq_left rfl]
  rfl

theorem ev_sep {c : D} (h : ∀ p, ev p c = 1) : c = 1 := by
  apply Subtype.ext
  apply PGroup.autEquiv.injective
  change PGroup.autEquiv c.val = PGroup.autEquiv 1
  rw [map_one]
  apply MulEquiv.ext
  intro p
  rw [eval_eq]
  have he : (value p c).toAdd = 0 := congrArg toAdd (h p)
  rw [he, zz_zero, mul_one]
  rfl

theorem ev_eqv (m : XGroup) (p : PGroup) (c : D) :
    ev (PGroup.autEquiv m p) (d₀.ρ m c) = ev p c := by
  apply toAdd.injective
  apply zz_inj
  apply mul_left_cancel (a := PGroup.autEquiv m p)
  change _ * zz (value _ _).toAdd = _ * zz (value _ _).toAdd
  rw [← eval_eq]
  change PGroup.autEquiv (m*c.val*m⁻¹) (PGroup.autEquiv m p) = _
  rw [map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.inv_apply_self,
      MulAut.mul_apply, eval_eq p c, map_mul, fix_zz]

def eval (v : I → D) : PGroup →* U := MonoidHom.mk'
  (fun p => ofAdd fun j => (ev p (v j)).toAdd)
  (fun p q => toAdd.injective (funext fun j => congrArg toAdd (val_mul p q (v j))))

theorem eval_eqv (v : I → D) (m : XGroup) (p : PGroup) :
    eval (baseAct I d₀ m v) (PGroup.autEquiv m p) = eval v p :=
  toAdd.injective (funext fun j => congrArg toAdd (ev_eqv m p (v j)))

theorem eval_mul (v w : I → D) (p : PGroup) : eval (v*w) p = eval v p * eval w p :=
  toAdd.injective (funext fun j => congrArg toAdd (map_mul (ev p) (v j) (w j)))

theorem eval_zz (v : I → D) (s : F) : eval v (zz s) = 1 := by
  rcases binary s with rfl|rfl
  · rw [zz_zero,map_one]
  · rw [zz_one]
    exact toAdd.injective (funext fun j => congrArg toAdd (ev_z (v j)))

theorem eval_tensor (v : I → D) (k : G₂ I) (p : PGroup) :
    eval (tensor d₀.exp k v) p = ofAdd (act k (eval v p).toAdd) := by
  apply binaryCoords.injective
  rw [tensor_binary]
  exact tensor_natural d₀.exp binary_exp (ev p) k v

theorem eval_dot (v : I → D) (w : Vec I) (p : PGroup) :
    PGroup.autEquiv (d₀.j (dot w v)) p =
      p * zz (∑ j, w j * (eval v p).toAdd j) := by
  have h : ev p (dot w v) = ofAdd (∑ j, w j * (eval v p).toAdd j) :=
    (dot_natural (ev p) w v).trans (dot_binary w (eval v p).toAdd)
  change PGroup.autEquiv (dot w v).val p = _
  rw [eval_eq, show (value p (dot w v)).toAdd = _ from congrArg toAdd h]
  rfl

end Tower.SeedIso
