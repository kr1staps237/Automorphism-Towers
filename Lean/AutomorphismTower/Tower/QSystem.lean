import Tower.Next
import Tower.Equipped

/-!
# The normalized automorphism group for Q⁺

An element of N is written (a,(ε,u),(δ,μ)). The pair (a,δ) records
the stabilizer automorphism on X. On Y the action is conjugation by u
together with the central character μ. The independent parameter ε
acts by transvection on the coefficient plane.
-/
noncomputable section
namespace Tower.Aux

open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct Equipped

abbrev Extra (Y : Type) [Group Y] := C₂ × (Y →* C₂)
abbrev N (Y : Type) [Group Y] := XGroup × (C₂ × Y) × Extra Y

variable {Y H : Type} [Group Y] [CommGroup H]

theorem recurring_zpow (a : XGroup) (δ c : C₂) :
    (XGroup.recurringEquiv (a,δ)).val (zpow c) = zpow c := by
  rcases cases₂ c with rfl|rfl
  · rw [map_one,map_one]
  · exact (XGroup.recurring_action_D a δ).1

private theorem q_character_inner (μ : Y →* C₂) (u v : Y) :
    μ (u * v * u⁻¹) = μ v := by
  rw [map_mul,map_mul,map_inv,mul_comm (μ u),mul_inv_cancel_right]

/-- Action of a normalized parameter on the middle group X × Y. -/
def qMap (n : N Y) : XGroup × Y →* XGroup × Y where
  toFun x := ((XGroup.recurringEquiv (n.1,n.2.2.1)).val x.1 * zpow (n.2.2.2 x.2),
    n.2.1.2 * x.2 * n.2.1.2⁻¹)
  map_one' := by
    refine Prod.ext ?_ (show n.2.1.2 * 1 * n.2.1.2⁻¹ = 1 by simp)
    change (XGroup.recurringEquiv _).val 1 * zpow (n.2.2.2 1) = 1
    simp
  map_mul' x y := by
    refine Prod.ext ?_ (map_mul (MulAut.conj n.2.1.2) x.2 y.2)
    change (XGroup.recurringEquiv (n.1,n.2.2.1)).val (x.1 * y.1) *
      zpow (n.2.2.2 (x.2 * y.2)) = (_ * _) * (_ * _)
    rw [map_mul,map_mul,map_mul,mul_assoc,← mul_assoc _ (zpow (n.2.2.2 x.2)),
      mem_center_iff.mp (zpow_cent (n.2.2.2 x.2)),mul_assoc,mul_assoc]

theorem qMap_one (x : XGroup × Y) : qMap 1 x = x := by
  apply Prod.ext
  · change (XGroup.recurringEquiv 1).val x.1 * zpow 1 = x.1
    rw [map_one,map_one,mul_one]
    rfl
  · change 1 * x.2 * (1:Y)⁻¹ = x.2
    simp

theorem qMap_mul (m n : N Y) (x : XGroup × Y) :
    qMap (m*n) x = qMap m (qMap n x) := by
  apply Prod.ext
  · change (XGroup.recurringEquiv ((m.1,m.2.2.1) * (n.1,n.2.2.1))).val x.1 *
        zpow (m.2.2.2 x.2 * n.2.2.2 x.2) =
      (XGroup.recurringEquiv (m.1,m.2.2.1)).val
        ((XGroup.recurringEquiv (n.1,n.2.2.1)).val x.1 * zpow (n.2.2.2 x.2)) *
      zpow (m.2.2.2 (n.2.1.2 * x.2 * n.2.1.2⁻¹))
    rw [map_mul, Subgroup.coe_mul, MulAut.mul_apply, map_mul, map_mul,
      recurring_zpow, q_character_inner, mul_assoc,
      mem_center_iff.mp (zpow_cent (n.2.2.2 x.2))]
  · exact DFunLike.congr_fun (map_mul MulAut.conj m.2.1.2 n.2.1.2) x.2

def qEta (Y : Type) [Group Y] : N Y →* MulAut (XGroup × Y) where
  toFun n := {
    toFun := qMap n
    invFun := qMap n⁻¹
    left_inv x := by rw [← qMap_mul,inv_mul_cancel,qMap_one]
    right_inv x := by rw [← qMap_mul,mul_inv_cancel,qMap_one]
    map_mul' := map_mul (qMap n) }
  map_one' := MulEquiv.ext qMap_one
  map_mul' a b := MulEquiv.ext (qMap_mul a b)

variable (y : Datum Y H)

def qF : N Y →* MulAut (Coef H) :=
  (dY y).ρ.comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))

def qJ : Coef H →* N Y :=
  MonoidHom.mk' (fun c => (1,(1,y.j c.2),1)) (fun _ _ =>
    Prod.ext (one_mul _).symm (Prod.ext (Prod.ext (one_mul _).symm (map_mul _ _ _))
      (one_mul _).symm))

theorem qEta_apply (n : N Y) (x : XGroup × Y) :
    qEta Y n x = ((XGroup.recurringEquiv (n.1,n.2.2.1)).val x.1 *
      zpow (n.2.2.2 x.2), n.2.1.2 * x.2 * n.2.1.2⁻¹) := rfl

theorem qF_apply (n : N Y) (c : Coef H) :
    qF y n c = (rho n.2.1.1 c.1, y.ρ n.2.1.2 c.2) := rfl

theorem qJ_apply (c : Coef H) :
    qJ y c = (1,(1,y.j c.2),1) := rfl

variable (hy : Good y)

include hy in
theorem q_character_kills (μ : Y →* C₂) (h : H) : μ (y.j h) = 1 := by
  have he : μ.comp y.j = 1 := by
    apply hy.coinv
    intro u v
    change μ (y.j (y.ρ u v)) = μ (y.j v)
    rw [y.equiv, q_character_inner]
  exact DFunLike.congr_fun he h

include hy in
theorem q_square (n : N Y) (c : Coef H) :
    qEta Y n ((dQ y).j c) = (dQ y).j (qF y n c) := by
  apply Prod.ext
  · change (XGroup.recurringEquiv (n.1,n.2.2.1)).val (zpow c.1.1) *
        zpow (n.2.2.2 (y.j c.2)) = zpow c.1.1
    rw [recurring_zpow, q_character_kills y hy, map_one, mul_one]
  · exact (y.equiv _ _).symm

theorem q_alpha (n : N Y) (x : XGroup × Y) :
    alpha (qEta Y n x).1 = alpha x.1 := by
  rw [qEta_apply, map_mul, alpha_zpow, mul_one]
  change (if Core.α _ then bit else 1 : C₂) =
    (if Core.α x.1.val then bit else 1 : C₂)
  rw [XGroup.preserve_α]

theorem q_intertwine (n : N Y) (x : XGroup × Y) (c : Coef H) :
    qF y n ((dQ y).ρ x c) = (dQ y).ρ (qEta Y n x) (qF y n c) := by
  apply Prod.ext
  · change rho n.2.1.1 (rho (alpha x.1) c.1) =
      rho (alpha (qEta Y n x).1) (rho n.2.1.1 c.1)
    rw [q_alpha, ← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul, mul_comm]
  · change y.ρ n.2.1.2 (y.ρ x.2 c.2) =
      y.ρ (n.2.1.2 * x.2 * n.2.1.2⁻¹) (y.ρ n.2.1.2 c.2)
    rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

include hy in
theorem q_faithful (n : N Y) (hη : qEta Y n = 1) (hf : qF y n = 1) : n = 1 := by
  have he (x : XGroup × Y) : qEta Y n x = x := DFunLike.congr_fun hη x
  have hr : (n.1,n.2.2.1) = (1,1) := by
    apply XGroup.recurringEquiv.injective
    change XGroup.recurringEquiv _ = XGroup.recurringEquiv 1
    rw [map_one]
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    have hh := congrArg Prod.fst (he (x,1))
    change (XGroup.recurringEquiv (n.1,n.2.2.1)).val x * zpow (n.2.2.2 1) = x at hh
    rw [map_one, map_one, mul_one] at hh
    exact hh
  have hμ : n.2.2.2 = 1 := by
    apply MonoidHom.ext
    intro u
    have hh := congrArg Prod.fst (he (1,u))
    change (XGroup.recurringEquiv (n.1,n.2.2.1)).val 1 * zpow (n.2.2.2 u) = 1 at hh
    rw [map_one, one_mul] at hh
    exact zpow_inj (hh.trans (map_one zpow).symm)
  have hu : n.2.1.2 = 1 := by
    apply mem_bot.mp
    rw [← hy.cent, mem_center_iff]
    intro v
    have hh := congrArg Prod.snd (he (1,v))
    change n.2.1.2 * v * n.2.1.2⁻¹ = v at hh
    exact (mul_inv_eq_iff_eq_mul.mp hh).symm
  have hε : n.2.1.1 = 1 := by
    have ht := congrArg Prod.fst (DFunLike.congr_fun hf (t,1))
    change rho n.2.1.1 t = t at ht
    rcases cases₂ n.2.1.1 with h|h
    · exact h
    · rw [h] at ht
      exact False.elim ((show rho bit t ≠ t by decide) ht)
  exact Prod.ext (Prod.mk.inj hr).1
    (Prod.ext (Prod.ext hε hu) (Prod.ext (Prod.mk.inj hr).2 hμ))

theorem q_inner (c : Coef H) : qEta Y (qJ y c) = MulAut.conj ((dQ y).j c) := by
  apply MulEquiv.ext
  intro x
  apply Prod.ext
  · change (XGroup.recurringEquiv 1).val x.1 * zpow 1 =
      zpow c.1.1 * x.1 * (zpow c.1.1)⁻¹
    rw [map_one,map_one,mul_one,← mem_center_iff.mp (zpow_cent _),mul_inv_cancel_right]
    rfl
  · rfl

def qSystem (y : Datum Y H) (hy : Good y) : Equipped.System (dQ y) (N Y) where
  η := qEta Y
  f := qF y
  square := q_square y hy
  intertwine := q_intertwine y
  faithful := q_faithful y hy
  j := qJ y
  inner := q_inner y
  trivial c := (dY y).trivial c

@[simp] theorem qSystem_eta (n : N Y) (x : XGroup × Y) :
    (qSystem y hy).η n x = ((XGroup.recurringEquiv (n.1,n.2.2.1)).val x.1 *
      zpow (n.2.2.2 x.2), n.2.1.2 * x.2 * n.2.1.2⁻¹) := rfl

@[simp] theorem qSystem_f (n : N Y) (c : Coef H) :
    (qSystem y hy).f n c = (rho n.2.1.1 c.1, y.ρ n.2.1.2 c.2) := rfl

@[simp] theorem qSystem_j (c : Coef H) :
    (qSystem y hy).j c = (1,(1,y.j c.2),1) := rfl

/-- Separate the X and Extra factors. Neither acts on the coefficient
space or receives a component of the contraction, so the remaining
factor is exactly the auxiliary group Y⁺. -/
def distribute (ι : Type) [Fintype ι] [DecidableEq ι] :
    Total ι (qSystem y hy).datum ≃* XGroup × Ynext y ι × Extra Y where
  toFun x := (x.left.right.1, ⟨⟨x.left.left,x.left.right.2.1⟩,x.right⟩, x.left.right.2.2)
  invFun q := ⟨⟨q.2.1.left.left,(q.1,q.2.1.left.right,q.2.2)⟩, q.2.1.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x w := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change x.left.right.1 * (1 * w.left.right.1) = x.left.right.1 * w.left.right.1
      rw [one_mul]
    · rfl
    · change x.left.right.2.2 * (1 * w.left.right.2.2) = x.left.right.2.2 * w.left.right.2.2
      rw [one_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem distribute_apply (x : Total ι (qSystem y hy).datum) :
    distribute y hy ι x =
    (x.left.right.1, ⟨⟨x.left.left,x.left.right.2.1⟩,x.right⟩, x.left.right.2.2) := rfl

theorem distribute_symm_apply (q : XGroup × Ynext y ι × Extra Y) :
    (distribute y hy ι).symm q =
      ⟨⟨q.2.1.left.left,(q.1,q.2.1.left.right,q.2.2)⟩, q.2.1.right⟩ := rfl

@[simp] theorem distribute_vec (v : ι → Coef H) :
    distribute y hy ι (vec (qSystem y hy).datum v) = (1,vec (dY y) v,1) := rfl

@[simp] theorem distribute_mid (ι : Type) [Fintype ι] [DecidableEq ι] (n : N Y) :
    distribute y hy ι (mid (qSystem y hy).datum n) = (n.1,mid (dY y) n.2.1,n.2.2) := rfl

@[simp] theorem distribute_row (w : W ι) :
    distribute y hy ι (row (qSystem y hy).datum w) = (1,row (dY y) w,1) := rfl

@[simp] theorem distribute_mat (k : G₂ ι) :
    distribute y hy ι (mat (qSystem y hy).datum k) = (1,mat (dY y) k,1) := rfl

@[simp] theorem distribute_symm_vec (v : ι → Coef H) :
    (distribute y hy ι).symm (1,vec (dY y) v,1) = vec (qSystem y hy).datum v := rfl

@[simp] theorem distribute_symm_mid (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : XGroup) (u : C₂ × Y) (e : Extra Y) :
    (distribute y hy ι).symm (a,mid (dY y) u,e) = mid (qSystem y hy).datum (a,u,e) := rfl

@[simp] theorem distribute_symm_outer (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : XGroup) (e : Extra Y) :
    (distribute y hy ι).symm (a,1,e) = mid (qSystem y hy).datum (a,1,e) := rfl

@[simp] theorem distribute_symm_row (w : W ι) :
    (distribute y hy ι).symm (1,row (dY y) w,1) = row (qSystem y hy).datum w := rfl

@[simp] theorem distribute_symm_mat (k : G₂ ι) :
    (distribute y hy ι).symm (1,mat (dY y) k,1) = mat (qSystem y hy).datum k := rfl

end Tower.Aux
end
