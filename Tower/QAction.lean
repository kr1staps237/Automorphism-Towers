import Tower.NextQ
import Tower.QSystem
import Tower.NextY

/-!
# Transporting the successor mark

The first calculation determines the action on the mark after splitting
off the extra characters. The second locates the inner automorphism
associated to each element of the mark in the same coordinates.
-/

noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct Equipped

/-- The recurring copy of X acts on the old plane via its binary character.
The additional central involution acts trivially. -/
theorem recurring_markD (a : XGroup) (δ : C₂) (s : S) :
    (XGroup.recurringEquiv (a,δ)).val (markD s) = markD (rho (alpha a) s) := by
  have ht : (XGroup.recurringEquiv (a,δ)).val (markD t) = markD (rho (alpha a) t) := by
    rw [markD_t, (XGroup.recurring_action_D a δ).2]
    unfold alpha
    change XGroup.de * (if Core.α a.val then XGroup.z else 1) =
      markD (rho (if Core.α a.val then bit else 1) t)
    cases Core.α a.val <;> decide
  have hf : (XGroup.recurringEquiv (a,δ)).val (markD f) = markD (rho (alpha a) f) := by
    have h : rho (alpha a) f = f := line_fixed (alpha a) bit
    rw [h,markD_f,(XGroup.recurring_action_D a δ).1]
  obtain ⟨u,v⟩ := s
  rcases cases₂ u with rfl|rfl <;> rcases cases₂ v with rfl|rfl
  · change (XGroup.recurringEquiv (a,δ)).val (markD 1) = markD (rho (alpha a) 1)
    rw [map_one,map_one,map_one,map_one]
  · exact hf
  · exact ht
  · have he : (bit,bit) = t * f := by decide
    rw [he,map_mul,map_mul,ht,hf,map_mul,map_mul]

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H) (hy : Good y)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Normalized lifts change only the plane of the mark. -/
theorem q_lift_mark (n : N Y) (r : Coef (Hnext ι)) :
    (qSystem y hy).lift ι n (jQ y ι r) =
      jQ y ι (rho (alpha n.1) r.1, r.2) := by
  rw [System.lift_pair]
  refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl
  · funext j
    change (rho n.2.1.1 (1,r.2 j),y.ρ n.2.1.2 1) = ((1,r.2 j),1)
    rw [line_fixed, map_one]
  · change qEta Y n (markD r.1,1) = (markD (rho (alpha n.1) r.1),1)
    rw [qEta_apply]
    simp only [map_one, mul_one, mul_inv_cancel, recurring_markD]

private theorem dConj_one (s : S) : dConj 1 s = s := by
  apply markD_inj
  rw [markD_dConj, one_mul, inv_one, mul_one]

/-- The remaining conjugation affects only the vector summand. -/
theorem q_conj_mark (v : ι → Coef H) (p : Parabolic ι) (r : Coef (Hnext ι)) :
    MulAut.conj (vec (dQ y) v * inr p) (jQ y ι r) =
      jQ y ι (r.1,tensor binary_exp p.right r.2) := by
  rw [MulAut.conj_apply, ← actionQ_spec]
  apply congrArg (jQ y ι)
  have he : vec (dQ y) v * inr p = (⟨inl v,p⟩ : Qnext y ι) :=
    (mk_eq_inl_mul_inr _ _).symm
  rw [he]
  exact Prod.ext (dConj_one _) rfl

/-- The action on R⁺ agrees with the coefficient action used in the next
iteration. This includes the trivial action of the entire extra factor. -/
theorem q_action (x : Total ι (qSystem y hy).datum) (r : Coef (Hnext ι)) :
    (qSystem y hy).realize ι x (jQ y ι r) =
      jQ y ι ((dQ (nextY y ι)).ρ
        ((distribute y hy ι x).1,(distribute y hy ι x).2.1) r) := by
  rw [System.normalized_form, MulAut.mul_apply, q_lift_mark, q_conj_mark]
  rfl

/-- The old generator de induces the central involution of the recurring
factor. The old z contributes no conjugation. -/
theorem recurring_inner_mark (s : S) :
    (XGroup.recurringEquiv (zpow s.1,1)).val = MulAut.conj (markD s) := by
  have hz : MulAut.conj (zpow s.2) = 1 := by
    apply MulEquiv.ext
    intro x
    rw [MulAut.conj_apply, ← mem_center_iff.mp (zpow_cent _), mul_inv_cancel_right]
    rfl
  change _ = MulAut.conj (dpow s.1 * zpow s.2)
  rw [map_mul,hz,mul_one]
  rcases cases₂ s.1 with h|h
  · rw [h,map_one,map_one,map_one]
    change (XGroup.recurringEquiv 1).val = 1
    rw [map_one]
    rfl
  · rw [h]
    exact XGroup.recurring_z

private theorem qEta_inner_mark (s : S) (m : XGroup × Y) :
    qEta Y (zpow s.1,1,1) m = MulAut.conj (markD s,1) m := by
  rw [qEta_apply]
  change ((XGroup.recurringEquiv (zpow s.1,1)).val m.1 * zpow 1, (1:Y) * m.2 * 1⁻¹) =
    (MulAut.conj (markD s) m.1, (1:Y) * m.2 * 1⁻¹)
  rw [recurring_inner_mark, map_one, mul_one]

omit [Fintype ι] [DecidableEq ι] in
private theorem qAct_mark (s : S) : baseAct ι (dQ y) (markD s,1) = 1 := by
  apply MulEquiv.ext
  intro v
  funext i
  change (rho (alpha (markD s)) (v i).1,y.ρ 1 (v i).2) = v i
  rw [alpha_D,map_one,map_one]
  rfl

theorem q_lift_inner_mark (ι : Type) [Fintype ι] [DecidableEq ι] (s : S) :
    (qSystem y hy).lift ι (zpow s.1,1,1) = MulAut.conj (mid (dQ y) (markD s,1)) := by
  apply MulEquiv.ext
  intro x
  rw [System.lift_pair,MulAut.conj_apply,eq_mul_inv_iff_mul_eq]
  let p := (qSystem y hy).pair (zpow s.1,1,1)
  have hf : p.f = 1 := map_one (dY y).ρ
  apply SemidirectProduct.ext
  · rw [mul_left, mul_left, mid_left, action_mid, mid_right, map_one, MulAut.one_apply]
    apply SemidirectProduct.ext
    · rw [mul_left,mul_left,left_inr,right_inr,map_one,mul_one,qAct_mark,
        MulAut.one_apply,one_mul]
      funext i
      change p.f (x.left.left i) = x.left.left i
      rw [hf]; rfl
    · change qEta Y (zpow s.1,1,1) x.left.right * (markD s,1) =
        (markD s,1) * x.left.right
      rw [qEta_inner_mark,MulAut.conj_apply,inv_mul_cancel_right]
  · rw [mul_right,mul_right,mid_right,one_mul,mul_one,Pair.total_right]

theorem jQ_parts (r : Coef (Hnext ι)) :
    jQ y ι r = vec (dQ y) (putH H ι r.2) * mid (dQ y) (markD r.1,1) := by
  change inl (⟨putH H ι r.2,(markD r.1,1)⟩ : Base ι (dQ y)) =
    inl (inl (putH H ι r.2)) * inl (inr (markD r.1,1))
  rw [← map_mul, ← mk_eq_inl_mul_inr]

/-- The inner map on the successor mark is exactly the next j₁, with
trivial extra coordinate. -/
theorem q_inner_formula (r : Coef (Hnext ι)) :
    (qSystem y hy).realize ι ((distribute y hy ι).symm (zpow r.1.1, jY y ι r.2, 1)) =
      MulAut.conj (jQ y ι r) := by
  rw [System.normalized_form]
  change MulAut.conj (vec (dQ y) (putH H ι r.2) * inr (1 : Parabolic ι)) *
    (qSystem y hy).lift ι (zpow r.1.1,1,1) = _
  rw [map_one, mul_one, q_lift_inner_mark, ← map_mul, ← jQ_parts]

end Tower.Aux
end
