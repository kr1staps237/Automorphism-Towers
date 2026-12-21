import Tower.Next
import Tower.CoordinateChange

/-!
# The successor marked pair

The coefficient group is the product of the plane S and the copy of the
natural module supported on the fixed vector f. The middle group acts by
conjugation on D, and the matrix group acts on the natural module.
-/

noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct

private theorem markD_conj_mem (x : XGroup) (s : S) :
    ∃ r, markD r = x * markD s * x⁻¹ := by
  change x * markD s * x⁻¹ ∈ markD.range
  rw [markD_range]
  apply (inferInstance : XGroup.D.Normal).conj_mem
  rw [← markD_range]
  exact ⟨s,rfl⟩

/-- Conjugation on the marked plane, written in the two coordinates t,f. -/
def dConj (x : XGroup) : MulAut S where
  toFun s := (markD_conj_mem x s).choose
  invFun s := (markD_conj_mem x⁻¹ s).choose
  left_inv s := by
    apply markD_inj
    rw [(markD_conj_mem _ _).choose_spec, (markD_conj_mem _ _).choose_spec]
    group
  right_inv s := by
    apply markD_inj
    rw [(markD_conj_mem _ _).choose_spec, (markD_conj_mem _ _).choose_spec]
    group
  map_mul' s t := by
    apply markD_inj
    rw [(markD_conj_mem x (s*t)).choose_spec, map_mul markD, map_mul markD, (markD_conj_mem x s).choose_spec,
      (markD_conj_mem x t).choose_spec]
    group

theorem markD_dConj (x : XGroup) (s : S) :
    markD (dConj x s) = x * markD s * x⁻¹ := (markD_conj_mem x s).choose_spec

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem jQ_inj (ι : Type) [Fintype ι] [DecidableEq ι] :
    Function.Injective (jQ y ι) := by
  intro r s h
  exact Prod.ext (markD_inj (congrArg (fun g => g.left.right.1) h))
    (putH_inj H ι (congrArg (fun g => g.left.left) h))

omit [Fintype ι] [DecidableEq ι] in
private theorem baseAct_mark (s : S) : baseAct ι (dQ y) (markD s, 1) = 1 := by
  apply MulEquiv.ext
  intro v
  funext j
  change (rho (alpha (markD s)) (v j).1, y.ρ 1 (v j).2) = v j
  rw [alpha_D,map_one,map_one]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem baseAct_line (m : XGroup × Y) (v : Hnext ι) :
    baseAct ι (dQ y) m (putH H ι v) = putH H ι v := by
  funext j
  change ((1,v j * mask (alpha m.1).toAdd (1 : C₂)), y.ρ m.2 1) = ((1,v j),1)
  simp [mask]

private theorem tensor_line (k : G₂ ι) (v : Hnext ι) :
    tensor (dQ y).exp k (putH H ι v) = putH H ι (tensor binary_exp k v) :=
  (tensor_natural binary_exp (dQ y).exp (lineCoeffs H) k v).symm

omit [DecidableEq ι] in
private theorem dot_line (w : Vec ι) (v : Hnext ι) :
    (dQ y).j (dot w (putH H ι v)) = 1 := by
  have he : dot w (putH H ι v) = lineCoeffs H (dot w v) :=
    (dot_natural (lineCoeffs H) w v).symm
  rw [he]
  exact Prod.ext (map_one zpow) (map_one y.j)

/-- The two actions on the successor mark. -/
def actionQ (g : Qnext y ι) : MulAut (Coef (Hnext ι)) :=
  MulEquiv.prodCongr (dConj g.left.right.1) (tensor binary_exp (kappa (dQ y) g))

theorem actionQ_spec (g : Qnext y ι) (r : Coef (Hnext ι)) :
    jQ y ι (actionQ y g r) = g * jQ y ι r * g⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  apply SemidirectProduct.ext
  · rw [mul_left, mul_left]
    change (⟨putH H ι (tensor binary_exp g.right.right r.2),
        (markD (dConj g.left.right.1 r.1),1)⟩ : Base ι (dQ y)) *
          Construction.action (dQ y) 1 g.left =
      g.left * Construction.action (dQ y) g.right ⟨putH H ι r.2,(markD r.1,1)⟩
    rw [map_one, MulAut.one_apply]
    apply SemidirectProduct.ext
    · rw [mul_left, mul_left, action_left]
      dsimp only
      rw [baseAct_mark, MulAut.one_apply, tensor_line y, baseAct_line y, mul_comm]
    · rw [mul_right, mul_right, action_right]
      dsimp only
      rw [tensor_line y, dot_line y, one_mul]
      refine Prod.ext ?_ ?_
      · change markD (dConj g.left.right.1 r.1) * g.left.right.1 = g.left.right.1 * markD r.1
        rw [markD_dConj, inv_mul_cancel_right]
      · exact (one_mul _).trans (mul_one _).symm
  · exact (one_mul g.right).trans (mul_one g.right).symm

/-- The datum for (Q⁺,R⁺), with the mark represented by jQ. -/
def nextQ (ι : Type) [Fintype ι] [DecidableEq ι] :
    Datum (Qnext y ι) (Coef (Hnext ι)) where
  exp r := Prod.ext (expS r.1) (funext fun j => binary_exp _)
  ρ := MonoidHom.mk' (actionQ y) (by
    intro g h
    apply MulEquiv.ext
    intro r
    apply jQ_inj y ι
    change jQ y ι _ = jQ y ι (actionQ y g (actionQ y h r))
    rw [actionQ_spec, actionQ_spec, actionQ_spec]
    group)
  j := jQ y ι
  equiv := actionQ_spec y
  trivial r := by
    apply MulEquiv.ext
    intro s
    apply jQ_inj y ι
    change jQ y ι (actionQ y (jQ y ι r) s) = jQ y ι s
    rw [actionQ_spec, ← map_mul, mul_comm r s, map_mul, mul_inv_cancel_right]

@[simp] theorem nextQ_j (r : Coef (Hnext ι)) : (nextQ y ι).j r = jQ y ι r := rfl
theorem nextQ_ρ (g : Qnext y ι) (r : Coef (Hnext ι)) :
    (nextQ y ι).ρ g r =
      (dConj g.left.right.1 r.1, tensor binary_exp (kappa (dQ y) g) r.2) := rfl

theorem nextQ_inj (ι : Type) [Fintype ι] [DecidableEq ι] :
    Function.Injective (nextQ y ι).j := jQ_inj y ι

theorem nextQ_nez (ι : Type) : ((f,1) : Coef (Hnext ι)) ≠ 1 := by
  intro h
  exact bit_ne (congrArg (fun s => s.1.2) h)

theorem jQ_f (ι : Type) [Fintype ι] [DecidableEq ι] :
    jQ y ι (f,1) = mid (dQ y) (ι := ι) (XGroup.z,1) := by
  exact SemidirectProduct.ext (SemidirectProduct.ext (map_one (putH H ι)) (Prod.ext markD_f rfl)) rfl

private theorem next_mid_center (hy : Good y) (m : XGroup × Y) :
    m ∈ center (XGroup × Y) ↔ m = 1 ∨ m = (XGroup.z,1) := by
  constructor
  · intro hm
    have hx : m.1 ∈ center XGroup :=
      mem_center_iff.mpr fun x => congrArg Prod.fst (mem_center_iff.mp hm (x,1))
    have hh : m.2 ∈ center Y :=
      mem_center_iff.mpr fun a => congrArg Prod.snd (mem_center_iff.mp hm (1,a))
    rw [hy.cent,mem_bot] at hh
    exact ((XGroup.mem_center m.1).mp hx).imp (fun h => Prod.ext h hh) (fun h => Prod.ext h hh)
  · rintro (rfl|rfl)
    · exact (center _).one_mem
    · apply mem_center_iff.mpr
      intro g
      have hz : XGroup.z ∈ center XGroup := (XGroup.mem_center _).mpr (Or.inr rfl)
      exact Prod.ext (mem_center_iff.mp hz g.1) ((mul_one _).trans (one_mul _).symm)

theorem nextQ_center (hy : Good y) (hd : 4 ≤ Fintype.card ι) (q : Qnext y ι) :
    q ∈ center (Qnext y ι) ↔ q = 1 ∨ q = (nextQ y ι).j (f,1) := by
  rw [nextQ_j, jQ_f]
  constructor
  · intro h
    obtain ⟨he,hm,_⟩ := (Construction.center_iff (dQ y) hd q).mp h
    rcases (next_mid_center y hy _).mp hm with h1|hz
    · exact Or.inl (by rw [he,h1,map_one])
    · exact Or.inr (by rw [he,hz])
  · rintro (rfl|rfl)
    · exact (center _).one_mem
    · apply (mid_center_iff _ hd _).mpr
      refine ⟨(next_mid_center y hy _).mpr (Or.inr rfl), ?_⟩
      have h : (dQ y).j (t,1) = (XGroup.z,1) := Prod.ext rfl (map_one y.j)
      rw [← h, (dQ y).trivial]

theorem nextQ_comm (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ a b : Qnext y ι, a*b = (nextQ y ι).j (f,1) * (b*a) := by
  obtain ⟨p,q,h⟩ := XGroup.involution.2.2
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc] at h
  refine ⟨mid (dQ y) (p,1), mid (dQ y) (q,1), ?_⟩
  rw [nextQ_j, jQ_f, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg (mid (dQ y)) (Prod.ext h (by simp))

/-- The input for the variable group at the successor. -/
def nextQ_input (hy : Good y) (n : ℕ) (hd : 4 ≤ Fintype.card ι) (hn : 4 ≤ n)
    {κ : Type} [Fintype κ] [DecidableEq κ] (hk : 4 ≤ Fintype.card κ) :
    Variable.Input n (onTotal κ (nextQ y ι)) :=
  Marked.input (nextQ y ι) (f,1) n (nextQ_inj y ι) (nextQ_nez ι)
    (nextQ_center y hy hd) (nextQ_comm y ι) hk hn

/-! ## Intrinsic recovery of the natural module

The image of the natural module under an automorphism preserving the mark
could a priori project to the two-dimensional plane. We rule out its
first coordinate by coinvariance on the module and triviality on the
plane quotient, then its second coordinate by triviality on the fixed
line of the plane. This is the two-commutator argument of the article.
-/

theorem dConj_fixed (x : XGroup) (s : S) (hs : s.1 = 1) :
    dConj x s = s := by
  have hm : markD s = zpow s.2 := by
    change dpow s.1 * zpow s.2 = _
    rw [hs,map_one,one_mul]
  apply markD_inj
  rw [markD_dConj, hm, mem_center_iff.mp (zpow_cent s.2) x, mul_inv_cancel_right]

theorem dConj_first (x : XGroup) (s : S) : (dConj x s).1 = s.1 := by
  by_cases h : s.1 = 1
  · rw [dConj_fixed x s h]
  by_cases h' : (dConj x s).1 = 1
  · exact congrArg Prod.fst ((dConj x).injective (dConj_fixed x _ h'))
  exact ((cases₂ _).resolve_left h').trans ((cases₂ _).resolve_left h).symm

/-- The vector summand of the successor mark. -/
def jQline (ι : Type) [Fintype ι] [DecidableEq ι] : Hnext ι →* Qnext y ι :=
  (jQ y ι).comp (MonoidHom.inr _ _)

theorem jQline_eq (v : Hnext ι) : jQline y ι v = jQ y ι (1,v) := rfl

theorem jQline_vec (v : Hnext ι) :
    jQline y ι v = vec (dQ y) (putH H ι v) := by
  refine SemidirectProduct.ext (SemidirectProduct.ext rfl ?_) rfl
  exact Prod.ext (map_one markD) rfl

theorem jQline_conj (g : Qnext y ι) (v : Hnext ι) :
    jQline y ι (tensor binary_exp (kappa (dQ y) g) v) = g * jQline y ι v * g⁻¹ := by
  rw [jQline_eq,jQline_eq, ← actionQ_spec]
  apply congrArg (jQ y ι)
  exact Prod.ext (map_one (dConj g.left.right.1)).symm rfl

theorem jQline_inj (ι : Type) [Fintype ι] [DecidableEq ι] :
    Function.Injective (jQline y ι) := by
  intro a b h
  rw [jQline_vec,jQline_vec] at h
  exact putH_inj H ι (vec_injective _ h)

theorem jQline_image (hd : 4 ≤ Fintype.card ι) (a : MulAut (Qnext y ι))
    (ha : ∀ x, a x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) (v : Hnext ι) :
    a (jQline y ι v) ∈ (jQline y ι).range := by
  obtain ⟨τ,hτ⟩ := Normalize.restrict_image (dQ y) a (jQ y ι) (jQ_inj y ι) ha
  let u : Hnext ι →* S :=
    (MonoidHom.fst S _).comp (τ.toMonoidHom.comp (MonoidHom.inr _ _))
  have key (k : G₂ ι) (w : Hnext ι) :
      u (tensor binary_exp k w) = dConj (a (mat (dQ y) k)).left.right.1 (u w) := by
    have hh := congrArg a (jQline_conj y (mat (dQ y) k) w)
    rw [jQline_eq, jQline_eq, hτ, map_mul, map_mul, map_inv, hτ, ← actionQ_spec] at hh
    exact congrArg Prod.fst (jQ_inj y ι hh)
  have hfst (w : Hnext ι) : (u w).1 = 1 := by
    apply tensor_coinvariant binary_exp hd ((MonoidHom.fst C₂ C₂).comp u) _ w
    intro k b
    change (u (tensor binary_exp k b)).1 = (u b).1
    rw [key,dConj_first]
  have hu : u v = 1 := by
    apply tensor_coinvariant binary_exp hd u _ v
    intro k b
    rw [key,dConj_fixed _ _ (hfst b)]
  refine ⟨(τ (1,v)).2, ?_⟩
  rw [jQline_eq,jQline_eq,hτ]
  exact congrArg (jQ y ι) (Prod.ext hu.symm rfl)

theorem jQline_preserved (hd : 4 ≤ Fintype.card ι) (a : MulAut (Qnext y ι))
    (ha : ∀ x, a x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) (x : Qnext y ι) :
    a x ∈ (jQline y ι).range ↔ x ∈ (jQline y ι).range := by
  constructor
  · rintro ⟨v,hv⟩
    have hsymm (g) : a.symm g ∈ (jQ y ι).range ↔ g ∈ (jQ y ι).range := by
      rw [← ha (a.symm g), a.apply_symm_apply]
    have h := jQline_image y hd a.symm hsymm v
    rw [hv,a.symm_apply_apply] at h
    exact h
  · rintro ⟨v,rfl⟩
    exact jQline_image y hd a ha v

/-- An automorphism stabilizing the successor mark induces an inner
coordinate change on the general linear quotient. -/
theorem nextQ_hk (hd : 4 ≤ Fintype.card ι) (a : MulAut (Qnext y ι))
    (ha : ∀ x, a x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) :
    ∃ k : G₂ ι, ∀ x, kappa (dQ y) (a x) = k * kappa (dQ y) x * k⁻¹ := by
  let J := (jQline y ι).comp binaryCoords.toMonoidHom
  have hJ : Function.Injective J := (jQline_inj y ι).comp binaryCoords.injective
  have herr : J.range = (jQline y ι).range := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨binaryCoords v,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨binaryCoords.symm w,rfl⟩
  apply Normalize.kappa_of_vec (dQ y) a J hJ
  · intro x v
    change jQline y ι (binaryCoords (ofAdd (act _ v))) =
      x * jQline y ι (binaryCoords (ofAdd v)) * x⁻¹
    rw [← jQline_conj, ← tensor_binary]
    rfl
  · rw [herr]
    exact jQline_preserved y hd a ha

end Tower.Aux
end
