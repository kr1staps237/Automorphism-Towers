import Tower.Linear
import Tower.Shears

/-!
# The auxiliary group with a linear action

The coefficient module is written multiplicatively. The tensor space
has coordinates `ι → C`. Its contraction with a binary row is computed in C.
-/
namespace Tower.Construction
open Cohom Linear Multiplicative SemidirectProduct

/-- The compatibility conditions on the middle group and its coefficient module. -/
structure Datum (M C : Type) [Group M] [CommGroup C] where
  exp : ∀ c : C, c*c=1
  ρ : M →* MulAut C
  j : C →* M
  equiv : ∀ m c, j (ρ m c) = m * j c * m⁻¹
  trivial : ∀ c, ρ (j c) = 1

variable {ι M C : Type} [Group M] [CommGroup C]

/-- The middle group acts on the coefficient of every coordinate. -/
def baseAct (ι : Type) (d : Datum M C) : M →* MulAut (ι → C) where
  toFun m := {
    toFun x i := d.ρ m (x i)
    invFun x i := (d.ρ m).symm (x i)
    left_inv x := funext fun _ => (d.ρ m).symm_apply_apply _
    right_inv x := funext fun _ => (d.ρ m).apply_symm_apply _
    map_mul' x y := funext fun _ => map_mul _ _ _ }
  map_one' := by
    apply MulEquiv.ext
    intro x
    funext i
    change d.ρ 1 (x i) = x i
    rw [map_one]; rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    funext i
    change d.ρ (g*h) (x i) = d.ρ g (d.ρ h (x i))
    rw [map_mul]; rfl

variable (d : Datum M C)

@[simp] theorem baseAct_apply (m : M) (x : ι → C) (i : ι) :
    baseAct ι d m x i = d.ρ m (x i) := rfl

@[simp] theorem baseAct_j (ι : Type) (c : C) : baseAct ι d (d.j c) = 1 := by
  apply MulEquiv.ext
  intro x
  funext i
  rw [baseAct_apply, d.trivial]; rfl

abbrev Base (ι : Type) (d : Datum M C) := (ι → C) ⋊[baseAct ι d] M
abbrev W (ι : Type) := Multiplicative (Vec ι)

variable [Fintype ι] [DecidableEq ι]

@[simp] theorem twist_identity : twist (1 : G₂ ι) = 1 := by
  apply Units.ext
  change ((1 : G₂ ι)⁻¹).val.transpose = _
  rw [inv_one, Units.val_one, Matrix.transpose_one]

/-- The contragredient action on binary rows. -/
def dual (ι : Type) [Fintype ι] [DecidableEq ι] : G₂ ι →* MulAut (W ι) where
  toFun k := {
    toFun w := ofAdd (act (twist k) w.toAdd)
    invFun w := ofAdd (act (twist k⁻¹) w.toAdd)
    left_inv w := by
      change ofAdd (act (twist k⁻¹) (act (twist k) w.toAdd)) = w
      rw [← act_mul, ← twist_mul, inv_mul_cancel, twist_identity, act_one]; rfl
    right_inv w := by
      change ofAdd (act (twist k) (act (twist k⁻¹) w.toAdd)) = w
      rw [← act_mul, ← twist_mul, mul_inv_cancel, twist_identity, act_one]; rfl
    map_mul' w v := congrArg ofAdd (act_add (twist k) w.toAdd v.toAdd) }
  map_one' := by
    apply MulEquiv.ext
    intro w
    change ofAdd (act (twist (1 : G₂ ι)) w.toAdd) = w
    rw [twist_identity, act_one]; rfl
  map_mul' k l := by
    apply MulEquiv.ext
    intro w
    change ofAdd (act (twist (k*l)) w.toAdd) = _
    rw [twist_mul, act_mul]; rfl

@[simp] theorem dual_apply (k : G₂ ι) (w : W ι) :
    (dual ι k w).toAdd = act (twist k) w.toAdd := rfl

abbrev Parabolic (ι : Type) [Fintype ι] [DecidableEq ι] := W ι ⋊[dual ι] G₂ ι

omit [DecidableEq ι] in
theorem dot_baseAct (m : M) (w : Vec ι) (v : ι → C) :
    dot w (baseAct ι d m v) = d.ρ m (dot w v) :=
  (dot_natural (d.ρ m).toMonoidHom w v).symm

/-- The row action fixes the middle group M pointwise. On the tensor space
it adds the image under j of the contraction with the row. -/
def rowAct : W ι →* MulAut (Base ι d) where
  toFun w := {
    toFun x := ⟨x.left, d.j (dot w.toAdd x.left) * x.right⟩
    invFun x := ⟨x.left, (d.j (dot w.toAdd x.left))⁻¹ * x.right⟩
    left_inv x := SemidirectProduct.ext rfl (inv_mul_cancel_left _ _)
    right_inv x := SemidirectProduct.ext rfl (mul_inv_cancel_left _ _)
    map_mul' x y := by
      apply SemidirectProduct.ext
      · change x.left * baseAct ι d x.right y.left =
          x.left * baseAct ι d (d.j (dot w.toAdd x.left) * x.right) y.left
        rw [map_mul, baseAct_j, one_mul]
      · change d.j (dot w.toAdd (x.left * baseAct ι d x.right y.left)) *
          (x.right * y.right) = (d.j (dot w.toAdd x.left) * x.right) *
          (d.j (dot w.toAdd y.left) * y.right)
        rw [dot_mul, dot_baseAct, map_mul, d.equiv]
        group }
  map_one' := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext rfl ?_
    change d.j (dot 0 x.left) * x.right = x.right
    rw [dot_zero, map_one, one_mul]
  map_mul' w z := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext rfl ?_
    change d.j (dot (w.toAdd + z.toAdd) x.left) * x.right =
      d.j (dot w.toAdd x.left) * (d.j (dot z.toAdd x.left) * x.right)
    rw [dot_add d.exp, map_mul, mul_assoc]

theorem tensor_baseAct (m : M) (k : G₂ ι) (v : ι → C) :
    tensor d.exp k (baseAct ι d m v) = baseAct ι d m (tensor d.exp k v) :=
  (tensor_natural d.exp d.exp (d.ρ m).toMonoidHom k v).symm

/-- Coordinate changes commute with the middle group and act on the tensor factor. -/
def linearAct : G₂ ι →* MulAut (Base ι d) where
  toFun k := Shear.lift (baseAct ι d) (tensor d.exp k) 1 (fun g v => tensor_baseAct d g k v)
  map_one' := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext ?_ rfl
    change tensor d.exp (1 : G₂ ι) x.left = x.left
    rw [map_one]; rfl
  map_mul' k l := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext ?_ rfl
    change tensor d.exp (k*l) x.left = tensor d.exp k (tensor d.exp l x.left)
    rw [map_mul]; rfl

theorem row_linear (k : G₂ ι) (w : W ι) :
    rowAct d (dual ι k w) = linearAct d k * rowAct d w * (linearAct d k)⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  apply MulEquiv.ext
  intro x
  refine SemidirectProduct.ext rfl ?_
  change d.j (dot (act (twist k) w.toAdd) (tensor d.exp k x.left)) * x.right =
      d.j (dot w.toAdd x.left) * x.right
  rw [dot_invariant d.exp]

/-- The joint action of the rows and the general linear group. -/
def action : Parabolic ι →* MulAut (Base ι d) :=
  SemidirectProduct.lift (rowAct d) (linearAct d) (fun k =>
    MonoidHom.ext (fun w => row_linear d k w))

/-- The iterated semidirect product of equation (1) of the article. -/
abbrev Total (ι : Type) [Fintype ι] [DecidableEq ι] (d : Datum M C) :=
  Base ι d ⋊[action d] Parabolic ι

@[simp] theorem action_left (p : Parabolic ι) (x : Base ι d) :
    (action d p x).left = tensor d.exp p.right x.left := rfl

@[simp] theorem action_right (p : Parabolic ι) (x : Base ι d) :
    (action d p x).right = d.j (dot p.left.toAdd (tensor d.exp p.right x.left)) * x.right := rfl

@[simp] theorem action_inl (w : W ι) (x : Base ι d) :
    action d (inl w) x = ⟨x.left, d.j (dot w.toAdd x.left) * x.right⟩ := by
  apply SemidirectProduct.ext <;> simp

@[simp] theorem action_inr (k : G₂ ι) (x : Base ι d) :
    action d (inr k) x = ⟨tensor d.exp k x.left, x.right⟩ := by
  apply SemidirectProduct.ext <;> simp

/-- The two projections π and κ in the article. -/
def proj : Total ι d →* Parabolic ι := rightHom
def kappa : Total ι d →* G₂ ι := rightHom.comp (proj d)

@[simp] theorem proj_apply (x : Total ι d) : proj d x = x.right := rfl
@[simp] theorem kappa_apply (x : Total ι d) : kappa d x = x.right.right := rfl

def vec : (ι → C) →* Total ι d := inl.comp inl
def mid : M →* Total ι d := inl.comp inr
def row : W ι →* Total ι d := inr.comp inl
def mat : G₂ ι →* Total ι d := inr.comp inr

@[simp] theorem vec_left (x : ι → C) : (vec d x).left = inl x := rfl
@[simp] theorem vec_right (x : ι → C) : (vec d x).right = 1 := rfl
@[simp] theorem mid_left (m : M) : (mid (ι := ι) d m).left = inr m := rfl
@[simp] theorem mid_right (m : M) : (mid (ι := ι) d m).right = 1 := rfl
@[simp] theorem row_left (w : W ι) : (row d w).left = 1 := rfl
@[simp] theorem row_right (w : W ι) : (row d w).right = inl w := rfl
@[simp] theorem mat_left (k : G₂ ι) : (mat d k).left = 1 := rfl
@[simp] theorem mat_right (k : G₂ ι) : (mat d k).right = inr k := rfl

theorem vec_injective : Function.Injective (vec (ι := ι) d) :=
  fun _ _ h => congrArg (fun x => x.left.left) h
theorem mid_injective : Function.Injective (mid (ι := ι) d) :=
  fun _ _ h => congrArg (fun x => x.left.right) h
theorem row_injective : Function.Injective (row (ι := ι) d) :=
  fun _ _ h => congrArg (fun x => x.right.left) h
theorem mat_injective : Function.Injective (mat (ι := ι) d) :=
  fun _ _ h => congrArg (fun x => x.right.right) h

/-- Unique normal coordinates, in the order of the two semidirect products. -/
theorem normal (x : Total ι d) :
    (vec d x.left.left * mid d x.left.right) * (row d x.right.left * mat d x.right.right) = x := by
  change (inl (inl x.left.left) * inl (inr x.left.right)) *
    (inr (inl x.right.left) * inr (inr x.right.right)) = x
  rw [← map_mul, ← map_mul, inl_left_mul_inr_right, inl_left_mul_inr_right, inl_left_mul_inr_right]

/-- The four coordinates of multiplication. -/
theorem mul_vec (x y : Total ι d) : (x*y).left.left =
    x.left.left * baseAct ι d x.left.right (tensor d.exp x.right.right y.left.left) := rfl

theorem mul_mid (x y : Total ι d) : (x*y).left.right =
    x.left.right * (d.j (dot x.right.left.toAdd (tensor d.exp x.right.right y.left.left)) *
      y.left.right) := rfl

theorem mul_row (x y : Total ι d) : (x*y).right.left =
    x.right.left * dual ι x.right.right y.right.left := rfl

theorem mul_mat (x y : Total ι d) : (x*y).right.right = x.right.right * y.right.right := rfl

/-- The twisting commutator [w,v] is j applied to the contraction w(v). -/
theorem row_vec (w : W ι) (v : ι → C) :
    row d w * vec d v * (row d w)⁻¹ = vec d v * mid d (d.j (dot w.toAdd v)) := by
  change inr (inl w) * inl (inl v) * (inr (inl w))⁻¹ =
    inl (inl v) * inl (inr (d.j (dot w.toAdd v)))
  rw [← map_inv, ← inl_aut, ← map_mul, action_inl, right_inl, left_inl, mul_one,
    mk_eq_inl_mul_inr]

theorem mid_vec (m : M) (v : ι → C) :
    mid d m * vec d v * (mid d m)⁻¹ = vec d (baseAct ι d m v) := by
  change inl (inr m) * inl (inl v) * (inl (inr m))⁻¹ = inl (inl (baseAct ι d m v))
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← inl_aut]

theorem commutator (w : W ι) (v : ι → C) :
    row d w * vec d v * (row d w)⁻¹ * (vec d v)⁻¹ = mid d (d.j (dot w.toAdd v)) := by
  have h := mid_vec d (d.j (dot w.toAdd v)) v
  rw [baseAct_j, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at h
  rw [row_vec, ← h, mul_inv_cancel_right]

theorem mat_vec (k : G₂ ι) (v : ι → C) :
    mat d k * vec d v * (mat d k)⁻¹ = vec d (tensor d.exp k v) := by
  change inr (inr k) * inl (inl v) * (inr (inr k))⁻¹ = inl (inl (tensor d.exp k v))
  rw [← map_inv, ← inl_aut, action_inr]; rfl

theorem mat_row (k : G₂ ι) (w : W ι) :
    mat d k * row d w * (mat d k)⁻¹ = row d (dual ι k w) := by
  change inr (inr k) * inr (inl w) * (inr (inr k))⁻¹ = inr (inl (dual ι k w))
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← inl_aut]

theorem action_mid (p : Parabolic ι) (m : M) : action d p (inr m) = inr m := by
  apply SemidirectProduct.ext <;> simp

theorem para_mid (p : Parabolic ι) (m : M) :
    inr p * mid d m * (inr p)⁻¹ = mid d m := by
  change inr p * inl (inr m) * (inr p)⁻¹ = inl (inr m)
  rw [← map_inv, ← inl_aut, action_mid]

instance finiteBase [Finite M] [Finite C] : Finite (Base ι d) :=
  Finite.of_equiv ((ι → C) × M) SemidirectProduct.equivProd.symm

instance finiteParabolic : Finite (Parabolic ι) :=
  Finite.of_equiv (W ι × G₂ ι) SemidirectProduct.equivProd.symm

instance finiteTotal [Finite M] [Finite C] : Finite (Total ι d) :=
  Finite.of_equiv (Base ι d × Parabolic ι) SemidirectProduct.equivProd.symm

theorem total_card : Nat.card (Total ι d) =
    (Nat.card C ^ Nat.card ι * Nat.card M) * (2 ^ Nat.card ι * Nat.card (G₂ ι)) := by
  have hw : Nat.card (W ι) = 2 ^ Nat.card ι := by
    change Nat.card (ι → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod]
  rw [SemidirectProduct.card, SemidirectProduct.card, SemidirectProduct.card, hw, Nat.card_fun]

theorem embed (A : Type) [Group A] [Finite A] (h : Nat.card A ≤ Fintype.card ι) :
    ∃ f : A →* Total ι d, Function.Injective f := by
  obtain ⟨f,hf⟩ := Cohom.universal A h
  exact ⟨(mat d).comp f, (mat_injective d).comp hf⟩

/-! ## Characters and abelian quotients -/

theorem dual_fixed (hd : 4 ≤ Fintype.card ι) (w : W ι)
    (hw : ∀ k, dual ι k w = w) : w = 1 := by
  apply toAdd.injective
  funext j
  obtain ⟨i,hij,_⟩ := fourth hd j j j
  have h := congrFun (congrArg toAdd (hw (tr j i hij.symm))) i
  rw [dual_apply, twist_tr, tr_act, ite_eq_left rfl] at h
  exact add_eq_left.mp h

theorem dual_coinvariant {E : Type} [Group E] (hd : 4 ≤ Fintype.card ι)
    (f : W ι →* E) (hf : ∀ k w, f (dual ι k w) = f w) : ∀ w, f w = 1 := by
  have basis (i : ι) (c : F) : f (ofAdd (Pi.single i c)) = 1 := by
    obtain ⟨j,hji,_⟩ := fourth hd i i i
    let v : Vec ι := Pi.single j c
    have h := hf (tr j i hji) (ofAdd v)
    change f (ofAdd (act (twist (tr j i hji)) v)) = f (ofAdd v) at h
    rw [twist_tr, tr_add, show v j = c from Pi.single_eq_same _ _, ofAdd_add, map_mul] at h
    exact mul_eq_left.mp h
  intro w
  suffices ∀ s : Finset ι, f (ofAdd (∑ i ∈ s, Pi.single i (w.toAdd i))) = 1 by
    have h := this Finset.univ
    rw [← coord_sum w.toAdd] at h
    exact h
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ofAdd_add, map_mul, basis, ih, one_mul]

section Characters
variable {E : Type} [Group E] (hd : 4 ≤ Fintype.card ι) (f : Total ι d →* E)
  (kills : ∀ k, f (mat d k) = 1)

include hd kills in
theorem kills_vec (v : ι → C) : f (vec d v) = 1 := by
  apply tensor_coinvariant d.exp hd (f.comp (vec d)) _ v
  intro k x
  change f (vec d (tensor d.exp k x)) = f (vec d x)
  rw [← mat_vec, map_mul, map_mul, map_inv, kills, inv_one, one_mul, mul_one]

include hd kills in
theorem kills_row (w : W ι) : f (row d w) = 1 := by
  apply dual_coinvariant hd (f.comp (row d)) _ w
  intro k z
  change f (row d (dual ι k z)) = f (row d z)
  rw [← mat_row, map_mul, map_mul, map_inv, kills, inv_one, one_mul, mul_one]

include hd kills in
theorem kills_j (c : C) : f (mid d (d.j c)) = 1 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι from by omega)
  have h := commutator d (ofAdd (Pi.single i 1)) (fun _ => c)
  rw [toAdd_ofAdd, dot_single] at h
  rw [← h, map_mul, map_mul, map_mul, map_inv, map_inv, kills_vec d hd f kills,
    kills_row d hd f kills, inv_one, one_mul, one_mul, one_mul]

include hd kills in
theorem through_mid (x : Total ι d) : f x = f (mid d x.left.right) := by
  conv => lhs; rw [← normal d x]
  rw [map_mul, map_mul, map_mul, kills_vec d hd f kills, kills_row d hd f kills, kills,
    one_mul, one_mul, mul_one]

end Characters

variable {T : Type} [CommGroup T]

/-- The characters of M trivial on j(C), viewed as a subgroup. -/
def annihilator (T : Type) [CommGroup T] : Subgroup (M →* T) where
  carrier := {μ | ∀ c, μ (d.j c) = 1}
  one_mem' := by intro c; rfl
  mul_mem' {μ ν} hμ hν := by
    intro c
    rw [MonoidHom.mul_apply, hμ, hν, one_mul]
  inv_mem' {μ} hμ := by
    intro c
    rw [MonoidHom.inv_apply, hμ, inv_one]

/-- Equation (2), with an arbitrary abelian target. -/
def characters (hd : 4 ≤ Fintype.card ι) (T : Type) [CommGroup T] :
    (Total ι d →* T) ≃* annihilator d T where
  toFun f := ⟨f.comp (mid d), kills_j d hd f (perfect hd (f.comp (mat d)))⟩
  invFun μ := MonoidHom.mk' (fun x => μ.val x.left.right) (by
    intro x y
    change μ.val (x*y).left.right = μ.val x.left.right * μ.val y.left.right
    rw [mul_mid, map_mul, map_mul, μ.property, one_mul])
  left_inv f := MonoidHom.ext fun x => (through_mid d hd f (perfect hd (f.comp (mat d))) x).symm
  right_inv μ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro m
    rfl
  map_mul' f g := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro m
    rfl

/-! ## The centralizer of the linear group -/

/-- Commuting with all coordinate changes forces an element into M. -/
theorem centralizer_mat (hd : 4 ≤ Fintype.card ι) (x : Total ι d)
    (hc : ∀ k, mat d k * x = x * mat d k) : x = mid d x.left.right := by
  have hv : x.left.left = 1 := by
    apply tensor_fixed d.exp hd
    intro k
    have h := congrArg (fun y => y.left.left) (hc k)
    change (mat d k * x).left.left = (x * mat d k).left.left at h
    rw [mul_vec, mul_vec, mat_left, mat_right] at h
    simpa only [one_left, one_right, right_inr, map_one, MulAut.one_apply,
      one_mul, mul_one] using h
  have hw : x.right.left = 1 := by
    apply dual_fixed hd
    intro k
    have h := congrArg (fun y => y.right.left) (hc k)
    change (mat d k * x).right.left = (x * mat d k).right.left at h
    rw [mul_row, mul_row, mat_right] at h
    simpa only [left_inr, right_inr, map_one, one_mul, mul_one] using h
  have hk : x.right.right = 1 := by
    have h : x.right.right ∈ Subgroup.center (G₂ ι) :=
      Subgroup.mem_center_iff.mpr fun k => congrArg (fun y => y.right.right) (hc k)
    rw [Cohom.center_eq_bot hd] at h
    exact h
  have hn := normal d x
  rw [hv, hw, hk, map_one, map_one, map_one, one_mul, one_mul, mul_one] at hn
  exact hn.symm

theorem mid_center_iff (hd : 4 ≤ Fintype.card ι) (m : M) :
    mid (ι := ι) d m ∈ Subgroup.center (Total ι d) ↔
      m ∈ Subgroup.center M ∧ d.ρ m = 1 := by
  rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro hc
    constructor
    · intro n
      apply mid_injective (ι := ι) d
      rw [map_mul, map_mul]
      exact hc _
    · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι from by omega)
      apply MulEquiv.ext
      intro c
      have h := mid_vec d m (ι := ι) (fun _ => c)
      rw [← hc, mul_inv_cancel_right] at h
      exact congrFun (vec_injective d h.symm) i
  · rintro ⟨hm,hr⟩ x
    have base : baseAct ι d m = 1 := by
      apply MulEquiv.ext
      intro v
      funext i
      rw [baseAct_apply, hr]
      rfl
    apply SemidirectProduct.ext
    · rw [mul_left, mul_left, mid_left, mid_right, action_mid, map_one, MulAut.one_apply]
      apply SemidirectProduct.ext
      · simp [base]
      · exact hm _
    · rw [mul_right, mul_right, mid_right, one_mul, mul_one]

theorem center_iff (hd : 4 ≤ Fintype.card ι) (x : Total ι d) :
    x ∈ Subgroup.center (Total ι d) ↔
      x = mid d x.left.right ∧ x.left.right ∈ Subgroup.center M ∧ d.ρ x.left.right = 1 := by
  constructor
  · intro hc
    have h := centralizer_mat d hd x (fun k => Subgroup.mem_center_iff.mp hc _)
    exact ⟨h, (mid_center_iff d hd _).mp (h ▸ hc : mid (ι := ι) d x.left.right ∈ _)⟩
  · rintro ⟨h, hm⟩
    rw [h]
    exact (mid_center_iff d hd _).mpr hm

/-! ## Isomorphisms on the two middle coordinates -/

variable {N D : Type} [Group N] [CommGroup D] (e : Datum N D)

/-- An isomorphism of the two coefficient systems as in equation (3). -/
structure Pair (d : Datum M C) (e : Datum N D) where
  η : M ≃* N
  f : C ≃* D
  square : ∀ c, η (d.j c) = e.j (f c)
  intertwine : ∀ m c, f (d.ρ m c) = e.ρ (η m) (f c)

namespace Pair
variable {d e} (p : Pair d e)

/-- The induced isomorphism on tensor powers is pointwise. -/
def power (ι : Type) : (ι → C) ≃* (ι → D) where
  toFun v i := p.f (v i)
  invFun v i := p.f.symm (v i)
  left_inv _ := funext fun _ => p.f.symm_apply_apply _
  right_inv _ := funext fun _ => p.f.apply_symm_apply _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def base (ι : Type) : Base ι d ≃* Base ι e :=
  SemidirectProduct.congr (p.power ι) p.η fun m =>
    MulEquiv.ext fun v => funext fun i => p.intertwine m (v i)

theorem base_action (u : Parabolic ι) (x : Base ι d) :
    p.base ι (action d u x) = action e u (p.base ι x) := by
  apply SemidirectProduct.ext
  · exact tensor_natural d.exp e.exp p.f.toMonoidHom u.right x.left
  · change p.η (d.j (dot u.left.toAdd (tensor d.exp u.right x.left)) * x.right) =
      e.j (dot u.left.toAdd (tensor e.exp u.right (fun i => p.f (x.left i)))) * p.η x.right
    rw [map_mul, p.square]
    have h := dot_natural p.f.toMonoidHom u.left.toAdd (tensor d.exp u.right x.left)
    rw [tensor_natural d.exp e.exp p.f.toMonoidHom] at h
    exact congrArg (fun y => e.j y * p.η x.right) h

/-- Lift the pair, acting trivially on the row and matrix factors. -/
def total (ι : Type) [Fintype ι] [DecidableEq ι] : Total ι d ≃* Total ι e :=
  SemidirectProduct.congr (p.base ι) (MulEquiv.refl _) fun u =>
    MulEquiv.ext (p.base_action u)

@[simp] theorem total_vec_coord (x : Total ι d) (i : ι) :
    (p.total ι x).left.left i = p.f (x.left.left i) := rfl

@[simp] theorem total_mid_coord (x : Total ι d) :
    (p.total ι x).left.right = p.η x.left.right := rfl

@[simp] theorem total_right (x : Total ι d) : (p.total ι x).right = x.right := rfl

@[simp] theorem total_vec (v : ι → C) :
    p.total ι (vec d v) = vec e (fun i => p.f (v i)) := by
  apply SemidirectProduct.ext
  · exact SemidirectProduct.ext rfl (map_one p.η)
  · rfl

@[simp] theorem total_mid (m : M) :
    p.total ι (mid d m) = mid e (p.η m) := by
  apply SemidirectProduct.ext
  · exact SemidirectProduct.ext (map_one (p.power ι)) rfl
  · rfl

@[simp] theorem total_row (w : W ι) :
    p.total ι (row d w) = row e w :=
  SemidirectProduct.ext (map_one (p.base ι)) rfl

@[simp] theorem total_mat (k : G₂ ι) :
    p.total ι (mat d k) = mat e k :=
  SemidirectProduct.ext (map_one (p.base ι)) rfl

theorem total_injective [Nonempty ι] :
    Function.Injective (fun q : Pair d e => q.total ι) := by
  intro q r h
  have he : q.η = r.η := by
    apply MulEquiv.ext
    intro m
    have eq := DFunLike.congr_fun h (mid d m)
    rw [total_mid, total_mid] at eq
    exact mid_injective e eq
  have hf : q.f = r.f := by
    apply MulEquiv.ext
    intro c
    have eq := DFunLike.congr_fun h (vec d (fun _ => c))
    rw [total_vec, total_vec] at eq
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact congrFun (vec_injective e eq) i
  cases q
  cases r
  simp_all

end Pair

/-- The final step of the normalization calculation. Once the tensor and
middle factors have been preserved and the row and matrix factors fixed
pointwise, the isomorphism comes from a unique pair. -/
theorem normalized (hd : 4 ≤ Fintype.card ι) (α : Total ι d ≃* Total ι e)
    (a : (ι → C) ≃* (ι → D)) (η : M ≃* N)
    (hv : ∀ v, α (vec d v) = vec e (a v))
    (hm : ∀ m, α (mid d m) = mid e (η m))
    (hw : ∀ w, α (row d w) = row e w)
    (hk : ∀ k, α (mat d k) = mat e k) :
    ∃! p : Pair d e, α = p.total ι := by
  have hnat : ∀ k v, a (tensor d.exp k v) = tensor e.exp k (a v) := by
    intro k v
    have h := congrArg α (mat_vec d k v)
    rw [map_mul, map_mul, map_inv, hk, hv, hv, mat_vec] at h
    exact vec_injective e h.symm
  obtain ⟨f,hf,_⟩ := tensor_iso d.exp e.exp hd a hnat
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := hι
  have hj (c) : η (d.j c) = e.j (f c) := by
    have h := congrArg α (commutator d (ofAdd (Pi.single i 1)) (fun _ => c))
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hw, hv, hm, commutator,
      toAdd_ofAdd, dot_single, dot_single, hf] at h
    exact mid_injective e h.symm
  have he (m c) : f (d.ρ m c) = e.ρ (η m) (f c) := by
    have h := congrArg α (mid_vec d m (ι := ι) (fun _ => c))
    rw [map_mul, map_mul, map_inv, hm, hv, hv, mid_vec] at h
    have hi := congrFun (vec_injective e h.symm) i
    rw [hf, baseAct_apply, baseAct_apply, hf] at hi
    exact hi
  let p : Pair d e := ⟨η,f,hj,he⟩
  refine ⟨p, ?_, ?_⟩
  · apply MulEquiv.ext
    intro x
    rw [← normal d x, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      hv, hm, hw, hk, Pair.total_vec, Pair.total_mid, Pair.total_row, Pair.total_mat,
      show a x.left.left = (fun i => p.f (x.left.left i)) from funext (hf x.left.left)]
  · intro q hq
    have hη : q.η = η := by
      apply MulEquiv.ext
      intro m
      have h := hm m
      rw [hq, Pair.total_mid] at h
      exact mid_injective e h
    have hφ : q.f = f := by
      apply MulEquiv.ext
      intro c
      have h := hv (fun _ => c)
      rw [hq, Pair.total_vec] at h
      exact (congrFun (vec_injective e h) i).trans (hf _ _)
    cases q
    simp_all only [p]

end Tower.Construction
