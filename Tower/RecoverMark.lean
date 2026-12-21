import Tower.Recover

/-!
# Recovering the image of the crossed maps

An automorphism is a marked shear precisely when every displacement lies in
the embedded module. This criterion lets us recover the two components of the
mark directly from the normal form. In particular the argument does not
require an assumed action on the embedded module.
-/

namespace Tower.RecoverMark
open Construction Normalize Cohom Linear SemidirectProduct Subgroup Multiplicative

section General
variable {A B G : Type} [CommGroup A] [CommGroup B] [Group G]
  {ρ : G →* MulAut A} {σ : G →* MulAut B}
  (D : Shear.Data ρ σ)

/-- An automorphism with displacements in the module determines a crossed
map into that module. This is the converse to the definition of θ. -/
theorem mark_iff
    (kill : ∀ q : G → B, (∀ g h, q (g*h) = q g * σ g (q h)) → ∀ b, q (D.i b) = 1)
    (p : Model.L D.i) :
    p ∈ (Model.mark D).range ↔ ∀ x, p.val.2 x * x⁻¹ ∈ D.i.range := by
  constructor
  · rintro ⟨q,rfl⟩ x
    refine ⟨q.val x, ?_⟩
    change D.i (q.val x) = D.i (q.val x) * x * x⁻¹
    rw [mul_inv_cancel_right]
  · intro hx
    have ht (x) : ∃ b, D.i b = p.val.2 x * x⁻¹ := hx x
    choose q hq using ht
    have hc (g h) : q (g*h) = q g * σ g (q h) := by
      apply D.inj
      rw [hq, map_mul, map_mul, mul_inv_rev, D.equiv, hq, hq]
      group
    let f : Model.T σ D.i := ⟨q,hc,kill q hc⟩
    refine ⟨f, Model.L_ext D.inj ?_⟩
    apply MulEquiv.ext
    intro x
    change D.i (q x) * x = p.val.2 x
    rw [hq, inv_mul_cancel_right]

end General

variable {ι M C : Type} [Group M] [CommGroup C] (d : Datum M C) (z : C)
  (hj : Function.Injective d.j)
  (hc : ∀ q : M, q ∈ center M ↔ q = 1 ∨ q = d.j z)
  [Fintype ι] [DecidableEq ι] (hd : 4 ≤ Fintype.card ι)

private theorem mask_iff (c : C) : (∃ r : F, mask r z = c) ↔ c = 1 ∨ c = z := by
  constructor
  · rintro ⟨r,rfl⟩
    by_cases hr : r = 0 <;> simp [mask, hr]
  · rintro (rfl | rfl)
    · exact ⟨0,by simp [mask]⟩
    · exact ⟨1,by simp [mask]⟩

include hc in
private theorem mask_mid (m : M) :
    (∃ r : F, d.j (mask r z) = m) ↔ m ∈ center M := by
  rw [hc]
  constructor
  · rintro ⟨r,rfl⟩
    by_cases hr : r = 0 <;> simp [mask, hr]
  · rintro (rfl | rfl)
    · exact ⟨0,by simp [mask]⟩
    · exact ⟨1,by simp [mask]⟩

private theorem i_move (v : V ι) (x : Total ι d) :
    (Marked.i d z v * x).left.left = (fun j => mask (v.toAdd.1 j) z) * x.left.left ∧
    (Marked.i d z v * x).left.right = d.j (mask v.toAdd.2 z) * x.left.right ∧
    (Marked.i d z v * x).right = x.right := by
  rw [mul_vec, mul_mid, mul_right, Marked.i_right, Marked.i_mid, Marked.i_vec, baseAct_j,
    one_right, one_left, map_one, MulAut.one_apply, MulAut.one_apply, toAdd_one,
    dot_zero, map_one, one_mul, one_mul]
  exact ⟨rfl,rfl,rfl⟩

include hc in
/-- A test for two elements to lie in the same coset of the embedded module.
The tensor comparison is coordinatewise and the middle comparison uses Z(M). -/
theorem displacement (x y : Total ι d) :
    y * x⁻¹ ∈ (Marked.i d z).range ↔
      y.right = x.right ∧
      (∀ j, y.left.left j * (x.left.left j)⁻¹ = 1 ∨ y.left.left j * (x.left.left j)⁻¹ = z) ∧
      y.left.right * x.left.right⁻¹ ∈ center M := by
  constructor
  · rintro ⟨v,hv⟩
    have h := i_move d z v x
    rw [eq_mul_inv_iff_mul_eq.mp hv] at h
    refine ⟨h.2.2, fun j => (mask_iff z _).mp ⟨v.toAdd.1 j,?_⟩,
      (mask_mid d z hc _).mp ⟨v.toAdd.2,?_⟩⟩
    · rw [eq_mul_inv_iff_mul_eq]
      exact (congrFun h.1 j).symm
    · exact eq_mul_inv_iff_mul_eq.mpr h.2.1.symm
  · rintro ⟨hr, hv, hm⟩
    choose w hw using fun j => (mask_iff z _).mpr (hv j)
    obtain ⟨r,hj'⟩ := (mask_mid d z hc _).mpr hm
    let v : V ι := ofAdd (w,r)
    refine ⟨v, eq_mul_inv_iff_mul_eq.mpr ?_⟩
    have ht := i_move d z v x
    apply SemidirectProduct.ext
    · apply SemidirectProduct.ext
      · rw [ht.1]
        exact funext fun j => eq_mul_inv_iff_mul_eq.mp (hw j)
      · rw [ht.2.1]
        exact eq_mul_inv_iff_mul_eq.mp hj'
    · exact ht.2.2.trans hr.symm

include hj hc in
theorem pair_iff (p : Pair d d) :
    (∀ x : Total ι d, p.total ι x * x⁻¹ ∈ (Marked.i d z).range) ↔
      ∀ m, p.η m * m⁻¹ ∈ center M := by
  constructor
  · intro h m
    have hm := (displacement d z hc _ _).mp (h (mid d m))
    exact hm.2.2
  · intro hm x
    apply (displacement d z hc _ _).mpr
    refine ⟨rfl, fun j => ?_, hm x.left.right⟩
    let c := x.left.left j
    change p.f c * c⁻¹ = 1 ∨ p.f c * c⁻¹ = z
    have h := (hc _).mp (hm (d.j c))
    rw [p.square, ← map_inv, ← map_mul] at h
    exact h.imp (fun he => hj (he.trans (map_one d.j).symm)) (fun he => hj he)

include hj hc in
/-- Conjugation by a vector already in i(B) acts trivially modulo i(B). -/
theorem inner_move (v : V ι) (x y : Total ι d) :
    (MulAut.conj (Marked.i d z v) y) * x⁻¹ ∈ (Marked.i d z).range ↔
      y * x⁻¹ ∈ (Marked.i d z).range := by
  have hy : MulAut.conj (Marked.i d z v) y * y⁻¹ ∈ (Marked.i d z).range := by
    refine ⟨v * Natural.onTotal ι d y v⁻¹,?_⟩
    rw [map_mul, Marked.i_equiv d z hj ((hc _).mpr (Or.inr rfl)), map_inv,
      MulAut.conj_apply, mul_assoc, mul_assoc, mul_assoc]
  have he := (Marked.i d z).range.mul_mem_cancel_left (y := y*x⁻¹) hy
  rw [mul_assoc, inv_mul_cancel_left] at he
  exact he

include hc hd in
/-- The row and matrix parameters are detected on the matrix subgroup. -/
theorem linear_identity (u : NormalForm ι d)
    (h : ∀ x, u.realize x * x⁻¹ ∈ (Marked.i d z).range) : u.k = 1 ∧ u.w = 1 := by
  have hp (l : G₂ ι) : (u.realize (mat d l)).right = inr l :=
    ((displacement d z hc _ _).mp (h (mat d l))).1
  have hk : u.k ∈ center (G₂ ι) := by
    apply mem_center_iff.mpr
    intro l
    have he : kappa d (u.realize (mat d l)) = l :=
      congrArg SemidirectProduct.right (hp l)
    rw [u.kappa_image, kappa_apply, mat_right, right_inr] at he
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  rw [Cohom.center_eq_bot hd] at hk
  refine ⟨hk,dual_fixed hd u.w ?_⟩
  intro l
  have hh := hp l
  rw [u.matrix_image, MulAut.conj_apply, mul_right, mul_right, inv_right, u.right_coord,
    mat_right, mul_inv_eq_iff_eq_mul] at hh
  have hl := congrArg SemidirectProduct.left hh
  rw [mul_left, mul_left, left_inr, right_inr, map_one, mul_one, one_mul] at hl
  exact hl.symm

private theorem vector_move (v : ι → C) (k : G₂ ι) :
    MulAut.conj (vec d v) (mat d k) * (mat d k)⁻¹ =
      vec d (v * (tensor d.exp k v)⁻¹) := by
  rw [MulAut.conj_apply, map_mul, map_inv, ← mat_vec, mul_inv_rev, mul_inv_rev, inv_inv]
  simp only [mul_assoc]

include hc hd in
/-- A transvection extracts one coordinate of v as the displacement
in a different coordinate. -/
theorem vector_line (u : NormalForm ι d)
    (h : ∀ x, u.realize x * x⁻¹ ∈ (Marked.i d z).range)
    (hu : u.conjugator = vec d u.v) (j : ι) : u.v j = 1 ∨ u.v j = z := by
  obtain ⟨l,hlj,_⟩ := fourth hd j j j
  let k := tr l j hlj
  have ha := h (mat d k)
  rw [u.matrix_image, hu, vector_move] at ha
  let v := u.v * (tensor d.exp k u.v)⁻¹
  have hb : vec d v * (1 : Total ι d)⁻¹ ∈ (Marked.i d z).range := by
    rw [inv_one,mul_one]
    exact ha
  have hh := ((displacement d z hc _ _).mp hb).2.1 l
  change v l * (1 : C)⁻¹ = 1 ∨ v l * (1 : C)⁻¹ = z at hh
  have hv : v l = u.v j := by
    change u.v l * (tensor d.exp (tr l j hlj) u.v l)⁻¹ = u.v j
    rw [tensor_tr, ite_eq_left rfl, mul_comm (u.v l) (u.v j), mul_inv_rev,
      ← mul_assoc, mul_inv_cancel, one_mul, inv_eq_of_mul_eq_one_right (d.exp (u.v j))]
  rw [inv_one, mul_one, hv] at hh
  exact hh

include hj hc in
private theorem marked_vector (u : NormalForm ι d)
    (hu : u.conjugator = vec d u.v)
    (hv : ∀ j, u.v j = 1 ∨ u.v j = z) :
    (∀ x, u.realize x * x⁻¹ ∈ (Marked.i d z).range) ↔
      ∀ m, u.p.η m * m⁻¹ ∈ center M := by
  have hvec : vec d u.v * (1 : Total ι d)⁻¹ ∈ (Marked.i d z).range := by
    apply (displacement d z hc _ _).mpr
    refine ⟨rfl, fun j => ?_, ?_⟩
    · change u.v j * (1 : C)⁻¹ = 1 ∨ u.v j * (1 : C)⁻¹ = z
      rw [inv_one, mul_one]
      exact hv j
    · simp
  rw [inv_one, mul_one] at hvec
  obtain ⟨v,hv'⟩ := hvec
  rw [← pair_iff (ι := ι) d z hj hc u.p]
  apply forall_congr'
  intro x
  rw [NormalForm.realize, MulAut.mul_apply, hu, ← hv']
  exact inner_move d z hj hc v x _

include hj hc hd in
/-- The complete criterion in normal coordinates. -/
theorem form_iff (u : NormalForm ι d) :
    (∀ x, u.realize x * x⁻¹ ∈ (Marked.i d z).range) ↔
      u.k = 1 ∧ u.w = 1 ∧ (∀ j, u.v j = 1 ∨ u.v j = z) ∧
      ∀ m, u.p.η m * m⁻¹ ∈ center M := by
  have he (hk : u.k = 1) (hw : u.w = 1) : u.conjugator = vec d u.v := by
    rw [NormalForm.conjugator, hk, hw, map_one, map_one, mul_one, mul_one]
  constructor
  · intro h
    obtain ⟨hk,hw⟩ := linear_identity d z hc hd u h
    have hv := vector_line d z hc hd u h (he hk hw)
    exact ⟨hk, hw, hv, (marked_vector d z hj hc u (he hk hw) hv).mp h⟩
  · rintro ⟨hk,hw,hv,hm⟩
    exact (marked_vector d z hj hc u (he hk hw) hv).mpr hm

section Combined
variable [Finite M]

include hd in
/-- Under the stabilizer isomorphism the mark consists of the tensor
line and precisely the central shears of the middle group. -/
theorem equiv_mark (hz : z ≠ 1)
    (hcomm : ∃ a b : M, a*b = d.j z * (b*a)) (n : ℕ)
    (x : Total ι (Recover.system d hj).datum) :
    Recover.equiv d z hj hz hc hd x ∈
      (Model.mark (Marked.data d z n hj hz ((hc _).mpr (Or.inr rfl)))).range ↔
      x.right = 1 ∧ (∀ j, x.left.left j = 1 ∨ x.left.left j = z) ∧
      ∀ m, x.left.right.val.2 m * m⁻¹ ∈ center M := by
  let D := Marked.data (ι := ι) d z n hj hz ((hc _).mpr (Or.inr rfl))
  have hk := Cohom.restriction_zero hd (Natural.actionHyp d) D
    (Marked.kernel_commutator d z hcomm)
  have ht := mark_iff D hk (Recover.equiv d z hj hz hc hd x)
  have hu := form_iff d z hj hc hd (Recover.form d hj x)
  rw [Recover.form_realize] at hu
  refine ht.trans (hu.trans ?_)
  change (x.right.right = 1 ∧ x.right.left = 1 ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨SemidirectProduct.ext h₂ h₁,h₃,h₄⟩
  · rintro ⟨hr,h₃,h₄⟩
    exact ⟨congrArg SemidirectProduct.right hr, congrArg SemidirectProduct.left hr,h₃,h₄⟩

end Combined

/-! ## The direct product inside the recovered group -/

def shears : Subgroup (Model.L d.j) where
  carrier := {p | ∀ m, p.val.2 m * m⁻¹ ∈ center M}
  one_mem' := by
    intro m
    change m*m⁻¹ ∈ center M
    simp
  mul_mem' {p q} hp hq := by
    intro m
    have h := (center M).mul_mem (hp (q.val.2 m)) (hq m)
    rw [mul_assoc, inv_mul_cancel_left] at h
    exact h
  inv_mem' {p} hp := by
    intro m
    have h := (center M).inv_mem (hp (p.val.2.symm m))
    rw [MulEquiv.apply_symm_apply, mul_inv_rev, inv_inv] at h
    exact h

noncomputable section

/-- The scalar tensor and the middle shear give independent coordinates.
Here the copy of the binary space simply indexes the tensor line. -/
def direct (hc : ∀ q : M, q ∈ center M ↔ q = 1 ∨ q = d.j z) :
    W ι × shears d →* Total ι (Recover.system d hj).datum where
  toFun p := ⟨⟨fun l => mask (p.1.toAdd l) z, p.2.val⟩,1⟩
  map_one' := by
    apply SemidirectProduct.ext
    · apply SemidirectProduct.ext
      · funext l
        change mask 0 z = 1
        simp [mask]
      · rfl
    · rfl
  map_mul' p q := by
    let a := (Recover.system d hj).pair p.2.val
    have ha : p.2.val.val.1 z = z := Recover.pair_fixes d z hj hc a
    have hmask (r : F) : p.2.val.val.1 (mask r z) = mask r z := by
      by_cases h : r = 0 <;> simp [mask,h,ha]
    apply SemidirectProduct.ext
    · rw [mul_left]
      change _ = _ * Construction.action (Recover.system d hj).datum 1 _
      rw [map_one, MulAut.one_apply]
      apply SemidirectProduct.ext
      · funext l
        change mask (p.1.toAdd l + q.1.toAdd l) z =
          mask (p.1.toAdd l) z * p.2.val.val.1 (mask (q.1.toAdd l) z)
        rw [hmask, mask_add d.exp]
      · rfl
    · exact (one_mul _).symm

include hc in
theorem direct_injective (hz : z ≠ 1) :
    Function.Injective (direct (ι := ι) d z hj hc) := by
  apply (injective_iff_map_eq_one _).mpr
  intro p he
  apply Prod.ext
  · apply toAdd.injective
    funext l
    have h : mask (p.1.toAdd l) z = 1 := congrArg (fun x => x.left.left l) he
    by_cases hr : p.1.toAdd l = 0
    · exact hr
    · exact (hz (by simpa [mask,hr] using h)).elim
  · exact Subtype.ext (congrArg (fun x => x.left.right) he)

include hc in
theorem direct_iff (x : Total ι (Recover.system d hj).datum) :
    x ∈ (direct d z hj hc).range ↔
      x.right = 1 ∧ (∀ j, x.left.left j = 1 ∨ x.left.left j = z) ∧
      ∀ m, x.left.right.val.2 m * m⁻¹ ∈ center M := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨rfl, fun j => (mask_iff z _).mp ⟨p.1.toAdd j,rfl⟩,p.2.property⟩
  · rintro ⟨hr,hv,hm⟩
    choose u hu using fun j => (mask_iff z _).mpr (hv j)
    exact ⟨(ofAdd u, ⟨x.left.right,hm⟩),
      SemidirectProduct.ext (SemidirectProduct.ext (funext hu) rfl) hr.symm⟩

include hd in
/-- Under the isomorphism of Lemma 7 the image of this embedded direct
product equals the entire subgroup θ(T). -/
theorem direct_image [Finite M] (hz : z ≠ 1)
    (hcomm : ∃ a b : M, a*b = d.j z * (b*a)) (n : ℕ) :
    (direct d z hj hc).range.map (Recover.equiv d z hj hz hc hd).toMonoidHom =
      (Model.mark (Marked.data d z n hj hz ((hc _).mpr (Or.inr rfl)))).range := by
  ext p
  obtain ⟨x,rfl⟩ := (Recover.equiv d z hj hz hc hd).surjective p
  erw [equiv_mark d z hj hc hd hz hcomm n x, ← direct_iff d z hj hc x]
  constructor
  · rintro ⟨y,hy,he⟩
    exact (Recover.equiv d z hj hz hc hd).injective he ▸ hy
  · intro h
    exact ⟨x,h,rfl⟩

end
end Tower.RecoverMark
