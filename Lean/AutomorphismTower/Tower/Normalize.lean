import Tower.NormalizeGL

/-!
# Normalization of automorphisms of the auxiliary group

We work with an automorphism preserving κ and fixing the linear factor.
For the image of a row, it is enough to project the middle coordinate by
the representation ρ. This projection is multiplicative since ρ kills j(C).
Once the mixed tensor and row coordinates vanish, the actual middle
coordinates become multiplicative and are trivial by coinvariance.
-/
namespace Tower.Normalize
open Construction Cohom Linear SemidirectProduct

variable {ι M C : Type} [Group M] [CommGroup C] [Fintype ι] [DecidableEq ι]
  (d : Datum M C)

section Projections
variable {E : Type} [Group E] (s : E →* Total ι d)

/-- The row coordinate is a homomorphism on the kernel of κ. -/
def rowHom (h : ∀ x, (s x).right.right = 1) : E →* W ι :=
  MonoidHom.mk' (fun x => (s x).right.left) (by
    intro x y
    change (s (x*y)).right.left = (s x).right.left * (s y).right.left
    rw [map_mul, mul_row, h, map_one, MulAut.one_apply])

/-- The action of the middle coordinate is always multiplicative. -/
def reprHom : E →* MulAut C :=
  MonoidHom.mk' (fun x => d.ρ (s x).left.right) (by
    intro x y
    change d.ρ (s (x*y)).left.right = d.ρ (s x).left.right * d.ρ (s y).left.right
    rw [map_mul, mul_mid, map_mul, map_mul, d.trivial, one_mul])

def vecHom (h : ∀ x, (s x).right.right = 1)
    (ht : ∀ x, d.ρ (s x).left.right = 1) : E →* (ι → C) :=
  MonoidHom.mk' (fun x => (s x).left.left) (by
    intro x y
    change (s (x*y)).left.left = (s x).left.left * (s y).left.left
    rw [map_mul, mul_vec, h, map_one, MulAut.one_apply]
    funext i
    rw [Pi.mul_apply, Pi.mul_apply, baseAct_apply, ht, MulAut.one_apply])

def midHom (h : ∀ x, (s x).right.right = 1)
    (ht : ∀ x y, dot (s x).right.left.toAdd (s y).left.left = 1) : E →* M :=
  MonoidHom.mk' (fun x => (s x).left.right) (by
    intro x y
    change (s (x*y)).left.right = (s x).left.right * (s y).left.right
    rw [map_mul, mul_mid, h, map_one, MulAut.one_apply, ht, map_one, one_mul])

/-- An injective map into an isomorphic finite coordinate group
has invertible restriction as soon as all other coordinates vanish. -/
theorem restrictFinite [Finite E] (j : E →* Total ι d) (a : E → E)
    (hi : Function.Injective j) (hs : Function.Injective s)
    (he : ∀ x, s x = j (a x)) : ∃ f : MulAut E, ∀ x, s x = j (f x) := by
  let f : E →* E := MonoidHom.mk' a (by
    intro x y
    apply hi
    rw [← he, map_mul, map_mul, he x, he y])
  have hinj : Function.Injective f := by
    intro x y h
    apply hs
    rw [he, he]
    exact congrArg j h
  exact ⟨MulEquiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩,he⟩

end Projections

/-- Read the three relevant coordinates across a conjugation by a matrix. -/
theorem matrix_coords (k : G₂ ι) (x y : Total ι d)
    (h : mat d k * x * (mat d k)⁻¹ = y) :
    y.left.left = tensor d.exp k x.left.left ∧
    y.left.right = x.left.right ∧
    y.right.left = dual ι k x.right.left := by
  rw [mul_inv_eq_iff_eq_mul] at h
  have hl := congrArg SemidirectProduct.left h
  have hr := congrArg (fun t => t.right.left) h
  rw [mul_left, mul_left, mat_left, mat_right, one_mul, map_one, mul_one, action_inr] at hl
  change (mat d k * x).right.left = (y * mat d k).right.left at hr
  rw [mul_row, mul_row, mat_right, left_inr, right_inr, one_mul, map_one, mul_one] at hr
  have hmid := congrArg SemidirectProduct.right hl.symm
  exact ⟨congrArg SemidirectProduct.left hl.symm, hmid, hr.symm⟩

variable (hd : 4 ≤ Fintype.card ι) (α : MulAut (Total ι d))
  (h : ∀ x, kappa d (α x) = kappa d x)
  (hm : ∀ k, α (mat d k) = mat d k)

include hm in
theorem apply_conjugate (k : G₂ ι) (x y : Total ι d)
    (hxy : mat d k * x * (mat d k)⁻¹ = y) :
    mat d k * α x * (mat d k)⁻¹ = α y := by
  rw [← hxy, map_mul, map_mul, map_inv, hm]

include h hm hd in
/-- On the tensor factor, the row projection vanishes by disjointness
of the natural module and its dual. The remaining middle projection
vanishes by the absence of coinvariants. -/
theorem vector_restriction [Finite C] :
    ∃ a : MulAut (ι → C), ∀ v, α (vec d v) = vec d (a v) := by
  let s := α.toMonoidHom.comp (vec d)
  have hκ (v) : (s v).right.right = 1 := h (vec d v)
  have he (k : G₂ ι) (v : ι → C) :
      mat d k * s v * (mat d k)⁻¹ = s (tensor d.exp k v) :=
    apply_conjugate d α hm k _ _ (mat_vec d k v)
  have hw (v) : (s v).right.left = 1 :=
    tensor_to_row_zero d.exp hd (rowHom d s hκ)
      (fun k u => (matrix_coords d k _ _ (he k u)).2.2) v
  have hz (x y) : dot (s x).right.left.toAdd (s y).left.left = 1 := by
    rw [hw]
    exact dot_zero _
  have hm' (v) : (s v).left.right = 1 :=
    tensor_coinvariant d.exp hd (midHom d s hκ hz)
      (fun k u => (matrix_coords d k _ _ (he k u)).2.1) v
  refine restrictFinite d s (vec d) (fun v => (s v).left.left)
    (vec_injective d) (α.injective.comp (vec_injective d)) ?_
  intro v
  exact SemidirectProduct.ext (SemidirectProduct.ext rfl (hm' v))
      (SemidirectProduct.ext (hw v) (hκ v))

include h hm hd in
/-- The row projection on the image of W intertwines the two row actions.
It is injective once the other two coordinates are shown to be trivial,
so it is the identity over the binary field. -/
theorem row_restriction (w : W ι) : α (row d w) = row d w := by
  let s := α.toMonoidHom.comp (row d)
  have hκ (v) : (s v).right.right = 1 := h (row d v)
  have he (k : G₂ ι) (v : W ι) :
      mat d k * s v * (mat d k)⁻¹ = s (dual ι k v) :=
    apply_conjugate d α hm k _ _ (mat_row d k v)
  have ht (v) : d.ρ (s v).left.right = 1 :=
    dual_coinvariant hd (reprHom d s)
      (fun k u => congrArg d.ρ (matrix_coords d k _ _ (he k u)).2.1) v
  have hv (v) : (s v).left.left = 1 :=
    row_to_tensor_zero d.exp hd (vecHom d s hκ ht)
      (fun k u => (matrix_coords d k _ _ (he k u)).1) v
  have hz (x y) : dot (s x).right.left.toAdd (s y).left.left = 1 := by
    rw [hv, dot_one]
  have hm' (v) : (s v).left.right = 1 :=
    dual_coinvariant hd (midHom d s hκ hz)
      (fun k u => (matrix_coords d k _ _ (he k u)).2.1) v
  let r := rowHom d s hκ
  have hs (v) : s v = row d (r v) :=
    SemidirectProduct.ext (SemidirectProduct.ext (hv v) (hm' v))
      (SemidirectProduct.ext rfl (hκ v))
  have hr : Function.Injective r := by
    intro v u h₀
    apply row_injective d (ι := ι)
    apply α.injective
    change s v = s u
    rw [hs, hs, h₀]
  have hw := row_rigid hd r hr (fun k u => (matrix_coords d k _ _ (he k u)).2.2) w
  exact (hs w).trans (congrArg (row d) hw)

include hm hd in
/-- The middle group is the centralizer of the matrices. -/
theorem middle_restriction [Finite M] :
    ∃ η : MulAut M, ∀ m, α (mid d m) = mid d (η m) := by
  let s := α.toMonoidHom.comp (mid d)
  refine restrictFinite d s (mid d) (fun m => (s m).left.right)
    (mid_injective d) (α.injective.comp (mid_injective d)) ?_
  intro m
  apply centralizer_mat d hd
  intro k
  apply mul_inv_eq_iff_eq_mul.mp
  exact apply_conjugate d α hm k _ _ (para_mid d (inr k) m)

include h hm hd in
/-- Matrix-fixing form of the normalization lemma. -/
theorem fixed_pair [Finite M] [Finite C] :
    ∃! p : Pair d d, α = p.total ι := by
  obtain ⟨a,ha⟩ := vector_restriction d hd α h hm
  obtain ⟨η,hη⟩ := middle_restriction d hd α hm
  exact Construction.normalized d d hd α a η ha hη (row_restriction d hd α h hm) hm

/-! ## Uniqueness of the four parameters -/

/-- The four parameters in the normal form. -/
structure NormalForm (ι : Type) [Fintype ι] [DecidableEq ι] (d : Datum M C) where
  v : ι → C
  w : W ι
  k : G₂ ι
  p : Pair d d

namespace NormalForm
variable {d} (u : NormalForm ι d)

def conjugator : Total ι d := vec d u.v * row d u.w * mat d u.k

def realize : MulAut (Total ι d) := MulAut.conj u.conjugator * u.p.total ι

theorem formula : u.realize = MulAut.conj (vec d u.v) * MulAut.conj (row d u.w) *
    MulAut.conj (mat d u.k) * u.p.total ι := by
  rw [realize, conjugator, map_mul, map_mul]

theorem left_coord : u.conjugator.left.left = u.v := by
  rw [conjugator, mul_vec, mul_vec]
  simp

theorem right_coord : u.conjugator.right = ⟨u.w,u.k⟩ := by
  rw [conjugator, mul_right, mul_right, vec_right, row_right, mat_right, one_mul,
    ← mk_eq_inl_mul_inr]

theorem matrix_image (l : G₂ ι) :
    u.realize (mat d l) = MulAut.conj u.conjugator (mat d l) := by
  rw [realize, MulAut.mul_apply, Pair.total_mat]

theorem kappa_image (x : Total ι d) :
    kappa d (u.realize x) = u.k * kappa d x * u.k⁻¹ := by
  have ha : kappa d u.conjugator = u.k := congrArg SemidirectProduct.right u.right_coord
  have hb : kappa d (u.p.total ι x) = kappa d x := rfl
  rw [realize, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, ha, hb]

include hd in
/-- Two conjugations that agree on the matrices have conjugators differing
by a middle coordinate on the right. -/
theorem same_coords (x y : Total ι d)
    (hc : ∀ k, MulAut.conj x (mat d k) = MulAut.conj y (mat d k)) :
    x.left.left = y.left.left ∧ x.right = y.right := by
  have h (k) : mat d k * (x⁻¹*y) = x⁻¹*y * mat d k := by
    have he : MulAut.conj (x⁻¹*y) (mat d k) = mat d k := by
      rw [map_mul, map_inv, MulAut.mul_apply, ← hc, MulAut.inv_apply, MulEquiv.symm_apply_apply]
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  have hh := centralizer_mat d hd (x⁻¹*y) h
  rw [inv_mul_eq_iff_eq_mul] at hh
  generalize (x⁻¹*y).left.right = m at hh
  rw [hh, mul_vec, mul_right, mid_left, mid_right, left_inr, map_one, map_one, mul_one, mul_one]
  exact ⟨rfl,rfl⟩

include hd in
theorem injective : Function.Injective (realize (ι := ι) (d := d)) := by
  intro a b he
  have h (k : G₂ ι) : MulAut.conj a.conjugator (mat d k) =
      MulAut.conj b.conjugator (mat d k) := by
    rw [← matrix_image, ← matrix_image, he]
  have ⟨hv,hr⟩ := same_coords hd a.conjugator b.conjugator h
  rw [left_coord, left_coord] at hv
  rw [right_coord, right_coord] at hr
  have hw : a.w = b.w := congrArg SemidirectProduct.left hr
  have hk : a.k = b.k := congrArg SemidirectProduct.right hr
  have hp : a.p = b.p := by
    haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    apply Pair.total_injective (ι := ι)
    rw [formula, formula, hv, hw, hk] at he
    exact mul_left_cancel he
  cases a
  cases b
  simp_all only

end NormalForm

/-! ## Combining the two normalization steps -/

private theorem conj_map {X Y : Type} [Group X] [Group Y] (f : X →* Y) (x u : X) :
    f (MulAut.conj x u) = MulAut.conj (f x) (f u) := by
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, MulAut.conj_apply]

private theorem untwist {X Y : Type} [Group X] [Group Y] (f : X →* Y)
    (a : MulAut Y) (k : X) (u : Y)
    (ha : ∀ l, (a * MulAut.conj ((f k)⁻¹)) (f l) = MulAut.conj u (f l)) (l : X) :
    a (f l) = MulAut.conj (u * f k) (f l) := by
  have h₀ := ha (MulAut.conj k l)
  rw [conj_map, MulAut.mul_apply, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_apply] at h₀
  rw [map_mul, MulAut.mul_apply, h₀]

include hd in
private theorem assemble [Finite M] [Finite C] (k : G₂ ι)
    (hk : ∀ x, kappa d (α x) = k * kappa d x * k⁻¹)
    (v : ι → C) (w : W ι)
    (ha : ∀ l, (α * MulAut.conj ((mat d k)⁻¹)) (mat d l) =
      (vec d v * row d w) * mat d l * (vec d v * row d w)⁻¹) :
    ∃ p : Pair d d, α = MulAut.conj (vec d v * row d w * mat d k) * p.total ι := by
  let z := vec d v * row d w * mat d k
  have hz : kappa d z = k := by
    rw [show z = vec d v * row d w * mat d k from rfl, map_mul, map_mul]
    change (1 : G₂ ι) * 1 * k = k
    rw [one_mul, one_mul]
  let γ := (MulAut.conj z)⁻¹ * α
  have hγ (x) : kappa d (γ x) = kappa d x := by
    change kappa d (((MulAut.conj z)⁻¹ * α) x) = _
    rw [MulAut.mul_apply, ← map_inv, conj_map, map_inv, hz, map_inv, hk]
    exact MulEquiv.symm_apply_apply (MulAut.conj k) _
  have hγm (l) : γ (mat d l) = mat d l := by
    have hu : α (mat d l) = MulAut.conj z (mat d l) :=
      untwist (mat d) α k (vec d v * row d w) ha l
    change ((MulAut.conj z)⁻¹ * α) (mat d l) = _
    rw [MulAut.mul_apply, hu, MulAut.inv_apply, MulEquiv.symm_apply_apply]
  obtain ⟨p,hp,_⟩ := fixed_pair d hd γ hγ hγm
  exact ⟨p, inv_mul_eq_iff_eq_mul.mp hp⟩

include hd in
/-- The normalization lemma. The matrix factor may initially move by an
arbitrary inner change of coordinates on the quotient. The four parameters
are unique as a tuple. See `NormalForm.formula` for the expanded product. -/
theorem normalization [Finite M] [Finite C]
    (hk : ∃ k : G₂ ι, ∀ x, kappa d (α x) = k * kappa d x * k⁻¹) :
    ∃! u : NormalForm ι d, α = u.realize := by
  obtain ⟨k,hk⟩ := hk
  let β := α * MulAut.conj ((mat d k)⁻¹)
  have hβ (x) : kappa d (β x) = kappa d x := by
    change kappa d ((α * MulAut.conj ((mat d k)⁻¹)) x) = _
    rw [MulAut.mul_apply, hk, conj_map, map_inv, map_inv]
    exact MulEquiv.apply_symm_apply (MulAut.conj k) _
  obtain ⟨v,w,ha⟩ := align d hd β hβ
  obtain ⟨p,hp⟩ := assemble d hd α k hk v w ha
  refine ⟨⟨v,w,k,p⟩,hp,?_⟩
  intro u hu
  exact NormalForm.injective hd (hu.symm.trans hp)

include hd in
theorem normalization_iff [Finite M] [Finite C] :
    (∃! u : NormalForm ι d, α = u.realize) ↔
    (∃ k : G₂ ι, ∀ x, kappa d (α x) = k * kappa d x * k⁻¹) := by
  constructor
  · rintro ⟨u,hu,_⟩
    rw [hu]
    exact ⟨u.k, u.kappa_image⟩
  · exact normalization d hd α

end Tower.Normalize
