import Tower.Marked
import Tower.Stabilizer
import Tower.Normalize
import Tower.Equipped
import Tower.CoordinateChange

/-!
# Recovering the stabilizer of the embedded module

Let j embed the coefficient group C in M. The subgroup L(j) keeps track
of a stabilizing automorphism of M together with its restriction to C. We
show that the stabilizer of i(B) in the automorphism group of the total
group is itself another total group with middle group L(j). Both induced
automorphisms are recorded explicitly.
-/

noncomputable section
namespace Tower.Recover

open Construction Cohom Linear Subgroup SemidirectProduct Equipped Normalize Model

variable {M C ι : Type} [Group M] [CommGroup C] (d : Datum M C)

/-- The element j(c) acts trivially on the marked subgroup. -/
def inner : C →* L d.j where
  toFun c := ⟨(1, MulAut.conj (d.j c)), by
    intro a
    change d.j c * d.j a * (d.j c)⁻¹ = d.j a
    rw [← map_mul, mul_comm, map_mul, mul_inv_cancel_right]⟩
  map_one' := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change MulAut.conj (d.j 1) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    apply Subtype.ext
    refine Prod.ext (one_mul _).symm ?_
    change MulAut.conj (d.j (x*y)) = MulAut.conj (d.j x) * MulAut.conj (d.j y)
    rw [map_mul, map_mul]

/-- Since j is injective, preserving its square forces equivariance. -/
theorem intertwines (hj : Function.Injective d.j) (p : L d.j) (m : M) (c : C) :
    p.val.1 (d.ρ m c) = d.ρ (p.val.2 m) (p.val.1 c) := by
  apply hj
  rw [← p.property, d.equiv, map_mul, map_mul, map_inv, p.property, d.equiv]

/-- The normalized automorphisms and their action on C. -/
def system (hj : Function.Injective d.j) : System d (L d.j) where
  η := (MonoidHom.snd _ _).comp (L d.j).subtype
  f := (MonoidHom.fst _ _).comp (L d.j).subtype
  square p := p.property
  intertwine := intertwines d hj
  faithful _ hη hf := Subtype.ext (Prod.ext hf hη)
  j := inner d
  inner _ := rfl
  trivial _ := rfl

@[simp] theorem system_η (hj : Function.Injective d.j) (p : L d.j) :
    (system d hj).η p = p.val.2 := rfl
@[simp] theorem system_f (hj : Function.Injective d.j) (p : L d.j) :
    (system d hj).f p = p.val.1 := rfl
@[simp] theorem system_j (hj : Function.Injective d.j) (c : C) :
    ((system d hj).datum.j c).val = (1, MulAut.conj (d.j c)) := rfl

/-- A normalized pair yields a unique element of the middle group. -/
def ofPair (p : Pair d d) : L d.j := ⟨(p.f, p.η), p.square⟩

@[simp] theorem pair_ofPair (hj : Function.Injective d.j) (p : Pair d d) :
    (system d hj).pair (ofPair d p) = p := rfl

variable (z : C) (hj : Function.Injective d.j) (hz : z ≠ 1)
  (hc : ∀ q, q ∈ center M ↔ q = 1 ∨ q = d.j z)

include hc in
/-- Every automorphism fixes the generator of the two-element center. -/
theorem fixes_center (η : MulAut M) : η (d.j z) = d.j z := by
  have h : d.j z ∈ center M := (hc _).mpr (Or.inr rfl)
  have h' : η (d.j z) ∈ center M := by
    apply mem_center_iff.mpr
    intro x
    obtain ⟨y,rfl⟩ := η.surjective x
    rw [← map_mul, ← map_mul, mem_center_iff.mp h y]
  rcases (hc _).mp h' with hh | hh
  · have h1 : d.j z = 1 := η.injective (hh.trans (map_one η).symm)
    exact hh.trans h1.symm
  · exact hh

include hj hc in
theorem pair_fixes (p : Pair d d) : p.f z = z :=
  hj ((p.square z).symm.trans (fixes_center d z hc p.η))

include hj hc in
private theorem pair_mask (p : Pair d d) (s : F) : p.f (mask s z) = mask s z := by
  by_cases h : s = 0
  · simp [mask,h]
  · simp [mask,h,pair_fixes d z hj hc p]

variable [Fintype ι] [DecidableEq ι]

include hj hc in
/-- The normalized lifts fix i(B) pointwise. -/
theorem pair_i (p : Pair d d) (v : V ι) :
    p.total ι (Marked.i d z v) = Marked.i d z v := by
  refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl
  · funext l
    exact pair_mask d z hj hc p (v.toAdd.1 l)
  · rw [Pair.total_mid_coord, Marked.i_mid, p.square, pair_mask d z hj hc]

/-- The four coordinates of the normal form read directly from the proposed
total group. -/
def form (x : Total ι (system d hj).datum) : NormalForm ι d :=
  ⟨x.left.left, x.right.left, x.right.right, (system d hj).pair x.left.right⟩

def fromForm (u : NormalForm ι d) : Total ι (system d hj).datum :=
  ⟨⟨u.v, ofPair d u.p⟩, ⟨u.w, u.k⟩⟩

@[simp] theorem form_fromForm (u : NormalForm ι d) :
    form d hj (fromForm d hj u) = u := rfl

@[simp] theorem fromForm_form (x : Total ι (system d hj).datum) :
    fromForm d hj (form d hj x) = x := rfl

include hj hc in
/-- The action on i(B) is the parabolic action on B. -/
theorem form_i (x : Total ι (system d hj).datum) (v : V ι) :
    (form d hj x).realize (Marked.i d z v) =
      Marked.i d z (Natural.natural ι x.right v) := by
  let u := form d hj x
  have hu : u.conjugator.right = x.right := u.right_coord
  have ha : Natural.onTotal ι d u.conjugator = Natural.natural ι x.right :=
    congrArg (Natural.natural ι) hu
  change u.realize (Marked.i d z v) = _
  rw [NormalForm.realize, MulAut.mul_apply, pair_i d z hj hc, MulAut.conj_apply,
    ← Marked.i_equiv d z hj ((hc _).mpr (Or.inr rfl)), ha]

/-- The normal form uses the same realization as the homomorphism attached
to the system. The normalized pair commutes with the parabolic factor. -/
theorem form_realize (x : Total ι (system d hj).datum) :
    (form d hj x).realize = (system d hj).realize ι x := by
  have he : (form d hj x).conjugator = vec d x.left.left * inr x.right := by
    change vec d x.left.left * inr (inl x.right.left) * inr (inr x.right.right) = _
    rw [mul_assoc, ← map_mul, inl_left_mul_inr_right]
  rw [NormalForm.realize, he, System.normalized_form]
  rfl

/-- The realization with its restriction to the embedded module recorded. -/
def toL (hc : ∀ q, q ∈ center M ↔ q = 1 ∨ q = d.j z) :
    Total ι (system d hj).datum →* L (Marked.i (ι := ι) d z) where
  toFun x := ⟨(Natural.natural ι x.right, (system d hj).realize ι x), by
    intro v
    change (system d hj).realize ι x (Marked.i d z v) =
      Marked.i d z (Natural.natural ι x.right v)
    rw [← form_realize, form_i d z hj hc]⟩
  map_one' := Subtype.ext (Prod.ext (map_one (Natural.natural ι))
    (map_one ((system d hj).realize ι)))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul (Natural.natural ι) x.right y.right)
    (map_mul ((system d hj).realize ι) x y))

include hc in
theorem toL_injective (hd : 4 ≤ Fintype.card ι) :
    Function.Injective (toL (ι := ι) d z hj hc) := by
  intro x y h
  exact (system d hj).realize_injective hd (congrArg (fun p => p.val.2) h)

variable [Finite M]

include hj hz hc in
/-- Every stabilizing automorphism induces a change of coordinates on the
matrix quotient. Normalization now gives all four coordinates. -/
theorem toL_surjective (hd : 4 ≤ Fintype.card ι) :
    Function.Surjective (toL (ι := ι) d z hj hc) := by
  intro p
  letI : Finite C := Finite.of_injective _ hj
  have hi := Marked.i_injective (ι := ι) d z hj hz
  have hconj := Marked.i_equiv (ι := ι) d z hj ((hc _).mpr (Or.inr rfl))
  have hk := kappa_of_module_auto d p.val.2 (Marked.i d z) hi hconj (L_mem p)
  obtain ⟨u,hu,_⟩ := normalization d hd p.val.2 hk
  refine ⟨fromForm d hj u, L_ext hi ?_⟩
  change (system d hj).realize ι (fromForm d hj u) = p.val.2
  rw [← form_realize, form_fromForm, hu]

/-- The group isomorphism of Lemma 7. -/
def equiv (hz : z ≠ 1) (hc : ∀ q, q ∈ center M ↔ q = 1 ∨ q = d.j z)
    (hd : 4 ≤ Fintype.card ι) :
    Total ι (system d hj).datum ≃* L (Marked.i (ι := ι) d z) :=
  MulEquiv.ofBijective (toL d z hj hc)
    ⟨toL_injective d z hj hc hd, toL_surjective d z hj hz hc hd⟩

@[simp] theorem equiv_apply (hd : 4 ≤ Fintype.card ι)
    (x : Total ι (system d hj).datum) :
    (equiv d z hj hz hc hd x).val.2 = (system d hj).realize ι x := rfl

@[simp] theorem equiv_restriction (hd : 4 ≤ Fintype.card ι)
    (x : Total ι (system d hj).datum) :
    (equiv d z hj hz hc hd x).val.1 = Natural.natural ι x.right := rfl

end Tower.Recover
end
