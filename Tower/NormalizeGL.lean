import Tower.Construction

/-!
# Aligning the general linear group

This is the first half of the normalization lemma. To control the projection
to M / j(C), we use three successive commutator expressions of a transvection.
First its projected image lifts to the subgroup D, then to the embedded
j(C), then to the identity. The linear cohomology calculation determines
the two conjugating coordinates.
-/

namespace Tower.Normalize

open Tower.Cohom Tower.Linear Tower.Construction SemidirectProduct Multiplicative

variable {ι M C : Type} [Group M] [CommGroup C] (d : Datum M C)
variable [Fintype ι] [DecidableEq ι]

theorem image_normal : d.j.range.Normal where
  conj_mem := by
    rintro _ ⟨c,rfl⟩ m
    exact ⟨d.ρ m c, d.equiv _ _⟩

attribute [local instance] image_normal

private theorem kill_image (c : C) :
    QuotientGroup.mk' d.j.range (d.j c) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨c,rfl⟩

/-- The middle coordinate becomes a homomorphism after killing j(C). -/
def projection : Total ι d →* M ⧸ d.j.range :=
  MonoidHom.mk' (fun x => QuotientGroup.mk' d.j.range x.left.right) (by
    intro x y
    simp only [mul_mid, map_mul, kill_image, one_mul])

theorem projection_eq (x : Total ι d) :
    projection d x = 1 ↔ x.left.right ∈ d.j.range :=
  QuotientGroup.eq_one_iff _

theorem projection_mat (k : G₂ ι) : projection d (mat d k) = 1 := by
  apply (projection_eq d _).mpr
  simp

/-- The two projections determine the subgroup called D₀ in the article. -/
def Deep (x : Total ι d) : Prop := kappa d x = 1 ∧ projection d x = 1

private def br {A : Type} [Group A] (x y : A) : A := x⁻¹ * y * x * y⁻¹

private theorem br_mul {A : Type} [Group A] (x y : A) : x * (br x y * y) = y*x := by
  unfold br
  group

private theorem br_map {A B : Type} [Group A] [Group B] (f : A →* B) (x y : A) :
    f (br x y) = br (f x) (f y) := by
  simp only [br, map_mul, map_inv]

private theorem tr_br {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    br (tr j k hjk) (tr i j hij) = tr i k hik := by
  apply mul_right_cancel (b := tr i j hij)
  apply mul_left_cancel (a := tr j k hjk)
  rw [br_mul, tr_relation hij hjk hik]

private theorem deep_of_br (k : G₂ ι) (y : Total ι d) (hy : kappa d y = 1) :
    Deep d (br (mat d k) y) := by
  unfold Deep
  rw [br_map, br_map, hy, projection_mat]
  simp [br]

private theorem deep_br {x y : Total ι d} (hx : Deep d x) (hy : Deep d y) :
    Deep d (br x y) := by
  unfold Deep
  rw [br_map, br_map, hx.1, hy.2]
  simp [br]

private theorem deep_trivial {x : Total ι d} (hx : Deep d x) :
    baseAct ι d x.left.right = 1 := by
  obtain ⟨c,hc⟩ := (projection_eq d x).mp hx.2
  rw [← hc, baseAct_j]

/-- The homomorphism from D₀ onto the two linear summands. -/
def coords (x : Total ι d) : (ι → C) × W ι := (x.left.left,x.right.left)

private theorem coords_mul {x : Total ι d} (hx : Deep d x) (y : Total ι d) :
    coords d (x*y) = coords d x * coords d y := by
  have hk : x.right.right = 1 := hx.1
  apply Prod.ext
  · change (x*y).left.left = x.left.left * y.left.left
    rw [mul_vec, deep_trivial d hx, hk, map_one, MulAut.one_apply, MulAut.one_apply]
  · change (x*y).right.left = x.right.left * y.right.left
    rw [mul_row, hk, map_one, MulAut.one_apply]

private theorem second_br {x y : Total ι d} (hx : Deep d x) (hy : Deep d y) :
    ∃ c, br x y = mid d (d.j c) := by
  let z := br x y
  have hz : Deep d z := deep_br d hx hy
  have hc : coords d z = 1 := by
    have a := congrArg (coords d) (br_mul x y)
    rw [coords_mul d hx, coords_mul d hz, coords_mul d hy, mul_comm (coords d y)] at a
    exact mul_eq_right.mp (mul_left_cancel a)
  obtain ⟨c,he⟩ := (projection_eq d z).mp hz.2
  refine ⟨c, ?_⟩
  have hv : z.left.left = 1 := congrArg Prod.fst hc
  have hw : z.right.left = 1 := congrArg Prod.snd hc
  have hk : z.right.right = 1 := hz.1
  have a := normal d z
  rw [hv, hw, hk, ← he, map_one, map_one, map_one, one_mul, one_mul, mul_one] at a
  exact a.symm

private theorem image_central (c : C) (x : Total ι d) (hx : Deep d x) :
    mid d (d.j c) * x = x * mid d (d.j c) := by
  obtain ⟨t,ht⟩ := (projection_eq d x).mp hx.2
  apply SemidirectProduct.ext
  · apply SemidirectProduct.ext
    · rw [mul_vec, mul_vec]
      simp [baseAct_j]
    · rw [mul_mid, mul_mid]
      simp only [mid_left, mid_right, left_inr, right_inr, one_left, one_right, toAdd_one,
        map_one, MulAut.one_apply, dot_zero, dot_one, one_mul, ← ht]
      rw [← map_mul, ← map_mul, mul_comm]
  · simp

private theorem third_br {x : Total ι d} (hx : Deep d x) (c : C) :
    br x (mid d (d.j c)) = 1 := by
  apply mul_right_cancel (b := mid d (d.j c))
  apply mul_left_cancel (a := x)
  rw [br_mul, one_mul, image_central d c x hx]

variable (hd : 4 ≤ Fintype.card ι)
variable (α : MulAut (Total ι d)) (h : ∀ x, kappa d (α x) = kappa d x)

include hd h in
/-- The projection of a moved matrix vanishes modulo j(C). The first lift
uses surjectivity and the preservation of κ. Each commutator step lowers
the subgroup in which we need to find the next lift. -/
theorem projection_trivial (k : G₂ ι) : (α (mat d k)).left.right ∈ d.j.range := by
  let f := (projection d).comp α.toMonoidHom
  let g := f.comp (mat d)
  have lift₀ (l : G₂ ι) : ∃ y : Total ι d, kappa d y = 1 ∧ f y = g l := by
    obtain ⟨y,hy⟩ := α.surjective (α (mat d l) * (mat d l)⁻¹)
    refine ⟨y, ?_, ?_⟩
    · rw [← h y, hy, map_mul, map_inv, h, mul_inv_cancel]
    · change projection d (α y) = projection d (α (mat d l))
      rw [hy, map_mul, map_inv, projection_mat, inv_one, mul_one]
  have lift₁ {i k : ι} (hik : i ≠ k) :
      ∃ y : Total ι d, Deep d y ∧ f y = g (tr i k hik) := by
    obtain ⟨j,hji,hjk,_⟩ := fourth hd i k k
    obtain ⟨x,hx,hfx⟩ := lift₀ (tr i j hji.symm)
    refine ⟨_, deep_of_br d (tr j k hjk) x hx, ?_⟩
    rw [br_map, hfx, ← tr_br hji.symm hjk hik, br_map]
    rfl
  have lift₂ {i k : ι} (hik : i ≠ k) :
      ∃ c : C, f (mid d (d.j c)) = g (tr i k hik) := by
    obtain ⟨j,hji,hjk,_⟩ := fourth hd i k k
    obtain ⟨x,hx,hfx⟩ := lift₁ hjk
    obtain ⟨y,hy,hfy⟩ := lift₁ hji.symm
    obtain ⟨c,hc⟩ := second_br d hx hy
    refine ⟨c, ?_⟩
    rw [← hc, br_map, hfx, hfy, ← tr_br hji.symm hjk hik, br_map]
  apply (projection_eq d _).mp
  change g k = 1
  apply induction_tr (fun l => g l = 1)
  · exact map_one g
  · intro i l hil
    obtain ⟨j,hji,hjl,_⟩ := fourth hd i l l
    obtain ⟨x,hx,hfx⟩ := lift₁ hjl
    obtain ⟨c,hfc⟩ := lift₂ hji.symm
    rw [← tr_br hji.symm hjl hil, br_map, ← hfx, ← hfc, ← br_map, third_br d hx, map_one]
  · intro r s hr hs
    rw [map_mul, hr, hs, one_mul]

include hd h in
/-- The image of the tensor and row subgroup stays in the same subgroup. -/
theorem preserves_deep (x : Total ι d) (hx : Deep d x) : Deep d (α x) := by
  refine ⟨(h x).trans hx.1, ?_⟩
  let f := (projection d).comp α.toMonoidHom
  have kills (k : G₂ ι) : f (mat d k) = 1 :=
    (projection_eq d _).mpr (projection_trivial d hd α h k)
  obtain ⟨c,hc⟩ := (projection_eq d x).mp hx.2
  change f x = 1
  rw [through_mid d hd f kills, ← hc]
  exact kills_j d hd f kills c

private theorem coords_twist {x : Total ι d} (hx : x.left.right ∈ d.j.range)
    (y : Total ι d) :
    coords d (x*y) = coords d x *
      (tensor d.exp (kappa d x) y.left.left, dual ι (kappa d x) y.right.left) := by
  obtain ⟨c,hc⟩ := hx
  apply Prod.ext
  · change (x*y).left.left = x.left.left * tensor d.exp x.right.right y.left.left
    rw [mul_vec, ← hc, baseAct_j, MulAut.one_apply]
  · rfl

include hd h in
private theorem displacement :
    ∃ p : (ι → C) × W ι, ∀ k : G₂ ι,
      coords d (α (mat d k)) = (tensor d.exp k p.1, dual ι k p.2) * p⁻¹ := by
  let q (k : G₂ ι) := coords d (α (mat d k))
  have crossed (g k : G₂ ι) :
      q (g*k) = q g * (tensor d.exp g (q k).1, onRow g (q k).2) := by
    unfold q
    rw [map_mul, map_mul, coords_twist d (projection_trivial d hd α h g), h]
    rfl
  exact (block_principal d.exp hd q crossed).exists

include hd in
private theorem abelian_image (f : G₂ ι →* M) (hf : ∀ k, f k ∈ d.j.range) :
    ∀ k, f k = 1 := by
  apply induction_tr
  · exact map_one f
  · intro i k hik
    obtain ⟨j,hji,hjk,_⟩ := fourth hd i k k
    obtain ⟨c,hc⟩ := hf (tr j k hjk)
    obtain ⟨e,he⟩ := hf (tr i j hji.symm)
    rw [← tr_br hji.symm hjk hik, br_map, ← hc, ← he, ← br_map]
    have hb : br c e = 1 := by
      unfold br
      rw [mul_comm _ e, mul_assoc e, inv_mul_cancel, mul_one, mul_inv_cancel]
    rw [hb, map_one]
  · intro g k hg hk
    rw [map_mul, hg, hk, one_mul]

include hd in
/-- A homomorphic lift of the matrix factor whose displacement is confined
to the embedded image of j is the original matrix factor. -/
private theorem rigid_lift (β : G₂ ι →* Total ι d)
    (hk : ∀ k, kappa d (β k) = k) (hp : ∀ k, projection d (β k) = 1)
    (hc : ∀ k, coords d (β k) = 1) (k : G₂ ι) : β k = mat d k := by
  have hv (g : G₂ ι) : (β g).left.left = 1 := congrArg Prod.fst (hc g)
  have hw (g : G₂ ι) : (β g).right.left = 1 := congrArg Prod.snd (hc g)
  let f : G₂ ι →* M := MonoidHom.mk' (fun g => (β g).left.right) (by
    intro g l
    simp only [map_mul, mul_mid, hw, toAdd_one, dot_zero, map_one, one_mul])
  have hm : (β k).left.right = 1 :=
    abelian_image d hd f (fun g => (projection_eq d _).mp (hp g)) k
  have hk' : (β k).right.right = k := hk k
  have a := normal d (β k)
  rw [hv, hw, hm, hk', map_one, map_one, map_one, mul_one, one_mul, one_mul] at a
  exact a.symm

include hd h in
/-- An automorphism preserving κ agrees on the linear subgroup with
conjugation by a product of a vector and a row. -/
theorem align : ∃ v : ι → C, ∃ w : W ι, ∀ k,
    α (mat d k) = (vec d v * row d w) * mat d k * (vec d v * row d w)⁻¹ := by
  obtain ⟨p,hp⟩ := displacement d hd α h
  let u := vec d p.1⁻¹ * row d p.2⁻¹
  have hu : Deep d u := by
    constructor
    · simp [u]
    · apply (projection_eq d _).mpr
      simp [u]
  have huq : coords d u = p⁻¹ := by
    apply Prod.ext <;> simp [u, coords]
  let β : G₂ ι →* Total ι d :=
    (MulAut.conj u⁻¹).toMonoidHom.comp (α.toMonoidHom.comp (mat d))
  have he (k : G₂ ι) : u * β k = α (mat d k) * u := by
    change u * (u⁻¹ * α (mat d k) * (u⁻¹)⁻¹) = _
    rw [inv_inv, ← mul_assoc, mul_inv_cancel_left]
  have hk (k : G₂ ι) : kappa d (β k) = k := by
    have a := congrArg (kappa d) (he k)
    rw [map_mul _ u (β k), map_mul _ (α (mat d k)) u, hu.1, h, one_mul, mul_one] at a
    exact a
  have hz (k : G₂ ι) : projection d (β k) = 1 := by
    have a := congrArg (projection d) (he k)
    rw [map_mul _ u (β k), map_mul _ (α (mat d k)) u, hu.2, (projection_eq d _).mpr (projection_trivial d hd α h k),
      one_mul, one_mul] at a
    exact a
  have hc (k : G₂ ι) : coords d (β k) = 1 := by
    have hv : u.left.left = p.1⁻¹ := congrArg Prod.fst huq
    have hw : u.right.left = p.2⁻¹ := congrArg Prod.snd huq
    apply mul_left_cancel (a := coords d u)
    rw [mul_one, ← coords_mul d hu, he, coords_twist d (projection_trivial d hd α h k), h,
        hv, hw, hp, huq, map_inv, map_inv]
    change (tensor d.exp k p.1, dual ι k p.2) * p⁻¹ *
      (tensor d.exp k p.1, dual ι k p.2)⁻¹ = p⁻¹
    rw [mul_comm _ p⁻¹, mul_inv_cancel_right]
  refine ⟨p.1⁻¹,p.2⁻¹,?_⟩
  intro k
  apply eq_mul_inv_iff_mul_eq.mpr
  change α (mat d k) * u = u * mat d k
  rw [← he, rigid_lift d hd β hk hz hc]

end Tower.Normalize
