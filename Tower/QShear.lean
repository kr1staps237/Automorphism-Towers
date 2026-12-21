import Tower.QSystem
import Tower.NextQ

/-!
# Identifying the central shears of the auxiliary group Q⁺

An automorphism with central displacements fixes the linear group and the
vector subgroup pointwise. The first observation removes the inner part of
the normalized expression. The second removes the independent transvection
on the coefficient plane. What remains is detected on the middle group.
-/
noncomputable section
namespace Tower.Aux
open scoped IsMulCommutative
open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct Equipped

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section System
variable {M C L : Type} [Group M] [CommGroup C] [Group L]
    {d : Datum M C}

/-- The displacement is a homomorphism when its values are central. -/
def centralDelta {G : Type} [Group G] (φ : MulAut G)
    (h : ∀ g, φ g * g⁻¹ ∈ center G) : G →* center G :=
  MonoidHom.mk' (fun g => ⟨φ g * g⁻¹, h g⟩) fun x y => by
    apply Subtype.ext
    change φ (x*y) * (x*y)⁻¹ = φ x * x⁻¹ * (φ y * y⁻¹)
    rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (φ y), mul_assoc (φ x) x⁻¹,
      mem_center_iff.mp (h y) x⁻¹]

theorem central_fixes_mat (hd : 4 ≤ Fintype.card ι) (φ : MulAut (Total ι d))
    (h : ∀ g, φ g * g⁻¹ ∈ center (Total ι d)) (k : G₂ ι) :
    φ (mat d k) = mat d k := by
  have e := perfect hd ((centralDelta φ h).comp (mat d)) k
  exact mul_inv_eq_one.mp (congrArg Subtype.val e)

theorem central_fixes_vec (hd : 4 ≤ Fintype.card ι) (φ : MulAut (Total ι d))
    (h : ∀ g, φ g * g⁻¹ ∈ center (Total ι d)) (v : ι → C) :
    φ (vec d v) = vec d v := by
  have e := kills_vec d hd (centralDelta φ h) (perfect hd ((centralDelta φ h).comp (mat d))) v
  exact mul_inv_eq_one.mp (congrArg Subtype.val e)

variable (E : System d L)

/-- Fixing the linear group forces the two conjugating coordinates to vanish. -/
theorem shear_coordinates (hd : 4 ≤ Fintype.card ι) (x : Total ι E.datum)
    (h : ∀ g, E.realize ι x g * g⁻¹ ∈ center (Total ι d)) :
    x.left.left = 1 ∧ x.right = 1 := by
  let b : Total ι d := vec d x.left.left * inr x.right
  have hb (k : G₂ ι) : mat d k * b = b * mat d k := by
    have he := central_fixes_mat hd _ h k
    rw [E.normalized_form] at he
    change MulAut.conj b (E.lift ι x.left.right (inr (inr k))) = mat d k at he
    rw [E.lift_inr] at he
    change b * mat d k * b⁻¹ = mat d k at he
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  have h₁ := centralizer_mat d hd b hb
  have hl : b.left = inl x.left.left := by simp [b]
  have hr : b.right = x.right := by simp [b]
  rw [hl,right_inl,map_one] at h₁
  constructor
  · have hl' := congrArg SemidirectProduct.left hl
    rw [h₁,one_left,one_left,left_inl] at hl'
    exact hl'.symm
  · rw [← hr,h₁,one_right]

theorem at_middle (x : Total ι E.datum) (hv : x.left.left = 1) (hr : x.right = 1) :
    E.realize ι x = (E.pair x.left.right).total ι := by
  rw [E.normalized_form,hv,hr,map_one,map_one,one_mul,map_one,one_mul,E.lift_pair]

/-- For a normalized automorphism, the coefficient action must be trivial.
The remaining condition is exactly central displacement on the middle group. -/
theorem shear_pair_iff (hd : 4 ≤ Fintype.card ι) (n : L) :
    (∀ g, (E.pair n).total ι g * g⁻¹ ∈ center (Total ι d)) ↔
    E.f n = 1 ∧ ∀ m, mid d (E.η n m * m⁻¹) ∈ center (Total ι d) := by
  constructor
  · intro h
    constructor
    · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι from by omega)
      apply MulEquiv.ext
      intro c
      have hc := central_fixes_vec hd _ h (fun _ => c)
      exact congrArg (fun a => a.left.left i) hc
    · intro m
      have hm := h (mid d m)
      rw [Pair.total_mid] at hm
      rw [map_mul,map_inv]
      exact hm
  · rintro ⟨hf,hm⟩ g
    have hvec (v : ι → C) : (E.pair n).total ι (vec d v) = vec d v := by
      rw [Pair.total_vec]
      change vec d (fun i => E.f n (v i)) = vec d v
      rw [hf]
      rfl
    have hnormal (v : ι → C) (m : M) (p : Parabolic ι) :
        (E.pair n).total ι (vec d v * mid d m * inr p) * (vec d v * mid d m * inr p)⁻¹ ∈
        center (Total ι d) := by
      have hdisp := hm m
      rw [map_mul,map_inv] at hdisp
      have hinr : (E.pair n).total ι (inr p) = inr p := E.lift_inr n p
      rw [map_mul,map_mul,hvec,Pair.total_mid,hinr,mul_inv_rev,
        ← mul_assoc, mul_inv_cancel_right, mul_inv_rev]
      change vec d v * mid d (E.η n m) * ((mid d m)⁻¹ * (vec d v)⁻¹) ∈ _
      rw [← mul_assoc, mul_assoc (vec d v) (mid d (E.η n m)),
        mem_center_iff.mp hdisp, mul_inv_cancel_right]
      exact hdisp
    have hdecomp : vec d g.left.left * mid d g.left.right * inr g.right = g := by
      change inl (inl g.left.left) * inl (inr g.left.right) * inr g.right = g
      rw [← map_mul, inl_left_mul_inr_right, inl_left_mul_inr_right]
    have h := hnormal g.left.left g.left.right g.right
    rwa [hdecomp] at h

theorem shear_system_iff (hd : 4 ≤ Fintype.card ι) (x : Total ι E.datum) :
    (∀ g, E.realize ι x g * g⁻¹ ∈ center (Total ι d)) ↔
    x.left.left = 1 ∧ x.right = 1 ∧ E.f x.left.right = 1 ∧
    ∀ m, mid d (E.η x.left.right m * m⁻¹) ∈ center (Total ι d) := by
  constructor
  · intro h
    obtain ⟨hv,hr⟩ := shear_coordinates E hd x h
    rw [at_middle E x hv hr] at h
    exact ⟨hv,hr,(shear_pair_iff E hd _).mp h⟩
  · rintro ⟨hv,hr,h⟩
    rw [at_middle E x hv hr]
    exact (shear_pair_iff E hd _).mpr h

end System

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H) (hy : Good y)

include hy in
/-- The middle coordinates of the two central elements of Q⁺. -/
theorem shear_mid_center (hd : 4 ≤ Fintype.card ι) (m : XGroup × Y) :
    mid (dQ y) m ∈ center (Qnext y ι) ↔ m.1 ∈ center XGroup ∧ m.2 = 1 := by
  rw [nextQ_center y hy hd, nextQ_j, jQ_f, XGroup.mem_center]
  constructor
  · rintro (h|h)
    · have hm : m = 1 := mid_injective (dQ y) (ι := ι) (h.trans (map_one _).symm)
      rw [hm]
      exact ⟨Or.inl rfl,rfl⟩
    · have hm := mid_injective (dQ y) h
      rw [hm]
      exact ⟨Or.inr rfl,rfl⟩
  · rintro ⟨h|h,h₂⟩
    · left
      rw [show m = 1 from Prod.ext h h₂, map_one]
    · right
      rw [show m = (XGroup.z,1) from Prod.ext h h₂]

/-- On the X factor we obtain the old marked subgroup D. On the Y
factor central displacement forces the conjugating element to be trivial.
The remaining character of Y has values in the central involution. -/
theorem q_eta_shear_iff (hd : 4 ≤ Fintype.card ι) (n : N Y) :
    (∀ m, mid (dQ y) ((qSystem y hy).η n m * m⁻¹) ∈ center (Qnext y ι)) ↔
      n.1 ∈ XGroup.D ∧ n.2.1.2 = 1 := by
  constructor
  · intro hm
    constructor
    · apply (XGroup.recurring_shears n.1 n.2.2.1).mp
      apply mem_centralShears.mpr
      intro x
      have h := ((shear_mid_center y hy hd _).mp (hm (x,1))).1
      change (XGroup.recurringEquiv (n.1,n.2.2.1)).val x *
        zpow (n.2.2.2 1) * x⁻¹ ∈ center XGroup at h
      rwa [map_one, map_one, mul_one] at h
    · apply mem_bot.mp
      rw [← hy.cent, mem_center_iff]
      intro v
      have h := ((shear_mid_center y hy hd _).mp (hm (1,v))).2
      change n.2.1.2 * v * n.2.1.2⁻¹ * v⁻¹ = 1 at h
      exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)).symm
  · rintro ⟨hx,hu⟩ m
    apply (shear_mid_center y hy hd _).mpr
    constructor
    · have hz := zpow_cent (n.2.2.2 m.2)
      have h := mem_centralShears.mp ((XGroup.recurring_shears _ n.2.2.1).mpr hx) m.1
      change (XGroup.recurringEquiv (n.1,n.2.2.1)).val m.1 *
        zpow (n.2.2.2 m.2) * m.1⁻¹ ∈ center XGroup
      rw [mul_assoc, ← mem_center_iff.mp hz m.1⁻¹, ← mul_assoc]
      exact (center _).mul_mem h hz
    · change n.2.1.2 * m.2 * n.2.1.2⁻¹ * m.2⁻¹ = 1
      rw [hu]
      simp

/-- The full criterion for a shear, with the coordinates in QSystem order. -/
theorem qShear (hd : 4 ≤ Fintype.card ι)
    (x : Total ι (qSystem y hy).datum) :
    (∀ g, (qSystem y hy).realize ι x g * g⁻¹ ∈ center (Qnext y ι)) ↔
      x.left.right.1 ∈ XGroup.D ∧ x.left.left = 1 ∧ x.right = 1 ∧
      x.left.right.2.1 = 1 := by
  rw [shear_system_iff (qSystem y hy) hd, q_eta_shear_iff y hy hd]
  constructor
  · rintro ⟨hv,hr,hf,hx,hu⟩
    refine ⟨hx,hv,hr,Prod.ext ?_ hu⟩
    have ht := congrArg Prod.fst (DFunLike.congr_fun hf (t,1))
    change rho x.left.right.2.1.1 t = t at ht
    rcases cases₂ x.left.right.2.1.1 with he|he
    · exact he
    · rw [he] at ht
      exact False.elim ((show rho bit t ≠ t from by decide) ht)
  · rintro ⟨hx,hv,hr,hm⟩
    refine ⟨hv,hr,?_,hx,congrArg Prod.snd hm⟩
    change (dY y).ρ x.left.right.2.1 = 1
    rw [hm, map_one]

/-- Equivalently the coordinate in the next Y is the identity. -/
theorem qShear_next (hd : 4 ≤ Fintype.card ι)
    (x : Total ι (qSystem y hy).datum) :
    (∀ g, (qSystem y hy).realize ι x g * g⁻¹ ∈ center (Qnext y ι)) ↔
      x.left.right.1 ∈ XGroup.D ∧
      (⟨⟨x.left.left,x.left.right.2.1⟩,x.right⟩ : Ynext y ι) = 1 := by
  rw [qShear y hy hd]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hv,hr,hm⟩
    exact SemidirectProduct.ext (SemidirectProduct.ext hv hm) hr
  · intro h
    exact ⟨congrArg (fun a => a.left.left) h, congrArg SemidirectProduct.right h,
      congrArg (fun a => a.left.right) h⟩

end Tower.Aux
end
