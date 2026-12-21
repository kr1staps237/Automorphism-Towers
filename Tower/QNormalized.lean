import Tower.Next
import Tower.QSystem
import Tower.NormalizedY
import Tower.NextQ
import Tower.Normalize
import Tower.Bits

set_option maxHeartbeats 4000000

/-! # Normalized pairs and the full stabilizer for the successor mark

The first three bits in the matrix code record the entries immediately
above the diagonal. A commutator kills these entries and one further
commutator belongs to the center. Since Y is centerless, automorphisms
of X × Y must preserve X. Restriction gives the automorphism of X,
and the map from Y to the center of X gives the binary character.
The normalized pair calculation and the recovery of the matrix action
then give a unique parameter for each automorphism preserving the mark.
-/

noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup

variable {Y H : Type} [Group Y] [CommGroup H] {y : Datum Y H}

private theorem first_comm (x a : Core.X) :
    Core.mul (Core.mul (Core.mul x a) (Core.inv x)) (Core.inv a) &&& 7 = 0 := by
  unfold Core.inv Core.mul Core.X at *
  tower_bits

private theorem second_comm (x a : Core.X) (hx : x &&& 7 = 0) :
    let r := Core.mul (Core.mul (Core.mul x a) (Core.inv x)) (Core.inv a)
    r = 0 ∨ r = 32 := by
  unfold Core.inv Core.mul Core.X at *
  tower_bits

private theorem X_center_step (x a : XGroup) (hx : x.val &&& 7 = 0) :
    x * a * x⁻¹ * a⁻¹ ∈ center XGroup := by
  rw [XGroup.mem_center]
  exact (second_comm x.val a.val hx).imp (fun h => XGroup.ext h) (fun h => XGroup.ext h)

/-- A surjection to a centerless group kills each successive
term of the upper central series of the domain. -/
private theorem descend (π : XGroup × Y →* Y) (hp : Function.Surjective π)
    (hc : center Y = ⊥) (x : XGroup)
    (hx : ∀ a : XGroup, π (x * a * x⁻¹ * a⁻¹, 1) = 1) : π (x,1) = 1 := by
  suffices h : π (x,1) ∈ center Y by rw [hc] at h; exact h
  apply mem_center_iff.mpr
  intro v
  obtain ⟨⟨a,b⟩, rfl⟩ := hp v
  have h : ((x,1) : XGroup × Y) * (a,b) * (x,1)⁻¹ * (a,b)⁻¹ =
      (x*a*x⁻¹*a⁻¹,1) := Prod.ext rfl (by simp)
  have he := hx a
  rw [← h, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul] at he
  exact he.symm

theorem X_factor (hy : Good y) (η : MulAut (XGroup × Y)) (x : XGroup) : (η (x,1)).2 = 1 := by
  let π := (MonoidHom.snd XGroup Y).comp η.toMonoidHom
  have hs : Function.Surjective π := fun v => ⟨η.symm (1,v),congrArg Prod.snd (η.apply_symm_apply (1,v))⟩
  apply descend π hs hy.cent
  intro a
  apply descend π hs hy.cent
  intro b
  apply descend π hs hy.cent
  intro c
  have h := X_center_step (x*a*x⁻¹*a⁻¹) b (first_comm x.val a.val)
  rw [← mem_center_iff.mp h c, mul_inv_cancel_right, mul_inv_cancel]
  exact map_one π

/-- The automorphism induced on X by restriction. -/
def firstEquiv (hy : Good y) (η : MulAut (XGroup × Y)) : MulAut XGroup where
  toFun x := (η (x,1)).1
  invFun x := (η.symm (x,1)).1
  left_inv x := by
    change (η.symm ((η (x,1)).1,1)).1 = x
    have he : ((η (x,1)).1, (1:Y)) = η (x,1) := Prod.ext rfl (X_factor hy η x).symm
    rw [he, MulEquiv.symm_apply_apply]
  right_inv x := by
    change (η ((η.symm (x,1)).1,1)).1 = x
    have he : ((η.symm (x,1)).1, (1:Y)) = η.symm (x,1) :=
      Prod.ext rfl (X_factor hy η.symm x).symm
    rw [he, MulEquiv.apply_symm_apply]
  map_mul' a b := by
    rw [← Prod.fst_mul, ← map_mul]
    simp

theorem cross_to_center (hy : Good y) (η : MulAut (XGroup × Y)) (v : Y) :
    (η (1,v)).1 ∈ center XGroup := by
  apply mem_center_iff.mpr
  intro x
  obtain ⟨a,rfl⟩ := (firstEquiv hy η).surjective x
  have h : ((a,1) : XGroup × Y) * (1,v) = (1,v) * (a,1) := by simp
  exact congrArg Prod.fst (show η (a,1)*η (1,v) = η (1,v)*η (a,1) by rw [← map_mul,← map_mul,h])

/-- The component from Y to X is the power of z specified by a character. -/
theorem cross_char (hy : Good y) (η : MulAut (XGroup × Y)) :
    ∃ μ : Y →* C₂, ∀ v, (η (1,v)).1 = zpow (μ v) := by
  have h (v : Y) : ∃ c : C₂, (η (1,v)).1 = zpow c := by
    rcases (XGroup.mem_center _).mp (cross_to_center hy η v) with he|he
    · exact ⟨1,he⟩
    · exact ⟨bit,he⟩
  let μ (v : Y) := (h v).choose
  have hp (v : Y) : (η (1,v)).1 = zpow (μ v) := (h v).choose_spec
  have hm (a b : Y) : μ (a*b) = μ a * μ b := by
    apply zpow_inj
    rw [map_mul, ← hp, ← hp, ← hp, ← Prod.fst_mul, ← map_mul]
    simp
  exact ⟨MonoidHom.mk' μ hm,hp⟩

theorem first_decomposition (hy : Good y) (η : MulAut (XGroup × Y))
    (hp : ∀ x : XGroup, (η (x,1)).1 ∈ XGroup.D ↔ x ∈ XGroup.D) :
    ∃ (a : XGroup) (δ : C₂) (μ : Y →* C₂), ∀ m,
      (η m).1 = (XGroup.recurringEquiv (a,δ)).val m.1 * zpow (μ m.2) := by
  let τ : autStab XGroup.D := ⟨firstEquiv hy η, hp⟩
  obtain ⟨⟨a,δ⟩,ha⟩ := XGroup.recurringEquiv.surjective τ
  obtain ⟨μ,hμ⟩ := cross_char hy η
  refine ⟨a,δ,μ,?_⟩
  rintro ⟨x,v⟩
  change (η (x,v)).1 = (XGroup.recurringEquiv (a,δ)).val x * zpow (μ v)
  rw [ha, ← hμ]
  change _ = (η (x,1)).1 * (η (1,v)).1
  rw [← Prod.fst_mul, ← map_mul]
  simp

section Normalized

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H)

private theorem q_pair_ext {p q : Pair (dQ y) (dQ y)}
    (hη : p.η = q.η) (hf : p.f = q.f) : p = q := by
  cases p
  cases q
  simp_all

/-- All normalized pairs on the middle group and the coefficient group
are obtained from the explicit parameter system. -/
theorem q_normalized (hy : Good y) (p : Pair (dQ y) (dQ y))
    (hp : ∀ x : XGroup, (p.η (x,1)).1 ∈ XGroup.D ↔ x ∈ XGroup.D) :
    ∃ n : N Y, p = (qSystem y hy).pair n := by
  obtain ⟨a,δ,μ,ha⟩ := first_decomposition hy p.η hp
  obtain ⟨ε,u,_,hu,hφ⟩ :=
    normalized_common hy (X_factor hy) alpha ⟨⟨1⟩,rfl⟩
      p.η p.f (fun c => zpow c.1.1) (fun c => congrArg Prod.snd (p.square c)) p.intertwine
  refine ⟨(a,(ε,u),(δ,μ)), q_pair_ext y ?_ ?_⟩
  · apply MulEquiv.ext
    intro m
    exact Prod.ext (ha m) (hu m)
  · exact MulEquiv.ext hφ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Restricting the designated subgroup to the old copy of X gives D. -/
theorem q_mid_mem (x : XGroup) :
    mid (dQ y) (x,1) ∈ (jQ y ι).range ↔ x ∈ XGroup.D := by
  rw [← markD_range]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c.1, congrArg (fun g => g.left.right.1) hc⟩
  · rintro ⟨s,rfl⟩
    refine ⟨(s,1), ?_⟩
    exact SemidirectProduct.ext (SemidirectProduct.ext (map_one (putH H ι)) rfl) rfl

/-- It suffices to know that the induced map on Q preserves the whole
designated subgroup. -/
theorem q_normalized_stable (hy : Good y) (p : Pair (dQ y) (dQ y))
    (hp : ∀ x, p.total ι x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) :
    ∃ n : N Y, p = (qSystem y hy).pair n := by
  apply q_normalized y hy p
  intro x
  have he : p.total ι (mid (dQ y) (x,1)) = mid (dQ y) ((p.η (x,1)).1,1) := by
    have h : p.η (x,1) = ((p.η (x,1)).1,1) := Prod.ext rfl (X_factor hy p.η x)
    refine SemidirectProduct.ext (SemidirectProduct.ext ?_ h) rfl
    exact funext (fun _ => map_one p.f)
  have hh := hp (mid (dQ y) (x,1))
  rwa [he,q_mid_mem,q_mid_mem] at hh


open SemidirectProduct Normalize

theorem q_mem_conj (g x : Qnext y ι) :
    g * x * g⁻¹ ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨actionQ y g⁻¹ r, ?_⟩
    rw [actionQ_spec,h]
    group
  · rintro ⟨r,rfl⟩
    exact ⟨actionQ y g r, actionQ_spec y g r⟩

/-- A normal form preserving the designated subgroup belongs to the image
of the full parameter group. The conjugating factor is unrestricted. -/
theorem q_realize_form (hy : Good y) (u : NormalForm ι (dQ y))
    (hu : ∀ x, u.realize x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) :
    ∃ m : Total ι (qSystem y hy).datum, (qSystem y hy).realize ι m = u.realize := by
  have hp (x) : u.p.total ι x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range := by
    have h := hu x
    rwa [NormalForm.realize,MulAut.mul_apply,MulAut.conj_apply,q_mem_conj] at h
  obtain ⟨n,hn⟩ := q_normalized_stable y hy u.p hp
  refine ⟨⟨⟨u.v,n⟩,⟨u.w,u.k⟩⟩,?_⟩
  rw [Equipped.System.normalized_form, NormalForm.realize, hn]
  have hc : u.conjugator = vec (dQ y) u.v * inr (⟨u.w,u.k⟩ : Parabolic ι) := by
    rw [NormalForm.conjugator, mul_assoc]
    congr 1
    change inr (inl u.w) * inr (inr u.k) = inr _
    rw [← map_mul,mk_eq_inl_mul_inr]
  rw [hc]
  rfl

/-- After the matrix quotient has been identified, the normalization
theorem and the calculation of Q's normalized pairs give surjectivity. -/
theorem q_realize_surj [Finite Y] [Finite H] (hy : Good y)
    (hd : 4 ≤ Fintype.card ι) (a : MulAut (Qnext y ι))
    (ha : ∀ x, a x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) :
    ∃ m : Total ι (qSystem y hy).datum, (qSystem y hy).realize ι m = a := by
  obtain ⟨u,hu,_⟩ := normalization (dQ y) hd a (nextQ_hk y hd a ha)
  rw [hu] at ha ⊢
  exact q_realize_form y hy u ha

/-- The parameter in the preceding theorem is unique. -/
theorem q_realize_unique [Finite Y] [Finite H] (hy : Good y)
    (hd : 4 ≤ Fintype.card ι) (a : MulAut (Qnext y ι))
    (ha : ∀ x, a x ∈ (jQ y ι).range ↔ x ∈ (jQ y ι).range) :
    ∃! m : Total ι (qSystem y hy).datum, (qSystem y hy).realize ι m = a := by
  obtain ⟨m,hm⟩ := q_realize_surj y hy hd a ha
  exact ⟨m,hm,fun _ h => (qSystem y hy).realize_injective hd (h.trans hm.symm)⟩

end Normalized
end Tower.Aux
