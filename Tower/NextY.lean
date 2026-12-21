import Tower.Next
import Tower.CoordinateChange
import Tower.NormalizedY

/-!
# The centerless auxiliary pair at the next stage

The distinguished subgroup is the tensor power of the fixed line in the
binary plane. Its action factors through the matrix projection.
-/

noncomputable section
namespace Tower.Aux

open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem line_fixed (a : C₂) (c : C₂) : rho a (1,c) = (1,c) := by
  change ((1 : C₂), c * mask a.toAdd 1) = _
  simp [mask]

theorem fixed_coeff (m : C₂ × Y) (s : C₂) :
    (dY y).ρ m (lineCoeffs H s) = lineCoeffs H s := by
  change (rho m.1 (1,s), y.ρ m.2 1) = _
  rw [line_fixed, map_one]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem fixed_power (m : C₂ × Y) (v : Hnext ι) :
    baseAct ι (dY y) m (putH H ι v) = putH H ι v :=
  funext fun _ => fixed_coeff y m _

theorem line_tensor (g : G₂ ι) (v : Hnext ι) :
    tensor (dY y).exp g (putH H ι v) = putH H ι (tensor binary_exp g v) :=
  (tensor_natural binary_exp (dY y).exp (lineCoeffs H) g v).symm

omit [DecidableEq ι] in
theorem line_contract (w : Vec ι) (v : Hnext ι) :
    (dY y).j (dot w (putH H ι v)) = 1 := by
  have h : dot w (putH H ι v) = lineCoeffs H (dot w v) :=
    (dot_natural (lineCoeffs H) w v).symm
  rw [h]
  exact Prod.ext rfl (map_one y.j)

/-- Conjugation on the indicated line is the binary matrix action. -/
theorem jY_conjugate (x : Ynext y ι) (v : Hnext ι) :
    jY y ι (tensor binary_exp (kappa (dY y) x) v) = x * jY y ι v * x⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  change vec (dY y) (putH H ι (tensor binary_exp x.right.right v)) * x =
    x * vec (dY y) (putH H ι v)
  apply SemidirectProduct.ext
  · apply SemidirectProduct.ext
    · rw [mul_vec, mul_vec, vec_left, vec_left, vec_right, right_inl, left_inl, left_inl,
        one_right, map_one, map_one, MulAut.one_apply, MulAut.one_apply,
        line_tensor y, fixed_power y, mul_comm]
    · rw [mul_mid, mul_mid, vec_left, vec_left, vec_right, left_inl, right_inl, right_inl,
        one_left, toAdd_one, dot_zero, line_tensor y, line_contract y, map_one]
      simp
  · rw [mul_right, mul_right, vec_right, vec_right, mul_one, one_mul]

/-- The successor datum of the auxiliary centerless group. -/
def nextY (ι : Type) [Fintype ι] [DecidableEq ι] : Datum (Ynext y ι) (Hnext ι) where
  exp v := funext fun i => binary_exp (v i)
  ρ := (tensor binary_exp).comp (kappa (dY y))
  j := jY y ι
  equiv := jY_conjugate y
  trivial v := by
    change tensor binary_exp (1 : G₂ ι) = 1
    exact map_one _

theorem jY_inj (ι : Type) [Fintype ι] [DecidableEq ι] : Function.Injective (jY y ι) :=
  (vec_injective (dY y)).comp (putH_inj H ι)

/-- The line of the plane is fixed by the middle group and by the row
translations, so preservation of its tensor power gives the matrix criterion. -/
theorem kappa_Y (a : MulAut (Ynext y ι))
    (ha : ∀ x, a x ∈ (jY y ι).range ↔ x ∈ (jY y ι).range) :
    ∃ k : G₂ ι, ∀ x, kappa (dY y) (a x) = k * kappa (dY y) x * k⁻¹ := by
  let i := (jY y ι).comp binaryCoords.toMonoidHom
  have hi : Function.Injective i := (jY_inj y ι).comp binaryCoords.injective
  have hr : i.range = (jY y ι).range := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨binaryCoords v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨binaryCoords.symm v,rfl⟩
  apply Normalize.kappa_of_vec (dY y) a i hi
  · intro x v
    change jY y ι (binaryCoords (ofAdd (act (kappa (dY y) x) v))) =
      x * jY y ι (binaryCoords (ofAdd v)) * x⁻¹
    rw [← jY_conjugate]
    exact congrArg (jY y ι) (tensor_binary (kappa (dY y) x) (ofAdd v))
  · rw [hr]
    exact ha

/-- A normalized pair induced by a middle element lifts to conjugation
by exactly that middle element in the entire semidirect product. -/
theorem middle_conj {M C : Type} [Group M] [CommGroup C] (d : Datum M C) (p : Pair d d)
    (m : M) (he : p.η = MulAut.conj m) (hf : p.f = d.ρ m) :
    p.total ι = MulAut.conj (mid d m) := by
  apply MulEquiv.ext
  intro x
  rw [MulAut.conj_apply, eq_mul_inv_iff_mul_eq]
  apply SemidirectProduct.ext
  · apply SemidirectProduct.ext
    · rw [mul_vec, mul_vec, mid_left, mid_right, left_inr, right_inr, one_right,
        map_one, map_one, map_one, MulAut.one_apply, mul_one, one_mul]
      funext i
      rw [Pair.total_vec_coord, hf, baseAct_apply]
    · rw [mul_mid, mul_mid, mid_left, mid_right, left_inr, right_inr, one_left, toAdd_one,
        map_one, dot_zero, dot_one, map_one, one_mul, one_mul,
        Pair.total_mid_coord, he, MulAut.conj_apply, inv_mul_cancel_right]
  · rw [mul_right, mul_right, mid_right, one_mul, mul_one, Pair.total_right]

variable {y} (hy : Good y) (hd : 4 ≤ Fintype.card ι)

include hy hd in
theorem center_Y : center (Ynext y ι) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  obtain ⟨hm,hc,ha⟩ := (Construction.center_iff (dY y) hd g).mp hg
  have hs : g.left.right.2 ∈ center Y :=
    mem_center_iff.mpr fun x => congrArg Prod.snd (mem_center_iff.mp hc (1,x))
  rw [hy.cent] at hs
  have hp : g.left.right.1 = 1 := by
    have ht : rho g.left.right.1 t = t :=
      congrArg Prod.fst (DFunLike.congr_fun ha (t,1))
    rcases cases₂ g.left.right.1 with h|h
    · exact h
    · rw [h] at ht
      exact (show rho bit t ≠ t by decide) ht |>.elim
  have e : g.left.right = 1 := Prod.ext hp hs
  exact hm.trans ((congrArg (mid (dY y)) e).trans (map_one _))

include hd in
theorem coinv_Y (u : Hnext ι →* C₂)
    (hu : ∀ m v, u ((nextY y ι).ρ m v) = u v) : u = 1 := by
  apply MonoidHom.ext
  exact tensor_coinvariant binary_exp hd u (fun k v => hu (mat (dY y) k) v)

include hy in
theorem kills_mark (u : Y →* C₂) (h : H) : u (y.j h) = 1 := by
  have hi (m : Y) (x : H) : (u.comp y.j) (y.ρ m x) = (u.comp y.j) x := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, y.equiv, map_mul, map_mul,
      map_inv, mul_comm (u m), mul_inv_cancel_right]
  exact DFunLike.congr_fun (hy.coinv (u.comp y.j) hi) h

include hy hd in
/-- Every automorphism preserving the successor mark is inner. -/
theorem inner_Y [Finite Y] [Finite H] (a : MulAut (Ynext y ι))
    (ha : ∀ x, a x ∈ (jY y ι).range ↔ x ∈ (jY y ι).range) :
    ∃ g, a = MulAut.conj g := by
  obtain ⟨u,hu,_⟩ := Normalize.normalization (dY y) hd a (kappa_Y y a ha)
  obtain ⟨m,he,hf⟩ := normalizedY hy u.p
  refine ⟨u.conjugator * mid (dY y) m, ?_⟩
  rw [hu, Normalize.NormalForm.realize, middle_conj (dY y) u.p m he hf, map_mul]

include hy hd in
/-- The entire auxiliary hypothesis reproduces itself. -/
theorem good_nextY [Finite Y] [Finite H] : Good (nextY y ι) where
  inj := jY_inj y ι
  cent := center_Y hy hd
  coinv := coinv_Y hd
  inner := inner_Y hy hd

/-- Extend a character by prescribing its value on the extra involution. -/
def extendY (c : C₂) (u : Y →* C₂) : C₂ × Y →* C₂ where
  toFun p := mask p.1.toAdd c * u p.2
  map_one' := by
    change mask 0 c * u 1 = 1
    simp [mask]
  map_mul' p q := by
    rw [Prod.fst_mul, Prod.snd_mul, toAdd_mul, mask_add binary_exp, map_mul]
    ac_rfl

theorem extendY_left (c : C₂) (u : Y →* C₂) : extendY c u (bit,1) = c := by
  change mask 1 c * u 1 = c
  simp [mask]

theorem extendY_right (c : C₂) (u : Y →* C₂) (a : Y) : extendY c u (1,a) = u a := by
  change mask 0 c * u a = u a
  simp [mask]

def annY (hy : Good y) : annihilator (dY y) C₂ ≃* C₂ × (Y →* C₂) where
  toFun μ := (μ.val (bit,1), μ.val.comp (MonoidHom.inr _ _))
  invFun p := ⟨extendY p.1 p.2, fun c =>
    (extendY_right p.1 p.2 (y.j c.2)).trans (kills_mark hy p.2 c.2)⟩
  left_inv μ := by
    apply Subtype.ext
    apply MonoidHom.ext
    rintro ⟨a,m⟩
    change extendY (μ.val (bit,1)) (μ.val.comp (MonoidHom.inr _ _)) (a,m) = μ.val (a,m)
    rcases cases₂ a with rfl|rfl
    · rw [extendY_right]
      rfl
    · change mask 1 (μ.val (bit,1)) * μ.val (1,m) = μ.val (bit,m)
      simp [mask, ← map_mul]
  right_inv p := Prod.ext (extendY_left p.1 p.2)
    (MonoidHom.ext (fun a => extendY_right p.1 p.2 a))
  map_mul' _ _ := Prod.ext rfl (MonoidHom.ext fun _ => rfl)

/-- One independent binary character is added at each step. -/
def nextY_characters (hy : Good y) (hd : 4 ≤ Fintype.card ι) :
    (Ynext y ι →* C₂) ≃* C₂ × (Y →* C₂) :=
  (Construction.characters (dY y) hd C₂).trans (annY hy)

theorem nextY_characters_apply (hy : Good y) (hd : 4 ≤ Fintype.card ι)
    (u : Ynext y ι →* C₂) :
    nextY_characters hy hd u =
      (u (mid (dY y) (bit,1)), (u.comp (mid (dY y))).comp (MonoidHom.inr _ _)) :=
  rfl

theorem nextY_card_chars (hy : Good y) (hd : 4 ≤ Fintype.card ι) :
    Nat.card (Ynext y ι →* C₂) = 2 * Nat.card (Y →* C₂) := by
  rw [Nat.card_congr (nextY_characters hy hd).toEquiv, Nat.card_prod]
  have card : Nat.card C₂ = 2 := (Nat.card_congr (Multiplicative.toAdd (α := F))).trans (Nat.card_zmod 2)
  rw [card]

/-- Put the new coordinate before the previous list of character values. -/
def prepend_bit (n : ℕ) : C₂ × (Fin n → C₂) ≃* (Fin (n+1) → C₂) where
  toFun x := Fin.cons x.1 x.2
  invFun v := (v 0, fun j => v j.succ)
  left_inv x := by simp
  right_inv v := by
    funext j
    cases j using Fin.cases <;> simp
  map_mul' x y := by
    funext j
    cases j using Fin.cases <;> simp

/-- A chosen coordinate system of rank n on the previous character group
therefore gives one of rank n+1 on the new character group. -/
def nextY_rank {n : ℕ} (hy : Good y) (hd : 4 ≤ Fintype.card ι)
    (e : (Y →* C₂) ≃* (Fin n → C₂)) :
    (Ynext y ι →* C₂) ≃* (Fin (n+1) → C₂) :=
  ((nextY_characters hy hd).trans (MulEquiv.prodCongr (MulEquiv.refl _) e)).trans
    (prepend_bit n)

end Tower.Aux
end
