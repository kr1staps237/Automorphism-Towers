import Tower.Product
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The affine and dihedral factors

For any nontrivial subgroup C of the units of the prime field, we
identify the automorphism group of the translations extended by C.
When p is odd and C has even order, the same calculation supplies the
binary character and the generating set used in the product reduction.
-/

noncomputable section
namespace Tower.Affine

open SemidirectProduct
variable {p : ℕ} [Fact p.Prime]

def action (C : Subgroup (ZMod p)ˣ) : C →* MulAut (Multiplicative (ZMod p)) :=
  ((MulAutMultiplicative (ZMod p)).symm.toMonoidHom.comp AddAut.mulLeft).comp C.subtype

abbrev G (C : Subgroup (ZMod p)ˣ) := Multiplicative (ZMod p) ⋊[action C] C

abbrev Full (p : ℕ) [Fact p.Prime] := G (⊤ : Subgroup (ZMod p)ˣ)
abbrev Signs (p : ℕ) := Subgroup.zpowers (-1 : (ZMod p)ˣ)
abbrev Dihedral (p : ℕ) [Fact p.Prime] := G (Signs p)

variable {C : Subgroup (ZMod p)ˣ}

/-- Translation and scalar coordinates. -/
def v (x : G C) : ZMod p := x.left.toAdd
def a (x : G C) : ZMod p := x.right.val

def T (C : Subgroup (ZMod p)ˣ) (t : ZMod p) : G C := ⟨Multiplicative.ofAdd t, 1⟩
def S (c : C) : G C := ⟨1, c⟩

@[simp] theorem v_one : v (1 : G C) = 0 := rfl
@[simp] theorem a_one : a (1 : G C) = 1 := rfl
@[simp] theorem v_mul (x y : G C) : v (x * y) = v x + a x * v y := rfl
@[simp] theorem a_mul (x y : G C) : a (x * y) = a x * a y := rfl
@[simp] theorem v_T (t : ZMod p) : v (T C t) = t := rfl
@[simp] theorem a_T (t : ZMod p) : a (T C t) = 1 := rfl
@[simp] theorem v_S (c : C) : v (S c) = 0 := rfl
@[simp] theorem a_S (c : C) : a (S c) = (c.val : ZMod p) := rfl

theorem ga_ext {x y : G C} (hv : v x = v y) (ha : a x = a y) : x = y :=
  SemidirectProduct.ext hv (Subtype.ext (Units.ext ha))

theorem a_ne_zero (x : G C) : a x ≠ 0 := x.right.val.ne_zero

theorem scalar_exists (hC : C ≠ ⊥) : ∃ c : C, (c.val : ZMod p) ≠ 1 := by
  haveI : Nontrivial C := (C.nontrivial_iff_ne_bot).mpr hC
  obtain ⟨c,hc⟩ := exists_ne (1 : C)
  exact ⟨c, fun h => hc (Subtype.ext (Units.ext h))⟩

theorem T_add (t u : ZMod p) : T C (t + u) = T C t * T C u := by
  apply ga_ext <;> simp

theorem T_decomp (x : G C) : T C (v x) * S x.right = x := by
  apply ga_ext <;> simp
  rfl

theorem conjugate_T (x : G C) (t : ZMod p) :
    x * T C t = T C (a x * t) * x := by
  apply ga_ext <;> simp [add_comm]

def trans (C : Subgroup (ZMod p)ˣ) : Subgroup (G C) :=
  (rightHom : G C →* C).ker

instance trans_normal (C : Subgroup (ZMod p)ˣ) : (trans C).Normal := by
  unfold trans
  infer_instance

theorem trans_iff (x : G C) : x ∈ trans C ↔ a x = 1 :=
  ⟨fun h => congrArg (fun u : C => (u.val : ZMod p)) (show x.right = 1 from h),
   fun h => show x.right = 1 from Subtype.ext (Units.ext h)⟩

theorem trans_pgroup (C : Subgroup (ZMod p)ˣ) : IsPGroup p (trans C) := by
  have h : IsPGroup p (Multiplicative (ZMod p)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one])
  unfold trans
  rw [← range_inl_eq_ker_rightHom]
  exact h.of_surjective _ (MonoidHom.rangeRestrict_surjective _)

theorem centralizer_trans (C : Subgroup (ZMod p)ˣ) :
    Subgroup.centralizer (trans C : Set (G C)) = trans C := by
  apply Subgroup.ext
  intro x
  rw [Subgroup.mem_centralizer_iff, trans_iff]
  constructor
  · intro h
    have hv := congrArg v (h (T C 1) ((trans_iff _).mpr rfl))
    simpa [add_comm] using hv.symm
  · intro h y hy
    have hy' := (trans_iff y).mp hy
    apply ga_ext <;> simp [hy', h, add_comm]

theorem centerless (hC : C ≠ ⊥) : Subgroup.center (G C) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have hc := Subgroup.mem_center_iff.mp hx
  have ha : x ∈ trans C := by
    rw [← centralizer_trans, Subgroup.mem_centralizer_iff]
    exact fun y _ => hc y
  obtain ⟨c,hc'⟩ := scalar_exists hC
  have hv := congrArg v (hc (S c))
  simp at hv
  apply ga_ext
  · by_cases h : v x = 0
    · exact h
    · exact (hc' ((mul_eq_right₀ h).mp hv)).elim
  · exact (trans_iff _).mp ha

/-- Every homomorphism to an abelian group kills translations. -/
theorem kill_T (hC : C ≠ ⊥) {A : Type*} [CommGroup A] (f : G C →* A) (t : ZMod p) :
    f (T C t) = 1 := by
  obtain ⟨c,hc⟩ := scalar_exists hC
  have hne : a (S c) - 1 ≠ 0 := sub_ne_zero.mpr hc
  let u := t / (a (S c) - 1)
  have he : a (S c) * u = t + u := by
    have hu : (a (S c) - 1) * u = t := mul_div_cancel₀ _ hne
    rw [sub_mul, one_mul] at hu
    exact sub_eq_iff_eq_add.mp hu
  have heq := congrArg f (conjugate_T (S c) u)
  rw [he, T_add, map_mul, map_mul, map_mul, mul_comm (f (S c))] at heq
  apply mul_right_cancel (b := f (T C u))
  rw [one_mul]
  exact (mul_right_cancel heq).symm

theorem aut_trans (hC : C ≠ ⊥) (f : MulAut (G C)) (t : ZMod p) : a (f (T C t)) = 1 := by
  apply (trans_iff _).mp
  exact kill_T hC (rightHom.comp f.toMonoidHom) t

/-- Restriction to the characteristic translation subgroup is scalar. -/
theorem aut_scalar (hC : C ≠ ⊥) (f : MulAut (G C)) (t : ZMod p) :
    v (f (T C t)) = v (f (T C 1)) * t := by
  let F : ZMod p →+ ZMod p := AddMonoidHom.mk' (fun x => v (f (T C x))) (by
    intro x y
    dsimp only
    rw [T_add, map_mul, v_mul, aut_trans hC, one_mul])
  change F t = F 1 * t
  rw [mul_comm, ← t.intCast_zmod_cast, ← zsmul_eq_mul, ← map_zsmul, zsmul_one]

theorem aut_scalar_ne (hC : C ≠ ⊥) (f : MulAut (G C)) : v (f (T C 1)) ≠ 0 := by
  intro hv
  have heq : f (T C 1) = f 1 := by
    rw [map_one]
    exact ga_ext hv (aut_trans hC _ _)
  exact one_ne_zero (α := ZMod p) (congrArg v (f.injective heq))

theorem aut_a (hC : C ≠ ⊥) (f : MulAut (G C)) (x : G C) : a (f x) = a x := by
  have h := congrArg (fun y => v (f y)) (conjugate_T x 1)
  dsimp only at h
  rw [map_mul, map_mul, v_mul, v_mul, aut_trans hC, one_mul, mul_one,
      aut_scalar hC f (a x), add_comm _ (v (f x))] at h
  apply mul_right_cancel₀ (aut_scalar_ne hC f)
  rw [mul_comm (a x)]
  exact add_left_cancel h

theorem aut_right (hC : C ≠ ⊥) (f : MulAut (G C)) (x : G C) : (f x).right = x.right :=
  Subtype.ext (Units.ext (aut_a hC f x))

/-- Conjugation in the affine group, restricted to the chosen subgroup. -/
def act (g : Full p) (x : G C) : G C :=
  ⟨Multiplicative.ofAdd (a g * v x + (1 - a x) * v g), x.right⟩

@[simp] theorem act_a (g : Full p) (x : G C) : a (act g x) = a x := rfl
@[simp] theorem act_v (g : Full p) (x : G C) :
    v (act g x) = a g * v x + (1 - a x) * v g := rfl

theorem act_identity (x : G C) : act (1 : Full p) x = x := by
  apply ga_ext <;> simp

theorem act_comp (g h : Full p) (x : G C) : act (g * h) x = act g (act h x) := by
  apply ga_ext <;> simp
  ring

theorem act_mul (g : Full p) (x y : G C) : act g (x * y) = act g x * act g y := by
  apply ga_ext <;> simp
  ring

def autHom (C : Subgroup (ZMod p)ˣ) : Full p →* MulAut (G C) where
  toFun g :=
    { toFun := act g
      invFun := act g⁻¹
      left_inv := fun x => by rw [← act_comp, inv_mul_cancel, act_identity]
      right_inv := fun x => by rw [← act_comp, mul_inv_cancel, act_identity]
      map_mul' := act_mul g }
  map_one' := MulEquiv.ext fun x => act_identity x
  map_mul' g h := MulEquiv.ext fun x => act_comp g h x

theorem aut_inj (hC : C ≠ ⊥) : Function.Injective (autHom C) := by
  intro g h he
  have h' (x : G C) : a g * v x + (1 - a x) * v g = a h * v x + (1 - a x) * v h :=
    congrArg (fun f : MulAut (G C) => v (f x)) he
  obtain ⟨c,hc⟩ := scalar_exists hC
  apply ga_ext
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hc.symm)
    simpa using h' (S c)
  · simpa using h' (T C 1)

theorem aut_surj (hC : C ≠ ⊥) : Function.Surjective (autHom C) := by
  intro f
  obtain ⟨c,hc⟩ := scalar_exists hC
  let b := v (f (S c)) / (1 - a (S c))
  have hb : (1 - a (S c)) * b = v (f (S c)) := mul_div_cancel₀ _ (sub_ne_zero.mpr hc.symm)
  let d := Units.mk0 _ (aut_scalar_ne hC f)
  let g : Full p := ⟨Multiplicative.ofAdd b, ⟨d, Subgroup.mem_top _⟩⟩
  have vS (r : C) : v (f (S r)) = (1 - a (S r)) * b := by
    have hcomm : S c * S r = S r * S c := by
      apply ga_ext <;> simp [mul_comm]
    have h := congrArg (fun x => v (f x)) hcomm
    dsimp only at h
    rw [map_mul, map_mul, v_mul, v_mul, aut_a hC, aut_a hC, ← hb] at h
    apply mul_left_cancel₀ (show 1 - a (S c) ≠ 0 from sub_ne_zero.mpr hc.symm)
    calc
      _ = (v (f (S r)) + a (S r) * ((1 - a (S c)) * b)) -
          a (S c) * v (f (S r)) - a (S r) * ((1 - a (S c)) * b) := by ring
      _ = _ := by rw [← h]; ring
  refine ⟨g, MulEquiv.ext fun x => ?_⟩
  change act g x = f x
  apply ga_ext
  · rw [act_v]
    have hde := congrArg (fun y => v (f y)) (T_decomp x)
    dsimp only at hde
    rw [map_mul, v_mul, aut_trans hC, aut_scalar hC, one_mul, vS] at hde
    exact hde
  · rw [act_a, aut_a hC]

/-- All automorphisms arise by conjugation by a unique full affine transformation. -/
def autEquiv (C : Subgroup (ZMod p)ˣ) (hC : C ≠ ⊥) : Full p ≃* MulAut (G C) :=
  MulEquiv.ofBijective (autHom C) ⟨aut_inj hC, aut_surj hC⟩

instance finite_G (C : Subgroup (ZMod p)ˣ) : Finite (G C) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

theorem card_G (C : Subgroup (ZMod p)ˣ) : Nat.card (G C) = p * Nat.card C := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem card_units_top (p : ℕ) [Fact p.Prime] :
    Nat.card (⊤ : Subgroup (ZMod p)ˣ) = p - 1 := by
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_units, Nat.card_zmod]

theorem card_full (p : ℕ) [Fact p.Prime] : Nat.card (Full p) = p * (p - 1) := by
  rw [card_G, card_units_top]

theorem card_signs (hp : Odd p) : Nat.card (Signs p) = 2 := by
  have hp' := (Fact.out : p.Prime).two_le
  obtain ⟨k,hk⟩ := hp
  haveI : Fact (2 < p) := ⟨by omega⟩
  rw [Nat.card_zpowers]
  apply orderOf_eq_prime
  · simp
  · intro h
    exact ZMod.neg_one_ne_one (n := p) (congrArg Units.val h)

theorem card_dihedral (hp : Odd p) : Nat.card (Dihedral p) = p * 2 := by
  rw [card_G, card_signs hp]

theorem ne_bot (h : 2 ∣ Nat.card C) : C ≠ ⊥ := by
  intro hc
  rw [hc, Subgroup.card_bot] at h
  exact absurd h (by decide)

theorem full_even (hp : Odd p) : 2 ∣ Nat.card (⊤ : Subgroup (ZMod p)ˣ) := by
  rw [card_units_top]
  obtain ⟨k,hk⟩ := hp
  exact ⟨k, by omega⟩

theorem signs_even (hp : Odd p) : 2 ∣ Nat.card (Signs p) := by
  rw [card_signs hp]

def fullEquiv (hp : Odd p) : Full p ≃* MulAut (Full p) :=
  autEquiv _ (ne_bot (full_even hp))

def signEquiv (hp : Odd p) : Full p ≃* MulAut (Dihedral p) :=
  autEquiv _ (ne_bot (signs_even hp))

/-! ## The invariant character and its lift -/

def cyclic (C : Subgroup (ZMod p)ˣ) : Multiplicative (ZMod (Nat.card C)) ≃* C :=
  zmodCyclicMulEquiv inferInstance

def gen (C : Subgroup (ZMod p)ˣ) : C :=
  cyclic C (Multiplicative.ofAdd 1)

theorem gen_zpow (c : C) : ∃ k : ℤ, gen C ^ k = c := by
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective ((cyclic C).symm c).toAdd
  refine ⟨k, ?_⟩
  rw [gen, ← map_zpow, ← ofAdd_zsmul, zsmul_one, hk]
  exact (cyclic C).apply_symm_apply c

def residue (h : 2 ∣ Nat.card C) (c : C) : ZMod 2 :=
  ZMod.castHom h (ZMod 2) ((cyclic C).symm c).toAdd

theorem residue_mul (h : 2 ∣ Nat.card C) (c d : C) :
    residue h (c * d) = residue h c + residue h d := by
  unfold residue
  rw [map_mul, ← map_add]
  rfl

def χ (h : 2 ∣ Nat.card C) (x : G C) : Bool := residue h x.right == 1

theorem χ_one (h : 2 ∣ Nat.card C) : χ h 1 = false := by
  have h₀ : residue h 1 = 0 := by
    unfold residue
    rw [map_one]
    exact map_zero _
  change (residue h 1 == 1) = false
  rw [h₀]
  decide

theorem χ_mul (h : 2 ∣ Nat.card C) (x y : G C) :
    χ h (x * y) = (χ h x ^^ χ h y) := by
  unfold χ
  rw [mul_right, residue_mul]
  exact (show ∀ r s : ZMod 2, ((r + s) == 1) = ((r == 1) ^^ (s == 1))
         from by decide) _ _

theorem χ_gen (h : 2 ∣ Nat.card C) : χ h (S (gen C)) = true := by
  change (residue h (gen C) == 1) = true
  unfold residue gen
  rw [MulEquiv.symm_apply_apply]
  change ((ZMod.castHom h (ZMod 2)) 1 == 1) = true
  rw [map_one]
  decide

theorem T_pow (t : ZMod p) : (T C t) ^ p = 1 := by
  have he : (Multiplicative.ofAdd t) ^ p = 1 := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  change (inl (Multiplicative.ofAdd t) : G C) ^ p = 1
  rw [← map_pow, he, map_one]

theorem generate (C : Subgroup (ZMod p)ˣ) (hp : Odd p) :
    Subgroup.closure ({S (gen C)} ∪ {x : G C | ∃ n : ℕ, x^(2*n+1) = 1}) = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro x
  rw [← T_decomp x]
  apply Subgroup.mul_mem
  · apply Subgroup.subset_closure
    right
    obtain ⟨k,hk⟩ := hp
    exact ⟨k, by rw [← hk, T_pow]⟩
  · obtain ⟨k,hk⟩ := gen_zpow x.right
    rw [← hk]
    change (inr (gen C ^ k) : G C) ∈ _
    rw [map_zpow]
    apply Subgroup.zpow_mem
    exact Subgroup.subset_closure (Or.inl rfl)

def factor (C : Subgroup (ZMod p)ˣ) (hp : Odd p) (hC : 2 ∣ Nat.card C) :
    Tower.Product.Factor p (G C) where
  T := trans C
  normal := trans_normal C
  pgroup := trans_pgroup C
  self := centralizer_trans C
  centerless := centerless (ne_bot hC)
  χ := χ hC
  unit := χ_one hC
  product := χ_mul hC
  fixed := by intro f x; unfold χ; rw [aut_right (ne_bot hC)]
  lift := S (gen C)
  dual := χ_gen hC
  generate := generate C hp

def fullFactor (hp : Odd p) : Tower.Product.Factor p (Full p) :=
  factor _ hp (full_even hp)

def signFactor (hp : Odd p) : Tower.Product.Factor p (Dihedral p) :=
  factor _ hp (signs_even hp)


/-- For the full affine group the equivalence is precisely conjugation. -/
theorem fullEquiv_apply (hp : Odd p) (g x : Full p) :
    fullEquiv hp g x = g * x * g⁻¹ := by
  change act g x = g * x * g⁻¹
  apply eq_mul_inv_of_mul_eq
  apply ga_ext <;> simp
  · ring
  · exact mul_comm _ _

theorem full_complete (hp : Odd p) : Function.Bijective (MulAut.conj (G := Full p)) := by
  have h : ⇑(fullEquiv hp) = ⇑(MulAut.conj (G := Full p)) := by
    funext g
    exact MulEquiv.ext fun x => fullEquiv_apply hp g x
  rw [← h]
  exact (fullEquiv hp).bijective

def rotation (p : ℕ) [Fact p.Prime] : Dihedral p := T (Signs p) 1

def reflection (p : ℕ) [Fact p.Prime] : Dihedral p :=
  S (C := Signs p) ⟨-1, Subgroup.mem_zpowers (-1)⟩

/-- A rotation and a reflection generate the dihedral subgroup. -/
theorem dihedral_presentation (hp : Odd p) :
    orderOf (rotation p) = p ∧ orderOf (reflection p) = 2 ∧
    reflection p * rotation p * (reflection p)⁻¹ = (rotation p)⁻¹ ∧
    Subgroup.closure ({rotation p, reflection p} : Set (Dihedral p)) = ⊤ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply orderOf_eq_prime (T_pow _)
    exact fun h => one_ne_zero (α := ZMod p) (congrArg v h)
  · apply orderOf_eq_prime
    · rw [sq]
      apply ga_ext <;> simp [reflection]
    · intro h
      have he : (-1 : (ZMod p)ˣ) = 1 :=
        congrArg (fun x : Dihedral p => x.right.val) h
      have hq := card_signs hp
      rw [Nat.card_zpowers, he, orderOf_one] at hq
      contradiction
  · rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
    apply ga_ext <;> simp [reflection, rotation]
  · apply (Subgroup.eq_top_iff' _).mpr
    intro x
    rw [← T_decomp x]
    apply Subgroup.mul_mem
    · obtain ⟨k,hk⟩ := ZMod.intCast_surjective (v x)
      have e : rotation p ^ k = T (Signs p) (v x) := by
        change (inl (Multiplicative.ofAdd (1 : ZMod p)) : Dihedral p) ^ k = _
        rw [← map_zpow, ← ofAdd_zsmul, zsmul_one, hk]
        rfl
      rw [← e]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _
    · obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp x.right.property
      have e : reflection p ^ k = S x.right := by
        let c : Signs p := ⟨-1, Subgroup.mem_zpowers (-1)⟩
        have hc : c ^ k = x.right := Subtype.ext hk
        change (inr c : Dihedral p) ^ k = _
        rw [← map_zpow, hc]
        rfl
      rw [← e]
      apply Subgroup.zpow_mem
      apply Subgroup.subset_closure
      exact Or.inr rfl

end Tower.Affine
