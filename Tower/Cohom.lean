import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Action.End
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Field.ZMod

/-!
# Binary transvections and crossed maps

The linear group is the actual matrix group over the two-element field.
The induction principle is deduced from elimination in mathlib. The proof
of support uses a fourth index outside a prescribed set of at most three
indices. The same argument also deals with a repeated column index.
-/

namespace Tower.Cohom
open Matrix

abbrev F := ZMod 2
abbrev Vec (ι : Type*) := ι → F
abbrev G₂ (ι : Type*) [DecidableEq ι] [Fintype ι] := Matrix.GeneralLinearGroup ι F

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def act (g : G₂ ι) (x : Vec ι) : Vec ι := g.val *ᵥ x

@[simp] theorem act_one (v : Vec ι) : act 1 v = v := by
  simp [act]

theorem act_mul (g h : G₂ ι) (v : Vec ι) : act (g*h) v = act g (act h v) := by
  simp [act, Matrix.mulVec_mulVec]

theorem act_add (g : G₂ ι) (u v : Vec ι) : act g (u+v) = act g u + act g v :=
  Matrix.mulVec_add _ _ _

theorem act_ext {g h : G₂ ι} (he : ∀ v, act g v = act h v) : g = h := by
  apply Units.ext
  exact Matrix.ext_of_mulVec_single fun i => he (Pi.single i 1)

def tr (i j : ι) (h : i ≠ j) : G₂ ι :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection i j (1 : F))
    (by rw [Matrix.det_transvection_of_ne i j h]; exact one_ne_zero)

theorem tr_act (i j : ι) (h : i ≠ j) (v : Vec ι) (l : ι) :
    act (tr i j h) v l = v l + if l = i then v j else 0 := by
  change ((Matrix.transvection i j (1 : F)) *ᵥ v) l = _
  simp [Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec, Function.update_apply]

theorem tr_comm {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i) :
    tr i j hij * tr k l hkl = tr k l hkl * tr i j hij := by
  apply act_ext
  intro x
  funext m
  simp only [act_mul, tr_act, ite_eq_right hjk, ite_eq_right hli, add_zero]
  ac_rfl

theorem tr_relation {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    tr i j hij * tr j k hjk = tr j k hjk * (tr i k hik * tr i j hij) := by
  apply act_ext
  intro x
  funext m
  by_cases h : m = i
  · subst m
    simp [act_mul, tr_act, hij, hik.symm, add_comm, add_left_comm]
  · simp [act_mul, tr_act, h, hik.symm]

private theorem binary (x : F) : x = 0 ∨ x = 1 := by revert x; decide

/-- Over the binary field, elimination only needs the elementary transvections. -/
theorem induction_tr (P : G₂ ι → Prop) (h1 : P 1)
    (ht : ∀ i j h, P (tr i j h)) (hm : ∀ g h, P g → P h → P (g*h)) (g : G₂ ι) : P g := by
  let Q : Matrix ι ι F → Prop := fun m => ∀ x : G₂ ι, x.val = m → P x
  suffices h : Q g.val from h g rfl
  have q1 : Q 1 := by
    intro x hx
    have : x = 1 := Units.ext hx
    exact this.symm ▸ h1
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero Q g.val
    (Matrix.GeneralLinearGroup.det_ne_zero g)
  · intro D hd
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hd
    have : D = fun _ => 1 := funext fun i => (binary (D i)).resolve_left (hd i (Finset.mem_univ i))
    rw [this, Matrix.diagonal_one]
    exact q1
  · rintro ⟨i,j,h,c⟩
    rw [Matrix.TransvectionStruct.toMatrix_mk]
    rcases binary c with rfl | rfl
    · rw [Matrix.transvection_zero]
      exact q1
    · intro x hx
      have : x = tr i j h := Units.ext hx
      rw [this]
      exact ht i j h
  · intro a b ha hb qa qb x hx
    let y := Matrix.GeneralLinearGroup.mkOfDetNeZero a ha
    let z := Matrix.GeneralLinearGroup.mkOfDetNeZero b hb
    have : x = y*z := Units.ext hx
    rw [this]
    exact hm y z (qa y rfl) (qb z rfl)

theorem fourth (hd : 4 ≤ Fintype.card ι) (i j k : ι) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  have hc : ({i,j,k} : Finset ι).card < (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    have h₁ := Finset.card_insert_le i {j,k}
    have h₂ := Finset.card_insert_le j {k}
    rw [Finset.card_singleton] at h₂
    omega
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨l, by simpa using hl⟩

def Crossed (q : G₂ ι → Vec ι) : Prop :=
  ∀ g h, q (g*h) = q g + act g (q h)

variable {q : G₂ ι → Vec ι}

theorem Crossed.support (hq : Crossed q) (hd : 4 ≤ Fintype.card ι)
    {i j l : ι} (hij : i ≠ j) (hli : l ≠ i) : q (tr i j hij) l = 0 := by
  obtain ⟨k,hki,hkj,hkl⟩ := fourth hd i j l
  have a := congrFun (congrArg q (tr_comm hij hkl hkj.symm hli)) k
  simp only [hq _ _, Pi.add_apply, tr_act, ite_eq_right hki, add_zero, ite_true] at a
  rw [add_comm (q (tr i j hij) k), ← add_assoc] at a
  exact (add_eq_left.mp a.symm)

theorem Crossed.coeff (hq : Crossed q) (hd : 4 ≤ Fintype.card ι)
    {i j k : ι} (hik : i ≠ k) (hjk : j ≠ k) :
    q (tr i k hik) i = q (tr j k hjk) j := by
  by_cases hij : i = j
  · subst j; rfl
  have a := congrFun (congrArg q (tr_relation hij hjk hik)) i
  simp only [hq _ _, Pi.add_apply, tr_act, ite_eq_right hij, ite_true,
    hq.support hd hij hik.symm, hq.support hd hjk hij, add_zero, zero_add] at a
  exact add_left_cancel ((add_comm _ _).trans a.symm)

/-- Every crossed map for the natural representation is a coboundary. -/
theorem Crossed.principal (hq : Crossed q) (hd : 4 ≤ Fintype.card ι) :
    ∃ v : Vec ι, ∀ g : G₂ ι, q g = act g v - v := by
  have ex (j : ι) : ∃ i, i ≠ j := by
    obtain ⟨i, h, _⟩ := fourth hd j j j
    exact ⟨i, h⟩
  choose r hr using ex
  let v : Vec ι := fun j => q (tr (r j) j (hr j)) (r j)
  refine ⟨v, ?_⟩
  have hrule : ∀ g, q g + v = act g v := by
    apply induction_tr
    · have a := hq 1 1
      simp at a
      simp [a]
    · intro i j hij
      funext k
      by_cases hki : k = i
      · subst k
        rw [Pi.add_apply, tr_act, ite_eq_left rfl, hq.coeff hd hij (hr j), add_comm]
      · rw [Pi.add_apply, tr_act, ite_eq_right hki, hq.support hd hij hki, zero_add, add_zero]
    · intro g h hg hh
      rw [hq, act_mul, ← hh, act_add, ← hg, add_right_comm, add_comm]
  exact fun g => eq_sub_iff_add_eq.mpr (hrule g)

/-- Inverse transpose, written so that the dual coordinates use the same indexing type. -/
def twist (g : G₂ ι) : G₂ ι :=
  ⟨(g⁻¹).valᵀ, g.valᵀ, by rw [← Matrix.transpose_mul, ← Units.val_mul]; simp,
    by rw [← Matrix.transpose_mul, ← Units.val_mul]; simp⟩

@[simp] theorem twist_twist (g : G₂ ι) : twist (twist g) = g := by
  apply Units.ext
  exact Matrix.transpose_transpose g.val

theorem twist_mul (g h : G₂ ι) : twist (g*h) = twist g * twist h := by
  apply Units.ext
  change ((g*h)⁻¹).valᵀ = (g⁻¹).valᵀ * (h⁻¹).valᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- Every crossed map for the contragredient representation is a coboundary. -/
theorem dual_principal (hd : 4 ≤ Fintype.card ι)
    (hq : ∀ g h, q (g*h) = q g + act (twist g) (q h)) :
    ∃ v : Vec ι, ∀ g : G₂ ι, q g = act (twist g) v - v := by
  have h : Crossed (fun g => q (twist g)) := by
    intro g k
    simp only [twist_mul, hq, twist_twist]
  obtain ⟨v, hv⟩ := h.principal hd
  exact ⟨v, fun g => by simpa only [twist_twist] using hv (twist g)⟩

/-- Every homomorphism to an abelian group is trivial. -/
theorem perfect (hd : 4 ≤ Fintype.card ι) {A : Type*} [CommGroup A]
    (f : G₂ ι →* A) : ∀ g, f g = 1 := by
  apply induction_tr
  · exact map_one f
  · intro i k hik
    obtain ⟨j,hji,hjk,_⟩ := fourth hd i k k
    have a := congrArg f (tr_relation hji.symm hjk hik)
    simp only [map_mul] at a
    rw [mul_comm _ (f (tr j k hjk))] at a
    exact mul_eq_right.mp (mul_left_cancel a.symm)
  · intro g h hg hh
    rw [map_mul, hg, hh, mul_one]

/-- Inverse transpose exchanges the row and column of a transvection. -/
theorem twist_tr (i j : ι) (h : i ≠ j) : twist (tr i j h) = tr j i h.symm := by
  have hs : tr i j h * tr i j h = 1 := by
    apply Units.ext
    change Matrix.transvection i j (1 : F) * Matrix.transvection i j 1 = 1
    rw [Matrix.transvection_mul_transvection_same i j h, CharTwo.add_self_eq_zero,
      Matrix.transvection_zero]
  apply Units.ext
  change ((tr i j h)⁻¹).valᵀ = _
  rw [inv_eq_of_mul_eq_one_right hs]
  change (Matrix.transvection i j (1 : F))ᵀ = Matrix.transvection j i 1
  simp [Matrix.transvection]

theorem tr_add (i j : ι) (h : i ≠ j) (x : Vec ι) :
    act (tr i j h) x = x + Pi.single i (x j) := by
  funext l
  rw [tr_act, Pi.add_apply, Pi.single_apply]

theorem coord_sum (x : Vec ι) : x = ∑ i, Pi.single i (x i) := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- A nonzero invariant additive subgroup of the natural module is the whole module. -/
theorem simple (hd : 4 ≤ Fintype.card ι) (H : AddSubgroup (Vec ι))
    (hinv : ∀ g x, x ∈ H → act g x ∈ H)
    (hnz : ∃ x ∈ H, x ≠ 0) : ∀ x, x ∈ H := by
  have extract (i j : ι) (hij : i ≠ j) (x : Vec ι) (hx : x ∈ H) (hj : x j = 1) :
      Pi.single i (1 : F) ∈ H := by
    have ha := H.sub_mem (hinv (tr i j hij) x hx) hx
    rwa [tr_add, add_sub_cancel_left, hj] at ha
  obtain ⟨x,hx,hne⟩ := hnz
  have : ∃ j, x j = 1 := by
    by_contra! h
    exact hne (funext fun j => (binary (x j)).resolve_right (h j))
  obtain ⟨j,hj⟩ := this
  intro y
  rw [coord_sum y]
  apply H.sum_mem
  intro i _
  rcases binary (y i) with hy|hy
  · rw [hy, Pi.single_zero]
    exact H.zero_mem
  · obtain ⟨k,hki,hkj,_⟩ := fourth hd i j j
    rw [hy]
    exact extract i k hki.symm _ (extract k j hkj x hx hj) (Pi.single_eq_same _ _)

theorem dual_simple (hd : 4 ≤ Fintype.card ι) (H : AddSubgroup (Vec ι))
    (hinv : ∀ g x, x ∈ H → act (twist g) x ∈ H)
    (hnz : ∃ x ∈ H, x ≠ 0) : ∀ x, x ∈ H :=
  simple hd H (fun g x hx => by simpa using hinv (twist g) x hx) hnz

/-- Every equivariant additive endomorphism acts by a single scalar. -/
theorem scalar (hd : 4 ≤ Fintype.card ι) (f : Vec ι →+ Vec ι)
    (he : ∀ g x, f (act g x) = act g (f x)) :
    ∃ c : F, ∀ x j, f x j = c * x j := by
  have coord (x : Vec ι) {i j : ι} (hij : i ≠ j) :
      f x j = f (Pi.single i (x j)) i := by
    have h := he (tr i j hij) x
    rw [tr_add, map_add, tr_add] at h
    have h' := congrFun (add_left_cancel h) i
    rwa [Pi.single_eq_same, eq_comm] at h'
  have ex : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := ex
  let e : Vec ι := fun _ => 1
  refine ⟨f e a, ?_⟩
  intro x j
  obtain ⟨i,hia,hij,_⟩ := fourth hd a j j
  rw [coord x hij, coord e hia]
  rcases binary (x j) with hx|hx
  · rw [hx, mul_zero, Pi.single_zero, map_zero]; rfl
  · rw [hx, mul_one]

theorem dual_scalar (hd : 4 ≤ Fintype.card ι) (f : Vec ι →+ Vec ι)
    (he : ∀ g x, f (act (twist g) x) = act (twist g) (f x)) :
    ∃ c : F, ∀ x j, f x j = c * x j :=
  scalar hd f (fun g x => by simpa using he (twist g) x)

/-- Every additive intertwiner from the natural to the dual module is zero. -/
theorem to_dual_zero (hd : 4 ≤ Fintype.card ι) (f : Vec ι →+ Vec ι)
    (he : ∀ g x, f (act g x) = act (twist g) (f x)) : ∀ x, f x = 0 := by
  have basis (k : ι) (c : F) : f (Pi.single k c) = 0 := by
    funext i
    obtain ⟨j,hji,hjk,_⟩ := fourth hd i k k
    have a := he (tr i j hji.symm) (Pi.single k c)
    rw [twist_tr, tr_add, Pi.single_eq_of_ne hjk, Pi.single_zero, add_zero] at a
    have b := congrFun a j
    rw [tr_act, ite_eq_left rfl] at b
    exact add_eq_left.mp b.symm
  intro x
  rw [coord_sum x, map_sum]
  exact Finset.sum_eq_zero fun i _ => basis i (x i)

theorem from_dual_zero (hd : 4 ≤ Fintype.card ι) (f : Vec ι →+ Vec ι)
    (he : ∀ g x, f (act (twist g) x) = act g (f x)) : ∀ x, f x = 0 :=
  to_dual_zero hd f (fun g x => by simpa using he (twist g) x)

/-- A central group element acts by a nonzero binary scalar, hence by the identity. -/
theorem center_eq_bot (hd : 4 ≤ Fintype.card ι) : Subgroup.center (G₂ ι) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro z hz
  let f : Vec ι →+ Vec ι :=
    { toFun := act z, map_add' := act_add z, map_zero' := Matrix.mulVec_zero z.val }
  have he (g : G₂ ι) (x : Vec ι) : f (act g x) = act g (f x) := by
    change act z (act g x) = act g (act z x)
    rw [← act_mul, ← act_mul, Subgroup.mem_center_iff.mp hz g]
  obtain ⟨c, hc⟩ := scalar hd f he
  apply act_ext
  intro x
  rw [act_one]
  rcases binary c with h|h
  · have hzero : f (act z⁻¹ x) = 0 := by
      funext j
      rw [hc, h, zero_mul]; rfl
    change act z (act z⁻¹ x) = 0 at hzero
    rw [← act_mul, mul_inv_cancel, act_one] at hzero
    rw [hzero]
    exact Matrix.mulVec_zero z.val
  · funext j
    change f x j = x j
    rw [hc, h, one_mul]

/-- Permuting basis vectors realizes the symmetric group inside the linear group. -/
def permMat (p : Equiv.Perm ι) : Matrix ι ι F :=
  Matrix.of fun i j => if i = p j then 1 else 0

omit [Fintype ι] in
theorem permMat_one : permMat (1 : Equiv.Perm ι) = 1 := by
  ext i j
  simp [permMat, Matrix.one_apply]; split <;> simp_all

theorem permMat_mul (p r : Equiv.Perm ι) : permMat (p*r) = permMat p * permMat r := by
  ext i j
  simp [Matrix.mul_apply, permMat]; split <;> simp_all

def permGL : Equiv.Perm ι →* G₂ ι where
  toFun p := ⟨permMat p, permMat p⁻¹, by rw [← permMat_mul, mul_inv_cancel, permMat_one],
     by rw [← permMat_mul, inv_mul_cancel, permMat_one]⟩
  map_one' := Units.ext permMat_one
  map_mul' p r := Units.ext (permMat_mul p r)

theorem permGL_injective : Function.Injective (permGL (ι := ι)) := by
  intro p r h
  apply Equiv.Perm.ext
  intro j
  have a := congrArg (fun g : G₂ ι => g.val (p j) j) h
  change permMat p (p j) j = permMat r (p j) j at a
  by_contra hne
  simp [permMat, hne] at a

/-- Any finite group embeds by its regular permutation action when enough coordinates
are available. -/
theorem universal (A : Type*) [Group A] [Finite A]
    (h : Nat.card A ≤ Fintype.card ι) : ∃ f : A →* G₂ ι, Function.Injective f := by
  classical
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le h
  let e := Equiv.ofInjective b b.injective
  let ext : Equiv.Perm A →* Equiv.Perm ι := Equiv.Perm.extendDomainHom e
  have he : Function.Injective ext := Equiv.Perm.extendDomainHom_injective e
  have hf : Function.Injective (MulAction.toPermHom A A) := MulAction.toPerm_injective
  exact ⟨permGL.comp (ext.comp (MulAction.toPermHom A A)), permGL_injective.comp (he.comp hf)⟩

/-! ## The extension by the fixed line

To bound the commutant and the lattice of invariant subgroups it suffices
to commute with the linear part and the individual coordinate shears. -/

abbrev B (ι : Type*) := Vec ι × F

def line (s : F) : B ι := (0, s)

def linear (g : G₂ ι) (x : B ι) : B ι := (act g x.1, x.2)
def shear (i : ι) (x : B ι) : B ι := (x.1, x.2 + x.1 i)

omit [DecidableEq ι] [Fintype ι] in
theorem shear_add_line (i : ι) (x : B ι) : shear i x = x + line (x.1 i) := by
  cases x; simp [shear, line, Prod.mk_add_mk]

omit [DecidableEq ι] [Fintype ι] in
theorem shear_fixed (x : B ι) :
    (∀ i, shear i x = x) ↔ x = line x.2 := by
  constructor
  · intro h
    refine Prod.ext ?_ rfl
    funext i
    exact add_eq_left.mp (congrArg Prod.snd (h i))
  · intro h i
    rw [h]; simp [line, shear]

omit [DecidableEq ι] [Fintype ι] in
theorem invariant_line (H : AddSubgroup (B ι))
    (hs : ∀ i x, x ∈ H → shear i x ∈ H)
    (hnz : ∃ x ∈ H, x ≠ 0) : line 1 ∈ H := by
  obtain ⟨x, hx, hn⟩ := hnz
  by_cases h : ∀ i, shear i x = x
  · have he := (shear_fixed x).mp h
    rcases binary x.2 with hz|ho
    · rw [hz] at he
      exact (hn he).elim
    · rw [ho] at he
      exact he ▸ hx
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have ha := H.sub_mem (hs i x hx) hx
    rw [shear_add_line, add_sub_cancel_left] at ha
    rcases binary (x.1 i) with hz|ho
    · apply (hi _).elim
      simp [shear, hz]
    · rwa [ho] at ha

omit [DecidableEq ι] [Fintype ι] in
theorem invariant_power {α : Type*} (H : AddSubgroup (α → B ι))
    (hs : ∀ i x, x ∈ H → (fun a => shear i (x a)) ∈ H)
    (hnz : ∃ x ∈ H, x ≠ 0) : ∃ y ∈ H, y ≠ 0 ∧ ∀ a, y a = line (y a).2 := by
  obtain ⟨x, hx, hn⟩ := hnz
  by_cases h : ∀ i, (fun a => shear i (x a)) = x
  · exact ⟨x, hx, hn, fun a => (shear_fixed (x a)).mp (fun i => congrFun (h i) a)⟩
  · push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨_, H.sub_mem (hs i x hx) hx, sub_ne_zero.mpr hi, ?_⟩
    intro a
    simp [Pi.sub_apply, shear_add_line, line]

private theorem linear_snd (hd : 4 ≤ Fintype.card ι) (f : B ι →+ B ι)
    (hl : ∀ g x, f (linear g x) = linear g (f x)) (u : Vec ι) : (f (u, 0)).2 = 0 := by
  have basis (i : ι) (c : F) : (f (Pi.single i c, 0)).2 = 0 := by
    obtain ⟨j,hji,_⟩ := fourth hd i i i
    have a := congrArg Prod.snd (hl (tr i j hji.symm) (Pi.single j c, 0))
    have eq : linear (tr i j hji.symm) (Pi.single j c, 0) =
        (Pi.single j c, 0) + ((Pi.single i c, 0) : B ι) := by
      simp [linear, tr_add, Prod.mk_add_mk]
    rw [eq, map_add] at a
    exact add_eq_left.mp a
  let l : Vec ι →+ F := (AddMonoidHom.snd (Vec ι) F).comp (f.comp (AddMonoidHom.inl (Vec ι) F))
  change l u = 0
  rw [coord_sum u, map_sum]
  exact Finset.sum_eq_zero fun i _ => basis i (u i)

/-- Commutation with all linear substitutions and coordinate shears forces
an additive endomorphism of the extension to be zero or the identity. -/
theorem end_extension (hd : 4 ≤ Fintype.card ι) (f : B ι →+ B ι)
    (hl : ∀ g x, f (linear g x) = linear g (f x))
    (hs : ∀ i x, f (shear i x) = shear i (f x)) :
    (∀ x, f x = 0) ∨ (∀ x, f x = x) := by
  let c := (f (line 1)).2
  have coeff (s : F) : (f (line s)).2 = c * s := by
    rcases binary s with rfl|rfl
    · change (f 0).2 = _
      rw [map_zero, mul_zero]; rfl
    · rw [mul_one]
  have fst (x : B ι) (i : ι) : (f x).1 i = c * x.1 i := by
    have a := hs i x
    rw [shear_add_line, shear_add_line, map_add] at a
    exact (congrArg Prod.snd (add_left_cancel a)).symm.trans (coeff _)
  have snd (x : B ι) : (f x).2 = c * x.2 := by
    have hx : x = (x.1, 0) + line x.2 := by simp [line, Prod.mk_add_mk]
    conv => lhs; rw [hx, map_add]
    rw [Prod.snd_add, linear_snd hd f hl, zero_add, coeff]
  rcases binary c with hc|hc
  · left; intro x
    exact Prod.ext (funext fun i => by rw [fst, hc, zero_mul]; rfl)
      (by rw [snd, hc, zero_mul]; rfl)
  · right; intro x
    exact Prod.ext (funext fun i => by rw [fst, hc, one_mul]) (by rw [snd, hc, one_mul])

end Tower.Cohom
