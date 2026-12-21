import Std.Tactic.BVDecide

/-! # The marked subgroup of the binary unitriangular group of degree four

The six low-to-high bits are the matrix entries 23, 12, 34, 13, 24, 14,
respectively. The identity is zero, the three generators are 1, 2, 4,
and the central involution is 32.
-/

namespace Tower.Core

abbrev X := BitVec 6

def mul (x y : X) : X :=
  x ^^^ y ^^^ ((x &&& (y <<< 1) &&& 2) <<< 2)
          ^^^ ((x &&& (y >>> 2) &&& 1) <<< 4)
          ^^^ ((x &&& (y >>> 3) &&& 2) <<< 4)
          ^^^ ((x &&& (y <<< 1) &&& 8) <<< 2)

def inD (x : X) : Prop := x = 0 ∨ x = 24 ∨ x = 32 ∨ x = 56

theorem mul_assoc (x y z : X) : mul (mul x y) z = mul x (mul y z) := by
  unfold mul
  unfold X at *
  bv_decide

theorem zero_mul (x : X) : mul 0 x = x := by
  unfold mul
  unfold X at *
  bv_decide

theorem mul_zero (x : X) : mul x 0 = x := by
  unfold mul
  unfold X at *
  bv_decide

def inv (x : X) : X := mul x (mul x x)

theorem mul_inv (x : X) : mul x (inv x) = 0 := by
  unfold inv mul
  unfold X at *
  bv_decide

theorem inv_mul (x : X) : mul (inv x) x = 0 := by
  unfold inv mul
  unfold X at *
  bv_decide

theorem center (x : X) : (∀ y, mul x y = mul y x) ↔ x = 0 ∨ x = 32 := by
  constructor
  · intro h
    have h₁ := h 1
    have h₂ := h 2
    have h₄ := h 4
    unfold mul at *
    unfold X at *
    bv_decide
  · intro h y
    unfold mul
    unfold X at *
    bv_decide

theorem D_normal (x y : X) (h : inD x) : inD (mul (mul y x) (inv y)) := by
  unfold inD at *
  unfold inv mul X at *
  bv_decide

theorem D_plane (x y : X) (hx : inD x) (hy : inD y) :
    inD (mul x y) ∧ mul x x = 0 ∧ mul x y = mul y x := by
  unfold inD at *
  unfold mul X at *
  bv_decide

def α (x : X) : Bool := x.getLsbD 0

theorem character (x y : X) : α (mul x y) = (α x ^^ α y) := by
  unfold α mul X
  bv_decide

private def pack (a b c d e z : Bool) : X :=
  (if a then 1 else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) |||
  (if d then 8 else 0) ||| (if e then 16 else 0) ||| (if z then 32 else 0)

/-- The automorphism interchanging the second and third generators. -/
def swap (y : X) : X :=
  let A := y.getLsbD 0
  let B := y.getLsbD 1
  let C := y.getLsbD 2
  let D := y.getLsbD 3
  let E := y.getLsbD 4
  let F := y.getLsbD 5
  pack A C B ((A && C) ^^ E) ((A && B) ^^ D)
    ((A && B && C) ^^ (C && D) ^^ (B && E) ^^ F)

/-- The automorphisms inducing the identity on the abelianization.
The six entries of the parameter are the exponents p, q, r, s, u, v
in the generator images in the proof of the recurring pair lemma. -/
private def kernelMap (w y : X) : X :=
  let p := w.getLsbD 0
  let q := w.getLsbD 1
  let r := w.getLsbD 2
  let s := w.getLsbD 3
  let u := w.getLsbD 4
  let v := w.getLsbD 5
  let A := y.getLsbD 0
  let B := y.getLsbD 1
  let C := y.getLsbD 2
  let D := y.getLsbD 3
  let E := y.getLsbD 4
  let F := y.getLsbD 5
  pack A B C (D ^^ (A && p) ^^ (B && s)) (E ^^ (A && q) ^^ (C && s))
    (F ^^ (E && p) ^^ (D && q) ^^ (A && r) ^^ (B && u) ^^ (C && v))

private def swapped (x : X) : Bool := x.getLsbD 1 ^^ x.getLsbD 2

/-- Coordinates of the normalized part of the action. -/
private def normalized (x : X) (ε : Bool) : X :=
  let a := x.getLsbD 0
  let b := x.getLsbD 1
  let c := x.getLsbD 2
  let d := x.getLsbD 3
  let e := x.getLsbD 4
  let z := x.getLsbD 5
  let p := (a && c) ^^ d ^^ e
  let r := d ^^ (a && d) ^^ e ^^ (a && e) ^^ ε
  let h := (a && b && c) ^^ (b && d) ^^ (c && d) ^^ (b && e) ^^ z
  pack p (a ^^ p) r b ((a && b) ^^ h) (d ^^ h)

/-- The isomorphism from X × C₂ to the stabilizer of D, evaluated at y. -/
def act (x : X) (ε : Bool) (y : X) : X :=
  kernelMap (normalized x ε) (if swapped x then swap y else y)

theorem act_id (y : X) : act 0 false y = y := by
  unfold act kernelMap normalized swapped swap pack X
  bv_decide

theorem act_mul (x : X) (ε : Bool) (u v : X) :
    act x ε (mul u v) = mul (act x ε u) (act x ε v) := by
  unfold act kernelMap normalized swapped swap pack mul X
  bv_decide

theorem act_comp (x y : X) (ε δ : Bool) (t : X) :
    act (mul x y) (ε ^^ δ) t = act x ε (act y δ t) := by
  unfold act kernelMap normalized swapped swap pack mul X
  bv_decide


structure IsAut (f : X → X) : Prop where
  map_mul : ∀ u v, f (mul u v) = mul (f u) (f v)
  injective : Function.Injective f
  surjective : Function.Surjective f

theorem act_inverse (x : X) (ε : Bool) (y : X) : act (inv x) ε (act x ε y) = y := by
  rw [← act_comp, inv_mul, Bool.xor_self, act_id]

theorem act_isAut (x : X) (ε : Bool) : IsAut (act x ε) where
  map_mul := act_mul x ε
  injective := (show Function.LeftInverse (act (inv x) ε) (act x ε) from
    act_inverse x ε).injective
  surjective := by
    intro y
    refine ⟨act (inv x) ε y, ?_⟩
    rw [← act_comp, mul_inv, Bool.xor_self, act_id]

theorem IsAut.map_zero {f : X → X} (hf : IsAut f) : f 0 = 0 := by
  have h : mul (f 0) (f 0) = f 0 := by rw [← hf.map_mul, zero_mul]
  generalize f 0 = u at *
  unfold mul X at *
  bv_decide

theorem IsAut.map_z {f : X → X} (hf : IsAut f) : f 32 = 32 := by
  have h : ∀ y, mul (f 32) y = mul y (f 32) := by
    intro y
    obtain ⟨w,rfl⟩ := hf.surjective y
    rw [← hf.map_mul, ← hf.map_mul, (center 32).mpr (Or.inr rfl) w]
  rcases (center _).mp h with h'|h'
  · have hz := hf.injective (h'.trans hf.map_zero.symm)
    exact False.elim (by revert hz; decide)
  · exact h'

/-- The word x y x y is the commutator when x and y are involutions. -/
private def rel (x y : X) := mul (mul x y) (mul x y)

private theorem map_rel {f : X → X} (hf : IsAut f) (x y : X) :
    f (rel x y) = rel (f x) (f y) := by
  simp only [rel, hf.map_mul]

/-- Relations needed to constrain images of the three generators. -/
private def relations (A B C : X) : Prop :=
  mul A A = 0 ∧ mul B B = 0 ∧ mul C C = 0 ∧ mul B C = mul C B ∧
  rel B (rel A C) = 32

private theorem images {f : X → X} (hf : IsAut f) : relations (f 1) (f 2) (f 4) := by
  unfold relations
  rw [← hf.map_mul, ← hf.map_mul, ← hf.map_mul, ← hf.map_mul, ← hf.map_mul,
      ← map_rel hf, ← map_rel hf]
  exact ⟨hf.map_zero, hf.map_zero, hf.map_zero, rfl, hf.map_z⟩

private theorem alphaImages (A B C : X) (h : relations A B C) :
    α A = true ∧ α B = false ∧ α C = false := by
  unfold relations rel mul α X at *
  bv_decide

private def bitpower (b : Bool) (y : X) : X := if b then y else 0

/-- Word c^k a^i e^m d^l b^j z^n in the three generators. -/
private def word (x A B C : X) : X :=
  let D := rel A B
  let E := rel A C
  let Z := rel B E
  mul (bitpower (x.getLsbD 2) C) (mul (bitpower (x.getLsbD 0) A)
    (mul (bitpower (x.getLsbD 4) E) (mul (bitpower (x.getLsbD 3) D)
      (mul (bitpower (x.getLsbD 1) B) (bitpower (x.getLsbD 5) Z)))))

private theorem normal_form (x : X) : word x 1 2 4 = x := by
  unfold word bitpower rel mul X
  bv_decide

private theorem apply_word {f : X → X} (hf : IsAut f) (x : X) :
    f x = word x (f 1) (f 2) (f 4) := by
  have power (b : Bool) (y : X) : f (bitpower b y) = bitpower b (f y) := by
    cases b
    · exact hf.map_zero
    · rfl
  calc
    f x = f (word x 1 2 4) := congrArg f (normal_form x).symm
    _ = _ := by simp only [word, hf.map_mul, power, map_rel hf]

theorem IsAut.preserve_α {f : X → X} (hf : IsAut f) (x : X) : α (f x) = α x := by
  have power (b : Bool) (y : X) : α (bitpower b y) = (b && α y) := by
    cases b
    · rw [Bool.false_and]; change α 0 = false; decide
    · simp [bitpower]
  have hrel (u v : X) : α (rel u v) = false := by
    rw [rel, character, Bool.xor_self]
  obtain ⟨ha,hb,hc⟩ := alphaImages _ _ _ (images hf)
  rw [apply_word hf x]
  simp only [word, character, power, hrel, ha, hb, hc]
  simp
  rfl

/-- Recover the element of the new copy of X from the images of a,b,c. -/
private def decode (A B C : X) : X :=
  let p := A.getLsbD 3
  let q := A.getLsbD 4
  let u := B.getLsbD 5
  let v := C.getLsbD 5
  let a := p ^^ q
  let b := B.getLsbD 3 ^^ B.getLsbD 4
  let c := B.getLsbD 2 ^^ b
  let d := (a && b) ^^ u ^^ v
  let e := q ^^ u ^^ v ^^ (a && B.getLsbD 1)
  pack a b c d e ((b && e) ^^ u)

private def parity (A : X) : Bool :=
  (A.getLsbD 3 && A.getLsbD 4) ^^ A.getLsbD 5

private theorem recover (x : X) (ε : Bool) :
    decode (act x ε 1) (act x ε 2) (act x ε 4) = x ∧ parity (act x ε 1) = ε := by
  unfold decode parity act kernelMap normalized swapped swap pack X
  bv_decide

private theorem realize (A B C : X) (h : relations A B C)
    (hm : inD (mul (rel A B) (rel A C))) :
    act (decode A B C) (parity A) 1 = A ∧
    act (decode A B C) (parity A) 2 = B ∧
    act (decode A B C) (parity A) 4 = C := by
  unfold relations inD rel mul decode parity act kernelMap normalized swapped swap pack X at *
  bv_decide

theorem act_unique (x y : X) (ε δ : Bool) (h : act x ε = act y δ) : x = y ∧ ε = δ := by
  have u := recover x ε
  rw [h] at u
  have v := recover y δ
  exact ⟨u.1.symm.trans v.1, u.2.symm.trans v.2⟩

theorem act_exhaustion {f : X → X} (hf : IsAut f) (hm : inD (f 24)) :
    ∃ x ε, act x ε = f := by
  have h : inD (mul (rel (f 1) (f 2)) (rel (f 1) (f 4))) := by
    rw [← map_rel hf, ← map_rel hf, ← hf.map_mul]
    exact hm
  obtain ⟨ha,hb,hc⟩ := realize _ _ _ (images hf) h
  refine ⟨decode (f 1) (f 2) (f 4), parity (f 1), ?_⟩
  funext t
  rw [apply_word (act_isAut _ _) t, apply_word hf t, ha, hb, hc]

/-! ## Identifying the action and the distinguished subgroups -/

def conj (x y : X) : X := mul (mul x y) (inv x)

def shear (μ : X → Bool) (x : X) : X := mul x (if μ x then 32 else 0)

def IsCharacter (μ : X → Bool) : Prop :=
  ∀ u v, μ (mul u v) = (μ u ^^ μ v)

def IsShear (f : X → X) : Prop := ∃ μ, IsCharacter μ ∧ f = shear μ

theorem character_z {μ : X → Bool} (h : IsCharacter μ) : μ 32 = false := by
  have h' : μ (mul 18 18) = false := by rw [h, Bool.xor_self]
  exact h'

theorem shear_isAut {μ : X → Bool} (h : IsCharacter μ) : IsAut (shear μ) := by
  have hz := character_z h
  have h₀ : μ 0 = false := by rw [← zero_mul 0, h, Bool.xor_self]
  have h₂ (x : X) : shear μ (shear μ x) = x := by
    unfold shear
    rw [h]
    cases hh : μ x <;> simp only [Bool.false_eq_true, ↓reduceIte, hz, h₀] <;>
      unfold mul X <;> bv_decide
  refine ⟨?_, (show Function.LeftInverse (shear μ) (shear μ) from h₂).injective,
          fun y => ⟨shear μ y, h₂ y⟩⟩
  intro u v
  unfold shear
  rw [h]
  generalize μ u = m
  generalize μ v = n
  unfold mul X
  bv_decide

theorem act_generators :
    act 1 false = conj 4 ∧ act 2 false = (conj 1 ∘ swap) ∧ act 4 false = swap ∧
    act 0 true = shear α ∧ act 32 false = conj 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext y <;>
    simp only [Function.comp_apply, act, kernelMap, normalized, swapped, swap, pack,
      conj, shear, α, inv, mul] <;> unfold X <;> bv_decide

theorem act_D (x : X) (ε : Bool) :
    act x ε 32 = 32 ∧ act x ε 24 = mul 24 (if α x then 32 else 0) := by
  unfold act kernelMap normalized swapped swap pack α mul X
  bv_decide

theorem act_preserves (x : X) (ε : Bool) (y : X) :
    inD (act x ε y) ↔ inD y := by
  unfold inD act kernelMap normalized swapped swap pack X
  bv_decide

/-- Central displacement is the only possible shear exponent. -/
def displacement (f : X → X) (y : X) : Bool := (f y).getLsbD 5 ^^ y.getLsbD 5

theorem shear_of_displacement {f : X → X} (hf : IsAut f)
    (h : ∀ y, f y = y ∨ f y = mul y 32) : IsShear f := by
  refine ⟨displacement f, ?_, ?_⟩
  · intro x y
    have hx := h x
    have hy := h y
    unfold displacement
    rw [hf.map_mul]
    generalize f x = p at *
    generalize f y = q at *
    unfold mul X at *
    bv_decide
  · funext y
    have hy := h y
    unfold shear displacement
    generalize f y = p at *
    unfold mul X at *
    bv_decide

theorem shear_disp {f : X → X} (h : IsShear f) (y : X) :
    f y = y ∨ f y = mul y 32 := by
  obtain ⟨μ,_,rfl⟩ := h
  unfold shear
  cases μ y
  · exact Or.inl (mul_zero y)
  · exact Or.inr rfl

theorem act_shear_iff (x : X) (ε : Bool) : IsShear (act x ε) ↔ inD x := by
  constructor
  · intro h
    have h₁ := shear_disp h 1
    have h₂ := shear_disp h 2
    have h₄ := shear_disp h 4
    clear h
    unfold inD act kernelMap normalized swapped swap pack mul X at *
    bv_decide
  · intro h
    apply shear_of_displacement (act_isAut x ε)
    intro y
    unfold inD act kernelMap normalized swapped swap pack mul X at *
    bv_decide

theorem shear_exhaustion {f : X → X} (h : IsShear f) :
    ∃ x ε, inD x ∧ act x ε = f := by
  have hf : IsAut f := by
    obtain ⟨μ,hμ,rfl⟩ := h
    exact shear_isAut hμ
  have hm : inD (f 24) := by
    rcases shear_disp h 24 with hy|hy <;> rw [hy]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨x,ε,hx⟩ := act_exhaustion hf hm
  exact ⟨x, ε, (act_shear_iff x ε).mp (hx.symm ▸ h), hx⟩

end Tower.Core
