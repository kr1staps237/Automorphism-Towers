import Tower.Boolean

/-!
Bit-vector simplifications for the small widths in the construction.
Specialized append lemmas let simp match even after it reduces a width
such as 2 + 3 to a numeral. The second pass maps Boolean formulas to
conditionals for the proof-producing normalizer in Tower.Boolean.
-/
namespace Tower.Bits

theorem bitIf {w i : Nat} {x y : BitVec w} {p : Prop} [Decidable p] :
    (if p then x else y).getLsbD i = if p then x.getLsbD i else y.getLsbD i := by
  split <;> rfl

theorem eq2 {x y : BitVec 2} : x = y ↔ x.getLsbD 0 = y.getLsbD 0 ∧ x.getLsbD 1 = y.getLsbD 1 := by
  constructor
  · intro e; subst y; simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl <;> simp_all

theorem eq3 {x y : BitVec 3} : x = y ↔ x.getLsbD 0 = y.getLsbD 0 ∧ x.getLsbD 1 = y.getLsbD 1 ∧ x.getLsbD 2 = y.getLsbD 2 := by
  constructor
  · intro e; subst y; simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> simp_all

theorem eq5 {x y : BitVec 5} : x = y ↔ x.getLsbD 0 = y.getLsbD 0 ∧ x.getLsbD 1 = y.getLsbD 1 ∧ x.getLsbD 2 = y.getLsbD 2 ∧ x.getLsbD 3 = y.getLsbD 3 ∧ x.getLsbD 4 = y.getLsbD 4 := by
  constructor
  · intro e; subst y; simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem eq6 {x y : BitVec 6} : x = y ↔ x.getLsbD 0 = y.getLsbD 0 ∧ x.getLsbD 1 = y.getLsbD 1 ∧ x.getLsbD 2 = y.getLsbD 2 ∧ x.getLsbD 3 = y.getLsbD 3 ∧ x.getLsbD 4 = y.getLsbD 4 ∧ x.getLsbD 5 = y.getLsbD 5 := by
  constructor
  · intro e; subst y; simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem iteEq (a b c d : Bool) [Decidable (a = b)] :
    (if a = b then c else d) = mux (mux a b (mux b false true)) c d := by
  cases a <;> cases b <;> simp [mux]
theorem decEq (a b : Bool) [Decidable (a = b)] :
    decide (a = b) = mux a b (mux b false true) := by
  cases a <;> cases b <;> simp [mux]

theorem append23 (x : BitVec 2) (y : BitVec 3) (i : Nat) :
    BitVec.getLsbD (w := 5) (x ++ y) i = if i < 3 then y.getLsbD i else x.getLsbD (i - 3) :=
  BitVec.getLsbD_append

theorem append41 (x : BitVec 4) (y : BitVec 1) (i : Nat) :
    BitVec.getLsbD (w := 5) (x ++ y) i = if i < 1 then y.getLsbD i else x.getLsbD (i - 1) :=
  BitVec.getLsbD_append

theorem append11 (x : BitVec 1) (y : BitVec 1) (i : Nat) :
    BitVec.getLsbD (w := 2) (x ++ y) i = if i < 1 then y.getLsbD i else x.getLsbD (i - 1) :=
  BitVec.getLsbD_append

theorem append21 (x : BitVec 2) (y : BitVec 1) (i : Nat) :
    BitVec.getLsbD (w := 3) (x ++ y) i = if i < 1 then y.getLsbD i else x.getLsbD (i - 1) :=
  BitVec.getLsbD_append

theorem append31 (x : BitVec 3) (y : BitVec 1) (i : Nat) :
    BitVec.getLsbD (w := 4) (x ++ y) i = if i < 1 then y.getLsbD i else x.getLsbD (i - 1) :=
  BitVec.getLsbD_append

theorem append51 (x : BitVec 5) (y : BitVec 1) (i : Nat) :
    BitVec.getLsbD (w := 6) (x ++ y) i = if i < 1 then y.getLsbD i else x.getLsbD (i - 1) :=
  BitVec.getLsbD_append

macro "tower_bits" : tactic => `(tactic|
  (simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only
    [↓ BitVec.getLsbD_of_ge, Nat.reduceEqDiff, BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and,
     BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.carry_zero,
     Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.and_true, Bool.true_and,
     Bool.or_false, Bool.false_or, ite_true, ite_false, Nat.reduceLT, Nat.reduceLeDiff,
     and_true, true_and, true_or, or_true, false_or, or_false, false_and, and_false, ne_eq, Nat.reduceAdd, decide_true, decide_false, Nat.reduceSub, eq2, eq3, eq5, eq6, ↓ bitIf,
     append23, append51, append41, append31, append21, append11, BitVec.getLsbD_append, BitVec.getLsbD_ofBool, BitVec.getLsbD_extractLsb',
     BitVec.getLsbD_add, BitVec.carry_succ, Bool.atLeastTwo] at *
   all_goals
     simp (config := { maxSteps := 1000000, failIfUnchanged := false }) only [↓ iteEq, ↓ decEq, ne_eq, eqH, andH, orH, notH, iffH, impH, andB, orB, xorB, bneB,
       beqB, notB, iteB, decideB] at *
     prove_bits))
end Tower.Bits
