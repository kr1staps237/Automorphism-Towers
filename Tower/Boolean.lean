import Lean

/-! A proof-producing decision procedure for small Boolean expressions.
    Each internal node records a Boolean test and its two branches. The
    normalizer constructs equalities using Shannon expansion; every step is
    checked by Lean's kernel, including when replayed outside the elaborator. -/
namespace Tower.Bits

def mux (a b c : Bool) := bif a then b else c
def Holds (a : Bool) := a = true

theorem eqH (a b : Bool) : (a = b) ↔ Holds (mux a b (mux b false true)) := by
  cases a <;> cases b <;> simp [mux, Holds]
theorem andH (a b : Bool) : (Holds a ∧ Holds b) ↔ Holds (mux a b false) := by
  cases a <;> simp [mux, Holds]
theorem orH (a b : Bool) : (Holds a ∨ Holds b) ↔ Holds (mux a true b) := by
  cases a <;> simp [mux, Holds]
theorem notH (a : Bool) : ¬ Holds a ↔ Holds (mux a false true) := by
  cases a <;> simp [mux, Holds]
theorem iffH (a b : Bool) : (Holds a ↔ Holds b) ↔ Holds (mux a b (mux b false true)) := by
  cases a <;> cases b <;> simp [mux, Holds]
theorem impH (a b : Bool) : (Holds a → Holds b) ↔ Holds (mux a b true) := by
  cases a <;> simp [mux, Holds]
theorem andB (a b : Bool) : (a && b) = mux a b false := by cases a <;> rfl
theorem orB (a b : Bool) : (a || b) = mux a true b := by cases a <;> rfl
theorem xorB (a b : Bool) : (a ^^ b) = mux a (mux b false true) b := by cases a <;> cases b <;> rfl
theorem bneB (a b : Bool) : (a != b) = mux a (mux b false true) b := by cases a <;> cases b <;> rfl
theorem beqB (a b : Bool) : (a == b) = mux a b (mux b false true) := by cases a <;> cases b <;> rfl
theorem notB (a : Bool) : (!a) = mux a false true := by cases a <;> rfl
theorem iteB (a b c : Bool) [Decidable (Holds a)] : (if Holds a then b else c) = mux a b c := by
  cases a <;> simp [Holds, mux]
theorem decideB (a : Bool) [Decidable (Holds a)] : decide (Holds a) = a := by
  cases a <;> simp [Holds]
theorem same (a x : Bool) : mux a x x = x := by cases a <;> rfl
theorem leaf (x : Bool) : x = mux x true false := by cases x <;> rfl
theorem combine (a b c x y z t : Bool) (ha : a = x) (hb : b = y) (hc : c = z)
    (h : mux x y z = t) : mux a b c = t := by rw [ha, hb, hc, h]
theorem branch (i x y z a b c d e f t u : Bool)
    (hx : mux i a b = x) (hy : mux i c d = y) (hz : mux i e f = z)
    (ht : mux a c e = t) (hu : mux b d f = u) : mux x y z = mux i t u := by
  rw [← hx, ← hy, ← hz, ← ht, ← hu]; cases i <;> rfl
theorem useHyp (a b : Bool) (h : Holds a) (p : Holds (mux a b true)) : Holds b :=
  (impH a b).mpr p h

open Lean Meta Elab Tactic
namespace Diagram
abbrev Result := Expr × Expr
structure State where
  cache : Std.HashMap Expr Result := {}
  normalized : Std.HashMap Expr Result := {}
  order : Std.HashMap Expr Nat := {}
abbrev M := StateRefT State MetaM
def tt := mkConst ``Bool.true
def ff := mkConst ``Bool.false
def node (i x y : Expr) := mkApp3 (mkConst ``mux) i x y
def top (x : Expr) := x.appFn!.appFn!.appArg!
def splitAt (i x : Expr) : MetaM (Expr × Expr × Expr) := do
  if x.isAppOfArity ``mux 3 && top x == i then
    return (x.appFn!.appArg!, x.appArg!, ← mkEqRefl x)
  return (x, x, mkApp2 (mkConst ``same) i x)

/-- Compute a reduced decision diagram for a conditional on normalized inputs.
The result pairs each diagram with a proof of equality to its input. -/
partial def applyMux (x y z : Expr) : M Result := do
  if (← get).cache.size > 40000 then throwError "diagram exceeds 40000 nodes"
  let key := node x y z
  if x == tt then return (y, ← mkEqRefl y)
  if x == ff then return (z, ← mkEqRefl z)
  if y == z then return (y, mkApp2 (mkConst ``same) x y)
  if let some p := (← get).cache[key]? then return p
  let order := (← get).order
  let mut i := top x
  for a in [y,z] do
    if a.isAppOfArity ``mux 3 && order[top a]! < order[i]! then i := top a
  let (a,b,hx) ← splitAt i x
  let (c,d,hy) ← splitAt i y
  let (e,f,hz) ← splitAt i z
  let (t,ht) ← applyMux a c e
  let (u,hu) ← applyMux b d f
  let h := mkAppN (mkConst ``branch) #[i,x,y,z,a,b,c,d,e,f,t,u,hx,hy,hz,ht,hu]
  let r ← if t == u then pure (t, ← mkEqTrans h (mkApp2 (mkConst ``same) i t)) else pure (node i t u,h)
  modify fun s => {s with cache := s.cache.insert key r}
  return r

/-- Unrecognized expressions are atoms. Equal atoms share a test, with the
kernel checking definitional equality. -/
partial def norm (v : Expr) : M Result := do
  let v := v.consumeMData
  if v == tt || v == ff then return (v, ← mkEqRefl v)
  if let some p := (← get).normalized[v]? then return p
  if !v.isAppOfArity ``mux 3 then
    if !v.hasFVar then
      if ← isDefEq v tt then return (tt, ← mkEqRefl tt)
      if ← isDefEq v ff then return (ff, ← mkEqRefl ff)
    if (← get).order.contains v then
      return (node v tt ff, mkApp (mkConst ``leaf) v)
    for (a,_) in (← get).order do
      if ← withReducible <| isDefEq a v then return (node a tt ff, mkApp (mkConst ``leaf) a)
    modify fun s => {s with order := s.order.insertIfNew v s.order.size}
    return (node v tt ff, mkApp (mkConst ``leaf) v)
  let a := top v
  let b := v.appFn!.appArg!
  let c := v.appArg!
  let (x,hx) ← norm a
  let (y,hy) ← norm b
  let (z,hz) ← norm c
  let (t,h) ← applyMux x y z
  let r := (t,mkAppN (mkConst ``combine) #[a,b,c,x,y,z,t,hx,hy,hz,h])
  modify fun s => {s with normalized := s.normalized.insert v r}
  return r

elab "prove_bits" : tactic => withMainContext do
  let g ← getMainGoal
  let target := (← instantiateMVars (← g.getType)).consumeMData
  unless target.getAppFn.consumeMData.isConstOf ``Holds do throwError "expected Boolean formula: {target}"
  let mut f := target.appArg!
  let mut hyps := #[]
  for decl in ← getLCtx do
    if decl.type.consumeMData.getAppFn.consumeMData.isConstOf ``Holds then
      let a := decl.type.consumeMData.appArg!
      hyps := hyps.push (mkApp3 (mkConst ``useHyp) a f decl.toExpr)
      f := node a f tt
  let ((r,pr),s) ← (norm f).run {}
  unless r == tt do
    for (a,_) in s.order do logInfo m!"atom: {toString (← ppExpr a) |>.take 90}"
    throwError "nonconstant diagram ({s.cache.size} nodes)"
  let mut proof := pr
  for h in hyps.reverse do proof := mkApp h proof
  g.assign proof
  replaceMainGoal []

end Diagram
end Tower.Bits
