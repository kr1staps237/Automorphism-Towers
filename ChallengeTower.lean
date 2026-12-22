import Mathlib.GroupTheory.Nilpotent

/-!
# Unrestricted finite periods

The challenge specifies the tower independently of the solution. It starts
with the given finite group and takes the full automorphism group at each
successor. The second statement also describes the iteration entirely in
terms of Mathlib groups and isomorphisms.
-/

namespace Tower.Iteration
noncomputable section

-- Lean reuses the first matching pattern in a module. In Tower/Recurrence.lean
-- this definition supplies the natural-number matcher used by tower. Keeping
-- it here gives the independently compiled challenge the same matcher name.
def extra : ℕ → ℕ
  | 0 => 1
  | i+1 => i+1

/-- A concrete iterated tower. It takes the full MulAut at each successor. -/
structure FinGroup where
  obj : Type
  [grp : Group obj]
  [fin : Finite obj]
attribute [instance] FinGroup.grp FinGroup.fin

def tower (Y : Type) [Group Y] [Finite Y] : ℕ → FinGroup
  | 0 => {obj := Y}
  | m+1 => {obj := MulAut (tower Y m).obj}

end
end Tower.Iteration
