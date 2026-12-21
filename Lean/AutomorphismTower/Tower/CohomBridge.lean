import Tower.Cohom
import Tower.Graph
import Tower.Shears

/-!
# The fixed line and vanishing of the restriction of crossed maps

Suppose the acting group fixes the distinguished element, acts by all linear
substitutions and includes the coordinate shears. We obtain the socle and
endomorphism properties used in the graph argument. The cocycle calculation
only requires that the embedded fixed element be a commutator in the action
kernel, as happens in both the initial and the inductive marked pairs.
-/

namespace Tower.Cohom
open Multiplicative

abbrev V (ι : Type) := Multiplicative (B ι)
def b {ι : Type} : V ι := ofAdd (line 1)

variable {ι G : Type} [DecidableEq ι] [Fintype ι] [Group G] {σ : G →* MulAut (V ι)}

structure ActionHyp (σ : G →* MulAut (V ι)) : Prop where
  fixes : ∀ g, σ g b = b
  shears : ∀ i, ∃ g, ∀ x, σ g (ofAdd x) = ofAdd (shear i x)
  changes : ∀ k, ∃ g, ∀ x, σ g (ofAdd x) = ofAdd (linear k x)

/-- The representation hypotheses imply the exact socle condition of the graph proof. -/
theorem socle (h : ActionHyp σ) : Tower.Graph.Socle σ b where
  nonzero := by
    intro h1
    exact one_ne_zero (congrArg (fun x : V ι => (toAdd x).2) h1)
  fixed := h.fixes
  unique := by
    intro v hv
    have he : toAdd v = line (toAdd v).2 := by
      apply (shear_fixed _).mp
      intro i
      obtain ⟨g,hg⟩ := h.shears i
      exact ofAdd.injective ((hg (toAdd v)).symm.trans (hv g))
    have binary : ∀ c : F, c = 0 ∨ c = 1 := by decide
    rcases binary (toAdd v).2 with hz|ho
    · rw [hz] at he
      exact Or.inl (toAdd.injective he)
    · rw [ho] at he
      exact Or.inr (toAdd.injective he)
  minimal := by
    intro S hs hn
    apply invariant_line (Subgroup.toAddSubgroup' S) _ hn
    intro i x hx
    obtain ⟨g,hg⟩ := h.shears i
    change ofAdd (shear i x) ∈ S
    rw [← hg]
    exact hs g (ofAdd x) hx

/-- In any such action a commuting endomorphism is trivial or the identity. -/
theorem scalar_mul (hd : 4 ≤ Fintype.card ι) (h : ActionHyp σ) (f : V ι →* V ι)
    (hf : ∀ g x, f (σ g x) = σ g (f x)) : (∀ x, f x = 1) ∨ (∀ x, f x = x) := by
  let a : B ι →+ B ι :=
    { toFun x := toAdd (f (ofAdd x))
      map_zero' := map_one f
      map_add' := map_mul f }
  have comm (u : B ι → B ι) (hu : ∃ g, ∀ x, σ g (ofAdd x) = ofAdd (u x)) (x : B ι) :
      a (u x) = u (a x) := by
    obtain ⟨g,hg⟩ := hu
    apply ofAdd.injective
    change f (ofAdd (u x)) = ofAdd (u (a x))
    rw [← hg, ← hg, hf]
    rfl
  exact end_extension hd a (fun k => comm _ (h.changes k)) (fun i => comm _ (h.shears i))

variable {A : Type} [CommGroup A] {ρ : G →* MulAut A}

/-- The image of the fixed vector is a commutator in the action kernel. -/
def KernelCommutator (σ : G →* MulAut (V ι)) (i : V ι →* G) : Prop :=
  ∃ x y : G, σ x = 1 ∧ σ y = 1 ∧ x * y = i b * (y * x)

omit [Fintype ι] [DecidableEq ι] in
theorem vanish_line (D : Tower.Shear.Data ρ σ)
    (hz : KernelCommutator σ D.i) (q : G → V ι)
    (hq : ∀ g k, q (g*k) = q g * σ g (q k)) : q (D.i b) = 1 := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hz
  have he := congrArg q hxy
  rw [hq _ (y*x), D.trivialB, hq x y, hq y x, hx, hy, MulAut.one_apply, MulAut.one_apply,
    MulAut.one_apply, mul_comm (q x)] at he
  exact mul_eq_right.mp he.symm

omit [Fintype ι] [DecidableEq ι] in
theorem embedded (D : Tower.Shear.Data ρ σ) (hz : KernelCommutator σ D.i)
    (hc : ∀ y ∈ Subgroup.center G, y = 1 ∨ y = D.i b) :
    Tower.Graph.Embedded σ D.i b :=
  ⟨D.inj, fun g x => (D.equiv g x).symm, D.trivialB, vanish_line D hz, hc⟩

/-- The restriction of any crossed map to the embedded module is zero. -/
theorem restriction_zero (hd : 4 ≤ Fintype.card ι) (h : ActionHyp σ)
    (D : Tower.Shear.Data ρ σ) (hz : KernelCommutator σ D.i)
    (q : G → V ι) (hq : ∀ g k, q (g*k) = q g * σ g (q k)) :
    ∀ v, q (D.i v) = 1 := by
  have q1 : q 1 = 1 := by
    have a := hq 1 1
    simp at a
    exact a
  have qi (v : V ι) (g : G) : q (D.i v * g) = q (D.i v) * q g := by
    rw [hq, D.trivialB, MulAut.one_apply]
  let f : V ι →* V ι :=
    { toFun v := q (D.i v)
      map_one' := by rw [map_one, q1]
      map_mul' v w := by rw [map_mul, qi] }
  have hf : ∀ g v, f (σ g v) = σ g (f v) := by
    intro g v
    change q (D.i (σ g v)) = σ g (q (D.i v))
    apply mul_right_cancel (b := q g)
    rw [← qi, D.equiv, inv_mul_cancel_right, hq, mul_comm]
  rcases scalar_mul hd h f hf with h0|hid
  · exact h0
  exact ((socle h).nonzero ((hid b).symm.trans (vanish_line D hz q hq))).elim

end Tower.Cohom
