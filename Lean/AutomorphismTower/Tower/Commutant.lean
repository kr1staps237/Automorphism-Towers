import Tower.Variable
import Tower.Linear

/-!
# The endomorphisms of a power of the extended natural module

We evaluate one coordinate at a time. Each component of an equivariant
row is either the zero homomorphism or the identity. Evaluation on the
fixed nonzero vector distinguishes these two possibilities. We apply the
same argument to the inverse of an equivariant automorphism to produce
the matrix inverse over the binary field.
-/

namespace Tower.Commutant
open Cohom Graph Linear Shear Variable

variable {ι G : Type} {n : ℕ}

/-- The chosen vector also detects rows when the action is unspecified. -/
private theorem b_ne_one : (b : V ι) ≠ 1 := by
  intro h
  exact one_ne_zero (congrArg (fun v : V ι => v.toAdd.2) h)

theorem dot_put {C : Type} [CommGroup C] (l : Vec (Fin n)) (i : Fin n) (v : C) :
    dot l (put i v) = mask (l i) v := by
  unfold dot
  rw [Fintype.prod_eq_single i, put_self]
  intro j h
  simp [put_ne h, mask]

private theorem binary (a : F) : a = 0 ∨ a = 1 := by revert a; decide

theorem row_inj {l r : Vec (Fin n)}
    (h : ∀ x : Fin n → V ι, dot l x = dot r x) : l = r := by
  funext i
  have he := h (put i b)
  rw [dot_put, dot_put] at he
  rcases binary (l i) with hl|hl <;> rcases binary (r i) with hr|hr <;>
    simp [mask, hl, hr, b_ne_one, Ne.symm b_ne_one] at he ⊢

private theorem mat_inj {m p : Matrix (Fin n) (Fin n) F}
    (h : ∀ x : Fin n → V ι, applyMat m x = applyMat p x) : m = p := by
  apply Matrix.ext
  intro i j
  exact congrFun (row_inj (ι := ι) (l := m i) (r := p i)
    (fun x => congrFun (h x) i)) j

theorem matrix_inj (hV : ∀ v : V ι, v * v = 1) :
    Function.Injective (tensor (ι := Fin n) hV) := by
  intro k r h
  apply Units.ext
  exact mat_inj (ι := ι) (fun x => DFunLike.congr_fun h x)

private theorem prod_put (x : Fin n → V ι) : (∏ i, put i (x i)) = x := by
  funext j
  rw [Fintype.prod_apply, Fintype.prod_eq_single j, put_self]
  intro i hi
  exact put_ne (Ne.symm hi) _

variable [Group G] {σ : G →* MulAut (V ι)}

private theorem put_diag (g : G) (j : Fin n) (v : V ι) :
    put j (σ g v) = diagonal n σ g (put j v) := by
  funext i
  change put j (σ g v) i = σ g (put j v i)
  by_cases h : i = j
  · subst i; rw [put_self, put_self]
  · rw [put_ne h, put_ne h, map_one]

variable [DecidableEq ι] [Fintype ι]

/-- Every equivariant row is a binary row. -/
theorem row_exists (d : Input n σ) (w : rows (diagonal n σ) σ) :
    ∃ l : Vec (Fin n), ∀ x, w.val x = dot l x := by
  have hw : ∀ g x, w.val (diagonal n σ g x) = σ g (w.val x) := w.property
  have coord (i : Fin n) : ∃ c : F, ∀ v, w.val (put i v) = mask c v := by
    let f := w.val.comp (put i)
    have hf (g : G) (v : V ι) : f (σ g v) = σ g (f v) := by
      change w.val (put i (σ g v)) = σ g (w.val (put i v))
      rw [put_diag, hw]
    rcases scalar_mul d.hd d.act f hf with hz | ho
    · exact ⟨0, fun v => (hz v).trans (by simp [mask])⟩
    · exact ⟨1, fun v => (ho v).trans (by simp [mask])⟩
  refine ⟨fun i => (coord i).choose, fun x => ?_⟩
  conv => lhs; rw [← prod_put x, map_prod]
  exact Finset.prod_congr rfl (fun i _ => (coord i).choose_spec (x i))

private theorem end_exists (d : Input n σ) (a : MulAut (Fin n → V ι))
    (ha : ∀ g x, a (diagonal n σ g x) = diagonal n σ g (a x)) :
    ∃ m : Matrix (Fin n) (Fin n) F, ∀ x, a x = applyMat m x := by
  let w (i : Fin n) : rows (diagonal n σ) σ :=
    ⟨(Pi.evalMonoidHom (fun _ : Fin n => V ι) i).comp a.toMonoidHom,
      fun g x => congrFun (ha g x) i⟩
  refine ⟨Matrix.of (fun i => (row_exists d (w i)).choose), fun x => ?_⟩
  exact funext fun i => (row_exists d (w i)).choose_spec x

/-- The full commutant in the automorphism group consists of tensor actions
of invertible binary matrices. -/
theorem matrix_exists (d : Input n σ) (hV : ∀ v : V ι, v * v = 1)
    (a : MulAut (Fin n → V ι))
    (ha : ∀ g x, a (diagonal n σ g x) = diagonal n σ g (a x)) :
    ∃ k : G₂ (Fin n), a = tensor hV k := by
  have ha' (g : G) (x : Fin n → V ι) :
      a.symm (diagonal n σ g x) = diagonal n σ g (a.symm x) := by
    apply a.injective
    rw [a.apply_symm_apply, ha, a.apply_symm_apply]
  obtain ⟨m, hm⟩ := end_exists d a ha
  obtain ⟨p, hp⟩ := end_exists d a.symm ha'
  have hmp : m * p = 1 := by
    apply mat_inj (ι := ι)
    intro x
    rw [applyMat_comp hV, ← hp, ← hm, a.apply_symm_apply, applyMat_one]
  have hpm : p * m = 1 := by
    apply mat_inj (ι := ι)
    intro x
    rw [applyMat_comp hV, ← hm, ← hp, a.symm_apply_apply, applyMat_one]
  exact ⟨⟨m, p, hmp, hpm⟩, MulEquiv.ext hm⟩

end Tower.Commutant
