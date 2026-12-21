import Tower.Recurrence

/-!
# Conjugation under the product splitting

The term contributed by the four copies of the center is trivial for an
inner automorphism. We compute both coordinates of the canonical map
and deduce the two-step lag from two statements about the variable groups.
-/
noncomputable section
namespace Tower.LagSplit
open scoped IsMulCommutative
open Iteration Split Cohom SemidirectProduct

variable {J K A : Type} [Group J] [Group K] [Group A]

/-- Conjugation by (j,a) has no shear component. -/
theorem assemble_inner (C : Coordinates J A) (j : J) (a : A) :
    assemble C (MulAut.conj j, inr (MulAut.conj a)) = MulAut.conj (j,a) := by
  apply MulEquiv.ext
  rintro ⟨x,y⟩
  refine Prod.ext rfl ?_
  change (C.encode 1 x).val * MulAut.conj a y = MulAut.conj a y
  rw [map_one]
  exact one_mul _

theorem split_inner (C : Coordinates J A) (h : RightCharacteristic J A)
    (κ : MulAut J ≃* K) (j : J) (a : A) :
    splitAut C h κ (MulAut.conj (j,a)) = (κ (MulAut.conj j), inr (MulAut.conj a)) := by
  let E := MulEquiv.ofBijective (assemble C)
    ⟨assemble_injective C, assemble_surjective C h⟩
  have he : E.symm (MulAut.conj (j,a)) = (MulAut.conj j, inr (MulAut.conj a)) :=
    E.symm_apply_eq.mpr (assemble_inner C j a).symm
  exact congrArg (κ.prodCongr (MulEquiv.refl (F4 A))) he

theorem fixed_inner {p : Fin 4 → ℕ} (D : FixedFactor p J K)
    (ht : ∀ j, TrivialCore (p j) A) (he : ∀ z : Subgroup.center A, z^2 = 1)
    (j : J) (a : A) :
    D.apply ht he (MulAut.conj (j,a)) = (D.iso (MulAut.conj j), inr (MulAut.conj a)) :=
  split_inner (D.chars.coordinates he)
    (characteristic_of_normal p D.N D.normal D.primary ht D.commuting D.centerless)
    D.iso j a

variable [Finite A] (s : Iteration.Start J K A) (r : Recurrence A)

/-- The initial connecting homomorphism. -/
theorem first (j : J) (a : A) :
    Limit.step (Iteration.step s r) 0 (j,a) =
      (s.first.iso (MulAut.conj j),r.init (inr (MulAut.conj a))) := by
  have he := fixed_inner s.first
    (fun i => trivialCore_of_two_group (s.odd i) s.small) s.exp j a
  exact congrArg (MulEquiv.prodCongr (MulEquiv.refl K) r.init) he

/-- The canonical map in the coordinates of every later stage. -/
theorem later (i : ℕ) (k : K) (a : (r.data i).H) :
    Limit.step (Iteration.step s r) (i+1) (k,a) =
      (s.later.iso (MulAut.conj k), r.next i (inr (MulAut.conj a))) := by
  have he := fixed_inner s.later (fun j => cores s r j i)
    (r.data i).input.center_exponent k a
  exact congrArg (MulEquiv.prodCongr (MulEquiv.refl K) (r.next i)) he

/-- A central factor disappears under the next conjugation map. -/
theorem drop_central {B : Type} [Group B] (x z : B) (hz : z ∈ Subgroup.center B) :
    MulAut.conj (x*z) = MulAut.conj x := by
  rw [← ker_conj, MonoidHom.mem_ker] at hz
  rw [map_mul, hz, mul_one]

/-- The linear subgroup at i+3 centralizes the image of the whole stage
at i+1. The two hypotheses concern only the variable-group calculation. -/
theorem commutes (i : ℕ) (k : G₂ (Fin (dim (i+2))))
    (h : ∀ y : (r.data i).H, ∃ (g : (r.data (i+1)).Γ) (z : (r.data (i+1)).H),
      z ∈ Subgroup.center _ ∧ r.next i (inr (MulAut.conj y)) = inr g * z)
    (h' : ∀ g : (r.data (i+1)).Γ, Commute (inr ((r.data (i+2)).linear k))
      (r.next (i+1) (inr (MulAut.conj (inr g)))))
    (x : Iteration.stage J K r (i+1)) :
    Commute (1, inr ((r.data (i+2)).linear k))
      (Limit.step (Iteration.step s r) (i+2) (Limit.step (Iteration.step s r) (i+1) x)) := by
  change K × (r.data i).H at x
  obtain ⟨u,y⟩ := x
  obtain ⟨g,z,hz,he⟩ := h y
  rw [later s r i u y, later s r (i+1)]
  refine Commute.prod (Commute.one_left _) ?_
  change Commute (inr ((r.data (i+2)).linear k))
    (r.next (i+1) (inr (MulAut.conj (r.next i (inr (MulAut.conj y))))))
  rw [he, drop_central _ z hz]
  exact h' g

end Tower.LagSplit
end
