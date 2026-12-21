import Tower.Divergence
import Tower.LagSplit
import Tower.Conjugation

/-!
# The two-step centralization property and the first two limit cardinalities

We compare the actual full automorphism tower with the coordinate groups
by their conjugation maps. The general linear subgroup in each odd stage
centralizes the image from two steps earlier. We use its pullback to the
actual tower to obtain continuum many automorphisms of the first limit.
-/
noncomputable section
namespace Tower.Lag

open Iteration Construction Cohom Aux SemidirectProduct Subgroup

section General

/-- The raw tower. Each successor is the full automorphism group. -/
abbrev raw (Y : Type) [Group Y] [Finite Y] (m : ℕ) := (tower Y m).obj

/-- Successive terms of the raw tower agree by definition. -/
def canonical (Y : Type) [Group Y] [Finite Y] (m : ℕ) :
    raw Y (m+1) ≃* MulAut (raw Y m) :=
  MulEquiv.refl (MulAut (raw Y m))

theorem two_steps {G : ℕ → Type} [∀ m, Group (G m)]
    (e : ∀ m, G (m+1) ≃* MulAut (G m)) (m : ℕ) (x : G m) :
    Limit.transition e m (m+2) (by omega) x =
      Limit.step e (m+1) (Limit.step e m x) := by
  change Nat.leRecOn (motive := G) (show m ≤ m+2 by omega) (fun {k} => Limit.step e k) x = _
  rw [Nat.leRecOn_succ (Nat.le_succ m), Nat.leRecOn_succ']

private theorem transport_inner {A B : Type} [Group A] [Group B] (a : A ≃* B) (x : A) :
    transportAut a (MulAut.conj x) = MulAut.conj (a x) := by
  apply MulEquiv.ext
  intro b
  change a (x * a.symm b * x⁻¹) = a x * b * (a x)⁻¹
  rw [map_mul, map_mul, map_inv, a.apply_symm_apply]

variable {J K A : Type} [Group J] [Group K] [Group A]
  (s : Start J K A) (r : Recurrence A)
  [Finite J] [Finite A]

/-- The chosen identifications carry the conjugation homomorphisms of
the original groups to precisely those of the coordinate groups. -/
theorem transport_step (m : ℕ) (x : raw (J × A) m) :
    identify s r (m+1) (Limit.step (canonical (J × A)) m x) =
      Limit.step (Iteration.step s r) m (identify s r m x) := by
  change (Iteration.step s r m).symm (transportAut (identify s r m) (MulAut.conj x)) =
    (Iteration.step s r m).symm (MulAut.conj (identify s r m x))
  rw [transport_inner]

theorem transport_two (m : ℕ) (x : raw (J × A) m) :
    identify s r (m+2) (Limit.transition (canonical (J × A)) m (m+2) (by omega) x) =
      Limit.step (Iteration.step s r) (m+1)
        (Limit.step (Iteration.step s r) m (identify s r m x)) := by
  rw [two_steps, transport_step, transport_step]

/-- The general linear factor of the variable group in stage i+1. -/
def linear (J K : Type) [Group J] [Group K] (r : Recurrence A) (i : ℕ) :
    G₂ (Fin (dim i)) →* stage J K r (i+1) :=
  (MonoidHom.inr K (r.data i).H).comp (inr.comp (r.data i).linear)

omit [Finite J] [Finite A] in
theorem linear_inj (J K : Type) [Group J] [Group K] (i : ℕ) :
    Function.Injective (linear J K r i) := by
  intro a b h
  have h' : (inr ((r.data i).linear a) : (r.data i).H) =
      inr ((r.data i).linear b) := congrArg (@Prod.snd K (r.data i).H) h
  exact (r.data i).inj (inr_injective h')

/-- Pull the matrix factor back to the full automorphism tower. -/
def pull (i : ℕ) : G₂ (Fin (dim i)) →* raw (J × A) (i+1) :=
  (identify s r (i+1)).symm.toMonoidHom.comp (linear J K r i)

theorem pull_inj (i : ℕ) : Function.Injective (pull s r i) :=
  (identify s r (i+1)).symm.injective.comp (linear_inj r J K i)

theorem identify_pull (i : ℕ) (k : G₂ (Fin (dim i))) :
    identify s r (i+1) (pull s r i k) = linear J K r i k :=
  (identify s r (i+1)).apply_symm_apply _

def C (n : ℕ) : Subgroup (raw (J × A) (2*n+1)) := (pull s r (2*n)).range

theorem range_inj (n : ℕ) :
    Function.Injective (pull s r (2*n)).rangeRestrict := by
  intro a b h
  exact pull_inj s r _ (congrArg Subtype.val h)

theorem C_nontrivial (n : ℕ) : Nontrivial (C s r n) := by
  have h : Nat.card Natural.C₂ ≤ Fintype.card (Fin (dim (2*n))) := by
    rw [Nat.card_congr (Multiplicative.toAdd (α := F)), Nat.card_zmod]
    exact le_trans (by decide : 2 ≤ 4) (dim_ge _)
  obtain ⟨f,hf⟩ := Cohom.universal Natural.C₂ h
  exact ((range_inj s r n).comp hf).nontrivial

theorem C_center (n : ℕ) : center (C s r n) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨k,hk⟩ := (pull s r (2*n)).rangeRestrict_surjective x
  have h : k ∈ center (G₂ (Fin (dim (2*n)))) := by
    apply mem_center_iff.mpr
    intro b
    apply range_inj s r n
    rw [map_mul, map_mul, hk]
    exact mem_center_iff.mp hx _
  rw [Cohom.center_eq_bot (dim_ge _), mem_bot] at h
  rw [← hk, h, map_one]; rfl

/-- The only remaining inputs are the two-step commutation identities
in the coordinate groups. -/
theorem lag_of_commutation
    (h : ∀ i (k : G₂ (Fin (dim (i+2)))) (x : stage J K r (i+1)),
      Commute (linear J K r (i+2) k) (Limit.step (Iteration.step s r) (i+2)
        (Limit.step (Iteration.step s r) (i+1) x))) :
    Limit.TwoStepLag (canonical (J × A)) (C s r) := by
  intro n a x
  obtain ⟨k,hk⟩ := a.property
  change Commute (a.val : raw (J × A) (2*n+2+1))
    (Limit.transition (canonical (J × A)) (2*n+1) (2*n+1+2) (by omega) x)
  rw [← hk]
  apply (identify s r (2*n+1+2)).injective
  have hpk : identify s r (2*n+1+2) (pull s r (2*(n+1)) k) =
      linear J K r (2*(n+1)) k := identify_pull s r _ k
  rw [map_mul, map_mul, hpk, transport_two]
  exact (h (2*n) k (identify s r (2*n+1) x)).eq

end General

section RecoverStep
open Extend

variable {Y H Q R : Type} [Group Y] [CommGroup H] [Group Q] [CommGroup R]
  {q : Datum Q R} {z : R} {y : Datum Y H} [Finite Q] [Finite R]

/-- Expose the pair used to construct the successor equivalence. -/
theorem advance_pair {m : ℕ} (l : Link q z y (extra m)) (a : Valid q z) :
    ∃ p : Pair (Model.datum (a.block m).input.data Model.expV)
      (extended (nextQ y (Fin (dim m))) (extra m)),
    l.advance a = Extend.step (nextQ y (Fin (dim m))) (a.block m).input p := by
  unfold Link.advance
  exact ⟨_,rfl⟩

end RecoverStep

section Actual
open Affine Proof

/-- The usual direct limit of the raw tower under conjugation. -/
abbrev Gω := Limit.Omega (canonical G₀)

/-- This conclusion uses only universality at finite stages. -/
theorem first_limit :
    Countable Gω ∧ Infinite Gω ∧
    (∀ S : Set Gω, S.Finite → Finite (Subgroup.closure S)) ∧
    (∀ (A : Type) [Group A] [Finite A], ∃ f : A →* Gω, Function.Injective f) := by
  apply Limit.first_limit
  intro A _ _
  exact ⟨Nat.card A+1, Proof.embeds A (Nat.card A) le_rfl⟩

end Actual

section Specialization
open Proof Affine Extend

/-- The inner image of a variable group has only a central translation
part at the next stage. -/
theorem variable_image (m : ℕ) (x : (recurrence.data m).H) :
    ∃ (g : (recurrence.data (m+1)).Γ) (z : (recurrence.data (m+1)).H),
      z ∈ center _ ∧ recurrence.next m (inr (MulAut.conj x)) = inr g * z := by
  obtain ⟨p,hp⟩ := advance_pair (states m).link (states m).valid
  have h := step_image (nextQ (states m).y (Fin (dim m)))
    ((states m).valid.block m).input p x
  rw [← hp] at h
  exact h

/-- The linear group in the new stage commutes with the image of the
previous Γ. -/
theorem variable_commutes (m : ℕ) (k : G₂ (Fin (dim (m+1)))) (g : (recurrence.data m).Γ) :
    Commute (inr ((recurrence.data (m+1)).linear k))
      (recurrence.next m (inr (MulAut.conj (inr g)))) := by
  obtain ⟨p,hp⟩ := advance_pair (states m).link (states m).valid
  have h := step_commute (nextQ (states m).y (Fin (dim m)))
    ((states m).valid.block m).input p g k
  rw [← hp] at h
  exact h

/-- The two-step commutation identity for the original tower. -/
theorem lag : Limit.TwoStepLag (canonical G₀) (C Affine.start recurrence) := by
  apply lag_of_commutation
  intro i k x
  exact LagSplit.commutes Affine.start recurrence i k
    (variable_image i) (variable_commutes (i+1) k) x

/-- For the given finite starting group, the successor of the first
limit has the cardinality of the continuum. -/
theorem continuum : Nonempty (MulAut Gω ≃ Set ℕ) := by
  let : ∀ n, Nontrivial (C Affine.start recurrence n) := C_nontrivial Affine.start recurrence
  exact Limit.successor_first_limit (canonical G₀) (C Affine.start recurrence)
    (C_center Affine.start recurrence) lag

end Specialization
end Tower.Lag
end
