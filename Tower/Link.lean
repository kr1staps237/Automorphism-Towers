import Tower.RecoverMark
import Tower.Next
import Tower.Extend
/-!
# The recurrence from a marked stabilizer

A Link describes the three pieces of data on N_i in the proof of
Proposition 13. It involves automorphisms of Q_i, not of Γ_i or H_i.
-/
noncomputable section
namespace Tower.Aux
open Construction Cohom Linear Extend Subgroup SemidirectProduct Natural
variable {Y H Q R : Type} [Group Y] [CommGroup H] [Group Q] [CommGroup R]
  {q : Datum Q R} {z : R} {y : Datum Y H} {e : ℕ}

/-- Equivariance on R, its inner map, and identification of all central shears. -/
structure Link (q : Datum Q R) (z : R) (y : Datum Y H) (e : ℕ) where
  η : Model.L q.j ≃* ((XGroup × Y) × E e)
  ℓ : R ≃* Coef H
  line : ℓ z = (f,1)
  inner : ∀ c, η (Recover.inner q c) = ((dQ y).j (ℓ c), 1)
  act : ∀ m c, ℓ (m.val.1 c) = (dQ y).ρ (η m).1 (ℓ c)
  shears : ∀ m, (∀ x, m.val.2 x * x⁻¹ ∈ center Q) ↔ (η m).1.1 ∈ XGroup.D ∧ (η m).1.2 = 1

structure Valid (q : Datum Q R) (z : R) : Prop where
  inj : Function.Injective q.j
  nez : z ≠ 1
  cent : ∀ x, x ∈ center Q ↔ x = 1 ∨ x = q.j z
  comm : ∃ a b, a*b = q.j z * (b*a)

namespace Link
variable (l : Link q z y e) (a : Valid q z)
  {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev source (ι : Type) [Fintype ι] [DecidableEq ι] (a : Valid q z) :=
  Total ι (Recover.system q a.inj).datum

def split (ι : Type) [Fintype ι] [DecidableEq ι] (l : Link q z y e) (a : Valid q z) :
    source ι a ≃* (Qnext y ι × E e) where
  toFun x := (⟨⟨fun j => l.ℓ (x.left.left j), (l.η x.left.right).1⟩,x.right⟩, (l.η x.left.right).2)
  invFun x := ⟨⟨fun j => l.ℓ.symm (x.1.left.left j), l.η.symm (x.1.left.right,x.2)⟩, x.1.right⟩
  left_inv x := by
    refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl
    · exact funext fun _ => l.ℓ.symm_apply_apply _
    · exact l.η.symm_apply_apply _
  right_inv x := by
    refine Prod.ext (SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl) ?_
    · exact funext fun _ => l.ℓ.apply_symm_apply _
    · exact congrArg Prod.fst (l.η.apply_symm_apply _)
    · exact congrArg (@Prod.snd (XGroup × Y) (E e)) (l.η.apply_symm_apply (x.1.left.right,x.2))
  map_mul' x w := by
    let d := (Recover.system q a.inj).datum
    let v : ι → Coef H := fun j => l.ℓ (w.left.left j)
    have hv : (fun j => l.ℓ (tensor d.exp x.right.right w.left.left j)) =
        tensor (dQ y).exp x.right.right v :=
      tensor_natural d.exp (dQ y).exp l.ℓ.toMonoidHom x.right.right w.left.left
    have hm : l.η (x*w).left.right =
        l.η x.left.right * (((dQ y).j (dot x.right.left.toAdd (tensor (dQ y).exp x.right.right v)),1)
          * l.η w.left.right) := by
      rw [mul_mid,map_mul,map_mul]
      have hh := dot_natural l.ℓ.toMonoidHom x.right.left.toAdd (tensor d.exp x.right.right w.left.left)
      change l.ℓ _ = dot _ (fun j => l.ℓ _) at hh
      rw [hv] at hh
      rw [← hh,← l.inner]; rfl
    refine Prod.ext (SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl) ?_
    · funext j
      change l.ℓ ((x*w).left.left j) = _
      rw [mul_vec,Pi.mul_apply, map_mul]
      exact congrArg (l.ℓ (x.left.left j) * ·)
        ((l.act x.left.right _).trans (congrArg ((dQ y).ρ (l.η x.left.right).1) (congrFun hv j)))
    · exact congrArg Prod.fst hm
    · exact (congrArg Prod.snd hm).trans (by simp)

theorem fiber (x : R) :
    (x = 1 ∨ x = z) ↔ ∃ t : C₂, l.ℓ x = lineCoeffs H t := by
  constructor
  · rintro (rfl|rfl)
    · exact ⟨1,map_one l.ℓ⟩
    · exact ⟨bit,l.line⟩
  · rintro ⟨t,ht⟩
    rcases cases₂ t with rfl | rfl
    · exact Or.inl (l.ℓ.injective (ht.trans (map_one l.ℓ).symm))
    · exact Or.inr (l.ℓ.injective (ht.trans l.line.symm))

theorem split_criterion (x : source ι a) :
    (x.right = 1 ∧ (∀ j, x.left.left j = 1 ∨ x.left.left j = z) ∧
      ∀ m, x.left.right.val.2 m * m⁻¹ ∈ center Q) ↔
    (split ι l a x).1 ∈ (jQ y ι).range := by
  rw [l.shears,← markD_range]
  constructor
  · rintro ⟨hp,hv,⟨u,hu⟩,h1⟩
    choose w hw using fun j => (l.fiber _).mp (hv j)
    exact ⟨(u,w), SemidirectProduct.ext
      (SemidirectProduct.ext (funext fun j => (hw j).symm) (Prod.ext hu h1.symm)) hp.symm⟩
  · rintro ⟨⟨u,v⟩,he⟩
    refine ⟨congrArg SemidirectProduct.right he.symm,?_,⟨u,?_⟩,?_⟩
    · intro j
      exact (l.fiber _).mpr ⟨v j,congrArg (fun w => w.left.left j) he.symm⟩
    · exact congrArg (fun w => w.left.right.1) he
    · exact congrArg (fun w => w.left.right.2) he.symm

section
variable [Finite Q] [Finite R] (hd : 4 ≤ Fintype.card ι)

def middleIso (l : Link q z y e) (a : Valid q z) (hd : 4 ≤ Fintype.card ι) :
    Model.L (Marked.i (ι := ι) q z) ≃* (Qnext y ι × E e) :=
  (Recover.equiv q z a.inj a.nez a.cent hd).symm.trans (split ι l a)

include hd in
omit [Finite R] in
theorem marked_criterion (n : ℕ) (x : Model.L (Marked.i (ι := ι) q z)) :
    x ∈ (Model.mark (Marked.data q z n a.inj a.nez ((a.cent _).mpr (Or.inr rfl)))).range ↔
    (middleIso l a hd x).1 ∈ (jQ y ι).range := by
  obtain ⟨x,rfl⟩ := (Recover.equiv q z a.inj a.nez a.cent hd).surjective x
  have h := RecoverMark.equiv_mark q z a.inj a.cent hd a.nez a.comm n x
  rw [h, l.split_criterion, middleIso, MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
end
end Link
