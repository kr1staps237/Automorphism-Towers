import Tower.Link
import Tower.Recurrence
import Tower.NextQ

/-!
# Passage from marked stabilizers to iterated automorphisms

This argument avoids making noncanonical choices of basis in the space
of crossed maps. Its identification is forced by the two injections.
-/
noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct
open Tower.Iteration Tower.Extend

def pairOfRange {A B C D : Type} [Group A] [Group B] [CommGroup C] [CommGroup D]
    {d : Datum A C} {e : Datum B D} (hd : Function.Injective d.j)
    (he : Function.Injective e.j) (η : A ≃* B)
    (h : ∀ x, x ∈ d.j.range ↔ η x ∈ e.j.range) : Pair d e := by
  have ex : ∀ c, ∃ z, e.j z = η (d.j c) := fun c => (h _).mp ⟨c,rfl⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro c c' eq
    exact hd (η.injective (by rw [← hf, eq, hf]))
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := η.surjective (e.j z)
    obtain ⟨c,rfl⟩ := (h _).mpr ⟨z,hx.symm⟩
    exact ⟨c,he ((hf c).trans hx)⟩
  let t : C ≃* D :=
    { toEquiv := Equiv.ofBijective f ⟨inj,surj⟩
      map_mul' := fun c c' => he (show e.j (f (c*c')) = e.j (f c * f c') by
        rw [hf,map_mul,map_mul,map_mul,hf,hf]) }
  refine ⟨η,t,fun c => (hf c).symm,?_⟩
  intro a c
  apply he
  change e.j (f (d.ρ a c)) = e.j (e.ρ (η a) (f c))
  rw [hf,e.equiv,hf,d.equiv,map_mul,map_mul,map_inv]

theorem copies_ge (i : ℕ) : 4 ≤ copies i := by
  cases i <;> simp [copies]

theorem dim_ge (i : ℕ) : 4 ≤ Fintype.card (Fin (dim i)) := by
  rw [Fintype.card_fin]
  cases i with
  | zero => exact le_rfl
  | succ i => exact copies_ge i

variable {Y H Q R : Type} [Group Y] [CommGroup H] [Group Q] [CommGroup R]
  {q : Datum Q R} {z : R} {y : Datum Y H} {e : ℕ}

local instance finiteSDP {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    {φ : B →* MulAut A} : Finite (A ⋊[φ] B) :=
  Finite.of_equiv (A × B) SemidirectProduct.equivProd.symm

variable [Finite Q] [Finite R]

def Valid.block (a : Valid q z) (m : ℕ) : Block m where
  Γ := Total (Fin (dim m)) q
  σ := onTotal _ q
  input := Marked.input q z (copies m) a.inj a.nez a.cent a.comm (dim_ge m) (copies_ge m)
  linear := mat q
  inj := mat_injective q

def Link.advance {m : ℕ} (l : Link q z y (extra m)) (a : Valid q z) :
    F4 (a.block m).H ≃*
      Graph.H (copies (m+1)) (onTotal (Fin (dim (m+1))) (nextQ y (Fin (dim m)))) := by
  let d := (a.block m).input
  let q' := nextQ y (Fin (dim m))
  have hj' : Function.Injective (extended q' (extra m)).j := by
    intro x x' he
    exact Prod.ext (jQ_inj y _ (congrArg Prod.fst he)) (congrArg (@Prod.snd (Qnext y (Fin (dim m))) (E (extra m))) he)
  let p : Pair (Model.datum d.data Model.expV) (extended q' (extra m)) := by
    apply pairOfRange (Model.mark_injective d.data) hj' (l.middleIso a (dim_ge m))
    intro x
    have hh := l.marked_criterion a (dim_ge m) (copies m) x
    refine hh.trans ?_
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨(r,(l.middleIso a (dim_ge m) x).2),Prod.ext hr rfl⟩
    · rintro ⟨r,hr⟩
      exact ⟨r.1,congrArg Prod.fst hr⟩
  exact Extend.step q' d p
end Tower.Aux
end
