import Tower.Variable
import Tower.Linear
import Tower.Construction

/-!
# The stabilizer of the embedded module and its representation on cocycles

We record the induced automorphism of B as a coordinate, and prove
that forgetting that coordinate gives precisely the stabilizer.
-/
noncomputable section
namespace Tower.Model
open Shear Cohom Linear
variable {B G : Type} [CommGroup B] [Group G] {i : B →* G}

def L (i : B →* G) : Subgroup (MulAut B × MulAut G) where
  carrier := {p | ∀ x, p.2 (i x) = i (p.1 x)}
  one_mem' _ := rfl
  mul_mem' := by
    intro x y hx hy v
    change x.2 (y.2 (i v)) = i (x.1 (y.1 v))
    rw [hy, hx]
  inv_mem' := by
    intro x hx v
    apply x.2.injective
    change x.2 (x.2.symm (i v)) = x.2 (i (x.1.symm v))
    rw [MulEquiv.apply_symm_apply, hx, MulEquiv.apply_symm_apply]

def stabilizer (i : B →* G) : Subgroup (MulAut G) where
  carrier := {η | ∀ x, η x ∈ i.range ↔ x ∈ i.range}
  one_mem' _ := Iff.rfl
  mul_mem' := by
    intro x y hx hy v
    exact (hx _).trans (hy _)
  inv_mem' := by
    intro x hx v
    exact (hx (x.symm v)).symm.trans (by rw [x.apply_symm_apply])

theorem L_mem (p : L i) (x : G) : p.val.2 x ∈ i.range ↔ x ∈ i.range := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨p.val.1.symm v,p.val.2.injective (by rw [p.property, MulEquiv.apply_symm_apply, hv])⟩
  · rintro ⟨v,rfl⟩
    exact ⟨p.val.1 v,(p.property v).symm⟩

def forget (i : B →* G) : L i →* stabilizer i where
  toFun p := ⟨p.val.2, L_mem p⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem L_ext (hi : Function.Injective i) {p q : L i}
    (h : p.val.2 = q.val.2) : p = q := by
  apply Subtype.ext
  refine Prod.ext (MulEquiv.ext fun x => hi ?_) h
  rw [← p.property, ← q.property,h]

def restrictEquiv (hi : Function.Injective i) : L i ≃* stabilizer i := by
  apply MulEquiv.ofBijective (forget i)
  constructor
  · intro p q h
    exact L_ext hi (congrArg Subtype.val h)
  · intro η
    have mem (x : B) : ∃ y, i y = η.val (i x) :=
      (η.property _).mpr ⟨x,rfl⟩
    choose f hf using mem
    have surj : Function.Surjective f := by
      intro y
      have h : η.val.symm (i y) ∈ i.range :=
        (η.property _).mp (by rw [MulEquiv.apply_symm_apply]; exact ⟨y,rfl⟩)
      obtain ⟨x,hx⟩ := h
      exact ⟨x, hi (by rw [hf,hx,MulEquiv.apply_symm_apply])⟩
    have inj : Function.Injective f := by
      intro x y h
      exact hi (η.val.injective (by rw [← hf, ← hf, h]))
    let e : MulAut B := {
      toEquiv := Equiv.ofBijective f ⟨inj,surj⟩
      map_mul' := by
        intro x y
        apply hi
        change i (f (x*y)) = i (f x * f y)
        rw [hf,map_mul,map_mul,map_mul,hf,hf] }
    exact ⟨⟨(e,η.val),fun v => (hf v).symm⟩,rfl⟩

variable {A : Type} [CommGroup A] {ρ : G →* MulAut A} {σ : G →* MulAut B}
variable (D : Data ρ σ)

theorem equivariant (p : L D.i) (g : G) (x : B) :
    p.val.1 (σ g x) = σ (p.val.2 g) (p.val.1 x) := by
  apply D.inj
  rw [← p.property,D.equiv,D.equiv,map_mul,map_mul,map_inv,p.property]

abbrev T (σ : G →* MulAut B) (i : B →* G) := cocycles σ i

def move (p : L D.i) (q : T σ D.i) : T σ D.i := by
  refine ⟨fun g => p.val.1 (q.val (p.val.2.symm g)),?_,?_⟩
  · intro g h
    dsimp only
    rw [map_mul,q.property.1,map_mul,equivariant D,p.val.2.apply_symm_apply]
  · intro x
    dsimp only
    rw [show p.val.2.symm (D.i x) = D.i (p.val.1.symm x) from
      (p⁻¹ : L D.i).property x, q.property.2,map_one]

def action : L D.i →* MulAut (T σ D.i) where
  toFun p := {
    toFun := move D p
    invFun := move D p⁻¹
    left_inv := by
      intro q
      apply Subtype.ext
      funext g
      change p.val.1.symm (p.val.1 (q.val (p.val.2.symm (p.val.2 g)))) = q.val g
      simp
    right_inv := by
      intro q
      apply Subtype.ext
      funext g
      change p.val.1 (p.val.1.symm (q.val (p.val.2 (p.val.2.symm g)))) = q.val g
      simp
    map_mul' := by
      intro q r
      exact Subtype.ext (funext fun _ => map_mul _ _ _) }
  map_one' := rfl
  map_mul' _ _ := rfl

def mark : T σ D.i →* L D.i where
  toFun q := ⟨(1,theta D q),theta_i D q⟩
  map_one' := by apply L_ext D.inj; exact map_one (theta D)
  map_mul' _ _ := by apply L_ext D.inj; exact map_mul (theta D) _ _

theorem mark_injective : Function.Injective (mark D) := by
  intro p q h
  apply theta_inj D
  exact congrArg (fun l => l.val.2) h

theorem mark_equiv (p : L D.i) (q : T σ D.i) :
    mark D (action D p q) = p * mark D q * p⁻¹ := by
  apply L_ext D.inj
  apply MulEquiv.ext
  intro x
  change D.i (p.val.1 (q.val (p.val.2.symm x))) * x =
    p.val.2 (D.i (q.val (p.val.2.symm x)) * p.val.2.symm x)
  rw [map_mul,p.property,MulEquiv.apply_symm_apply]

theorem mark_trivial (q : T σ D.i) : action D (mark D q) = 1 := by
  apply MulEquiv.ext
  intro r
  apply mark_injective D
  rw [mark_equiv, MulAut.one_apply, ← map_mul, mul_comm q r, map_mul, mul_inv_cancel_right]

def datum (hB : ∀ x : B, x*x = 1) : Construction.Datum (L D.i) (T σ D.i) where
  exp := fun q => Subtype.ext (funext fun g => hB (q.val g))
  ρ := action D
  j := mark D
  equiv := mark_equiv D
  trivial := mark_trivial D

theorem expV {ι : Type} (x : V ι) : x*x = 1 := by
  apply Multiplicative.toAdd.injective
  change x.toAdd + x.toAdd = 0
  have hh : (2 : F) = 0 := by decide
  rw [← two_smul F, hh, zero_smul]

end Tower.Model
end
