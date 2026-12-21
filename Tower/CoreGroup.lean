import Tower.SeedGroup
import Mathlib.Data.ZMod.Basic

/-!
# The isomorphism of marked groups for the recurring pair

The incoming group is the binary unitriangular group of degree four.
For its distinguished subgroup D, the automorphisms preserving D form
a direct product of a new copy of the incoming group and a cyclic group
of order two. The equivalence below records the action on D and the
preimage of the central shears.
-/

namespace Tower

/-- Setwise stabilizer of a subgroup, inside the full automorphism group. -/
def autStab {G : Type*} [Group G] (S : Subgroup G) : Subgroup (MulAut G) where
  carrier := {f | ∀ x, f x ∈ S ↔ x ∈ S}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {f g} hf hg x => (hf (g x)).trans (hg x)
  inv_mem' := by
    intro f hf x
    have h := hf (f⁻¹ x)
    rw [MulAut.apply_inv_self] at h
    exact h.symm

theorem mem_autStab {G : Type*} [Group G] {S : Subgroup G} {f : MulAut G} :
    f ∈ autStab S ↔ ∀ x, f x ∈ S ↔ x ∈ S := Iff.rfl

namespace XGroup

abbrev CTwo := Multiplicative (ZMod 2)

def flag (ε : CTwo) : Bool := ε.toAdd == 1

theorem flag_mul (x y : CTwo) : flag (x * y) = (flag x ^^ flag y) := by
  exact (show ∀ x y : ZMod 2, flag (Multiplicative.ofAdd x * Multiplicative.ofAdd y) =
    (flag (Multiplicative.ofAdd x) ^^ flag (Multiplicative.ofAdd y)) from by decide)
      x.toAdd y.toAdd

theorem flag_injective : Function.Injective flag := by
  intro x y h
  exact (show ∀ x y : ZMod 2, flag (Multiplicative.ofAdd x) =
    flag (Multiplicative.ofAdd y) → x = y from by decide) x.toAdd y.toAdd h

theorem flag_surjective : Function.Surjective flag := by
  intro b
  cases b
  · exact ⟨1, by decide⟩
  · exact ⟨Multiplicative.ofAdd 1, by decide⟩

theorem raw_aut (f : MulAut XGroup) : Core.IsAut (fun x => (f ⟨x⟩).val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have h : f (⟨x⟩ * ⟨y⟩) = f ⟨x⟩ * f ⟨y⟩ := map_mul f _ _
    exact congrArg val h
  · intro x y h
    exact congrArg val (f.injective (XGroup.ext h))
  · intro x
    obtain ⟨y, h⟩ := f.surjective ⟨x⟩
    exact ⟨y.val, congrArg val h⟩

theorem preserve_α (f : MulAut XGroup) (x : XGroup) :
    Core.α (f x).val = Core.α x.val :=
  (raw_aut f).preserve_α x.val

def action (x : XGroup) (ε : CTwo) : MulAut XGroup where
  toFun y := ⟨Core.act x.val (flag ε) y.val⟩
  invFun y := ⟨Core.act (Core.inv x.val) (flag ε) y.val⟩
  left_inv y := XGroup.ext (Core.act_inverse x.val (flag ε) y.val)
  right_inv y := by
    apply XGroup.ext
    change Core.act x.val (flag ε) (Core.act (Core.inv x.val) (flag ε) y.val) = y.val
    rw [← Core.act_comp, Core.mul_inv, Bool.xor_self, Core.act_id]
  map_mul' y t := XGroup.ext (Core.act_mul x.val (flag ε) y.val t.val)

/-- The group homomorphism parametrizing the stabilizer. -/
def toStab : XGroup × CTwo →* autStab D where
  toFun p := ⟨action p.1 p.2, fun y => Core.act_preserves p.1.val (flag p.2) y.val⟩
  map_one' := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro y
    exact XGroup.ext (Core.act_id y.val)
  map_mul' p q := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro y
    apply XGroup.ext
    change Core.act (Core.mul p.1.val q.1.val) (flag (p.2 * q.2)) y.val = _
    rw [flag_mul, Core.act_comp]
    rfl

theorem toStab_bijective : Function.Bijective toStab := by
  constructor
  · intro p q h
    have h' : Core.act p.1.val (flag p.2) = Core.act q.1.val (flag q.2) :=
      funext fun y => congrArg (fun r : autStab D => (r.val ⟨y⟩).val) h
    obtain ⟨hx,he⟩ := Core.act_unique _ _ _ _ h'
    exact Prod.ext (XGroup.ext hx) (flag_injective he)
  · intro f
    have h : Core.inD (f.val ⟨24⟩).val :=
      ((mem_autStab.mp f.property) ⟨24⟩).mpr (Or.inr (Or.inl rfl))
    obtain ⟨x,b,hx⟩ := Core.act_exhaustion (raw_aut f.val) h
    obtain ⟨ε,rfl⟩ := flag_surjective b
    refine ⟨(⟨x⟩,ε), ?_⟩
    apply Subtype.ext
    exact MulEquiv.ext fun y => XGroup.ext (congrFun hx y.val)

noncomputable def recurringEquiv : XGroup × CTwo ≃* autStab D :=
  MulEquiv.ofBijective toStab toStab_bijective

theorem recurring_val (x : XGroup) (ε : CTwo) :
    (recurringEquiv (x, ε)).val = action x ε := rfl

def de : XGroup := ⟨24⟩

theorem recurring_z : (recurringEquiv (z, 1)).val = MulAut.conj de := by
  apply MulEquiv.ext
  intro y
  exact XGroup.ext (congrFun Core.act_generators.2.2.2.2 y.val)

theorem recurring_action_D (x : XGroup) (ε : CTwo) :
    (recurringEquiv (x, ε)).val z = z ∧
    (recurringEquiv (x, ε)).val de = de * (if Core.α x.val then z else 1) := by
  have hm := Core.act_D x.val (flag ε)
  refine ⟨XGroup.ext hm.1, XGroup.ext (hm.2.trans ?_)⟩
  cases Core.α x.val <;> rfl

theorem mem_shears_iff (f : MulAut XGroup) :
    f ∈ centralShears XGroup ↔ Core.IsShear (fun x => (f ⟨x⟩).val) := by
  have hz (x : XGroup) : x * z = z * x :=
    Subgroup.mem_center_iff.mp ((mem_center z).mpr (Or.inr rfl)) x
  constructor
  · intro h
    apply Core.shear_of_displacement (raw_aut f)
    intro v
    let x : XGroup := ⟨v⟩
    rcases (mem_center _).mp (mem_centralShears.mp h x) with e|e
    · exact Or.inl (congrArg val (mul_inv_eq_one.mp e))
    · have ex : f x = x * z := (eq_mul_of_mul_inv_eq e).trans (hz x).symm
      exact Or.inr (congrArg val ex)
  · intro h
    apply mem_centralShears.mpr
    intro x
    apply (mem_center _).mpr
    rcases Core.shear_disp h x.val with e|e
    · have hx : f x = x := XGroup.ext e
      exact Or.inl (mul_inv_eq_one.mpr hx)
    · have hx : f x = x * z := XGroup.ext e
      exact Or.inr (by rw [hx, hz, mul_inv_cancel_right])

/-- The full preimage of the shears is D × C₂. -/
theorem recurring_shears (x : XGroup) (ε : CTwo) :
    (recurringEquiv (x, ε)).val ∈ centralShears XGroup ↔ x ∈ D := by
  rw [mem_shears_iff]
  exact Core.act_shear_iff x.val (flag ε)

/-- The entire subgroup of central shears is obtained, including the
assertion that each shear lies in the stabilizer. -/
theorem map_mark :
    (D.prod (⊤ : Subgroup CTwo)).map ((autStab D).subtype.comp recurringEquiv.toMonoidHom) =
      centralShears XGroup := by
  apply Subgroup.ext
  intro f
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨⟨x, ε⟩, hx, rfl⟩
    exact (recurring_shears x ε).mpr hx.1
  · intro hf
    obtain ⟨x,b,hx,hf'⟩ := Core.shear_exhaustion ((mem_shears_iff f).mp hf)
    obtain ⟨ε,rfl⟩ := flag_surjective b
    refine ⟨(⟨x⟩, ε), ⟨hx, Subgroup.mem_top _⟩, ?_⟩
    exact MulEquiv.ext fun y => XGroup.ext (congrFun hf' y.val)

/-- The second direct factor acts through the shear defined by α. -/
theorem recurring_extra (y : XGroup) :
    (recurringEquiv (1, Multiplicative.ofAdd 1)).val y =
      y * (if Core.α y.val then z else 1) := by
  have hm := congrFun Core.act_generators.2.2.2.1 y.val
  unfold Core.shear at hm
  refine XGroup.ext (hm.trans ?_)
  cases Core.α y.val <;> rfl

theorem card_stab : Nat.card (autStab D) = 128 := by
  have e : CTwo ≃ ZMod 2 := Multiplicative.toAdd
  rw [Nat.card_congr recurringEquiv.symm.toEquiv, Nat.card_prod, card,
      Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

end XGroup
end Tower
