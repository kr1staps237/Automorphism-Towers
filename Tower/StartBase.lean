import Tower.Variable
import Tower.SeedGroup
import Mathlib.GroupTheory.PGroup

/-!
# The initial variable factor and the action on its center

Here Hseed is the direct product of the binary space of dimension four
with the group P of order 32. The element (1,z) is distinguished inside
the center since it is the only nonidentity central element which can
be a commutator. The center therefore carries the required linear and
shear actions.
-/

noncomputable section
namespace Tower.Start
open Cohom Subgroup Multiplicative

abbrev I := Fin 4
abbrev U := Multiplicative (Vec I)
abbrev Hseed := U × PGroup
abbrev Γ := MulAut Hseed

theorem card_U : Nat.card U = 16 := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Fin 4 → ZMod 2) = 16
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rfl

theorem card_Hseed : Nat.card Hseed = 512 := by
  rw [Nat.card_prod, card_U, PGroup.card]

theorem two_group : IsPGroup 2 Hseed := IsPGroup.of_card (n := 9) card_Hseed

theorem central (p : Hseed) :
    p ∈ center Hseed ↔ p.2 = 1 ∨ p.2 = PGroup.z := by
  rw [← PGroup.mem_center, mem_center_iff, mem_center_iff]
  exact ⟨fun h x => congrArg Prod.snd (h (1,x)), fun h y => Prod.ext (mul_comm _ _) (h y.2)⟩

def zz (s : F) : PGroup := if s = 0 then 1 else PGroup.z

@[simp] theorem zz_zero : zz 0 = 1 := ite_eq_left rfl
@[simp] theorem zz_one : zz 1 = PGroup.z := ite_eq_right one_ne_zero

theorem binary (s : F) : s = 0 ∨ s = 1 := by revert s; decide

theorem zz_add (s t : F) : zz (s + t) = zz s * zz t := by
  rcases binary s with rfl|rfl <;> rcases binary t with rfl|rfl <;>
    simp [show (1:F)+1 = 0 from by decide, PGroup.involution.2.1]

theorem zz_inj : Function.Injective zz := by
  intro s t h
  rcases binary s with rfl|rfl <;> rcases binary t with rfl|rfl <;>
    simp [PGroup.involution.1, Ne.symm PGroup.involution.1] at h ⊢

/-- The embedding of the binary module B into Hseed. -/
def C : V I →* Hseed where
  toFun v := (ofAdd v.toAdd.1, zz v.toAdd.2)
  map_one' := Prod.ext rfl zz_zero
  map_mul' v w := Prod.ext rfl (zz_add v.toAdd.2 w.toAdd.2)

theorem C_inj : Function.Injective C := by
  intro v w h
  apply toAdd.injective
  have he : ofAdd (v.toAdd.1) = ofAdd (w.toAdd.1) := congrArg (fun p : Hseed => p.1) h
  have hs : zz (v.toAdd.2) = zz (w.toAdd.2) := congrArg (fun p : Hseed => p.2) h
  exact Prod.ext (ofAdd.injective he) (zz_inj hs)

theorem C_central (v : V I) : C v ∈ center Hseed := by
  rw [central]
  change zz _ = 1 ∨ zz _ = PGroup.z
  unfold zz
  split <;> simp

theorem C_range {p : Hseed} (h : p ∈ center Hseed) : ∃ v, C v = p := by
  rcases (central p).mp h with h|h
  · exact ⟨ofAdd (p.1.toAdd,0), Prod.ext rfl (zz_zero.trans h.symm)⟩
  · exact ⟨ofAdd (p.1.toAdd,1), Prod.ext rfl (zz_one.trans h.symm)⟩

def centerEquiv : V I ≃* center Hseed :=
  MulEquiv.ofBijective (C.codRestrict (center Hseed) C_central) (by
    constructor
    · intro v w h
      exact C_inj (congrArg Subtype.val h)
    · intro p
      obtain ⟨v, hv⟩ := C_range p.property
      exact ⟨v, Subtype.ext hv⟩)

theorem card_center : Nat.card (center Hseed) = 32 := by
  rw [Nat.card_congr centerEquiv.symm.toEquiv]
  change Nat.card (U × F) = 32
  rw [Nat.card_prod, card_U, Nat.card_eq_fintype_card, ZMod.card]

theorem twice (v : V I) : v * v = 1 := by
  apply toAdd.injective
  change v.toAdd + v.toAdd = 0
  rw [← two_smul F, show (2:F) = 0 from by decide, zero_smul]

theorem center_exponent (p : center Hseed) : p ^ 2 = 1 := by
  obtain ⟨v,rfl⟩ := centerEquiv.surjective p
  rw [pow_two, ← map_mul, twice, map_one]

theorem C_twice (v : V I) : C v * C v = 1 := by rw [← map_mul, twice, map_one]

theorem C_b : C b = (1, PGroup.z) := Prod.ext rfl zz_one

/-- The full automorphism group acts on B through its restriction to the center. -/
def σ : Γ →* MulAut (V I) :=
  (transportAut centerEquiv.symm).toMonoidHom.comp (centerAction Hseed)

theorem C_action (g : Γ) (v : V I) : C (σ g v) = g (C v) :=
  congrArg Subtype.val (centerEquiv.apply_symm_apply (centerAction Hseed g (centerEquiv v)))

theorem ker_iff (g : Γ) : σ g = 1 ↔ ∀ p ∈ center Hseed, g p = p := by
  constructor
  · intro h p hp
    obtain ⟨v,rfl⟩ := C_range hp
    rw [← C_action, h, MulAut.one_apply]
  · intro h
    apply MulEquiv.ext
    intro v
    apply C_inj
    exact (C_action g v).trans (h _ (C_central v))

theorem fixes (g : Γ) : σ g b = b := by
  apply C_inj
  rw [C_action]
  have hc : g (C b) ∈ center Hseed := C_action g b ▸ C_central (σ g b)
  have hfst : (g (C b)).1 = 1 := by
    obtain ⟨p,q,h⟩ := PGroup.involution.2.2
    have h' : ((1,p) : Hseed) * (1,q) * (1,p)⁻¹ * (1,q)⁻¹ = C b := by
      rw [C_b]
      exact Prod.ext (by simp) h
    rw [← h']
    simp only [map_mul, map_inv, Prod.fst_mul, Prod.fst_inv]
    rw [mul_comm _ (g (1,q)).1, mul_assoc _ _ (g (1,p)).1⁻¹, mul_inv_cancel,
      mul_one, mul_inv_cancel]
  rcases (central _).mp hc with h|h
  · have h' : C b = 1 := g.injective ((Prod.ext hfst h).trans (map_one g).symm)
    exact (PGroup.involution.1 (zz_one.symm.trans (congrArg Prod.snd h'))).elim
  · rw [C_b] at hfst h ⊢
    exact Prod.ext hfst h


theorem zz_center (s : F) : zz s ∈ center PGroup := by
  rw [PGroup.mem_center]
  unfold zz
  split <;> simp

def trans (j : I) (p : Hseed) : Hseed := (p.1, p.2 * zz (p.1.toAdd j))

theorem trans_involutive (j : I) : Function.Involutive (trans j) := by
  intro p
  refine Prod.ext rfl ?_
  change p.2 * zz (p.1.toAdd j) * zz (p.1.toAdd j) = p.2
  rw [mul_assoc, ← zz_add]
  rcases binary (p.1.toAdd j) with he|he <;>
    simp [he, show (1:F)+1 = 0 from by decide]

def shearLift (j : I) : Γ where
  toFun := trans j
  invFun := trans j
  left_inv := trans_involutive j
  right_inv := trans_involutive j
  map_mul' p q := by
    refine Prod.ext rfl ?_
    change (p.2 * q.2) * zz (p.1.toAdd j + q.1.toAdd j) =
      p.2 * zz (p.1.toAdd j) * (q.2 * zz (q.1.toAdd j))
    rw [zz_add, mul_assoc p.2 q.2, ← mul_assoc q.2,
        mem_center_iff.mp (zz_center _) q.2, mul_assoc, mul_assoc]

def linearLift (k : G₂ I) : Γ where
  toFun p := (ofAdd (act k p.1.toAdd), p.2)
  invFun p := (ofAdd (act k⁻¹ p.1.toAdd), p.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    change ofAdd (act k⁻¹ (act k p.1.toAdd)) = p.1
    rw [← act_mul, inv_mul_cancel, act_one]; rfl
  right_inv p := by
    refine Prod.ext ?_ rfl
    change ofAdd (act k (act k⁻¹ p.1.toAdd)) = p.1
    rw [← act_mul, mul_inv_cancel, act_one]; rfl
  map_mul' p q := Prod.ext (congrArg ofAdd (act_add k p.1.toAdd q.1.toAdd)) rfl

theorem action : ActionHyp σ where
  fixes := fixes
  shears j := by
    refine ⟨shearLift j, ?_⟩
    intro x
    apply C_inj
    rw [C_action]
    exact Prod.ext rfl (zz_add x.2 (x.1 j)).symm
  changes k := by
    refine ⟨linearLift k, ?_⟩
    intro x
    apply C_inj
    rw [C_action]
    rfl

/-- Automorphisms of P, extended by the identity on U. -/
def lift : MulAut PGroup →* Γ where
  toFun g := MulEquiv.prodCongr (MulEquiv.refl U) g
  map_one' := by apply MulEquiv.ext; intro p; rfl
  map_mul' g h := by apply MulEquiv.ext; intro p; rfl

theorem lift_apply (g : MulAut PGroup) (p : Hseed) : lift g p = (p.1,g p.2) := rfl

theorem fix_z (g : MulAut PGroup) : g PGroup.z = PGroup.z := by
  have h := congrArg Prod.snd (C_action (lift g) b)
  rw [fixes, C_b] at h
  exact h.symm

theorem ker_lift (g : MulAut PGroup) : σ (lift g) = 1 := by
  apply (ker_iff _).mpr
  intro p hp
  refine Prod.ext rfl ?_
  change g p.2 = p.2
  rcases (central _).mp hp with he|he
  · rw [he,map_one]
  · rw [he,fix_z]

end Tower.Start
