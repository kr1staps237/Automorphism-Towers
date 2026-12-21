import Tower.Auxiliary
/-! # The two successor groups and the injections of their normal subgroups -/
noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct

def dpow : C₂ →* XGroup where
  toFun x := if x = 1 then 1 else XGroup.de
  map_one' := rfl
  map_mul' x y := by
    rcases cases₂ x with rfl|rfl <;> rcases cases₂ y with rfl|rfl <;> decide

def markD : S →* XGroup where
  toFun s := dpow s.1 * zpow s.2
  map_one' := by change dpow 1 * zpow 1 = 1; simp
  map_mul' x y := by
    change dpow (x.1*y.1) * zpow (x.2*y.2) = _
    simp only [map_mul,mul_assoc]
    rw [← mul_assoc (dpow y.1), mem_center_iff.mp (zpow_cent x.2) (dpow y.1), mul_assoc]

theorem markD_t : markD t = XGroup.de := rfl
theorem markD_f : markD f = XGroup.z := rfl
theorem markD_inj : Function.Injective markD := by
  apply (injective_iff_map_eq_one markD).mpr
  rintro ⟨i,j⟩
  rcases cases₂ i with rfl|rfl <;> rcases cases₂ j with rfl|rfl <;> decide

theorem markD_range : markD.range = XGroup.D := by
  ext x
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    rcases cases₂ i with rfl|rfl <;> rcases cases₂ j with rfl|rfl <;>
      change Core.inD _ <;> unfold Core.inD <;> decide
  · intro h
    change Core.inD x.val at h
    rcases h with h|h|h|h
    · exact ⟨1,XGroup.ext h.symm⟩
    · exact ⟨t,XGroup.ext h.symm⟩
    · exact ⟨f,XGroup.ext h.symm⟩
    · exact ⟨t*f,XGroup.ext h.symm⟩

theorem alpha_D (s : S) : alpha (markD s) = 1 := by
  obtain ⟨a,b⟩ := s
  rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl <;> rfl

variable {Y H : Type} [Group Y] [CommGroup H] (y : Datum Y H)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Ynext (ι : Type) [Fintype ι] [DecidableEq ι] := Total ι (dY y)
abbrev Qnext (ι : Type) [Fintype ι] [DecidableEq ι] := Total ι (dQ y)
abbrev Hnext (ι : Type) := ι → C₂

def lineCoeffs (H : Type) [CommGroup H] : C₂ →* Coef H where
  toFun s := ((1,s),1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext (Prod.ext (one_mul _).symm rfl) (one_mul _).symm

def putH (H : Type) [CommGroup H] (ι : Type) : Hnext ι →* (ι → Coef H) where
  toFun v j := lineCoeffs H (v j)
  map_one' := rfl
  map_mul' v w := funext fun j => map_mul (lineCoeffs H) (v j) (w j)

theorem putH_inj (H : Type) [CommGroup H] (ι : Type) : Function.Injective (putH H ι) :=
  fun _ _ h => funext fun j => congrArg (fun v => (v j).1.2) h

def jY (ι : Type) [Fintype ι] [DecidableEq ι] : Hnext ι →* Ynext y ι :=
  (vec (dY y)).comp (putH _ _)

def jQ (ι : Type) [Fintype ι] [DecidableEq ι] : Coef (Hnext ι) →* Qnext y ι where
  toFun x := ⟨⟨putH H ι x.2,(markD x.1,1)⟩,1⟩
  map_one' := by
    change (⟨⟨putH H ι 1,(markD 1,1)⟩,1⟩ : Qnext y ι) = 1
    rw [map_one,map_one]; rfl
  map_mul' a b := by
    refine SemidirectProduct.ext ?_ (one_mul _).symm
    change (⟨putH H ι (a.2*b.2),(markD (a.1*b.1),1)⟩ : Base ι (dQ y)) =
      _ * Construction.action (dQ y) 1 _
    rw [map_one, MulAut.one_apply]
    refine SemidirectProduct.ext ?_ (Prod.ext (map_mul markD _ _) (one_mul _).symm)
    rw [map_mul]
    funext j
    change _ = _ * (dQ y).ρ (markD a.1,1) _
    change _ = _ * (rho (alpha (markD a.1)) _, y.ρ 1 _)
    rw [alpha_D,map_one,map_one]; rfl
