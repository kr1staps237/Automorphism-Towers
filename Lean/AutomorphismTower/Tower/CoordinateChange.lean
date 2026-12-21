import Tower.Natural
import Tower.Normalize

/-!
# Recovering the coordinate change from a preserved module

The two stabilizers used in the construction preserve either the natural
binary module or its extension by the fixed line. Conjugation on the module
in the first case and on the quotient in the second recovers the projection
to the general linear group. This supplies the hypothesis of normalization.
-/

namespace Tower.Normalize
open Construction Cohom Multiplicative

variable {ι M C : Type} [Group M] [CommGroup C] [Fintype ι] [DecidableEq ι]

private theorem two_values (c : F) : c = 0 ∨ c = 1 := by revert c; decide

/-- A group automorphism of the additive binary space is represented by one matrix. -/
theorem binary_matrix (f : MulAut (Multiplicative (Vec ι))) :
    ∃! k : G₂ ι, ∀ v : Vec ι, f (ofAdd v) = ofAdd (act k v) := by
  let a : Vec ι ≃+ Vec ι :=
    { toFun x := toAdd (f (ofAdd x))
      invFun x := toAdd (f.symm (ofAdd x))
      left_inv x := congrArg toAdd (f.symm_apply_apply (ofAdd x))
      right_inv x := congrArg toAdd (f.apply_symm_apply (ofAdd x))
      map_add' x y := congrArg toAdd (map_mul f (ofAdd x) (ofAdd y)) }
  let e : Vec ι ≃ₗ[F] Vec ι := a.toLinearEquiv (by
    intro c x
    rcases two_values c with rfl|rfl <;> simp)
  let L := LinearMap.GeneralLinearGroup.ofLinearEquiv e
  let k : G₂ ι := Matrix.GeneralLinearGroup.toLin.symm L
  have hk (v : Vec ι) : f (ofAdd v) = ofAdd (act k v) := by
    apply toAdd.injective
    change L.val v = k.val.mulVec v
    rw [← Matrix.mulVecLin_apply, ← Matrix.GeneralLinearGroup.toLin_apply,
      show Matrix.GeneralLinearGroup.toLin k = L from MulEquiv.apply_symm_apply _ _]
  refine ⟨k,hk,?_⟩
  intro l hl
  exact act_ext (fun v => ofAdd.injective ((hl v).symm.trans (hk v)))

/-- Forget the last coefficient. Its kernel is the distinguished line. -/
def forgetLine : V ι →* Multiplicative (Vec ι) where
  toFun v := ofAdd v.toAdd.1
  map_one' := rfl
  map_mul' _ _ := rfl

def splitLine : Multiplicative (Vec ι) →* V ι where
  toFun u := ofAdd (u.toAdd, 0)
  map_one' := rfl
  map_mul' _ _ := by
    apply toAdd.injective
    apply Prod.ext
    · rfl
    · exact (zero_add (0 : F)).symm

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem forget_split (v : Multiplicative (Vec ι)) : forgetLine (splitLine v) = v := rfl
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem forget_b : forgetLine (b : V ι) = 1 := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem line_cases (v : V ι) :
    v = splitLine (forgetLine v) ∨ v = splitLine (forgetLine v) * b := by
  rcases two_values v.toAdd.2 with h|h
  · left
    apply toAdd.injective
    exact Prod.ext rfl h
  · right
    apply toAdd.injective
    change v.toAdd = (v.toAdd.1, (0 : F)) + line 1
    simp [line, Prod.mk_add_mk]
    exact Prod.ext rfl h

private def descendHom (f : MulAut (V ι)) : W ι →* W ι :=
  forgetLine.comp (f.toMonoidHom.comp splitLine)

omit [Fintype ι] [DecidableEq ι] in
private theorem descendHom_apply (f : MulAut (V ι)) (hb : f b = b) (v : V ι) :
    descendHom f (forgetLine v) = forgetLine (f v) := by
  change forgetLine (f (splitLine (forgetLine v))) = _
  rcases line_cases v with h|h
  · exact congrArg (fun u => forgetLine (f u)) h.symm
  · conv => rhs; rw [h, map_mul, hb, map_mul, forget_b, mul_one]

/-- An automorphism preserving the line descends to the vector quotient. -/
def descend (f : MulAut (V ι)) (hb : f b = b) : MulAut (W ι) where
  toFun := descendHom f
  invFun := descendHom f.symm
  left_inv v := by
    change descendHom f.symm (forgetLine (f (splitLine v))) = v
    have h : f.symm b = b := f.injective ((f.apply_symm_apply b).trans hb.symm)
    rw [descendHom_apply f.symm h, f.symm_apply_apply, forget_split]
  right_inv v := by
    change descendHom f (forgetLine (f.symm (splitLine v))) = v
    rw [descendHom_apply f hb, f.apply_symm_apply, forget_split]
  map_mul' := map_mul (descendHom f)

omit [Fintype ι] [DecidableEq ι] in
theorem descend_apply (f : MulAut (V ι)) (hb : f b = b) (v : V ι) :
    descend f hb (forgetLine v) = forgetLine (f v) := descendHom_apply f hb v

variable (d : Datum M C) (α : MulAut (Total ι d))

/-- Transport the automorphism along the given embedding. -/
theorem restrict_image {E : Type} [Group E] [Finite E] (i : E →* Total ι d)
    (hi : Function.Injective i) (ha : ∀ x, α x ∈ i.range ↔ x ∈ i.range) :
    ∃ f : MulAut E, ∀ v, α (i v) = i (f v) := by
  have mem (v : E) : ∃ w, i w = α (i v) := (ha _).mpr ⟨v,rfl⟩
  choose a he using mem
  exact restrictFinite d (α.toMonoidHom.comp i) i a hi (α.injective.comp hi)
    (fun v => (he v).symm)

private theorem recover (f : MulAut (Multiplicative (Vec ι)))
    (h : ∀ x v, f (ofAdd (act (kappa d x) v)) =
      ofAdd (act (kappa d (α x)) (toAdd (f (ofAdd v))))) :
    ∃ k : G₂ ι, ∀ x, kappa d (α x) = k * kappa d x * k⁻¹ := by
  obtain ⟨k,hk,_⟩ := binary_matrix f
  refine ⟨k, ?_⟩
  intro x
  apply eq_mul_inv_iff_mul_eq.mpr
  apply act_ext
  intro v
  rw [act_mul, act_mul]
  have a := h x v
  rw [hk, hk, toAdd_ofAdd] at a
  exact ofAdd.injective a.symm

/-- Criterion for a preserved natural vector subgroup. -/
theorem kappa_of_vec (i : Multiplicative (Vec ι) →* Total ι d)
    (hi : Function.Injective i)
    (he : ∀ x v, i (ofAdd (act (kappa d x) v)) = x * i (ofAdd v) * x⁻¹)
    (ha : ∀ x, α x ∈ i.range ↔ x ∈ i.range) :
    ∃ k : G₂ ι, ∀ x, kappa d (α x) = k * kappa d x * k⁻¹ := by
  obtain ⟨f,hf⟩ := restrict_image d α i hi ha
  apply recover d α f
  intro x v
  apply hi
  rw [← hf, he, he, ofAdd_toAdd, map_mul, map_mul, map_inv, hf]

theorem forget_action (x : Total ι d) (v : V ι) :
    forgetLine (Natural.onTotal ι d x v) = ofAdd (act (kappa d x) (forgetLine v).toAdd) := by
  change forgetLine (Natural.natural ι x.right v) = _
  rw [Natural.formula]
  rfl

variable (i : V ι →* Total ι d) (hi : Function.Injective i)
  (he : ∀ x v, i (Natural.onTotal ι d x v) = x * i v * x⁻¹)
  (ha : ∀ x, α x ∈ i.range ↔ x ∈ i.range)

include hi he in
theorem transport_action (f : MulAut (V ι)) (hf : ∀ v, α (i v) = i (f v))
    (x : Total ι d) (v : V ι) :
    f (Natural.onTotal ι d x v) = Natural.onTotal ι d (α x) (f v) := by
  apply hi
  rw [← hf, he, he, map_mul, map_mul, map_inv, hf]

include hi he ha in
/-- Criterion for a preserved extension of the natural module by its fixed line. -/
theorem kappa_of_module (hb : α (i b) = i b) :
    ∃ k : G₂ ι, ∀ x, kappa d (α x) = k * kappa d x * k⁻¹ := by
  obtain ⟨f,hf⟩ := restrict_image d α i hi ha
  have hfb : f b = b := hi ((hf b).symm.trans hb)
  apply recover d α (descend f hfb)
  intro x v
  let u := splitLine (ofAdd v)
  change descend f hfb (ofAdd (act (kappa d x) (forgetLine u).toAdd)) =
    ofAdd (act (kappa d (α x)) (descend f hfb (forgetLine u)).toAdd)
  rw [← forget_action, descend_apply, transport_action d α i hi he f hf, forget_action,
    descend_apply]

include hi he ha in
/-- The fixed vector is forced since there is just one nonidentity fixed point
for the given action. -/
theorem fixed_embedded_line : α (i b) = i b := by
  obtain ⟨f,hf⟩ := restrict_image d α i hi ha
  have h := Cohom.socle (Natural.actionHyp (ι := ι) d)
  have fixed (x : Total ι d) : Natural.onTotal ι d x (f b) = f b := by
    obtain ⟨y,rfl⟩ := α.surjective x
    rw [← transport_action d α i hi he f hf, h.fixed]
  rcases h.unique (f b) fixed with h₀|h₁
  · exact (h.nonzero (f.injective (h₀.trans (map_one f).symm))).elim
  · rw [hf, h₁]

include hi he ha in
theorem kappa_of_module_auto :
    ∃ k : G₂ ι, ∀ x, kappa d (α x) = k * kappa d x * k⁻¹ :=
  kappa_of_module d α i hi he ha (fixed_embedded_line d α i hi he ha)

end Tower.Normalize
