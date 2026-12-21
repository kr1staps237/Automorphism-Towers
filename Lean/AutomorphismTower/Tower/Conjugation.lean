import Tower.Extend

/-!
# The conjugation maps of a single step

The conjugation map sends the entire variable group into the new acting
group times the center. To see that the extra translations have zero
vector coordinate, we use the absence of homomorphisms from the old
translations to an abelian group invariant under the old action.
-/
noncomputable section
namespace Tower.Extend
open Construction Linear Natural Cohom Model SemidirectProduct Multiplicative Subgroup

variable {M C : Type} [Group M] [CommGroup C] (d : Datum M C)
variable {n e : ℕ} {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
   {σ : G →* MulAut (V ι)} (D : Variable.Input n σ)

section Coinvariants

/-- Inclusion of the natural coordinate space as the first summand. -/
def horizontal (ι : Type) : W ι →* V ι where
  toFun w := ofAdd (w.toAdd,0)
  map_one' := rfl
  map_mul' _ _ := congrArg ofAdd (Prod.ext rfl (zero_add _).symm)

/-- There are no nontrivial coinvariants of the extended natural module. -/
theorem no_coinvariant {A : Type} [Group A] (hd : 4 ≤ Fintype.card ι)
    (ha : ActionHyp σ) (f : V ι →* A) (hf : ∀ g v, f (σ g v) = f v) (v : V ι) :
    f v = 1 := by
  have hv (w : W ι) : f (horizontal ι w) = 1 := by
    apply dual_coinvariant hd (f.comp (horizontal ι)) _ w
    intro k u
    obtain ⟨g,hg⟩ := ha.changes (twist k)
    exact (congrArg f (hg (u.toAdd,0)).symm).trans (hf g (horizontal ι u))
  have hu (a : F) : f (ofAdd (line (ι := ι) a)) = 1 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι from by omega)
    obtain ⟨g,hg⟩ := ha.shears i
    let x : B ι := (fun _ => a,0)
    have hh := hf g (ofAdd x)
    rw [hg, shear_add_line, ofAdd_add, map_mul] at hh
    exact mul_eq_left.mp hh
  have he : v = horizontal ι (ofAdd v.toAdd.1) * ofAdd (line v.toAdd.2) := by
    apply toAdd.injective
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [he, map_mul, hv, hu, one_mul]

include D in
/-- A homomorphism from H to an abelian group kills all translations. -/
theorem kills_translations {A : Type} [CommGroup A] (f : Graph.H n σ →* A)
    (x : Fin n → V ι) : f (inl x) = 1 := by
  let h := f.comp inl
  have hh (g : G) (v : Fin n → V ι) : h (diagonal n σ g v) = h v := by
    change f (inl (diagonal n σ g v)) = f (inl v)
    rw [inl_aut,map_mul,map_mul,map_inv,map_inv,mul_comm (f (inr g)), mul_inv_cancel_right]
  have hc (j : Fin n) (a : V ι) : h (Pi.mulSingle j a) = 1 := by
    apply no_coinvariant D.hd D.act (h.comp (MonoidHom.mulSingle (fun _ : Fin n => V ι) j)) _ a
    intro g v
    change h (Pi.mulSingle j (σ g v)) = h (Pi.mulSingle j v)
    rw [← hh g (Pi.mulSingle j v)]
    apply congrArg h
    funext l
    change (Pi.mulSingle j (σ g v) : Fin n → V ι) l = σ g ((Pi.mulSingle j v : Fin n → V ι) l)
    by_cases he : l = j <;> simp [Pi.mulSingle_apply,he]
  change h x = 1
  rw [coord_prod x, map_prod]
  exact Finset.prod_eq_one (fun i _ => hc i _)

end Coinvariants

/-- The inner action of G on itself and on its embedded module. -/
def innerL (g : G) : L D.data.i :=
  ⟨(σ g,MulAut.conj g), fun v => (D.data.equiv g v).symm⟩

theorem inr_conj (g : G) :
    MulAut.conj (inr g : Graph.H n σ) = U D.data (innerL D g) := by
  apply MulEquiv.ext
  intro x
  apply SemidirectProduct.ext
  · change ((inr g * x) * (inr g)⁻¹).left = diagonal n σ g x.left
    simp
  · rfl

variable [Finite G] (p : Pair (datum D.data expV) (extended d e))

/-- The element representing conjugation by x in the model of Aut H. -/
def pre (x : Graph.H n σ) : Next D := (fullAut D).symm (MulAut.conj x)

theorem pre_inr (g : G) : pre D (inr g) = mid (datum D.data expV) (innerL D g) := by
  apply (fullAut D).symm_apply_eq.mpr
  change MulAut.conj (inr g : Graph.H n σ) = realize D.data expV (mid (datum D.data expV) _)
  rw [unroll, mid_left, mid_right, left_inr, right_inr, one_left, one_right, map_one,
    map_one, map_one, one_mul, one_mul, mul_one, inr_conj]

theorem pre_right (x : Graph.H n σ) : (pre D x).right = 1 := by
  apply Natural.faithful
  apply MulEquiv.ext
  intro v
  apply (centerIso D).injective
  apply Subtype.ext
  change point D (nextAction D (pre D x) v) = point D v
  rw [← on_center, pre, MulEquiv.apply_symm_apply, MulAut.conj_apply,
    mem_center_iff.mp (point_central D v) x, mul_inv_cancel_right]

/-- The one-step intrinsic conjugation map for the variable factor. -/
def gamma : Graph.H n σ →* Graph.H (4+e) (act d n) :=
  (step d D p).toMonoidHom.comp (inr.comp MulAut.conj)

theorem gamma_formula (x : Graph.H n σ) :
    gamma d D p x =
      together (act d n) 4 e ⟨1, toH d (p.total _ (pre D x))⟩ := by
  change together (act d n) 4 e ⟨(centerPower D 4).symm 1,
    toH d (p.total _ (pre D x))⟩ = _
  rw [map_one]

theorem gamma_parabolic (x : Graph.H n σ) : (gamma d D p x).right.right = 1 := by
  rw [gamma_formula]
  exact pre_right D x

/-- On the image of conjugation the parabolic action is trivial. In particular
projection to the translations becomes a homomorphism. -/
def translations : Graph.H n σ →* (Fin (4+e) → V (Fin n)) :=
  MonoidHom.mk' (fun x => (gamma d D p x).left) (by
    intro x y
    change (gamma d D p (x*y)).left = _
    rw [map_mul,mul_left]
    have h : act d n (gamma d D p x).right = 1 := by
      change natural (Fin n) (gamma d D p x).right.right = _
      rw [gamma_parabolic,map_one]
    funext j
    change (gamma d D p x).left j *
        act d n (gamma d D p x).right ((gamma d D p y).left j) = _
    rw [h,MulAut.one_apply]
    rfl)

theorem gamma_left (x : Graph.H n σ) :
    (gamma d D p x).left = (gamma d D p (inr x.right)).left := by
  let t := translations d D p
  change t x = t (inr x.right)
  conv => lhs; rw [← inl_left_mul_inr_right x]
  rw [map_mul,kills_translations D,one_mul]

theorem gamma_inr (g : G) :
    gamma d D p (inr g) =
      together (act d n) 4 e ⟨1,toH d (mid (extended d e) (p.η (innerL D g)))⟩ := by
  rw [gamma_formula,pre_inr,Pair.total_mid]

theorem gamma_m (g : G) :
    (gamma d D p (inr g)).right = mid d (p.η (innerL D g)).1 := by
  rw [gamma_inr]
  rfl

theorem gamma_line (x : Graph.H n σ) (j : Fin (4+e)) :
    ((gamma d D p x).left j).toAdd.1 = 0 := by
  rw [gamma_left,gamma_inr]
  simp only [together,toH]
  cases finSumFinEquiv.symm j <;> rfl

theorem fixed_line (t : V (Fin n)) (ht : t.toAdd.1 = 0) (g : Total (Fin n) d) :
    act d n g t = t := by
  change natural (Fin n) g.right t = _
  rw [Natural.formula,ht]
  apply toAdd.injective
  apply Prod.ext <;> simp [Cohom.act,ht]

theorem central (x : Graph.H n σ) :
    (inl (gamma d D p x).left : Graph.H (4+e) (act d n)) ∈ center _ := by
  rw [mem_center_iff]
  intro y
  apply SemidirectProduct.ext
  · rw [mul_left,mul_left,left_inl,right_inl,map_one,MulAut.one_apply]
    have hv : diagonal (4+e) (act d n) y.right (gamma d D p x).left =
        (gamma d D p x).left :=
      funext fun j => fixed_line d _ (gamma_line d D p x j) y.right
    rw [hv,mul_comm]
  · simp

/-- The whole image of the intrinsic conjugation map is in the next acting
group times the center. -/
theorem step_image (x : Graph.H n σ) :
    ∃ (g : Total (Fin n) d) (z : Graph.H (4+e) (act d n)), z ∈ Subgroup.center _ ∧
      step d D p (inr (MulAut.conj x)) = inr g * z := by
  let y := gamma d D p x
  have hz := central d D p x
  refine ⟨y.right,inl y.left,hz,?_⟩
  change y = _
  exact (inl_left_mul_inr_right y).symm.trans (mem_center_iff.mp hz (inr y.right)).symm

/-- The old acting group commutes after one step with the new linear group. -/
theorem step_commute (g : G) (k : G₂ (Fin n)) :
    Commute (inr (mat d k)) (step d D p (inr (MulAut.conj (inr g)))) := by
  let y := gamma d D p (inr g)
  have h₁ : Commute (inr (mat d k)) (inl y.left : Graph.H (4+e) (act d n)) :=
    mem_center_iff.mp (central d D p (inr g)) _
  have h₂ : Commute (mat d k) y.right := by
    change Commute _ (gamma d D p (inr g)).right
    rw [gamma_m]
    exact mul_inv_eq_iff_eq_mul.mp (Construction.para_mid d (inr k) _)
  have h := h₁.mul_right (h₂.map inr)
  rw [inl_left_mul_inr_right y] at h
  exact h

end Tower.Extend
end
