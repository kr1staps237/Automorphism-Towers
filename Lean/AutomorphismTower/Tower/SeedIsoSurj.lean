import Tower.SeedIsoAction

/-!
# Exhausting the automorphisms of U × P

An arbitrary automorphism restricts to a change of coordinates on the
center fixing the scalar line. Its second component on P is an automorphism
of P and its first component gives a tuple of binary characters.
-/
noncomputable section
namespace Tower.SeedIso
open Start Construction Cohom Linear Multiplicative Natural

section Parabolic
open Matrix

private theorem row_repr (f : Vec I →+ F) :
    ∃ w : Vec I, ∀ u, f u = ∑ j, w j * u j := by
  refine ⟨fun j => f (Pi.single j 1), ?_⟩
  intro u
  conv => lhs; rw [coord_sum u, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases binary (u j) with h|h <;> simp [h]

private theorem matrix_repr (f : Vec I →+ Vec I) :
    ∃ m : Matrix I I F, ∀ u, f u = m *ᵥ u := by
  let a (j : I) : Vec I →+ F :=
    { toFun u := f u j
      map_zero' := congrFun (map_zero f) j
      map_add' u v := congrFun (map_add f u v) j }
  refine ⟨Matrix.of (fun j => (row_repr (a j)).choose), ?_⟩
  intro u
  exact funext (fun j => (row_repr (a j)).choose_spec u)

private def horProj (f : MulAut (V I)) : Vec I →+ Vec I where
  toFun u := (f (ofAdd (u,0))).toAdd.1
  map_zero' := congrArg (fun y : V I => y.toAdd.1) (map_one f)
  map_add' u v := by
    have he : ofAdd ((u+v), (0:F)) = ofAdd (u,0) * ofAdd (v,0) :=
      congrArg ofAdd (Prod.ext rfl (zero_add _).symm)
    rw [he,map_mul]
    rfl

private def endProj (f : MulAut (V I)) : Vec I →+ F where
  toFun u := (f (ofAdd (u,0))).toAdd.2
  map_zero' := congrArg (fun y : V I => y.toAdd.2) (map_one f)
  map_add' u v := by
    have he : ofAdd ((u+v), (0:F)) = ofAdd (u,0) * ofAdd (v,0) :=
      congrArg ofAdd (Prod.ext rfl (zero_add _).symm)
    rw [he,map_mul]
    rfl

private theorem project (f : MulAut (V I)) (hf : f b = b) (v : V I) :
    f v = ofAdd (horProj f v.toAdd.1, endProj f v.toAdd.1 + v.toAdd.2) := by
  have he : v = ofAdd (v.toAdd.1,(0:F)) * ofAdd (line v.toAdd.2) := by
    apply toAdd.injective
    change v.toAdd = (v.toAdd.1 + 0, 0 + v.toAdd.2)
    rw [add_zero,zero_add]
  have hb : f (ofAdd (line v.toAdd.2)) = ofAdd (line v.toAdd.2) := by
    rcases binary v.toAdd.2 with h|h
    · rw [h]; exact map_one _
    · rw [h]; exact hf
  conv => lhs; rw [he,map_mul,hb]
  apply toAdd.injective
  exact Prod.ext (add_zero _) rfl

theorem parabolic_exists (f : MulAut (V I)) (hf : f b = b) :
    ∃ p : Parabolic I, natural I p = f := by
  have hfi : f.symm b = b := f.injective ((f.apply_symm_apply b).trans hf.symm)
  obtain ⟨m,hm⟩ := matrix_repr (horProj f)
  obtain ⟨n,hn⟩ := matrix_repr (horProj f.symm)
  have hmn : m*n = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have he := f.apply_symm_apply (ofAdd (Pi.single j 1,(0:F)))
    rw [project f hf, project f.symm hfi] at he
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, ← hn, ← hm]
    exact congrArg (fun u : V I => u.toAdd.1) he
  have hnm : n*m = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have he := f.symm_apply_apply (ofAdd (Pi.single j 1,(0:F)))
    rw [project f.symm hfi, project f hf] at he
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, ← hm, ← hn]
    exact congrArg (fun u : V I => u.toAdd.1) he
  let k : G₂ I := ⟨m,n,hmn,hnm⟩
  let a : Vec I →+ Vec I :=
    { toFun := act k⁻¹
      map_zero' := by simp [act]
      map_add' := act_add _ }
  obtain ⟨w,hw⟩ := row_repr ((endProj f).comp a)
  have hw' (u : Vec I) : endProj f u = ∑ j, w j * act k u j := by
    have he := hw (act k u)
    change endProj f (act k⁻¹ (act k u)) = _ at he
    rwa [← act_mul,inv_mul_cancel,act_one] at he
  refine ⟨⟨ofAdd w,k⟩, ?_⟩
  apply MulEquiv.ext
  intro v
  rw [Natural.formula,project f hf,hm,hw']
  rfl

end Parabolic

section Characters

private theorem char_z (f : PGroup →* Two) : f PGroup.z = 1 := by
  obtain ⟨p,q,h⟩ := PGroup.involution.2.2
  rw [← h,map_mul,map_mul,map_mul,map_inv,map_inv,mul_comm (f p) (f q),
    mul_assoc _ (f p),mul_inv_cancel,mul_one,mul_inv_cancel]

private def shearFn (f : PGroup →* Two) (p : PGroup) : PGroup := p * zz (f p).toAdd

private theorem shear_twice (f : PGroup →* Two) (p : PGroup) : shearFn f (shearFn f p) = p := by
  have hz (s : F) : f (zz s) = 1 := by
    rcases binary s with rfl | rfl <;> simp [char_z]
  unfold shearFn
  rw [map_mul, hz, mul_one, mul_assoc, ← zz_add, CharTwo.add_self_eq_zero,
      zz_zero, mul_one]

private def fromChar (f : PGroup →* Two) : MulAut PGroup where
  toFun := shearFn f
  invFun := shearFn f
  left_inv := shear_twice f
  right_inv := shear_twice f
  map_mul' p q := by
    unfold shearFn
    rw [map_mul]
    change p*q * zz ((f p).toAdd + (f q).toAdd) = _
    rw [zz_add, mul_assoc, ← mul_assoc q, Subgroup.mem_center_iff.mp (zz_center _) q]
    simp only [mul_assoc]

theorem char_exists (f : PGroup →* Two) : ∃ c : D, ∀ p, ev p c = f p := by
  let m := PGroup.autEquiv.symm (fromChar f)
  have h : m ∈ XGroup.D := by
    apply (PGroup.marked m).mp
    unfold m
    rw [MulEquiv.apply_symm_apply, PGroup.mem_shears]
    intro p
    change p * zz (f p).toAdd = p ∨ p * zz (f p).toAdd = p * PGroup.z
    rcases binary (f p).toAdd with h | h <;> simp [h]
  refine ⟨⟨m,h⟩,?_⟩
  intro p
  apply toAdd.injective
  apply zz_inj
  apply mul_left_cancel (a := p)
  change p * zz (value p ⟨m,h⟩).toAdd = _
  rw [← eval_eq]
  exact DFunLike.congr_fun (PGroup.autEquiv.apply_symm_apply (fromChar f)) p

theorem eval_exists (f : PGroup →* U) : ∃ v, eval v = f := by
  let F' (j : I) : PGroup →* Two := MonoidHom.mk' (fun p => ofAdd ((f p).toAdd j))
    (fun p q => by dsimp only; rw [map_mul]; rfl)
  refine ⟨fun j => (char_exists (F' j)).choose,?_⟩
  apply MonoidHom.ext
  intro p
  apply toAdd.injective
  exact funext (fun j => congrArg toAdd ((char_exists (F' j)).choose_spec p))

end Characters

end Tower.SeedIso
