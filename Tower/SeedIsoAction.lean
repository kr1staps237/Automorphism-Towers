import Tower.SeedIsoData

/-!
# The homomorphism from the structured group to Aut(U × P)

Write an element as a product of a central vector and an element of P.
On the first factor use the parabolic action and on the second use the
designated characters together with the automorphism of P. The twisting
term in the product law is exactly the action of the row on the characters.
-/

noncomputable section
namespace Tower.SeedIso
open Start Construction Cohom Linear Multiplicative Subgroup Natural

def hor (u : U) : V I := ofAdd (u.toAdd, 0)
def inc (p : PGroup) : Hseed := (1,p)

def vecAct (t : T) (p : PGroup) : Hseed :=
  let y := PGroup.autEquiv t.left.right p
  (eval t.left.left y,y)

def run (t : T) (h : Hseed) : Hseed :=
  vecAct t h.2 * C (natural I t.right (hor h.1))

theorem run_hom (t : T) (h l : Hseed) :
    run t (h*l) = run t h * run t l := by
  have hv : vecAct t (h.2*l.2) = vecAct t h.2 * vecAct t l.2 := by
    unfold vecAct
    simp only [map_mul]; rfl
  have hh : hor (h.1*l.1) = hor h.1 * hor l.1 := by
    apply toAdd.injective
    exact Prod.ext rfl (zero_add _).symm
  unfold run
  rw [Prod.fst_mul,Prod.snd_mul,hv,hh,map_mul,map_mul,mul_assoc,
    ← mul_assoc (vecAct t l.2),mem_center_iff.mp (C_central _) (vecAct t l.2)]
  simp only [mul_assoc]

theorem run_inc (t : T) (p : PGroup) : run t (inc p) = vecAct t p := by
  change vecAct _ _ * C (natural _ _ 1) = _
  rw [map_one,map_one,mul_one]
  rfl

theorem run_center (t : T) (v : V I) : run t (C v) = C (natural I t.right v) := by
  have hv : vecAct t (C v).2 = C (ofAdd (line v.toAdd.2)) := by
    change (eval t.left.left (PGroup.autEquiv t.left.right (zz v.toAdd.2)),
      PGroup.autEquiv t.left.right (zz v.toAdd.2)) = (1, zz v.toAdd.2)
    rw [fix_zz, eval_zz]
  have hb : natural I t.right (ofAdd (line v.toAdd.2)) = ofAdd (line v.toAdd.2) := by
    rcases binary v.toAdd.2 with h|h
    · rw [h]; exact map_one _
    · rw [h]; exact Natural.fixes t.right
  have hs : ofAdd (line v.toAdd.2) * hor (C v).1 = v := by
    apply toAdd.injective
    change (0 + v.toAdd.1, v.toAdd.2 + 0) = v.toAdd
    rw [zero_add,add_zero]
  unfold run
  rw [hv, ← map_mul, ← hb, ← map_mul, hs]

theorem vec_comp (t s : T) (p : PGroup) :
    vecAct (t*s) p = run t (vecAct s p) := by
  let y := PGroup.autEquiv s.left.right p
  let w := t.right.left.toAdd
  let v := tensor d₀.exp t.right.right s.left.left
  let h := ∑ j, w j * (eval v y).toAdd j
  have hy : PGroup.autEquiv (t*s).left.right p =
      PGroup.autEquiv t.left.right y * zz h := by
    rw [mul_mid,map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply]
    change PGroup.autEquiv t.left.right (PGroup.autEquiv (d₀.j (dot w v)) y) = _
    rw [eval_dot,map_mul,fix_zz]
  have hc : C (natural I t.right (hor (eval s.left.left y))) = (eval v y,zz h) := by
    rw [Natural.formula]
    change (ofAdd (act t.right.right (eval s.left.left y).toAdd),
      zz ((∑ j, w j * act t.right.right (eval s.left.left y).toAdd j) + 0)) = _
    rw [add_zero]
    unfold h v
    rw [eval_tensor]
    rfl
  change (eval (t*s).left.left (PGroup.autEquiv (t*s).left.right p),
    PGroup.autEquiv (t*s).left.right p) =
    (eval t.left.left (PGroup.autEquiv t.left.right y), PGroup.autEquiv t.left.right y) *
    C (natural I t.right (hor (eval s.left.left y)))
  rw [hy,hc,map_mul,eval_zz,mul_one,mul_vec,eval_mul,eval_eqv]
  rfl

theorem run_one (h : Hseed) : run 1 h = h := by
  have h0 : eval 1 h.2 = 1 :=
    toAdd.injective (funext fun j => congrArg toAdd (map_one (ev h.2)))
  change (eval 1 (PGroup.autEquiv 1 h.2),PGroup.autEquiv 1 h.2) *
    C (natural I 1 (hor h.1)) = h
  rw [map_one,map_one,MulAut.one_apply,MulAut.one_apply,h0]
  change (1*h.1,h.2*zz 0) = h
  rw [one_mul,zz_zero,mul_one]

theorem run_comp (t s : T) (h : Hseed) :
    run (t*s) h = run t (run s h) := by
  change vecAct (t*s) h.2 * C (natural I (t*s).right (hor h.1)) =
    run t (vecAct s h.2 * C (natural I s.right (hor h.1)))
  rw [vec_comp, SemidirectProduct.mul_right, map_mul, MulAut.mul_apply,
    run_hom, run_center]

def realize : T →* Γ where
  toFun t :=
    { toFun := run t
      invFun := run t⁻¹
      left_inv h := by rw [← run_comp, inv_mul_cancel, run_one]
      right_inv h := by rw [← run_comp, mul_inv_cancel, run_one]
      map_mul' := run_hom t }
  map_one' := MulEquiv.ext run_one
  map_mul' t s := MulEquiv.ext (run_comp t s)

theorem realize_action (t : T) : σ (realize t) = Natural.onTotal I d₀ t := by
  apply MulEquiv.ext
  intro v
  apply C_inj
  rw [C_action]
  exact run_center t v

theorem realize_inj : Function.Injective realize := by
  apply (injective_iff_map_eq_one realize).mpr
  intro t ht
  have ha : t.right = 1 := Natural.faithful _ (by
    change Natural.onTotal I d₀ t = 1
    rw [← realize_action, ht, map_one])
  have hv (p : PGroup) : vecAct t p = inc p := by
    rw [← run_inc]
    exact DFunLike.congr_fun ht _
  have hm : t.left.right = 1 := by
    apply PGroup.autEquiv.injective
    rw [map_one]
    apply MulEquiv.ext
    intro p
    exact congrArg Prod.snd (hv p)
  refine SemidirectProduct.ext (SemidirectProduct.ext ?_ hm) ha
  funext j
  apply ev_sep
  intro p
  have he : eval t.left.left (PGroup.autEquiv t.left.right p) = 1 :=
    congrArg Prod.fst (hv p)
  rw [hm,map_one,MulAut.one_apply] at he
  exact congrArg (fun u : U => ofAdd (u.toAdd j)) he

end Tower.SeedIso
