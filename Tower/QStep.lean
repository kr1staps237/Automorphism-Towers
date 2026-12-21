import Tower.Chain
import Tower.NextY
import Tower.QNormalized
import Tower.QShear
import Tower.QAction

/-!
# The stabilizer calculation for the successor pair

The parameter group is identified with the whole stabilizer. Its action,
the inner map, and the preimage of the shears are retained in a new Link.
-/
noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup SemidirectProduct
open Tower.Iteration Tower.Extend
variable {Y H ι : Type} [Group Y] [CommGroup H] [Fintype ι] [DecidableEq ι]
   {y : Datum Y H} (hy : Good y)

def intoL (ι : Type) [Fintype ι] [DecidableEq ι] (hy : Good y) :
    Total ι (qSystem y hy).datum →* Model.L (nextQ y ι).j where
  toFun x :=
    ⟨((dQ (nextY y ι)).ρ ((distribute y hy ι x).1,(distribute y hy ι x).2.1),
        (qSystem y hy).realize ι x),q_action y hy x⟩
  map_one' := by
    apply Model.L_ext (nextQ_inj y ι)
    exact map_one ((qSystem y hy).realize ι)
  map_mul' x z := by
    apply Model.L_ext (nextQ_inj y ι)
    exact map_mul ((qSystem y hy).realize ι) x z

variable [Finite Y] [Finite H]

def ontoL (hy : Good y) (hd : 4 ≤ Fintype.card ι) :
    Total ι (qSystem y hy).datum ≃* Model.L (nextQ y ι).j := by
  apply MulEquiv.ofBijective (intoL ι hy)
  constructor
  · intro x z h
    exact (qSystem y hy).realize_injective hd (congrArg (fun p => p.val.2) h)
  · intro p
    obtain ⟨x,hx⟩ := q_realize_surj y hy hd p.val.2 (Model.L_mem p)
    exact ⟨x,Model.L_ext (nextQ_inj y ι) hx⟩

def reindex {e : ℕ} (u : Extra Y ≃* E e) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (XGroup × Ynext y ι × Extra Y) ≃* ((XGroup × Ynext y ι) × E e) where
  toFun x := ((x.1,x.2.1),u x.2.2)
  invFun x := (x.1.1,x.1.2,u.symm x.2)
  left_inv _ := Prod.ext rfl (Prod.ext rfl (u.symm_apply_apply _))
  right_inv _ := Prod.ext rfl (u.apply_symm_apply _)
  map_mul' _ _ := Prod.ext rfl (map_mul u _ _)

variable {e : ℕ} (u : Extra Y ≃* E e) (hd : 4 ≤ Fintype.card ι)

def identify (hy : Good y) (hd : 4 ≤ Fintype.card ι) (u : Extra Y ≃* E e) :
    Model.L (nextQ y ι).j ≃* ((XGroup × Ynext y ι) × E e) :=
  (ontoL hy hd).symm.trans ((distribute y hy ι).trans (reindex (y := y) u ι))

theorem identify_map (x : Total ι (qSystem y hy).datum) :
    identify hy hd u (ontoL hy hd x) = reindex (y := y) u ι (distribute y hy ι x) := by
  rw [identify,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,MulEquiv.trans_apply]

theorem identify_shears (p : Model.L (nextQ y ι).j) :
    (∀ x, p.val.2 x * x⁻¹ ∈ center (Qnext y ι)) ↔
      (identify hy hd u p).1.1 ∈ XGroup.D ∧ (identify hy hd u p).1.2 = 1 := by
  obtain ⟨x,rfl⟩ := (ontoL hy hd).surjective p
  rw [identify_map]
  exact qShear_next y hy hd x

theorem identify_act (p : Model.L (nextQ y ι).j) (r : Coef (Hnext ι)) :
    p.val.1 r = (dQ (nextY y ι)).ρ (identify hy hd u p).1 r := by
  obtain ⟨x,rfl⟩ := (ontoL hy hd).surjective p
  rw [identify_map]
  rfl

theorem identify_inner (r : Coef (Hnext ι)) :
    identify hy hd u (Recover.inner (nextQ y ι) r) =
      ((dQ (nextY y ι)).j r,1) := by
  let a : XGroup × Ynext y ι × Extra Y := (zpow r.1.1, jY y ι r.2,1)
  have h : Recover.inner (nextQ y ι) r =
      ontoL hy hd ((distribute y hy ι).symm a) :=
    Model.L_ext (nextQ_inj y ι) (q_inner_formula y hy r).symm
  rw [h,identify_map,MulEquiv.apply_symm_apply]
  exact Prod.ext rfl (map_one u)

/-- The next marked stabilizer. The arbitrary equivalence u just lists
the binary characters of Y together with the extra bit. -/
def nextLink (hy : Good y) (hd : 4 ≤ Fintype.card ι) (u : Extra Y ≃* E e) :
    Link (nextQ y ι) (f,1) (nextY y ι) e where
  η := identify hy hd u
  ℓ := MulEquiv.refl _
  line := rfl
  inner := identify_inner hy u hd
  act := identify_act hy u hd
  shears := identify_shears hy u hd

omit [Finite Y] [Finite H] in
theorem nextValid (hy : Good y) (hd : 4 ≤ Fintype.card ι) :
    Valid (nextQ y ι) (f,1) :=
  ⟨nextQ_inj y ι, nextQ_nez ι, nextQ_center y hy hd, nextQ_comm y ι⟩

end Tower.Aux
end
