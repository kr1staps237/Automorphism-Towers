import Mathlib.Logic.Equiv.Fin.Basic
import Tower.CenterAction
/-!
# Splitting a marked direct factor

A binary E in both coordinates of a datum becomes extra translations,
one copy of the natural module for each coordinate of E.
-/
noncomputable section
namespace Tower.Extend
open Tower.Construction Tower.Linear Tower.Natural Tower.Cohom Tower.Model
open SemidirectProduct Multiplicative
variable {M C : Type} [Group M] [CommGroup C] (d : Datum M C)
variable {n e : ℕ}

abbrev E (e : ℕ) := Fin e → C₂

def extended (e : ℕ) : Datum (M × E e) (C × E e) where
  exp x := Prod.ext (d.exp x.1) (funext fun _ => binary_exp _)
  ρ := {
    toFun m := MulEquiv.prodCongr (d.ρ m.1) (MulEquiv.refl _)
    map_one' := by
      apply MulEquiv.ext
      intro p
      exact Prod.ext (DFunLike.congr_fun (map_one d.ρ) p.1) rfl
    map_mul' x y := by
      apply MulEquiv.ext
      intro p
      exact Prod.ext (DFunLike.congr_fun (map_mul d.ρ x.1 y.1) p.1) rfl }
  j := MonoidHom.prodMap d.j (MonoidHom.id _)
  equiv m c := Prod.ext (d.equiv _ _)
    (show c.2 = m.2 * c.2 * m.2⁻¹ by rw [mul_comm m.2, mul_inv_cancel_right])
  trivial c := by
    apply MulEquiv.ext
    intro p
    exact Prod.ext (DFunLike.congr_fun (d.trivial c.1) p.1) rfl

def remove : Base (Fin n) (extended d e) →* Base (Fin n) d where
  toFun x := ⟨fun j => (x.left j).1,x.right.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def get (j : Fin e) : Base (Fin n) (extended d e) →* Base (Fin n) scalar where
  toFun x := ⟨fun k => (x.left k).2 j,x.right.2 j⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def extract (j : Fin e) : C × E e →* C₂ where
  toFun p := p.2 j
  map_one' := rfl
  map_mul' _ _ := rfl

theorem remove_act (p : Parabolic (Fin n)) (x : Base (Fin n) (extended d e)) :
    remove d (Construction.action (extended d e) p x) = Construction.action d p (remove d x) := by
  let f : C × E e →* C := MonoidHom.fst _ _
  apply SemidirectProduct.ext
  · exact tensor_natural (extended d e).exp d.exp f p.right x.left
  · have h := dot_natural f p.left.toAdd (tensor (extended d e).exp p.right x.left)
    rw [tensor_natural (extended d e).exp d.exp] at h
    exact congrArg (fun t => d.j t * x.right.1) h

theorem get_act (j : Fin e) (p : Parabolic (Fin n)) (x : Base (Fin n) (extended d e)) :
    get d j (Construction.action (extended d e) p x) =
      Construction.action scalar p (get d j x) := by
  apply SemidirectProduct.ext
  · exact tensor_natural (extended d e).exp scalar.exp (extract j) p.right x.left
  · have h := dot_natural (extract j) p.left.toAdd (tensor (extended d e).exp p.right x.left)
    rw [tensor_natural (extended d e).exp scalar.exp] at h
    exact congrArg (fun t => t * x.right.2 j) h

abbrev act (n : ℕ) := onTotal (Fin n) d

def recover (v : Fin e → V (Fin n)) (x : Total (Fin n) d) :
    Total (Fin n) (extended d e) :=
  ⟨⟨fun k => (x.left.left k,fun j => ofAdd ((v j).toAdd.1 k)),
    (x.left.right,fun j => ofAdd (v j).toAdd.2)⟩,x.right⟩

def toH (x : Total (Fin n) (extended d e)) : Graph.H e (act d n) :=
  ⟨fun j => plane (Fin n) (get d j x.left),⟨remove d x.left,x.right⟩⟩

def takeOut (n e : ℕ) : Total (Fin n) (extended d e) ≃* Graph.H e (act d n) where
  toFun := toH d
  invFun x := recover d x.left x.right
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · funext j
      change plane _ (get d j (x.left * Construction.action (extended d e) x.right y.left)) = _
      rw [map_mul,map_mul,get_act]
      rfl
    · refine SemidirectProduct.ext ?_ rfl
      change remove d (x.left * Construction.action (extended d e) x.right y.left) = _
      rw [map_mul,remove_act]; rfl

section Merge
variable {G B : Type} [Group G] [CommGroup B] (σ : G →* MulAut B)
abbrev nested (r e : ℕ) := Graph.H r (σ.comp (rightHom (φ := diagonal e σ)))

def together (r e : ℕ) (x : nested σ r e) : Graph.H (r+e) σ :=
  ⟨fun i => Sum.elim x.left x.right.left (finSumFinEquiv.symm i), x.right.right⟩

def merge (r e : ℕ) : nested σ r e ≃* Graph.H (r+e) σ where
  toFun := together σ r e
  invFun x := ⟨fun i => x.left (finSumFinEquiv (.inl i)),
    ⟨fun j => x.left (finSumFinEquiv (.inr j)), x.right⟩⟩
  left_inv x := by
    apply SemidirectProduct.ext
    · funext j; simp [together]
    · refine SemidirectProduct.ext ?_ rfl
      funext j; simp [together]
  right_inv x := by
    refine SemidirectProduct.ext ?_ rfl
    funext j
    obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective j
    cases k <;> simp [together]
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ rfl
    funext j
    change Sum.elim _ _ (finSumFinEquiv.symm j) =
      Sum.elim _ _ (finSumFinEquiv.symm j) *
        σ x.right.right (Sum.elim _ _ (finSumFinEquiv.symm j))
    cases finSumFinEquiv.symm j <;> rfl
end Merge

variable {G ι : Type} [Group G] [Finite G] [Fintype ι] [DecidableEq ι]
   {σ : G →* MulAut (V ι)} (D : Variable.Input n σ)

/-- An isomorphism of the two middle factors retaining the designated
subgroup suffices for the entire next step. -/
def step (p : Pair (datum D.data expV) (extended d e)) :
    F4 (Graph.H n σ) ≃* Graph.H (4+e) (act d n) := by
  let a := (p.total (Fin n)).trans (takeOut d n e)
  have h : ∀ x : Next D, nextAction D x = act d n (a x).right := fun _ => rfl
  let i : Graph.H 4 (nextAction D) ≃* nested (act d n) 4 e :=
    SemidirectProduct.congr (MulEquiv.refl _) a (by
      intro x
      apply MulEquiv.ext
      intro u
      funext j
      exact DFunLike.congr_fun (h x) (u j))
  exact ((nextIso D).symm.trans i).trans (merge (act d n) 4 e)
end Tower.Extend
end
