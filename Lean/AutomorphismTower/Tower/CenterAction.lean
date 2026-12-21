import Tower.AutModel
import Tower.Natural

/-!
# The center action and the formula for F₄

In the isomorphism of the full automorphism group, the action on the center
is obtained by projection to the parabolic subgroup. The proof computes the
action of each of the four factors.
-/
noncomputable section
namespace Tower.Model
open SemidirectProduct Cohom Linear Multiplicative Variable Natural Subgroup
variable {ι G : Type} [Group G] [Fintype ι] [DecidableEq ι]
variable {σ : G →* MulAut (V ι)} {n : ℕ} (d : Input n σ)

abbrev Next (d : Input n σ) := Construction.Total (Fin n) (datum d.data expV)
abbrev nextAction (d : Input n σ) := onTotal (Fin n) (datum d.data expV)

def point (d : Input n σ) (v : V (Fin n)) : Graph.H n σ :=
  ⟨fun j => mask (v.toAdd.1 j) b, d.data.i (mask v.toAdd.2 b)⟩

include d in
theorem line_fixed (c : F) (g : G) :
    σ g (mask c b) = mask c b := by
  by_cases h : c = 0
  · simp [mask,h]
  · simpa [mask,h] using d.act.fixes g

theorem point_central (v : V (Fin n)) : point d v ∈ center (Graph.H n σ) := by
  rw [mem_center_iff]
  intro x
  apply SemidirectProduct.ext
  · funext j
    change x.left j * σ x.right (mask (v.toAdd.1 j) b) =
      mask (v.toAdd.1 j) b * σ (d.data.i (mask v.toAdd.2 b)) (x.left j)
    rw [line_fixed d,d.data.trivialB,MulAut.one_apply,mul_comm]
  · apply mul_inv_eq_iff_eq_mul.mp
    change x.right * d.data.i (mask v.toAdd.2 b) * x.right⁻¹ = _
    rw [← d.data.equiv, line_fixed d]; rfl

def points : V (Fin n) →* center (Graph.H n σ) where
  toFun v := ⟨point d v,point_central d v⟩
  map_one' := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext j
      exact show mask (0 : F) b = (1 : V ι) by simp [mask]
    · exact show d.data.i (mask (0 : F) b) = 1 by simp [mask]
  map_mul' v w := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext j
      change mask (v.toAdd.1 j + w.toAdd.1 j) b = mask (v.toAdd.1 j) b *
        σ (d.data.i (mask v.toAdd.2 b)) (mask (w.toAdd.1 j) b)
      rw [d.data.trivialB,MulAut.one_apply,mask_add expV]
    · change d.data.i (mask (v.toAdd.2 + w.toAdd.2) b) = _
      rw [mask_add expV,map_mul]; rfl

theorem mask_inj (ι : Type) : Function.Injective (fun c : F => mask c (b (ι := ι))) := by
  have bin : ∀ c : F, c = 0 ∨ c = 1 := by decide
  have hb : (b : V ι) ≠ 1 := by
    intro h
    exact one_ne_zero (congrArg (fun x : V ι => x.toAdd.2) h)
  intro x y he
  rcases bin x with rfl | rfl <;> rcases bin y with rfl | rfl <;>
    simp [mask,hb,Ne.symm hb] at he ⊢

def centerIso (d : Input n σ) : V (Fin n) ≃* center (Graph.H n σ) := by
  apply MulEquiv.ofBijective (points d)
  have hi : Function.Injective (points d) := by
    intro x y h
    apply toAdd.injective
    apply Prod.ext
    · exact funext fun j => mask_inj ι (congrArg (fun z => z.val.left j) h)
    · exact mask_inj ι (d.data.inj (congrArg (fun z => z.val.right) h))
  have hc : Nat.card (V (Fin n)) = Nat.card (center (Graph.H n σ)) := by
    rw [d.center_order]
    change Nat.card ((Fin n → F) × F) = _
    rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card,pow_succ]
  haveI : Finite (center (Graph.H n σ)) := (Nat.card_pos_iff.mp (hc ▸ (Nat.card_pos (α := V (Fin n))))).2
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨hi,hc⟩

theorem mask_dot {C : Type} [CommGroup C] (h : ∀ c : C, c*c=1) (c : C)
    (w x : Vec (Fin n)) :
    dot w (fun j => mask (x j) c) = mask (∑ j, w j * x j) c := by
  rw [mask_sum h]
  apply Finset.prod_congr rfl
  intro j _
  have hf : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases hf (w j) with he|he <;> simp [mask,he]

theorem K_point (k : G₂ (Fin n)) (x : V (Fin n)) :
    K σ expV k (point d x) = point d (natural (Fin n) (inr k) x) := by
  rw [formula_mat]
  exact SemidirectProduct.ext (tensor_pure expV k _ _) rfl

theorem S_point (w : Construction.W (Fin n)) (x : V (Fin n)) :
    S d.data expV w (point d x) = point d (natural (Fin n) (inl w) x) := by
  rw [formula_row]
  refine SemidirectProduct.ext rfl ?_
  change d.data.i (dot w.toAdd (fun j => mask (x.toAdd.1 j) b)) *
    d.data.i (mask x.toAdd.2 b) =
    d.data.i (mask ((∑ j, w.toAdd j * x.toAdd.1 j) + x.toAdd.2) b)
  rw [mask_dot expV,mask_add expV,map_mul]

theorem U_b (p : L d.data.i) : p.val.1 b = b := by
  have ht : ∀ g, σ g (p.val.1 b) = p.val.1 b := by
    intro g
    obtain ⟨h,rfl⟩ := p.val.2.surjective g
    rw [← equivariant d.data, d.act.fixes]
  exact ((socle d.act).unique _ ht).resolve_left
    (fun h => (socle d.act).nonzero (p.val.1.injective (h.trans (map_one _).symm)))

theorem U_point (p : L d.data.i) (x : V (Fin n)) :
    U d.data p (point d x) = point d x := by
  have he (c : F) : p.val.1 (mask c b) = mask c b := by
    by_cases hc : c = 0 <;> simp [mask,hc,U_b d p]
  refine SemidirectProduct.ext (funext fun j => he (x.toAdd.1 j)) ?_
  change p.val.2 (d.data.i (mask x.toAdd.2 b)) = _
  rw [p.property,he]; rfl

theorem R_point (v : Fin n → T σ d.data.i) (x : V (Fin n)) :
    R d.data v (point d x) = point d x := by
  refine SemidirectProduct.ext ?_ rfl
  change (point d x).left * (pack d.data.i v).val (d.data.i (mask x.toAdd.2 b)) = _
  rw [(pack d.data.i v).property.2, mul_one]

theorem on_center [Finite G] (g : Next d) (x : V (Fin n)) :
    fullAut d g (point d x) = point d (nextAction d g x) := by
  change realize d.data expV g (point d x) = point d (natural (Fin n) g.right x)
  rw [unroll, MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply, K_point,
    S_point, U_point, R_point, ← MulAut.mul_apply, ← map_mul, inl_left_mul_inr_right]

def centerPower (r : ℕ) :
    (Fin r → V (Fin n)) ≃* (Fin r → center (Graph.H n σ)) where
  toFun v l := centerIso d (v l)
  invFun z l := (centerIso d).symm (z l)
  left_inv v := funext fun l => (centerIso d).symm_apply_apply (v l)
  right_inv z := funext fun l => (centerIso d).apply_symm_apply (z l)
  map_mul' _ _ := funext fun _ => map_mul _ _ _

/-- The form of F₄ immediately before splitting off the elementary abelian
factor. The action on each of the four copies is through the same projection. -/
def nextIso [Finite G] :
    Graph.H 4 (nextAction d) ≃* F4 (Graph.H n σ) := by
  apply SemidirectProduct.congr (centerPower d 4) (fullAut d)
  intro g
  apply MulEquiv.ext
  intro x
  exact funext fun j => Subtype.ext (on_center d g (x j)).symm

end Tower.Model
end
