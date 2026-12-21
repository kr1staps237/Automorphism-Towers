import Tower.CohomBridge
import Tower.Exhaustion

/-!
# Automorphisms of the variable group

The assumptions describe Γ, its action on one copy of B, and its distinguished
subgroup. They make no assumption on the automorphisms of the semidirect product.
-/

namespace Tower.Variable
open Cohom Graph Shear SemidirectProduct Subgroup
variable {ι G : Type} [DecidableEq ι] [Fintype ι] [Group G] [Finite G]
variable {σ : G →* MulAut (V ι)} {n : ℕ}

structure Input (n : ℕ) (σ : G →* MulAut (V ι)) where
  data : Data (diagonal n σ) σ
  hd : 4 ≤ Fintype.card ι
  hn : 4 ≤ n
  act : ActionHyp σ
  comm : KernelCommutator σ data.i
  cent : ∀ y ∈ center G, y = 1 ∨ y = data.i b
  kc : KernelCenter σ data.i

variable (d : Input n σ)

omit [Finite G] in
theorem Input.vanish (q : G → (Fin n → V ι))
    (hq : ∀ g h, q (g*h) = q g * diagonal n σ g (q h)) (v : V ι) :
    q (d.data.i v) = 1 := by
  funext l
  exact restriction_zero d.hd d.act d.data d.comm (fun g => q g l)
    (fun g h => congrFun (hq g h) l) v

omit [Finite G] in
theorem Input.fixes (α : MulAut (H n σ)) :
    α (inr (d.data.i b)) = inr (d.data.i b) :=
  fixed_involution (socle d.act) (embedded d.data d.comm d.cent)
    (le_trans (by decide : 2 ≤ 4) d.hn) α

theorem Input.exhaust (α : MulAut (H n σ)) :
    ∃ (w : rows (diagonal n σ) σ) (a : MulAut (Fin n → V ι)) (η : MulAut G)
      (ha : ∀ g x, a (diagonal n σ g x) = diagonal n σ (η g) (a x))
      (q : cocycles (diagonal n σ) d.data.i),
      α = s d.data w * lift (diagonal n σ) a η ha * t (diagonal n σ) d.data.i q := by
  apply factor d.data α d.vanish
  exact graph (socle d.act) (embedded d.data d.comm d.cent) d.kc
    (le_trans (by decide : 2 ≤ 4) d.hn) α

omit [Finite G] [Fintype ι] [DecidableEq ι] in
theorem diag_one (hn : 0 < n) (g : G) :
    diagonal n σ g = 1 ↔ σ g = 1 := by
  constructor
  · intro h; apply MulEquiv.ext; intro v
    exact congrFun (DFunLike.congr_fun h (fun _ => v)) ⟨0,hn⟩
  · intro h
    apply MulEquiv.ext; intro x; funext j
    change σ g (x j) = x j
    rw [h]; rfl

omit [Finite G] in
theorem Input.center_kernel (x : G) : x ∈ d.data.i.range ↔
    diagonal n σ x = 1 ∧ ∀ g : G, diagonal n σ g = 1 → x * g = g * x := by
  have hn := (by omega : 0 < 4).trans_le d.hn
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨d.data.trivial v,?_⟩
    intro g hg
    have hh := d.data.equiv g v
    rw [(diag_one hn g).mp hg, MulAut.one_apply] at hh
    exact (mul_inv_eq_iff_eq_mul.mp hh.symm).symm
  · rintro ⟨hx,h⟩
    exact d.kc x ((diag_one hn x).mp hx)
      (fun g hg => (h g ((diag_one hn g).mpr hg)).symm)

theorem Input.exhaust_stabilizer (α : MulAut (H n σ)) :
    ∃ (w : rows (diagonal n σ) σ) (a : MulAut (Fin n → V ι)) (η : MulAut G)
      (ha : ∀ g x, a (diagonal n σ g x) = diagonal n σ (η g) (a x))
      (q : cocycles (diagonal n σ) d.data.i),
      (∀ x, η x ∈ d.data.i.range ↔ x ∈ d.data.i.range) ∧
      α = s d.data w * lift (diagonal n σ) a η ha * t (diagonal n σ) d.data.i q := by
  obtain ⟨w,a,η,ha,q,he⟩ := d.exhaust α
  exact ⟨w,a,η,ha,q, preserve d.data a η ha d.center_kernel,he⟩

/-- Packaging the two-element fixed line as an equivalence. -/
noncomputable def twoEquiv {T : Type} [One T] {x : T} (hn : x ≠ 1) (P : T → Prop)
    (h1 : P 1) (hx : P x) (h : ∀ y, P y → y = 1 ∨ y = x) :
    Bool ≃ { y // P y } := by
  classical
  exact {
    toFun := fun t => if t then ⟨x,hx⟩ else ⟨1,h1⟩
    invFun := fun y => decide (y.val = x)
    left_inv := by intro t; cases t <;> simp [Ne.symm hn]
    right_inv := by
      rintro ⟨y,hy⟩
      rcases h y hy with he | he <;> subst y <;> simp [Ne.symm hn] }

omit [Finite G] in
theorem Input.center_order (d : Input n σ) :
    Nat.card (center (H n σ)) = 2^(n+1) := by
  have hb := socle d.act
  have hne : d.data.i b ≠ 1 := fun he =>
    hb.nonzero (d.data.inj (he.trans (map_one _).symm))
  apply center_size
  · rintro ⟨z,hz⟩
    change σ z = 1
    rcases d.cent z hz with rfl | rfl
    · exact map_one _
    · exact d.data.trivialB _
  · let e := twoEquiv hb.nonzero (fun v => ∀ g, σ g v = v)
      (fun g => map_one _) hb.fixed hb.unique
    exact (Nat.card_congr e).symm.trans (by simp)
  · have hz : d.data.i b ∈ center G := by
      rw [mem_center_iff]
      intro g
      apply mul_inv_eq_iff_eq_mul.mp
      rw [← d.data.equiv, hb.fixed]
    let e := twoEquiv hne (fun z => z ∈ center G) (center G).one_mem hz d.cent
    exact (Nat.card_congr e).symm.trans (by simp)

omit [Finite G] in
theorem Input.center_exponent (d : Input n σ) (z : center (H n σ)) : z^2 = 1 := by
  let u := z.val
  have hu (x : H n σ) : x * u = u * x := mem_center_iff.mp z.property x
  have hr : u.right ∈ center G := mem_center_iff.mpr fun g =>
    congrArg SemidirectProduct.right (hu (inr g))
  have ht : σ u.right = 1 := by
    rcases d.cent _ hr with h | h
    · rw [h,map_one]
    · rw [h,d.data.trivialB]
  have twice (x : V ι) : x * x = 1 := by
    apply Multiplicative.toAdd.injective
    change x.toAdd + x.toAdd = 0
    have hh : (2 : F) = 0 := by decide
    rw [← two_smul F, hh, zero_smul]
  apply Subtype.ext
  change u ^ 2 = 1
  rw [pow_two]
  apply SemidirectProduct.ext
  · funext l
    change u.left l * σ u.right (u.left l) = 1
    rw [ht,MulAut.one_apply,twice]
  · change u.right * u.right = 1
    rcases d.cent _ hr with h | h
    · simp [h]
    · rw [h, ← map_mul, twice, map_one]

end Tower.Variable
