import Tower.Variable
import Tower.Natural

/-!
# The embedded module for the group with a marked subgroup

Let the injection of the elementary abelian group R into Q be the map j
of a coefficient datum. Suppose that j z generates the two-element center of Q
and is a commutator in Q. We construct all the input data for the
automorphism calculation of the variable group, including the identification
of the center of the action kernel. Finiteness of Q is unnecessary here.
-/

namespace Tower.Marked
open Construction Cohom Linear Multiplicative SemidirectProduct Subgroup

variable {ι Q R : Type} [Group Q] [CommGroup R] (d : Datum Q R) (z : R)

/-- The base coordinates of the embedded module. -/
def base : V ι →* Base ι d where
  toFun v := ⟨fun j => mask (v.toAdd.1 j) z, d.j (mask v.toAdd.2 z)⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext j
      change mask 0 z = 1
      simp [mask]
    · change d.j (mask 0 z) = 1
      simp [mask]
  map_mul' v w := by
    apply SemidirectProduct.ext
    · rw [mul_left]
      change (fun j => mask (v.toAdd.1 j + w.toAdd.1 j) z) =
        (fun j => mask (v.toAdd.1 j) z) *
          baseAct ι d (d.j (mask v.toAdd.2 z)) (fun j => mask (w.toAdd.1 j) z)
      rw [baseAct_j, MulAut.one_apply]
      exact funext fun j => mask_add d.exp _ _ _
    · change d.j (mask (v.toAdd.2 + w.toAdd.2) z) =
        d.j (mask v.toAdd.2 z) * d.j (mask w.toAdd.2 z)
      rw [mask_add d.exp, map_mul]

private theorem binary (a : F) : a = 0 ∨ a = 1 := by revert a; decide

private theorem mask_inj (hz : z ≠ 1) : Function.Injective (fun a : F => mask a z) := by
  intro a b h
  rcases binary a with ha|ha <;> rcases binary b with hb|hb <;>
    simp [mask, ha, hb, hz, Ne.symm hz] at h ⊢

private theorem central_mask (hz : d.j z ∈ center Q) (s : F) : d.j (mask s z) ∈ center Q := by
  rcases binary s with rfl|rfl <;> simp [mask, hz]

theorem fixes_mask (hj : Function.Injective d.j) (hz : d.j z ∈ center Q) (m : Q) (s : F) :
    d.ρ m (mask s z) = mask s z := by
  apply hj
  rw [d.equiv, mem_center_iff.mp (central_mask d z hz s) m, mul_inv_cancel_right]

theorem base_central (hj : Function.Injective d.j) (hz : d.j z ∈ center Q)
    (v : V ι) : base d z v ∈ center (Base ι d) := by
  rw [mem_center_iff]
  intro x
  apply SemidirectProduct.ext
  · let u := fun j => mask (v.toAdd.1 j) z
    have hu : baseAct ι d x.right u = u :=
      funext fun j => fixes_mask d z hj hz x.right (v.toAdd.1 j)
    change x.left * baseAct ι d x.right u =
      u * baseAct ι d (d.j (mask v.toAdd.2 z)) x.left
    rw [hu, baseAct_j, MulAut.one_apply, mul_comm]
  · exact mem_center_iff.mp (central_mask d z hz v.toAdd.2) x.right

variable [Fintype ι] [DecidableEq ι]

/-- The marked embedding, with scalar coordinate applied to j z. -/
def i : V ι →* Total ι d := inl.comp (base d z)

theorem i_apply (u : Vec ι) (s : F) :
    i d z (ofAdd (u,s)) = (⟨⟨fun j => mask (u j) z, d.j (mask s z)⟩,1⟩ : Total ι d) := rfl

@[simp] theorem i_vec (v : V ι) : (i d z v).left.left = fun j => mask (v.toAdd.1 j) z := rfl
@[simp] theorem i_mid (v : V ι) : (i d z v).left.right = d.j (mask v.toAdd.2 z) := rfl
@[simp] theorem i_right (v : V ι) : (i d z v).right = 1 := rfl

@[simp] theorem i_b : i d z (b : V ι) = mid d (d.j z) := by
  refine SemidirectProduct.ext (SemidirectProduct.ext ?_ ?_) rfl
  · funext j
    change mask 0 z = 1
    simp [mask]
  · change d.j (mask 1 z) = d.j z
    simp [mask]

theorem i_injective (hj : Function.Injective d.j) (hz : z ≠ 1) :
    Function.Injective (i (ι := ι) d z) := by
  intro x y h
  apply toAdd.injective
  apply Prod.ext
  · exact funext fun j => mask_inj z hz (congrArg (fun a => a.left.left j) h)
  · exact mask_inj z hz (hj (congrArg (fun a => a.left.right) h))

omit [DecidableEq ι] in
include d in
theorem dot_pure (w x : Vec ι) :
    dot w (fun j => mask (x j) z) = mask (∑ j, w j * x j) z := by
  unfold dot
  rw [mask_sum d.exp]
  apply Finset.prod_congr rfl
  intro j _
  rcases binary (w j) with h|h <;> simp [mask, h]

theorem base_action (p : Parabolic ι) (v : V ι) :
    action d p (base d z v) = base d z (Natural.natural ι p v) := by
  rw [Natural.formula]
  apply SemidirectProduct.ext
  · exact tensor_pure d.exp p.right v.toAdd.1 z
  · change d.j (dot p.left.toAdd (tensor d.exp p.right (fun j => mask (v.toAdd.1 j) z))) *
      d.j (mask v.toAdd.2 z) = d.j (mask
        ((∑ j, p.left.toAdd j * act p.right v.toAdd.1 j) + v.toAdd.2) z)
    rw [tensor_pure d.exp, dot_pure d z, mask_add d.exp, map_mul]

theorem i_equiv (hj : Function.Injective d.j) (hz : d.j z ∈ center Q)
    (g : Total ι d) (v : V ι) :
    i d z (Natural.onTotal ι d g v) = g * i d z v * g⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  apply SemidirectProduct.ext
  · rw [mul_left, mul_left]
    change base d z (Natural.natural ι g.right v) * action d 1 g.left =
      g.left * action d g.right (base d z v)
    rw [map_one, MulAut.one_apply, base_action]
    exact (mem_center_iff.mp (base_central d z hj hz _) g.left).symm
  · rw [mul_right, mul_right, i_right, i_right, one_mul, mul_one]

theorem kernel_iff (x : Total ι d) : Natural.onTotal ι d x = 1 ↔ x.right = 1 := by
  change Natural.natural ι x.right = 1 ↔ _
  exact ⟨Natural.faithful x.right, fun h => by rw [h, map_one]⟩

theorem i_trivial (v : V ι) : Natural.onTotal ι d (i d z v) = 1 := (kernel_iff d _).mpr rfl

def data (n : ℕ) (hj : Function.Injective d.j) (hz : z ≠ 1) (hc : d.j z ∈ center Q) :
    Shear.Data (diagonal n (Natural.onTotal ι d)) (Natural.onTotal ι d) where
  i := i d z
  inj := i_injective d z hj hz
  equiv := i_equiv d z hj hc
  trivial v := by
    apply MulEquiv.ext
    intro x
    funext j
    change Natural.onTotal ι d (i d z v) (x j) = x j
    rw [i_trivial, MulAut.one_apply]

/-- The commutator in Q lifts to a commutator inside the action kernel. -/
theorem kernel_commutator (hcomm : ∃ a b : Q, a*b = d.j z * (b*a)) :
    KernelCommutator (Natural.onTotal ι d) (i d z) := by
  obtain ⟨a,c,hac⟩ := hcomm
  refine ⟨mid d a, mid d c, (kernel_iff d _).mpr rfl, (kernel_iff d _).mpr rfl, ?_⟩
  rw [i_b, ← map_mul, ← map_mul, ← map_mul, hac]

variable (hc : ∀ q : Q, q ∈ center Q ↔ q = 1 ∨ q = d.j z)

include hc in
/-- The center consists of the identity and the embedded fixed vector. -/
theorem total_center (hd : 4 ≤ Fintype.card ι) (g : Total ι d) :
    g ∈ center (Total ι d) ↔ g = 1 ∨ g = i d z b := by
  rw [i_b]
  constructor
  · intro h
    obtain ⟨he,hm,_⟩ := (Construction.center_iff d hd g).mp h
    rcases (hc _).mp hm with h1|hz
    · exact Or.inl (by rw [he,h1,map_one])
    · exact Or.inr (by rw [he,hz])
  · rintro (rfl | rfl)
    · exact (center _).one_mem
    · exact (mid_center_iff d hd _).mpr ⟨(hc _).mpr (Or.inr rfl), d.trivial z⟩

private theorem central_coords (g : Total ι d) (hg : g.right = 1)
    (hm : ∀ m, mid d m * g = g * mid d m) :
    g.left.right ∈ center Q ∧ ∀ j, d.j (g.left.left j) ∈ center Q := by
  constructor
  · rw [mem_center_iff]
    intro m
    have h := congrArg (fun x => x.left.right) (hm m)
    change ((mid d m * g).left).right = ((g * mid d m).left).right at h
    rw [mul_left, mul_left, mid_right, hg, map_one, MulAut.one_apply, MulAut.one_apply] at h
    exact h
  · intro j
    apply mem_center_iff.mpr
    intro m
    have h := congrArg SemidirectProduct.left (hm m)
    rw [mul_left, mul_left, mid_right, hg, map_one, MulAut.one_apply, MulAut.one_apply,
      mid_left] at h
    have h' := congrArg SemidirectProduct.left h
    rw [mul_left, mul_left, left_inr, right_inr, one_mul, map_one, mul_one] at h'
    have hfix : d.ρ m (g.left.left j) = g.left.left j := congrFun h' j
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← d.equiv, hfix]

include hc in
private theorem marked_coord (q : Q) (hq : q ∈ center Q) : ∃ s : F, d.j (mask s z) = q := by
  rcases (hc _).mp hq with rfl|rfl
  · exact ⟨0, by simp [mask]⟩
  · exact ⟨1, by simp [mask]⟩

include hc in
/-- Within the action kernel, centralizing the middle group alone forces
membership in the embedded module. -/
theorem kernel_center (hj : Function.Injective d.j) :
    Graph.KernelCenter (Natural.onTotal ι d) (i d z) := by
  intro g hker hcent
  have hg := (kernel_iff d g).mp hker
  obtain ⟨hmid,hvec⟩ := central_coords d g hg
    (fun m => hcent (mid d m) ((kernel_iff d _).mpr rfl))
  obtain ⟨s,hs⟩ := marked_coord d z hc _ hmid
  have coord (j : ι) : ∃ c : F, mask c z = g.left.left j := by
    obtain ⟨c,h⟩ := marked_coord d z hc _ (hvec j)
    exact ⟨c,hj h⟩
  refine ⟨ofAdd (fun j => (coord j).choose,s),
    SemidirectProduct.ext (SemidirectProduct.ext ?_ hs) hg.symm⟩
  exact funext fun j => (coord j).choose_spec

/-- Construct all hypotheses of the calculation of the full automorphism
group of the variable semidirect product. -/
def input (n : ℕ) (hj : Function.Injective d.j) (hz : z ≠ 1)
    (hc : ∀ q : Q, q ∈ center Q ↔ q = 1 ∨ q = d.j z)
    (hcomm : ∃ a b : Q, a*b = d.j z * (b*a))
    (hd : 4 ≤ Fintype.card ι) (hn : 4 ≤ n) :
    Variable.Input n (Natural.onTotal ι d) where
  data := data d z n hj hz ((hc _).mpr (Or.inr rfl))
  hd := hd
  hn := hn
  act := Natural.actionHyp d
  comm := kernel_commutator d z hcomm
  cent g := (total_center d z hc hd g).mp
  kc := kernel_center d z hc hj

@[simp] theorem input_i (n : ℕ) (hj : Function.Injective d.j) (hz : z ≠ 1)
    (hc : ∀ q : Q, q ∈ center Q ↔ q = 1 ∨ q = d.j z)
    (hcomm : ∃ a b : Q, a*b = d.j z * (b*a))
    (hd : 4 ≤ Fintype.card ι) (hn : 4 ≤ n) :
    (input d z n hj hz hc hcomm hd hn).data.i = i d z := rfl

end Tower.Marked
