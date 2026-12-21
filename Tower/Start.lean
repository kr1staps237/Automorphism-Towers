import Tower.StartBase
import Tower.Bits

set_option maxHeartbeats 4000000

/-!
# The first instance of the variable group

The parity of the C₄ coordinate is intrinsic. Its kernel consists of the
elements whose square is central. Every automorphism therefore preserves
the parity. This gives the equivariant embedding of the center into Γ.
To recover the center of the action kernel, we use the orbit of a single
element under the automorphisms of P that act trivially on U.
-/

noncomputable section
namespace Tower.Start
open Cohom Subgroup Multiplicative

/-- The parity of the exponent of the generator of C₄. -/
def parity (p : Hseed) : Bool := p.2.val.getLsbD 3

def x : Hseed := (1, ⟨8⟩)

theorem parity_mul (p q : Hseed) : parity (p*q) = (parity p ^^ parity q) := by
  rcases p with ⟨_,⟨p⟩⟩
  rcases q with ⟨_,⟨q⟩⟩
  change (Seed.mul p q).getLsbD 3 = (p.getLsbD 3 ^^ q.getLsbD 3)
  unfold Seed.mul Seed.rotate Seed.jordan Seed.P at *
  tower_bits

theorem parity_iff (p : Hseed) :
    parity p = false ↔ p * p ∈ center Hseed := by
  rw [central]
  rcases p with ⟨_,⟨p⟩⟩
  have he : p.getLsbD 3 = false ↔ Seed.mul p p = 0 ∨ Seed.mul p p = 1 := by
    unfold Seed.mul Seed.rotate Seed.jordan Seed.P at *
    tower_bits
  exact he.trans ⟨fun h => h.imp (fun e => PGroup.ext e) (fun e => PGroup.ext e),
    fun h => h.imp (congrArg PGroup.val) (congrArg PGroup.val)⟩

theorem parity_action (g : Γ) (p : Hseed) : parity (g p) = parity p := by
  have he : parity (g p) = false ↔ parity p = false := by
    rw [parity_iff, parity_iff, ← map_mul]
    constructor
    · intro h
      have hp : g.symm (g (p*p)) ∈ center Hseed := (centerCongr g.symm ⟨_,h⟩).property
      rwa [g.symm_apply_apply] at hp
    · intro h
      exact (centerCongr g ⟨_,h⟩).property
  simpa using he

theorem parity_central {p : Hseed} (hp : p ∈ center Hseed) : parity p = false :=
  (parity_iff p).mpr ((center Hseed).mul_mem hp hp)

def twist (v : V I) (p : Hseed) : Hseed :=
  if parity p then C v * p else p

theorem twist_x (v : V I) : twist v x = C v * x := rfl

theorem twist_mul (v : V I) (p q : Hseed) :
    twist v (p*q) = twist v p * twist v q := by
  have hc := mem_center_iff.mp (C_central v) p
  unfold twist
  rw [parity_mul]
  cases parity p <;> cases parity q <;> simp only [Bool.false_xor, Bool.true_xor,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
  · rw [← mul_assoc, ← hc, mul_assoc]
  · rw [mul_assoc]
  · rw [mul_assoc, ← mul_assoc p, hc, mul_assoc, ← mul_assoc (C v) (C v),
      C_twice, one_mul]

theorem twist_comp (v w : V I) (p : Hseed) :
    twist v (twist w p) = twist (v*w) p := by
  unfold twist
  cases hp : parity p <;> simp [hp, parity_mul, parity_central (C_central w), map_mul, mul_assoc]

theorem twist_one (p : Hseed) : twist 1 p = p := by simp [twist]

theorem twist_twice (v : V I) (p : Hseed) : twist v (twist v p) = p := by
  rw [twist_comp, twice, twist_one]

/-- The embedding v ↦ (p ↦ C(v)^{parity(p)} p). -/
def i : V I →* Γ where
  toFun v :=
    { toFun := twist v
      invFun := twist v
      left_inv := twist_twice v
      right_inv := twist_twice v
      map_mul' := twist_mul v }
  map_one' := MulEquiv.ext twist_one
  map_mul' v w := MulEquiv.ext (fun p => (twist_comp v w p).symm)

theorem i_inj : Function.Injective i := by
  intro v w h
  have he : C v * x = C w * x := DFunLike.congr_fun h x
  exact C_inj (mul_right_cancel he)

theorem i_equiv (g : Γ) (v : V I) : i (σ g v) = g * i v * g⁻¹ := by
  apply (mul_inv_eq_iff_eq_mul.mpr _).symm
  apply MulEquiv.ext
  intro p
  change g (twist v p) = twist (σ g v) (g p)
  unfold twist
  rw [parity_action, C_action]
  cases parity p <;> simp

theorem i_trivial (v : V I) : σ (i v) = 1 := by
  apply (ker_iff _).mpr
  intro p hp
  change twist v p = p
  simp [twist, parity_central hp]

def data : Shear.Data (diagonal 4 σ) σ where
  i := i
  inj := i_inj
  equiv := i_equiv
  trivial v := (Variable.diag_one (by decide : 0 < 4) _).mpr (i_trivial v)


/-- The lift of the unitriangular group into Γ. -/
def embedX : XGroup →* Γ := lift.comp PGroup.autEquiv.toMonoidHom

theorem embedX_ker (m : XGroup) : σ (embedX m) = 1 := ker_lift _

private theorem act_z (p : Seed.P) :
    Seed.act 32 p = if p.getLsbD 3 then Seed.mul 1 p else p := by
  unfold Seed.act Seed.mul Seed.rotate Seed.jordan Seed.P at *
  tower_bits

theorem i_b : i b = embedX XGroup.z := by
  apply MulEquiv.ext
  intro p
  change twist b p = (p.1, PGroup.autEquiv XGroup.z p.2)
  unfold twist
  rw [C_b]
  have he := act_z p.2.val
  cases hp : parity p
  · change p.2.val.getLsbD 3 = false at hp
    rw [hp, ite_eq_right (by decide : false ≠ true)] at he
    exact Prod.ext rfl (PGroup.ext he.symm)
  · change p.2.val.getLsbD 3 = true at hp
    rw [hp, ite_eq_left rfl] at he
    exact Prod.ext (one_mul p.1) (PGroup.ext he.symm)

theorem comm : KernelCommutator σ i := by
  obtain ⟨p,q,h⟩ := XGroup.involution.2.2
  refine ⟨embedX p, embedX q, embedX_ker _, embedX_ker _, ?_⟩
  have h' := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_iff_eq_mul.mp h)
  rw [mul_assoc] at h'
  rw [i_b, ← map_mul, ← map_mul, ← map_mul, h']

theorem ker_inner (p : Hseed) : σ (MulAut.conj p) = 1 := by
  apply (ker_iff _).mpr
  intro q hq
  rw [MulAut.conj_apply, mem_center_iff.mp hq p, mul_inv_cancel_right]

/-- Commuting with all inner automorphisms forces the displacements
to lie in the center of Hseed. -/
theorem displacement (g : Γ)
    (hg : ∀ t : Γ, σ t = 1 → t * g = g * t) (p : Hseed) :
    g p * p⁻¹ ∈ center Hseed := by
  rw [← ker_conj, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  apply mul_right_cancel (b := g)
  rw [hg _ (ker_inner p)]
  apply MulEquiv.ext
  intro q
  change g p * g q * (g p)⁻¹ = g (p * q * p⁻¹)
  rw [map_mul, map_mul, map_inv]

/-- All elements of P with odd exponent of x are images of x.
Take the second generator to itself and use the explicit inverse
parameterization of the seed automorphisms. -/
theorem odd_orbit (q : PGroup) (h : q.val.getLsbD 3 = true) :
    ∃ g : MulAut PGroup, g ⟨8⟩ = q := by
  have hn : Seed.mul (Seed.mul q.val q.val) 4 ≠ Seed.mul 4 (Seed.mul q.val q.val) := by
    rcases q with ⟨q⟩
    change q.getLsbD 3 = true at h
    change Seed.mul (Seed.mul q q) 4 ≠ Seed.mul 4 (Seed.mul q q)
    unfold Seed.mul Seed.rotate Seed.jordan Seed.P at *
    tower_bits
  have hx := (Seed.images q.val 4 (by decide) hn).1
  exact ⟨PGroup.autEquiv ⟨Seed.decode q.val 4⟩, PGroup.ext hx⟩

theorem kc : Graph.KernelCenter σ i := by
  intro g hg hcomm
  obtain ⟨v,hv⟩ := C_range (displacement g hcomm x)
  have hx : g x = C v * x := mul_inv_eq_iff_eq_mul.mp hv.symm
  have hodd (p : Hseed) (hp : parity p = true) : g p = C v * p := by
    obtain ⟨f,hf⟩ := odd_orbit p.2 hp
    have hfx : g (lift f x) = C v * lift f x := by
      have he : lift f (g x) = g (lift f x) :=
        DFunLike.congr_fun (hcomm _ (ker_lift f)) x
      rw [← he, hx, map_mul, (ker_iff _).mp (ker_lift f) _ (C_central v)]
    have hc : (p.1, (1:PGroup)) ∈ center Hseed :=
      (central _).mpr (Or.inl rfl)
    have hpx : (p.1, (1:PGroup)) * lift f x = p := by
      change (p.1 * 1, 1 * f ⟨8⟩) = p
      rw [mul_one, one_mul, hf]
    calc
      g p = g ((p.1,1) * lift f x) := congrArg g hpx.symm
      _ = (p.1,1) * (C v * lift f x) := by rw [map_mul, (ker_iff _).mp hg _ hc, hfx]
      _ = C v * p := by rw [← mul_assoc, mem_center_iff.mp (C_central v), mul_assoc, hpx]
  refine ⟨v, ?_⟩
  apply MulEquiv.ext
  intro p
  change twist v p = g p
  unfold twist
  cases hp : parity p with
  | true => exact (hodd p hp).symm
  | false =>
    have hpx : parity (p*x) = true := by rw [parity_mul, hp]; rfl
    change p = g p
    apply mul_right_cancel (b := g x)
    rw [← map_mul, hodd _ hpx, hx, ← mul_assoc, mem_center_iff.mp (C_central v),
      mul_assoc]

theorem cent (y : Γ) (hy : y ∈ center Γ) : y = 1 ∨ y = i b := by
  have hh := mem_center_iff.mp hy
  have hker : σ y = 1 := by
    apply MulEquiv.ext
    intro v
    apply i_inj
    rw [i_equiv, ← hh, mul_inv_cancel_right]
    rfl
  obtain ⟨v,rfl⟩ := kc y hker (fun t _ => hh t)
  have hf (t : Γ) : σ t v = v := by
    apply i_inj
    rw [i_equiv, hh, mul_inv_cancel_right]
  rcases (socle action).unique v hf with h|h
  · exact Or.inl (h ▸ map_one i)
  · exact Or.inr (congrArg i h)

/-- Unconditional input for the first instance of the full automorphism
calculation. No hypothesis about this automorphism tower is needed. -/
def input : Variable.Input 4 σ where
  data := data
  hd := by decide
  hn := le_rfl
  act := action
  comm := comm
  cent := cent
  kc := kc

end Tower.Start
