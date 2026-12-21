import Tower.Growth

/-!
# The automorphisms in Lemma 6

We write both modules multiplicatively. In the article `G` is Γ,
`A` is the product of the n translation groups and `B` is a single copy.
The formulas below do not require that the modules have exponent two.
-/

namespace Tower.Shear

variable {A B G : Type} [CommGroup A] [CommGroup B] [Group G]
  {ρ : G →* MulAut A} {σ : G →* MulAut B}

/-- The embedded module and its relation to the translation action. -/
structure Data (ρ : G →* MulAut A) (σ : G →* MulAut B) where
  i : B →* G
  inj : Function.Injective i
  equiv : ∀ g b, i (σ g b) = g * i b * g⁻¹
  trivial : ∀ b, ρ (i b) = 1

variable (D : Data ρ σ)

theorem Data.trivialB (b : B) : σ (D.i b) = 1 := by
  apply MulEquiv.ext
  intro x
  apply D.inj
  rw [D.equiv, MulAut.one_apply, ← map_mul, mul_comm b x, map_mul]
  group

/-- The equivariant rows. -/
def rows (ρ : G →* MulAut A) (σ : G →* MulAut B) : Subgroup (A →* B) where
  carrier := {w | ∀ g x, w (ρ g x) = σ g (w x)}
  one_mem' := by intro g x; simp
  mul_mem' {w v} hw hv := by
    intro g x
    rw [MonoidHom.mul_apply, hw, hv, MonoidHom.mul_apply, map_mul]
  inv_mem' {w} hw := by
    intro g x
    rw [MonoidHom.inv_apply, hw, MonoidHom.inv_apply, map_inv]

/-- Crossed homomorphisms vanishing on the embedded module. -/
def cocycles (ρ : G →* MulAut A) (i : B →* G) : Subgroup (G → A) where
  carrier := {q | (∀ g h, q (g*h) = q g * ρ g (q h)) ∧ ∀ b, q (i b) = 1}
  one_mem' := by constructor <;> intros <;> simp
  mul_mem' {q r} hq hr := by
    constructor
    · intro g h
      simp only [Pi.mul_apply, hq.1, hr.1, map_mul]
      ac_rfl
    · intro b
      simp only [Pi.mul_apply, hq.2, hr.2, mul_one]
  inv_mem' {q} hq := by
    constructor
    · intro g h
      rw [Pi.inv_apply, hq.1, Pi.inv_apply, Pi.inv_apply, map_inv, mul_inv_rev, mul_comm]
    · intro b
      rw [Pi.inv_apply, hq.2, inv_one]

theorem cocycle_const (q : cocycles ρ D.i) (b : B) (g : G) :
    q.val (D.i b * g) = q.val g := by
  rw [q.property.1, q.property.2, D.trivial, MulAut.one_apply, one_mul]

theorem cocycle_one {i : B →* G} (q : cocycles ρ i) : q.val 1 = 1 := by
  simpa using q.property.2 1

/-- Contraction of a tuple of crossed maps by a row. -/
def contract {i : B →* G} (w : rows ρ σ) : cocycles ρ i →* cocycles σ i where
  toFun q := ⟨fun g => w.val (q.val g), by
    constructor
    · intro g h
      simp only [q.property.1, map_mul]
      rw [w.property]
    · intro b
      simp only [q.property.2, map_one]⟩
  map_one' := by
    apply Subtype.ext
    funext g
    exact map_one _
  map_mul' q r := by
    apply Subtype.ext
    funext g
    exact map_mul _ _ _

/-- Add a row of translation coordinates to the embedded module. -/
def s : rows ρ σ →* MulAut (A ⋊[ρ] G) where
  toFun w := {
    toFun x := ⟨x.left, D.i (w.val x.left) * x.right⟩
    invFun x := ⟨x.left, (D.i (w.val x.left))⁻¹ * x.right⟩
    left_inv x := SemidirectProduct.ext rfl (inv_mul_cancel_left _ _)
    right_inv x := SemidirectProduct.ext rfl (mul_inv_cancel_left _ _)
    map_mul' x y := by
      apply SemidirectProduct.ext
      · change x.left * ρ x.right y.left = x.left * ρ (D.i (w.val x.left) * x.right) y.left
        rw [map_mul, D.trivial, one_mul]
      · change D.i (w.val (x.left * ρ x.right y.left)) * (x.right * y.right) =
          (D.i (w.val x.left) * x.right) * (D.i (w.val y.left) * y.right)
        rw [map_mul, w.property, map_mul, D.equiv]
        group }
  map_one' := by
    apply MulEquiv.ext
    intro x
    exact SemidirectProduct.ext rfl (show D.i 1 * x.right = x.right by simp)
  map_mul' w v := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext rfl ?_
    change D.i (w.val x.left * v.val x.left) * x.right =
      D.i (w.val x.left) * (D.i (v.val x.left) * x.right)
    rw [map_mul, mul_assoc]

/-- Translate by a tuple of crossed maps. -/
def t (ρ : G →* MulAut A) (i : B →* G) : cocycles ρ i →* MulAut (A ⋊[ρ] G) where
  toFun q := {
    toFun x := ⟨x.left * q.val x.right, x.right⟩
    invFun x := ⟨x.left * (q.val x.right)⁻¹, x.right⟩
    left_inv x := SemidirectProduct.ext (mul_inv_cancel_right _ _) rfl
    right_inv x := SemidirectProduct.ext (inv_mul_cancel_right _ _) rfl
    map_mul' x y := by
      refine SemidirectProduct.ext ?_ rfl
      change x.left * ρ x.right y.left * q.val (x.right * y.right) =
        x.left * q.val x.right * ρ x.right (y.left * q.val y.right)
      rw [q.property.1, map_mul]
      ac_rfl }
  map_one' := by
    apply MulEquiv.ext
    intro x
    exact SemidirectProduct.ext (mul_one _) rfl
  map_mul' q r := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext ?_ rfl
    change x.left * (q.val x.right * r.val x.right) = x.left * r.val x.right * q.val x.right
    ac_rfl

/-- Add a single crossed map inside G. -/
def theta : cocycles σ D.i →* MulAut G where
  toFun q := {
    toFun g := D.i (q.val g) * g
    invFun g := D.i ((q.val g)⁻¹) * g
    left_inv := by
      intro g
      change D.i ((q.val (D.i (q.val g) * g))⁻¹) * (D.i (q.val g) * g) = g
      rw [q.property.1, q.property.2, D.trivialB, MulAut.one_apply, one_mul, map_inv,
        inv_mul_cancel_left]
    right_inv := by
      intro g
      change D.i (q.val (D.i (q.val g)⁻¹ * g)) * (D.i (q.val g)⁻¹ * g) = g
      rw [q.property.1, q.property.2, D.trivialB, MulAut.one_apply, one_mul, map_inv,
        mul_inv_cancel_left]
    map_mul' := by
      intro g h
      rw [q.property.1, map_mul, D.equiv]
      group }
  map_one' := by
    apply MulEquiv.ext
    intro g
    change D.i 1 * g = g
    simp
  map_mul' q r := by
    apply MulEquiv.ext
    intro g
    change D.i (q.val g * r.val g) * g = D.i (q.val (D.i (r.val g) * g)) * (D.i (r.val g) * g)
    rw [q.property.1, q.property.2, D.trivialB, MulAut.one_apply, one_mul, map_mul, mul_assoc]

theorem theta_inj : Function.Injective (theta D) := by
  intro q r h
  apply Subtype.ext
  funext g
  apply D.inj
  exact mul_right_cancel (b := g) (DFunLike.congr_fun h g)

theorem theta_i (q : cocycles σ D.i) (b : B) : theta D q (D.i b) = D.i b := by
  change D.i (q.val (D.i b)) * D.i b = D.i b
  rw [q.property.2, map_one, one_mul]

theorem theta_invariant (q : cocycles σ D.i) (g : G) :
    ρ (theta D q g) = ρ g := by
  change ρ (D.i (q.val g) * g) = ρ g
  rw [map_mul, D.trivial, one_mul]

theorem cocycle_theta (r : cocycles ρ D.i) (q : cocycles σ D.i) (g : G) :
    r.val (theta D q g) = r.val g :=
  cocycle_const D r _ _

/-- A compatible pair of automorphisms acts diagonally on the semidirect product. -/
def lift (ρ : G →* MulAut A) (a : MulAut A) (η : MulAut G)
    (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x)) : MulAut (A ⋊[ρ] G) :=
  SemidirectProduct.congr a η (fun g => MulEquiv.ext (ha g))

theorem lift_inj {a b : MulAut A} {η ε : MulAut G}
    {ha : ∀ g x, a (ρ g x) = ρ (η g) (a x)}
    {hb : ∀ g x, b (ρ g x) = ρ (ε g) (b x)}
    (h : lift ρ a η ha = lift ρ b ε hb) : a = b ∧ η = ε :=
  ⟨MulEquiv.ext fun x => congrArg SemidirectProduct.left (DFunLike.congr_fun h (⟨x,1⟩ : A ⋊[ρ] G)),
   MulEquiv.ext fun g => congrArg SemidirectProduct.right (DFunLike.congr_fun h (⟨1,g⟩ : A ⋊[ρ] G))⟩

/-- The lift of θ fixes all of A. -/
def liftTheta : cocycles σ D.i →* MulAut (A ⋊[ρ] G) where
  toFun q := lift ρ 1 (theta D q) (fun g x => by rw [theta_invariant]; rfl)
  map_one' := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext rfl ?_
    change theta D 1 x.right = x.right
    rw [map_one]; rfl
  map_mul' q r := by
    apply MulEquiv.ext
    intro x
    refine SemidirectProduct.ext rfl ?_
    change theta D (q*r) x.right = theta D q (theta D r x.right)
    rw [map_mul]; rfl

/-- The nontrivial commutator in the automorphism calculation. -/
theorem conjugate (w : rows ρ σ) (q : cocycles ρ D.i) :
    s D w * t ρ D.i q * (s D w)⁻¹ = t ρ D.i q * liftTheta D (contract w q) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply MulEquiv.ext
  intro x
  apply SemidirectProduct.ext
  · change x.left * q.val x.right = x.left * q.val (theta D (contract w q)
      (D.i (w.val x.left) * x.right))
    rw [cocycle_theta, cocycle_const]
  · change D.i (w.val (x.left * q.val x.right)) * x.right =
      D.i (w.val (q.val (D.i (w.val x.left) * x.right))) * (D.i (w.val x.left) * x.right)
    rw [cocycle_const, map_mul, mul_comm, map_mul, mul_assoc]

open SemidirectProduct

/-- A diagonal lift conjugates a row by its action on the two coordinates. -/
theorem lift_s (a : MulAut A) (η : MulAut G)
    (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x))
    (w v : rows ρ σ) (hw : ∀ x, η (D.i (w.val x)) = D.i (v.val (a x))) :
    lift ρ a η ha * s D w * (lift ρ a η ha)⁻¹ = s D v := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply MulEquiv.ext
  intro x
  refine SemidirectProduct.ext rfl ?_
  change η (D.i (w.val x.left) * x.right) = D.i (v.val (a x.left)) * η x.right
  rw [map_mul, hw]

/-- Conjugation of a crossed translation agrees with transport of its cocycle. -/
theorem lift_t (a : MulAut A) (η : MulAut G)
    (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x))
    (q r : cocycles ρ D.i) (hq : ∀ g, a (q.val g) = r.val (η g)) :
    lift ρ a η ha * t ρ D.i q * (lift ρ a η ha)⁻¹ = t ρ D.i r := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply MulEquiv.ext
  intro x
  refine SemidirectProduct.ext ?_ rfl
  change a (x.left * q.val x.right) = a x.left * r.val (η x.right)
  rw [map_mul, hq]

theorem compatible (f : MulAut (A ⋊[ρ] G)) (a : MulAut A) (η : MulAut G)
    (hp : ∀ x, f (inl x) = inl (a x)) (hr : ∀ g, (f (inr g)).right = η g) :
    ∀ g x, a (ρ g x) = ρ (η g) (a x) := by
  intro g x
  have h : (inr g : A ⋊[ρ] G) * inl x = inl (ρ g x) * inr g := by
    apply SemidirectProduct.ext <;> simp
  have h' := congrArg f h
  rw [map_mul, map_mul, hp, hp] at h'
  have hh := congrArg SemidirectProduct.left h'
  simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply, hr] at hh
  rw [mul_comm (a _)] at hh
  exact (mul_left_cancel hh).symm

/-- An automorphism preserving translations induces an automorphism on each
coordinate. Its translation displacement is recorded separately. -/
theorem coordinates [Finite A] [Finite G] (f : MulAut (A ⋊[ρ] G))
    (pres : ∀ x, (f (inl x)).right = 1) :
    ∃ (a : MulAut A) (η : MulAut G),
      (∀ x, f (inl x) = inl (a x)) ∧
      (∀ g, (f (inr g)).right = η g) ∧
      (∀ g x, a (ρ g x) = ρ (η g) (a x)) := by
  let a₀ : A →* A := MonoidHom.mk' (fun x => (f (inl x)).left) (by
    intro x y
    simp only [map_mul, mul_left, pres, map_one, MulAut.one_apply])
  have h₀ (x) : f (inl x) = inl (a₀ x) := SemidirectProduct.ext rfl (pres x)
  have hi : Function.Injective a₀ := by
    intro x y he
    apply (inl_injective (φ := ρ))
    apply f.injective
    rw [h₀, h₀, he]
  let η₀ : G →* G := rightHom.comp (f.toMonoidHom.comp inr)
  have hs : Function.Surjective η₀ := by
    intro g
    obtain ⟨x,hx⟩ := f.surjective (inr g)
    refine ⟨x.right, ?_⟩
    change (f (inr x.right)).right = g
    rw [← inl_left_mul_inr_right x, map_mul, h₀] at hx
    simpa using congrArg SemidirectProduct.right hx
  let a : MulAut A := MulEquiv.ofBijective a₀ ⟨hi, Finite.surjective_of_injective hi⟩
  let η : MulAut G := MulEquiv.ofBijective η₀ ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  have hp (x) : f (inl x) = inl (a x) := h₀ x
  have hr (g) : (f (inr g)).right = η g := rfl
  refine ⟨a, η, hp, hr, ?_⟩
  exact compatible f a η hp hr

/-- The graph hypothesis and the vanishing of cocycles suffice to obtain the
full factorization into a row, a diagonal lift and a crossed translation. -/
theorem factor [Finite A] [Finite G] (α : MulAut (A ⋊[ρ] G))
    (kill : ∀ q : G → A, (∀ g h, q (g*h) = q g * ρ g (q h)) → ∀ b, q (D.i b) = 1)
    (graph : ∃ w : A →* B, (∀ x, (α (inl x)).right = D.i (w (α (inl x)).left)) ∧
      (∀ g x, w (ρ g x) = σ g (w x))) :
    ∃ (w : rows ρ σ) (a : MulAut A) (η : MulAut G)
      (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x)) (q : cocycles ρ D.i),
      α = s D w * lift ρ a η ha * t ρ D.i q := by
  obtain ⟨v,hv,he⟩ := graph
  let w : rows ρ σ := ⟨v,he⟩
  let f := (s D w)⁻¹ * α
  have pres (x) : (f (inl x)).right = 1 := by
    change (D.i (v (α (inl x)).left))⁻¹ * (α (inl x)).right = 1
    rw [hv, inv_mul_cancel]
  obtain ⟨a,η,hp,hr,ha⟩ := coordinates f pres
  let r := fun g => a.symm (f (inr g)).left
  have hq (g h) : r (g*h) = r g * ρ g (r h) := by
    apply a.injective
    rw [map_mul, ha]
    simp only [r, MulEquiv.apply_symm_apply, map_mul, mul_left, hr]
  let q : cocycles ρ D.i := ⟨r, hq, kill r hq⟩
  refine ⟨w,a,η,ha,q,?_⟩
  rw [mul_assoc, ← inv_mul_eq_iff_eq_mul]
  change f = lift ρ a η ha * t ρ D.i q
  apply MulEquiv.ext
  intro x
  apply SemidirectProduct.ext
  · change (f x).left = a (x.left * a.symm (f (inr x.right)).left)
    conv => lhs; rw [← inl_left_mul_inr_right x, map_mul, hp]
    simp
  · change (f x).right = η x.right
    conv => lhs; rw [← inl_left_mul_inr_right x, map_mul, hp]
    simp [hr]

theorem factors_inl (w : rows ρ σ) (a : MulAut A) (η : MulAut G)
    (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x)) (q : cocycles ρ D.i) (x : A) :
    (s D w * lift ρ a η ha * t ρ D.i q) (inl x) = ⟨a x, D.i (w.val (a x))⟩ := by
  change (⟨a (x * q.val 1), D.i (w.val (a (x * q.val 1))) * η 1⟩ : A ⋊[ρ] G) = _
  rw [cocycle_one, mul_one, map_one, mul_one]

theorem factors_inr (a : MulAut A) (η : MulAut G)
    (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x)) (q : cocycles ρ D.i) (g : G) :
    (lift ρ a η ha * t ρ D.i q) (inr g) = ⟨a (q.val g), η g⟩ := by
  change (⟨a (1 * q.val g), η g⟩ : A ⋊[ρ] G) = _
  rw [one_mul]

/-- The four parameters of the factorization are unique. -/
theorem unique {w v : rows ρ σ} {a b : MulAut A} {η ε : MulAut G}
    {ha : ∀ g x, a (ρ g x) = ρ (η g) (a x)}
    {hb : ∀ g x, b (ρ g x) = ρ (ε g) (b x)}
    {q r : cocycles ρ D.i}
    (he : s D w * lift ρ a η ha * t ρ D.i q = s D v * lift ρ b ε hb * t ρ D.i r) :
    w = v ∧ a = b ∧ η = ε ∧ q = r := by
  have hl (x : A) :
      (⟨a x, D.i (w.val (a x))⟩ : A ⋊[ρ] G) = ⟨b x, D.i (v.val (b x))⟩ := by
    rw [← factors_inl D w a η ha q x, ← factors_inl D v b ε hb r x, he]
  have hab : a = b := MulEquiv.ext fun x => congrArg SemidirectProduct.left (hl x)
  subst b
  have hwv : w = v := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := a.surjective y
    exact D.inj (congrArg SemidirectProduct.right (hl x))
  subst v
  rw [mul_assoc, mul_assoc] at he
  have hr (g : G) : (⟨a (q.val g),η g⟩ : A ⋊[ρ] G) = ⟨a (r.val g),ε g⟩ := by
    rw [← factors_inr D a η ha q g, ← factors_inr D a ε hb r g, mul_left_cancel he]
  exact ⟨rfl, rfl, MulEquiv.ext fun g => congrArg SemidirectProduct.right (hr g),
    Subtype.ext (funext fun g => a.injective (congrArg SemidirectProduct.left (hr g)))⟩

/-- If the embedded module is the center of the action kernel, the
automorphism on the acting group necessarily preserves that module. -/
theorem preserve (a : MulAut A) (η : MulAut G)
    (ha : ∀ g x, a (ρ g x) = ρ (η g) (a x))
    (hz : ∀ x : G, x ∈ D.i.range ↔
      ρ x = 1 ∧ ∀ g : G, ρ g = 1 → x * g = g * x) :
    ∀ x : G, η x ∈ D.i.range ↔ x ∈ D.i.range := by
  have hk (x : G) : ρ (η x) = 1 ↔ ρ x = 1 := by
    constructor
    · intro h
      apply MulEquiv.ext
      intro y
      apply a.injective
      rw [ha, h, MulAut.one_apply, MulAut.one_apply]
    · intro h
      apply MulEquiv.ext
      intro y
      obtain ⟨z,rfl⟩ := a.surjective y
      rw [← ha, h, MulAut.one_apply, MulAut.one_apply]
  intro x
  rw [hz, hz, hk]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h g hg
    apply η.injective
    rw [map_mul, map_mul, h _ ((hk g).mpr hg)]
  · intro h g hg
    obtain ⟨y,rfl⟩ := η.surjective g
    rw [← map_mul, ← map_mul, h _ ((hk y).mp hg)]

end Tower.Shear
