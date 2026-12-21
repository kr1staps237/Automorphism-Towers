import Tower.Growth
/-!
# A fixed involution and the image of translations

The hypotheses on a single copy of B are isolated explicitly. In particular
the projection of an automorphism to the acting group need not be invertible.
-/
namespace Tower.Graph
open SemidirectProduct Subgroup
variable {V G : Type} [CommGroup V] [Group G] {n : ℕ} {ρ : G →* MulAut V}

abbrev H (n : ℕ) (ρ : G →* MulAut V) := (Fin n → V) ⋊[diagonal n ρ] G

def put (j : Fin n) : V →* (Fin n → V) where
  toFun v i := if i = j then v else 1
  map_one' := by ext; simp
  map_mul' x y := by ext i; by_cases hi : i = j <;> simp [hi]

@[simp] theorem put_self (j : Fin n) (v : V) : put j v j = v := by simp [put]
@[simp] theorem put_ne {i j : Fin n} (h : i ≠ j) (v : V) : put j v i = 1 := by simp [put,h]

def shift (ρ : G →* MulAut V) (j : Fin n) : V →* H n ρ := inl.comp (put j)
@[simp] theorem shift_left (j : Fin n) (v : V) : (shift ρ j v).left = put j v := rfl
@[simp] theorem shift_right (j : Fin n) (v : V) : (shift ρ j v).right = 1 := rfl

theorem conjl (x : H n ρ) (v : Fin n → V) :
    x * inl v * x⁻¹ = inl (diagonal n ρ x.right v) := by
  apply SemidirectProduct.ext
  · simp [mul_comm, mul_assoc]
  · simp

def Copy (ρ : G →* MulAut V) (f : V →* H n ρ) : Prop :=
  ∀ (x : H n ρ) v, x * f v * x⁻¹ = f (ρ x.right v)

theorem shift_copy (j : Fin n) : Copy ρ (shift ρ j) := by
  intro x v
  change x * inl (put j v) * x⁻¹ = inl (put j (ρ x.right v))
  rw [conjl]
  apply congrArg inl
  funext i
  change ρ x.right (put j v i) = _
  by_cases h : i = j
  · subst i; simp
  · simp [h]

structure Socle (ρ : G →* MulAut V) (b : V) : Prop where
  nonzero : b ≠ 1
  fixed : ∀ g, ρ g b = b
  unique : ∀ v, (∀ g, ρ g v = v) → v = 1 ∨ v = b
  minimal : ∀ S : Subgroup V, (∀ g w, w ∈ S → ρ g w ∈ S) →
    (∃ w, w ∈ S ∧ w ≠ 1) → b ∈ S

variable {b : V} {f : V →* H n ρ}
theorem pull (hb : Socle ρ b) (hf : Copy ρ f) (inj : Function.Injective f)
    (a : MulAut (H n ρ)) (j : Fin n) (w t : V) (hw : w ≠ 1)
    (ht : a (f t) = shift ρ j w) : a (f b) = shift ρ j b := by
  let S := (MonoidHom.range (a.toMonoidHom.comp f)).comap (shift ρ j)
  have hstable : ∀ g v, v ∈ S → ρ g v ∈ S := by
    intro g v hv
    obtain ⟨u, hu⟩ := hv
    change a (f u) = shift ρ j v at hu
    let x := a.symm (inr g)
    refine ⟨ρ x.right u, ?_⟩
    change a (f (ρ x.right u)) = shift ρ j (ρ g v)
    rw [← hf, map_mul, map_mul, map_inv, hu, show a x = inr g from a.apply_symm_apply _]
    exact shift_copy j (inr g) v
  obtain ⟨u,hu⟩ := hb.minimal S hstable ⟨w,⟨t,ht⟩,hw⟩
  change a (f u) = shift ρ j b at hu
  have h1 : shift ρ j b ≠ 1 := by
    intro h
    apply hb.nonzero
    simpa using congrArg (fun y => y.left j) h
  have fix : ∀ g, ρ g u = u := by
    intro g
    apply inj
    apply a.injective
    rw [← show (inr g : H n ρ).right = g from rfl, ← hf,
      map_mul, map_mul, map_inv, hu, shift_copy j, hb.fixed]
  rcases hb.unique _ fix with he | he
  · exact (h1 (by rw [← hu, he, map_one, map_one])).elim
  · exact he ▸ hu

/-- If one of the new copies moved the translations, its intersection with
every single-coordinate copy would contain the distinguished vector. -/
theorem centralizes (hb : Socle ρ b) (hf : Copy ρ f) (inj : Function.Injective f)
    (hn : 2 ≤ n) (a : MulAut (H n ρ)) (v : V) :
    ρ (a (f v)).right = 1 := by
  ext c
  by_contra h
  let w := ρ (a (f v)).right c * c⁻¹
  have hw : w ≠ 1 := fun hw => h (mul_inv_eq_one.mp hw)
  have hit : ∀ j : Fin n, a (f b) = shift ρ j b := by
    intro j
    let x := a.symm (shift ρ j c)
    apply pull hb hf inj a j w (v * ρ x.right v⁻¹) hw
    rw [map_mul, ← hf, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv,
      show a x = shift ρ j c from a.apply_symm_apply _]
    change _ = shift ρ j (ρ (a (f v)).right c * c⁻¹)
    rw [map_mul, map_inv, ← shift_copy]
    group
  let j : Fin n := ⟨0,by omega⟩
  let k : Fin n := ⟨1,by omega⟩
  have hjk : j ≠ k := by simp [j,k]
  have he := congrArg (fun x => x.left j) ((hit j).symm.trans (hit k))
  exact hb.nonzero (by simpa [hjk] using he)

def component (a : MulAut (H n ρ)) (f : V →* H n ρ)
    (hc : ∀ v, ρ (a (f v)).right = 1) (l : Fin n) : V →* V where
  toFun v := (a (f v)).left l
  map_one' := by simp
  map_mul' v w := by
    rw [map_mul, map_mul]
    change _ * ρ (a (f v)).right ((a (f w)).left l) = _
    rw [hc]; rfl

theorem conjugate_coord (x y : H n ρ) (h : ρ y.right = 1) (l : Fin n) :
    (x * y * x⁻¹).left l = ρ x.right (y.left l) := by
  change x.left l * ρ x.right (y.left l) *
    ρ (x.right * y.right) (ρ x.right⁻¹ (x.left l)⁻¹) = _
  rw [map_mul, h, mul_one, ← MulAut.mul_apply, ← map_mul]
  simp [mul_comm]

theorem intertwine (a : MulAut (H n ρ)) (hf : Copy ρ f)
    (hc : ∀ v, ρ (a (f v)).right = 1) (l : Fin n) (g : G) (v : V) :
    component a f hc l (ρ g v) =
      ρ (a (inr g)).right (component a f hc l v) := by
  change (a (f (ρ g v))).left l = _
  rw [← show (inr g : H n ρ).right = g from rfl, ← hf, map_mul, map_mul, map_inv]
  exact conjugate_coord _ _ (hc v) _

structure Embedded (ρ : G →* MulAut V) (i : V →* G) (b : V) : Prop where
  inj : Function.Injective i
  eqv : ∀ g v, g * i v * g⁻¹ = i (ρ g v)
  trivial : ∀ v, ρ (i v) = 1
  vanish : ∀ q : G → V, (∀ g h, q (g*h) = q g * ρ g (q h)) → q (i b) = 1
  center : ∀ y ∈ center G, y = 1 ∨ y = i b

variable {i : V →* G}

theorem embedded_copy (hi : Embedded ρ i b) :
    Copy ρ ((inr : G →* H n ρ).comp i) := by
  intro x v
  apply SemidirectProduct.ext
  · funext l
    exact (conjugate_coord x (inr (i v)) (hi.trivial v) l).trans (map_one _)
  · exact hi.eqv _ _

theorem kills_component [Finite V] (hb : Socle ρ b) (hi : Embedded ρ i b)
    (hn : 2 ≤ n) (a : MulAut (H n ρ)) (l : Fin n) :
    (a (inr (i b))).left l = 1 := by
  let f := (inr : G →* H n ρ).comp i
  have hf : Copy ρ f := embedded_copy hi
  have hc := centralizes hb hf (inr_injective.comp hi.inj) hn a
  let h := component a f hc l
  have he : ∀ g v, h (ρ g v) = ρ (a (inr g)).right (h v) := intertwine a hf hc l
  change h b = 1
  by_contra hne
  have hinj : Function.Injective h := by
    apply (injective_iff_map_eq_one h).mpr
    intro v hv
    by_contra vn
    have hk := hb.minimal h.ker (by
      intro g w hw
      rw [MonoidHom.mem_ker] at hw ⊢
      rw [he, hw, map_one]) ⟨v,hv,vn⟩
    exact hne hk
  let e := MulEquiv.ofBijective h (Finite.injective_iff_bijective.mp hinj)
  let q := fun g => e.symm ((a (inr g)).left l)
  have hq : ∀ g, h (q g) = (a (inr g)).left l := fun g => e.apply_symm_apply _
  have hmul : ∀ g k, q (g*k) = q g * ρ g (q k) := by
    intro g k
    apply hinj
    rw [hq, map_mul h, he, hq, hq, map_mul, map_mul]
    rfl
  exact hne (show (a (inr (i b))).left l = 1 from
    (hq (i b)).symm.trans (by rw [hi.vanish q hmul, map_one]))
end Tower.Graph
