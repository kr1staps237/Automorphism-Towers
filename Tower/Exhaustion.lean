import Tower.Graph
namespace Tower.Graph
open SemidirectProduct Subgroup
variable {V G : Type} [CommGroup V] [Group G] {n : ℕ} {ρ : G →* MulAut V}
variable {b : V} {i : V →* G}

theorem fixed_involution [Finite V] (hb : Socle ρ b) (hi : Embedded ρ i b)
    (hn : 2 ≤ n) (a : MulAut (H n ρ)) : a (inr (i b)) = inr (i b) := by
  have ht : (a (inr (i b))).left = 1 := funext (kills_component hb hi hn a)
  have hz : (a (inr (i b))).right ∈ center G := by
    rw [mem_center_iff]
    intro g
    let x := a.symm (inr g)
    have he : x * inr (i b) * x⁻¹ = inr (i b) :=
      (embedded_copy hi x b).trans (by rw [hb.fixed]; rfl)
    have he' := congrArg a (mul_inv_eq_iff_eq_mul.mp he)
    rw [map_mul, map_mul, show a x = inr g from a.apply_symm_apply _] at he'
    exact congrArg SemidirectProduct.right he'
  rcases hi.center _ hz with h | h
  · have he : a (inr (i b)) = 1 := SemidirectProduct.ext ht h
    have hv : i b = 1 := congrArg SemidirectProduct.right (a.injective (he.trans (map_one a).symm))
    exact (hb.nonzero (hi.inj (hv.trans (map_one i).symm))).elim
  · exact SemidirectProduct.ext ht h

theorem shift_inj (j : Fin n) : Function.Injective (shift ρ j) := by
  intro x y h
  simpa using congrArg (fun a => a.left j) h

theorem centralizes_all (hb : Socle ρ b) (hn : 2 ≤ n) (a : MulAut (H n ρ)) (x : Fin n → V) :
    ρ (a (inl x)).right = 1 := by
  ext v
  let j : Fin n := ⟨0, by omega⟩
  let y := a.symm (shift ρ j v)
  have hy : ρ y.right = 1 := centralizes hb (shift_copy j) (shift_inj j) hn a.symm v
  have hy' : y * inl x * y⁻¹ = inl x := by
    rw [conjl]
    apply congrArg inl
    funext k
    change ρ y.right (x k) = x k
    rw [hy]; rfl
  have hc := congrArg a (mul_inv_eq_iff_eq_mul.mp hy')
  rw [map_mul, map_mul, show a y = shift ρ j v from a.apply_symm_apply _] at hc
  apply shift_inj (ρ := ρ) j
  rw [← shift_copy]
  exact mul_inv_eq_iff_eq_mul.mpr hc.symm

def leftMap (hb : Socle ρ b) (hn : 2 ≤ n) (a : MulAut (H n ρ)) :
    (Fin n → V) →* (Fin n → V) where
  toFun x := (a (inl x)).left
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, map_mul]
    funext j
    change _ * ρ (a (inl x)).right ((a (inl y)).left j) = _
    rw [centralizes_all hb hn]; rfl

theorem left_conj (hb : Socle ρ b) (hn : 2 ≤ n) (a : MulAut (H n ρ))
    (y : H n ρ) (x : Fin n → V) :
    leftMap hb hn a (diagonal n ρ y.right x) =
    diagonal n ρ (a y).right (leftMap hb hn a x) := by
  change (a (inl (diagonal n ρ y.right x))).left = _
  rw [← conjl, map_mul, map_mul, map_inv]
  exact funext (conjugate_coord _ _ (centralizes_all hb hn a x))

/-- A nontrivial invariant subgroup contains a fixed vector. -/
theorem stable_fixed (hb : Socle ρ b) (S : Subgroup (Fin n → V))
    (hs : ∀ g x, x ∈ S → diagonal n ρ g x ∈ S)
    (x : Fin n → V) (hx : x ∈ S) (hne : x ≠ 1) :
    ∃ y ∈ S, y ≠ 1 ∧ ∀ g, diagonal n ρ g y = y := by
  classical
  suffices aux : ∀ t : Finset (Fin n), ∀ v ∈ S, v ≠ 1 →
      (∀ j, j ∉ t → v j = 1) → ∃ y ∈ S, y ≠ 1 ∧ ∀ g, diagonal n ρ g y = y by
    exact aux Finset.univ x hx hne (by simp)
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro v hv hnv hv0
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 1 := not_forall.mp (fun h => hnv (funext h))
    have hjt : j ∈ t := Classical.byContradiction fun h => hj (hv0 j h)
    let P : Subgroup V := {
      carrier := {u | ∃ w ∈ S, (∀ k, k ∉ t → w k = 1) ∧ w j = u}
      one_mem' := ⟨1,S.one_mem,by simp,rfl⟩
      mul_mem' := by
        rintro _ _ ⟨w,hw,hw0,rfl⟩ ⟨y,hy,hy0,rfl⟩
        exact ⟨w*y,S.mul_mem hw hy,by intro k hk; simp [hw0 k hk,hy0 k hk],rfl⟩
      inv_mem' := by
        rintro _ ⟨w,hw,hw0,rfl⟩
        exact ⟨w⁻¹,S.inv_mem hw,by intro k hk; simp [hw0 k hk],rfl⟩ }
    have hP : ∀ g u, u ∈ P → ρ g u ∈ P := by
      rintro g _ ⟨w,hw,hw0,rfl⟩
      exact ⟨diagonal n ρ g w,hs _ _ hw,by
        intro k hk
        change ρ g (w k) = 1
        rw [hw0 k hk,map_one],rfl⟩
    obtain ⟨w,hw,hw0,hb'⟩ := hb.minimal P hP ⟨v j,⟨v,hv,hv0,rfl⟩,hj⟩
    by_cases h : ∀ g, diagonal n ρ g w = w
    · refine ⟨w,hw,?_,h⟩
      intro he
      exact hb.nonzero (by rw [← hb',he]; rfl)
    obtain ⟨g,hg⟩ := not_forall.mp h
    refine ih (t.erase j) (Finset.erase_ssubset hjt) (diagonal n ρ g w * w⁻¹)
      (S.mul_mem (hs _ _ hw) (S.inv_mem hw)) (fun he => hg (mul_inv_eq_one.mp he)) ?_
    intro k hk
    change ρ g (w k) * (w k)⁻¹ = 1
    by_cases he : k = j
    · rw [he,hb',hb.fixed,mul_inv_cancel]
    · have hkt : k ∉ t := fun hkt => hk (Finset.mem_erase.mpr ⟨he,hkt⟩)
      rw [hw0 k hkt,map_one]; simp

theorem left_bijective [Finite V] (hb : Socle ρ b) (hi : Embedded ρ i b)
    (hn : 2 ≤ n) (a : MulAut (H n ρ)) : Function.Bijective (leftMap hb hn a) := by
  apply Finite.injective_iff_bijective.mp
  apply (injective_iff_map_eq_one _).mpr
  intro v hv
  by_contra hne
  have hs : ∀ g x, x ∈ (leftMap hb hn a).ker → diagonal n ρ g x ∈ (leftMap hb hn a).ker := by
    intro g x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [← show (inr g : H n ρ).right = g from rfl, left_conj, hx, map_one]
  obtain ⟨y,hy,hy1,hfix⟩ := stable_fixed hb _ hs v hv hne
  have hz : (a (inl y)).right ∈ center G := by
    apply mem_center_iff.mpr
    intro g
    let x := a.symm (inr g)
    have he : x * inl y * x⁻¹ = inl y := by rw [conjl,hfix]
    have he' := congrArg a (mul_inv_eq_iff_eq_mul.mp he)
    rw [map_mul, map_mul, show a x = inr g from a.apply_symm_apply _] at he'
    exact congrArg SemidirectProduct.right he'
  apply hy1
  rcases hi.center _ hz with h | h
  · have h' : a (inl y) = 1 := SemidirectProduct.ext hy h
    exact congrArg SemidirectProduct.left (a.injective (h'.trans (map_one a).symm))
  · have h' : a (inl y) = inr (i b) := SemidirectProduct.ext hy h
    exact congrArg SemidirectProduct.left
      (a.injective (h'.trans (fixed_involution hb hi hn a).symm))

/-- The graph, before identifying its image with a copy of V. -/
theorem raw_graph [Finite V] (hb : Socle ρ b) (hi : Embedded ρ i b)
    (hn : 2 ≤ n) (a : MulAut (H n ρ)) :
    ∃ w : (Fin n → V) →* G, (∀ x, (a (inl x)).right = w (a (inl x)).left) ∧
      (∀ g x, w (diagonal n ρ g x) = g * w x * g⁻¹) ∧ (∀ x, ρ (w x) = 1) := by
  let l := MulEquiv.ofBijective (leftMap hb hn a) (left_bijective hb hi hn a)
  let r : (Fin n → V) →* G :=
    { toFun := fun x => (a (inl x)).right
      map_one' := by simp
      map_mul' := by intro x y; rw [map_mul, map_mul]; rfl }
  let w := r.comp l.symm.toMonoidHom
  have hw : ∀ x, (a (inl x)).right = w (a (inl x)).left := by
    intro x
    change r x = r (l.symm (l x))
    rw [l.symm_apply_apply]
  refine ⟨w,hw,?_,fun x => centralizes_all hb hn a (l.symm x)⟩
  intro g x
  obtain ⟨y,rfl⟩ := l.surjective x
  let z := a.symm (inr g)
  have he : a z = inr g := a.apply_symm_apply _
  have ht := left_conj hb hn a z y
  rw [he,right_inr] at ht
  change w (diagonal n ρ g (leftMap hb hn a y)) = g * w (a (inl y)).left * g⁻¹
  rw [← ht, ← hw]
  change w (a (inl (diagonal n ρ z.right y))).left = _
  rw [← hw, ← conjl, map_mul, map_mul, map_inv, he]
  simp

def KernelCenter (ρ : G →* MulAut V) (i : V →* G) : Prop :=
  ∀ y, ρ y = 1 → (∀ t, ρ t = 1 → t * y = y * t) → ∃ v, i v = y

theorem graph [Finite V] (hb : Socle ρ b) (hi : Embedded ρ i b) (hc : KernelCenter ρ i)
    (hn : 2 ≤ n) (a : MulAut (H n ρ)) :
    ∃ w : (Fin n → V) →* V, (∀ x, (a (inl x)).right = i (w (a (inl x)).left)) ∧
      ∀ g x, w (diagonal n ρ g x) = ρ g (w x) := by
  obtain ⟨u,hu,he,ht⟩ := raw_graph hb hi hn a
  have hm : ∀ x, ∃ v, i v = u x := by
    intro x
    apply hc _ (ht _)
    intro t h
    have heq : diagonal n ρ t x = x := by
      ext j
      change ρ t (x j) = x j
      rw [h]; rfl
    exact mul_inv_eq_iff_eq_mul.mp ((he t x).symm.trans (congrArg u heq))
  choose w hw using hm
  let r : (Fin n → V) →* V :=
    { toFun := w
      map_one' := hi.inj (by rw [hw, map_one, map_one])
      map_mul' := fun x y => hi.inj (by rw [hw, map_mul, map_mul, hw, hw]) }
  refine ⟨r,fun x => (hu x).trans (hw _).symm,?_⟩
  intro g x
  apply hi.inj
  change i (w _) = i (ρ g (w x))
  rw [hw, he, ← hi.eqv, hw]

end Tower.Graph
