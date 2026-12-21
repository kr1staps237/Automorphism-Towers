import Tower.Auxiliary

/-!
# Normalized pairs on the auxiliary groups

An automorphism of the middle direct product induces an automorphism of Y.
The map on the coefficient space intertwines its action, and its restriction
to the plane is one of the two powers of the transvection. The hypothesis on
invariant binary characters removes the two possible maps from H to the plane.
-/

noncomputable section
namespace Tower.Aux
open Construction Natural Multiplicative Linear Cohom Subgroup

variable {Y H M : Type} [Group Y] [CommGroup H] [Group M] {y : Datum Y H}

/-- The first factor maps trivially to Y after applying the automorphism. -/
def PreservesFirst (M Y : Type) [Group M] [Group Y] : Prop :=
  ∀ (η : MulAut (M × Y)) (m : M), (η (m,1)).2 = 1

theorem commutative_first {A : Type} [CommGroup A] (hy : Good y) : PreservesFirst A Y := by
  intro η m
  have hc : (m,(1 : Y)) ∈ center (A × Y) := by
    rw [mem_center_iff]
    intro x
    exact Prod.ext (mul_comm _ _) ((mul_one _).trans (one_mul _).symm)
  have h : η (m,1) ∈ center (A × Y) := (centerCongr η ⟨_,hc⟩).property
  have hs : (η (m,1)).2 ∈ center Y :=
    mem_center_iff.mpr fun x => congrArg Prod.snd (mem_center_iff.mp h (1,x))
  rw [hy.cent] at hs
  exact hs

/-- An automorphism preserving the first factor descends to the second. -/
theorem second_equiv (hp : PreservesFirst M Y) (η : MulAut (M × Y)) :
    ∃ τ : MulAut Y, ∀ m, (η m).2 = τ m.2 := by
  let q (e : MulAut (M × Y)) : Y →* Y :=
    (MonoidHom.snd _ _).comp (e.toMonoidHom.comp (MonoidHom.inr _ _))
  have h (e : MulAut (M × Y)) (x : M × Y) : (e x).2 = q e x.2 := by
    have hprod : (x.1,(1 : Y)) * (1,x.2) = x := by simp
    calc
      _ = (e ((x.1,1) * (1,x.2))).2 := congrArg (fun z => (e z).2) hprod.symm
      _ = _ := by rw [map_mul, Prod.snd_mul, hp e, one_mul]; rfl
  have hinv (e : MulAut (M × Y)) (a : Y) : q e.symm (q e a) = a := by
    change q e.symm (e (1,a)).2 = _
    rw [← h, MulEquiv.symm_apply_apply]
  have bij : Function.Bijective (q η) :=
    ⟨(show Function.LeftInverse (q η.symm) (q η) from hinv η).injective,
     fun a => ⟨q η.symm a, hinv η.symm a⟩⟩
  exact ⟨MulEquiv.ofBijective (q η) bij, h η⟩

/-- The square condition on H forces an inner automorphism of Y and
determines the H-coordinate of the coefficient map. -/
theorem second_inner (hy : Good y) (hp : PreservesFirst M Y)
    (η : MulAut (M × Y)) (φ : MulAut (Coef H)) (j : Coef H → M)
    (hsq : ∀ c, (η (j c, y.j c.2)).2 = y.j (φ c).2) :
    ∃ a : Y, (∀ m, (η m).2 = a * m.2 * a⁻¹) ∧ (∀ c, (φ c).2 = y.ρ a c.2) := by
  obtain ⟨τ,hτ⟩ := second_equiv hp η
  have h (c : Coef H) : τ (y.j c.2) = y.j (φ c).2 := by
    have he := hsq c
    rw [hτ] at he
    exact he
  have stable (x : Y) : τ x ∈ y.j.range ↔ x ∈ y.j.range := by
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨c,hc⟩ := φ.surjective (1,b)
      refine ⟨c.2,τ.injective ?_⟩
      rw [h,hc]
      exact hb
    · rintro ⟨b,rfl⟩
      exact ⟨(φ (1,b)).2,(h (1,b)).symm⟩
  obtain ⟨a,ha⟩ := hy.inner τ stable
  refine ⟨a,fun m => by rw [hτ,ha,MulAut.conj_apply], ?_⟩
  intro c
  apply hy.inj
  rw [← h, ha, MulAut.conj_apply, y.equiv]

private theorem transvection_on_t (a b : C₂) :
    rho a (rho b t) = (bit, b*a) := by
  rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl <;> decide

private theorem transvection_comm (a b : C₂) :
    rho a (rho b t) = rho b (rho a t) := by
  rw [transvection_on_t, transvection_on_t, mul_comm]

private theorem transvection_moves (s : S) (h : s ≠ rho bit s) :
    ∃ ε : C₂, s = rho ε t := by
  rcases s with ⟨a,b⟩
  rcases cases₂ a with rfl|rfl
  · exact False.elim (h (by rcases cases₂ b with rfl|rfl <;> decide))
  · exact ⟨b,by rcases cases₂ b with rfl|rfl <;> decide⟩

private theorem span_plane (s : S) : s = 1 ∨ s = t ∨ s = rho bit t ∨ s = t * rho bit t := by
  rcases s with ⟨a,b⟩
  rcases cases₂ a with rfl|rfl <;> rcases cases₂ b with rfl|rfl <;> decide

/-- Restrict an intertwiner to the plane. The vector t is moved by the
nonidentity transvection. Its image must be one of t and t f. This
identifies both the action character and the linear map of the plane. -/
theorem plane_intertwine (y : Datum Y H) (χ : M →* C₂) (hχ : ∃ k, χ k = bit)
    (η : MulAut (M × Y)) (φ : MulAut (Coef H))
    (he : ∀ m c, φ (combine y M χ m c) = combine y M χ (η m) (φ c))
    (h0 : (φ (t,1)).2 = 1) :
    ∃ ε : C₂, (∀ m, χ (η m).1 = χ m.1) ∧ (∀ s, φ (s,1) = (rho ε s,1)) := by
  obtain ⟨k,hk⟩ := hχ
  let s := (φ (t,1)).1
  have hs : φ (t,1) = (s,1) := Prod.ext rfl h0
  have ht (m : M × Y) : φ (rho (χ m.1) t,1) = (rho (χ (η m).1) s,1) := by
    have h := he m (t,1)
    rw [hs] at h
    change φ (rho (χ m.1) t, y.ρ m.2 1) =
      (rho (χ (η m).1) s, y.ρ (η m).2 1) at h
    rwa [map_one, map_one] at h
  have hf (m : M × Y) : rho (χ (η m).1) s = s ↔ rho (χ m.1) t = t := by
    constructor
    · intro h
      have hu := ht m
      rw [h, ← hs] at hu
      exact congrArg Prod.fst (φ.injective hu)
    · intro h
      have hu := ht m
      rw [h,hs] at hu
      exact congrArg Prod.fst hu.symm
  have hbt : rho bit t ≠ t := by decide
  have hbs : rho bit s ≠ s := by
    intro h
    have hf' := hf (k,1)
    change _ ↔ rho (χ k) t = t at hf'
    rw [hk] at hf'
    apply hbt
    apply hf'.mp
    rcases cases₂ (χ (η (k,1)).1) with heq | heq
    · rw [heq,map_one,MulAut.one_apply]
    · rw [heq,h]
  have hchar (m : M × Y) : χ (η m).1 = χ m.1 := by
    have hh := hf m
    rcases cases₂ (χ (η m).1) with h1|h1 <;> rcases cases₂ (χ m.1) with h2|h2 <;>
      rw [h1,h2] at hh ⊢
    · exact False.elim (hbt (hh.mp (by rw [map_one,MulAut.one_apply])))
    · exact False.elim (hbs (hh.mpr (by rw [map_one,MulAut.one_apply])))
  obtain ⟨ε,hε⟩ := transvection_moves s (Ne.symm hbs)
  rw [hε] at hs
  have htf := ht (k,1)
  rw [hchar] at htf
  change φ (rho (χ k) t,1) = (rho (χ k) s,1) at htf
  rw [hk,hε,transvection_comm] at htf
  refine ⟨ε,hchar,?_⟩
  intro u
  rcases span_plane u with rfl|rfl|rfl|rfl
  · rw [map_one]
    exact map_one φ
  · exact hs
  · exact htf
  · have hprod : (t * rho bit t,(1 : H)) = (t,1) * (rho bit t,1) := by simp
    rw [hprod, map_mul, hs, htf, map_mul]
    exact Prod.ext rfl (one_mul _)

/-- There are two possible components H → C₂. Each one is Y-invariant. -/
theorem no_plane_component (hy : Good y) (χ : M →* C₂)
    (η : MulAut (M × Y)) (φ : MulAut (Coef H))
    (he : ∀ m c, φ (combine y M χ m c) = combine y M χ (η m) (φ c))
    (hchar : ∀ m, χ (η m).1 = χ m.1) :
    ∀ h, (φ (1,h)).1 = 1 := by
  have hinv (m : Y) (h : H) : (φ (1, y.ρ m h)).1 = (φ (1,h)).1 := by
    have h' := congrArg Prod.fst (he (1,m) (1,h))
    change (φ (rho (χ 1) 1,y.ρ m h)).1 = rho (χ (η (1,m)).1) (φ (1,h)).1 at h'
    rw [map_one (rho _),hchar] at h'
    change _ = rho (χ 1) (φ (1,h)).1 at h'
    rwa [map_one,map_one,MulAut.one_apply] at h'
  intro h
  let β : H →* S := (MonoidHom.fst _ _).comp (φ.toMonoidHom.comp (MonoidHom.inr _ _))
  have hz (π : S →* C₂) : π ((φ (1,h)).1) = 1 := by
    have hu := hy.coinv (π.comp β) (fun m b => congrArg π (hinv m b))
    exact DFunLike.congr_fun hu h
  exact Prod.ext (hz (MonoidHom.fst _ _)) (hz (MonoidHom.snd _ _))

/-- Common calculation for the two middle groups C₂ × Y and X × Y.
Only the first coordinate of the attaching map differs. -/
theorem normalized_common (hy : Good y) (hp : PreservesFirst M Y)
    (χ : M →* C₂) (hχ : ∃ k, χ k = bit)
    (η : MulAut (M × Y)) (φ : MulAut (Coef H)) (j : Coef H → M)
    (hsq : ∀ c, (η (j c, y.j c.2)).2 = y.j (φ c).2)
    (he : ∀ m c, φ (combine y M χ m c) = combine y M χ (η m) (φ c)) :
    ∃ (ε : C₂) (a : Y), (∀ m, χ (η m).1 = χ m.1) ∧
      (∀ m, (η m).2 = a * m.2 * a⁻¹) ∧
      (∀ c, φ c = (rho ε c.1, y.ρ a c.2)) := by
  obtain ⟨a,hτ,hφ⟩ := second_inner hy hp η φ j hsq
  have h0 : (φ (t,1)).2 = 1 := (hφ (t,1)).trans (map_one _)
  obtain ⟨ε,hχ',hρ⟩ := plane_intertwine y χ hχ η φ he h0
  have hν := no_plane_component hy χ η φ he hχ'
  refine ⟨ε,a,hχ',hτ,?_⟩
  intro c
  apply Prod.ext
  · have hprod : (c.1, (1 : H)) * (1,c.2) = c := by simp
    have h := congrArg (fun q => (φ q).1) hprod
    dsimp only at h
    rw [map_mul, Prod.fst_mul, hρ, hν, mul_one] at h
    exact h.symm
  · exact hφ c

/-- Every normalized pair of the first auxiliary datum is induced by
conjugation by an element of its middle group. -/
theorem normalizedY (hy : Good y) (p : Pair (dY y) (dY y)) :
    ∃ m : C₂ × Y, p.η = MulAut.conj m ∧ p.f = (dY y).ρ m := by
  obtain ⟨ε,a,hχ,hτ,hφ⟩ :=
    normalized_common hy (commutative_first hy) (MonoidHom.id C₂) ⟨bit,rfl⟩
      p.η p.f (fun _ => 1) (fun c => congrArg Prod.snd (p.square c)) p.intertwine
  refine ⟨(ε,a),?_,MulEquiv.ext hφ⟩
  apply MulEquiv.ext
  intro m
  rw [MulAut.conj_apply]
  apply Prod.ext
  · change (p.η m).1 = ε * m.1 * ε⁻¹
    rw [mul_comm ε, mul_inv_cancel_right]
    exact hχ m
  · exact hτ m

end Tower.Aux
end
