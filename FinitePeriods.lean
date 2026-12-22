import TowerObstruction
import Tower.Recurrence

/-!
# Finite periods of the automorphism tower

If the nth iterate of the full automorphism group operation on a finite
group G is isomorphic to G for some n > 0, then Aut(G) is isomorphic to G.

The main theorem is `no_nontrivial_finite_periods` near the end of this file.
It uses the tower in `Tower/Recurrence.lean`. The final corollary
`finite_automorphism_cycle` allows the groups to be given separately in
any universe, with isomorphisms at the successive steps.

## Checking this file

Use Lean and Mathlib v4.37.1 in the Automorphism-Towers repository.
Save this file beside `TowerObstruction.lean` and run

```
lake build TowerObstruction Tower.Recurrence
lake env lean FinitePeriods.lean
```

The two commands at the end of this file display the axioms used by the
main theorem and the corollary.

## Guide to the proof

* `Periods.cyclic_quotient` constructs a cyclic quotient in a bounded
  sequence of finite p-groups. Its kernel dies under successive inner maps.
* `Periods.local_inputs` proves the restriction, fixed-space, and transfer
  assertions needed in `FromRestriction.no_tower` from TowerObstruction.
  `Periods.elementary_centers` applies the resulting obstruction around a cycle.
* `Periods.stable_decomposition` splits off the eventual kernel of the inner
  maps. This part of the argument works for arbitrary finite groups.
* `Periods.periodic_rigid` uses a count of outer automorphisms to find a vertex
  where the kernel of the actions on the center and Frattini quotient consists
  of inner automorphisms. `KernelElem.Rigid.fixed` and `Periods.prime_period`
  settle cycles of p-groups.
* `Periods.no_exception` rules out contributions from a different prime to a
  local automorphism group. The two cases for the action of a complement
  are treated in `Periods.Orbit.exceptional` and `Periods.Orbit.full_cycle`.
* `Periods.Orbit.only_two` and `Periods.Orbit.fixed` reassemble the factors.
  The only input to the final argument is a positive return of a finite group.
-/

section
/-!
## Elementary abelian subgroups in the centralizer of a retract

Let `r : P →* S` be a retraction annihilating the center of `P`.  Every
homomorphism from `S` to the central p-torsion of `P` gives an automorphism
of `P` fixing the kernel of `r`. Among inner automorphisms coming from
the centralizer of `S`, only the identity fixes this kernel pointwise.
-/

namespace StableCyclic

open Subgroup CoreDisplacement

variable {p : ℕ} {P : Type*} [Group P]

/-- Central elements of order dividing `p`. -/
def torsion (p : ℕ) (P : Type*) [Group P] : Subgroup P where
  carrier := {x | x ∈ center P ∧ x ^ p = 1}
  one_mem' := ⟨(center P).one_mem, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨ha,hap⟩ ⟨hb,hbp⟩
    refine ⟨(center P).mul_mem ha hb, ?_⟩
    have h : Commute a b := mem_center_iff.mp hb a
    rw [h.mul_pow, hap, hbp, one_mul]
  inv_mem' := by
    rintro a ⟨ha,hap⟩
    refine ⟨(center P).inv_mem ha, ?_⟩
    rw [inv_pow, hap, inv_one]

/-- Automorphisms fixing a subgroup pointwise. -/
def fixes (U : Subgroup P) : Subgroup (MulAut P) where
  carrier := {a | ∀ x ∈ U, a x = x}
  one_mem' := fun x _ => MulAut.one_apply P x
  mul_mem' := by
    intro a b ha hb x hx
    rw [MulAut.mul_apply, hb x hx, ha x hx]
  inv_mem' := by
    intro a ha x hx
    exact (congrArg (fun y => a⁻¹ y) (ha x hx).symm).trans (MulAut.inv_apply_self P a x)

lemma conj_fixed_iff {S : Subgroup P} (r : P →* S)
    (hr : ∀ s : S, r s.val = s) (x : P) (hx : x ∈ centralizer (S : Set P)) :
    MulAut.conj x ∈ fixes r.ker ↔ x ∈ center P := by
  constructor
  · intro hf
    apply mem_center_iff.mpr
    intro y
    have hker : y * (r y).val⁻¹ ∈ r.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hr, mul_inv_cancel]
    have h1 := hf _ hker
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h1
    have h2 := mem_centralizer_iff.mp hx _ (r y).property
    calc
      y * x = (y * (r y).val⁻¹) * (x * (r y).val) := by
        rw [← h2, ← mul_assoc, inv_mul_cancel_right]
      _ = x * y := by rw [← mul_assoc, ← h1, mul_assoc, inv_mul_cancel_right]
  · intro hx y _
    rw [MulAut.conj_apply, ← mem_center_iff.mp hx y, mul_inv_cancel_right]

variable [Finite P]

lemma card_shears {S W : Subgroup P} (r : P →* S)
    (hr : ∀ s : S, r s.val = s) (hz : ∀ x ∈ center P, r x = 1)
    (hw : W ≤ center P) :
    Nat.card (S →* W) ≤ Nat.card (CentralLift.axes W ⊓ fixes r.ker : Subgroup (MulAut P)) := by
  choose d hd using fun f : S →* W => Shears.realize hw (f.comp r) (by
    intro w h
    rw [MonoidHom.comp_apply, hz w (hw h), map_one])
  have hfix : ∀ f : S →* W, (d f).val ∈ fixes r.ker := by
    intro f x hx
    apply mul_inv_eq_one.mp
    rw [hd, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
    rfl
  refine Nat.card_le_card_of_injective
    (fun f => ⟨(d f).val, (d f).property, hfix f⟩) ?_
  intro f g h
  have he : (d f).val = (d g).val := congrArg (fun u : ↥(CentralLift.axes W ⊓ fixes r.ker : Subgroup (MulAut P)) => u.val) h
  apply MonoidHom.ext
  intro s
  apply Subtype.ext
  have hh := hd f s.val
  rw [he, hd, MonoidHom.comp_apply, MonoidHom.comp_apply, hr] at hh
  exact hh.symm

/-- If more characters of `S` exist than central elements of order dividing
`p`, the inner image of `A` admits an elementary abelian enlargement of
order strictly greater than that of `A`. -/
theorem grow_of_characters (S : Subgroup P) (r : P →* S)
    (hr : ∀ x : S, r x.val = x) (hz : ∀ x ∈ center P, r x = 1)
    (hn : Nat.card (torsion p P) < Nat.card (S →* torsion p P))
    (A : Subgroup P) (hA : Elementary p A) (hc : A ≤ centralizer (S : Set P)) :
    ∃ B : Subgroup (MulAut P), Elementary p B ∧
      B ≤ centralizer (S.map MulAut.conj : Set (MulAut P)) ∧ Nat.card A < Nat.card B := by
  let W := torsion p P
  have hw : W ≤ center P := fun _ h => h.1
  have he : CentralLift.Elementary p W :=
    ⟨fun x _ _ hy => mem_center_iff.mp (hw hy) x, fun _ hz => hz.2⟩
  let T := CentralLift.axes W ⊓ fixes r.ker
  have he' := CentralLift.axes_elementary he
  have hT : Elementary p T :=
    ⟨fun x hx y hy => he'.comm x hx.1 y hy.1, fun x hx => he'.power x hx.1⟩
  have hcomm : ∀ x ∈ A, ∀ y ∈ T, Commute (MulAut.conj x) y :=
    fun x _ y hy => Shears.central_commute hw x y hy.1
  refine ⟨A.map MulAut.conj ⊔ T, product_elementary A MulAut.conj T hcomm hA hT, ?_, ?_⟩
  · apply sup_le
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      apply mem_centralizer_iff.mpr
      intro b hb
      obtain ⟨s,hs,rfl⟩ := mem_map.mp hb
      exact (show Commute s x from mem_centralizer_iff.mp (hc hx) s hs).map MulAut.conj
    · intro a ha
      apply mem_centralizer_iff.mpr
      intro b hb
      obtain ⟨s,_,rfl⟩ := mem_map.mp hb
      exact Shears.central_commute hw s a ha.1
  · let K := A ⊓ center P
    have hmem : ∀ x ∈ A, MulAut.conj x ∈ T ↔ x ∈ K := by
      intro x hx
      have hiff := conj_fixed_iff r hr x (hc hx)
      constructor
      · exact fun h => ⟨hx,hiff.mp h.2⟩
      · intro h
        have h1 : MulAut.conj x = 1 := by
          apply MulEquiv.ext
          intro y
          rw [MulAut.conj_apply, ← mem_center_iff.mp h.2 y, mul_inv_cancel_right]
          rfl
        rw [h1]
        exact T.one_mem
    have hcard := product_card A MulAut.conj T hcomm K inf_le_left hmem
    have hKW : K ≤ W := fun x hx => ⟨hx.2, hA.power x hx.1⟩
    have hlt : Nat.card K < Nat.card T :=
      lt_of_le_of_lt (card_le_of_le hKW) (lt_of_lt_of_le hn (card_shears r hr hz hw))
    apply Nat.lt_of_mul_lt_mul_right (a := Nat.card K)
    rw [hcard]
    exact Nat.mul_lt_mul_of_pos_left hlt Nat.card_pos

theorem grow [Fact p.Prime] (hp : IsPGroup p P) [Nontrivial P]
    (S : Subgroup P) (r : P →* S) (hr : ∀ x : S, r x.val = x)
    (hz : ∀ x ∈ center P, r x = 1) (hn : ¬ IsCyclic S)
    (A : Subgroup P) (hA : Elementary p A) (hc : A ≤ centralizer (S : Set P)) :
    ∃ B : Subgroup (MulAut P), Elementary p B ∧
      B ≤ centralizer (S.map MulAut.conj : Set (MulAut P)) ∧ Nat.card A < Nat.card B := by
  have : Nontrivial S := by
    by_contra hs
    have := not_nontrivial_iff_subsingleton.mp hs
    exact hn isCyclic_of_subsingleton
  have : Nontrivial (torsion p P) := by
    have := hp.center_nontrivial
    have hd := (hp.to_subgroup (center P)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨hc1,hc2⟩ := orderOf_eq_prime_iff.mp hc
    have hx : (c : P) ^ p = 1 := congrArg Subtype.val hc1
    exact ⟨⟨⟨c,c.property,hx⟩,1, fun h =>
      hc2 (Subtype.ext (congrArg (fun e : torsion p P => e.val) h))⟩⟩
  apply grow_of_characters S r hr hz _ A hA hc
  have hev := KernelCounting.evaluation (A := torsion p P) (hp.to_subgroup S)
    (fun z => Subtype.ext z.property.2)
  exact lt_of_not_ge (fun h => hn (hev.2 h))

end StableCyclic
end

section
/-!
## Images that survive every later conjugation

Work along an infinite sequence with a uniform bound on the orders.  A finite
cycle gives such a sequence.  We allow the identifications at each step to be
arbitrary. The paths below remember the homomorphisms as well as the endpoints.
-/
namespace Periods

open Subgroup CoreDisplacement

universe u

lemma attained {α : Type*} (t : α → Prop) (f : α → ℕ) (B : ℕ)
    (h : ∃ a, t a) (hb : ∀ a, f a ≤ B) :
    ∃ a, t a ∧ ∀ b, t b → f b ≤ f a := by
  classical
  let R : ℕ → Prop := fun n => ∃ a, t a ∧ f a = n
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, hc, ec⟩ := Nat.findGreatest_spec (P := R) (hb a) ⟨a,ha,rfl⟩
  refine ⟨c,hc, fun b h => ?_⟩
  rw [ec]
  exact Nat.le_findGreatest (P := R) (hb b) ⟨b,h,rfl⟩

lemma bottom (p : ℕ) {G : Type*} [Group G] : Elementary p (⊥ : Subgroup G) := by
  constructor
  · intro x hx y _
    rw [mem_bot.mp hx]
    exact Commute.one_left _
  · intro x hx
    rw [mem_bot.mp hx, one_pow]

lemma elementary_map {G H : Type*} [Group G] [Group H] {p : ℕ} {A : Subgroup G}
    (ha : Elementary p A) (f : G →* H) : Elementary p (A.map f) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (ha.comm x hx y hy).map f
  · rintro _ ⟨x,hx,rfl⟩
    rw [← map_pow, ha.power x hx, map_one]

lemma centralizes_map {G H : Type*} [Group G] [Group H] {A S : Subgroup G}
    (hc : A ≤ centralizer (S : Set G)) (f : G →* H) :
    A.map f ≤ centralizer (S.map f : Set H) := by
  rintro _ ⟨x,hx,rfl⟩
  apply mem_centralizer_iff.mpr
  rintro _ ⟨y,hy,rfl⟩
  exact (show Commute y x from mem_centralizer_iff.mp (hc hx) y hy).map f

variable {P : ℕ → Type u} [∀ i, Group (P i)] (v : ∀ i, P i →* P (i+1))

inductive Path : ∀ i j, (P i →* P j) → Prop where
  | nil (i) : Path i i (MonoidHom.id _)
  | step {i j} {f : P i →* P j} (h : Path i j f) : Path i (j+1) ((v j).comp f)

variable {v} {i j k : ℕ}

lemma Path.join {f : P i →* P j} {g : P j →* P k}
    (hf : Path v i j f) (hg : Path v j k g) : Path v i k (g.comp f) := by
  induction hg with
  | nil => exact hf
  | step _ ih => exact ih.step

lemma Path.eq_through {f : P 0 →* P j} (h : Path v 0 j f) :
    f = CorePropagation.through v j := by
  induction j with
  | zero => cases h; rfl
  | succ j ih =>
    cases h with
    | step h => rw [ih h]; rfl

variable (v)

def Survives (i : ℕ) (S : Subgroup (P i)) : Prop :=
  ∀ {j} {f : P i →* P j}, Path v i j f → Set.InjOn f S

variable {v} {S : Subgroup (P i)} {f : P i →* P j}

lemma Survives.map (hs : Survives v i S) (h : Path v i j f) :
    Survives v j (S.map f) := by
  rintro k g hg _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  exact congrArg f (hs (h.join hg) hx hy he)

lemma Survives.injective (hs : Survives v i S) (h : Path v i j f) :
    Function.Injective (f.subgroupMap S) := by
  intro x y e
  exact Subtype.ext (hs h x.property y.property (congrArg Subtype.val e))

lemma Survives.nonc (hs : Survives v i S) (h : Path v i j f) (hn : ¬ IsCyclic S) :
    ¬ IsCyclic (S.map f) := fun _ => hn (isCyclic_of_injective _ (hs.injective h))

lemma Survives.card (hs : Survives v i S) (h : Path v i j f) :
    Nat.card (S.map f) = Nat.card S :=
  (Nat.card_congr (Equiv.ofBijective _ ⟨hs.injective h,f.subgroupMap_surjective S⟩)).symm

lemma Survives.subgroup {T : Subgroup (P i)} (hs : Survives v i S) (h : T ≤ S) :
    Survives v i T := by
  intro j g hf
  exact (hs hf).mono h

variable [∀ i, Finite (P i)]

lemma minimal_image (v : ∀ i, P i →* P (i+1)) (i : ℕ) :
    ∃ j, ∃ f : P i →* P j, Path v i j f ∧ Survives v j f.range := by
  classical
  let R (n : ℕ) := ∃ j, ∃ f : P i →* P j, Path v i j f ∧ Nat.card f.range = n
  have h : ∃ n, R n := ⟨_,i,_,Path.nil i,rfl⟩
  obtain ⟨j,f,hf,he⟩ := Nat.find_spec h
  refine ⟨j,f,hf,?_⟩
  intro k g hg
  have hm := Nat.find_min' h (m := Nat.card (g.comp f).range) ⟨k,_,hf.join hg,rfl⟩
  rw [← he,MonoidHom.range_comp] at hm
  have hs := g.subgroupMap_surjective f.range
  have hb := (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨hs, le_antisymm hm (Nat.card_le_card_of_surjective _ hs)⟩
  intro x hx y hy he
  exact congrArg Subtype.val (hb.1 (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) (Subtype.ext he))

/-- A subgroup of maximal surviving order is a retract. The retraction kills
everything annihilated by the first map. -/
lemma Survives.retract (hs : Survives v i S)
    (hm : ∀ k (T : Subgroup (P k)), Survives v k T →
      ¬ IsCyclic T → Nat.card T ≤ Nat.card S)
    (hn : ¬ IsCyclic S) :
    ∃ r : P i →* S, (∀ x : S, r x.val = x) ∧ ∀ x, v i x = 1 → r x = 1 := by
  obtain ⟨j,g,hg,ht⟩ := minimal_image v (i+1)
  let w := g.comp (v i)
  have hw : Path v i j w := ((Path.nil i).step).join hg
  have hle : S.map w ≤ g.range := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩
  have hn' : ¬ IsCyclic g.range := by
    intro h
    exact hs.nonc hw hn (isCyclic_of_injective (inclusion hle) (inclusion_injective hle))
  let u := g.rangeRestrict.comp (v i)
  let l := u.comp S.subtype
  have hi : Function.Injective l := by
    intro a b h
    exact Subtype.ext (hs hw a.property b.property (congrArg Subtype.val h))
  let e := MulEquiv.ofBijective l ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hi, le_antisymm (Nat.card_le_card_of_injective _ hi) (hm _ _ ht hn')⟩)
  refine ⟨e.symm.toMonoidHom.comp u, fun x => e.symm_apply_apply x, ?_⟩
  intro x hx
  have hu : u x = 1 := Subtype.ext (show g (v i x) = 1 by rw [hx, map_one])
  rw [MonoidHom.comp_apply,hu,map_one]

lemma inner_center {G H : Type*} [Group G] [Group H] (e : MulAut G ≃* H)
    {x : G} (h : x ∈ center G) : CoreTower.inner e x = 1 := by
  have : MulAut.conj x = 1 := by
    apply MulEquiv.ext
    intro y
    rw [MulAut.conj_apply, ← mem_center_iff.mp h y, mul_inv_cancel_right]
    rfl
  change e (MulAut.conj x) = 1
  rw [this, map_one]

variable (e : ∀ i, MulAut (P i) ≃* P (i+1)) {p : ℕ}

/-- In a bounded tower of finite p-groups every subgroup on which the
future conjugation maps are injective is cyclic. -/
theorem cyclic [Fact p.Prime] (hp : ∀ i, IsPGroup p (P i))
    {B : ℕ} (hb : ∀ i, Nat.card (P i) ≤ B)
    (hs : Survives (fun i => CoreTower.inner (e i)) i S) : IsCyclic S := by
  classical
  let u := fun i => CoreTower.inner (e i)
  by_contra hn
  let R : (Σ i, Subgroup (P i)) → Prop := fun a =>
    Survives u a.1 a.2 ∧ ¬ IsCyclic a.2
  obtain ⟨⟨i₀,S₀⟩,hr,hm⟩ := attained R (fun a => Nat.card a.2) B
    ⟨⟨i,S⟩,hs,hn⟩ (fun a => (card_le_card_group _).trans (hb _))
  let D : (Σ i, Subgroup (P i) × Subgroup (P i)) → Prop := fun a =>
    R ⟨a.1,a.2.1⟩ ∧ Nat.card a.2.1 = Nat.card S₀ ∧ Elementary p a.2.2 ∧
      a.2.2 ≤ centralizer (a.2.1 : Set (P a.1))
  obtain ⟨⟨j,T,A⟩,⟨⟨ht,hnt⟩,he,ha,hc⟩,hmax⟩ := attained D (fun a => Nat.card a.2.2) B
    ⟨⟨i₀,S₀,⊥⟩,hr,rfl,bottom p,bot_le⟩ (fun a => (card_le_card_group _).trans (hb _))
  change Survives u j T at ht
  change Nat.card T = Nat.card S₀ at he
  obtain ⟨r,hr,hz⟩ := ht.retract (by
    intro k L hl hnl
    rw [he]
    exact hm ⟨k,L⟩ ⟨hl,hnl⟩) hnt
  have : Nontrivial (P j) := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    exact hnt isCyclic_of_subsingleton
  obtain ⟨C,hC,hcz,hlt⟩ := StableCyclic.grow (hp j) T r hr
    (fun _ hx => hz _ (inner_center _ hx)) hnt A ha hc
  have hstep : Path u j (j+1) (u j) := (Path.nil j).step
  let b := (e j).toMonoidHom
  have hc' := centralizes_map hcz b
  rw [map_map] at hc'
  have hub : Function.Injective b := (e j).injective
  have hm' : Nat.card (C.map b) ≤ Nat.card A :=
    hmax ⟨j+1,T.map (u j),C.map b⟩ ⟨⟨ht.map hstep,ht.nonc hstep hnt⟩,
      (ht.card hstep).trans he, elementary_map hC b,hc'⟩
  rw [card_map_of_injective hub] at hm'
  exact hlt.not_ge hm'

theorem cyclic_quotient [Fact p.Prime] (hp : ∀ i, IsPGroup p (P i))
    {B : ℕ} (hb : ∀ i, Nat.card (P i) ≤ B) :
    ∃ j, ∃ C : Subgroup (P j), IsCyclic C ∧ ∃ q : P 0 →* C, Function.Surjective q ∧
    ∀ x ∈ q.ker, ∃ n, CorePropagation.through (fun i => CoreTower.inner (e i)) n x = 1 := by
  obtain ⟨j,f,hf,hs⟩ := minimal_image (fun i => CoreTower.inner (e i)) 0
  refine ⟨j,f.range,cyclic e hp hb hs,f.rangeRestrict,f.rangeRestrict_surjective,?_⟩
  intro x hx
  refine ⟨j,?_⟩
  rw [← hf.eq_through]
  exact congrArg Subtype.val (MonoidHom.mem_ker.mp hx)

include e in
/-- Boundedness supplies the two global inputs of the obstruction in §4. -/
theorem bounded_high [Fact p.Prime] (hp : ∀ i, IsPGroup p (P i))
    {B : ℕ} (hb : ∀ i, Nat.card (P i) ≤ B)
    (hz : ∀ i, ∃ z ∈ center (P i), z ^ p ≠ 1)
    (hl : ∀ i, ∀ A : Subgroup (P i), Largest p A → FromRestriction.RestrictionInputs p A) :
    False := by
  let R : (Σ i, Subgroup (P i)) → Prop := fun a => Elementary p a.2
  obtain ⟨⟨i,E⟩,he,hm⟩ := attained R (fun a => Nat.card a.2) B
    ⟨⟨0,⊥⟩,bottom p⟩ (fun a => (card_le_card_group _).trans (hb _))
  let e' : ∀ k, MulAut (P (i+k)) ≃* P (i+(k+1)) := fun k => e (i+k)
  obtain ⟨j,C,hc,q,_,hq⟩ := cyclic_quotient (P := fun k => P (i+k)) e'
    (fun k => hp (i+k)) (fun k => hb (i+k))
  exact FromRestriction.no_tower (P := fun k => P (i+k)) e' (fun k => hp (i+k))
    (fun k => hz (i+k)) E he (fun k A hA => hm ⟨i+k,A⟩ hA) q hq (fun k => hl (i+k))
end Periods
end

/-! ## Crossed maps and restriction -/

section
namespace TowerRestrict

open Subgroup
variable {G M : Type*} [Group G] [CommGroup M]

/-- Multiplicative crossed maps. -/
def Z (ρ : G →* MulAut M) : Subgroup (G → M) where
  carrier := {c | ∀ x y, c (x*y) = c x * ρ x (c y)}
  one_mem' := by intro x y; simp
  mul_mem' := by
    intro a b ha hb x y
    simp only [Pi.mul_apply, ha x y, hb x y, map_mul]
    ac_rfl
  inv_mem' := by
    intro a ha x y
    simp only [Pi.inv_apply, ha x y, map_inv, mul_inv]

/-- Crossed maps into the permutation module on G/H tensored with M. -/
def T (ρ : G →* MulAut M) (H : Subgroup G) [H.Normal] :
    Subgroup (G → G ⧸ H → M) where
  carrier := {c | ∀ x y i, c (x*y) i = c x i * ρ x (c y (((x⁻¹ : G) : G ⧸ H) * i))}
  one_mem' := by intro x y i; simp
  mul_mem' := by
    intro a b ha hb x y i
    simp only [Pi.mul_apply, ha x y i, hb x y i, map_mul]
    ac_rfl
  inv_mem' := by
    intro a ha x y i
    simp only [Pi.inv_apply, ha x y i, map_inv, mul_inv]

end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup
variable {Q M W : Type*} [Group Q] [CommGroup M] [CommGroup W] [Finite M] {p : ℕ}
    [Fact p.Prime]

theorem splitting (he : ∀ x : M, x ^ p = 1) (A : Subgroup M) :
    ∃ B : Subgroup M, Disjoint A B ∧ A ⊔ B = ⊤ := by
  obtain ⟨B,hB,hmax⟩ := (Set.toFinite {B : Subgroup M | Disjoint A B}).exists_maximal
    ⟨⊥,disjoint_bot_right⟩
  refine ⟨B,hB,top_unique ?_⟩
  intro x _
  by_contra hx
  have hne : x ≠ 1 := fun h => hx (h.symm ▸ one_mem _)
  have hc : Nat.card (zpowers x) = p := (Nat.card_zpowers x).trans (orderOf_eq_prime (he x) hne)
  have : Fact (Nat.card (zpowers x)).Prime := ⟨hc.symm ▸ Fact.out⟩
  have hD : Disjoint (A ⊔ B) (zpowers x) := by
    have hb : (A ⊔ B).subgroupOf (zpowers x) = ⊥ := by
      apply (eq_bot_or_eq_top_of_prime_card _).resolve_right
      intro h
      exact hx (mem_subgroupOf.mp (show (⟨x,mem_zpowers x⟩ : zpowers x) ∈
        (A ⊔ B).subgroupOf (zpowers x) by rw [h]; exact mem_top _))
    refine disjoint_def.mpr fun {z} hz hz' => ?_
    have hm : (⟨z,hz'⟩ : zpowers x) ∈ (A ⊔ B).subgroupOf (zpowers x) := mem_subgroupOf.mpr hz
    rw [hb, mem_bot] at hm
    exact congrArg Subtype.val hm
  have hd : Disjoint A (B ⊔ zpowers x) := by
    refine disjoint_def.mpr fun {z} hz h => ?_
    obtain ⟨b,hb,t,ht,rfl⟩ := mem_sup.mp h
    have hm : t ∈ A ⊔ B := by
      simpa only [inv_mul_cancel_left] using (A ⊔ B).mul_mem
        (show b⁻¹ ∈ A ⊔ B from (show B ≤ A ⊔ B from le_sup_right) (B.inv_mem hb)) ((show A ≤ A ⊔ B from le_sup_left) hz)
    rw [disjoint_def.mp hD hm ht, mul_one] at hz ⊢
    exact disjoint_def.mp hB hz hb
  have hle : zpowers x ≤ A ⊔ B := le_sup_right.trans ((show B ⊔ zpowers x ≤ B from hmax hd le_sup_left).trans le_sup_right)
  exact hx (hle (mem_zpowers x))

theorem retraction (he : ∀ x : M, x ^ p = 1) (f : W →* M) (hi : Function.Injective f) :
    ∃ r : M →* W, ∀ w, r (f w) = w := by
  obtain ⟨B,hB,hmax⟩ := splitting he f.range
  let π := QuotientGroup.mk' B
  have hb : Function.Bijective (π.comp f) := by
    constructor
    · intro x y h
      apply hi
      exact inv_mul_eq_one.mp (disjoint_def.mp hB
        (f.range.mul_mem (f.range.inv_mem ⟨x,rfl⟩) ⟨y,rfl⟩)
        (QuotientGroup.eq.mp h))
    · intro q
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective B q
      obtain ⟨a,⟨w,rfl⟩,b,hb,rfl⟩ := mem_sup.mp
        (show x ∈ f.range ⊔ B by rw [hmax]; exact mem_top _)
      refine ⟨w,?_⟩
      have h : π b = 1 := (QuotientGroup.eq_one_iff _).mpr hb
      change π (f w) = π (f w * b)
      rw [map_mul,h,mul_one]
  let e := MulEquiv.ofBijective (π.comp f) hb
  exact ⟨e.symm.toMonoidHom.comp π, fun w => e.symm_apply_apply w⟩

theorem embed [Finite Q] (hQ : IsPGroup p Q) (he : ∀ x : M, x ^ p = 1)
    (ρ : Q →* MulAut M) (f : W →* M) (hi : Function.Injective f)
    (hfix : ∀ x : M, (∀ q, ρ q x = x) ↔ x ∈ f.range) :
    ∃ e : M →* (Q → W), Function.Injective e ∧
      (∀ q x i, e (ρ q x) i = e x (i*q)) ∧ ∀ w i, e (f w) i = w := by
  obtain ⟨r,hr⟩ := retraction he f hi
  let e : M →* (Q → W) := {
    toFun x q := r (ρ q x)
    map_one' := by ext; simp
    map_mul' x y := by ext; simp }
  have hact : ∀ q x i, e (ρ q x) i = e x (i*q) := by
    intro q x i
    change r (ρ i (ρ q x)) = r (ρ (i*q) x)
    rw [map_mul, MulAut.mul_apply]
  have hf : ∀ w i, e (f w) i = w := by
    intro w i
    change r (ρ i (f w)) = w
    rw [(hfix _).mpr ⟨w,rfl⟩ i,hr]
  refine ⟨e,?_,hact,hf⟩
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  by_contra hne
  let : MulAction Q e.ker := {
    smul q y := ⟨ρ q y, by
      rw [MonoidHom.mem_ker]
      funext i
      rw [hact,MonoidHom.mem_ker.mp y.property]
      rfl⟩
    one_smul y := Subtype.ext (show ρ 1 y = _ by rw [map_one]; rfl)
    mul_smul a b y := Subtype.ext (show ρ (a*b) y = _ by rw [map_mul]; rfl) }
  have hker : IsPGroup p e.ker := fun y => ⟨1,by rw [pow_one]; exact Subtype.ext (he y)⟩
  have : Nontrivial e.ker :=
    ⟨⟨⟨x,hx⟩,1,fun h => hne (congrArg (fun y : e.ker => y.val) h)⟩⟩
  obtain ⟨y,hy,hy'⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point e.ker
    (hker.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne') (a := 1)
    (MulAction.mem_fixedPoints.mpr fun q => Subtype.ext (map_one (ρ q)))
  have hm : y.val ∈ f.range := (hfix _).mp
    (fun q => congrArg Subtype.val (MulAction.mem_fixedPoints.mp hy q))
  obtain ⟨w,hw⟩ := hm
  have hw1 : w = 1 := by
    rw [← hf w 1,hw,MonoidHom.mem_ker.mp y.property]; rfl
  rw [hw1,map_one] at hw
  exact hy' (Subtype.ext hw)

end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup

variable {G M : Type*} [Group G] [CommGroup M] (ρ : G →* MulAut M) (H : Subgroup G)
    [H.Normal]

def slide (q : G ⧸ H) (c : T ρ H) : T ρ H :=
  ⟨fun x i => c.val x (i*q), by
    intro x y i
    dsimp only
    rw [c.property x y (i*q), mul_assoc]⟩

def shift : G ⧸ H →* MulAut (T ρ H) where
  toFun q := {
    toFun := slide ρ H q
    invFun := slide ρ H q⁻¹
    left_inv c := by
      apply Subtype.ext; funext x i
      change c.val x (i*q⁻¹*q) = _
      rw [inv_mul_cancel_right]
    right_inv c := by
      apply Subtype.ext; funext x i
      change c.val x (i*q*q⁻¹) = _
      rw [mul_inv_cancel_right]
    map_mul' _ _ := rfl }
  map_one' := by
    apply MulEquiv.ext
    intro c; apply Subtype.ext; funext x i
    change c.val x (i*1) = c.val x i
    rw [mul_one]
  map_mul' a b := by
    apply MulEquiv.ext
    intro c; apply Subtype.ext; funext x i
    change c.val x (i*(a*b)) = c.val x (i*a*b)
    rw [mul_assoc]

def diag : Z ρ →* T ρ H where
  toFun z := ⟨fun x _ => z.val x, fun x y _ => z.property x y⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem embedT {p : ℕ} [Fact p.Prime] [Finite G] [Finite M]
    (hG : IsPGroup p G) (he : ∀ x : M, x ^ p = 1)
    (ρ : G →* MulAut M) (H : Subgroup G) [H.Normal] :
    ∃ e : T ρ H →* (G ⧸ H → Z ρ), Function.Injective e ∧
      (∀ q x i, e (shift ρ H q x) i = e x (i*q)) ∧ ∀ w i, e (diag ρ H w) i = w := by
  apply embed (hG.to_quotient H)
  · intro c; apply Subtype.ext; funext x i
    exact he (c.val x i)
  · intro a b h
    exact Subtype.ext (funext fun x =>
      congrArg (fun c : T ρ H => c.val x 1) h)
  · intro c
    constructor
    · intro hc
      have hf (x : G) (i : G ⧸ H) : c.val x i = c.val x 1 := by
        have h : c.val x (1*i) = c.val x 1 :=
          congrArg (fun w : T ρ H => w.val x 1) (hc i)
        simpa using h
      refine ⟨⟨fun x => c.val x 1,?_⟩,?_⟩
      · intro x y
        dsimp only
        rw [c.property x y 1,hf y]
      · exact Subtype.ext (funext fun x => funext fun i => (hf x i).symm)
    · rintro ⟨w,rfl⟩ _
      rfl

end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup

variable {G M : Type*} [Group G] [CommGroup M] {ρ : G →* MulAut M} {H : Subgroup G}
    [H.Normal]

theorem Z_one (c : Z ρ) : c.val 1 = 1 := by
  have h := c.property 1 1
  rw [one_mul,map_one,MulAut.one_apply] at h
  exact mul_left_cancel (show c.val 1 * c.val 1 = c.val 1 * 1 by rw [← h,mul_one])

variable (r : G ⧸ H → G) (hr : ∀ i, (r i : G ⧸ H) = i)

def trans (hr : ∀ i, (r i : G ⧸ H) = i) (x : G) (i : G ⧸ H) : H :=
  ⟨(r i)⁻¹ * x * r (((x⁻¹ : G) : G ⧸ H)*i), by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv,hr,hr,QuotientGroup.mk_inv]
    group⟩

def induce (hr : ∀ i, (r i : G ⧸ H) = i) (d : Z (ρ.comp H.subtype)) : T ρ H :=
  ⟨fun x i => ρ (r i) (d.val (trans r hr x i)), by
    intro x y i
    let j := ((x⁻¹ : G) : G ⧸ H)*i
    have h : trans r hr (x*y) i = trans r hr x i * trans r hr y j := by
      apply Subtype.ext
      dsimp only [trans, Subgroup.coe_mul,j]
      rw [mul_inv_rev,QuotientGroup.mk_mul, mul_assoc (_ : G ⧸ H)]
      group
    dsimp only
    rw [h,d.property _ _,map_mul,MonoidHom.comp_apply,Subgroup.subtype_apply]
    congr 1
    rw [← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul]
    dsimp only [trans,j]
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]⟩

def principal (ρ : G →* MulAut M) (m : G ⧸ H → M) : T ρ H :=
  ⟨fun x i => m i / ρ x (m (((x⁻¹ : G) : G ⧸ H)*i)), by
    intro x y i
    dsimp only
    rw [map_mul,MulAut.mul_apply,mul_inv_rev,QuotientGroup.mk_mul,
      mul_assoc (_ : G ⧸ H),map_div,div_mul_div_cancel]⟩

theorem shapiro_inj (hr : ∀ i, (r i : G ⧸ H) = i) (h1 : r 1 = 1)
    (ρ : G →* MulAut M) :
    Function.Injective (fun t : Z (ρ.comp H.subtype) × (G ⧸ H → M) =>
      (induce r hr t.1 * principal ρ t.2, t.2 1)) := by
  rintro ⟨c,m⟩ ⟨d,n⟩ h
  have hmn : m 1 = n 1 := congrArg Prod.snd h
  have hh (x : G) (i : G ⧸ H) :
      ρ (r i) (c.val (trans r hr x i)) * (m i / ρ x (m (((x⁻¹ : G) : G ⧸ H)*i))) =
      ρ (r i) (d.val (trans r hr x i)) * (n i / ρ x (n (((x⁻¹ : G) : G ⧸ H)*i))) :=
    congrArg (fun t : T ρ H × M => t.1.val x i) h
  have hcd : c = d := by
    apply Subtype.ext; funext x
    have hx : (((x.val⁻¹ : G) : G ⧸ H)*1) = 1 := by
      rw [mul_one,QuotientGroup.mk_inv,(QuotientGroup.eq_one_iff _).mpr x.property,inv_one]
    have ht : trans r hr x.val 1 = x := by
      apply Subtype.ext
      dsimp only [trans]
      rw [hx,h1,inv_one,one_mul,mul_one]
    have h' := hh x.val 1
    rw [ht,hx,hmn] at h'
    exact (ρ (r 1)).injective (mul_right_cancel h')
  subst d
  congr 1
  funext i
  have h' := mul_left_cancel (hh (r i) i)
  rw [QuotientGroup.mk_inv,hr,inv_mul_cancel,hmn] at h'
  exact div_left_inj.mp h'

theorem shapiro (ρ : G →* MulAut M) (H : Subgroup G) [H.Normal] [Finite G] [Finite M] :
    Nat.card (Z (ρ.comp H.subtype)) * Nat.card M ^ H.index ≤ Nat.card (T ρ H) * Nat.card M := by
  classical
  let r : G ⧸ H → G := fun i => if i = 1 then 1 else Quotient.out i
  have hr (i : G ⧸ H) : (r i : G ⧸ H) = i := by
    dsimp only [r]
    split
    · next h => rw [h, QuotientGroup.mk_one]
    · exact QuotientGroup.out_eq' i
  have h := Nat.card_le_card_of_injective _ (shapiro_inj r hr (by simp [r]) ρ)
  rwa [Nat.card_prod,Nat.card_prod,Nat.card_fun,← index_eq_card] at h

end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup CoreDisplacement CentralLift
open scoped IsMulCommutative
variable {P : Type*} [Group P] {E : Subgroup P}

theorem card_quot (A D : Subgroup P) [D.Normal] [IsMulCommutative A]
    (ρ : P ⧸ D →* MulAut A)
    (hρ : ∀ x : P, ∀ e : A, (ρ x e).val = x * e.val * x⁻¹) :
    Nat.card (Z ρ) = Nat.card {d : P ⧸ D → P // Crossed A (fun x : P => d x)} := by
  let v : Z ρ → {d : P ⧸ D → P // Crossed A (fun x : P => d x)} := fun c =>
    ⟨fun i => (c.val i).val, fun x => (c.val x).property, by
      intro x y
      dsimp only
      rw [QuotientGroup.mk_mul, c.property _ _, Subgroup.coe_mul, hρ]⟩
  apply Nat.card_congr (Equiv.ofBijective v ?_)
  constructor
  · intro a b hab
    apply Subtype.ext; funext i; apply Subtype.ext
    exact congrArg (fun d : {d : P ⧸ D → P // Crossed A (fun x : P => d x)} => d.val i) hab
  · intro d
    have hd (q : P ⧸ D) : d.val q ∈ A :=
      QuotientGroup.induction_on q d.property.mem
    refine ⟨⟨fun q => ⟨d.val q,hd q⟩,?_⟩,rfl⟩
    intro i j
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective i
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective j
    apply Subtype.ext
    dsimp only
    rw [Subgroup.coe_mul,hρ,← QuotientGroup.mk_mul]
    exact d.property.mul x y

theorem card_Z [E.Normal] [IsMulCommutative E] (ρ : P ⧸ E →* MulAut E)
    (hρ : ∀ x : P, ∀ e : E, (ρ x e).val = x * e.val * x⁻¹)
    (h : Nat.card (Derivations.Z E) = Nat.card (F E)) :
    Nat.card (Z ρ) = Nat.card E := by
  have hf : F E = E := E.normalCore_eq_self
  have hb : B E = E := le_antisymm ((B_le_L _).trans (normalClosure_eq_self E).le)
    (hf.ge.trans (F_le_B _))
  unfold Derivations.Z at h
  rw [hf,hb] at h
  exact (card_quot E E ρ hρ).trans h

end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup CoreDisplacement
variable {p : ℕ} [Fact p.Prime] {G M Y : Type*}
    [Group G] [CommGroup M] [Group Y] [Finite G] [Finite M]

theorem normal_bound (hG : IsPGroup p G) (he : ∀ x : M, x ^ p = 1)
    (ρ : G →* MulAut M) (H : Subgroup G) [H.Normal] :
    Nat.card (Z (ρ.comp H.subtype)) * Nat.card M ^ H.index ≤
      Nat.card M * Nat.card (Z ρ) ^ H.index := by
  obtain ⟨e,hi,-,-⟩ := embedT hG he ρ H
  have hb := Nat.card_le_card_of_injective e hi
  rw [Nat.card_fun, ← index_eq_card] at hb
  rw [Nat.mul_comm (Nat.card M)]
  exact (shapiro ρ H).trans (Nat.mul_le_mul_right _ hb)

theorem sub_bound {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) (he : ∀ x : M, x ^ p = 1)
    (ρ : G →* MulAut M) (hz : Nat.card (Z ρ) ≤ Nat.card M)
    (f : Y →* G) (hf : Function.Injective f) : Nat.card (Z (ρ.comp f)) ≤ Nat.card M := by
  by_cases ht : f.range = ⊤
  · have hs : Function.Surjective f := MonoidHom.range_eq_top.mp ht
    let j := MulEquiv.ofBijective f ⟨hf,hs⟩
    let m : Z (ρ.comp f) → Z ρ := fun c => ⟨fun x => c.val (j.symm x), by
      intro x y
      dsimp only
      rw [map_mul,c.property _ _,MonoidHom.comp_apply]
      change _ * ρ (j (j.symm x)) _ = _
      rw [j.apply_symm_apply]⟩
    have hi : Function.Injective m := by
      intro a b hab
      apply Subtype.ext; funext y
      obtain ⟨x,rfl⟩ := j.symm.surjective y
      exact congrArg (fun c : Z ρ => c.val x) hab
    exact (Nat.card_le_card_of_injective m hi).trans hz
  obtain ⟨H,hH,hfH⟩ := (eq_top_or_exists_le_coatom f.range).resolve_left ht
  have := hG.isNilpotent
  have : H.Normal :=
    NormalizerCondition.normal_of_coatom H Group.normalizerCondition_of_isNilpotent hH
  have hZ : Nat.card (Z (ρ.comp H.subtype)) ≤ Nat.card M :=
    Nat.le_of_mul_le_mul_right ((normal_bound hG he ρ H).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _))) (Nat.pow_pos Nat.card_pos)
  let f' := f.codRestrict H (fun y => hfH ⟨y,rfl⟩)
  have hi : Function.Injective f' := fun _ _ h => hf (congrArg Subtype.val h)
  exact sub_bound (hG.to_subgroup H) he (ρ.comp H.subtype) hZ f' hi
termination_by Nat.card G
decreasing_by exact lt_of_not_ge fun hge => hH.1 (eq_of_le_of_card_ge le_top (by rwa [card_top]))

open scoped IsMulCommutative
variable {P : Type*} [Group P] [Finite P] {E : Subgroup P}

def act (h : Elementary p E) : P ⧸ B E →* MulAut (F E) :=
  QuotientGroup.lift (B E) MulAut.conjNormal (by
    intro x hx; rw [MonoidHom.mem_ker]; apply MulEquiv.ext
    intro e; apply Subtype.ext
    rw [MulAut.conjNormal_apply,
      ← mem_centralizer_iff.mp (B_centralizes_F h hx) _ e.property,mul_inv_cancel_right]
    rfl)

theorem count (hp : IsPGroup p P) (h : Elementary p E) : KernelCounting.Inequality E := by
  have : IsMulCommutative (F E) := isMulCommutative_iff.mpr fun x y =>
    Subtype.ext (h.comm _ (F_le_E E x.property) _ (F_le_E E y.property))
  let ρ := act h
  have he : ∀ x : F E, x ^ p = 1 := fun x => Subtype.ext (h.power _ (F_le_E E x.property))
  have htriv (x : K E) (e : F E) : ρ x e = e := by
    obtain ⟨a,ha,ha'⟩ := x.property
    rw [← ha']
    apply Subtype.ext
    change a * e.val * a⁻¹ = e.val
    rw [← mem_centralizer_iff.mp ha _ e.property,mul_inv_cancel_right]
  have : (K E).Normal := by unfold K; infer_instance
  let v : (K E →* F E) → Z (ρ.comp (K E).subtype) :=
    fun d => ⟨d,by
      intro x y
      rw [map_mul,MonoidHom.comp_apply,Subgroup.subtype_apply,htriv]⟩
  have hv : Function.Injective v := fun a b h => MonoidHom.ext fun y =>
    congrArg (fun c : Z (ρ.comp (K E).subtype) => c.val y) h
  have hcard : Nat.card (Z ρ) = Nat.card (Derivations.Z E) :=
    card_quot (F E) (B E) ρ (fun _ _ => rfl)
  unfold KernelCounting.Inequality
  rw [← hcard]
  exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective v hv)).trans
    (normal_bound (hp.to_quotient (B E)) he ρ (K E))

end TowerRestrict
end

/-! ## The fixed-space count -/

section
namespace TowerRestrict
open Subgroup
variable {p : ℕ} [Fact p.Prime] {G M Y : Type*} [Group G] [CommGroup M] [Group Y]
    [Finite G] [Finite M] [Finite Y]

theorem regular (hp : IsPGroup p Y) (he : ∀ x : M, x ^ p = 1)
    (σ : Y →* MulAut M) (W : Subgroup M)
    (hf : ∀ x : M, (∀ y, σ y x = x) ↔ x ∈ W)
    (hz : Nat.card (Z σ) * Nat.card W ≤ Nat.card M) :
    Nat.card M = Nat.card W ^ Nat.card Y := by
  apply le_antisymm
  · obtain ⟨e,hi,-,-⟩ := embed hp he σ W.subtype W.subtype_injective (by
      intro x; rw [hf,subtype_range])
    simpa only [Nat.card_fun] using Nat.card_le_card_of_injective e hi
  · have ht := normal_bound hp he σ ⊥
    rw [index_bot] at ht
    have ha := (Nat.le_mul_of_pos_left _ Nat.card_pos).trans ht
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.card_pos (α := M)) (n := Nat.card Y))
    calc
      _ ≤ _ := Nat.mul_le_mul_right _ ha
      _ = Nat.card M * (Nat.card (Z σ) * Nat.card W) ^ Nat.card Y := by
        rw [mul_pow,mul_assoc]
      _ ≤ Nat.card M * Nat.card M ^ Nat.card Y :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _)
      _ = _ := mul_comm _ _

theorem direct_bound (hp : IsPGroup p G) (he : ∀ x : M, x ^ p = 1)
    (ρ : G →* MulAut M) (hz : Nat.card (Z ρ) ≤ Nat.card M)
    (U : Subgroup G) [Nontrivial U] (hu : U ≤ center G) (ht : ∀ u : U, ∀ x, ρ u x = x)
    (f : Y →* G) (hf : ∀ y, f y ∈ U → y = 1)
    (W : Subgroup M) [Nontrivial W] (hw : ∀ x : M, (∀ y, ρ (f y) x = x) ↔ x ∈ W) :
    Nat.card M = Nat.card W ^ Nat.card Y := by
  let j : Y × U →* G := {
    toFun t := f t.1 * t.2.val
    map_one' := by simp
    map_mul' a b := by
      change f (a.1 * b.1) * (a.2.val * b.2.val) = f a.1 * a.2.val * (f b.1 * b.2.val)
      have hc : Commute (f b.1) a.2.val := mem_center_iff.mp (hu a.2.property) _
      rw [map_mul,hc.mul_mul_mul_comm] }
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_one _).mpr
    rintro ⟨y,u⟩ h
    change f y * u.val = 1 at h
    have hy := hf y (by rw [eq_inv_of_mul_eq_one_left h]; exact U.inv_mem u.property)
    rw [hy,map_one,one_mul] at h
    exact Prod.ext hy (Subtype.ext h)
  have hs := sub_bound hp he ρ hz j hj
  have hy : IsPGroup p Y := hp.of_injective f ((injective_iff_map_eq_one _).mpr
    fun y h => hf y (h.symm ▸ U.one_mem))
  apply regular hy he (ρ.comp f) W hw
  have hhom := (KernelCounting.evaluation (hp.to_subgroup U)
    (fun x : W => Subtype.ext (show x.val ^ p = (1 : W).val from he x))).1
  let v : Z (ρ.comp f) × (U →* W) → Z (ρ.comp j) :=
    fun t => ⟨fun a => t.1.val a.1 * (t.2 a.2).val,by
      intro a b
      dsimp only [Prod.fst_mul, Prod.snd_mul]
      rw [t.1.property _ _,map_mul,Subgroup.coe_mul,MonoidHom.comp_apply,
        MonoidHom.comp_apply, show j a = f a.1 * a.2.val from rfl, map_mul ρ,MulAut.mul_apply, ht,map_mul,
        (hw _).mpr (t.2 b.2).property]
      ac_rfl⟩
  have hv : Function.Injective v := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have hm (y : Y) (u : U) : a.val y * (b u).val = c.val y * (d u).val :=
      congrArg (fun z : Z (ρ.comp j) => z.val (y,u)) h
    refine Prod.ext (Subtype.ext (funext fun y => ?_)) (MonoidHom.ext fun u => Subtype.ext ?_)
    · simpa using hm y 1
    · simpa only [Z_one,one_mul] using hm 1 u
  have hle := Nat.card_le_card_of_injective v hv
  rw [Nat.card_prod] at hle
  exact (Nat.mul_le_mul_left _ hhom).trans (hle.trans hs)

end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup CoreDisplacement FixedSpace
open scoped IsMulCommutative
variable {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P] {E : Subgroup P}

lemma nonzero_fixed (hp : IsPGroup p P) (h : Largest p E)
    (hz : ∃ z ∈ center P, z ^ p ≠ 1) (X : Subgroup P) :
    Nontrivial (F E ⊓ centralizer (X : Set P) : Subgroup P) := by
  obtain ⟨z,hz,hp1⟩ := hz
  have : Nontrivial (center P) := by
    refine ⟨⟨⟨z,hz⟩,1,fun h => hp1 ?_⟩⟩
    rw [show z = 1 from congrArg Subtype.val h,one_pow]
  have hd := (hp.to_subgroup (center P)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' p hd
  obtain ⟨hc1,hc2⟩ := orderOf_eq_prime_iff.mp hc
  have hx : (c : P) ^ p = 1 := congrArg Subtype.val hc1
  exact ⟨⟨⟨c,central_mem_core h c.property hx,center_le_centralizer _ c.property⟩,1,
    fun h => hc2 (Subtype.ext (congrArg (fun e : (F E ⊓ centralizer (X : Set P) : Subgroup P) =>
      e.val) h))⟩⟩

lemma dimension (hp : IsPGroup p P) (h : Largest p E) (hz : ∃ z ∈ center P, z ^ p ≠ 1)
    (hn : Nontrivial (K E)) (hs : Nat.card (Derivations.Z E) = Nat.card (F E))
    (X : Subgroup P) (hX : Elementary p X) :
    ∃ r : ℕ, 0 < r ∧ Nat.card (F E ⊓ centralizer (X : Set P) : Subgroup P) = p ^ r ∧
      Nat.card (F E) = p ^ ((V E X).relIndex X * r) := by
  have : IsMulCommutative (F E) := isMulCommutative_iff.mpr fun x y =>
    Subtype.ext (h.1.comm _ (F_le_E E x.property) _ (F_le_E E y.property))
  have : IsMulCommutative X := isMulCommutative_iff.mpr fun x y =>
    Subtype.ext (hX.comm _ x.property _ y.property)
  let ρ := act h.1
  have he : ∀ x : F E, x ^ p = 1 := fun x => Subtype.ext (h.1.power _ (F_le_E E x.property))
  have hcard : Nat.card (Z ρ) ≤ Nat.card (F E) :=
    ((card_quot (F E) (B E) ρ (fun _ _ => rfl)).trans hs).le
  have : (K E).Normal := by unfold K; infer_instance
  let U := K E ⊓ center (P ⧸ B E)
  have : Nontrivial U := by
    by_cases hle : K E ≤ center (P ⧸ B E)
    · unfold U; rw [inf_eq_left.mpr hle]; exact hn
    obtain ⟨z,hz,hnz⟩ := CentralLift.central_element (hp.to_quotient (B E)) hle
    exact ⟨⟨⟨z,hz⟩,1,fun h => hnz (congrArg (fun u : U => u.val) h)⟩⟩
  have ht (u : U) (e : F E) : ρ u e = e := by
    obtain ⟨a,ha,ha'⟩ := u.property.1
    rw [← ha']; apply Subtype.ext
    change a * e.val * a⁻¹ = e.val
    rw [← mem_centralizer_iff.mp ha _ e.property,mul_inv_cancel_right]
  let A := (V E X).subgroupOf X
  obtain ⟨Y,hdis,hsup⟩ := splitting (fun x : X => show x ^ p = 1 from
    Subtype.ext (hX.power _ x.property)) A
  let f := (QuotientGroup.mk' (B E)).comp (X.subtype.comp Y.subtype)
  have hf : ∀ y, f y ∈ U → y = 1 := by
    intro y hy
    obtain ⟨a,ha,ha'⟩ := hy.1
    have hm : a⁻¹ * y.val.val ∈ B E := QuotientGroup.eq.mp ha'
    have hc : y.val.val ∈ centralizer (F E : Set P) := by
      simpa only [mul_inv_cancel_left] using
        (centralizer (F E : Set P)).mul_mem ha (B_centralizes_F h.1 hm)
    exact Subtype.ext (disjoint_def.mp hdis (mem_subgroupOf.mpr ⟨y.val.property,hc⟩) y.property)
  let C := F E ⊓ centralizer (X : Set P)
  let W := C.subgroupOf (F E)
  have hc : Nat.card W = Nat.card C :=
    Nat.card_congr (subgroupOfEquivOfLe (show C ≤ F E from inf_le_left)).toEquiv
  have hne : Nontrivial C := nonzero_fixed hp h hz X
  have : Nontrivial W := by
    exact (subgroupOfEquivOfLe (show C ≤ F E from inf_le_left)).toEquiv.nontrivial
  have hw (e : F E) : (∀ y, ρ (f y) e = e) ↔ e ∈ W := by
    have hy (y : Y) : ρ (f y) e = e ↔ y.val.val * e.val = e.val * y.val.val := by
      rw [← Subtype.val_inj]
      change y.val.val * e.val * y.val.val⁻¹ = e.val ↔ _
      exact mul_inv_eq_iff_eq_mul
    constructor
    · intro he
      refine mem_subgroupOf.mpr ⟨e.property,mem_centralizer_iff.mpr ?_⟩
      intro x hx
      have hm : (⟨x,hx⟩ : X) ∈ A ⊔ Y := hsup.symm ▸ mem_top _
      obtain ⟨a,ha,b,hb,hab⟩ := mem_sup.mp hm
      have hav : a.val ∈ V E X := mem_subgroupOf.mp ha
      have ha' := mem_centralizer_iff.mp hav.2 _ e.property
      have hb' : b.val * e.val = e.val * b.val := (hy ⟨b,hb⟩).mp (he _)
      have hab' : a.val * b.val = x := congrArg Subtype.val hab
      rw [← hab',mul_assoc,hb',← mul_assoc,← ha',mul_assoc]
    · intro hw y
      exact (hy _).mpr (mem_centralizer_iff.mp (mem_subgroupOf.mp hw).2 _ y.val.property)
  have hd := direct_bound (hp.to_quotient (B E)) he ρ hcard U inf_le_right ht f hf W hw
  have hY : Nat.card Y = (V E X).relIndex X := by
    have hu := product_card A (MonoidHom.id X) Y
      (fun x _ y _ => mul_comm x y) ⊥ bot_le (by
        intro x hx; rw [mem_bot]
        exact ⟨fun hy => disjoint_def.mp hdis hx hy,fun h => h.symm ▸ Y.one_mem⟩)
    rw [map_id,hsup,card_top,card_bot,mul_one,mul_comm] at hu
    change Nat.card Y = A.index
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := A)) (hu.symm.trans A.index_mul_card.symm)
  obtain ⟨r,hr⟩ := IsPGroup.iff_card.mp (hp.to_subgroup C)
  refine ⟨r,Nat.pos_of_ne_zero (fun h => ?_),hr,?_⟩
  · rw [h,pow_zero] at hr
    exact Finite.one_lt_card.ne' hr
  · rw [hd,hc,hr,hY,← pow_mul,mul_comm r]

theorem free (hp : IsPGroup p P) (h : Largest p E) (hz : ∃ z ∈ center P, z ^ p ≠ 1)
    (hn : Nontrivial (K E)) (_ : IsCyclic (K E))
    (hs : Nat.card (Derivations.Z E) = Nat.card (F E)) :
    Dimensions p E :=
  fun a => dimension hp h hz hn hs _ (CoreTower.mapped_elem a h.1)

end TowerRestrict
end

/-! ## Equality in restriction and transfer -/

section
namespace TowerRestrict
open Subgroup
variable {G M : Type*} [Group G] [CommGroup M] {ρ : G →* MulAut M} {H : Subgroup G}
    [H.Normal]

/-- Equality in the restriction estimate makes the shift representation regular. -/
structure FullShift (ρ : G →* MulAut M) (H : Subgroup G) [H.Normal] where
  e : T ρ H →* (G ⧸ H → Z ρ)
  bij : Function.Bijective e
  tr : ∀ q x i, e (shift ρ H q x) i = e x (i*q)
  const : ∀ w i, e (diag ρ H w) i = w

/-- A cocycle into M is the product over all coordinates of a cocycle into the
permutation module. -/
theorem FullShift.norm [Fintype (G ⧸ H)] (u : FullShift ρ H) (d : Z ρ) :
    ∃ c : T ρ H, ∀ g, ∏ i, c.val g i = d.val g := by
  classical
  obtain ⟨c,hc⟩ := u.bij.surjective (fun i => if i = 1 then d else 1)
  have hev : ∏ i, shift ρ H i c = diag ρ H d := by
    apply u.bij.injective
    funext j
    rw [map_prod, Finset.prod_apply, u.const]
    simp_rw [u.tr, hc]
    rw [Fintype.prod_eq_single j⁻¹]
    · simp
    · intro i hi
      rw [ite_eq_right (fun h => hi (eq_inv_of_mul_eq_one_right h))]
  refine ⟨c,fun g => ?_⟩
  have h := congrArg (fun t : T ρ H => t.val g 1) hev
  change (T ρ H).subtype (∏ i, shift ρ H i c) g 1 = d.val g at h
  rw [map_prod, Finset.prod_apply, Finset.prod_apply] at h
  change (∏ i, c.val g (1*i)) = _ at h
  simpa using h

/-- A permutation cocycle over an extension whose restriction to the kernel is constant
can be corrected to a constant-valued permutation cocycle with the same restriction. -/
theorem FullShift.descend {P : Type*} [Group P] (u : FullShift ρ H)
    (π : P →* G) (hs : Function.Surjective π) (c : P → G ⧸ H → M)
    (hc : ∀ x y i, c (x*y) i = c x i * ρ (π x) (c y (((π x)⁻¹ : G) * i)))
    (hk : ∀ x, π x = 1 → ∀ i, c x i = c x 1) :
    ∃ δ : P → M, (∀ x y, δ (x*y) = δ x * ρ (π x) (δ y)) ∧
      ∀ e, π e = 1 → δ e = c e 1 := by
  classical
  let b (q : G ⧸ H) (x : P) i := c x (i*q) / c x i
  have hmul (q x y i) : b q (x*y) i = b q x i *
      ρ (π x) (b q y ((((π x)⁻¹ : G) : G ⧸ H) * i)) := by
    dsimp only [b]
    rw [hc,hc,mul_assoc, map_div, mul_div_mul_comm]
  have hb (q x y i) (h : π x = π y) : b q x i = b q y i := by
    have h' : π (x⁻¹*y) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have ho (j) : b q (x⁻¹*y) j = 1 := by
      dsimp only [b]
      rw [hk _ h',hk _ h' j,div_self']
    simpa only [mul_inv_cancel_left, ho, map_one, mul_one] using (hmul q x (x⁻¹*y) i).symm
  choose r hr using hs
  let B : G ⧸ H → T ρ H := fun q => ⟨fun g => b q (r g), by
    intro g h i
    dsimp only
    rw [hb q (r (g*h)) (r g * r h) i (by rw [map_mul,hr,hr,hr]),hmul,hr]⟩
  have hB (q z) : B (q*z) = B q * shift ρ H q (B z) := by
    apply Subtype.ext
    funext g i
    change c (r g) (i*(q*z)) / c (r g) i =
      c (r g) (i*q) / c (r g) i * (c (r g) (i*q*z) / c (r g) (i*q))
    rw [mul_assoc, mul_comm, div_mul_div_cancel]
  obtain ⟨t,ht⟩ := u.bij.surjective (fun i => u.e (B i) 1)
  have ht' (q) : shift ρ H q t = t * B q := by
    apply u.bij.injective
    funext i
    rw [u.tr, ht, map_mul, Pi.mul_apply]
    dsimp only
    rw [hB, map_mul, Pi.mul_apply, u.tr, one_mul,ht]
  have he (x i) : c x i / t.val (π x) i = c x 1 / t.val (π x) 1 := by
    have h := congrArg (fun w : T ρ H => w.val (π x) 1) (ht' i)
    change t.val (π x) (1*i) = t.val (π x) 1 * b i (r (π x)) 1 at h
    rw [one_mul, hb i _ x _ (hr _)] at h
    dsimp only [b] at h
    rw [one_mul] at h
    rw [h, mul_comm, div_mul_eq_div_div, div_div_cancel]
  refine ⟨fun x => c x 1 / t.val (π x) 1, ?_, ?_⟩
  · intro x y
    dsimp only
    rw [hc,map_mul,t.property (π x) (π y) 1,mul_div_mul_comm,← map_div,he y]
  · intro x hx
    dsimp only
    have h := t.property 1 1 1
    simp only [one_mul,inv_one,QuotientGroup.mk_one,map_one,MulAut.one_apply] at h
    rw [hx,mul_eq_left.mp h.symm,div_one]
end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup
variable {G M : Type*} [Group G] [CommGroup M] {p : ℕ} [Fact p.Prime]

/-- The nontrivial action kernel contains an element of order p in the center. -/
theorem centralPrime [Finite G] (hG : IsPGroup p G) (ρ : G →* MulAut M)
    (hk : Nontrivial ρ.ker) :
    ∃ a : G, a ∈ center G ∧ a ∈ ρ.ker ∧ orderOf a = p := by
  let : MulAction G ρ.ker := {
    smul x y := MulAut.conjNormal x y
    one_smul y := by change MulAut.conjNormal (1 : G) y = _; rw [map_one]; rfl
    mul_smul x y z := by change MulAut.conjNormal (x * y) z = _; rw [map_mul]; rfl }
  obtain ⟨b,hb,hb'⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point ρ.ker
    ((hG.to_subgroup _).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne') (a := 1)
    (MulAction.mem_fixedPoints.mpr fun x => map_one (MulAut.conjNormal x))
  have hbz : b.val ∈ center G := by
    apply mem_center_iff.mpr
    intro g
    have h : g * b.val * g⁻¹ = b.val := congrArg Subtype.val (MulAction.mem_fixedPoints.mp hb g)
    exact mul_inv_eq_iff_eq_mul.mp h
  let A := ρ.ker ⊓ center G
  have : Nontrivial A := ⟨⟨1,⟨b.val,b.property,hbz⟩,fun h => hb' (Subtype.ext
    (congrArg (fun x : A => x.val) h))⟩⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p
    ((hG.to_subgroup A).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  exact ⟨a, a.property.2, a.property.1, (Subgroup.orderOf_coe a).trans ha⟩

omit [Fact p.Prime] in
/-- Every value can be prescribed on a generator of the central subgroup. -/
theorem cardTrivial [Finite G] [Finite M] (ρ : G →* MulAut M) (a : G)
    (hak : a ∈ ρ.ker) (hao : orderOf a = p) (he : ∀ m : M, m ^ p = 1) :
    Nat.card M ≤ Nat.card (Z (ρ.comp (zpowers a).subtype)) := by
  choose z hz using (fun x : zpowers a => mem_zpowers_iff.mp x.property)
  have heq (m : M) (x : zpowers a) (n : ℤ) (hn : a^n = x.val) : m ^ (z x) = m ^ n := by
    have hd : (p : ℤ) ∣ z x - n := by
      rw [← hao, orderOf_dvd_iff_zpow_eq_one, zpow_sub, hz, hn, mul_inv_cancel]
    obtain ⟨k,hk⟩ := hd
    apply mul_inv_eq_one.mp
    rw [← zpow_sub, hk, zpow_mul, zpow_natCast, he, one_zpow]
  let f : M → Z (ρ.comp (zpowers a).subtype) := fun m => ⟨fun x => m ^ z x, by
    intro x y
    have h : ρ x.val = 1 := MonoidHom.mem_ker.mp ((zpowers_le.mpr hak) x.property)
    change m ^ z (x*y) = m ^ z x * ρ x.val (m ^ z y)
    rw [h, MulAut.one_apply, ← zpow_add]
    exact heq m _ _ (by rw [zpow_add,hz,hz]; rfl)⟩
  refine Nat.card_le_card_of_injective f ?_
  let t : zpowers a := ⟨a,mem_zpowers a⟩
  have hf (m : M) : (f m).val t = m := (heq m t 1 (zpow_one _)).trans (zpow_one _)
  intro x y h
  rw [← hf x, h, hf]

end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup
variable {G M : Type*} [Group G] [CommGroup M] {p : ℕ} [Fact p.Prime]

/-- A noncyclic p-group has exponent dividing its order divided by p. -/
theorem noncyclic_power [Finite G] (hp : IsPGroup p G) (hn : ¬ IsCyclic G)
    (U : Subgroup G) (hu : Nat.card U = p) (g : G) : g ^ U.index = 1 := by
  obtain ⟨n, h⟩ := hp.index (zpowers g)
  cases n with
  | zero =>
    rw [pow_zero, index_eq_one] at h
    exact (hn (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,h⟩)).elim
  | succ n =>
    have hi := (zpowers g).index_mul_card.trans U.card_mul_index.symm
    rw [h, pow_succ', mul_assoc, Nat.card_zpowers, hu] at hi
    have he := Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos hi
    rw [← he, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]

/-- Compute the trace of a permutation cocycle by summing along the orbits of g. -/
theorem permTrace [Finite G] (U : Subgroup G) [U.Normal] [Fintype (G ⧸ U)]
    (hc : U ≤ center G) (d : G → G ⧸ U → M)
    (hd : ∀ a b i, d (a*b) i = d a i * d b (((a⁻¹ : G) : G ⧸ U)*i))
    (g : G) : (∏ i, d g i) = d (g ^ U.index) 1 := by
  classical
  let x : G ⧸ U := g
  let S := zpowers x
  let := Fintype.ofFinite S
  let := Fintype.ofFinite ((G ⧸ U) ⧸ S)
  have ho (i) : d 1 i = 1 := by
    have h := hd 1 1 i
    simp only [one_mul, inv_one, QuotientGroup.mk_one] at h
    exact mul_eq_left.mp h.symm
  have hprod (n : ℕ) (i) :
      (∏ k ∈ Finset.range n, d g ((x^k)⁻¹*i)) = d (g^n) i := by
    induction n with
    | zero => simp [ho]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, pow_succ, hd, QuotientGroup.mk_inv, QuotientGroup.mk_pow]
  have hx : ((g ^ orderOf x : G) : G ⧸ U) = 1 := by
    rw [QuotientGroup.mk_pow]; exact pow_orderOf_eq_one x
  have hxc := hc ((QuotientGroup.eq_one_iff _).mp hx)
  have hconst (i : G ⧸ U) : d (g ^ orderOf x) i = d (g ^ orderOf x) 1 := by
    refine QuotientGroup.induction_on i fun b => ?_
    have h := hd b (g ^ orderOf x) (b : G ⧸ U)
    rw [mem_center_iff.mp hxc b, hd, QuotientGroup.mk_inv, hx, inv_one, one_mul,
      QuotientGroup.mk_inv, inv_mul_cancel, mul_comm] at h
    exact mul_left_cancel h
  have horbit (i) : (∏ t : S, d g (t.val⁻¹*i)) = d (g ^ orderOf x) 1 := by
    rw [← (finEquivZPowers (isOfFinOrder_of_finite x)).prod_comp, ← hconst i, ← hprod,
      Finset.prod_range]
    rfl
  have hpow (n : ℕ) : d (g ^ orderOf x) 1 ^ n = d ((g ^ orderOf x)^n) 1 := by
    induction n with
    | zero => simp [ho]
    | succ n ih =>
      rw [pow_succ', pow_succ', hd, QuotientGroup.mk_inv, hx, inv_one, one_mul, ih]
  let e : ((G ⧸ U) ⧸ S) × S → (G ⧸ U) := fun z => z.2.val⁻¹ * z.1.out⁻¹
  have he : Function.Bijective e := by
    rw [Nat.bijective_iff_surjective_and_card, Nat.card_prod, ← index_eq_card, index_mul_card]
    refine ⟨?_, rfl⟩
    intro i
    let q := (i⁻¹ : G ⧸ U) |> (QuotientGroup.mk (s := S))
    have hm : q.out⁻¹ * i⁻¹ ∈ S := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    refine ⟨(q, ⟨_, hm⟩), ?_⟩
    change (q.out⁻¹ * i⁻¹)⁻¹ * q.out⁻¹ = i
    group
  have hcard : orderOf x * Fintype.card ((G ⧸ U) ⧸ S) = U.index := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_zpowers, ← index_eq_card, card_mul_index,
      index_eq_card]
  rw [← (Equiv.ofBijective e he).prod_comp (d g), Fintype.prod_prod_type]
  change (∏ q : (G ⧸ U) ⧸ S, ∏ t : S, d g (t.val⁻¹*q.out⁻¹)) = _
  simp_rw [horbit]
  rw [Finset.prod_const, Finset.card_univ, hpow, ← pow_mul, hcard]

end TowerRestrict
end

/-! ## Lifting crossed maps -/

section
namespace TowerRestrict
open Subgroup
open scoped IsMulCommutative
variable {G M : Type*} [Group G] [CommGroup M] {p : ℕ} [Fact p.Prime]

theorem fullShift_of_equality [Finite G] [Finite M] (hp : IsPGroup p G) (ρ : G →* MulAut M)
    (a : G) (hak : a ∈ ρ.ker) (hao : orderOf a = p) [(zpowers a).Normal]
    (he : ∀ m : M, m ^ p = 1) (hz : Nat.card (Z ρ) = Nat.card M) :
    Nonempty (FullShift ρ (zpowers a)) := by
  let U := zpowers a
  obtain ⟨e,hi,hs,hd⟩ := embedT hp he ρ U
  have hle : Nat.card M ^ U.index ≤ Nat.card (T ρ U) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := M))
    rw [mul_comm]
    exact le_trans (Nat.mul_le_mul_right _ (cardTrivial ρ a hak hao he)) (shapiro ρ U)
  have hb : Function.Bijective e := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨hi, le_antisymm
      (Nat.card_le_card_of_injective _ hi) ?_⟩
    rw [Nat.card_fun, hz, ← index_eq_card]
    exact hle
  exact ⟨⟨e,hb,hs,hd⟩⟩

variable {P : Type*} [Group P] [Finite P] {E : Subgroup P} [E.Normal] [IsMulCommutative E]
    {ρ : P ⧸ E →* MulAut E}

theorem range_of_shift (hp : IsPGroup p P) (hn : ¬ IsCyclic (P ⧸ E))
    (hρ : ∀ x : P, ∀ e : E, (ρ x e).val = x * e.val * x⁻¹)
    (U : Subgroup (P ⧸ E)) [U.Normal] (hc : U ≤ center (P ⧸ E))
    (hu : Nat.card U = p) (u : FullShift ρ U) (d : P ⧸ E → P)
    (hd : CentralLift.Crossed E (fun x => d x)) (g) : d g ∈ ⁅E, (⊤ : Subgroup P)⁆ := by
  let A := (⁅E, (⊤ : Subgroup P)⁆).subgroupOf E
  let f := QuotientGroup.mk' A
  have hf (x : P ⧸ E) (e : E) : f (ρ x e) = f e := by
    refine QuotientGroup.induction_on x fun y => ?_
    apply QuotientGroup.eq_iff_div_mem.mpr
    apply mem_subgroupOf.mpr
    rw [div_eq_mul_inv, Subgroup.coe_mul, Subgroup.coe_inv, hρ, ← commutatorElement_def,
      commutator_comm]
    exact commutator_mem_commutator (mem_top _) e.property
  let z : Z ρ := ⟨fun q => ⟨d q,QuotientGroup.induction_on q hd.mem⟩,by
    intro i j
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective i
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective j
    apply Subtype.ext
    dsimp only
    rw [Subgroup.coe_mul, hρ, ← QuotientGroup.mk_mul]
    exact hd.mul x y⟩
  let := Fintype.ofFinite ((P ⧸ E) ⧸ U)
  obtain ⟨c,hc'⟩ := u.norm z
  have ht := permTrace U hc (fun x i => f (c.val x i)) (by
    intro x y i
    rw [c.property x y i, map_mul, hf]) g
  have h1 : c.val 1 1 = 1 := by
    have h := c.property 1 1 1
    simp only [one_mul,inv_one,QuotientGroup.mk_one,map_one,MulAut.one_apply] at h
    exact mul_eq_left.mp h.symm
  rw [← map_prod, hc', noncyclic_power (hp.to_quotient E) hn U hu, h1, map_one] at ht
  exact mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp ht)

end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup
open scoped IsMulCommutative
variable {P : Type*} [Group P] {E : Subgroup P} [E.Normal] [IsMulCommutative E]
    {ρ : P ⧸ E →* MulAut E}

/-- Induce an extension of the prescribed map on the inverse image of U, then descend
along the action of the shift group to obtain a crossed map on P. -/
theorem lift_of_shift
    (hρ : ∀ x : P, ∀ e : E, (ρ x e).val = x * e.val * x⁻¹)
    (U : Subgroup (P ⧸ E)) [U.Normal] (u : FullShift ρ U)
    (s : E →* P) (hz : ∀ e, s e ∈ E ⊓ center P)
    (heq : ∀ (x : P) (e : E), s (MulAut.conjNormal x e) = x * s e * x⁻¹)
    (D : P → E)
    (hd : ∀ x y : P, (x : P ⧸ E) ∈ U → (y : P ⧸ E) ∈ U → D (x*y) = D x * D y)
    (hc : ∀ x : P, (x : P ⧸ E) ∈ U → (D x).val ∈ center P)
    (hs : ∀ e : E, (D e).val = s e) :
    ∃ δ : P → P, CentralLift.Crossed E δ ∧ ∀ e : E, δ e = s e := by
  let π := QuotientGroup.mk' E
  let f := (QuotientGroup.mk' U).comp π
  have hsur : Function.Surjective f :=
    (QuotientGroup.mk'_surjective U).comp (QuotientGroup.mk'_surjective E)
  choose r hr using hsur
  let t (x : P) (i : (P ⧸ E) ⧸ U) := (r i)⁻¹ * x * r ((f x)⁻¹ * i)
  have ht (x i) : (t x i : P ⧸ E) ∈ U := by
    apply (QuotientGroup.eq_one_iff _).mp
    change f (t x i) = 1
    dsimp only [t]
    rw [map_mul,map_mul,map_inv,hr,hr, mul_assoc,mul_inv_cancel_left,inv_mul_cancel]
  have he (e : E) (i) : (D (t e i)).val = s e := by
    have hf : f e = 1 := by
      change (QuotientGroup.mk' U) (π e) = 1
      have hπ : π e = 1 := (QuotientGroup.eq_one_iff _).mpr e.property
      rw [hπ,map_one]
    have h : t e i = (MulAut.conjNormal (r i)⁻¹ e).val := by
      dsimp only [t]
      rw [hf,inv_one,one_mul,MulAut.conjNormal_apply,inv_inv]
    rw [h,hs,heq,mem_center_iff.mp (hz e).2,mul_inv_cancel_right]
  have hh : ∀ x y i, D (t (x*y) i) =
      D (t x i) * ρ (π x) (D (t y ((((π x)⁻¹ : P ⧸ E) : (P ⧸ E) ⧸ U)*i))) := by
    intro x y i
    rw [QuotientGroup.mk_inv]
    change D (t (x*y) i) = D (t x i) * ρ (π x) (D (t y ((f x)⁻¹*i)))
    have h : t (x*y) i = t x i * t y ((f x)⁻¹*i) := by
      dsimp only [t]
      rw [map_mul,mul_inv_rev,mul_assoc (f y)⁻¹]
      group
    have hρ' (j) : ρ (π x) (D (t y j)) = D (t y j) := by
      apply Subtype.ext
      change (ρ x (D (t y j))).val = _
      rw [hρ, mem_center_iff.mp (hc _ (ht y j)) x,mul_inv_cancel_right]
    rw [h,hd _ _ (ht x i) (ht y _),hρ']
  obtain ⟨δ,hδ,hδ'⟩ := u.descend π (QuotientGroup.mk'_surjective E) (fun x i => D (t x i))
    hh (by
      intro x hx i
      let e : E := ⟨x, (QuotientGroup.eq_one_iff _).mp hx⟩
      exact Subtype.ext ((he e i).trans (he e 1).symm))
  refine ⟨fun x => (δ x).val, ⟨fun x => (δ x).property,?_⟩, ?_⟩
  · intro x y
    rw [hδ,Subgroup.coe_mul]
    exact congrArg ((δ x).val * ·) (hρ x (δ y))
  · intro e
    dsimp only
    rw [hδ' _ ((QuotientGroup.eq_one_iff _).mpr e.property)]
    exact he e 1

end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup
open scoped IsMulCommutative
variable {P : Type*} [Group P] {E : Subgroup P} [E.Normal] [IsMulCommutative E]
    {ρ : P ⧸ E →* MulAut E} {p : ℕ}

/-- Killing a lift of the generator of U is consistent with the prescribed values on E.
Indeed, the p-th power of the lift is central. -/
theorem lift_generator
    (hρ : ∀ x : P, ∀ e : E, (ρ x e).val = x * e.val * x⁻¹)
    (hp : ∀ e ∈ E, e ^ p = (1 : P))
    (a : P) (ha : (a : P ⧸ E) ∈ center (P ⧸ E)) (hak : (a : P ⧸ E) ∈ ρ.ker)
    (hao : orderOf (a : P ⧸ E) = p) [(zpowers (a : P ⧸ E)).Normal]
    (u : FullShift ρ (zpowers (a : P ⧸ E)))
    (s : E →* P) (hz : ∀ e, s e ∈ E ⊓ center P)
    (hk : ∀ w : E, w.val ∈ center P → s w = 1)
    (heq : ∀ (x : P) (e : E), s (MulAut.conjNormal x e) = x * s e * x⁻¹) :
    ∃ δ : P → P, CentralLift.Crossed E δ ∧ ∀ e : E, δ e = s e := by
  classical
  have hca (x : P) (hx : x ∈ E) : Commute a x := by
    have h := hρ a ⟨x,hx⟩
    rw [MonoidHom.mem_ker.mp hak,MulAut.one_apply] at h
    exact mul_inv_eq_iff_eq_mul.mp h.symm
  have hpow : a ^ p ∈ center P := by
    apply mem_center_iff.mpr
    intro x
    have hm : a⁻¹ * (x * a * x⁻¹) ∈ E := by
      apply QuotientGroup.eq.mp
      rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,
        mem_center_iff.mp ha, mul_inv_cancel_right]
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← conj_pow]
    have h := (hca _ hm).mul_pow p
    rwa [mul_inv_cancel_left, hp _ hm, mul_one] at h
  have ham (k : ℤ) (hm : a ^ k ∈ E) : a ^ k ∈ center P := by
    have hd : (p : ℤ) ∣ k := by
      rw [← hao, orderOf_dvd_iff_zpow_eq_one, ← QuotientGroup.mk_zpow,
        QuotientGroup.eq_one_iff]
      exact hm
    obtain ⟨l,rfl⟩ := hd
    rw [zpow_mul,zpow_natCast]
    exact (center P).zpow_mem hpow _
  let U := zpowers (a : P ⧸ E)
  have decomp (x : P) (hx : (x : P ⧸ E) ∈ U) : ∃ (e : E) (n : ℤ), a ^ n * e.val = x := by
    obtain ⟨n,hn⟩ := mem_zpowers_iff.mp hx
    rw [← QuotientGroup.mk_zpow] at hn
    exact ⟨⟨_,QuotientGroup.eq.mp hn⟩, n, mul_inv_cancel_left _ _⟩
  let D : P → E := fun x => if h : (x : P ⧸ E) ∈ U then
    ⟨s (decomp x h).choose, (hz _).1⟩ else 1
  have hD (x : P) (e : E) (n : ℤ) (hn : a ^ n * e.val = x) : (D x).val = s e := by
    have hm : (x : P ⧸ E) ∈ U := by
      rw [← hn,QuotientGroup.mk_mul,(QuotientGroup.eq_one_iff _).mpr e.property,mul_one,
        QuotientGroup.mk_zpow]
      exact mem_zpowers_iff.mpr ⟨n,rfl⟩
    dsimp only [D]
    rw [dite_eq_left hm]
    let w := (decomp x hm).choose
    obtain ⟨k,hk'⟩ := (decomp x hm).choose_spec
    have hwe : a ^ (n-k) = (w * e⁻¹).val := by
      rw [show n-k = -k+n by omega,zpow_add,zpow_neg, Subgroup.coe_mul,Subgroup.coe_inv]
      have hx : a ^ k * w.val = a ^ n * e.val := hk'.trans hn.symm
      rw [← mul_inv_cancel_right (a ^ n) e.val, ← hx]
      group
    have h : (w * e⁻¹).val ∈ center P := by
      rw [← hwe]
      exact ham _ (hwe.symm ▸ (w * e⁻¹).property)
    have hh := hk (w * e⁻¹) h
    rw [map_mul,map_inv,mul_inv_eq_one] at hh
    exact hh
  apply lift_of_shift hρ U u s hz heq D
  · intro x y hx hy
    obtain ⟨e,n,rfl⟩ := decomp x hx
    obtain ⟨w,k,rfl⟩ := decomp y hy
    apply Subtype.ext
    rw [Subgroup.coe_mul,hD _ e n rfl,hD _ w k rfl,← map_mul]
    apply hD _ _ (n+k)
    rw [zpow_add,Subgroup.coe_mul, mul_assoc, ← mul_assoc (a ^ k),
      ((hca _ e.property).zpow_left k).eq]
    group
  · intro x hx
    obtain ⟨e,n,hn⟩ := decomp x hx
    rw [hD x e n hn]
    exact (hz e).2
  · exact fun e => hD _ e 0 (by simp)
end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup CoreDisplacement
open scoped IsMulCommutative
variable {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]

/-- The transfer and lifting assertions for a characteristic elementary abelian subgroup.
Only nontriviality of the action kernel is needed in this step. -/
theorem transfer_of_restriction (hp : IsPGroup p P) {E : Subgroup P}
    (h : Elementary p E) [E.Characteristic] (hk : Nontrivial (K E))
    (hc : Nat.card (Derivations.Z E) = Nat.card (F E)) (hn : ¬ IsCyclic (P ⧸ E)) :
    CentralLift.Transfer E := by
  have : IsMulCommutative E := isMulCommutative_iff.mpr fun x y =>
    Subtype.ext (h.comm _ x.property _ y.property)
  let ρ : P ⧸ E →* MulAut E := QuotientGroup.lift E MulAut.conjNormal (by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro e
    apply Subtype.ext
    rw [MulAut.conjNormal_apply,(h.comm _ hx _ e.property).eq,mul_inv_cancel_right]
    rfl)
  have hρ (x : P) (e : E) : (ρ x e).val = x * e.val * x⁻¹ := rfl
  have hker : Nontrivial ρ.ker := by
    have hf : F E = E := E.normalCore_eq_self
    obtain ⟨x,hx⟩ := exists_ne (1 : K E)
    obtain ⟨y,hy,hy'⟩ := x.property
    rw [hf] at hy
    have hm : (y : P ⧸ E) ∈ ρ.ker := by
      apply MonoidHom.mem_ker.mpr
      apply MulEquiv.ext
      intro e
      apply Subtype.ext
      change y * e.val * y⁻¹ = e.val
      rw [← mem_centralizer_iff.mp hy _ e.property,mul_inv_cancel_right]
    refine ⟨⟨⟨_,hm⟩,1,fun h => hx (Subtype.ext (hy'.symm.trans ?_))⟩⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    apply F_le_B
    rw [hf]
    exact (QuotientGroup.eq_one_iff _).mp (congrArg (fun a : ρ.ker => a.val) h)
  obtain ⟨x,hx,hk',ho⟩ := centralPrime (hp.to_quotient E) ρ hker
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  have hz : zpowers (a : P ⧸ E) ≤ center (P ⧸ E) := zpowers_le.mpr hx
  have : (zpowers (a : P ⧸ E)).Normal := normal_of_le_center hz
  obtain ⟨u⟩ := fullShift_of_equality (hp.to_quotient E) ρ _ hk' ho
    (fun e => Subtype.ext (h.power _ e.property)) (card_Z ρ hρ hc)
  exact ⟨range_of_shift hp hn hρ _ hz ((Nat.card_zpowers _).trans ho) u,
    lift_generator hρ h.power a hx hk' ho u⟩

end TowerRestrict
end

section
/-!
## Propagation of elementary abelian centers

For a central automorphism `a`, let `F` be its displacement image. If all
automorphisms form a finite p-group and `F` is elementary abelian, then
`a` fixes `F` pointwise. Indeed every nontrivial cyclic subgroup of `F`
arises as the displacement image of a shear fixing `F`. Commuting with
all these shears gives the assertion.
-/

namespace PropagateCenter

open Subgroup

variable {G : Type*} [Group G] {a : MulAut G}

/-- Displacement of a central automorphism, as an endomorphism. -/
def displacement (ha : a ∈ center (MulAut G)) : G →* G where
  toFun x := a x * x⁻¹
  map_one' := by simp
  map_mul' := by
    intro x y
    have h := mem_center_iff.mp (CentralLift.displacement_mem_center ha y) x⁻¹
    rw [map_mul, mul_inv_rev, mul_assoc (a x), ← mul_assoc (a y), mul_assoc (a x), h]

lemma displacement_commutes (ha : a ∈ center (MulAut G)) (b : MulAut G) (x : G) :
    b (displacement ha x) = displacement ha (b x) := by
  have h : b (a x) = a (b x) :=
    congrArg (fun c : MulAut G => c x) (mem_center_iff.mp ha b)
  change b (a x * x⁻¹) = a (b x) * (b x)⁻¹
  rw [map_mul, map_inv, h]

lemma displacement_central (ha : a ∈ center (MulAut G)) :
    (displacement ha).range ≤ center G := by
  rintro _ ⟨x,rfl⟩
  exact CentralLift.displacement_mem_center ha x

lemma fixes_shear (ha : a ∈ center (MulAut G)) (b : MulAut G)
    (hb : ∀ x ∈ (displacement ha).range, b x = x) (x : G) :
    a (b x * x⁻¹) = b x * x⁻¹ := by
  have h := (displacement_commutes ha b x).symm.trans
    (hb _ (MonoidHom.mem_range.mpr ⟨x,rfl⟩))
  apply mul_inv_eq_one.mp
  change displacement ha (b x * x⁻¹) = 1
  rw [map_mul, map_inv, h, mul_inv_cancel]

variable {p : ℕ} [Fact p.Prime] [Finite G]

/-- A nontrivial displacement subgroup has proper image under displacement. -/
lemma proper (hp : IsPGroup p (MulAut G)) (ha : a ∈ center (MulAut G))
    (hf : IsPGroup p (displacement ha).range) [Nontrivial (displacement ha).range] :
    ((displacement ha).rangeRestrict.comp (displacement ha).range.subtype).range ≠ ⊤ := by
  let f := displacement ha
  let act : MulAction (MulAut G) f.range := {
    smul b x := ⟨b x, by
      obtain ⟨y,hy⟩ := MonoidHom.mem_range.mp x.property
      exact MonoidHom.mem_range.mpr ⟨b y, (displacement_commutes ha b y).symm.trans (congrArg b hy)⟩⟩
    one_smul _ := Subtype.ext rfl
    mul_smul _ _ _ := Subtype.ext rfl }
  have hd := hf.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨z, hz, hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point f.range hd
    (a := 1) (MulAction.mem_fixedPoints.mpr (fun b => Subtype.ext (map_one b)))
  have hx : a z.val = z.val := congrArg Subtype.val (MulAction.mem_fixedPoints.mp hz a)
  intro h
  have hi := Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp h)
  apply hne
  apply hi
  rw [map_one]
  apply Subtype.ext
  change (1 : G) = a z.val * z.val⁻¹
  rw [hx, mul_inv_cancel]

/-- Every nonzero element of an elementary displacement image is the
displacement of a shear fixing the entire image. -/
lemma shear (hp : IsPGroup p (MulAut G)) (ha : a ∈ center (MulAut G))
    (hex : ∀ x ∈ (displacement ha).range, x ^ p = 1)
    {y : G} (hy : y ∈ (displacement ha).range) (hy1 : y ≠ 1) :
    ∃ b : MulAut G, (∀ x ∈ (displacement ha).range, b x = x) ∧ ∃ x, b x * x⁻¹ = y := by
  let f := displacement ha
  have : Nontrivial f.range := ⟨⟨⟨y,hy⟩,1,fun h => hy1 (congrArg Subtype.val h)⟩⟩
  have hf : IsPGroup p f.range := fun x =>
    ⟨1, by rw [pow_one]; exact Subtype.ext (hex _ x.property)⟩
  let C := zpowers y
  have hC : Nat.card C = p := (Nat.card_zpowers y).trans (orderOf_eq_prime (hex _ hy) hy1)
  have hle : C ≤ f.range := zpowers_le.mpr hy
  obtain ⟨c,hc,hc1⟩ := CharacterGeneration.exists_character hf hC (proper hp ha hf)
  have hs : Function.Surjective c := by
    obtain ⟨z,hz⟩ : ∃ z, c z ≠ 1 := by
      by_contra! h
      exact hc1 (MonoidHom.ext h)
    have hzp : c z ^ p = 1 := Subtype.ext (hex _ (hle (c z).property))
    have hgen : zpowers (c z) = ⊤ := by
      rw [← card_eq_iff_eq_top, Nat.card_zpowers, orderOf_eq_prime hzp hz, hC]
    apply MonoidHom.range_eq_top.mp
    exact top_unique (hgen ▸ zpowers_le.mpr (MonoidHom.mem_range.mpr ⟨z,rfl⟩))
  let e := c.comp f.rangeRestrict
  have he : ∀ x ∈ f.range, e x = 1 := fun x hx =>
    hc _ (MonoidHom.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩)
  obtain ⟨b,hb⟩ := Shears.realize (hle.trans (displacement_central ha)) e
    (fun x hx => he x (hle hx))
  obtain ⟨x,hx⟩ := (hs.comp f.rangeRestrict_surjective) ⟨y,mem_zpowers y⟩
  refine ⟨b.val, fun x hm => mul_inv_eq_one.mp ?_, x, (hb x).trans (congrArg Subtype.val hx)⟩
  rw [hb, he x hm]
  rfl

theorem propagate (hp : IsPGroup p (MulAut G)) (hz : ∀ x ∈ center G, x ^ p = 1) :
    ∀ a ∈ center (MulAut G), a ^ p = 1 := by
  intro a ha
  have hex : ∀ x ∈ (displacement ha).range, x ^ p = 1 :=
    fun x hx => hz x (displacement_central ha hx)
  have hfix : ∀ y ∈ (displacement ha).range, a y = y := by
    intro y hy
    by_cases h : y = 1
    · rw [h, map_one]
    obtain ⟨b,hb,x,rfl⟩ := shear hp ha hex hy h
    exact fixes_shear ha b hb x
  apply MulEquiv.ext
  intro x
  have hx : a x * x⁻¹ ∈ (displacement ha).range := MonoidHom.mem_range.mpr ⟨x,rfl⟩
  rw [CentralLift.iterate_eq a x (hfix _ hx), hex _ hx, one_mul, MulAut.one_apply]

end PropagateCenter
end

section
/-!
## Periods for the concrete full automorphism tower
-/
namespace Periods

open Subgroup Tower.Iteration

/-- The unrestricted target. A return need not be a first return. -/
def NoNontrivialFinitePeriods : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ), 0 < n →
    Nonempty ((tower G n).obj ≃* G) →
    Nonempty (MulAut G ≃* G)

abbrev term (G : Type) [Group G] [Finite G] (i : ℕ) := (tower G i).obj

variable {G : Type} [Group G] [Finite G] {n p : ℕ}

def arrow (G : Type) [Group G] [Finite G] (i : ℕ) :
    MulAut (term G i) ≃* term G (i+1) := MulEquiv.refl _

variable (r : term G n ≃* G)

/-- Transport a return isomorphism through any number of further steps. -/
def shift : ∀ i, term G (n+i) ≃* term G i
  | 0 => r
  | i+1 => MulAut.congr (shift i)

include r

lemma representative (hn : 0 < n) (i : ℕ) :
    ∃ k < n, Nonempty (term G i ≃* term G k) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i < n
    · exact ⟨i,h,⟨MulEquiv.refl _⟩⟩
    obtain ⟨k,hk,⟨e⟩⟩ := ih (i-n) (by omega)
    have f := shift r (i-n)
    rw [Nat.add_sub_of_le (le_of_not_gt h)] at f
    exact ⟨k,hk,⟨f.trans e⟩⟩

theorem bounded (hn : 0 < n) : ∃ B, ∀ i, Nat.card (term G i) ≤ B := by
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun k : Fin n => Nat.card (term G k.val))
  refine ⟨B,fun i => ?_⟩
  obtain ⟨k,hk,⟨e⟩⟩ := representative r hn i
  rw [Nat.card_congr e.toEquiv]
  exact hB ⟨⟨k,hk⟩,rfl⟩

lemma all_p (hn : 0 < n) (hp : ∀ i < n, IsPGroup p (term G i)) :
    ∀ i, IsPGroup p (term G i) := by
  intro i
  obtain ⟨k,hk,⟨e⟩⟩ := representative r hn i
  exact (hp k hk).of_equiv e.symm

lemma late_return (hn : 0 < n) (i : ℕ) : ∃ k ≥ i, Nonempty (term G k ≃* G) := by
  induction i with
  | zero => exact ⟨0,le_rfl,⟨MulEquiv.refl _⟩⟩
  | succ i ih =>
    obtain ⟨k,hk,⟨e⟩⟩ := ih
    exact ⟨n+k,by omega,⟨(shift r k).trans e⟩⟩

theorem fixed_of_fixed_term (hn : 0 < n) {i : ℕ}
    (h : Nonempty (MulAut (term G i) ≃* term G i)) : Nonempty (MulAut G ≃* G) := by
  obtain ⟨k,hk,⟨e⟩⟩ := late_return r hn i
  have h' : Nonempty (MulAut (term G k) ≃* term G k) := by
    clear e
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ _ _ ih => exact ⟨MulAut.congr (Classical.choice ih)⟩
  exact ⟨((MulAut.congr e.symm).trans (Classical.choice h')).trans e⟩

omit r in
lemma center_transfer {X Y : Type*} [Group X] [Group Y] (f : X ≃* Y)
    {z : X} (h : z ∈ center X) : f z ∈ center Y := by
  apply mem_center_iff.mpr
  intro y
  obtain ⟨x,rfl⟩ := f.surjective y
  rw [← map_mul, ← map_mul, mem_center_iff.mp h x]

omit r in
lemma injective_conj {X : Type*} [Group X] (h : center X = ⊥) :
    Function.Injective (MulAut.conj : X →* MulAut X) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  suffices x ∈ center X by simpa [h] using this
  apply mem_center_iff.mpr
  intro y
  have hy := congrArg (fun a : MulAut X => a y) hx
  simp only [MulAut.conj_apply, MulAut.one_apply] at hy
  exact (mul_inv_eq_iff_eq_mul.mp hy).symm

omit r in
lemma centerless_next {X : Type*} [Group X] (h : center X = ⊥) :
    center (MulAut X) = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  apply mem_bot.mpr
  apply MulEquiv.ext
  intro x
  have hx := CentralLift.displacement_mem_center ha x
  rw [h,mem_bot] at hx
  exact mul_inv_eq_one.mp hx

/-- For a centerless initial group, the first conjugation map itself is
an isomorphism. -/
theorem centerless (hn : 0 < n) (hz : center G = ⊥) :
    Function.Bijective (MulAut.conj : G →* MulAut G) := by
  have hc : ∀ i, center (term G i) = ⊥ := by
    intro i
    induction i with
    | zero => exact hz
    | succ i ih => exact centerless_next ih
  have hmono : Monotone (fun i => Nat.card (term G i)) :=
    monotone_nat_of_le_succ fun i =>
      Nat.card_le_card_of_injective _ (injective_conj (hc i))
  have h1 : Nat.card (MulAut G) ≤ Nat.card G :=
    (hmono (show 1 ≤ n from hn)).trans (Nat.card_congr r.toEquiv).le
  have hi := injective_conj hz
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨hi,le_antisymm (Nat.card_le_card_of_injective _ hi) h1⟩

theorem fixed_of_centerless_term (hn : 0 < n) {i : ℕ} (h : center (term G i) = ⊥) :
    Nonempty (MulAut G ≃* G) := by
  obtain ⟨k,hk,⟨e⟩⟩ := late_return r hn i
  have hk' : center (term G k) = ⊥ := by
    clear e
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ _ _ ih => exact centerless_next ih
  have hz : center G = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hx' := center_transfer e.symm hx
    rw [hk',mem_bot] at hx'
    exact mem_bot.mpr (e.symm.injective (hx'.trans (map_one _).symm))
  exact ⟨(MulEquiv.ofBijective _ (centerless r hn hz)).symm⟩

/-- The global cyclic quotient is a consequence of the return, even when
the centers have small exponent. -/
theorem periodic_cyclic_quotient [Fact p.Prime] (hn : 0 < n)
    (hp : ∀ i < n, IsPGroup p (term G i)) :
    ∃ j, ∃ C : Subgroup (term G j), IsCyclic C ∧ ∃ q : G →* C, Function.Surjective q ∧
    ∀ x ∈ q.ker, ∃ m, CorePropagation.through (P := term G)
      (fun i => CoreTower.inner (arrow G i)) m x = 1 := by
  obtain ⟨B,hB⟩ := bounded r hn
  exact cyclic_quotient (P := term G) (arrow G) (all_p r hn hp) hB

theorem propagate_around_cycle [Fact p.Prime] (hn : 0 < n)
    (hp : ∀ i < n, IsPGroup p (term G i))
    {j : ℕ} (hz : ∀ z ∈ center (term G j), z ^ p = 1) :
    ∀ i, ∀ z ∈ center (term G i), z ^ p = 1 := by
  have H := all_p r hn hp
  have aux : ∀ i ≥ j, ∀ z ∈ center (term G i), z ^ p = 1 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hz
    | succ i _ ih =>
      exact PropagateCenter.propagate (G := term G i) (H (i+1)) ih
  obtain ⟨k,hk,⟨e⟩⟩ := late_return r hn j
  intro i
  induction i with
  | zero =>
    change ∀ z ∈ center G, z ^ p = 1
    intro z hz
    apply e.symm.injective
    rw [map_pow, map_one]
    exact aux _ hk _ (center_transfer e.symm hz)
  | succ i ih =>
    exact PropagateCenter.propagate (G := term G i) (H (i+1)) ih

omit r in
theorem local_inputs {X : Type*} [Group X] [Finite X] [Fact p.Prime]
    (hp : IsPGroup p X) {E : Subgroup X} (h : CoreDisplacement.Largest p E)
    (hz : ∃ z ∈ center X, z ^ p ≠ 1) : FromRestriction.RestrictionInputs p E where
  count := TowerRestrict.count hp h.1
  free := TowerRestrict.free hp h hz
  transfer := fun {_} hk _ hc hn => TowerRestrict.transfer_of_restriction hp h.1 hk hc hn

omit r in
/-- Some group in any bounded sequence of finite p-groups related by
full automorphism steps has elementary abelian center. -/
theorem bounded_elementary_center {P : ℕ → Type*} [∀ i, Group (P i)] [∀ i, Finite (P i)]
    [Fact p.Prime] (e : ∀ i, MulAut (P i) ≃* P (i+1))
    (hp : ∀ i, IsPGroup p (P i)) {B : ℕ} (hb : ∀ i, Nat.card (P i) ≤ B) :
    ∃ j, ∀ z ∈ center (P j), z ^ p = 1 := by
  by_contra! hz
  exact bounded_high e hp hb hz (fun i _ ha => local_inputs (hp i) ha (hz i))

/-- All centers in a periodic tower of finite p-groups are killed by p. -/
theorem elementary_centers [Fact p.Prime] (hn : 0 < n)
    (hp : ∀ i < n, IsPGroup p (term G i)) :
    ∀ i, ∀ z ∈ center (term G i), z ^ p = 1 := by
  obtain ⟨B,hB⟩ := bounded r hn
  obtain ⟨j,hj⟩ := bounded_elementary_center (P := term G) (arrow G) (all_p r hn hp) hB
  exact propagate_around_cycle r hn hp hj

end Periods
end

section
/-!
## The stable kernel in an arbitrary finite period

A return isomorphism makes a full round of inner homomorphisms into
an endomorphism. Some positive power of it is idempotent. All powers still
come from actual returns of the tower. This identifies the kernel of that
idempotent with the elements eventually killed by conjugation.
-/

namespace Periods
open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G] {n p : ℕ}

def down (G : Type) [Group G] [Finite G] (n : ℕ) : G →* term G n :=
  CorePropagation.through (P := term G) (fun i => CoreTower.inner (arrow G i)) n

lemma down_zero (x : G) : down G 0 x = x := rfl
lemma down_step (i : ℕ) (x : G) : down G (i+1) x = MulAut.conj (down G i x) := rfl

lemma down_mono {i j : ℕ} (h : i ≤ j) {x : G} (hx : down G i x = 1) :
    down G j x = 1 := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ k _ ih =>
    change MulAut.conj (down G k x) = 1
    rw [ih, map_one]

lemma pull_center {X : Type*} [Group X] {x : X} {m : ℕ}
    (h : MulAut.conj x ∈ upperCentralSeries (MulAut X) m) :
    x ∈ upperCentralSeries X (m+1) := by
  induction m generalizing x with
  | zero =>
    rw [upperCentralSeries_zero, mem_bot] at h
    rw [upperCentralSeries_one]
    apply mem_center_iff.mpr
    intro y
    have hy := congrArg (fun a : MulAut X => a y) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at hy
    exact (mul_inv_eq_iff_eq_mul.mp hy).symm
  | succ m ih =>
    apply mem_upperCentralSeries_succ_iff.mpr
    intro y
    apply ih
    rw [map_commutatorElement]
    exact mem_upperCentralSeries_succ_iff.mp h _

lemma down_pull (n m : ℕ) (x : G) (h : down G n x ∈ upperCentralSeries (term G n) m) :
    x ∈ upperCentralSeries G (m+n) := by
  induction n generalizing m with
  | zero => exact h
  | succ n ih =>
    rw [show m+(n+1) = (m+1)+n by omega]
    exact ih _ (pull_center (X := term G n) h)

lemma conj_congr {X Y : Type*} [Group X] [Group Y] (f : X ≃* Y) (x : X) :
    MulAut.congr f (MulAut.conj x) = MulAut.conj (f x) := by
  apply MulEquiv.ext
  intro y
  change f (MulAut.conj x (f.symm y)) = _
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, f.apply_symm_apply, MulAut.conj_apply]

lemma down_action (hn : 0 < n) (a : MulAut G) :
    ∃ b : term G n, ∀ x : G, down G n (a x) = b * down G n x * b⁻¹ := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨a,fun x => ?_⟩
    change MulAut.conj (a x) = a * MulAut.conj x * a⁻¹
    exact (conj_congr a x).symm
  | succ k _ ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨MulAut.conj b,fun x => ?_⟩
    change MulAut.conj (down G k (a x)) = MulAut.conj b * MulAut.conj (down G k x) * _
    rw [hb, map_mul, map_mul, map_inv]
    rfl

def lap (r : term G n ≃* G) : Monoid.End G :=
  r.toMonoidHom.comp (down G n)

lemma down_add (r : term G n ≃* G) (m : ℕ) (x : G) :
    shift r m (down G (n+m) x) = down G m (lap r x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change MulAut.congr (shift r m) (MulAut.conj (down G (n+m) x)) =
      MulAut.conj (down G m (lap r x))
    rw [conj_congr, ih]

lemma lap_pow (r : term G n ≃* G) (k : ℕ) :
    ∃ t : term G (n*k) ≃* G, lap t = lap r ^ k := by
  induction k with
  | zero => exact ⟨MulEquiv.refl _,rfl⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    rw [Nat.mul_succ,pow_succ',← ht]
    refine ⟨(shift t n).trans r,?_⟩
    apply MonoidHom.ext
    intro x
    exact congrArg r (down_add t n x)

theorem idempotent_power {M : Type*} [Monoid M] [Finite M] (a : M) :
    ∃ k : ℕ, 0 < k ∧ a ^ k * a ^ k = a ^ k := by
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a ^ k)
  obtain ⟨m,d,hd,h⟩ : ∃ m d : ℕ, 0 < d ∧ a ^ (m+d) = a ^ m := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i,j-i,by omega,by rw [Nat.add_sub_of_le h.le]; exact he.symm⟩
    · exact ⟨j,i-j,by omega,by rw [Nat.add_sub_of_le h.le]; exact he⟩
  have hit : ∀ k ≥ m, a ^ (k+d) = a ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k _ ih =>
      rw [show k+1+d = k+d+1 by omega,pow_succ,ih,pow_succ]
  let k := (m+1)*d
  have hk : m+1 ≤ k := Nat.le_mul_of_pos_right _ hd
  have hall (l : ℕ) : a ^ (k+l*d) = a ^ k := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,hit _ (by omega),ih]
  exact ⟨k,by omega,by rw [← pow_add]; exact hall (m+1)⟩

end Periods
end

section
namespace Periods
open Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [Finite G] {n p : ℕ}

/-- The kernel, complement, and action supplied by a full period. -/
structure Stable (f : G →* G) : Prop where
  idem : ∀ x, f (f x) = f x
  eventual : ∀ x, f x = 1 ↔ ∃ i, down G i x = 1
  bound : ∃ i, f.ker ≤ upperCentralSeries G i
  characteristic : f.ker.Characteristic
  split : f.ker.IsComplement' f.range
  action : ∀ a : MulAut G, ∃ s : f.range, ∀ x, f (a x) = s.val * f x * s.val⁻¹

lemma Stable.kills_center {f : G →* G} (h : Stable f) : center G ≤ f.ker := by
  intro x hx
  exact (h.eventual x).mpr ⟨1,inner_center (arrow G 0) hx⟩

lemma stable_lap (r : term G n ≃* G) (hn : 0 < n) (h : ∀ x, lap r (lap r x) = lap r x) :
    Stable (lap r) := by
  let f := lap r
  have hk (x : G) : f x = 1 ↔ down G n x = 1 := by
    change r _ = 1 ↔ _
    rw [map_eq_one_iff _ r.injective]
  have ev (x : G) : f x = 1 ↔ ∃ i, down G i x = 1 := by
    refine ⟨fun h => ⟨n,(hk _).mp h⟩,?_⟩
    rintro ⟨i,hi⟩
    have hi' := down_mono (show i ≤ n*(i+1) from
      le_trans i.le_succ (Nat.le_mul_of_pos_left _ hn)) hi
    obtain ⟨t,ht⟩ := lap_pow r (i+1)
    have hh : lap t x = 1 := (congrArg t hi').trans (map_one t)
    rw [ht] at hh
    suffices (lap r ^ (i+1)) x = f x from this.symm.trans hh
    clear ht t hi' hh hi
    induction i with
    | zero => rw [pow_one]
    | succ i ih =>
      rw [pow_succ']
      change lap r ((lap r ^ (i+1)) x) = _
      rw [ih]
      exact h x
  have act : ∀ a : MulAut G, ∃ b : G, ∀ x, f (a x) = b * f x * b⁻¹ := by
    intro a
    obtain ⟨b,hb⟩ := down_action hn a
    refine ⟨r b,fun x => ?_⟩
    change r (down G n (a x)) = r b * r (down G n x) * (r b)⁻¹
    rw [hb,map_mul,map_mul,map_inv]
  refine ⟨h,ev,⟨n,?_⟩,?_,?_,?_⟩
  · intro x hx
    simpa only [zero_add] using down_pull n 0 x
      (by rw [upperCentralSeries_zero, mem_bot]; exact (hk x).mp hx)
  · apply characteristic_iff_le_comap.mpr
    intro a x hx
    obtain ⟨b,hb⟩ := act a
    change f (a x) = 1
    rw [hb, show f x = 1 from hx, mul_one, mul_inv_cancel]
  · apply isComplement'_of_disjoint_and_mul_eq_univ
    · apply disjoint_def.mpr
      rintro _ hx ⟨x,rfl⟩
      exact (h x).symm.trans hx
    · apply Set.eq_univ_of_forall
      intro x
      refine ⟨x*(f x)⁻¹,?_,f x,⟨x,rfl⟩,inv_mul_cancel_right _ _⟩
      change f _ = 1
      rw [map_mul,map_inv,show f (f x) = f x from h x,mul_inv_cancel]
  · intro a
    obtain ⟨b,hb⟩ := act a
    refine ⟨⟨f b,⟨b,rfl⟩⟩,fun x => ?_⟩
    have h' := congrArg f (hb x)
    rw [map_mul,map_mul,map_inv,show f (f x) = f x from h x,
      show f (f (a x)) = f (a x) from h _] at h'
    exact h'

/-- No hypothesis on the prime divisors, nilpotence, or centers of the
groups in the period is needed for the stable decomposition. -/
theorem stable_decomposition (r : term G n ≃* G) (hn : 0 < n) :
    ∃ f : G →* G, Stable f := by
  have : Finite (Monoid.End G) := Finite.of_injective (fun a : Monoid.End G => (⇑a : G → G)) DFunLike.coe_injective
  obtain ⟨k,hk,he⟩ := idempotent_power (lap r)
  obtain ⟨t,ht⟩ := lap_pow r k
  refine ⟨lap t,stable_lap t (Nat.mul_pos hn hk) ?_⟩
  intro x
  rw [ht]
  exact DFunLike.congr_fun he x

lemma Stable.cyclic_image {f : G →* G} (h : Stable f) (r : term G n ≃* G)
    [Fact p.Prime] (hn : 0 < n) (hp : ∀ i < n, IsPGroup p (term G i)) :
    IsCyclic f.range := by
  obtain ⟨j,C,hC,q,_,hq⟩ := periodic_cyclic_quotient r hn hp
  apply isCyclic_of_injective (q.comp f.range.subtype)
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨_,x,rfl⟩ hx
  exact Subtype.ext ((h.idem x).symm.trans ((h.eventual _).mpr (hq _ hx)))

end Periods
end

/-! ## Conjugation on the primary subgroups of the eventual kernel -/

section
namespace Periods
open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] {n p : ℕ}

lemma upper_in_subgroup (H : Subgroup G) (x : H) (hx : x.val ∈ upperCentralSeries G n) :
    x ∈ upperCentralSeries H n := by
  induction n generalizing x with
  | zero =>
    rw [upperCentralSeries_zero,mem_bot] at hx ⊢
    exact Subtype.ext hx
  | succ n ih =>
    apply mem_upperCentralSeries_succ_iff.mpr
    intro y
    exact ih _ (mem_upperCentralSeries_succ_iff.mp hx y.val)

lemma nilpotent_of_upper {H : Subgroup G} (h : H ≤ upperCentralSeries G n) :
    Group.IsNilpotent H :=
  ⟨n,top_unique fun x _ => upper_in_subgroup H x (h x.property)⟩

/-- A conjugation fixing the previous term acts by multiplying a point in
the next term by a fixed element of the p-group. -/
lemma action_power_aux {P : Subgroup G} [P.Normal] [Finite P]
    (a : MulAut P) (ha : a ∈ (MulAut.conjNormal (H := P)).range)
    (hfix : ∀ y : P, y.val ∈ upperCentralSeries G n → a y = y)
    (x : P) (hx : x.val ∈ upperCentralSeries G (n+1)) :
    (a ^ Nat.card P) x = x := by
  let w := a x * x⁻¹
  have hw : w.val ∈ upperCentralSeries G n := by
    obtain ⟨g,rfl⟩ := ha
    change ⁅g,x.val⁆ ∈ upperCentralSeries G n
    rw [← commutatorElement_inv]
    exact inv_mem (mem_upperCentralSeries_succ_iff.mp hx _)
  have hstep (m : ℕ) : (a ^ m) x = w ^ m * x := by
    induction m with
    | zero => rw [pow_zero,pow_zero,one_mul,MulAut.one_apply]
    | succ m ih =>
      rw [pow_succ',MulAut.mul_apply,ih,map_mul,map_pow,hfix _ hw,pow_succ,mul_assoc]
      exact congrArg (w ^ m * ·) (inv_mul_cancel_right _ _).symm
  rw [hstep,pow_card_eq_one',one_mul]

lemma action_power {P : Subgroup G} [P.Normal] [Finite P]
    (a : MulAut P) (ha : a ∈ (MulAut.conjNormal (H := P)).range)
    (x : P) (hx : x.val ∈ upperCentralSeries G n) :
    (a ^ (Nat.card P ^ n)) x = x := by
  induction n generalizing x with
  | zero =>
    have he : x = 1 := Subtype.ext (mem_bot.mp hx)
    rw [he,map_one]
  | succ n ih =>
    rw [pow_succ (Nat.card P),pow_mul]
    exact action_power_aux _ (pow_mem ha _) ih _ hx

/-- The entire ambient group has p-group image on each normal hypercentral
p-subgroup. -/
theorem action_isPGroup [Fact p.Prime] {P : Subgroup G} [P.Normal] [Finite P]
    (hp : IsPGroup p P) (h : P ≤ upperCentralSeries G n) :
    IsPGroup p (MulAut.conjNormal (H := P)).range := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hp
  intro a
  refine ⟨k*n,?_⟩
  rw [pow_mul,← hk]
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  exact action_power a.val a.property x (h x.property)

variable {X : Type} [Group X] [Finite X] {f : X →* X}

theorem Stable.nilpotent (h : Stable f) : Group.IsNilpotent f.ker := by
  obtain ⟨n,hn⟩ := h.bound
  exact nilpotent_of_upper hn

/-- View a Sylow subgroup of the stable kernel as a subgroup of the ambient group. -/
abbrev localSylow (f : X →* X) (P : Sylow p f.ker) : Subgroup X :=
  (P : Subgroup f.ker).map f.ker.subtype

theorem Stable.local_characteristic [Fact p.Prime] (h : Stable f) (P : Sylow p f.ker) :
    (localSylow f P).Characteristic := by
  have := h.nilpotent
  have := h.characteristic
  have := P.characteristic_of_normal inferInstance
  unfold localSylow
  infer_instance

theorem Stable.local_action [Fact p.Prime] (h : Stable f) (P : Sylow p f.ker)
    [(localSylow f P).Normal] :
    IsPGroup p (MulAut.conjNormal (H := localSylow f P)).range := by
  obtain ⟨n,hn⟩ := h.bound
  exact action_isPGroup (P.isPGroup.map _) ((map_subtype_le _).trans hn)

end Periods
end

/-! ## Compatible retractions at successive vertices -/

section
namespace Periods

open Subgroup CyclicDescent
variable {G : Type} [Group G] [Finite G] {f : G →* G} {n p : ℕ}

/-- A shift of the iterated tower, starting one vertex later. -/
def drop (G : Type) [Group G] [Finite G] :
    ∀ i, term (MulAut G) i ≃* term G (i+1)
  | 0 => MulEquiv.refl _
  | i+1 => MulAut.congr (drop G i)

lemma drop_conj (x : G) (i : ℕ) :
    drop G i (down (MulAut G) i (MulAut.conj x)) = MulAut.conj (down G i x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change MulAut.congr (drop G i) (MulAut.conj (down (MulAut G) i (MulAut.conj x))) =
      MulAut.conj (MulAut.conj (down G i x))
    rw [conj_congr,ih]; rfl

def nextReturn (r : term G n ≃* G) : term (MulAut G) n ≃* MulAut G :=
  (drop G n).trans (MulAut.congr r)

lemma next_on_inner (r : term G n ≃* G) (x : G) :
    lap (nextReturn r) (MulAut.conj x) = MulAut.conj (lap r x) := by
  change MulAut.congr r (drop G n (down (MulAut G) n (MulAut.conj x))) = _
  rw [drop_conj,conj_congr]; rfl

lemma next_is_inner (r : term G n ≃* G) (hn : 0 < n) (a : MulAut G) :
    ∃ x, lap (nextReturn r) a = MulAut.conj x := by
  cases n with
  | zero => omega
  | succ n =>
    let x := drop G n (down (MulAut G) n a)
    refine ⟨r x,?_⟩
    change MulAut.congr r (MulAut.congr (drop G n) (MulAut.conj _)) = _
    rw [conj_congr,conj_congr]; rfl

lemma aut_eventual (x : G) :
    (∃ i, down (MulAut G) i (MulAut.conj x) = 1) ↔ ∃ i, down G i x = 1 := by
  constructor
  · rintro ⟨i,h⟩
    refine ⟨i+1,?_⟩
    change MulAut.conj (down G i x) = 1
    rw [← drop_conj,h,map_one]; rfl
  · rintro ⟨i,h⟩
    refine ⟨i, (drop G i).injective ?_⟩
    rw [drop_conj,h,map_one,map_one]; rfl

structure Linked (f : G →* G) (g : MulAut G →* MulAut G) : Prop where
  natural : ∀ x : G, g (MulAut.conj x) = MulAut.conj (f x)
  image : ∀ a : MulAut G, ∃ x, g a = MulAut.conj (f x)

lemma linked_lap (r : term G n ≃* G) (hn : 0 < n) (hi : ∀ x, lap r (lap r x) = lap r x) :
    ∃ g : MulAut G →* MulAut G, Stable g ∧ Linked (lap r) g := by
  let a := nextReturn r
  let b := lap a
  obtain ⟨t,ht⟩ := lap_pow a 2
  have hb (x : MulAut G) : lap t x = b (b x) := by rw [ht,pow_two]; rfl
  have hc (x : G) : b (MulAut.conj x) = MulAut.conj (lap r x) := next_on_inner r x
  have hi' (x : MulAut G) : lap t (lap t x) = lap t x := by
    obtain ⟨z,hz⟩ := next_is_inner r hn x
    change b x = _ at hz
    rw [hb,hb,hz,hc,hc,hc,hi,hi]
  refine ⟨lap t,stable_lap t (Nat.mul_pos hn (by decide)) hi',?_,?_⟩
  · intro x
    exact (hb _).trans (by rw [hc,hc,hi]; rfl)
  · intro x
    obtain ⟨z,hz⟩ := next_is_inner r hn x
    change b x = _ at hz
    exact ⟨z,(hb _).trans (by rw [hz,hc]; rfl)⟩

lemma Stable.inner_trivial (h : Stable f) (x : G) (hx : MulAut.conj x = 1) : f x = 1 :=
  (h.eventual x).mpr ⟨1,hx⟩

lemma Stable.next (h : Stable f) (r : term G n ≃* G) (hn : 0 < n) :
    ∃ g : MulAut G →* MulAut G, Stable g ∧ Linked f g := by
  have : Finite (Monoid.End G) := Finite.of_injective (fun a : Monoid.End G => (⇑a : G → G)) DFunLike.coe_injective
  obtain ⟨k,hk,he⟩ := idempotent_power (lap r)
  obtain ⟨t,ht⟩ := lap_pow r k
  have hi (x : G) : lap t (lap t x) = lap t x := by
    rw [ht]; exact DFunLike.congr_fun he x
  have htn := Nat.mul_pos hn hk
  have hs := stable_lap t htn hi
  have hft (x : G) : f (lap t x) = f x := by
    apply mul_inv_eq_one.mp
    erw [← map_inv,← map_mul, h.eventual, ← hs.eventual, map_mul,map_inv,hi,mul_inv_cancel]
  obtain ⟨b,hb,hc⟩ := linked_lap t htn hi
  have hdec (a : MulAut G) : ∃ x, a * (MulAut.conj (f x))⁻¹ ∈ b.ker := by
    obtain ⟨x,hx⟩ := hc.image a
    refine ⟨x,?_⟩
    have he : lap t (f x) = lap t x := by
      apply mul_inv_eq_one.mp
      erw [← map_inv,← map_mul, hs.eventual, ← h.eventual, map_mul,map_inv,h.idem,mul_inv_cancel]
    erw [MonoidHom.mem_ker,map_mul,map_inv,hx,hc.natural,he,mul_inv_cancel]
  choose w hw using hdec
  have hinj (x y : G) (he : MulAut.conj (f x) = MulAut.conj (f y)) : f x = f y := by
    have hi' := h.inner_trivial (f x * (f y)⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])
    rwa [map_mul,map_inv,h.idem,h.idem,mul_inv_eq_one] at hi'
  have heq (a : MulAut G) : b a = MulAut.conj (lap t (f (w a))) := by
    have hh := MonoidHom.mem_ker.mp (hw a)
    rwa [map_mul,map_inv,hc.natural,mul_inv_eq_one] at hh
  have key (x y : G) (he : MulAut.conj (lap t x) = MulAut.conj (lap t y)) :
      MulAut.conj (f x) = MulAut.conj (f y) := by
    have hi' := h.inner_trivial (lap t x * (lap t y)⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])
    rw [map_mul,map_inv,hft,hft,mul_inv_eq_one] at hi'
    rw [hi']
  let g : MulAut G →* MulAut G := {
    toFun a := MulAut.conj (f (w a))
    map_one' := by
      have hh := heq 1
      rw [map_one] at hh
      have hh' := key (f (w 1)) 1 (by rw [← hh,map_one,map_one])
      rwa [h.idem,map_one,map_one] at hh'
    map_mul' a c := by
      have hh := heq (a*c)
      rw [map_mul,heq a,heq c,← map_mul,← map_mul] at hh
      have hh' := key _ _ hh.symm
      rwa [map_mul,map_mul,h.idem,h.idem,h.idem] at hh' }
  have hg (x : G) : g (MulAut.conj x) = MulAut.conj (f x) := by
    have hh := heq (MulAut.conj x)
    rw [hc.natural] at hh
    have hh' := key _ _ hh.symm
    rwa [h.idem] at hh'
  have hg' (x : MulAut G) : g x = MulAut.conj (f (w x)) := rfl
  have idg (x : MulAut G) : g (g x) = g x := by rw [hg' x,hg,h.idem]
  have eg (x : MulAut G) : g x = 1 ↔ b x = 1 := by
    rw [hg',heq]
    constructor
    · intro h1
      have h2 := h.inner_trivial _ h1
      rw [h.idem] at h2
      rw [h2,map_one,map_one]
    · intro h1
      have h2 := key (f (w x)) 1 (by rw [h1,map_one,map_one])
      rwa [h.idem,map_one,map_one] at h2
  have hker : g.ker = b.ker := Subgroup.ext fun x => eg x
  refine ⟨g,⟨idg,fun x => (eg x).trans (hb.eventual x),hker.symm ▸ hb.bound,
    hker.symm ▸ hb.characteristic,?_,?_⟩,⟨hg,fun x => ⟨w x,rfl⟩⟩⟩
  · apply isComplement'_of_disjoint_and_mul_eq_univ
    · apply disjoint_def.mpr
      rintro _ hx ⟨x,rfl⟩
      exact (idg x).symm.trans hx
    · apply Set.eq_univ_of_forall
      intro x
      refine ⟨x*(g x)⁻¹,?_,g x,⟨x,rfl⟩,inv_mul_cancel_right _ _⟩
      change g _ = 1
      rw [map_mul,map_inv,idg,mul_inv_cancel]
  · intro a
    obtain ⟨s,hs⟩ := hb.action a
    refine ⟨g.rangeRestrict s.val,fun x => ?_⟩
    have h1 : b (a x * (s.val * x * s.val⁻¹)⁻¹) = 1 := by
      rw [map_mul,map_inv,map_mul,map_mul,map_inv,hs,
        show b s.val = s.val by obtain ⟨s,⟨y,rfl⟩⟩ := s; exact hb.idem y,mul_inv_cancel]
    have h2 := (eg _).mpr h1
    rwa [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,map_inv] at h2
end Periods
end

/-! ## The largest p-group quotient of a complement -/

section
namespace Periods
open Subgroup

variable {G H : Type*} [Group G] [Group H] [Finite G] {p : ℕ}

/-- The kernel of the largest p-group quotient. The power used here kills
all p-group images, since each such image has order at most the order of G. -/
noncomputable def pResidual (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  normalClosure (Set.range fun x : G => x ^ (p ^ Nat.card G))

instance instResidualNormal (p : ℕ) (G : Type*) [Group G] : (pResidual p G).Normal := by
  unfold pResidual
  infer_instance

lemma pQuotient_isPGroup (p : ℕ) (G : Type*) [Group G] : IsPGroup p (G ⧸ pResidual p G) := by
  intro q
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨Nat.card G,?_⟩
  change (QuotientGroup.mk' (pResidual p G)) x ^ _ = 1
  rw [← map_pow,MonoidHom.mem_ker.symm,QuotientGroup.ker_mk']
  exact subset_normalClosure ⟨x,rfl⟩

variable [Fact p.Prime]

lemma pResidual_le (a : G →* H) (ha : IsPGroup p a.range) : pResidual p G ≤ a.ker := by
  have : Finite a.range := Finite.of_surjective _ a.rangeRestrict_surjective
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp ha
  have hle : k ≤ Nat.card G := by
    have h := Nat.card_le_card_of_surjective _ a.rangeRestrict_surjective
    rw [hk] at h
    exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le.trans h
  apply normalClosure_le_normal
  rintro _ ⟨x,rfl⟩
  rw [SetLike.mem_coe,MonoidHom.mem_ker,map_pow,← orderOf_dvd_iff_pow_eq_one]
  have hd := orderOf_dvd_natCard (a.rangeRestrict x)
  rw [← orderOf_coe,hk] at hd
  exact hd.trans (Nat.pow_dvd_pow _ hle)

lemma pResidual_map_le [Finite H] (a : G →* H) :
    (pResidual p G).map a ≤ pResidual p H := by
  let q := QuotientGroup.mk' (pResidual p H)
  have h := pResidual_le (q.comp a) ((pQuotient_isPGroup p H).to_subgroup _)
  apply map_le_iff_le_comap.mpr
  exact fun x hx => (QuotientGroup.eq_one_iff (a x)).mp (h hx)

instance pResidual_characteristic : (pResidual p G).Characteristic :=
  characteristic_iff_map_le.mpr fun a => pResidual_map_le a.toMonoidHom

lemma pQuotient_factor (a : G →* H) (ha : IsPGroup p a.range) :
    ∃ b : G ⧸ pResidual p G →* H, ∀ x : G, b x = a x :=
  ⟨QuotientGroup.lift _ a (pResidual_le a ha), fun _ => rfl⟩

theorem action_factor {P : Subgroup G} [P.Normal] {n : ℕ}
    (hp : IsPGroup p P) (h : P ≤ upperCentralSeries G n) (S : Subgroup G) :
    ∃ b : S ⧸ pResidual p S →* MulAut P, ∀ x : S, b x = MulAut.conjNormal x.val := by
  let a := MulAut.conjNormal (H := P)
  have ha : (a.comp S.subtype).range ≤ a.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  exact pQuotient_factor (a.comp S.subtype)
    ((action_isPGroup hp h).of_injective (inclusion ha) (inclusion_injective ha))

lemma centralizes_other_prime {P : Subgroup G} [P.Normal] {n q : ℕ}
    (hp : IsPGroup p P) (h : P ≤ upperCentralSeries G n) [Fact q.Prime]
    (hqp : q ≠ p) {A : Subgroup G} (ha : IsPGroup q A) :
    A ≤ centralizer (P : Set G) := by
  let a := MulAut.conjNormal (H := P)
  have hd := IsPGroup.disjoint_of_ne q p hqp _ _ (ha.map a) (action_isPGroup hp h)
  intro x hx
  have hx' : a x = 1 := disjoint_def.mp hd (mem_map_of_mem _ hx) ⟨x,rfl⟩
  refine mem_centralizer_iff.mpr fun y hy => ?_
  have he : x * y * x⁻¹ = y :=
    congrArg (fun b : MulAut P => (b ⟨y,hy⟩).val) hx'
  exact (mul_inv_eq_iff_eq_mul.mp he).symm

variable {X : Type} [Group X] [Finite X] {f : X →* X}

lemma Stable.local_action_factor (h : Stable f) (P : Sylow p f.ker)
    [(localSylow f P).Normal] :
    ∃ b : f.range ⧸ pResidual p f.range →* MulAut (localSylow f P),
      ∀ x : f.range, b x = MulAut.conjNormal x.val := by
  obtain ⟨n,hn⟩ := h.bound
  exact action_factor (P.isPGroup.map _) ((map_subtype_le _).trans hn) f.range

end Periods
end

section
namespace Periods
open Subgroup CoreDisplacement StableCyclic
open scoped commutatorElement

variable {G S L : Type*} [Group G] [Group S] [Group L] {n p : ℕ}

lemma hyper_meets_center {A : Subgroup G} [A.Normal] (x : G) (hx : x ∈ A) (hne : x ≠ 1)
    (hu : x ∈ upperCentralSeries G n) :
    Nontrivial (A ⊓ center G : Subgroup G) := by
  induction n generalizing x with
  | zero => exact False.elim (hne (mem_bot.mp hu))
  | succ n ih =>
    by_cases h : x ∈ center G
    · exact ⟨⟨⟨x,hx,h⟩,1,fun e => hne
        (congrArg (fun t : (A ⊓ center G : Subgroup G) => t.val) e)⟩⟩
    rw [mem_center_iff] at h
    obtain ⟨y,hy⟩ := not_forall.mp h
    exact ih _ (commutator_le_left A ⊤ (commutator_mem_commutator hx (mem_top y)))
      (fun h => hy (commutatorElement_eq_one_iff_mul_comm.mp h).symm)
      (mem_upperCentralSeries_succ_iff.mp hu y)

variable [Fact p.Prime] [Finite G] [Finite L]

lemma strict_if_torsion (hp : IsPGroup p L) (hn : ¬ IsCyclic L)
    (s : S →* G) (r : G →* S) (hr : ∀ x, r (s x) = x)
    (hz : ∀ x ∈ center G, r x = 1) (q : S →* L) (hq : Function.Surjective q)
    (A : Subgroup G) (ha : Elementary p A) (hc : A ≤ centralizer (s.range : Set G))
    [Nontrivial (torsion p G)] :
    ∃ B : Subgroup (MulAut G), Elementary p B ∧
      B ≤ centralizer ((MulAut.conj.comp s).range : Set (MulAut G)) ∧ Nat.card A < Nat.card B := by
  have : Nontrivial L := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    exact hn isCyclic_of_subsingleton
  let T := torsion p G
  have ht := KernelCounting.evaluation hp
    (A := T) (fun x => Subtype.ext x.property.2)
  have hm : Nat.card T < Nat.card (L →* T) := lt_of_not_ge (fun h => hn (ht.2 h))
  let m := s.rangeRestrict.comp r
  have he (x : s.range) : m x.val = x := by
    obtain ⟨_,y,rfl⟩ := x
    exact Subtype.ext (congrArg s (hr y))
  have h1 (x : G) (hx : x ∈ center G) : m x = 1 := by
    rw [show m x = s.rangeRestrict (r x) from rfl,hz _ hx,map_one]
  let b := q.comp (r.comp s.range.subtype)
  have hb : Function.Surjective b := by
    intro z
    obtain ⟨y,rfl⟩ := hq z
    exact ⟨s.rangeRestrict y,congrArg q (hr y)⟩
  let j : (L →* T) → (s.range →* T) := fun l => l.comp b
  have hi : Function.Injective j := by
    intro a c hac
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := hb y
    exact DFunLike.congr_fun hac x
  have : Finite (s.range →* T) := Finite.of_injective
    (fun l : s.range →* T => (l : s.range → T)) DFunLike.coe_injective
  rw [MonoidHom.range_comp]
  exact grow_of_characters _ m he h1
    (hm.trans_le (Nat.card_le_card_of_injective j hi)) A ha hc

lemma weak_growth (hp : IsPGroup p L) (hn : ¬ IsCyclic L)
    (s : S →* G) (r : G →* S) (hr : ∀ x, r (s x) = x)
    (hz : ∀ x ∈ center G, r x = 1) (q : S →* L) (hq : Function.Surjective q)
    (A : Subgroup G) (ha : Elementary p A) (hc : A ≤ centralizer (s.range : Set G)) :
    ∃ B : Subgroup (MulAut G), Elementary p B ∧
      B ≤ centralizer ((MulAut.conj.comp s).range : Set (MulAut G)) ∧ Nat.card A ≤ Nat.card B := by
  by_cases h : Nontrivial (torsion p G)
  · obtain ⟨B,hB,hc',hlt⟩ := strict_if_torsion hp hn s r hr hz q hq A ha hc
    exact ⟨B,hB,hc',hlt.le⟩
  have : Subsingleton (torsion p G) := not_nontrivial_iff_subsingleton.mp h
  have hi : Function.Injective (MulAut.conj.subgroupMap A) := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have hx' : MulAut.conj x.val = 1 := congrArg Subtype.val hx
    have hxz : x.val ∈ center G := by
      apply mem_center_iff.mpr; intro y
      have he := congrArg (fun b : MulAut G => b y) hx'
      rw [MulAut.conj_apply,MulAut.one_apply,mul_inv_eq_iff_eq_mul] at he
      exact he.symm
    let u : torsion p G := ⟨x.val,hxz,ha.power _ x.property⟩
    exact Subtype.ext (congrArg (fun y : torsion p G => y.val) (Subsingleton.elim u 1))
  rw [MonoidHom.range_comp]
  exact ⟨A.map MulAut.conj,elementary_map ha _,centralizes_map hc _,
    Nat.card_le_card_of_injective _ hi⟩

variable {X : Type} [Group X] [Finite X] {f : X →* X}
lemma Stable.center_torsion (h : Stable f) (hd : p ∣ Nat.card f.ker) :
    Nontrivial (torsion p X) := by
  let P := Classical.arbitrary (Sylow p f.ker)
  have := h.local_characteristic P
  have := (P : Subgroup f.ker).nontrivial_iff_ne_bot.mpr (P.ne_bot_of_dvd_card hd)
  obtain ⟨x,hx⟩ := exists_ne (1 : (P : Subgroup f.ker))
  obtain ⟨k,hk⟩ := h.bound
  have hn : Nontrivial (localSylow f P ⊓ center X : Subgroup X) :=
    hyper_meets_center x.val.val (mem_map_of_mem _ x.property)
      (fun h => hx (Subtype.ext (Subtype.ext h))) (hk x.val.property)
  have hp : IsPGroup p (localSylow f P ⊓ center X : Subgroup X) :=
    (P.isPGroup.map f.ker.subtype).to_inf_left
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p
    (hp.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  obtain ⟨hz1,hz2⟩ := orderOf_eq_prime_iff.mp hz
  exact ⟨⟨⟨z.val,z.property.2,congrArg Subtype.val hz1⟩,1,fun he =>
    hz2 (Subtype.ext (congrArg (fun t : torsion p X => t.val) he))⟩⟩

end Periods
end

section
namespace Periods
open Subgroup CoreDisplacement StableCyclic

variable {G : Type} [Group G] [Finite G] {n p : ℕ}

lemma rest_of_lap (i : ℕ) (hi : i < n) :
    ∃ u : term G i →* term G n, (∀ x : G, u (down G i x) = down G n x) ∧
      ∀ x ∈ center (term G i), u x = 1 := by
  induction n, hi using Nat.le_induction with
  | base => exact ⟨MulAut.conj,fun _ => rfl,fun _ hx => inner_center (arrow G i) hx⟩
  | succ k _ ih =>
    obtain ⟨u,hu,hz⟩ := ih
    refine ⟨MulAut.conj.comp u, fun x => ?_, fun x hx => ?_⟩
    · exact congrArg MulAut.conj (hu x)
    · exact (congrArg MulAut.conj (hz x hx)).trans (map_one _)

lemma retract_lap (r : term G n ≃* G) (h : Stable (lap r)) (i : ℕ) (hi : i < n) :
    ∃ u : term G i →* (lap r).range,
      (∀ x : (lap r).range, u (down G i x.val) = x) ∧
      ∀ x ∈ center (term G i), u x = 1 := by
  obtain ⟨v,hv,hz⟩ := rest_of_lap (G := G) i hi
  let f := lap r
  let u := f.rangeRestrict.comp (r.toMonoidHom.comp v)
  refine ⟨u,?_,?_⟩
  · rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change f (r (v (down G i (f x)))) = f x
    rw [hv]
    exact (h.idem (f x)).trans (h.idem x)
  · intro x hx
    dsimp only [u]
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hz x hx,map_one,map_one]

lemma stable_p_cyclic [Fact p.Prime] (r : term G n ≃* G) (hn : 0 < n)
    (h : Stable (lap r)) (hd : p ∣ Nat.card (lap r).ker) :
    IsCyclic ((lap r).range ⧸ pResidual p (lap r).range) := by
  let f := lap r
  let S := f.range
  let q := QuotientGroup.mk' (pResidual p S)
  have hq := QuotientGroup.mk'_surjective (pResidual p S)
  have hp := pQuotient_isPGroup p S
  by_contra hx
  let b := fun i => (down G i).comp S.subtype
  let F := fun A : Subgroup G => Elementary p A ∧ A ≤ centralizer (S : Set G)
  obtain ⟨A,⟨hA,hc⟩,hmax⟩ := attained F (fun A => Nat.card A) (Nat.card G)
    ⟨⊥,bottom p,bot_le⟩ (fun _ => card_le_card_group _)
  have hg (i : ℕ) (hi : 0 < i) (hle : i ≤ n) :
      ∃ B : Subgroup (term G i), Elementary p B ∧
        B ≤ centralizer ((b i).range : Set (term G i)) ∧ Nat.card A < Nat.card B := by
    induction i, hi using Nat.le_induction with
    | base =>
      have := h.center_torsion hd
      have hr (x : S) : f.rangeRestrict (S.subtype x) = x := by
        obtain ⟨_,y,rfl⟩ := x
        exact Subtype.ext (h.idem y)
      have hz (x : G) (hx : x ∈ center G) : f.rangeRestrict x = 1 :=
        Subtype.ext (h.kills_center hx)
      have hc' : A ≤ centralizer (S.subtype.range : Set G) := by
        rw [subtype_range]; exact hc
      exact strict_if_torsion hp hx S.subtype f.rangeRestrict hr hz q hq A hA hc'
    | succ i _ ih =>
      obtain ⟨B,hB,hcB,hlt⟩ := ih (by omega)
      obtain ⟨u,hu,hz⟩ := retract_lap r h i hle
      obtain ⟨C,hC,hcC,hle'⟩ := weak_growth hp hx (b i) u hu hz q hq B hB hcB
      exact ⟨C,hC,hcC,hlt.trans_le hle'⟩
  obtain ⟨B,hB,hcB,hlt⟩ := hg n hn le_rfl
  have hS : ((b n).range.map r.toMonoidHom) = S := by
    rw [← MonoidHom.range_comp]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨x.val,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨f.rangeRestrict x,h.idem x⟩
  have hC := centralizes_map hcB r.toMonoidHom
  rw [hS] at hC
  have hm := hmax _ ⟨elementary_map hB r.toMonoidHom,hC⟩
  rw [card_map_of_injective r.injective] at hm
  exact hlt.not_ge hm

end Periods
end

section
namespace Periods
open Subgroup

variable {G : Type} [Group G] [Finite G] {n p : ℕ} [Fact p.Prime] {f : G →* G}

theorem Stable.p_image_cyclic (h : Stable f) (r : term G n ≃* G) (hn : 0 < n)
    (hd : p ∣ Nat.card f.ker) :
    IsCyclic (f.range ⧸ pResidual p f.range) := by
  have : Finite (Monoid.End G) := Finite.of_injective (fun a : Monoid.End G => (⇑a : G → G)) DFunLike.coe_injective
  obtain ⟨k,hk,he⟩ := idempotent_power (lap r)
  obtain ⟨t,ht⟩ := lap_pow r k
  have ht' := Nat.mul_pos hn hk
  have hs := stable_lap t ht' (by rw [ht]; exact fun x => DFunLike.congr_fun he x)
  let g : G →* G := lap t
  have heq : f.ker = g.ker := by
    ext x
    exact (h.eventual x).trans (hs.eventual x).symm
  rw [heq] at hd
  have : IsCyclic (g.range ⧸ pResidual p g.range) := stable_p_cyclic t ht' hs hd
  let a := f.rangeRestrict.comp g.range.subtype
  have ha : Function.Surjective a := by
    rintro ⟨_,x,rfl⟩
    refine ⟨g.rangeRestrict x,Subtype.ext ?_⟩
    have h1 : g x * x⁻¹ ∈ f.ker := by
      rw [heq,MonoidHom.mem_ker,map_mul,map_inv,show g (g x) = g x from hs.idem x,mul_inv_cancel]
    rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at h1
    exact h1
  let b := (QuotientGroup.mk' (pResidual p f.range)).comp a
  obtain ⟨c,hc⟩ := pQuotient_factor b ((pQuotient_isPGroup p f.range).to_subgroup b.range)
  apply isCyclic_of_surjective c
  intro y
  obtain ⟨x,rfl⟩ := (QuotientGroup.mk'_surjective (pResidual p f.range)).comp ha y
  exact ⟨x,hc x⟩

theorem Stable.local_image_cyclic (h : Stable f) (r : term G n ≃* G) (hn : 0 < n)
    (hd : p ∣ Nat.card f.ker) (P : Sylow p f.ker) [(localSylow f P).Normal] :
    IsCyclic ((MulAut.conjNormal (H := localSylow f P)).comp f.range.subtype).range := by
  have := h.p_image_cyclic r hn hd
  obtain ⟨b,hb⟩ := h.local_action_factor P
  have he : b.range = ((MulAut.conjNormal (H := localSylow f P)).comp f.range.subtype).range := by
    apply le_antisymm
    · rintro _ ⟨q,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨x,(hb x).symm⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨x,hb x⟩
  rw [← he]
  exact isCyclic_of_surjective b.rangeRestrict b.rangeRestrict_surjective

end Periods
end

/-! ## The primary subgroups of the kernel -/

section
namespace Periods
open Subgroup
variable {G : Type} [Group G] [Finite G] {p : ℕ} {f : G →* G}

noncomputable def primePart (p : ℕ) (f : G →* G) : Subgroup G :=
  localSylow f (Classical.arbitrary (Sylow p f.ker))

lemma Stable.primePart_characteristic [Fact p.Prime] (h : Stable f) :
    (primePart p f).Characteristic := h.local_characteristic _

omit [Finite G] in
lemma primePart_le (p : ℕ) (f : G →* G) : primePart p f ≤ f.ker := map_subtype_le _

omit [Finite G] in
lemma primePart_isPGroup (p : ℕ) (f : G →* G) :
    IsPGroup p (primePart p f) := (Classical.arbitrary (Sylow p f.ker)).isPGroup.map _

end Periods
end

/-! ## Displacements and automorphisms of coprime order -/

section
namespace Periods
open Subgroup CyclicDescent
variable {G : Type*} [Group G]

instance over_normal (P : Subgroup G) [P.Characteristic] : (over P).Normal := by
  constructor
  intro a ha b x
  have h : b (a (b⁻¹ x) * (b⁻¹ x)⁻¹) ∈ P :=
    characteristic_iff_le_comap.mp inferInstance b (ha (b⁻¹ x))
  rw [map_mul,map_inv,MulAut.apply_inv_self] at h
  exact h

variable [Finite G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

omit [Fact q.Prime] in
theorem foreign_prime {H : Type*} [Group H] [Finite H] (hn : ¬ IsPGroup p H) :
    ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ ∃ a : H, orderOf a = q := by
  by_contra! h
  apply hn
  apply IsPGroup.iff_card.mpr
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_⟩
  intro d hd hd'
  have : Fact d.Prime := ⟨hd⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' d hd'
  by_contra hne
  exact h d hd (Ne.symm hne) x hx

variable {P : Subgroup G} [P.Characteristic] [Group.IsNilpotent (over P)]

/-- A foreign-prime automorphism over G/P belongs to a characteristic Sylow
subgroup there. Its displacement maps under conjugation into disjoint Sylow factors. -/
theorem foreign_central (hp : IsPGroup p P) (hne : p ≠ q) {a : over P}
    (ha : orderOf a = q) (x : G) : a.val x * x⁻¹ ∈ center G := by
  have hq : IsPGroup q (zpowers a) := IsPGroup.of_card (n := 1)
    ((Nat.card_zpowers a).trans (ha.trans (pow_one _).symm))
  obtain ⟨S,hS⟩ := hq.exists_le_sylow
  let T := (S : Subgroup (over P)).map (over P).subtype
  have : (S : Subgroup (over P)).Characteristic := S.characteristic_of_normal inferInstance
  have : T.Normal := by unfold T; infer_instance
  have hm : a.val ∈ T := mem_map_of_mem _ (hS (mem_zpowers a))
  have ht : MulAut.conj (a.val x * x⁻¹) ∈ T := by
    rw [map_mul,map_inv,CoreDisplacement.inner_equivariant,mul_assoc,mul_assoc,← mul_assoc (MulAut.conj x)]
    exact T.mul_mem hm (Normal.conj_mem _ (T.inv_mem hm) _)
  have h : MulAut.conj (a.val x * x⁻¹) = 1 :=
    disjoint_def.mp (IsPGroup.disjoint_of_ne p q hne (P.map MulAut.conj) T
      (hp.map _) (S.isPGroup.map _)) (mem_map_of_mem _ (a.property x)) ht
  apply mem_center_iff.mpr
  intro g
  have h' := congrArg (fun f : MulAut G => f g) h
  rw [MulAut.conj_apply,MulAut.one_apply] at h'
  exact (mul_inv_eq_iff_eq_mul.mp h').symm

end Periods
end

/-! ## The action on a stable quotient -/

section
namespace Periods
open Subgroup CyclicDescent
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G] {f : G →* G} {g : MulAut G →* MulAut G}
    {p : ℕ} {a : MulAut G}

lemma Stable.conj_inj (h : Stable f) {x y : G}
    (he : MulAut.conj (f x) = MulAut.conj (f y)) : f x = f y := by
  have hi := h.inner_trivial (f x * (f y)⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])
  rwa [map_mul,map_inv,h.idem,h.idem,mul_inv_eq_one] at hi

omit [Finite G] in
lemma Linked.compat (l : Linked f g) (a : MulAut G) (x : G) :
    MulAut.conj (f (a x)) = g a * MulAut.conj (f x) * (g a)⁻¹ := by
  rw [← l.natural,← l.natural,← map_inv,← map_mul,← map_mul]
  exact congrArg g (conj_congr a x).symm

lemma Linked.over_iff (l : Linked f g) (h : Stable f) :
    a ∈ over f.ker ↔ ∀ b, g a * g b = g b * g a := by
  constructor
  · intro ha b
    obtain ⟨x,hx⟩ := l.image b
    have hy := MonoidHom.mem_ker.mp (ha x)
    rw [map_mul,map_inv,mul_inv_eq_one] at hy
    rw [hx,← mul_inv_eq_iff_eq_mul,← l.compat,hy]
  · intro ha x
    have hy := ha (MulAut.conj x)
    rw [l.natural] at hy
    rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
    exact h.conj_inj ((l.compat a x).trans (mul_inv_eq_iff_eq_mul.mpr hy))

lemma Linked.ker_le (l : Linked f g) (h : Stable f) : g.ker ≤ over f.ker := by
  intro a ha
  rw [l.over_iff h, MonoidHom.mem_ker.mp ha]
  simp

lemma Linked.over_nil (l : Linked f g) (h : Stable f) (k : Stable g)
    {P : Subgroup G} (hp : P ≤ f.ker) : Group.IsNilpotent (over P) := by
  obtain ⟨n,hn⟩ := k.bound
  apply nilpotent_of_upper (n := n+1)
  intro a ha
  apply mem_upperCentralSeries_succ_iff.mpr
  intro b
  apply hn
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact (l.over_iff h).mp (fun x => hp (ha x)) b

lemma Linked.over_central (l : Linked f g) (h : Stable f)
    (x : G) (ha : a ∈ over f.ker) (hx : g a = MulAut.conj (f x)) :
    f.rangeRestrict x ∈ center f.range := by
  apply mem_center_iff.mpr
  rintro ⟨_,y,rfl⟩
  have he := (l.over_iff h).mp ha (MulAut.conj y)
  rw [hx,l.natural,← map_mul,← map_mul,← map_mul,← map_mul] at he
  apply Subtype.ext
  change f y * f x = f x * f y
  simpa only [map_mul] using (h.conj_inj he).symm

lemma Linked.central_over (_l : Linked f g) (h : Stable f) (x : f.range)
    (hx : x ∈ center f.range) : MulAut.conj x.val ∈ over f.ker := by
  intro y
  have hr : f x.val = x.val := by obtain ⟨x,⟨t,rfl⟩⟩ := x; exact h.idem t
  have hc : f y * x.val = x.val * f y :=
    congrArg Subtype.val (mem_center_iff.mp hx (f.rangeRestrict y))
  rw [MonoidHom.mem_ker,map_mul,map_inv,MulAut.conj_apply,map_mul,map_mul,map_inv,hr,
    ← hc,mul_inv_cancel_right,mul_inv_cancel]

lemma Linked.range_equiv (l : Linked f g) (h : Stable f) :
    ∃ e : f.range ≃* g.range, ∀ x, (e x).val = MulAut.conj x.val := by
  let u := (MulAut.conj.comp f.range.subtype).codRestrict g.range (fun x => by
    obtain ⟨x,⟨z,rfl⟩⟩ := x
    exact ⟨_,l.natural z⟩)
  have hi : Function.Injective u := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    exact Subtype.ext (h.conj_inj (congrArg Subtype.val e))
  have hs : Function.Surjective u := by
    rintro ⟨_,a,rfl⟩
    obtain ⟨x,hx⟩ := l.image a
    exact ⟨f.rangeRestrict x,Subtype.ext hx.symm⟩
  exact ⟨MulEquiv.ofBijective u ⟨hi,hs⟩, fun _ => rfl⟩

lemma Stable.mem_primePart [Fact p.Prime] (h : Stable f) {x : G}
    (hx : x ∈ f.ker) (hm : ∃ k : ℕ, x ^ (p ^ k) = 1) : x ∈ primePart p f := by
  have := h.nilpotent
  let y : f.ker := ⟨x,hx⟩
  obtain ⟨k,hk⟩ := hm
  have hcy : IsPGroup p (zpowers y) := by
    apply IsPGroup.of_card
    rw [Nat.card_zpowers]
    exact (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
      (orderOf_dvd_of_pow_eq_one (show y ^ (p^k) = 1 from Subtype.ext hk)) |>.choose_spec.2
  obtain ⟨S,hS⟩ := hcy.exists_le_sylow
  let := Sylow.unique_of_normal S inferInstance
  have he : S = Classical.arbitrary (Sylow p f.ker) := Subsingleton.elim _ _
  rw [he] at hS
  exact ⟨y,hS (mem_zpowers y),rfl⟩

end Periods
end

/-! ## The center of the complement and its p-group quotients -/

section
namespace Periods
open Subgroup

variable {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {f : G →* G}

lemma le_of_locals {A D : Subgroup G}
    (h : ∀ q : ℕ, ∀ [Fact q.Prime], ∃ Q : Sylow q A, (Q : Subgroup A).map A.subtype ≤ D) :
    A ≤ D := by
  have htop : D.subgroupOf A = ⊤ := by
    rw [← index_eq_one]
    by_contra hne
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨Q,hQ⟩ := h q
    have hle : (Q : Subgroup A) ≤ D.subgroupOf A := map_le_iff_le_comap.mp hQ
    exact Q.not_dvd_index (hd.trans (index_dvd_of_le hle))
  intro x hx
  exact mem_subgroupOf.mp (show (⟨x,hx⟩ : A) ∈ D.subgroupOf A by rw [htop]; exact mem_top _)

lemma Stable.local_center_kernel (h : Stable f) (P : Sylow p f.ker)
    (A : Subgroup f.range) (ha : IsPGroup p A) (hc : A ≤ center f.range)
    {z : f.range} (hz : z ∈ A)
    (hfix : z.val ∈ centralizer (localSylow f P : Set G)) : z = 1 := by
  have hZ : f.ker ≤ centralizer ({z.val} : Set G) := by
    apply le_of_locals
    intro q hq
    by_cases heq : p = q
    · subst q
      refine ⟨P,fun x hx => mem_centralizer_iff.mpr ?_⟩
      rintro _ rfl
      exact (mem_centralizer_iff.mp hfix x hx).symm
    let Q := Classical.arbitrary (Sylow q f.ker)
    obtain ⟨n,hn⟩ := h.bound
    have := h.local_characteristic Q
    have hh := centralizes_other_prime (Q.isPGroup.map f.ker.subtype)
      ((map_subtype_le (Q : Subgroup f.ker)).trans hn) heq (ha.map f.range.subtype)
    have hz' := hh (mem_map_of_mem f.range.subtype hz)
    refine ⟨Q,fun x hx => mem_centralizer_iff.mpr ?_⟩
    rintro _ rfl
    exact (mem_centralizer_iff.mp hz' x hx).symm
  have hr : f.range ≤ centralizer ({z.val} : Set G) := by
    intro x hx
    apply mem_centralizer_iff.mpr
    rintro _ rfl
    exact congrArg Subtype.val (mem_center_iff.mp (hc hz) (⟨x,hx⟩ : f.range)).symm
  have hm := sup_le hZ hr
  rw [h.split.sup_eq_top] at hm
  have hzx : z.val ∈ center G := mem_center_iff.mpr fun x =>
    (mem_centralizer_iff.mp (hm (mem_top x)) z.val rfl).symm
  have h1 := MonoidHom.mem_ker.mp (h.kills_center hzx)
  obtain ⟨z,⟨x,rfl⟩⟩ := z
  exact Subtype.ext ((h.idem x).symm.trans h1)

lemma Stable.central_quotient_injective (h : Stable f) (A : Subgroup f.range)
    (ha : IsPGroup p A) (hc : A ≤ center f.range) :
    Function.Injective ((QuotientGroup.mk' (pResidual p f.range)).comp A.subtype) := by
  let P := Classical.arbitrary (Sylow p f.ker)
  have := h.local_characteristic P
  obtain ⟨b,hb⟩ := h.local_action_factor P
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  apply Subtype.ext
  apply h.local_center_kernel P A ha hc x.property
  have hm : MulAut.conjNormal (H := localSylow f P) x.val.val = 1 := by
    rw [← hb,show (x.val : f.range ⧸ pResidual p f.range) = 1 from hx,map_one]
  apply mem_centralizer_iff.mpr; intro y hy
  have he : x.val.val * y * x.val.val⁻¹ = y :=
    congrArg (fun e : MulAut (localSylow f P) => (e ⟨y,hy⟩).val) hm
  exact (mul_inv_eq_iff_eq_mul.mp he).symm

end Periods
end

section
namespace Periods
open Subgroup

variable {G : Type} [Group G] [Finite G] {f : G →* G} {p : ℕ} [Fact p.Prime]

noncomputable abbrev support (f : G →* G) := (Nat.card f.ker).primeFactors

noncomputable def primeRest (p : ℕ) (f : G →* G) : Subgroup G :=
  ⨆ q : support f, ⨆ (_ : q.val ≠ p), primePart q.val f

omit [Finite G] in
lemma support_prime {f : G →* G} (q : support f) : Nat.Prime q.val :=
  Nat.prime_of_mem_primeFactors q.property

lemma primePart_bot (f : G →* G) (hp : p ∉ support f) :
    primePart p f = ⊥ := by
  by_contra h
  have := (primePart p f).nontrivial_iff_ne_bot.mpr h
  have hd := (primePart_isPGroup p f).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  exact hp (Nat.mem_primeFactors.mpr ⟨Fact.out,hd.trans (card_dvd_of_le (primePart_le p f)),
    Nat.card_pos.ne'⟩)

lemma Stable.rest_characteristic (p : ℕ) (h : Stable f) : (primeRest p f).Characteristic := by
  have hq (q : support f) : (primePart q.val f).Characteristic := by
    have : Fact q.val.Prime := ⟨support_prime q⟩
    exact h.primePart_characteristic
  unfold primeRest
  infer_instance

lemma Stable.prime_independent (h : Stable f) :
    iSupIndep (fun q : support f => primePart q.val f) := by
  let : ∀ q : support f, Fintype (primePart q.val f) := fun _ => Fintype.ofFinite _
  have : ∀ q : support f, Fact q.val.Prime := fun q => ⟨support_prime q⟩
  apply independent_of_coprime_order
  · intro i j hne
    have : i.val ≠ j.val := fun e => hne (Subtype.ext e)
    have hi := h.primePart_characteristic (p := i.val)
    have hj := h.primePart_characteristic (p := j.val)
    exact commute_of_normal_of_disjoint _ _ inferInstance inferInstance
      (IsPGroup.disjoint_of_ne _ _ this _ _ (primePart_isPGroup _ _) (primePart_isPGroup _ _))
  · intro i j hne
    have : i.val ≠ j.val := fun e => hne (Subtype.ext e)
    simpa using IsPGroup.coprime_card_of_ne _ _ this _ _
      (primePart_isPGroup i.val f) (primePart_isPGroup j.val f)

lemma Stable.prime_disjoint (h : Stable f) :
    Disjoint (primePart p f) (primeRest p f) := by
  by_cases hp : p ∈ support f
  · refine (h.prime_independent ⟨p,hp⟩).mono_right ?_
    exact iSup_le fun q => iSup_le fun hq =>
      le_iSup_of_le q (le_iSup (fun _ => primePart q.val f) (fun e => hq (congrArg Subtype.val e)))
  · rw [primePart_bot f hp]
    exact disjoint_bot_left

lemma Stable.prime_commute (h : Stable f) :
    ∀ x y, x ∈ primePart p f → y ∈ primeRest p f → Commute x y := by
  have := h.primePart_characteristic (p := p)
  have := h.rest_characteristic p
  exact commute_of_normal_of_disjoint _ _ inferInstance inferInstance h.prime_disjoint

omit [Finite G] in
lemma primeRest_le (p : ℕ) (f : G →* G) : primeRest p f ≤ f.ker :=
  iSup_le fun q => iSup_le fun _ => primePart_le q.val f

omit [Fact p.Prime] in
lemma primePart_le_primeRest {q : ℕ} [Fact q.Prime] (f : G →* G) (hne : q ≠ p) :
    primePart q f ≤ primeRest p f := by
  by_cases hq : q ∈ support f
  · exact le_iSup_of_le (⟨q,hq⟩ : support f) (le_iSup (fun _ => primePart q f) hne)
  · rw [primePart_bot f hq]
    exact bot_le

theorem prime_sup (p : ℕ) (f : G →* G) : primePart p f ⊔ primeRest p f = f.ker := by
  refine le_antisymm (sup_le (primePart_le p f) (primeRest_le p f)) ?_
  apply le_of_locals
  intro q hq
  refine ⟨Classical.arbitrary (Sylow q f.ker),?_⟩
  change primePart q f ≤ _
  by_cases e : q = p
  · subst q; exact le_sup_left
  · exact (primePart_le_primeRest f e).trans le_sup_right

lemma Stable.primePart_split (h : Stable f) :
    (primePart p f).IsComplement' (primeRest p f ⊔ f.range) := by
  have := h.rest_characteristic p
  have := h.primePart_characteristic (p := p)
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · apply disjoint_def.mpr
    intro x hx hx'
    obtain ⟨u,hu,s,hs,rfl⟩ := mem_sup_of_normal_left.mp hx'
    have hs' : s ∈ f.ker := by
      simpa only [inv_mul_cancel_left] using f.ker.mul_mem
        (f.ker.inv_mem (primeRest_le p f hu)) (primePart_le p f hx)
    have h1 := disjoint_def.mp h.split.disjoint hs' hs
    rw [h1,mul_one] at hx ⊢
    exact disjoint_def.mp h.prime_disjoint hx hu
  · have htop : primePart p f ⊔ (primeRest p f ⊔ f.range) = ⊤ := by
      rw [← sup_assoc,prime_sup,h.split.sup_eq_top]
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp
      (show x ∈ primePart p f ⊔ (primeRest p f ⊔ f.range) by rw [htop]; exact mem_top _)
    exact ⟨a,ha,b,hb,rfl⟩

lemma Stable.primePart_complement (h : Stable f) :
    ∃ S, (primePart p f).IsComplement' S := ⟨_,h.primePart_split⟩

end Periods
end

section
/-!
## The kernel of the actions on the center and the Frattini quotient

We write the Frattini subgroup as the intersection of the coatoms. For
the centralizer computation we use only those elements of the second
center which centralize this intersection. The elements implementing
the shears that we need all have this property.
-/

namespace KernelElem

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The intersection of the maximal subgroups of `G`. -/
def phi (G : Type*) [Group G] : Subgroup G :=
  ⨅ M : Subgroup G, ⨅ _ : IsCoatom M, M

lemma mem_phi {x : G} : x ∈ phi G ↔ ∀ M : Subgroup G, IsCoatom M → x ∈ M := by
  simp only [phi, mem_iInf]

/-- A subgroup of the second center. -/
def W (G : Type*) [Group G] : Subgroup G :=
  upperCentralSeries G 2 ⊓ centralizer (phi G : Set G)

lemma mem_W {x : G} : x ∈ W G ↔ (∀ y, ⁅x,y⁆ ∈ center G) ∧ x ∈ centralizer (phi G : Set G) := by
  unfold W
  rw [mem_inf, show 2 = 1 + 1 from rfl, mem_upperCentralSeries_succ_iff, upperCentralSeries_one]

lemma center_le_W : center G ≤ W G := by
  intro x hx
  refine mem_W.mpr ⟨fun y => ?_, center_le_centralizer _ hx⟩
  rw [commutatorElement_def, ← mem_center_iff.mp hx y, mul_inv_cancel_right, mul_inv_cancel]
  exact one_mem _

/-- All automorphisms fixing the center pointwise and inducing the identity
on the Frattini quotient are inner. -/
def Rigid (G : Type*) [Group G] : Prop :=
  ∀ a : MulAut G, (∀ x ∈ center G, a x = x) → (∀ x, a x * x⁻¹ ∈ phi G) →
    ∃ w, a = MulAut.conj w

/-- Realizing a central displacement by conjugation. -/
lemma Rigid.realize [Finite G] (h : Rigid G) (hz : center G ≤ phi G)
    (c : G →* center G) (hc : ∀ x ∈ phi G, c x = 1) :
    ∃ w ∈ W G, ∀ x, ⁅w,x⁆ = c x := by
  obtain ⟨a,ha⟩ := Shears.realize (le_refl (center G)) c (fun x hx => hc x (hz hx))
  obtain ⟨w,hw⟩ := h a.val a.property.1 (fun x => hz (a.property.2 x))
  have he : ∀ x, ⁅w,x⁆ = c x := by
    intro x
    rw [commutatorElement_def, ← MulAut.conj_apply, ← hw, ha]
  refine ⟨w,mem_W.mpr ⟨fun x => he x ▸ (c x).property, ?_⟩,he⟩
  apply mem_centralizer_iff.mpr
  intro y hy
  have hh := he y
  rw [hc y hy] at hh
  exact (commutatorElement_eq_one_iff_mul_comm.mp hh).symm

variable {p : ℕ} [Fact p.Prime] [Finite G]

lemma phi_normal (hp : IsPGroup p G) : (phi G).Normal := by
  have := hp.isNilpotent
  constructor
  intro x hx y
  apply mem_phi.mpr
  intro M hm
  have : M.Normal :=
    NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hm
  exact Normal.conj_mem _ (mem_phi.mp hx M hm) y

lemma W_normal (hp : IsPGroup p G) : (W G).Normal := by
  have := phi_normal hp
  unfold W
  infer_instance

/-- A shear supported on one central line detects every element outside
the Frattini subgroup. -/
lemma Rigid.detect (h : Rigid G) (hp : IsPGroup p G) (hz : center G ≤ phi G)
    (hex : ∀ x ∈ center G, x ^ p = 1) {x z : G} (hx : x ∉ phi G)
    (hz' : z ∈ center G) (hne : z ≠ 1) :
    ∃ w ∈ W G, ⁅w,x⁆ ≠ 1 ∧ ∀ y, ⁅w,y⁆ ∈ zpowers z := by
  have := hp.isNilpotent
  rw [mem_phi] at hx
  push Not at hx
  obtain ⟨M,hm,hxm⟩ := hx
  have : M.Normal :=
    NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hm
  have hm' : Nat.card (G ⧸ M) = p := (M.index_eq_card.symm.trans (hp.isCoatom_iff_index_eq_prime.mp hm))
  have hcard : Nat.card (zpowers z) = p :=
    (Nat.card_zpowers z).trans (orderOf_eq_prime (hex _ hz') hne)
  let e := mulEquivOfPrimeCardEq hm' hcard
  let i := inclusion (show zpowers z ≤ center G from zpowers_le.mpr hz')
  let c := i.comp (e.toMonoidHom.comp (QuotientGroup.mk' M))
  have hc (y : G) (hy : y ∈ phi G) : c y = 1 := by
    have hq : QuotientGroup.mk' M y = 1 := (QuotientGroup.eq_one_iff _).mpr (mem_phi.mp hy M hm)
    rw [show c y = i (e (QuotientGroup.mk' M y)) from rfl, hq, map_one, map_one]
  obtain ⟨w,hw,hcw⟩ := h.realize hz c hc
  refine ⟨w,hw,?_,fun y => ?_⟩
  · rw [hcw]
    intro hh
    apply hxm
    apply (QuotientGroup.eq_one_iff x).mp
    apply e.injective
    rw [map_one]
    exact Subtype.ext hh
  · rw [hcw]
    exact (e (QuotientGroup.mk' M y)).property

theorem Rigid.centralizer [Nontrivial G] (h : Rigid G) (hp : IsPGroup p G)
    (hz : center G ≤ phi G) (hex : ∀ x ∈ center G, x ^ p = 1) :
    Subgroup.centralizer (W G : Set G) = phi G := by
  apply le_antisymm
  · intro x hx
    by_contra he
    have := hp.center_nontrivial
    obtain ⟨z,hz1⟩ := exists_ne (1 : center G)
    obtain ⟨w,hw,hne,_⟩ := h.detect hp hz hex he z.property
      (fun h => hz1 (Subtype.ext h))
    exact hne (commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp hx w hw))
  · exact le_centralizer_iff.mpr inf_le_right

end KernelElem
end

section
/-!
## Outer automorphisms at the next vertex

The centralizer of the inner automorphisms is elementary abelian when
the center has exponent dividing p and lies in the Frattini subgroup.
Non-inner automorphisms acting trivially on the center and Frattini
quotient supply a nontrivial kernel on that centralizer.
-/
namespace NextOuter
open Subgroup CoreDisplacement KernelElem

abbrev inn (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj (G := G)).range

lemma nat_conj {G : Type*} [Group G] (a : MulAut G) (x : G) :
    MulAut.conj (a x) = a * MulAut.conj x * a⁻¹ := (Periods.conj_congr a x).symm

instance inn_normal (G : Type*) [Group G] : (inn G).Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ a
  exact ⟨a x,nat_conj a x⟩

abbrev Out (G : Type*) [Group G] := MulAut G ⧸ inn G
abbrev cen {Q : Type*} [Group Q] (I : Subgroup Q) := centralizer (I : Set Q)

variable {G Q : Type*} [Group G] [Group Q] {p : ℕ}

lemma displacement {a : MulAut G} (ha : a ∈ cen (inn G)) (x : G) :
    a x * x⁻¹ ∈ center G := by
  have hh := mem_centralizer_iff.mp ha (MulAut.conj x) ⟨x,rfl⟩
  have h : MulAut.conj (a x * x⁻¹) = 1 := by
    rw [map_mul, map_inv, nat_conj, ← hh, mul_inv_cancel_right, mul_inv_cancel]
  apply mem_center_iff.mpr
  intro y
  have hy := congrArg (fun b : MulAut G => b y) h
  simp only [MulAut.conj_apply,MulAut.one_apply] at hy
  exact (mul_inv_eq_iff_eq_mul.mp hy).symm

def delta {a : MulAut G} (ha : a ∈ cen (inn G)) : G →* center G where
  toFun x := ⟨_,displacement ha x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := by
    apply Subtype.ext
    change a (x*y) * (x*y)⁻¹ = a x * x⁻¹ * (a y * y⁻¹)
    rw [map_mul,mul_inv_rev, mul_assoc (a x) x⁻¹, mem_center_iff.mp (displacement ha y) x⁻¹]
    group

variable [Fact p.Prime] [Finite G]

open scoped IsMulCommutative

omit [Fact p.Prime] [Finite G] in
lemma phi_map {D : Type*} [Group D] (f : G →* D) (hs : Function.Surjective f) :
    phi G ≤ (phi D).comap f := by
  intro x hx
  exact mem_phi.mpr fun M hm => mem_phi.mp hx _ (isCoatom_comap_of_surjective hs hm)

omit [Finite G] in
lemma phi_killed {D : Type*} [Group D] [IsMulCommutative D] [Finite D]
    (_hp : IsPGroup p G) (he : ∀ d : D, d ^ p = 1) (f : G →* D) :
    phi G ≤ f.ker := by
  intro x hx
  by_contra h
  have hne : f x ≠ 1 := h
  let R := f.range
  let y := f.rangeRestrict x
  have hy : y ≠ 1 := fun h => hne (congrArg Subtype.val h)
  have hsep : ∃ M : Subgroup R, IsCoatom M ∧ y ∉ M := by
    have : IsMulCommutative R := inferInstance
    have hR : ∀ r : R, r ^ p = 1 := fun r => Subtype.ext (he _)
    obtain ⟨B,hb,hs⟩ := TowerRestrict.splitting hR (zpowers y)
    have hbt : B ≠ ⊤ := by
      intro h
      exact hy (disjoint_def.mp hb (mem_zpowers y) (by rw [h]; trivial))
    obtain ⟨M,hM,hle⟩ := (eq_top_or_exists_le_coatom B).resolve_left hbt
    exact ⟨M,hM,fun h => hM.1 (top_unique (hs ▸ sup_le (zpowers_le.mpr h) hle))⟩
  obtain ⟨M,hM,hyM⟩ := hsep
  exact hyM (mem_phi.mp hx (M.comap f.rangeRestrict)
    (isCoatom_comap_of_surjective f.rangeRestrict_surjective hM))

lemma delta_phi (hp : IsPGroup p G) (he : ∀ z ∈ center G, z ^ p = 1)
    {a : MulAut G} (ha : a ∈ cen (inn G)) :
    ∀ x ∈ phi G, a x = x := by
  intro x hx
  exact mul_inv_eq_one.mp (congrArg Subtype.val (MonoidHom.mem_ker.mp
    (phi_killed hp (fun z : center G => Subtype.ext (he _ z.property)) (delta ha) hx)))

lemma cen_elementary (hp : IsPGroup p G) (he : ∀ z ∈ center G, z ^ p = 1)
    (hz : center G ≤ phi G) : Elementary p (cen (inn G)) := by
  have h : CentralLift.Elementary p (center G) :=
    ⟨fun x _ _ hy => mem_center_iff.mp hy x, he⟩
  have hle : cen (inn G) ≤ CentralLift.axes (center G) := fun _ ha =>
    ⟨fun x hx => delta_phi hp he ha x (hz hx),displacement ha⟩
  have hh := CentralLift.axes_elementary h
  exact ⟨fun x hx y hy => hh.comm x (hle hx) y (hle hy),fun x hx => hh.power x (hle hx)⟩

def action (I : Subgroup Q) [I.Normal] : Q ⧸ I →* MulAut (cen I) :=
  QuotientGroup.lift I MulAut.conjNormal (by
    intro i hi
    rw [MonoidHom.mem_ker]
    apply MulEquiv.ext
    intro c
    apply Subtype.ext
    change i * c.val * i⁻¹ = c.val
    rw [mem_centralizer_iff.mp c.property i hi, mul_inv_cancel_right])

lemma nontrivial_kernel (hp : IsPGroup p G) (he : ∀ z ∈ center G, z ^ p = 1)
    (hn : ¬ Rigid G) : Nontrivial (action (inn G)).ker := by
  unfold Rigid at hn
  push Not at hn
  obtain ⟨a,hfix,hd,hn⟩ := hn
  have hk : (QuotientGroup.mk' (inn G)) a ∈ (action (inn G)).ker := by
    rw [MonoidHom.mem_ker]
    apply MulEquiv.ext
    intro c
    apply Subtype.ext
    change a * c.val * a⁻¹ = c.val
    rw [mul_inv_eq_iff_eq_mul]
    apply MulEquiv.ext
    intro x
    have h₁ := hfix _ (displacement c.property x)
    have h₂ := delta_phi hp he c.property _ (hd x)
    rw [map_mul,map_inv,mul_inv_eq_iff_eq_mul] at h₁ h₂
    rw [MulAut.mul_apply,MulAut.mul_apply,h₁,h₂]
    have hh := mem_center_iff.mp (displacement c.property x) (a x * x⁻¹)
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using
      congrArg (fun y => y * x) hh.symm
  refine ⟨⟨⟨_,hk⟩,1,fun h => ?_⟩⟩
  have hh : a ∈ inn G := (QuotientGroup.eq_one_iff a).mp (congrArg Subtype.val h)
  obtain ⟨x,hx⟩ := hh
  exact hn x hx.symm
end NextOuter
end

/-! ## Counting automorphisms obtained from crossed maps -/

section
namespace NextOuter

open Subgroup KernelElem TowerRestrict
open scoped IsMulCommutative

variable {Q : Type*} [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]
    {I : Subgroup Q} [I.Normal] [IsMulCommutative (cen I)]

omit [Finite Q] in
lemma realize_hom (f : Z (action I)) :
    ∃ d : Q →* Q, (∀ x, d x = (f.val x).val * x) ∧ ∀ x ∈ I, d x = x := by
  have h0 : f.val 1 = 1 := by
    have h := f.property 1 1
    simpa using h.symm
  have hd (x y : Q) : (f.val (↑(x * y) : Q ⧸ I)).val =
      (f.val x).val * (x * (f.val y).val * x⁻¹) := by
    rw [QuotientGroup.mk_mul, f.property]
    rfl
  let d : Q →* Q := {
    toFun x := (f.val x).val * x
    map_one' := by simp [h0]
    map_mul' x y := by rw [hd]; group }
  refine ⟨d,fun _ => rfl,fun x hx => ?_⟩
  change (f.val x).val * x = x
  rw [(QuotientGroup.eq_one_iff x).mpr hx,h0,coe_one,one_mul]

lemma realize (hf : (action I).ker ≤ phi (Q ⧸ I)) (f : Z (action I)) :
    ∃ d : MulAut Q, (∀ x, d x = (f.val x).val * x) ∧ ∀ x ∈ I, d x = x := by
  obtain ⟨d,hd,hi⟩ := realize_hom f
  let π := QuotientGroup.mk' I
  have hle : I ≤ d.range := fun x hx => ⟨x,hi x hx⟩
  have hsur : d.range = ⊤ := by
    have hs : d.range.map π = ⊤ := by
      by_contra h
      obtain ⟨M,hm,hl⟩ := (eq_top_or_exists_le_coatom _).resolve_left h
      apply hm.1
      apply top_unique
      intro x _
      obtain ⟨q,rfl⟩ := QuotientGroup.mk'_surjective I x
      have hq : π (d q) ∈ M := hl ⟨d q,⟨q,rfl⟩,rfl⟩
      rw [hd, map_mul] at hq
      have hker : π (f.val q).val ∈ (action I).ker := by
        rw [MonoidHom.mem_ker]
        apply MulEquiv.ext
        intro c
        apply Subtype.ext
        change (f.val q).val * c.val * (f.val q).val⁻¹ = c.val
        rw [show (f.val q).val * c.val = c.val * (f.val q).val from
          congrArg Subtype.val (mul_comm (f.val q) c),mul_inv_cancel_right]
      exact (M.mul_mem_cancel_left (mem_phi.mp (hf hker) M hm)).mp hq
    have hker : π.ker ≤ d.range := by rwa [show π.ker = I from QuotientGroup.ker_mk' _]
    rw [← comap_map_eq_self hker, hs,comap_top]
  have hb := Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp hsur)
  exact ⟨MulEquiv.ofBijective d ⟨hb,MonoidHom.range_eq_top.mp hsur⟩,hd,hi⟩

lemma z_count (hp : IsPGroup p Q) (he : ∀ c ∈ cen I, c ^ p = 1)
    (hk : Nontrivial (action I).ker) (hc : Nontrivial (cen I)) :
    Nat.card (cen I) ≤ Nat.card (Z (action I)) ∧
    (Nat.card (Z (action I)) ≤ Nat.card (cen I) → IsCyclic (action I).ker) := by
  let ρ := action I
  have he' : ∀ x : cen I, x ^ p = 1 := fun x => Subtype.ext (he _ x.property)
  have h := normal_bound (hp.to_quotient I) he' ρ ρ.ker
  let t : (ρ.ker →* cen I) → Z (ρ.comp ρ.ker.subtype) := fun f => ⟨f,by
    intro x y
    rw [map_mul, MonoidHom.comp_apply, Subgroup.subtype_apply,MonoidHom.mem_ker.mp x.property]
    rfl⟩
  have hin : Function.Injective t := fun _ _ ht => MonoidHom.ext fun x =>
    congrArg (fun f : Z (ρ.comp ρ.ker.subtype) => f.val x) ht
  have h' := (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective t hin)).trans h
  have heval := KernelCounting.evaluation ((hp.to_quotient I).to_subgroup ρ.ker) he'
  constructor
  · have hh := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ heval.1).trans h')
      (Nat.card_pos (α := cen I))
    by_contra! hlt
    exact (Nat.pow_lt_pow_left hlt (index_ne_zero_of_finite (H := ρ.ker))).not_ge hh
  · intro hle
    apply heval.2
    exact Nat.le_of_mul_le_mul_right
      (h'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))) (Nat.pow_pos Nat.card_pos)

lemma counting (hf : (action I).ker ≤ phi (Q ⧸ I)) :
    Nat.card (Q ⧸ cen I) * Nat.card (Z (action I)) ≤ Nat.card (MulAut Q) ∧
    (Nat.card (MulAut Q) ≤ Nat.card (Q ⧸ cen I) * Nat.card (Z (action I)) →
      ∀ r : Out Q, ∃ a : MulAut Q, ∃ f : Z (action I), QuotientGroup.mk' (inn Q) a = r ∧
        ∀ q : Q, a q = (f.val q).val * q) := by
  classical
  choose d hd hi using realize hf
  choose s hs using QuotientGroup.mk'_surjective (cen I)
  let b : (Q ⧸ cen I) × Z (action I) → MulAut Q :=
    fun t => MulAut.conj (s t.1) * d t.2
  have hbi : Function.Injective b := by
    rintro ⟨x,f⟩ ⟨y,g⟩ h
    change MulAut.conj (s x) * d f = MulAut.conj (s y) * d g at h
    have hh : (s x)⁻¹ * s y ∈ cen I := by
      apply mem_centralizer_iff.mpr
      intro i hI
      have h' := congrArg (fun a : MulAut Q => a i) h
      simp only [MulAut.mul_apply, hi _ i hI, MulAut.conj_apply] at h'
      calc
        _ = (s x)⁻¹ * (s x * i * (s x)⁻¹) * s y := by group
        _ = _ := by rw [h']; group
    have hx : x = y := (hs x).symm.trans ((QuotientGroup.eq.mpr hh).trans (hs y))
    subst y
    have he := mul_left_cancel h
    have : f = g := by
      apply Subtype.ext
      funext t
      obtain ⟨q,rfl⟩ := QuotientGroup.mk'_surjective I t
      have h' := congrArg (fun a : MulAut Q => a q) he
      rw [hd,hd] at h'
      exact Subtype.ext (mul_right_cancel h')
    rw [this]
  rw [← Nat.card_prod]
  have h := Nat.card_le_card_of_injective b hbi
  refine ⟨h,fun hl r => ?_⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (inn Q) r
  obtain ⟨⟨x,f⟩,rfl⟩ :=
    ((Nat.bijective_iff_injective_and_card b).mpr ⟨hbi,le_antisymm h hl⟩).2 a
  refine ⟨d f,f,?_,hd f⟩
  change _ = QuotientGroup.mk' _ (MulAut.conj (s x) * d f)
  have hx : QuotientGroup.mk' (inn Q) (MulAut.conj (s x)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
  rw [map_mul,hx,one_mul]

end NextOuter
end

/-! ## Composition modulo inner automorphisms -/

section
namespace TowerRestrict
open Subgroup
variable {G M : Type*} [Group G] [CommGroup M] [Finite G]
    {p : ℕ} [Fact p.Prime] {ρ : G →* MulAut M}

omit [Finite G] in
/-- If a generator has a power in a proper subgroup of a cyclic p-group, then p
divides the exponent of the power. -/
theorem cyclic_exponent (hp : IsPGroup p G) {H : Subgroup G} [H.Normal] (hf : H ≠ ⊤)
    {y : G} (hy : zpowers y = ⊤) {n : ℕ} (h : y ^ n ∈ H) : p ∣ n := by
  have hne : (y : G ⧸ H) ≠ 1 := by
    intro h'
    have hle := zpowers_le.mpr ((QuotientGroup.eq_one_iff _).mp h')
    rw [hy] at hle
    exact hf (top_unique hle)
  have hd := ((hp.to_quotient H).to_subgroup (zpowers (y : G ⧸ H))).card_eq_or_dvd
  rw [Nat.card_zpowers, orderOf_eq_one_iff] at hd
  exact (hd.resolve_left hne).trans (orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact h))

/-- The value on an element of the action kernel belongs to the image of 1−y
if y generates G and the action is nontrivial. -/
theorem cyclic_value (hp : IsPGroup p G) (he : ∀ m : M, m ^ p = 1)
    (hf : ρ.ker ≠ ⊤) {y : G} (hy : zpowers y = ⊤) (f : Z ρ) (x : G) (hx : x ∈ ρ.ker) :
    ∃ z : M, f.val x = z / ρ y z := by
  have hpow (n : ℕ) : ∃ z : M, f.val (y^n) = f.val y ^ n * (z / ρ y z) := by
    induction n with
    | zero => exact ⟨1,by simp [Z_one]⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨z / f.val (y^n),?_⟩
      rw [pow_succ',f.property _ _, pow_succ', map_div, div_div_div_comm, mul_assoc,
        ← mul_div_assoc, ← hz, div_div_cancel]
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ y).mp
    (mem_powers_iff_mem_zpowers.mpr (show x ∈ zpowers y by rw [hy]; exact mem_top _))
  obtain ⟨z,hz⟩ := hpow n
  obtain ⟨k,rfl⟩ := cyclic_exponent hp hf hy hx
  exact ⟨z,by rw [hz,pow_mul,he,one_pow,one_mul]⟩

/-- The crossed map f composed with an invariant projection into the central kernel
is principal when the acting group is cyclic. -/
theorem cyclic_correction (hp : IsPGroup p G) (he : ∀ m : M, m ^ p = 1)
    (hf : ρ.ker ≠ ⊤) (hcy : IsCyclic G)
    (κ : M →* G) (hk : ∀ m, κ m ∈ ρ.ker) (hc : ∀ m, κ m ∈ center G)
    (ht : ∀ x m, κ (ρ x m) = κ m) (f g : Z ρ) :
    ∃ z : M, ∀ x, f.val (κ (g.val x)) = z / ρ x z := by
  have hmul (a b : G) : f.val (κ (g.val (a*b))) =
      f.val (κ (g.val a)) * ρ a (f.val (κ (g.val b))) := by
    have h := f.property a (κ (g.val b))
    rw [mem_center_iff.mp (hc _) a, f.property _ _, MonoidHom.mem_ker.mp (hk _),
      MulAut.one_apply, mul_comm] at h
    rw [g.property _ _, map_mul, ht, f.property _ _, MonoidHom.mem_ker.mp (hk _),
      MulAut.one_apply, ← mul_left_cancel h]
  obtain ⟨y,hy⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcy
  obtain ⟨z,hz⟩ := cyclic_value hp he hf hy f (κ (g.val y)) (hk _)
  refine ⟨z,fun x => ?_⟩
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ y).mp
    (mem_powers_iff_mem_zpowers.mpr (show x ∈ zpowers y by rw [hy]; exact mem_top _))
  induction n with
  | zero => simp [Z_one]
  | succ n ih =>
    rw [pow_succ, hmul, ih, hz, map_mul, MulAut.mul_apply, map_div, div_mul_div_cancel]

end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup
open scoped IsMulCommutative
variable {G M : Type*} [Group G] [CommGroup M] [Finite G] [Finite M]
    {p : ℕ} [Fact p.Prime] {ρ : G →* MulAut M}

/-- For a noncyclic acting group the correction vanishes already at the level of
crossed maps, by the trace computation. -/
theorem noncyclic_correction (hp : IsPGroup p G) (he : ∀ m : M, m ^ p = 1)
    (hz : Nat.card (Z ρ) = Nat.card M) (hn : ¬ IsCyclic G) (hk : Nontrivial ρ.ker)
    (κ : M →* G) (hc : ∀ m, κ m ∈ center G)
    (ht : ∀ x m, κ (ρ x m) = κ m) (f g : Z ρ) :
    ∃ z : M, ∀ x, f.val (κ (g.val x)) = z / ρ x z := by
  obtain ⟨a,ha,hk',ho⟩ := centralPrime hp ρ hk
  let U := zpowers a
  have hu : U ≤ center G := zpowers_le.mpr ha
  have : U.Normal := normal_of_le_center hu
  have hcard : Nat.card U = p := (Nat.card_zpowers _).trans ho
  obtain ⟨u⟩ := fullShift_of_equality hp ρ a hk' ho he hz
  let := Fintype.ofFinite (G ⧸ U)
  obtain ⟨c,hc'⟩ := u.norm g
  let k := κ.codRestrict (center G) hc
  have hkt (x m) : k (ρ x m) = k m := Subtype.ext (ht x m)
  refine ⟨1, fun x => ?_⟩
  have h := permTrace U hu (fun x i => k (c.val x i)) (by
    intro a b i
    rw [c.property a b i, map_mul, hkt]) x
  have h1 := c.property 1 1 1
  simp only [one_mul,inv_one,QuotientGroup.mk_one,map_one,MulAut.one_apply] at h1
  rw [← map_prod, hc', noncyclic_power hp hn U hcard, mul_eq_left.mp h1.symm, map_one] at h
  have hm : κ (g.val x) = 1 := congrArg Subtype.val h
  rw [hm, Z_one, map_one, div_one]

omit [Finite M] in
/-- The central part of the action kernel contains all its elements killed by p. -/
theorem central_of_kernel (hp : IsPGroup p G) (hk : Nontrivial ρ.ker)
    (hcy : IsCyclic ρ.ker) {x : G} (hx : x ∈ ρ.ker) (he : x ^ p = 1) :
    x ∈ center G := by
  obtain ⟨a,ha,hk',ho⟩ := centralPrime hp ρ hk
  let S := (center G).subgroupOf ρ.ker
  have : Nontrivial S := by
    refine ⟨⟨⟨⟨a,hk'⟩,ha⟩,1,fun h => ?_⟩⟩
    have h1 : a = 1 := congrArg (fun s : S => s.val.val) h
    exact (Fact.out : p.Prime).ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr h1))
  let y : ρ.ker := ⟨x,hx⟩
  have hy : y ^ p = 1 := Subtype.ext he
  exact mem_subgroupOf.mp (CentralLift.mem_of_pow_eq_one (hp.to_subgroup _) S hy)

end TowerRestrict
end

section
namespace TowerRestrict
open Subgroup
open scoped IsMulCommutative
variable {Q R : Type*} [Group Q] [Group R] {I C : Subgroup Q} [I.Normal]
    [IsMulCommutative C] {ρ : Q ⧸ I →* MulAut C}

/-- A representative whose displacement is the inflation of f. -/
def Represents (a : MulAut Q) (f : Z ρ) : Prop :=
  ∀ q : Q, a q = (f.val q).val * q

/-- If the mixed term is principal, composing two representatives gives a
representative of the pointwise product after an inner correction. -/
theorem Represents.compose {a b : MulAut Q} {f g : Z ρ}
    (ha : Represents a f) (hb : Represents b g)
    (hρ : ∀ q : Q, ∀ c : C, (ρ q c).val = q * c.val * q⁻¹)
    (z : C) (hz : ∀ x, f.val ((g.val x).val : Q ⧸ I) = z / ρ x z) :
    Represents ((MulAut.conj z.val)⁻¹ * (a*b)) (f*g) := by
  intro q
  apply (MulAut.conj z.val).injective
  rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.apply_inv_self, hb, map_mul, ha, ha,
    MulAut.conj_apply]
  have h (x : Q ⧸ I) : f.val ((g.val x).val : Q ⧸ I) * g.val x * f.val x =
      z * (f*g).val x * (ρ x z)⁻¹ := by
    rw [hz, div_eq_mul_inv]
    change _ = z * (f.val x * g.val x) * (ρ x z)⁻¹
    ac_rfl
  have he := congrArg (fun c : C => c.val) (h q)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, hρ] at he
  rw [← mul_assoc,he]
  group
  rfl

variable {p : ℕ} [Fact p.Prime] [Finite Q]

theorem composition_correction (hp : IsPGroup p Q) (he : ∀ c ∈ C, c ^ p = (1 : Q))
    (hρ : ∀ q : Q, ∀ c : C, (ρ q c).val = q * c.val * q⁻¹)
    (hk : Nontrivial ρ.ker) (hcy : IsCyclic ρ.ker) (hf : ρ.ker ≠ ⊤)
    (hz : Nat.card (Z ρ) = Nat.card C) (f g : Z ρ) :
    ∃ z : C, ∀ x, f.val ((g.val x).val : Q ⧸ I) = z / ρ x z := by
  let κ := (QuotientGroup.mk' I).comp C.subtype
  have he' (c : C) : c ^ p = 1 := Subtype.ext (he _ c.property)
  have hκ (c : C) : κ c ∈ ρ.ker := by
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro d
    apply Subtype.ext
    change (ρ c.val d).val = d.val
    have hcd : c.val * d.val = d.val * c.val := congrArg Subtype.val (mul_comm c d)
    rw [hρ,hcd,mul_inv_cancel_right]
  have hc (c : C) : κ c ∈ center (Q ⧸ I) :=
    central_of_kernel (hp.to_quotient I) hk hcy (hκ c) (by rw [← map_pow,he',map_one])
  have ht (x c) : κ (ρ x c) = κ c := by
    refine QuotientGroup.induction_on x fun q => ?_
    change ((ρ q c).val : Q ⧸ I) = (c.val : Q ⧸ I)
    rw [hρ, QuotientGroup.mk_mul,QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      show (q : Q ⧸ I) * c.val = (c.val : Q ⧸ I) * q from mem_center_iff.mp (hc c) _,
      mul_inv_cancel_right]
  by_cases h : IsCyclic (Q ⧸ I)
  · exact cyclic_correction (hp.to_quotient I) he' hf h κ hκ hc ht f g
  · exact noncyclic_correction (hp.to_quotient I) he' hz h hk κ hc ht f g

/-- If all outer classes are represented by crossed displacements, their composition
modulo inner automorphisms is induced by pointwise multiplication of crossed maps. -/
theorem out_elementary (hp : IsPGroup p Q) (I C : Subgroup Q) [I.Normal]
    [IsMulCommutative C] (he : ∀ c ∈ C, c ^ p = (1 : Q))
    (ρ : Q ⧸ I →* MulAut C)
    (hρ : ∀ q : Q, ∀ c : C, (ρ q c).val = q * c.val * q⁻¹)
    (hk : Nontrivial ρ.ker) (hcy : IsCyclic ρ.ker) (hf : ρ.ker ≠ ⊤)
    (hc : Nat.card (Z ρ) = Nat.card C)
    (A : MulAut Q →* R) (hi : ∀ q, A (MulAut.conj q) = 1)
    (hd : ∀ r : R, ∃ (a : MulAut Q) (f : Z ρ), A a = r ∧ ∀ q : Q, a q = (f.val q).val * q) :
    CoreDisplacement.Elementary p (⊤ : Subgroup R) := by
  have hmul {a b : MulAut Q} {f g : Z ρ} (ha : Represents a f) (hb : Represents b g) :
      ∃ c : MulAut Q, A c = A a * A b ∧ Represents c (f * g) := by
    obtain ⟨z,hz⟩ := composition_correction hp he hρ hk hcy hf hc f g
    exact ⟨_,by rw [map_mul,map_inv,hi,inv_one,one_mul,map_mul],ha.compose hb hρ z hz⟩
  have huniq {a b : MulAut Q} {f : Z ρ} (ha : Represents a f) (hb : Represents b f) :
      a = b := MulEquiv.ext fun q => (ha q).trans (hb q).symm
  constructor
  · intro x _ y _
    obtain ⟨a,f,rfl,ha⟩ := hd x
    obtain ⟨b,g,rfl,hb⟩ := hd y
    obtain ⟨c,hc,he⟩ := hmul (f := f) (g := g) ha hb
    obtain ⟨d,hd,hd'⟩ := hmul (f := g) (g := f) hb ha
    rw [mul_comm] at hd'
    exact hc.symm.trans ((congrArg A (huniq he hd')).trans hd)
  · intro x _
    obtain ⟨a,f,rfl,ha⟩ := hd x
    have h1 : Represents (1 : MulAut Q) (1 : Z ρ) := by
      intro q
      change q = 1 * q
      rw [one_mul]
    have hpow (n : ℕ) : ∃ b, A b = A a ^ n ∧ Represents b (f ^ n) := by
      induction n with
      | zero => exact ⟨1, by simp, by rw [pow_zero]; exact h1⟩
      | succ n ih =>
        obtain ⟨b,hb,hb'⟩ := ih
        rw [pow_succ,pow_succ,← hb]
        exact hmul hb' ha
    obtain ⟨b,hb,hb'⟩ := hpow p
    have hf : f ^ p = 1 := by
      apply Subtype.ext
      funext x
      exact Subtype.ext (he _ (f.val x).property)
    rw [hf] at hb'
    rw [← hb,huniq hb' h1,map_one]
end TowerRestrict
end

section
namespace NextOuter
open Subgroup KernelElem TowerRestrict CoreDisplacement
open scoped IsMulCommutative

variable {Q : Type*} [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]
    {I : Subgroup Q} [I.Normal]

lemma phi_ne_top [Nontrivial Q] : phi Q ≠ ⊤ := by
  obtain ⟨M,hM,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup Q)).resolve_left bot_ne_top
  intro h
  exact hM.1 (top_unique (fun x hx => mem_phi.mp (show x ∈ phi Q by rw [h]; trivial) M hM))

lemma phi_case (hp : IsPGroup p Q) (he : Elementary p (cen I))
    (hk : Nontrivial (action I).ker) (hf : (action I).ker ≤ phi (Q ⧸ I)) :
    Nat.card Q ≤ Nat.card (MulAut Q) ∧ (Nat.card (MulAut Q) ≤ Nat.card Q →
      Elementary p (⊤ : Subgroup (Out Q))) := by
  have : IsMulCommutative (cen I) := isMulCommutative_iff.mpr fun a b =>
    Subtype.ext (he.comm _ a.property _ b.property)
  have : Nontrivial (Q ⧸ I) := ((action I).ker).subtype_injective.nontrivial
  have : Nontrivial Q := (QuotientGroup.mk'_surjective I).nontrivial
  have := hp.center_nontrivial
  have hc : Nontrivial (cen I) := (inclusion_injective (center_le_centralizer _)).nontrivial
  obtain ⟨hl,hcy⟩ := z_count hp he.power hk hc
  obtain ⟨h₁,h₂⟩ := counting hf
  have hb := (Nat.mul_le_mul_left (Nat.card (Q ⧸ cen I)) hl).trans h₁
  rw [← card_eq_card_quotient_mul_card_subgroup] at hb
  refine ⟨hb,fun hl' => ?_⟩
  have hu := hl'
  rw [card_eq_card_quotient_mul_card_subgroup (cen I)] at hu
  have hle := Nat.le_of_mul_le_mul_left (h₁.trans hu) Nat.card_pos
  refine out_elementary hp I (cen I) he.power (action I) (fun _ _ => rfl) hk (hcy hle)
    (fun h => phi_ne_top (top_unique (h ▸ hf))) (le_antisymm hle hl)
    (QuotientGroup.mk' (inn Q)) (fun q => (QuotientGroup.eq_one_iff _).mpr ⟨q,rfl⟩)
    (h₂ (hu.trans (Nat.mul_le_mul_left _ hl)))

lemma proper_inn [Nontrivial Q] (hp : IsPGroup p Q)
    (hs : Nat.card Q ≤ Nat.card (MulAut Q)) : inn Q ≠ ⊤ := by
  intro h
  have hsur : Function.Surjective (MulAut.conj : Q →* MulAut Q) :=
    MonoidHom.range_eq_top.mp h
  have hi := ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨hsur,le_antisymm hs (Nat.card_le_card_of_surjective _ hsur)⟩).1
  have := hp.center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1 : center Q)
  have ht : MulAut.conj z.val = 1 :=
    Periods.inner_center (MulEquiv.refl _) z.property
  exact hz (Subtype.ext (hi (ht.trans (map_one _).symm)))

lemma no_central_exhaustion [Nontrivial Q] (hp : IsPGroup p Q)
    (he : Elementary p (cen (inn Q))) (hs : Nat.card Q ≤ Nat.card (MulAut Q))
    (hz : center (MulAut Q) ≤ phi (MulAut Q))
    (hh : ∀ r : Out Q, ∃ a ∈ cen (inn Q), QuotientGroup.mk' (inn Q) a = r) : False := by
  obtain ⟨M,hM,hl⟩ := (eq_top_or_exists_le_coatom _).resolve_left (proper_inn hp hs)
  have decomp (a : MulAut Q) : ∃ b ∈ cen (inn Q), b⁻¹ * a ∈ inn Q := by
    obtain ⟨b,hb,h⟩ := hh (QuotientGroup.mk' (inn Q) a)
    exact ⟨b,hb,QuotientGroup.eq.mp h⟩
  have hc : cen (inn Q) ≤ center (MulAut Q) := by
    intro c h
    apply mem_center_iff.mpr
    intro a
    obtain ⟨b,hb,hba⟩ := decomp a
    have hu : Commute (b⁻¹ * a) c := mem_centralizer_iff.mp h _ hba
    simpa only [mul_inv_cancel_left] using ((he.comm b hb c h).mul_left hu).eq
  apply hM.1
  apply top_unique
  intro a _
  obtain ⟨b,hb,hba⟩ := decomp a
  simpa only [mul_inv_cancel_left] using M.mul_mem (mem_phi.mp (hz (hc hb)) M hM) (hl hba)

lemma phi_elementary (hp : IsPGroup p Q) (he : Elementary p (⊤ : Subgroup Q)) :
    phi Q = ⊥ := by
  have : IsMulCommutative Q := isMulCommutative_iff.mpr fun a b =>
    he.comm a (mem_top _) b (mem_top _)
  have h := phi_killed hp (fun x => he.power x (mem_top _)) (MonoidHom.id Q)
  exact eq_bot_iff.mpr fun _ hx => mem_bot.mpr (h hx)

end NextOuter
end

/-! ## Characters outside the Frattini subgroup -/

section
namespace NextOuter
open Subgroup KernelElem
variable {Q : Type*} [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]

theorem card_inn_mul_center (Q : Type*) [Group Q] :
    Nat.card (inn Q) * Nat.card (center Q) = Nat.card Q := by
  have hk : (MulAut.conj (G := Q)).ker = center Q := by
    ext x
    rw [MonoidHom.mem_ker, mem_center_iff]
    constructor
    · intro h y
      have hm : x * y * x⁻¹ = y := congrArg (fun a : MulAut Q => a y) h
      exact (mul_inv_eq_iff_eq_mul.mp hm).symm
    · intro h
      apply MulEquiv.ext
      intro y
      rw [MulAut.conj_apply, ← h,mul_inv_cancel_right]
      rfl
  unfold inn
  rw [← hk, ← index_ker, index_mul_card]

/-- A prescribed central displacement on a lift of an element outside the Frattini
subgroup can be realized by a central automorphism fixing I pointwise. -/
theorem shear_outside (hp : IsPGroup p Q) (I : Subgroup Q) [I.Normal]
    (he : ∀ z ∈ center Q, z ^ p = 1) (hz : center Q ≤ phi Q)
    (x : Q) (hx : (x : Q ⧸ I) ∉ phi (Q ⧸ I)) (z : center Q) :
    ∃ a ∈ cen (inn Q), (∀ i ∈ I, a i = i) ∧ a x * x⁻¹ = z.val := by
  rw [mem_phi] at hx
  push Not at hx
  obtain ⟨M,hM,hx⟩ := hx
  let H := M.comap (QuotientGroup.mk' I)
  have hH : IsCoatom H := isCoatom_comap_of_surjective (QuotientGroup.mk'_surjective I) hM
  have := hp.isNilpotent
  have : H.Normal :=
    NormalizerCondition.normal_of_coatom H Group.normalizerCondition_of_isNilpotent hH
  have hcard : Nat.card (Q ⧸ H) = p :=
    H.index_eq_card.symm.trans (hp.isCoatom_iff_index_eq_prime.mp hH)
  let y := (QuotientGroup.mk' H) x
  have hne : y ≠ 1 := fun h => hx ((QuotientGroup.eq_one_iff (N := H) x).mp h)
  have ho : orderOf y = p := orderOf_eq_prime (by rw [← hcard]; exact pow_card_eq_one') hne
  have hg (w : Q ⧸ H) : w ∈ zpowers y := by
    rw [show zpowers y = ⊤ by rw [← card_eq_iff_eq_top, Nat.card_zpowers, ho, hcard]]
    exact mem_top _
  have hd : orderOf z ∣ orderOf y := by
    rw [ho]
    exact orderOf_dvd_of_pow_eq_one (Subtype.ext (he _ z.property))
  let c := (monoidHomOfForallMemZpowers hg hd).comp (QuotientGroup.mk' H)
  have hc (w : Q) (hw : w ∈ H) : c w = 1 := by
    dsimp only [c,MonoidHom.comp_apply]
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hw,map_one]
  obtain ⟨a,ha⟩ := Shears.realize (le_refl (center Q)) c
    (fun w hw => hc _ (mem_phi.mp (hz hw) _ hH))
  refine ⟨a.val,mem_centralizer_iff.mpr ?_,?_,(ha x).trans ?_⟩
  · rintro _ ⟨q,rfl⟩
    exact Shears.central_commute le_rfl q a.val a.property
  · intro i hi
    have h : i ∈ H := by
      change (i : Q ⧸ I) ∈ M
      rw [(QuotientGroup.eq_one_iff _).mpr hi]
      exact M.one_mem
    apply mul_inv_eq_one.mp
    rw [ha,hc _ h,coe_one]
  · exact congrArg Subtype.val (monoidHomOfForallMemZpowers_apply_gen hg hd)

/-- Distinct values of the chosen central displacement represent distinct outer
classes, as an inner automorphism fixing I pointwise acts trivially on x. -/
theorem counting_outside (hp : IsPGroup p Q) (I : Subgroup Q) [I.Normal]
    (he : ∀ z ∈ center Q, z ^ p = 1) (hz : center Q ≤ phi Q)
    (hf : ¬ (action I).ker ≤ phi (Q ⧸ I)) :
    Nat.card Q ≤ Nat.card (MulAut Q) ∧ (Nat.card (MulAut Q) ≤ Nat.card Q →
      ∀ r : Out Q, ∃ a ∈ cen (inn Q), QuotientGroup.mk' (inn Q) a = r) := by
  obtain ⟨y,hy,hy'⟩ := not_le_iff_exists_mem_notMem.mp hf
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  choose d hd hi hx using shear_outside hp I he hz x hy'
  let b : center Q → Out Q := fun z => (QuotientGroup.mk' (inn Q)) (d z)
  have hb : Function.Injective b := by
    intro z w hw
    obtain ⟨q,hq⟩ := QuotientGroup.eq.mp hw
    have h : d z * MulAut.conj q = d w := by rw [hq,mul_inv_cancel_left]
    have hc : q ∈ cen I := by
      apply mem_centralizer_iff.mpr
      intro i hm
      have h' := congrArg (fun a : MulAut Q => a i) h
      rw [MulAut.mul_apply,MulAut.conj_apply,hi w i hm] at h'
      exact (mul_inv_eq_iff_eq_mul.mp ((d z).injective (h'.trans (hi z i hm).symm))).symm
    have hqx : x * q * x⁻¹ = q :=
      congrArg (fun a : MulAut (cen I) => (a ⟨q,hc⟩).val) (MonoidHom.mem_ker.mp hy)
    have h' := congrArg (fun a : MulAut Q => a x) h
    rw [MulAut.mul_apply,MulAut.conj_apply,← mul_inv_eq_iff_eq_mul.mp hqx,mul_inv_cancel_right] at h'
    apply Subtype.ext
    rw [← hx z, ← hx w, h']
  have hcard := card_inn_mul_center Q
  have hcard' : Nat.card (inn Q) * Nat.card (Out Q) = Nat.card (MulAut Q) := by
    rw [← index_eq_card,card_mul_index]
  rw [← hcard, ← hcard']
  refine ⟨Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective b hb),fun h r => ?_⟩
  obtain ⟨z,rfl⟩ := (hb.bijective_of_nat_card_le (Nat.le_of_mul_le_mul_left h Nat.card_pos)).2 r
  exact ⟨d z,hd z,rfl⟩

end NextOuter
end

/-! ## A central direct factor of prime order -/

section
namespace NextOuter
open Subgroup KernelElem
variable {G R A D : Type*} [Group G] [Group R] [Group A] [Group D]
    {p : ℕ} [Fact p.Prime]

lemma separate_factor [Finite G] (hp : IsPGroup p G) (he : ∀ z ∈ center G, z ^ p = 1)
    (hf : ¬ center G ≤ phi G) :
    ∃ R A : Subgroup G, Nat.card A = p ∧ Nonempty (G ≃* R × A) := by
  obtain ⟨x,hx,hf⟩ := not_le_iff_exists_mem_notMem.mp hf
  rw [mem_phi] at hf
  push Not at hf
  obtain ⟨M,hM,hxM⟩ := hf
  have hx' : x ≠ 1 := fun h => hxM (h.symm ▸ M.one_mem)
  let L := zpowers x
  have hle : L ≤ center G := zpowers_le.mpr hx
  have hc : Nat.card L = p := (Nat.card_zpowers _).trans (orderOf_eq_prime (he _ hx) hx')
  have : Fact (Nat.card L).Prime := ⟨hc.symm ▸ Fact.out⟩
  have hd : Disjoint M L := by
    have hh : M.subgroupOf L = ⊥ := by
      apply (eq_bot_or_eq_top_of_prime_card _).resolve_right
      intro h
      exact hxM (mem_subgroupOf.mp (show (⟨x,mem_zpowers x⟩ : L) ∈ M.subgroupOf L by
        rw [h]; trivial))
    intro N hN hN' y hy
    have h : (⟨y,hN' hy⟩ : L) ∈ M.subgroupOf L := hN hy
    rw [hh,mem_bot] at h
    exact mem_bot.mpr (congrArg Subtype.val h)
  let t : M × L →* G := {
    toFun a := a.1.val * a.2.val
    map_one' := one_mul _
    map_mul' := by
      rintro ⟨a,b⟩ ⟨x,y⟩
      change a.val * x.val * (b.val * y.val) = a.val * b.val * (x.val * y.val)
      rw [← mul_assoc, mul_assoc a.val x.val,mem_center_iff.mp (hle b.property) x.val,
        ← mul_assoc,mul_assoc] }
  have ht : Function.Injective t := by
    apply (injective_iff_map_eq_one _).mpr
    rintro ⟨a,b⟩ hab
    have e : a.val = b.val⁻¹ := eq_inv_of_mul_eq_one_left hab
    have ha := disjoint_def.mp hd a.property (e ▸ L.inv_mem b.property)
    have hb : b.val = 1 := by
      change a.val * b.val = 1 at hab
      rwa [ha,one_mul] at hab
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have := hp.isNilpotent
  have hcard : Nat.card (M × L) = Nat.card G := by
    rw [Nat.card_prod,hc,mul_comm,← hp.isCoatom_iff_index_eq_prime.mp hM,index_mul_card]
  exact ⟨M,L,hc,⟨(MulEquiv.ofBijective t
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨ht,hcard⟩)).symm⟩⟩

omit [Fact p.Prime] in
lemma aut_factor (R : Type*) [Group R] (hq : IsPGroup p (MulAut (R × D))) :
    IsPGroup p (MulAut D) := by
  let i : MulAut D →* MulAut (R × D) := {
    toFun a := (MulEquiv.refl R).prodCongr a
    map_one' := rfl
    map_mul' _ _ := rfl }
  apply hq.of_injective i
  intro a b h
  exact MulEquiv.ext fun y => congrArg (fun t : MulAut (R × D) => (t (1,y)).2) h

lemma forbid_double [Finite A] (ha : Nat.card A = p)
    (hq : IsPGroup p (MulAut (A × A))) : False := by
  have := isCyclic_of_prime_card ha
  have hdiv : p ∣ Nat.card (A × A) := by rw [Nat.card_prod,ha]; exact dvd_mul_right _ _
  obtain ⟨x,hx,hne⟩ := hq.exists_fixed_point_of_prime_dvd_card_of_fixed_point (A × A)
    hdiv (a := 1) (MulAction.mem_fixedPoints.mpr (fun a => map_one a))
  have hcom : IsMulCommutative A := inferInstance
  let b : MulAut (A × A) := {
    toFun x := (x.1 * x.2,x.2)
    invFun x := (x.1 * x.2⁻¹,x.2)
    left_inv := fun _ => Prod.ext (mul_inv_cancel_right _ _) rfl
    right_inv := fun _ => Prod.ext (inv_mul_cancel_right _ _) rfl
    map_mul' := by
      intro x y
      refine Prod.ext ?_ rfl
      change x.1 * y.1 * (x.2 * y.2) = x.1 * x.2 * (y.1 * y.2)
      rw [← mul_assoc,mul_assoc x.1 y.1,show y.1 * x.2 = x.2 * y.1 from
        (isMulCommutative_iff.mp hcom _ _),← mul_assoc,mul_assoc] }
  have h₁ : x.1 * x.2 = x.1 := congrArg Prod.fst (MulAction.mem_fixedPoints.mp hx b)
  have h₂ : x.2 = x.1 := congrArg Prod.fst
    (MulAction.mem_fixedPoints.mp hx (MulEquiv.prodComm : MulAut (A × A)))
  have h : x.2 = 1 := mul_left_cancel (h₁.trans (mul_one _).symm)
  exact hne (Prod.ext (h.symm.trans h₂) h.symm)

lemma no_second_factor [Finite R] [Finite A] (hp : IsPGroup p R) (ha : Nat.card A = p)
    (he : ∀ z ∈ center R, z ^ p = 1) (hq : IsPGroup p (MulAut (R × A))) :
    center R ≤ phi R := by
  by_contra h
  obtain ⟨M,L,hl,⟨e⟩⟩ := separate_factor hp he h
  let g := e.trans ((MulEquiv.refl M).prodCongr (mulEquivOfPrimeCardEq hl ha))
  let t := (g.prodCongr (MulEquiv.refl A)).trans MulEquiv.prodAssoc
  exact forbid_double ha (aut_factor M (hq.of_equiv (MulAut.congr t)))

end NextOuter
end

section
namespace NextOuter
open Subgroup KernelElem
variable {R A : Type*} [Group R] [Group A]

def upMap (t : A →* center R) : MulAut (R × A) where
  toFun x := ((t x.2).val * x.1,x.2)
  invFun x := ((t x.2).val⁻¹ * x.1,x.2)
  left_inv x := Prod.ext (inv_mul_cancel_left _ _) rfl
  right_inv x := Prod.ext (mul_inv_cancel_left _ _) rfl
  map_mul' x y := by
    refine Prod.ext ?_ rfl
    change (t (x.2 * y.2)).val * (x.1 * y.1) = (t x.2).val * x.1 * ((t y.2).val * y.1)
    rw [map_mul,coe_mul, ← mul_assoc, mul_assoc _ _ x.1,
      ← mem_center_iff.mp (t y.2).property x.1, ← mul_assoc, mul_assoc]

def downMap [IsMulCommutative A] (u : R →* A) : MulAut (R × A) where
  toFun x := (x.1,u x.1 * x.2)
  invFun x := (x.1,(u x.1)⁻¹ * x.2)
  left_inv x := Prod.ext rfl (inv_mul_cancel_left _ _)
  right_inv x := Prod.ext rfl (mul_inv_cancel_left _ _)
  map_mul' x y := by
    refine Prod.ext rfl ?_
    change u (x.1 * y.1) * (x.2 * y.2) = u x.1 * x.2 * (u y.1 * y.2)
    rw [map_mul, ← mul_assoc, mul_assoc _ _ x.2,
      isMulCommutative_iff.mp (inferInstance : IsMulCommutative A) (u y.1) x.2, ← mul_assoc, mul_assoc]

lemma product_count [Finite R] [Finite A] [IsMulCommutative A] :
    Nat.card (A →* center R) * Nat.card (inn R) * Nat.card (R →* A) ≤
    Nat.card (MulAut (R × A)) := by
  let m : ((A →* center R) × inn R) × (R →* A) → MulAut (R × A) :=
    fun a => downMap a.2 * ((a.1.2.val.prodCongr (MulEquiv.refl A)) * upMap a.1.1)
  rw [← Nat.card_prod, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective m
  rintro ⟨⟨t,b⟩,u⟩ ⟨⟨s,c⟩,v⟩ h
  have hb : b = c := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro r
    have h1 := congrArg (fun d : MulAut (R × A) => (d (r,1)).1) h
    change b.val ((t 1).val * r) = c.val ((s 1).val * r) at h1
    simpa using h1
  subst c
  have ht : t = s := by
    apply MonoidHom.ext
    intro z
    have h1 := congrArg (fun d : MulAut (R × A) => (d (1,z)).1) h
    change b.val ((t z).val * 1) = b.val ((s z).val * 1) at h1
    exact Subtype.ext (mul_right_cancel (b.val.injective h1))
  subst s
  have hu : u = v := by
    apply MonoidHom.ext
    intro r
    obtain ⟨x,rfl⟩ := b.val.surjective r
    have h1 := congrArg (fun d : MulAut (R × A) => (d (x,1)).2) h
    change u (b.val ((t 1).val * x)) * 1 = v (b.val ((t 1).val * x)) * 1 at h1
    simpa using h1
  rw [hu]

end NextOuter
end

section
namespace NextOuter
open Subgroup KernelElem
variable {R A : Type*} [Group R] [Group A] {p : ℕ} [Fact p.Prime] [Finite R] [Finite A]

lemma more_maps (hp : IsPGroup p R) (ha : Nat.card A = p) (hc : ¬ IsCyclic R) :
    p < Nat.card (R →* A) := by
  have : Nontrivial R := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    exact hc isCyclic_of_subsingleton
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (ha.symm ▸ (Fact.out : p.Prime).one_lt)
  have he : ∀ a : A, a ^ p = 1 := fun a => by rw [← ha,pow_card_eq_one']
  rw [← ha]
  exact lt_of_not_ge fun h => hc ((KernelCounting.evaluation hp he).2 h)

lemma direct_strict (hp : IsPGroup p R) (ha : Nat.card A = p) (hc : ¬ IsCyclic R)
    (he : ∀ z ∈ center R, z ^ p = 1) : Nat.card (R × A) < Nat.card (MulAut (R × A)) := by
  have : Nontrivial R := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    exact hc isCyclic_of_subsingleton
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (ha.symm ▸ (Fact.out : p.Prime).one_lt)
  have := hp.center_nontrivial
  have hpa : IsPGroup p A := IsPGroup.of_card (n := 1) (ha.trans (pow_one _).symm)
  have := isCyclic_of_prime_card ha
  have hm := (KernelCounting.evaluation (A := center R) hpa
    (fun z => Subtype.ext (he _ z.property))).1
  refine lt_of_lt_of_le ?_ (product_count (R := R) (A := A))
  rw [Nat.card_prod,ha]
  have hle : Nat.card R ≤ Nat.card (A →* center R) * Nat.card (inn R) := by
    rw [mul_comm, ← card_inn_mul_center R]
    exact Nat.mul_le_mul_left _ hm
  exact (Nat.mul_lt_mul_of_pos_left (more_maps hp ha hc) Nat.card_pos).trans_le
    (Nat.mul_le_mul_right _ hle)
end NextOuter
end

section
namespace NextOuter
open Subgroup KernelElem
variable {R G A : Type*} [Group R] [Group G] [Group A] {p : ℕ} [Fact p.Prime]

lemma prime_aut [Finite G] [Nontrivial (MulAut G)] (hg : Nat.card G = p)
    (hq : IsPGroup p (MulAut G)) : False := by
  obtain ⟨x,hx,hne⟩ := hq.exists_fixed_point_of_prime_dvd_card_of_fixed_point G
    (dvd_of_eq hg.symm) (a := 1) (MulAction.mem_fixedPoints.mpr (fun a => map_one a))
  have hpow : x ^ p = 1 := by rw [← hg,pow_card_eq_one']
  have hgen : zpowers x = ⊤ :=
    (card_eq_iff_eq_top _).mp ((Nat.card_zpowers x).trans ((orderOf_eq_prime hpow hne.symm).trans hg.symm))
  obtain ⟨a,ha⟩ := exists_ne (1 : MulAut G)
  apply ha
  apply MulEquiv.ext
  intro y
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp (show y ∈ zpowers x by rw [hgen]; trivial)
  rw [map_zpow,show a x = x from MulAction.mem_fixedPoints.mp hx a,MulAut.one_apply]

omit [Fact p.Prime] in
lemma center_transport (e : G ≃* R) (he : ∀ z ∈ center G, z ^ p = 1) :
    ∀ z ∈ center R, z ^ p = 1 := by
  intro z hz
  apply e.symm.injective
  rw [map_pow, map_one]
  exact he _ (Periods.center_transfer e.symm hz)

omit [Fact p.Prime] in
lemma center_phi_transport (e : G ≃* R) (he : center G ≤ phi G) : center R ≤ phi R := by
  intro z hz
  have ht := phi_map e.toMonoidHom e.surjective (he (Periods.center_transfer e.symm hz))
  change e (e.symm z) ∈ phi R at ht
  rwa [e.apply_symm_apply] at ht

lemma separate [Finite G] [Nontrivial (MulAut G)] (hp : IsPGroup p G)
    (hq : IsPGroup p (MulAut G)) (he : ∀ z ∈ center G, z ^ p = 1)
    (hf : ¬ center G ≤ phi G) :
    ∃ R A : Subgroup G, ∃ _ : G ≃* R × A,
      IsPGroup p R ∧ Nat.card A = p ∧ ¬ IsCyclic R ∧ center R ≤ phi R ∧
        ∀ z ∈ center R, z ^ p = 1 := by
  obtain ⟨R,A,ha,⟨e⟩⟩ := separate_factor hp he hf
  have heR : ∀ z ∈ center R, z ^ p = 1 := by
    intro z hz
    have hz' : (z,(1 : A)) ∈ center (R × A) := by
      rw [Subgroup.center_prod]; exact ⟨hz,one_mem _⟩
    exact congrArg Prod.fst (center_transport e he _ hz')
  have hfR := no_second_factor (hp.to_subgroup R) ha heR (hq.of_equiv (MulAut.congr e))
  refine ⟨R,A,e,hp.to_subgroup R,ha,?_,hfR,heR⟩
  intro h
  by_cases hR : Nontrivial R
  · exact phi_ne_top (top_unique (center_eq_top (G := R) ▸ hfR))
  have := not_nontrivial_iff_subsingleton.mp hR
  apply prime_aut _ hq
  rw [Nat.card_congr e.toEquiv,Nat.card_prod,Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance,inferInstance⟩,one_mul,ha]

theorem strict [Finite G] [Nontrivial (MulAut G)] (hp : IsPGroup p G)
    (hq : IsPGroup p (MulAut G)) (he : ∀ z ∈ center G, z ^ p = 1)
    (hf : ¬ center G ≤ phi G) : Nat.card G < Nat.card (MulAut G) := by
  obtain ⟨R,A,e,hr,ha,hc,_,heR⟩ := separate hp hq he hf
  exact (Nat.card_congr e.toEquiv).trans_lt
    ((direct_strict hr ha hc heR).trans_eq (Nat.card_congr (MulAut.congr e).toEquiv).symm)

end NextOuter
end

/-! ## Equality of orders in a periodic tower -/

section
namespace NextOuter
open Subgroup KernelElem CoreDisplacement
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

lemma regular_growth (hp : IsPGroup p G) (hq : IsPGroup p (MulAut G))
    (he : ∀ z ∈ center G, z ^ p = 1) (he' : ∀ z ∈ center (MulAut G), z ^ p = 1)
    (h : center G ≤ phi G) (h' : center (MulAut G) ≤ phi (MulAut G)) (hn : ¬ Rigid G) :
    Nat.card (MulAut G) ≤ Nat.card (MulAut (MulAut G)) := by
  by_cases hf : (action (inn G)).ker ≤ phi (Out G)
  · exact (phi_case hq (cen_elementary hp he h) (nontrivial_kernel hp he hn) hf).1
  · exact (counting_outside hq (inn G) he' h' hf).1

theorem equal_step [Nontrivial (MulAut G)] (hp : IsPGroup p G) (hq : IsPGroup p (MulAut G))
    (he : ∀ z ∈ center G, z ^ p = 1) (he' : ∀ z ∈ center (MulAut G), z ^ p = 1)
    (h : center G ≤ phi G) (h' : center (MulAut G) ≤ phi (MulAut G)) (hn : ¬ Rigid G)
    (h'' : center (MulAut (MulAut G)) ≤ phi (MulAut (MulAut G)))
    (heq : Nat.card (MulAut G) = Nat.card (MulAut (MulAut G))) :
    ¬ Elementary p (⊤ : Subgroup (Out G)) ∧
      Elementary p (⊤ : Subgroup (Out (MulAut G))) := by
  have hk := nontrivial_kernel hp he hn
  by_cases hf : (action (inn G)).ker ≤ phi (Out G)
  · refine ⟨fun ho => ?_, (phi_case hq (cen_elementary hp he h) hk hf).2 heq.ge⟩
    rw [phi_elementary (hq.to_quotient (inn G)) ho] at hf
    exact ((action (inn G)).ker.nontrivial_iff_ne_bot.mp hk) (eq_bot_iff.mpr hf)
  · have hexh := (counting_outside hq (inn G) he' h' hf).2 heq.ge
    exact (no_central_exhaustion hq (cen_elementary hq he' h') heq.le h'' hexh).elim

end NextOuter

namespace Periods
open Subgroup KernelElem NextOuter

variable {G : Type} [Group G] [Finite G] {n p : ℕ} [Fact p.Prime]

/-- A nondecreasing tail of the orders in a cycle forces equality everywhere. -/
lemma constant_orders (r : term G n ≃* G) (hn : 0 < n)
    (h : ∀ i, Nat.card (term G (i+1)) ≤ Nat.card (term G (i+2))) :
    ∀ i, Nat.card (term G i) = Nat.card (term G (i+1)) := by
  have h0 : Nat.card (term G 0) ≤ Nat.card (term G 1) := by
    have hu : Nat.card (term G n) ≤ Nat.card (term G (n+1)) := by
      cases n with
      | zero => omega
      | succ n => exact h n
    exact (Nat.card_congr r.toEquiv).symm.le.trans
      (hu.trans (Nat.card_congr (shift r 1).toEquiv).le)
  have hm : Monotone (fun i => Nat.card (term G i)) :=
    monotone_nat_of_le_succ fun i => by cases i with
    | zero => exact h0
    | succ i => exact h i
  intro i
  obtain ⟨k,hk,⟨e⟩⟩ := late_return r hn (i+1)
  exact le_antisymm (hm i.le_succ)
    ((hm hk).trans ((Nat.card_congr e.toEquiv).le.trans (hm (Nat.zero_le i))))

/-- The two consecutive conclusions about the middle outer automorphism
group contradict each other. -/
lemma impossible_regular (hp : ∀ i, IsPGroup p (term G i))
    (he : ∀ i, ∀ z ∈ center (term G i), z ^ p = 1)
    (hnt : ∀ i, Nontrivial (term G i)) (hn : ∀ i, ¬ Rigid (term G i))
    (hz : ∀ i, center (term G i) ≤ phi (term G i))
    (hc : ∀ i, Nat.card (term G i) = Nat.card (term G (i+1))) : False := by
  have hstep (i : ℕ) := @equal_step (term G i) _ _ p _ (hnt (i+1))
    (hp i) (hp (i+1)) (he i) (he (i+1)) (hz i) (hz (i+1)) (hn i)
    (hz (i+2)) (hc (i+1))
  exact (hstep 1).1 (hstep 0).2

theorem rigid_or_factor (r : term G n ≃* G) (hn : 0 < n)
    (hp : ∀ i < n, IsPGroup p (term G i)) :
    ∃ i, Rigid (term G i) ∨ ¬ center (term G i) ≤ phi (term G i) := by
  by_contra! h
  have he := elementary_centers r hn hp
  have hpa := all_p r hn hp
  have nt (i : ℕ) : Nontrivial (term G i) := by
    by_contra hs
    have := not_nontrivial_iff_subsingleton.mp hs
    exact (h i).1 fun a _ _ => ⟨1,MulEquiv.ext fun _ => Subsingleton.elim _ _⟩
  have hm (i : ℕ) : Nat.card (term G (i+1)) ≤ Nat.card (term G (i+2)) :=
    regular_growth (hpa i) (hpa (i+1)) (he i) (he (i+1)) (h i).2 (h (i+1)).2 (h i).1
  exact impossible_regular hpa he nt (fun i => (h i).1) (fun i => (h i).2)
    (constant_orders r hn hm)
end Periods
end

/-! ## Growth at the successor of a direct product -/

section
namespace NextOuter
open Subgroup KernelElem
open scoped IsMulCommutative
variable {R A : Type*} [Group R] [Group A]

/-- Stabilizer in Aut(R × A) of the first direct factor. -/
def firstStab (R A : Type*) [Group R] [Group A] : Subgroup (MulAut (R × A)) where
  carrier := {a | ∀ x, (a x).2 = 1 ↔ x.2 = 1}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := by
    intro a b ha hb x
    exact (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    have h := ha (a⁻¹ x)
    rw [MulAut.apply_inv_self] at h
    exact h.symm

lemma inn_le_firstStab : inn (R × A) ≤ firstStab R A := by
  rintro _ ⟨x,rfl⟩ y
  change (x.2 * y.2 * x.2⁻¹ = 1) ↔ _
  rw [mul_inv_eq_one,mul_eq_left]

variable [IsMulCommutative A]

def shearHom : (R →* A) →* MulAut (R × A) where
  toFun u := downMap u
  map_one' := by
    apply MulEquiv.ext
    intro x
    exact Prod.ext rfl (one_mul _)
  map_mul' u v := by
    apply MulEquiv.ext
    intro x
    exact Prod.ext rfl (mul_assoc (u x.1) (v x.1) x.2)

lemma eq_one_of_stabilizes {u : R →* A} (h : downMap u ∈ firstStab R A) : u = 1 := by
  apply MonoidHom.ext
  intro r
  exact mul_eq_right.mp ((h (r,1)).mpr rfl)

variable [Finite R] [Finite A] {p : ℕ} [Fact p.Prime]

/-- Every automorphism of R × A carries R to the graph of a character R → A.
The first coordinate of its restriction to R is injective since the second coordinate
kills the center of R. -/
theorem into_firstStab (hp : IsPGroup p R) (ha : Nat.card A = p)
    (hf : center R ≤ phi R) (a : MulAut (R × A)) :
    ∃ v : R →* A, downMap v * a ∈ firstStab R A := by
  let b := a.toMonoidHom.comp (MonoidHom.inl R A)
  let f := (MonoidHom.fst R A).comp b
  let u := (MonoidHom.snd R A).comp b
  have hker : center R ≤ u.ker := hf.trans
    (phi_killed hp (fun z : A => by rw [← ha]; exact pow_card_eq_one') u)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro r hr
    have h : a (r,1) ∈ center (R × A) := by
      rw [Subgroup.center_prod,mem_prod,center_eq_top (G := A)]
      exact ⟨show f r ∈ center R by rw [hr]; exact one_mem _,mem_top _⟩
    rw [← map_center_eq a] at h
    obtain ⟨x,hx,hx'⟩ := h
    have h1 : x = (r,1) := a.injective hx'
    rw [h1,Subgroup.center_prod] at hx
    have h2 : a (r,1) = 1 := Prod.ext hr (MonoidHom.mem_ker.mp (hker hx.1))
    exact congrArg Prod.fst (a.injective (h2.trans (map_one a).symm))
  let e := MulEquiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  let v := (u.comp e.symm.toMonoidHom)⁻¹
  have hv (r : R) : (downMap v * a) (r,1) = (e r,1) := by
    refine Prod.ext rfl ?_
    change (u (e.symm (e r)))⁻¹ * u r = 1
    rw [e.symm_apply_apply,inv_mul_cancel]
  refine ⟨v,fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨r,hr⟩ := e.surjective ((downMap v * a) x).1
    have he : (downMap v * a) (r,1) = (downMap v * a) x := (hv r).trans (Prod.ext hr h.symm)
    exact congrArg Prod.snd ((downMap v * a).injective he).symm
  · have hx : x = (x.1,1) := Prod.ext rfl h
    rw [hx,hv]

end NextOuter
end

section
namespace NextOuter
open Subgroup KernelElem
open scoped IsMulCommutative
variable {R A : Type*} [Group R] [Group A] [Finite R] [Finite A] [IsMulCommutative A]
    {p : ℕ} [Fact p.Prime]

/-- A maximal subgroup containing the stabilizer of R also contains a nonidentity
shear from R to A, since there are more than p such shears. -/
theorem stab_maximal (hp : IsPGroup p R) (ha : Nat.card A = p) (hc : ¬ IsCyclic R)
    (hq : IsPGroup p (MulAut (R × A))) :
    ∃ M : Subgroup (MulAut (R × A)), IsCoatom M ∧ firstStab R A ≤ M ∧
      ∃ u : R →* A, u ≠ 1 ∧ downMap u ∈ M := by
  have hcard := more_maps hp ha hc
  have hne : firstStab R A ≠ ⊤ := by
    intro h
    have : Finite (R →* A) := Finite.of_injective
      (fun f : R →* A => (f : R → A)) DFunLike.coe_injective
    have : Nontrivial (R →* A) :=
      Finite.one_lt_card_iff_nontrivial.mp ((Fact.out : p.Prime).one_lt.trans hcard)
    obtain ⟨u,hu⟩ := exists_ne (1 : R →* A)
    exact hu (eq_one_of_stabilizes (by rw [h]; exact mem_top _))
  obtain ⟨M,hM,hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hne
  have := hq.isNilpotent
  have : M.Normal :=
    NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  let f := (QuotientGroup.mk' M).comp shearHom
  have hni : ¬ Function.Injective f := by
    intro hi
    have h := Nat.card_le_card_of_injective _ hi
    rw [← index_eq_card,hq.isCoatom_iff_index_eq_prime.mp hM] at h
    exact hcard.not_ge h
  rw [injective_iff_map_eq_one] at hni
  push Not at hni
  obtain ⟨u,hu,hne⟩ := hni
  exact ⟨M,hM,hle,u,hne,(QuotientGroup.eq_one_iff _).mp hu⟩

omit [Finite R] in
lemma character_invariant (hp : IsPGroup p R) (ha : Nat.card A = p)
    (hf : center R ≤ phi R) {c : MulAut (R × A)} (hc : c ∈ cen (inn (R × A)))
    (v : R →* A) (x : R × A) : v (c x).1 = v x.1 := by
  have h := displacement hc x
  rw [Subgroup.center_prod,mem_prod] at h
  have hker : center R ≤ v.ker := hf.trans
    (phi_killed hp (fun z : A => by rw [← ha]; exact pow_card_eq_one') v)
  have he : v ((c x).1 * x.1⁻¹) = 1 := MonoidHom.mem_ker.mp (hker h.1)
  rwa [map_mul,map_inv,mul_inv_eq_one] at he

lemma central_of_stab (hp : IsPGroup p R) (ha : Nat.card A = p)
    (hf : center R ≤ phi R) (M : Subgroup (MulAut (R × A))) (hle : firstStab R A ≤ M)
    (u : R →* A) (hu : u ≠ 1) (hum : downMap u ∈ M) :
    cen M ≤ center (MulAut (R × A)) := by
  intro c hc
  have hci : c ∈ cen (inn (R × A)) := by
    exact mem_centralizer_iff.mpr (fun i hi => mem_centralizer_iff.mp hc i (hle (inn_le_firstStab hi)))
  have hs : Function.Surjective u := by
    obtain ⟨r,hr⟩ : ∃ r, u r ≠ 1 := by
      by_contra! h
      exact hu (MonoidHom.ext h)
    have ho : orderOf (u r) = p := orderOf_eq_prime
      (by rw [← ha]; exact pow_card_eq_one') hr
    have ht : zpowers (u r) = ⊤ := by
      rw [← card_eq_iff_eq_top,Nat.card_zpowers,ho,ha]
    apply MonoidHom.range_eq_top.mp
    exact top_unique (ht ▸ zpowers_le.mpr (MonoidHom.mem_range.mpr ⟨r,rfl⟩))
  have hd (v : R →* A) (x : R × A) : downMap v x = (1,v x.1) * x :=
    Prod.ext (one_mul _).symm rfl
  have hfix (z : A) : c (1,z) = (1,z) := by
    obtain ⟨r,rfl⟩ := hs z
    have h := congrArg (fun a : MulAut (R × A) => a (r,1))
      (mem_centralizer_iff.mp hc _ hum)
    rw [MulAut.mul_apply, MulAut.mul_apply,hd,hd,map_mul,
      character_invariant hp ha hf hci] at h
    exact (mul_right_cancel h).symm
  have hcomm (v : R →* A) : downMap v * c = c * downMap v := by
    apply MulEquiv.ext
    intro x
    rw [MulAut.mul_apply,MulAut.mul_apply,hd,hd,map_mul,hfix,
      character_invariant hp ha hf hci]
  apply mem_center_iff.mpr
  intro a
  obtain ⟨v,hv⟩ := into_firstStab hp ha hf a
  have h := mem_centralizer_iff.mp hc _ (hle hv)
  rw [mul_assoc,← mul_assoc c,← hcomm,mul_assoc] at h
  exact mul_left_cancel h

end NextOuter
end

section
namespace NextOuter
open Subgroup KernelElem
variable {Q R A : Type*} [Group Q] [Group R] [Group A]
    [Finite Q] [Finite R] [Finite A] {p : ℕ} [Fact p.Prime]

/-- If a proper normal subgroup has central centralizer, the action kernel is
the entire nontrivial quotient. The preceding shear count applies. -/
theorem growth_of_centralizer (hp : IsPGroup p Q) (he : ∀ x ∈ center Q, x ^ p = 1)
    (hz : center Q ≤ phi Q) (M : Subgroup Q) [M.Normal] (hm : M ≠ ⊤)
    (hc : cen M ≤ center Q) :
    Nat.card Q ≤ Nat.card (MulAut Q) := by
  have : Nontrivial (Q ⧸ M) := QuotientGroup.nontrivial_iff.mpr hm
  obtain ⟨H,hH,-⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup (Q ⧸ M))).resolve_left bot_ne_top
  apply (counting_outside hp M he hz ?_).1
  intro h
  apply hH.1
  apply top_unique
  intro x _
  apply (mem_phi.mp (h ?_)) H hH
  obtain ⟨q,rfl⟩ := QuotientGroup.mk_surjective x
  rw [MonoidHom.mem_ker]
  apply MulEquiv.ext
  intro c
  apply Subtype.ext
  change q * c.val * q⁻¹ = c.val
  rw [mem_center_iff.mp (hc c.property) q, mul_inv_cancel_right]

/-- Weak growth at the successor of a vertex with a central direct factor. -/
theorem direct_successor (hp : IsPGroup p R) (ha : Nat.card A = p) (hc : ¬ IsCyclic R)
    (hf : center R ≤ phi R) (hq : IsPGroup p (MulAut (R × A)))
    (he : ∀ z ∈ center (MulAut (R × A)), z ^ p = 1)
    (hz : center (MulAut (R × A)) ≤ phi (MulAut (R × A))) :
    Nat.card (MulAut (R × A)) ≤ Nat.card (MulAut (MulAut (R × A))) := by
  have := isCyclic_of_prime_card ha
  obtain ⟨M,hM,hle,u,hu,hum⟩ := stab_maximal hp ha hc hq
  have := hq.isNilpotent
  have : M.Normal :=
    NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  exact growth_of_centralizer hq he hz M hM.1 (central_of_stab hp ha hf M hle u hu hum)

end NextOuter
end

/-! ## Self-centralizing abelian normal subgroups -/

section
namespace KernelElem

open Subgroup
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- A maximal abelian normal subgroup of a p-group is self-centralizing. -/
lemma abelian_normal (hp : IsPGroup p G) {D : Subgroup G}
    [D.Normal] (hd : D ≤ centralizer (D : Set G)) :
    ∃ N : Subgroup G, D ≤ N ∧ N.Normal ∧ centralizer (N : Set G) = N := by
  let s : Set (Subgroup G) := {N | D ≤ N ∧ N.Normal ∧ N ≤ centralizer (N : Set G)}
  obtain ⟨N,⟨hdn,hn,ha⟩,hmax⟩ :=
    (Set.toFinite s).exists_maximal ⟨D, le_rfl, inferInstance, hd⟩
  refine ⟨N,hdn,hn,le_antisymm ?_ ha⟩
  let C := centralizer (N : Set G)
  let π := QuotientGroup.mk' N
  have hk : π.ker = N := QuotientGroup.ker_mk' _
  have : (C.map π).Normal :=
    Normal.map (show C.Normal by unfold C; infer_instance) π (QuotientGroup.mk'_surjective N)
  by_contra h
  have hz : ∃ z ∈ (C.map π ⊓ center (G ⧸ N) : Subgroup (G ⧸ N)), z ≠ 1 := by
    by_cases hle : C.map π ≤ center (G ⧸ N)
    · have hne : C.map π ≠ ⊥ := by
        rw [Ne, Subgroup.map_eq_bot_iff, hk]
        exact h
      have := (C.map π).nontrivial_iff_ne_bot.mpr hne
      obtain ⟨z,hz⟩ := exists_ne (1 : C.map π)
      exact ⟨z,⟨z.property,hle z.property⟩,fun e => hz (Subtype.ext e)⟩
    · exact CentralLift.central_element (hp.to_quotient N) hle
  obtain ⟨_,⟨⟨x,hx,rfl⟩,hz⟩,hne⟩ := hz
  let M := N ⊔ zpowers x
  have hNM : N ≤ M := le_sup_left
  have hzn : zpowers x ≤ centralizer (N : Set G) := zpowers_le.mpr hx
  have hM : M ≤ centralizer (M : Set G) := by
    have hzz : zpowers x ≤ centralizer (zpowers x : Set G) :=
      le_centralizer_iff_isMulCommutative.mpr inferInstance
    exact sup_le (le_centralizer_iff.mpr (sup_le ha hzn))
      (le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp hzn) hzz))
  have hnorm : M.Normal := by
    have hMπ : M.map π ≤ center (G ⧸ N) := by
      apply map_le_iff_le_comap.mpr
      refine sup_le ?_ (zpowers_le.mpr hz)
      intro y hy
      change π y ∈ center (G ⧸ N)
      rw [show π y = 1 from (QuotientGroup.eq_one_iff _).mpr hy]
      exact one_mem _
    have hn' := normal_of_le_center hMπ
    have hm : π.ker ≤ M := hk.le.trans hNM
    exact comap_map_eq_self hm ▸ hn'.comap π
  have hle : M ≤ N := hmax ⟨hdn.trans hNM,hnorm,hM⟩ hNM
  exact hne ((QuotientGroup.eq_one_iff _).mpr (hle ((show zpowers x ≤ M from le_sup_right) (mem_zpowers x))))

/-- Vanishing of the first cohomology, with cocycles written on the
ambient group and trivial on the kernel. -/
def Principal (N : Subgroup G) : Prop :=
  ∀ d : G → G, CentralLift.Crossed N d → (∀ n ∈ N, d n = 1) →
    ∃ n ∈ N, ∀ x, d x = ⁅n,x⁆

/-- The implication about extensions with abelian kernel needed here. -/
def Splits (G : Type*) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → IsMulCommutative N → Principal N →
    ∃ D : Subgroup G, D ⊔ N = ⊤ ∧ D ⊓ N = ⊥

lemma Rigid.principal (h : Rigid G) {N : Subgroup G} (hz : center G ≤ N)
    (hn : N ≤ phi G) (hc : Subgroup.centralizer (N : Set G) = N) :
    Principal N := by
  intro d hd ht
  obtain ⟨a,ha⟩ := CentralLift.aut_of_crossed hd
    (fun x hx => by rw [ht x hx]; exact one_mem _) (fun x hx => ht x hx.1)
  have hfix : ∀ x ∈ N, a x = x := fun x hx => mul_inv_eq_one.mp ((ha x).trans (ht x hx))
  obtain ⟨w,hw⟩ := h a (fun x hx => hfix x (hz hx)) (fun x => ha x ▸ hn (hd.mem x))
  refine ⟨w,?_,fun x => ?_⟩
  · rw [← hc]
    apply mem_centralizer_iff.mpr
    intro x hx
    have e := hfix x hx
    rw [hw, MulAut.conj_apply] at e
    exact (mul_inv_eq_iff_eq_mul.mp e).symm
  · rw [← ha x,hw,MulAut.conj_apply,commutatorElement_def]

lemma no_split [Nontrivial G] (hp : IsPGroup p G) {N : Subgroup G} (hz : center G ≤ N)
    (hn : N ≤ phi G) {D : Subgroup G} (hD : D ⊔ N = ⊤) (hi : D ⊓ N = ⊥) : False := by
  have hdt : D = ⊤ := by
    by_contra hne
    obtain ⟨M,hm,hd⟩ := (eq_top_or_exists_le_coatom D).resolve_left hne
    have hn' : N ≤ M := fun _ h => mem_phi.mp (hn h) M hm
    exact hm.1 (top_unique (hD ▸ sup_le hd hn'))
  rw [hdt,top_inf_eq] at hi
  have := hp.center_nontrivial
  exact ((center G).nontrivial_iff_ne_bot.mp inferInstance)
    (eq_bot_iff.mpr (hz.trans_eq hi))

lemma Rigid.outside [Nontrivial G] (h : Rigid G) (hp : IsPGroup p G)
    (hz : center G ≤ phi G) (hex : ∀ x ∈ center G, x ^ p = 1)
    (hs : Splits G) : ¬ W G ≤ phi G := by
  intro hw
  have := W_normal hp
  have hcomm : W G ≤ Subgroup.centralizer (W G : Set G) :=
    hw.trans_eq (h.centralizer hp hz hex).symm
  obtain ⟨N,hwn,hn,hc⟩ := abelian_normal hp hcomm
  have hzN := center_le_W.trans hwn
  have hab := le_centralizer_iff_isMulCommutative.mp hc.ge
  have hn' : N ≤ phi G :=
    (hc.ge.trans (centralizer_le (show (W G : Set G) ⊆ N from hwn))).trans_eq
      (h.centralizer hp hz hex)
  obtain ⟨_,hd,hi⟩ := hs N hn hab (h.principal hzN hn' hc)
  exact no_split hp hzN hn' hd hi

end KernelElem
end

/-! ## Splitting extensions with abelian kernel -/

section
namespace KernelElem

open Subgroup
universe u
variable {p : ℕ} [Fact p.Prime] {M : Type u} [CommGroup M] [Finite M]

/-- Adjoin one pth root using a cyclic group of order p times the order of M. -/
lemma adjoin_root (hp : IsPGroup p M) (x : M) :
    ∃ (B : Type u) (_ : CommGroup B) (_ : Finite B), IsPGroup p B ∧
      ∃ i : M →* B, Function.Injective i ∧ ∃ b, b ^ p = i x := by
  have hpos := (Fact.out : p.Prime).pos
  have : NeZero (p * Nat.card M) := ⟨(Nat.mul_pos hpos Nat.card_pos).ne'⟩
  let C := Multiplicative (ZMod (p * Nat.card M))
  let t : C := Multiplicative.ofAdd 1
  have ht : orderOf t = p * Nat.card M := ZMod.addOrderOf_one _
  have ht' : orderOf (t ^ p) = Nat.card M := by
    rw [orderOf_pow,ht,Nat.gcd_eq_right (Nat.dvd_mul_right _ _), Nat.mul_div_cancel_left _ hpos]
  have hc : Nat.card C = p * Nat.card M :=
    (Nat.card_congr Multiplicative.ofAdd.symm).trans (Nat.card_zmod _)
  have hprod : IsPGroup p (M × C) := by
    obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hp
    apply IsPGroup.of_card (n := n + (1+n))
    rw [Nat.card_prod,hc,hn,pow_add,pow_add,pow_one]
  let A := zpowers (x⁻¹,t ^ p)
  let π := QuotientGroup.mk' A
  refine ⟨(M × C) ⧸ A,inferInstance,inferInstance,hprod.to_quotient A,
    π.comp (MonoidHom.inl M C),?_,π (1,t),?_⟩
  · apply (injective_iff_map_eq_one _).mpr
    intro y hy
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff (y,1)).mp hy)
    have hf : (x⁻¹) ^ k = y := by
      simpa using congrArg (MonoidHom.fst M C) hk
    have hs : (t ^ p) ^ k = 1 := by
      simpa using congrArg (MonoidHom.snd M C) hk
    rw [← hf,← orderOf_dvd_iff_zpow_eq_one,orderOf_inv]
    rw [← orderOf_dvd_iff_zpow_eq_one,ht'] at hs
    exact dvd_trans (Int.natCast_dvd_natCast.mpr (orderOf_dvd_natCard x)) hs
  · rw [← map_pow]
    symm
    apply QuotientGroup.eq.mpr
    change (x, (1 : C))⁻¹ * ((1 : M), t) ^ p ∈ A
    simp [A]

lemma adjoin_all_aux (hp : IsPGroup p M) (s : Set M) :
    ∃ (B : Type u) (_ : CommGroup B) (_ : Finite B), IsPGroup p B ∧
      ∃ i : M →* B, Function.Injective i ∧ ∀ x ∈ s, ∃ b, b ^ p = i x := by
  induction s, Set.toFinite s using Set.Finite.induction_on with
  | empty => exact ⟨M,inferInstance,inferInstance,hp,MonoidHom.id _,fun _ _ h => h,
      fun _ h => False.elim h⟩
  | @insert x s _ _ ih =>
    obtain ⟨B,_,_,hB,i,hi,hs⟩ := ih
    obtain ⟨D,_,_,hD,j,hj,hd⟩ := adjoin_root hB (i x)
    refine ⟨D,inferInstance,inferInstance,hD,j.comp i,hj.comp hi,?_⟩
    rintro y (rfl|hy)
    · exact hd
    obtain ⟨b,hb⟩ := hs _ hy
    exact ⟨j b,(map_pow j b p).symm.trans (congrArg j hb)⟩

lemma adjoin_all (hp : IsPGroup p M) :
    ∃ (B : Type u) (_ : CommGroup B) (_ : Finite B), IsPGroup p B ∧
      ∃ i : M →* B, Function.Injective i ∧ ∀ x, ∃ b, b ^ p = i x := by
  obtain ⟨B,_,_,hB,i,hi,h⟩ := adjoin_all_aux hp Set.univ
  exact ⟨B,inferInstance,inferInstance,hB,i,hi,fun x => h x (Set.mem_univ x)⟩

end KernelElem
end

section
namespace KernelElem
open Subgroup

variable {Q B V : Type*} [Group Q] [CommGroup B] [CommGroup V] {p : ℕ}

abbrev tors (p : ℕ) (V : Type*) [CommGroup V] := (powMonoidHom p : V →* V).ker
abbrev pows (p : ℕ) (V : Type*) [CommGroup V] := (powMonoidHom p : V →* V).range

lemma tors_index (p : ℕ) (B : Type*) [CommGroup B] [Finite B] :
    Nat.card (tors p B) = (pows p B).index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := pows p B))
  rw [index_mul_card,mul_comm,← index_ker,index_mul_card]

lemma pows_map (p : ℕ) (f : B →* V) (hs : Function.Surjective f) :
    (pows p B).map f = pows p V := by
  ext x
  constructor
  · rintro ⟨y,⟨b,rfl⟩,rfl⟩
    exact ⟨f b,(map_pow f b p).symm⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨b,rfl⟩ := hs v
    exact ⟨b ^ p,⟨b,rfl⟩,map_pow f b p⟩

lemma tors_le [Finite B] [Finite V] (p : ℕ) (f : B →* V) (hs : Function.Surjective f) :
    Nat.card (tors p V) ≤ Nat.card (tors p B) := by
  rw [tors_index,tors_index,← pows_map p f hs]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) (index_map_dvd _ hs)

lemma tors_card [Finite B] [Finite V] (f : B →* V) (hs : Function.Surjective f)
    (hk : f.ker ≤ pows p B) :
    Nat.card (tors p V) = Nat.card (tors p B) := by
  rw [tors_index,tors_index,← pows_map p f hs,← index_comap_of_surjective _ hs,
    comap_map_eq_self hk]

def tors_action (p : ℕ) (σ : Q →* MulAut V) : Q →* MulAut (tors p V) where
  toFun q := {
    toFun x := ⟨σ q x, by
      change (σ q x) ^ p = 1
      rw [← map_pow,show x.val ^ p = 1 from x.property,map_one]⟩
    invFun x := ⟨(σ q).symm x,by
      change ((σ q).symm x) ^ p = 1
      rw [← map_pow,show x.val ^ p = 1 from x.property,map_one]⟩
    left_inv x := Subtype.ext ((σ q).symm_apply_apply _)
    right_inv x := Subtype.ext ((σ q).apply_symm_apply _)
    map_mul' x y := Subtype.ext (map_mul (σ q) x.val y.val) }
  map_one' := by
    apply MulEquiv.ext; intro x; apply Subtype.ext
    change σ 1 x = x.val
    rw [map_one]; rfl
  map_mul' x y := by
    apply MulEquiv.ext; intro a; apply Subtype.ext
    change σ (x*y) a = σ x (σ y a)
    rw [map_mul,MulAut.mul_apply]

variable [Finite Q] [Finite B] [Finite V] [Fact p.Prime]

lemma tors_principal (hp : IsPGroup p Q) (σ : Q →* MulAut V)
    (π : (Q → B) →* V) (hs : Function.Surjective π) (hk : π.ker ≤ pows p (Q → B))
    (hf : ∀ v, (∀ q, σ q v = v) ↔ ∃ b : B, π (fun _ => b) = v)
    (c : Q → V) (h : ∀ x y, c (x*y) = c x * σ x (c y)) (ht : ∀ x, c x ^ p = 1) :
    ∃ v, ∀ x, c x = v / σ x v := by
  let k : B →* V := π.comp (MonoidHom.pi (fun _ : Q => MonoidHom.id B))
  let W := tors p k.range
  let F : W →* tors p V := {
    toFun w := ⟨w.val.val,congrArg Subtype.val (show w.val ^ p = (1 : k.range) from w.property)⟩
    map_one' := rfl
    map_mul' _ _ := rfl }
  have hi : Function.Injective F := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun t : tors p V => t.val) h))
  have hfix (x : tors p V) : (∀ q, tors_action p σ q x = x) ↔ x ∈ F.range := by
    constructor
    · intro h
      obtain ⟨b,hb⟩ := (hf x).mp (fun q => congrArg Subtype.val (h q))
      let z : k.range := ⟨x.val,b,hb⟩
      exact ⟨⟨z,Subtype.ext (show x.val ^ p = (1 : k.range).val from x.property)⟩,rfl⟩
    · rintro ⟨w,rfl⟩ q
      exact Subtype.ext ((hf w.val.val).mpr w.val.property q)
  obtain ⟨e,he,heq,-⟩ := TowerRestrict.embed hp
    (fun x : tors p V => Subtype.ext (show x.val ^ p = (1 : tors p V).val from x.property))
    (tors_action p σ) F hi hfix
  have hle : Nat.card (Q → W) ≤ Nat.card (tors p V) := by
    rw [tors_card π hs hk,Nat.card_fun]
    have hu : Nat.card W ≤ Nat.card (tors p B) :=
      tors_le p k.rangeRestrict k.rangeRestrict_surjective
    refine (Nat.pow_le_pow_left hu _).trans ?_
    rw [← Nat.card_fun]
    let g : (Q → tors p B) → tors p (Q → B) :=
      fun t => ⟨fun i => (t i).val,funext fun i => (t i).property⟩
    exact Nat.card_le_card_of_injective g (fun a b hab =>
      funext fun i => Subtype.ext (congrArg (fun t : tors p (Q → B) => t.val i) hab))
  let d : Q → tors p V := fun x => ⟨c x,ht x⟩
  obtain ⟨v,hv⟩ := (he.bijective_of_nat_card_le hle).2 (fun x => (e (d x) 1)⁻¹)
  refine ⟨v,fun x => ?_⟩
  have hm (i : Q) : e (d (i*x)) 1 = e (d i) 1 * e (d x) i := by
    have hmul : d (i*x) = d i * tors_action p σ i (d x) := Subtype.ext (h i x)
    rw [hmul,map_mul,Pi.mul_apply,heq,one_mul]
  have hd : d x = v / tors_action p σ x v := by
    apply he
    funext i
    rw [map_div,Pi.div_apply,heq,hv]
    dsimp only
    rw [hm,inv_div_inv, mul_div_cancel_left]
  exact congrArg Subtype.val hd

end KernelElem
end

section
namespace KernelElem
open Subgroup

variable {Q B V : Type*} [Group Q] [CommGroup B] [CommGroup V] {p : ℕ}

lemma pth_lift (σ : Q →* MulAut V)
    (π : (Q → B) →* V) (hs : Function.Surjective π) (hk : π.ker ≤ pows p (Q → B))
    (hπ : ∀ q t, π (fun x => t (q⁻¹*x)) = σ q (π t))
    (v : V) (hv : ∀ q, v / σ q v ∈ pows p V) :
    ∃ w, ∀ q, v / σ q v = (w / σ q w) ^ p := by
  obtain ⟨t,rfl⟩ := hs v
  have hu (q : Q) : ∃ b : B, b ^ p = t q / t 1 := by
    have hm : ((fun x => t ((q⁻¹)⁻¹*x)) / t) ∈ pows p (Q → B) := by
      rw [← comap_map_eq_self hk,pows_map _ _ hs,mem_comap,map_div,hπ]
      simpa only [inv_div] using (pows p V).inv_mem (hv q⁻¹)
    obtain ⟨u,hu⟩ := hm
    refine ⟨u 1,?_⟩
    have he : u 1 ^ p = t ((q⁻¹)⁻¹ * 1) / t 1 :=
      congrArg (fun f : Q → B => f 1) hu
    simpa only [inv_inv,mul_one] using he
  choose u hu using hu
  let k := fun _ : Q => t 1
  have ht : t = u ^ p * k := by
    funext i
    exact (div_eq_iff_eq_mul.mp (hu i).symm)
  have hc (q : Q) : σ q (π k) = π k := (hπ q k).symm
  refine ⟨π u,fun q => ?_⟩
  rw [ht,map_mul,map_pow,map_mul,map_pow,hc,mul_div_mul_right_eq_div,div_pow]

variable [Finite Q] [Finite B] [Finite V] [Fact p.Prime]

theorem solve_quotient (hp : IsPGroup p Q) (hV : IsPGroup p V)
    (σ : Q →* MulAut V)
    (π : (Q → B) →* V) (hs : Function.Surjective π) (hk : π.ker ≤ pows p (Q → B))
    (hπ : ∀ q t, π (fun x => t (q⁻¹*x)) = σ q (π t))
    (hf : ∀ v, (∀ q, σ q v = v) ↔ ∃ b : B, π (fun _ => b) = v)
    (c : Q → V) (hc : ∀ x y, c (x*y) = c x * σ x (c y)) :
    ∃ v, ∀ x, c x = v / σ x v := by
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hV
  have ht : ∃ v, ∀ x, (c x) ^ (p ^ n) = v / σ x v := by
    refine ⟨1,fun x => ?_⟩
    rw [← hn,pow_card_eq_one',map_one,div_one]
  clear hn
  induction n generalizing c with
  | zero => simpa only [pow_zero,pow_one] using ht
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih (fun x => c x ^ p)
      (by intro x y; rw [hc,mul_pow,map_pow])
      (by simpa only [pow_succ',pow_mul] using ht)
    obtain ⟨w,hw⟩ := pth_lift σ π hs hk hπ v (fun q => ⟨c q,hv q⟩)
    let d := fun x => c x / (w / σ x w)
    have hd (x y : Q) : d (x*y) = d x * σ x (d y) := by
      dsimp only [d]
      rw [hc,map_mul,MulAut.mul_apply,map_div,map_div,div_mul_div_comm,div_mul_div_cancel]
    have ht' (x : Q) : d x ^ p = 1 := by
      dsimp only [d]
      rw [div_pow,hv,hw,div_self']
    obtain ⟨u,hu⟩ := tors_principal hp σ π hs hk hf d hd ht'
    refine ⟨u*w, fun x => ?_⟩
    rw [map_mul,← div_mul_div_comm,← hu]
    exact (div_mul_cancel _ _).symm

end KernelElem
end

section
namespace KernelElem
open Subgroup
open scoped IsMulCommutative commutatorElement

variable {Q T B : Type*} [Group Q] [CommGroup T] [CommGroup B]

def left_shift (Q B : Type*) [Group Q] [CommGroup B] : Q →* MulAut (Q → B) where
  toFun q := {
    toFun t x := t (q⁻¹ * x)
    invFun t x := t (q * x)
    left_inv t := funext fun x => congrArg t (inv_mul_cancel_left _ _)
    right_inv t := funext fun x => congrArg t (mul_inv_cancel_left _ _)
    map_mul' _ _ := rfl }
  map_one' := by
    apply MulEquiv.ext; intro t; funext x
    change t (1⁻¹ * x) = t x
    rw [inv_one,one_mul]
  map_mul' q r := by
    apply MulEquiv.ext; intro t; funext x
    change t ((q*r)⁻¹ * x) = t (r⁻¹ * (q⁻¹ * x))
    rw [mul_inv_rev,mul_assoc]

lemma quotient_action (τ : Q →* MulAut T) (A : Subgroup T) (ha : ∀ q t, t ∈ A → τ q t ∈ A) :
    ∃ σ : Q →* MulAut (T ⧸ A), ∀ q t, ((τ q t : T) : T ⧸ A) = σ q t := by
  let m (q : Q) := QuotientGroup.map A A (τ q).toMonoidHom (fun _ h => ha q _ h)
  have hm (q : Q) (x : T) : m q x = ((τ q x : T) : T ⧸ A) := rfl
  have hi (q : Q) (v : T ⧸ A) : m q⁻¹ (m q v) = v := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective v
    rw [hm,hm,← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]
  let e (q : Q) : MulAut (T ⧸ A) := {
    toFun := m q
    invFun := m q⁻¹
    left_inv := hi q
    right_inv v := by simpa only [inv_inv] using hi q⁻¹ v
    map_mul' _ _ := map_mul (m q) _ _ }
  refine ⟨⟨⟨e,?_⟩,?_⟩, fun _ _ => rfl⟩
  · apply MulEquiv.ext
    intro v
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective v
    change m 1 x = _
    rw [hm,map_one]
    rfl
  · intro q r
    apply MulEquiv.ext
    intro v
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective v
    change m (q*r) x = m q (m r x)
    rw [hm,hm,hm,map_mul,MulAut.mul_apply]

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]

lemma image_principal (h : Principal N) (τ : G ⧸ N →* MulAut T)
    (j : N →* T) (hj : Function.Injective j)
    (he : ∀ x : G, ∀ n : N, τ x (j n) = j (MulAut.conjNormal x n))
    (t : T) (ht : ∀ x : G, t / τ x t ∈ j.range) :
    ∃ n : N, ∀ x : G, t / τ x t = j n / τ x (j n) := by
  choose d hd using (fun x : G => show ∃ n, j n = t / τ x t from ht x)
  have hc : CentralLift.Crossed N (fun x => (d x).val) := by
    refine ⟨fun x => (d x).property, ?_⟩
    intro x y
    change (d (x*y)).val = (d x * MulAut.conjNormal x (d y)).val
    apply congrArg Subtype.val; apply hj
    rw [hd,map_mul j,← he,hd,hd,map_div,QuotientGroup.mk_mul,map_mul,MulAut.mul_apply,
      div_mul_div_cancel]
  obtain ⟨n,hn,ha⟩ := h _ hc (by
    intro x hx
    have hd1 : d x = 1 := by
      apply hj
      rw [hd,(QuotientGroup.eq_one_iff _).mpr hx,map_one,MulAut.one_apply,div_self',map_one]
    rw [hd1]; rfl)
  let z : N := ⟨n,hn⟩
  refine ⟨z,fun x => ?_⟩
  have hm : d x = z / MulAut.conjNormal x z := by
    apply Subtype.ext
    rw [ha,commutatorElement_def,div_eq_mul_inv,Subgroup.coe_mul,Subgroup.coe_inv,
      MulAut.conjNormal_apply]
    change n * x * n⁻¹ * x⁻¹ = n * (x * n * x⁻¹)⁻¹
    group
  rw [← hd,hm,map_div,he]

lemma fixed_constants (h : Principal N)
    (j : N →* (G ⧸ N → B)) (hj : Function.Injective j)
    (he : ∀ x : G, ∀ n : N, left_shift (G ⧸ N) B x (j n) = j (MulAut.conjNormal x n))
    (σ : G ⧸ N →* MulAut ((G ⧸ N → B) ⧸ j.range))
    (hσ : ∀ q t, ((left_shift (G ⧸ N) B q t : G ⧸ N → B) : (G ⧸ N → B) ⧸ j.range) = σ q t)
    (v : (G ⧸ N → B) ⧸ j.range) :
    (∀ q, σ q v = v) ↔ ∃ b : B, QuotientGroup.mk' j.range (fun _ => b) = v := by
  let π := QuotientGroup.mk' j.range
  let τ := left_shift (G ⧸ N) B
  constructor
  · intro hv
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective j.range v
    have ht (x : G) : t / τ x t ∈ j.range := by
      rw [← QuotientGroup.eq_one_iff]
      change π (t / τ x t) = 1
      rw [map_div]
      change π t / ((left_shift (G ⧸ N) B x t : G ⧸ N → B) : (G ⧸ N → B) ⧸ j.range) = 1
      rw [hσ]; change π t / σ x (π t) = 1; change ∀ q, σ q (π t) = π t at hv; rw [hv,div_self']
    obtain ⟨n,hn⟩ := image_principal h τ j hj he t ht
    let k := t / j n
    have hfix (q : G ⧸ N) : k = τ q k := by
      obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
      dsimp only [k]; rw [map_div]
      apply div_eq_div_iff_mul_eq_mul.mpr
      have h := div_eq_div_iff_mul_eq_mul.mp (hn x)
      exact h.trans (mul_comm _ _)
    have hc : (fun _ : G ⧸ N => k 1) = k := by
      funext q
      have hq : k 1 = k ((q⁻¹)⁻¹ * 1) := congrFun (hfix q⁻¹) 1
      simpa only [inv_inv,mul_one] using hq
    refine ⟨k 1,?_⟩
    change π _ = π t
    have hj1 : π (j n) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨n,rfl⟩
    rw [hc]; dsimp only [k]; rw [map_div,hj1,div_one]
  · rintro ⟨b,rfl⟩ q
    exact (hσ q (fun _ => b)).symm

end KernelElem
end

section
namespace KernelElem
open Subgroup

variable {G T V : Type*} [Group G] [CommGroup T] [CommGroup V] {N : Subgroup G} [N.Normal]

lemma complement_of_crossed (j : N →* T) (hj : Function.Injective j)
    (τ : G ⧸ N →* MulAut T) (c : G → T)
    (hc : ∀ x y, c (x*y) = c x * τ x (c y))
    (hn : ∀ n : N, c n = j n) (hi : ∀ x, c x ∈ j.range) :
    ∃ D : Subgroup G, D ⊔ N = ⊤ ∧ D ⊓ N = ⊥ := by
  have h1 : c 1 = 1 := (hn 1).trans (map_one _)
  let D : Subgroup G := {
    carrier := {x | c x = 1}
    one_mem' := h1
    mul_mem' := by
      intro x y hx hy
      change c (x*y) = 1
      rw [hc,show c x = 1 from hx,show c y = 1 from hy,map_one,one_mul]
    inv_mem' := by
      intro x hx
      apply (τ x).injective
      have h := hc x x⁻¹
      rw [mul_inv_cancel,h1,show c x = 1 from hx,one_mul] at h
      exact h.symm.trans (map_one _).symm }
  refine ⟨D,top_unique ?_,eq_bot_iff.mpr ?_⟩
  · intro x _
    obtain ⟨n,h⟩ := hi x
    have hd : n.val⁻¹ * x ∈ D := by
      change c (n.val⁻¹*x) = 1
      rw [hc,QuotientGroup.mk_inv,(QuotientGroup.eq_one_iff _).mpr n.property,inv_one,
        map_one,MulAut.one_apply,show c (n.val⁻¹) = _ from hn (n⁻¹),map_inv,h,inv_mul_cancel]
    have hle : D ≤ D ⊔ N := le_sup_left
    have hle' : N ≤ D ⊔ N := le_sup_right
    simpa only [mul_inv_cancel_left] using (D ⊔ N).mul_mem (hle' n.property) (hle hd)
  · intro x hx
    have he : j ⟨x,hx.2⟩ = j 1 := (hn ⟨x,hx.2⟩).symm.trans
      ((show c x = 1 from hx.1).trans (map_one _).symm)
    exact mem_bot.mpr (congrArg Subtype.val (hj he))

lemma complement_of_principal (j : N →* T) (hj : Function.Injective j)
    (τ : G ⧸ N →* MulAut T) (c : G → T)
    (hc : ∀ x y, c (x*y) = c x * τ x (c y)) (hn : ∀ n : N, c n = j n)
    (σ : G ⧸ N →* MulAut V) (π : T →* V) (hs : Function.Surjective π)
    (hk : π.ker = j.range) (hπ : ∀ q t, π (τ q t) = σ q (π t))
    (hv : ∀ d : G ⧸ N → V, (∀ x y, d (x*y) = d x * σ x (d y)) →
      ∃ v, ∀ x, d x = v / σ x v) :
    ∃ D : Subgroup G, D ⊔ N = ⊤ ∧ D ⊓ N = ⊥ := by
  have hconst (x y : G) (he : (x : G ⧸ N) = (y : G ⧸ N)) : π (c x) = π (c y) := by
    let n : N := ⟨x⁻¹*y,QuotientGroup.eq.mp he⟩
    have h1 : π (j n) = 1 := by rw [← MonoidHom.mem_ker,hk]; exact ⟨n,rfl⟩
    have h : x * n.val = y := mul_inv_cancel_left _ _
    rw [← h,hc,hn,map_mul,hπ,h1,map_one,mul_one]
  choose r hr using (QuotientGroup.mk_surjective (s := N))
  let d : G ⧸ N → V := fun q => π (c (r q))
  have hd (x : G) : d x = π (c x) := hconst _ _ (hr _)
  have hm (q q' : G ⧸ N) : d (q*q') = d q * σ q (d q') := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective q'
    rw [← QuotientGroup.mk_mul,hd,hd,hd,hc,map_mul,hπ]
  obtain ⟨v,hv⟩ := hv d hm
  obtain ⟨t,rfl⟩ := hs v
  let a (x : G) := c x / (t / τ x t)
  apply complement_of_crossed j hj τ a
  · intro x y
    dsimp only [a]
    rw [hc,QuotientGroup.mk_mul,map_mul,MulAut.mul_apply,map_div,map_div,
      div_mul_div_comm,div_mul_div_cancel]
  · intro n
    dsimp only [a]
    rw [hn,(QuotientGroup.eq_one_iff _).mpr n.property,map_one,
      MulAut.one_apply,div_self',div_one]
  · intro x
    rw [← hk,MonoidHom.mem_ker]
    dsimp only [a]
    rw [map_div,map_div,hπ,← hd,hv,div_self']

end KernelElem
end

section
namespace KernelElem
open Subgroup
open scoped IsMulCommutative

variable {G B : Type*} [Group G] [CommGroup B] {N : Subgroup G} [N.Normal] [IsMulCommutative N]

lemma crossed_embedding (i : N →* B) (hi : Function.Injective i) :
    ∃ j : N →* (G ⧸ N → B), Function.Injective j ∧
      (∀ n q, j n q ∈ i.range) ∧
      (∀ x : G, ∀ n : N, left_shift (G ⧸ N) B x (j n) = j (MulAut.conjNormal x n)) ∧
      ∃ c : G → (G ⧸ N → B), (∀ x y, c (x*y) = c x * left_shift (G ⧸ N) B x (c y)) ∧
        ∀ n : N, c n = j n := by
  have hker : N ≤ (MulAut.conjNormal (H := N)).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext; intro n; apply Subtype.ext
    rw [MulAut.conjNormal_apply,
      show x * n.val = n.val * x from congrArg Subtype.val (mul_comm (⟨x,hx⟩ : N) n),
      mul_inv_cancel_right]
    rfl
  let ρ := QuotientGroup.lift N MulAut.conjNormal hker
  let j : N →* (G ⧸ N → B) := MonoidHom.pi (fun q => i.comp (ρ q⁻¹).toMonoidHom)
  have hj (n : N) (q : G ⧸ N) : j n q = i (ρ q⁻¹ n) := rfl
  refine ⟨j,?_,fun n q => ⟨_,hj n q |>.symm⟩,?_,?_⟩
  · intro n m h
    have hem := congrFun h 1
    rw [hj,hj] at hem
    exact (ρ 1⁻¹).injective (hi hem)
  · intro x n
    funext q
    change j n ((x : G ⧸ N)⁻¹ * q) = j (ρ x n) q
    rw [hj,hj,mul_inv_rev,inv_inv,map_mul,MulAut.mul_apply]
  · choose r hr using (QuotientGroup.mk_surjective (s := N))
    let a := TowerRestrict.trans r hr
    refine ⟨fun x q => i (a x q),?_,?_⟩
    · intro x y; funext q
      change i (a (x*y) q) = i (a x q) * i (a y ((x : G ⧸ N)⁻¹*q))
      rw [← map_mul]; apply congrArg i; apply Subtype.ext
      dsimp only [a,TowerRestrict.trans,Subgroup.coe_mul]
      rw [mul_inv_rev,QuotientGroup.mk_mul,QuotientGroup.mk_inv,QuotientGroup.mk_inv,
        mul_assoc (_ : G ⧸ N)]
      group
    · intro n; funext q
      change i (a n q) = i (ρ q⁻¹ n)
      apply congrArg i
      have hρ : ρ q⁻¹ = MulAut.conjNormal ((r q)⁻¹) := by
        rw [show q⁻¹ = (((r q)⁻¹ : G) : G ⧸ N) by rw [QuotientGroup.mk_inv,hr]]
        rfl
      rw [hρ]; apply Subtype.ext
      dsimp only [a,TowerRestrict.trans]
      rw [QuotientGroup.mk_inv,(QuotientGroup.eq_one_iff _).mpr n.property,
        inv_one,one_mul,MulAut.conjNormal_apply,inv_inv]

variable {p : ℕ} [Fact p.Prime] [Finite G] [Finite B]

lemma split_of_embedding (hp : IsPGroup p G) (h : Principal N)
    (hB : IsPGroup p B) (i : N →* B) (hi : Function.Injective i)
    (he : ∀ n, ∃ b, b ^ p = i n) :
    ∃ D : Subgroup G, D ⊔ N = ⊤ ∧ D ⊓ N = ⊥ := by
  obtain ⟨j,hj,hr,ha,c,hc,hn⟩ := crossed_embedding i hi
  let τ := left_shift (G ⧸ N) B
  have hstable (q : G ⧸ N) (t) (ht : t ∈ j.range) : τ q t ∈ j.range := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n,rfl⟩ := ht
    exact ⟨_,(ha x n).symm⟩
  obtain ⟨σ,hσ⟩ := quotient_action τ j.range hstable
  let π := QuotientGroup.mk' j.range
  have hk : π.ker ≤ pows p (G ⧸ N → B) := by
    rw [show π.ker = j.range from QuotientGroup.ker_mk' _]
    rintro t ⟨n,rfl⟩
    have hx (q : G ⧸ N) : ∃ b, b ^ p = j n q := by
      obtain ⟨a,h⟩ := hr n q
      rw [← h]
      exact he a
    choose w hw using hx
    exact ⟨w,funext hw⟩
  have ht : IsPGroup p (G ⧸ N → B) := by
    obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hB
    exact IsPGroup.of_card (n := n * Nat.card (G ⧸ N))
      (by rw [Nat.card_fun,hn,pow_mul])
  exact complement_of_principal j hj τ c hc hn σ π
    (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _) hσ
    (solve_quotient (hp.to_quotient N) (ht.to_quotient _) σ π
      (QuotientGroup.mk'_surjective _) hk hσ (fixed_constants h j hj ha σ hσ))

theorem splits (hp : IsPGroup p G) : Splits G := by
  intro N hN hcomm h
  obtain ⟨B,_,_,hB,i,hi,he⟩ := adjoin_all (hp.to_subgroup N)
  exact split_of_embedding hp h hB i hi he

end KernelElem
end

/-! ## The second center and the central product decomposition -/

section
namespace KernelElem

open Subgroup
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- Opposite commutators give a nonzero element on both central lines.
Thus the center itself has prime order. -/
theorem Rigid.prime_center [Nontrivial G] (h : Rigid G) (hp : IsPGroup p G)
    (hz : center G ≤ phi G) (hex : ∀ x ∈ center G, x ^ p = 1)
    (hout : ¬ W G ≤ phi G) : Nat.card (center G) = p := by
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (W G : Set G) ⊆ phi G from hout)
  have := hp.center_nontrivial
  obtain ⟨z,hz1⟩ := exists_ne (1 : center G)
  have hz2 : z.val ≠ 1 := fun h => hz1 (Subtype.ext h)
  obtain ⟨y,hy,hxy,hy'⟩ := h.detect hp hz hex hx' z.property hz2
  have hy0 : y ∉ phi G := by
    intro hm
    exact hxy (commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp (mem_W.mp hx).2 y hm))
  have hgen : center G = zpowers z.val := by
    apply le_antisymm _ (zpowers_le.mpr z.property)
    intro b hb
    by_cases hb1 : b = 1
    · rw [hb1]
      exact one_mem _
    obtain ⟨w,hw,hwy,hw'⟩ := h.detect hp hz hex hy0 hb hb1
    have hsub : zpowers ⁅w,y⁆ ≤ zpowers z.val := by
      apply zpowers_le.mpr
      rw [← commutatorElement_inv]
      exact inv_mem (hy' w)
    have heq : zpowers ⁅w,y⁆ = zpowers b := by
      apply eq_of_le_of_card_ge (zpowers_le.mpr (hw' y))
      rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_eq_prime (hex _ hb) hb1,
        orderOf_eq_prime (hex _ ((mem_W.mp hw).1 y)) hwy]
    rw [heq] at hsub
    exact hsub (mem_zpowers b)
  rw [hgen,Nat.card_zpowers,orderOf_eq_prime (hex _ z.property) hz2]

/-- The prime order center is generated by a commutator of two elements
of the second center. -/
theorem Rigid.pair [Nontrivial G] (h : Rigid G) (hp : IsPGroup p G)
    (hz : center G ≤ phi G) (hex : ∀ x ∈ center G, x ^ p = 1)
    (hs : Splits G) :
    Nat.card (center G) = p ∧
      ∃ x ∈ W G, ∃ y ∈ W G, ⁅x,y⁆ ≠ 1 ∧ zpowers ⁅x,y⁆ = center G := by
  have hout := h.outside hp hz hex hs
  have hcard := h.prime_center hp hz hex hout
  have := hp.center_nontrivial
  obtain ⟨z,hz1⟩ := exists_ne (1 : center G)
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (W G : Set G) ⊆ phi G from hout)
  obtain ⟨y,hy,hxy,_⟩ := h.detect hp hz hex hx' z.property
    (fun h => hz1 (Subtype.ext h))
  refine ⟨hcard,y,hy,x,hx,hxy,?_⟩
  have he := (mem_W.mp hy).1 x
  apply eq_of_le_of_card_ge (zpowers_le.mpr he)
  rw [hcard, Nat.card_zpowers, orderOf_eq_prime (hex _ he) hxy]

end KernelElem
end

section
namespace KernelElem

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Commutation with an element of the second center. -/
def bracket {x : G} (hx : ∀ y, ⁅x,y⁆ ∈ center G) : G →* G where
  toFun y := ⁅x,y⁆
  map_one' := by simp [commutatorElement_def]
  map_mul' := by
    intro y z
    let a := MulAut.conj x
    change a (y * z) * (y * z)⁻¹ = a y * y⁻¹ * (a z * z⁻¹)
    have h : y⁻¹ * (a z * z⁻¹) = a z * z⁻¹ * y⁻¹ := mem_center_iff.mp (hx z) y⁻¹
    rw [map_mul, mul_inv_rev, mul_assoc (a y), ← mul_assoc (a z), mul_assoc (a y), h]

/-- Two commuting subgroups covering the group. -/
structure Cover (R E : Subgroup G) : Prop where
  commute : E ≤ centralizer (R : Set G)
  cover : ∀ g : G, ∃ r : R, ∃ e : E, r.val * e.val = g

lemma mem_z2 {x : G} : x ∈ upperCentralSeries G 2 ↔ ∀ y, ⁅x,y⁆ ∈ center G := by
  rw [show 2 = 1 + 1 from rfl, mem_upperCentralSeries_succ_iff, upperCentralSeries_one]

/-- Two elements of the second center whose commutator generates the
center split off a central factor. -/
lemma cover_pair {x y : G} (hx : x ∈ W G) (hy : y ∈ W G)
    (hxy : ⁅x,y⁆ ≠ 1) (hgen : zpowers ⁅x,y⁆ = center G) :
    ∃ R E : Subgroup G, Cover R E ∧ R = centralizer (E : Set G) ∧
      E ≤ upperCentralSeries G 2 ∧ R ≠ ⊤ ∧ center G ≤ R ∧ x ∈ E ∧ y ∈ E := by
  let R := centralizer ({x,y} : Set G)
  let E := centralizer (R : Set G) ⊓ upperCentralSeries G 2
  have hE : E ≤ centralizer (R : Set G) := inf_le_left
  have hxE : x ∈ E :=
    ⟨mem_centralizer_iff.mpr (fun _ ht => (mem_centralizer_iff.mp ht x (by simp)).symm),hx.1⟩
  have hyE : y ∈ E :=
    ⟨mem_centralizer_iff.mpr (fun _ ht => (mem_centralizer_iff.mp ht y (by simp)).symm),hy.1⟩
  have hsub : ({x,y} : Set G) ⊆ E := by
    rintro t (rfl|h)
    · exact hxE
    · exact (show t = y from h).symm ▸ hyE
  refine ⟨R,E,⟨hE,?_⟩,le_antisymm (le_centralizer_iff.mp hE) (centralizer_le hsub),
    inf_le_right,?_,center_le_centralizer _,hxE,hyE⟩
  · intro g
    let bx := bracket (mem_W.mp hx).1
    let by' := bracket (mem_W.mp hy).1
    have hxg : bx g ∈ zpowers ⁅x,y⁆ := hgen ▸ (mem_W.mp hx).1 g
    have hyg : by' g ∈ zpowers ⁅x,y⁆ := hgen ▸ (mem_W.mp hy).1 g
    obtain ⟨j,hj⟩ := mem_zpowers_iff.mp hxg
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp hyg
    let e := y ^ j * (x⁻¹) ^ i
    have he : e ∈ E := E.mul_mem (E.zpow_mem hyE _) (E.zpow_mem (E.inv_mem hxE) _)
    have he1 : bx e = bx g := by
      unfold e
      rw [map_mul, map_zpow, map_zpow, map_inv, show bx x = 1 from commutatorElement_self _,
        inv_one, one_zpow, mul_one]
      exact hj
    have he2 : by' e = by' g := by
      unfold e
      rw [map_mul, map_zpow, map_zpow, map_inv, show by' y = 1 from commutatorElement_self _,
        one_zpow, one_mul, show (by' x)⁻¹ = ⁅x,y⁆ from commutatorElement_inv _ _]
      exact hi
    have hr : g * e⁻¹ ∈ R := by
      apply mem_centralizer_iff.mpr
      intro t ht
      apply commutatorElement_eq_one_iff_mul_comm.mp
      rcases (show t = x ∨ t = y from ht) with rfl|rfl
      · change bx (g * e⁻¹) = 1
        rw [map_mul, map_inv, he1, mul_inv_cancel]
      · change by' (g * e⁻¹) = 1
        rw [map_mul, map_inv, he2, mul_inv_cancel]
    exact ⟨⟨_,hr⟩,⟨e,he⟩,inv_mul_cancel_right _ _⟩
  · intro ht
    have h : y ∈ R := ht ▸ mem_top y
    exact hxy (commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_centralizer_iff.mp h x (by simp)))

namespace Cover

variable {R E : Subgroup G} (h : Cover R E)

lemma comm (h : Cover R E) (r : R) (e : E) : Commute r.val e.val :=
  mem_centralizer_iff.mp (h.commute e.property) r.val r.property

lemma center_iff (h : Cover R E) {r : R} : r ∈ center R ↔ r.val ∈ center G := by
  constructor
  · intro hr
    apply mem_center_iff.mpr
    intro g
    obtain ⟨s,e,rfl⟩ := h.cover g
    exact (show Commute s.val r.val from congrArg Subtype.val
      (mem_center_iff.mp hr s)).mul_left (h.comm r e).symm
  · intro hr
    exact mem_center_iff.mpr fun s => Subtype.ext (mem_center_iff.mp hr s.val)

lemma center_card (h : Cover R E) (hc : center G ≤ R) : Nat.card (center R) = Nat.card (center G) := by
  have he : center R = (center G).subgroupOf R := by
    ext r
    exact h.center_iff
  rw [he]
  exact Nat.card_congr (subgroupOfEquivOfLe hc).toEquiv

end Cover

end KernelElem
end

section
namespace KernelElem

open Subgroup
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

lemma phi_subgroup (hp : IsPGroup p G) {R : Subgroup G} {r : R}
    (hr : r ∈ phi R) : r.val ∈ phi G := by
  have := hp.isNilpotent
  apply mem_phi.mpr
  intro M hm
  have : M.Normal :=
    NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hm
  have hd : (M.subgroupOf R).index ∣ p := by
    rw [← hp.isCoatom_iff_index_eq_prime.mp hm]
    exact relIndex_dvd_index_of_normal (H := M) (K := R)
  apply mem_subgroupOf.mp
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hd with h|h
  · rw [index_eq_one.mp h]
    exact mem_top _
  · exact mem_phi.mp hr _ (isCoatom_of_index_prime (h.symm ▸ (Fact.out : p.Prime)))

namespace Cover

variable {R E : Subgroup G}

/-- An automorphism of a factor fixing its center pointwise extends by
the identity across the other factor. -/
theorem extend (h : Cover R E) (a : MulAut R)
    (ha : ∀ r ∈ center R, a r = r) :
    ∃ b : MulAut G, ∀ r : R, ∀ e : E, b (r.val * e.val) = (a r).val * e.val := by
  have congr (r s : R) (e f : E) (he : r.val * e.val = s.val * f.val) :
      (a r).val * e.val = (a s).val * f.val := by
    have hr : (s⁻¹ * r : R).val = f.val * e.val⁻¹ := by
      change s.val⁻¹ * r.val = f.val * e.val⁻¹
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, he, inv_mul_cancel_left]
    have hc : s⁻¹ * r ∈ center R := by
      apply mem_center_iff.mpr
      intro t
      apply Subtype.ext
      change t.val * (s⁻¹ * r : R).val = (s⁻¹ * r : R).val * t.val
      rw [hr]
      exact h.comm t (f * e⁻¹)
    have ht := congrArg Subtype.val (ha _ hc)
    rw [map_mul, map_inv,hr,coe_mul,coe_inv] at ht
    rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc,ht,inv_mul_cancel_right]
  choose r e he using h.cover
  let b (g : G) := (a (r g)).val * (e g).val
  have hb (s : R) (f : E) : b (s.val * f.val) = (a s).val * f.val :=
    congr _ _ _ _ (he _)
  have hm (x y : G) : b (x * y) = b x * b y := by
    obtain ⟨s,f,rfl⟩ := h.cover x
    obtain ⟨t,k,rfl⟩ := h.cover y
    rw [hb s f,hb t k]
    have hs : s.val * f.val * (t.val * k.val) = (s * t : R).val * (f * k : E).val := by
      rw [coe_mul,coe_mul,mul_assoc,← mul_assoc f.val, ← (h.comm t f).eq,mul_assoc,mul_assoc]
    rw [hs,hb,map_mul,coe_mul,coe_mul,mul_assoc (a s).val f.val,
      ← mul_assoc f.val, ← (h.comm (a t) f).eq,mul_assoc,mul_assoc]
  let d := MonoidHom.mk' b hm
  have hs : Function.Surjective d := by
    intro y
    obtain ⟨s,f,rfl⟩ := h.cover y
    obtain ⟨u,rfl⟩ := a.surjective s
    exact ⟨u.val * f.val,hb u f⟩
  exact ⟨MulEquiv.ofBijective d ⟨Finite.injective_iff_surjective.mpr hs,hs⟩, hb⟩

theorem rigid (h : Cover R E) (hp : IsPGroup p G)
    (he : R = centralizer (E : Set G)) (hg : Rigid G) : Rigid R := by
  intro a ha hφ
  obtain ⟨b,hb⟩ := h.extend a ha
  have hbR (r : R) : b r.val = (a r).val := by simpa using hb r 1
  have hbE (e : E) : b e.val = e.val := by simpa using hb 1 e
  have hbZ : ∀ g ∈ center G, b g = g := by
    intro g hg
    have hr : g ∈ R := he ▸ center_le_centralizer _ hg
    let r : R := ⟨g,hr⟩
    exact (hbR r).trans (congrArg Subtype.val (ha r (h.center_iff.mpr hg)))
  have hbφ : ∀ x, b x * x⁻¹ ∈ phi G := by
    intro x
    obtain ⟨r,e,rfl⟩ := h.cover x
    rw [hb,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    exact phi_subgroup hp (hφ r)
  obtain ⟨w,hw⟩ := hg b hbZ hbφ
  have hwR : w ∈ R := by
    rw [he]
    apply mem_centralizer_iff.mpr
    intro e he'
    have hfix : b e = e := hbE ⟨e,he'⟩
    rw [hw,MulAut.conj_apply] at hfix
    exact (mul_inv_eq_iff_eq_mul.mp hfix).symm
  refine ⟨⟨w,hwR⟩,MulEquiv.ext fun r => Subtype.ext ?_⟩
  rw [← hbR,hw,MulAut.conj_apply]
  rfl

end Cover

end KernelElem
end

section
namespace KernelElem

open Subgroup
open scoped commutatorElement

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]

lemma commutator_phi (hp : IsPGroup p G) (x y : G) : ⁅x,y⁆ ∈ phi G := by
  have := hp.isNilpotent
  apply mem_phi.mpr
  intro M hm
  have : M.Normal :=
    NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hm
  have := isCyclic_of_prime_card (M.index_eq_card.symm.trans (hp.isCoatom_iff_index_eq_prime.mp hm))
  let inst := IsCyclic.commGroup (α := G ⧸ M)
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' M ⁅x,y⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

lemma line {A : Subgroup G} (hA : Nat.card A = p)
    (hex : ∀ x ∈ A, x ^ p = 1) {x : G} (hx : x ∈ A) (hne : x ≠ 1) :
    zpowers x = A := by
  apply eq_of_le_of_card_ge (zpowers_le.mpr hx)
  rw [hA, Nat.card_zpowers, orderOf_eq_prime (hex x hx) hne]

lemma center_in_phi (hp : IsPGroup p G) (hz : Nat.card (center G) = p)
    (hex : ∀ x ∈ center G, x ^ p = 1) (hn : ¬ IsMulCommutative G) :
    center G ≤ phi G := by
  have hd : _root_.commutator G ≠ ⊥ := mt (commutator_eq_bot_iff G).mp hn
  have hle : _root_.commutator G ≤ phi G :=
    commutator_le.mpr fun x _ y _ => commutator_phi hp x y
  by_cases h : _root_.commutator G ≤ center G
  · have := (_root_.commutator G).nontrivial_iff_ne_bot.mpr hd
    obtain ⟨x,hx⟩ := exists_ne (1 : _root_.commutator G)
    rw [← line hz hex (h x.property) (fun h => hx (Subtype.ext h))]
    exact zpowers_le.mpr (hle x.property)
  · obtain ⟨x,hx,hne⟩ := CentralLift.central_element hp h
    rw [← line hz hex hx.2 hne]
    exact zpowers_le.mpr (hle hx.1)

omit [Finite G] in
lemma Cover.class_two {R E : Subgroup G} (h : Cover R E)
    (hE : E ≤ upperCentralSeries G 2) (hr : ∀ x y : R, ⁅x,y⁆ ∈ center R) :
    ∀ x y : G, ⁅x,y⁆ ∈ center G := by
  have hk (r : R) : r.val ∈ upperCentralSeries G 2 := by
    apply mem_z2.mpr
    intro y
    obtain ⟨s,e,rfl⟩ := h.cover y
    have he : e.val * r.val⁻¹ = r.val⁻¹ * e.val := (h.comm r e).inv_left.symm
    rw [commutatorElement_def, mul_inv_rev, ← mul_assoc, ← mul_assoc r.val, mul_assoc _ e.val,
      he, ← mul_assoc, mul_inv_cancel_right]
    exact h.center_iff.mp (hr r s)
  intro x
  obtain ⟨r,e,rfl⟩ := h.cover x
  exact mem_z2.mp ((upperCentralSeries G 2).mul_mem (hk r) (hE e.property))

/-- The splitting implication for finite abelian p-group kernels is the
only cohomological input to the induction. -/
def SplitInput (p : ℕ) : Prop :=
  ∀ {H : Type u} [Group H] [Finite H], IsPGroup p H → Splits H

theorem class_two {G : Type u} [Group G] [Finite G] (hs : SplitInput.{u} p) (hp : IsPGroup p G) (h : Rigid G)
    (hz : center G ≤ phi G) (hex : ∀ x ∈ center G, x ^ p = 1) :
    ∀ x y : G, ⁅x,y⁆ ∈ center G := by
  cases subsingleton_or_nontrivial G with
  | inl hsub => exact fun x y => mem_center_iff.mpr fun _ => hsub.elim _ _
  | inr hne =>
    obtain ⟨hc,x,hx,y,hy,hxy,hgen⟩ := h.pair hp hz hex (hs hp)
    obtain ⟨R,E,he,hr,he',hrt,hzR,_⟩ := cover_pair hx hy hxy hgen
    apply he.class_two he'
    by_cases hab : IsMulCommutative R
    · intro x y
      rw [center_eq_top]
      exact mem_top _
    have hrc := (he.center_card hzR).trans hc
    have hre : ∀ x ∈ center R, x ^ p = 1 := fun r hr =>
      Subtype.ext (hex _ (he.center_iff.mp hr))
    have hpR := hp.to_subgroup R
    have hlt : Nat.card R < Nat.card G :=
      Nat.lt_of_le_of_ne R.card_le_card_group (mt R.card_eq_iff_eq_top.mp hrt)
    exact class_two hs hpR (he.rigid hp hr h) (center_in_phi hpR hrc hre hab) hre
termination_by Nat.card G

lemma phi_in_center (hz : Nat.card (center G) = p)
    (hex : ∀ x ∈ center G, x ^ p = 1) (h2 : ∀ x y : G, ⁅x,y⁆ ∈ center G) :
    phi G ≤ center G := by
  intro x hx
  apply mem_center_iff.mpr
  intro y
  apply commutatorElement_eq_one_iff_mul_comm.mp
  by_contra hn
  let f := bracket (h2 y)
  have hr : f.range = center G := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      exact h2 _ _
    · rw [← line hz hex (h2 y x) hn]
      exact zpowers_le.mpr (MonoidHom.mem_range.mpr ⟨x,rfl⟩)
  have hm : IsCoatom f.ker := by
    apply isCoatom_of_index_prime
    rw [index_ker,hr,hz]
    exact Fact.out
  exact hn (MonoidHom.mem_ker.mp (mem_phi.mp hx _ hm))

theorem Rigid.extraspecial [Nontrivial G] (h : Rigid G)
    (hs : SplitInput.{u} p) (hp : IsPGroup p G)
    (hz : center G ≤ phi G) (hex : ∀ x ∈ center G, x ^ p = 1) :
    Nat.card (center G) = p ∧ _root_.commutator G = center G ∧ phi G = center G := by
  obtain ⟨hc,x,_,y,_,_,hgen⟩ := h.pair hp hz hex (hs hp)
  have h2 := class_two hs hp h hz hex
  refine ⟨hc, le_antisymm (commutator_le.mpr fun _ _ _ _ => h2 _ _) ?_,
    le_antisymm (phi_in_center hc hex h2) hz⟩
  rw [← hgen]
  exact zpowers_le.mpr (commutator_mem_commutator (mem_top x) (mem_top y))

end KernelElem
end

/-! ## Rigidity at a vertex of a p-group cycle -/

section
namespace Periods
open Subgroup KernelElem NextOuter

variable {G : Type} [Group G] [Finite G] {n p : ℕ} [Fact p.Prime]

lemma direct_next [Nontrivial (MulAut G)] (hp : IsPGroup p G)
    (hq : IsPGroup p (MulAut G)) (he : ∀ z ∈ center G, z ^ p = 1)
    (hf : ¬ center G ≤ phi G) (he' : ∀ z ∈ center (MulAut G), z ^ p = 1)
    (hz : center (MulAut G) ≤ phi (MulAut G)) :
    Nat.card (MulAut G) ≤ Nat.card (MulAut (MulAut G)) := by
  obtain ⟨R,A,e,hr,ha,hc,hh,_⟩ := separate hp hq he hf
  let t := MulAut.congr e
  have hb := direct_successor hr ha hc hh (hq.of_equiv t)
    (center_transport t he') (center_phi_transport t hz)
  exact (Nat.card_congr t.toEquiv).le.trans
    (hb.trans (Nat.card_congr (MulAut.congr t).toEquiv).ge)

/-- At some stage the center lies in the Frattini subgroup and all
automorphisms fixing those two layers pointwise are inner. -/
theorem periodic_rigid (r : term G n ≃* G) (hn : 0 < n)
    (hp : ∀ i < n, IsPGroup p (term G i)) (nt : ∀ i, Nontrivial (term G i)) :
    ∃ i, Rigid (term G i) ∧ center (term G i) ≤ phi (term G i) := by
  by_contra! h
  have he := elementary_centers r hn hp
  have hpa := all_p r hn hp
  have hm (i : ℕ) : Nat.card (term G (i+1)) ≤ Nat.card (term G (i+2)) := by
    have nt' : Nontrivial (MulAut (term G i)) := nt (i+1)
    have nt'' : Nontrivial (MulAut (term G (i+1))) := nt (i+2)
    by_cases hz : center (term G (i+1)) ≤ phi (term G (i+1))
    · by_cases hf : center (term G i) ≤ phi (term G i)
      · exact regular_growth (hpa i) (hpa (i+1)) (he i) (he (i+1)) hf hz (fun hr => h i hr hf)
      · exact direct_next (hpa i) (hpa (i+1)) (he i) hf (he (i+1)) hz
    · exact (NextOuter.strict (hpa (i+1)) (hpa (i+2)) (he (i+1)) hz).le
  have hc := constant_orders r hn hm
  have hz (i : ℕ) : center (term G i) ≤ phi (term G i) := by
    by_contra hz
    have nt' : Nontrivial (MulAut (term G i)) := nt (i+1)
    exact (NextOuter.strict (hpa i) (hpa (i+1)) (he i) hz).ne (hc i)
  exact impossible_regular hpa he nt (fun i hr => h i hr (hz i)) hz hc

theorem periodic_extraspecial (r : term G n ≃* G) (hn : 0 < n)
    (hp : ∀ i < n, IsPGroup p (term G i)) (nt : ∀ i, Nontrivial (term G i)) :
    ∃ i, Nat.card (center (term G i)) = p ∧
      _root_.commutator (term G i) = center (term G i) ∧ phi (term G i) = center (term G i) := by
  obtain ⟨i,hi,hz⟩ := periodic_rigid r hn hp nt
  have := nt i
  exact ⟨i,hi.extraspecial (fun hg => KernelElem.splits hg) (all_p r hn hp i)
    hz (elementary_centers r hn hp i)⟩

end Periods
end

/-! ## Automorphisms of extraspecial groups -/

section
namespace KernelElem

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G]

/-- Collection of words in a pair commuting with a common subgroup. -/
lemma collect {a b : G} {D : Subgroup G} (ha : a ∈ centralizer (D : Set G))
    (hb : b ∈ centralizer (D : Set G)) (hc : ⁅a,b⁆ ∈ D) {g : G}
    (hg : g ∈ closure ({a,b} ∪ (D : Set G))) :
    ∃ i j : ℕ, ∃ d ∈ D, d * a ^ i * b ^ j = g := by
  let W := fun u : G => ∃ i j : ℕ, ∃ d ∈ D, d * a ^ i * b ^ j = u
  have hbc : ⁅b,a⁆ ∈ D := by rw [← commutatorElement_inv]; exact inv_mem hc
  have step (x : G) (hx : x ∈ ({a,b} ∪ (D : Set G))) (u : G) (hu : W u) :
      W (x * u) := by
    obtain ⟨i,j,d,hd,rfl⟩ := hu
    rcases hx with ((rfl | he) | hx)
    · refine ⟨i+1,j,d,hd,?_⟩
      rw [pow_succ',← mul_assoc,mem_centralizer_iff.mp ha d hd,mul_assoc,mul_assoc,mul_assoc d]
    · have hxb : x = b := he
      subst x
      have hcomm : Commute a ⁅b,a⁆ := (mem_centralizer_iff.mp ha _ hbc).symm
      have hi : ⁅b,a ^ i⁆ ∈ D := by
        rw [← hcomm.commutatorElement_pow_right]
        exact pow_mem hbc _
      refine ⟨i,j+1,d * ⁅b,a ^ i⁆,mul_mem hd hi,?_⟩
      rw [pow_succ',commutatorElement_def,← mul_assoc b (d * a ^ i),← mul_assoc b d,← mem_centralizer_iff.mp hb d hd]
      group
    · exact ⟨i,j,x * d,mul_mem hx hd,by simp only [mul_assoc]⟩
  change W g
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0,0,1,one_mem _,by simp⟩
  | mul_left x hx y _ ih => exact step x hx y ih
  | inv_mul_cancel x hx y _ ih =>
    have hpow : ∀ n : ℕ, W (x ^ n * y) := by
      intro n
      induction n with
      | zero => simpa using ih
      | succ n ih => rw [pow_succ',mul_assoc]; exact step x hx _ ih
    have he : x ^ (orderOf x - 1) = x⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
    rw [← he]
    exact hpow _

omit [Finite G] in
/-- The centralizer of a noncommuting pair and the pair itself generate. -/
lemma pair_generates {x y : G} (h2 : ∀ x y : G, ⁅x,y⁆ ∈ center G)
    (hgen : zpowers ⁅x,y⁆ = center G) {K : Subgroup G}
    (hx : x ∈ K) (hy : y ∈ K) (hc : centralizer ({x,y} : Set G) ≤ K) : K = ⊤ := by
  apply top_unique
  intro g _
  let bx := bracket (h2 x)
  let by' := bracket (h2 y)
  have hxg : bx g ∈ zpowers ⁅x,y⁆ := hgen ▸ h2 x g
  have hyg : by' g ∈ zpowers ⁅x,y⁆ := hgen ▸ h2 y g
  obtain ⟨j,hj⟩ := mem_zpowers_iff.mp hxg
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp hyg
  let e := y ^ j * (x⁻¹) ^ i
  have he : e ∈ K := K.mul_mem (K.zpow_mem hy _) (K.zpow_mem (K.inv_mem hx) _)
  have he1 : bx e = bx g := by
    unfold e
    rw [map_mul, map_zpow, map_zpow, map_inv, show bx x = 1 from commutatorElement_self _,
      inv_one, one_zpow, mul_one]
    exact hj
  have he2 : by' e = by' g := by
    unfold e
    rw [map_mul, map_zpow, map_zpow, map_inv, show by' y = 1 from commutatorElement_self _,
      one_zpow, one_mul, show (by' x)⁻¹ = ⁅x,y⁆ from commutatorElement_inv _ _]
    exact hi
  have hr : g * e⁻¹ ∈ centralizer ({x,y} : Set G) := by
    apply mem_centralizer_iff.mpr
    intro t ht
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rcases (show t = x ∨ t = y from ht) with rfl|rfl
    · change bx (g * e⁻¹) = 1
      rw [map_mul, map_inv, he1, mul_inv_cancel]
    · change by' (g * e⁻¹) = 1
      rw [map_mul, map_inv, he2, mul_inv_cancel]
  simpa using K.mul_mem (hc hr) he

end KernelElem
end

section
namespace KernelElem

open Subgroup
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- A homomorphism specified on a noncommuting pair and on their
centralizer. Construct its graph, and collect words in that graph. -/
theorem pair_hom {H : Type*} [Group H] [Finite H] {x y : G} {u v : H}
    (h2 : ∀ a b : G, ⁅a,b⁆ ∈ center G)
    (hz : Nat.card (center G) = p) (hex : ∀ a ∈ center G, a ^ p = 1)
    (hne : ⁅x,y⁆ ≠ 1)
    (f : G → H) (hf1 : f 1 = 1) (hfi : ∀ a, f a⁻¹ = (f a)⁻¹)
    (hfm : ∀ a ∈ centralizer ({x,y} : Set G), ∀ b ∈ centralizer ({x,y} : Set G),
      f (a*b) = f a * f b)
    (huv : ∀ a ∈ centralizer ({x,y} : Set G), Commute u (f a) ∧ Commute v (f a))
    (hc : f ⁅x,y⁆ = ⁅u,v⁆) (hx : f (x ^ p) = u ^ p) (hy : f (y ^ p) = v ^ p) :
    ∃ a : G →* H, a x = u ∧ a y = v ∧ ∀ r ∈ centralizer ({x,y} : Set G), a r = f r := by
  let R := centralizer ({x,y} : Set G)
  let D : Subgroup (G × H) := {
    carrier := {w | w.1 ∈ R ∧ f w.1 = w.2}
    one_mem' := ⟨R.one_mem,hf1⟩
    mul_mem' := by
      rintro ⟨a,b⟩ ⟨c,d⟩ ⟨ha,he⟩ ⟨hc,hf⟩
      exact ⟨R.mul_mem ha hc,(hfm a ha c hc).trans (congrArg₂ (· * ·) he hf)⟩
    inv_mem' := by
      rintro ⟨a,b⟩ ⟨ha,he⟩
      exact ⟨R.inv_mem ha,(hfi a).trans (congrArg Inv.inv he)⟩ }
  let A := (x,u)
  let B := (y,v)
  let L := closure ({A,B} ∪ (D : Set (G × H)))
  have hA : A ∈ centralizer (D : Set (G × H)) := by
    apply mem_centralizer_iff.mpr
    rintro ⟨a,b⟩ ⟨ha,he⟩
    refine Prod.ext (mem_centralizer_iff.mp ha x (by simp)).symm ?_
    change a ∈ R at ha
    change f a = b at he
    change b * u = u * b
    rw [← he]
    exact (huv a ha).1.symm
  have hB : B ∈ centralizer (D : Set (G × H)) := by
    apply mem_centralizer_iff.mpr
    rintro ⟨a,b⟩ ⟨ha,he⟩
    refine Prod.ext (mem_centralizer_iff.mp ha y (by simp)).symm ?_
    change f a = b at he
    change b * v = v * b
    rw [← he]
    exact (huv a ha).2.symm
  have hAB : ⁅A,B⁆ ∈ D := ⟨center_le_centralizer _ (h2 x y),hc⟩
  have hzpow (a : G) : a ^ p ∈ center G := by
    apply mem_center_iff.mpr
    intro b
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← (show Commute a ⁅b,a⁆ from mem_center_iff.mp (h2 b a) a).commutatorElement_pow_right]
    exact hex _ (h2 b a)
  have hAp : A ^ p ∈ D := by
    change (A ^ p).1 ∈ R ∧ f (A ^ p).1 = (A ^ p).2
    simp only [A, Prod.pow_fst, Prod.pow_snd]
    exact ⟨center_le_centralizer _ (hzpow x),hx⟩
  have hBp : B ^ p ∈ D := by
    change (B ^ p).1 ∈ R ∧ f (B ^ p).1 = (B ^ p).2
    simp only [B, Prod.pow_fst, Prod.pow_snd]
    exact ⟨center_le_centralizer _ (hzpow y),hy⟩
  let fst := (MonoidHom.fst G H).comp L.subtype
  let snd := (MonoidHom.snd G H).comp L.subtype
  have ma : A ∈ L := subset_closure (Or.inl (by simp))
  have mb : B ∈ L := subset_closure (Or.inl (by simp))
  have md : D ≤ L := fun _ h => subset_closure (Or.inr h)
  have hline := line hz hex (h2 x y) hne
  have hs : Function.Surjective fst := by
    apply MonoidHom.range_eq_top.mp
    apply pair_generates h2 hline (MonoidHom.mem_range.mpr ⟨⟨A,ma⟩,rfl⟩)
      (MonoidHom.mem_range.mpr ⟨⟨B,mb⟩,rfl⟩)
    exact fun r hr => MonoidHom.mem_range.mpr ⟨⟨(r,f r),md ⟨hr,rfl⟩⟩,rfl⟩
  have hi : Function.Injective fst := by
    apply (injective_iff_map_eq_one _).mpr
    intro z he
    obtain ⟨i,j,d,hd,hw⟩ := collect hA hB hAB z.property
    have h0 : d.1 * x ^ i * y ^ j = 1 := by
      have hw' := (congrArg Prod.fst hw).trans (show z.val.1 = 1 from he)
      simpa only [A,B,Prod.fst_mul,Prod.pow_fst] using hw'
    have hdr : d.1 ∈ R := hd.1
    have hdiv (a : G) (ha : a ∈ ({x,y} : Set G)) :
        ⁅a,x⁆ ^ i * ⁅a,y⁆ ^ j = 1 := by
      let t := bracket (h2 a)
      have htd : t d.1 = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
        (mem_centralizer_iff.mp hdr a ha)
      have eq := congrArg t h0
      rw [map_mul,map_mul,htd,one_mul,map_pow,map_pow,map_one] at eq
      exact eq
    have hj := hdiv x (by simp)
    have hi := hdiv y (by simp)
    rw [commutatorElement_self,one_pow,one_mul,← orderOf_dvd_iff_pow_eq_one,
      orderOf_eq_prime (hex _ (h2 x y)) hne] at hj
    rw [commutatorElement_self,one_pow,mul_one,← commutatorElement_inv,inv_pow,inv_eq_one,
      ← orderOf_dvd_iff_pow_eq_one,orderOf_eq_prime (hex _ (h2 x y)) hne] at hi
    have hzD : z.val ∈ D := by
      obtain ⟨k,rfl⟩ := hi
      obtain ⟨l,rfl⟩ := hj
      rw [← hw,pow_mul,pow_mul]
      exact D.mul_mem (D.mul_mem hd (D.pow_mem hAp _)) (D.pow_mem hBp _)
    exact Subtype.ext (Prod.ext he (hzD.2.symm.trans ((congrArg f he).trans hf1)))
  let e := MulEquiv.ofBijective fst ⟨hi,hs⟩
  let t := snd.comp e.symm.toMonoidHom
  have ha (z : L) : t (fst z) = snd z := by
    change snd (e.symm (e z)) = snd z
    rw [e.symm_apply_apply]
  exact ⟨t,ha ⟨A,ma⟩,ha ⟨B,mb⟩,fun r hr => ha ⟨(r,f r),md ⟨hr,rfl⟩⟩⟩

/-- An automorphism specified on a noncommuting pair and on their
centralizer. Construct its graph, and collect words in that graph. -/
theorem transform {x y u v : G}
    (h2 : ∀ a b : G, ⁅a,b⁆ ∈ center G)
    (hz : Nat.card (center G) = p) (hex : ∀ a ∈ center G, a ^ p = 1)
    (hne : ⁅x,y⁆ ≠ 1)
    (f : G → G) (hf1 : f 1 = 1) (hfi : ∀ a, f a⁻¹ = (f a)⁻¹)
    (hfm : ∀ a ∈ centralizer ({x,y} : Set G), ∀ b ∈ centralizer ({x,y} : Set G),
      f (a*b) = f a * f b)
    (hfs : ∀ a ∈ centralizer ({x,y} : Set G), ∃ b ∈ centralizer ({x,y} : Set G), f b = a)
    (huv : ∀ a ∈ centralizer ({x,y} : Set G), Commute u (f a) ∧ Commute v (f a))
    (hgen : ∀ K : Subgroup G, u ∈ K → v ∈ K → x ∈ K ∧ y ∈ K)
    (hc : f ⁅x,y⁆ = ⁅u,v⁆) (hx : f (x ^ p) = u ^ p) (hy : f (y ^ p) = v ^ p) :
    ∃ a : MulAut G, a x = u ∧ a y = v := by
  obtain ⟨a,ha,hb,hr⟩ := pair_hom h2 hz hex hne f hf1 hfi hfm huv hc hx hy
  have hs : Function.Surjective a := by
    obtain ⟨hx',hy'⟩ := hgen a.range (MonoidHom.mem_range.mpr ⟨x,ha⟩)
      (MonoidHom.mem_range.mpr ⟨y,hb⟩)
    apply MonoidHom.range_eq_top.mp
    apply pair_generates h2 (line hz hex (h2 x y) hne) hx' hy'
    intro r hm
    obtain ⟨b,hb',rfl⟩ := hfs r hm
    exact MonoidHom.mem_range.mpr ⟨b,hr b hb'⟩
  exact ⟨MulEquiv.ofBijective a ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,ha,hb⟩

end KernelElem
end

section
namespace KernelElem

open Subgroup
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

lemma orbit_prime (hp : IsPGroup p (MulAut G)) {q : ℕ} [Fact q.Prime]
    (a : MulAut G) (x : G) (h : (a ^ q) x = x) (hn : a x ≠ x) : q = p := by
  have hi (n : ℕ) (z : G) : a^[n] z = (a ^ n) z := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply,ih,pow_succ,MulAut.mul_apply]
  have hq : Function.IsPeriodicPt a q x := (hi q x).trans h
  obtain ⟨k,hk⟩ := hp a
  have he : Function.IsPeriodicPt a (p ^ k) x :=
    (hi _ x).trans (by rw [hk]; rfl)
  have hd := he.minimalPeriod_dvd
  rw [Function.minimalPeriod_eq_prime hq hn] at hd
  exact Nat.prime_eq_prime_of_dvd_pow Fact.out Fact.out hd

lemma inverting (hp : IsPGroup p (MulAut G)) (a : MulAut G)
    (x : G) (h : a x = x⁻¹) (hG : IsPGroup p G) (hne : x ≠ 1) : p = 2 := by
  by_cases h1 : a x = x
  · have ht : x ^ 2 = 1 := by rw [sq]; exact (congrArg (· * x) (h1.symm.trans h)).trans (inv_mul_cancel x)
    have hord := orderOf_eq_prime ht hne
    obtain ⟨k,hk⟩ := hG x
    exact (Nat.prime_eq_prime_of_dvd_pow (q := p) (p := 2) Fact.out Fact.out
      (hord ▸ orderOf_dvd_of_pow_eq_one hk)).symm
  · exact (orbit_prime hp (q := 2) a x (by
      rw [sq,MulAut.mul_apply,h,map_inv,h,inv_inv]) h1).symm

lemma mul_power (h2 : ∀ a b : G, ⁅a,b⁆ ∈ center G)
    (x y : G) (n : ℕ) :
    (x*y)^n = ⁅y,x⁆ ^ (n.choose 2) * x^n * y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : y^n * x = ⁅y,x⁆ ^ n * x * y^n := by
      have hc : Commute y ⁅y,x⁆ := mem_center_iff.mp (h2 y x) y
      rw [hc.commutatorElement_pow_left, commutatorElement_def, inv_mul_cancel_right,
        inv_mul_cancel_right]
    have hcen := mem_center_iff.mp ((center G).pow_mem (h2 y x) n) (⁅y,x⁆ ^ (n.choose 2) * x^n)
    rw [pow_succ,ih,← mul_assoc, mul_assoc _ (y^n) x, hm, Nat.choose_succ_succ,
      Nat.choose_one_right,pow_add,pow_succ x,pow_succ y]
    simp only [← mul_assoc]
    rw [hcen]
    simp only [mul_assoc]

lemma odd_power (h2 : ∀ a b : G, ⁅a,b⁆ ∈ center G)
    (hex : ∀ x ∈ center G, x ^ p = 1) (hodd : p ≠ 2) (x y : G) :
    (x*y)^p = x^p * y^p := by
  have hp := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hodd
  obtain ⟨k,hk⟩ : ∃ k, p - 1 = k * 2 := ⟨p / 2,by omega⟩
  rw [mul_power h2, Nat.choose_two_right, hk, ← mul_assoc, Nat.mul_div_cancel _ (by decide),
    pow_mul, hex _ (h2 y x),one_pow,one_mul]

omit [Fact p.Prime] in
lemma power_central (h2 : ∀ a b : G, ⁅a,b⁆ ∈ center G)
    (hex : ∀ x ∈ center G, x ^ p = 1) (x : G) : x^p ∈ center G := by
  apply mem_center_iff.mpr
  intro y
  apply commutatorElement_eq_one_iff_mul_comm.mp
  let b := bracket (h2 y)
  exact (map_pow b x p).trans (hex _ (h2 y x))

variable [Finite G]

lemma odd_comm (hG : IsPGroup p G) (hp : IsPGroup p (MulAut G))
    (h2 : ∀ a b : G, ⁅a,b⁆ ∈ center G)
    (hz : Nat.card (center G) = p) (hex : ∀ a ∈ center G, a ^ p = 1)
    (hodd : p ≠ 2) {x y : G} (hx : x^p = 1) (hy : y^p = 1) : Commute x y := by
  by_contra hn
  have hne : ⁅x,y⁆ ≠ 1 := mt commutatorElement_eq_one_iff_commute.mp hn
  have hc : ⁅x,y⁆ = ⁅x⁻¹,y⁻¹⁆ := by
    let bx := bracket (h2 x)
    let b := bracket (h2 y⁻¹)
    rw [← commutatorElement_inv (y⁻¹) (x⁻¹)]
    change ⁅x,y⁆ = (b (x⁻¹))⁻¹
    rw [map_inv,inv_inv]
    change ⁅x,y⁆ = ⁅y⁻¹,x⁆
    rw [← commutatorElement_inv x (y⁻¹)]
    exact ((congrArg Inv.inv (map_inv bx y)).trans (inv_inv _)).symm
  obtain ⟨a,ha,_⟩ := transform (x := x) (y := y) (u := x⁻¹) (v := y⁻¹)
    h2 hz hex hne id rfl (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun r hr => ⟨r,hr,rfl⟩)
    (fun r hr => ⟨(show Commute x r from mem_centralizer_iff.mp hr x (by simp)).inv_left,
      (show Commute y r from mem_centralizer_iff.mp hr y (by simp)).inv_left⟩)
    (fun K hu hv => ⟨K.inv_mem_iff.mp hu,K.inv_mem_iff.mp hv⟩)
    hc (by simp [inv_pow,hx]) (by simp [inv_pow,hy])
  exact hodd (inverting hp a x ha hG (fun h => hne (by rw [h,commutatorElement_one_left])))

lemma adjust (h2 : ∀ a b : G, ⁅a,b⁆ ∈ center G)
    (hz : Nat.card (center G) = p) (hex : ∀ a ∈ center G, a ^ p = 1)
    (hodd : p ≠ 2) {r : G} (hr : r^p ≠ 1) (y : G) :
    ∃ k : ℤ, (y * r^k)^p = 1 := by
  have hm : (y^p)⁻¹ ∈ zpowers (r^p) := by
    rw [line hz hex (power_central h2 hex r) hr]
    exact inv_mem (power_central h2 hex y)
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hm
  refine ⟨k,?_⟩
  rw [odd_power h2 hex hodd,← zpow_natCast (r ^ k), ← zpow_mul, mul_comm k,
    zpow_mul,zpow_natCast,hk,mul_inv_cancel]

lemma odd_pair (hG : IsPGroup p G) (hp : IsPGroup p (MulAut G))
    (h2 : ∀ a b : G, ⁅a,b⁆ ∈ center G)
    (hz : Nat.card (center G) = p) (hex : ∀ a ∈ center G, a ^ p = 1)
    (hodd : p ≠ 2) {x y : G} (hne : ⁅x,y⁆ ≠ 1) (hx : x^p = 1) : False := by
  let R := centralizer ({x,y} : Set G)
  have hrp : ∀ r ∈ R, r^p = 1 := by
    intro r hr
    by_contra h
    obtain ⟨k,hk⟩ := adjust h2 hz hex hodd h y
    have h1 := odd_comm hG hp h2 hz hex hodd hx hk
    have h2' : Commute x r := mem_centralizer_iff.mp hr x (by simp)
    apply hne
    apply commutatorElement_eq_one_iff_commute.mpr
    simpa using h1.mul_right (h2'.zpow_right k).inv_right
  have hfm : ∀ a ∈ R, ∀ b ∈ R, (a*b)⁻¹ = a⁻¹*b⁻¹ := by
    intro a ha b hb
    rw [mul_inv_rev]
    exact (odd_comm hG hp h2 hz hex hodd (hrp b hb) (hrp a ha)).inv_left.inv_right
  have hc : ⁅x,y⁆⁻¹ = ⁅x,y⁻¹⁆ := (map_inv (bracket (h2 x)) y).symm
  obtain ⟨a,_,ha⟩ := transform (x := x) (y := y) (u := x) (v := y⁻¹)
    h2 hz hex hne Inv.inv inv_one (fun _ => rfl) hfm
    (fun r hr => ⟨r⁻¹,R.inv_mem hr,inv_inv r⟩)
    (fun r hr => ⟨(show Commute x r from mem_centralizer_iff.mp hr x (by simp)).inv_right,
      (show Commute y r from mem_centralizer_iff.mp hr y (by simp)).inv_left.inv_right⟩)
    (fun K hu hv => ⟨hu,K.inv_mem_iff.mp hv⟩)
    hc (by rw [hx,inv_one]) (inv_pow _ _).symm
  exact hodd (inverting hp a y ha hG (fun h => hne (by rw [h,commutatorElement_one_right])))

theorem two (hG : IsPGroup p G) (hp : IsPGroup p (MulAut G))
    (h2 : ∀ a b : G, ⁅a,b⁆ ∈ center G)
    (hz : Nat.card (center G) = p) (hex : ∀ a ∈ center G, a ^ p = 1)
    {x y : G} (hne : ⁅x,y⁆ ≠ 1) : p = 2 := by
  by_contra hodd
  by_cases hx : x^p = 1
  · exact odd_pair hG hp h2 hz hex hodd hne hx
  obtain ⟨k,hk⟩ := adjust h2 hz hex hodd hx y
  apply odd_pair hG hp h2 hz hex hodd (y := x) _ hk
  intro h
  have he := (commutatorElement_eq_one_iff_commute.mp h).symm
  have hxk := (Commute.refl x).zpow_right k
  apply hne
  apply commutatorElement_eq_one_iff_commute.mpr
  simpa using he.mul_right hxk.inv_right

end KernelElem
end

section
namespace KernelElem

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

lemma one_nonzero (hz : Nat.card (center G) = 2) {x y : G}
    (hx : x ∈ center G) (hy : y ∈ center G) (h1 : x ≠ 1) (h2 : y ≠ 1) : x = y := by
  obtain ⟨_,_,hu⟩ := (Nat.card_eq_two_iff' (1 : center G)).mp hz
  exact congrArg Subtype.val ((hu ⟨x,hx⟩ (fun h => h1 (congrArg Subtype.val h))).trans
    (hu ⟨y,hy⟩ (fun h => h2 (congrArg Subtype.val h))).symm)

lemma involutions_commute {x y : G} (hx : x^2 = 1) (hy : y^2 = 1)
    (hxy : (x*y)^2 = 1) : Commute x y := by
  simp only [sq] at hx hy hxy
  have h := inv_eq_of_mul_eq_one_left hxy
  rw [mul_inv_rev,inv_eq_of_mul_eq_one_left hx,inv_eq_of_mul_eq_one_left hy] at h
  exact h.symm

variable [Finite G]

/-- In the quaternion case there would be an automorphism cycling the
three nonzero cosets of the center in the subgroup generated by the pair. -/
lemma no_quaternion (hp : IsPGroup 2 (MulAut G))
    (h2 : ∀ a b : G, ⁅a,b⁆ ∈ center G)
    (hz : Nat.card (center G) = 2) (hex : ∀ a ∈ center G, a ^ 2 = 1)
    {x y : G} (hx : x^2 ≠ 1) (hy : y^2 ≠ 1) : Commute x y := by
  by_contra hn
  have hne : ⁅x,y⁆ ≠ 1 := mt commutatorElement_eq_one_iff_commute.mp hn
  have hxx := power_central h2 hex x
  have hyy := power_central h2 hex y
  have he := one_nonzero hz hxx hyy hx hy
  have hc := one_nonzero hz (h2 x y) hxx hne hx
  have hc' : ⁅y,x⁆ = ⁅x,y⁆ := by
    rw [← commutatorElement_inv]
    exact inv_eq_of_mul_eq_one_left (by rw [← sq]; exact hex _ (h2 x y))
  have hp' : y^2 = (x*y)^2 := by
    rw [mul_power h2, Nat.choose_self, pow_one, hc',hc, ← sq, hex _ hxx, one_mul]
  have hb : ⁅x,y⁆ = ⁅y,x*y⁆ := by
    let b := bracket (h2 y)
    change ⁅x,y⁆ = b (x*y)
    rw [map_mul,show b y = 1 from commutatorElement_self _,mul_one]
    exact hc'.symm
  obtain ⟨a,ha,hb⟩ := transform (x := x) (y := y) (u := y) (v := x*y)
    h2 hz hex hne id rfl (fun _ => rfl) (fun _ _ _ _ => rfl) (fun r hr => ⟨r,hr,rfl⟩)
    (fun r hr =>
      have hrx : Commute x r := mem_centralizer_iff.mp hr x (by simp)
      have hry : Commute y r := mem_centralizer_iff.mp hr y (by simp)
      ⟨hry,hrx.mul_left hry⟩)
    (fun K hu hv => ⟨by simpa using K.mul_mem hv (K.inv_mem hu),hu⟩) hb he hp'
  have h3 : (a^3) x = x := by
    rw [pow_succ,sq,MulAut.mul_apply,ha,MulAut.mul_apply,hb,map_mul,ha,hb]
    have hcy : y * x * y⁻¹ = x^2 * x := by
      rw [← MulAut.conj_apply,conj_eq_commutatorElement_mul,hc',hc]
    have he' : y * x * y = x^2 * x * y^2 := by
      rw [← hcy,mul_assoc (y*x),sq y,inv_mul_cancel_left]
    rw [← mul_assoc,he',← he,← mem_center_iff.mp hxx x,mul_assoc,← sq,hex _ hxx,mul_one]
  have hneq : a x ≠ x := by
    rw [ha]
    intro e
    exact hn (e ▸ Commute.refl x)
  exact (by decide : (3:ℕ) ≠ 2) (orbit_prime hp a x h3 hneq)

structure Dihedral (r s : G) : Prop where
  h2 : ∀ a b : G, ⁅a,b⁆ ∈ center G
  hz : Nat.card (center G) = 2
  hex : ∀ a ∈ center G, a ^ 2 = 1
  hr : r^2 ≠ 1
  hs : s^2 = 1
  hne : ⁅r,s⁆ ≠ 1
  hcent : centralizer ({r,s} : Set G) = center G
  rotations : ∀ a : G, a^2 ≠ 1 → Commute r a

theorem dihedral (hp : IsPGroup 2 (MulAut G))
    (h2 : ∀ a b : G, ⁅a,b⁆ ∈ center G)
    (hz : Nat.card (center G) = 2) (hex : ∀ a ∈ center G, a ^ 2 = 1)
    {x y : G} (hne : ⁅x,y⁆ ≠ 1) : ∃ r s : G, Dihedral r s := by
  have hn : ∀ {a b : G}, a^2 ≠ 1 → b^2 ≠ 1 → Commute a b := no_quaternion hp h2 hz hex
  obtain ⟨r,hr⟩ : ∃ r : G, r^2 ≠ 1 := by
    by_contra! h
    exact hne (commutatorElement_eq_one_iff_commute.mpr
      (involutions_commute (h x) (h y) (h (x*y))))
  obtain ⟨s,hrs⟩ : ∃ s : G, ⁅r,s⁆ ≠ 1 := by
    by_contra! h
    exact hr (hex r (mem_center_iff.mpr fun s =>
      (commutatorElement_eq_one_iff_mul_comm.mp (h s)).symm))
  have hs : s^2 = 1 := by
    by_contra h
    exact hrs (commutatorElement_eq_one_iff_commute.mpr (hn hr h))
  let R := centralizer ({r,s} : Set G)
  have hR (a : G) (ha : a ∈ R) : a^2 = 1 := by
    by_contra h
    have hc : Commute s a := mem_centralizer_iff.mp ha s (by simp)
    have hsa : (s*a)^2 ≠ 1 := by rw [hc.mul_pow,hs,one_mul]; exact h
    apply hrs
    apply commutatorElement_eq_one_iff_commute.mpr
    simpa using (hn hr hsa).mul_right (hn hr h).inv_right
  refine ⟨r,s,h2,hz,hex,hr,hs,hrs,le_antisymm ?_ (center_le_centralizer _),
    fun _ h => hn hr h⟩
  intro z hz'
  have hzr : r ∈ centralizer ({z} : Set G) :=
    mem_centralizer_iff.mpr (by
      intro t ht
      rw [show t = z from ht]
      exact (mem_centralizer_iff.mp hz' r (by simp)).symm)
  have hzs : s ∈ centralizer ({z} : Set G) :=
    mem_centralizer_iff.mpr (by
      intro t ht
      rw [show t = z from ht]
      exact (mem_centralizer_iff.mp hz' s (by simp)).symm)
  have hle : R ≤ centralizer ({z} : Set G) := by
    intro a ha
    apply mem_centralizer_iff.mpr
    intro t ht
    rw [show t = z from ht]
    exact involutions_commute (hR z hz') (hR a ha) (hR _ (R.mul_mem hz' ha))
  have ht := pair_generates h2 (line hz hex (h2 _ _) hrs) hzr hzs hle
  exact mem_center_iff.mpr fun t => (mem_centralizer_iff.mp
    (show t ∈ centralizer ({z} : Set G) by rw [ht]; exact mem_top _) z (by simp)).symm

end KernelElem
end

/-! ## The dihedral case -/

section
namespace KernelElem.Dihedral

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] {r s : G}

lemma rs (h : Dihedral r s) : ⁅r,s⁆ = r^2 :=
  one_nonzero h.hz (h.h2 r s) (power_central h.h2 h.hex r) h.hne h.hr

lemma sr (h : Dihedral r s) : ⁅s,r⁆ = r^2 := by
  rw [← commutatorElement_inv,h.rs]
  exact inv_eq_of_mul_eq_one_left (by rw [← sq]; exact h.hex _ (power_central h.h2 h.hex r))

lemma fourth (h : Dihedral r s) : r^4 = 1 := by
  rw [show (4:ℕ) = 2 * 2 from rfl,pow_mul]
  exact h.hex _ (power_central h.h2 h.hex r)

lemma third (h : Dihedral r s) : r^3 = r⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  exact h.fourth

lemma central (h : Dihedral r s) {d : G} (hd : d ∈ center G) : d = 1 ∨ d = r^2 :=
  or_iff_not_imp_left.mpr fun hn =>
    one_nonzero h.hz hd (power_central h.h2 h.hex r) hn h.hr

lemma rotations_cases (h : Dihedral r s) {d : G} (hrd : Commute r d) :
    d = 1 ∨ d = r^2 ∨ d = r ∨ d = r⁻¹ := by
  have mem (a : G) (hr : Commute r a) (hs : Commute s a) : a ∈ center G := by
    rw [← h.hcent]
    apply mem_centralizer_iff.mpr
    intro b hb
    rcases (show b = r ∨ b = s from hb) with rfl|rfl
    · exact hr
    · exact hs
  by_cases hs : Commute s d
  · rcases h.central (mem d hrd hs) with hd|hd
    · exact Or.inl hd
    · exact Or.inr (Or.inl hd)
  have h1 : ⁅s,d⁆ ≠ 1 := mt commutatorElement_eq_one_iff_commute.mp hs
  have he : ⁅s,d⁆ = ⁅s,r⁆ :=
    one_nonzero h.hz (h.h2 s d) (h.h2 s r) h1 (h.sr ▸ h.hr)
  have hsd : Commute s (d*r⁻¹) := by
    apply commutatorElement_eq_one_iff_commute.mp
    let b := bracket (h.h2 s)
    change b (d*r⁻¹) = 1
    rw [map_mul,map_inv,show b d = b r from he,mul_inv_cancel]
  have hc := mem _ (hrd.mul_right (Commute.refl r).inv_right) hsd
  rcases h.central hc with hm|hm
  · exact Or.inr (Or.inr (Or.inl (mul_inv_eq_one.mp hm)))
  · have he' := mul_inv_eq_iff_eq_mul.mp hm
    rw [← pow_succ,h.third] at he'
    exact Or.inr (Or.inr (Or.inr he'))

lemma aut_rotation (h : Dihedral r s) (a : MulAut G) : a r = r ∨ a r = r⁻¹ := by
  have hne : (a r)^2 ≠ 1 := by
    rw [← map_pow]
    exact fun e => h.hr (a.injective (e.trans (map_one a).symm))
  rcases h.rotations_cases (h.rotations _ hne) with he|he|he
  · exact (hne (by rw [he,one_pow])).elim
  · exact (hne (by rw [he,← pow_mul]; exact h.fourth)).elim
  · exact he

lemma aut_reflection (h : Dihedral r s) (a : MulAut G) :
    ∃ i : ℕ, a s = r^i * s := by
  have hn : ¬ Commute r (a s) := by
    intro hc
    have hh : Commute (a r) (a s) := by
      rcases h.aut_rotation a with he|he
      · rw [he]; exact hc
      · rw [he]; exact hc.inv_left
    exact h.hne (commutatorElement_eq_one_iff_mul_comm.mpr
      (a.injective ((map_mul a r s).trans (hh.eq.trans (map_mul a s r).symm))))
  have he : ⁅r,a s⁆ = ⁅r,s⁆ := one_nonzero h.hz (h.h2 _ _) (h.h2 _ _)
    (mt commutatorElement_eq_one_iff_commute.mp hn) h.hne
  have hm : Commute r (a s * s⁻¹) := by
    apply commutatorElement_eq_one_iff_commute.mp
    let b := bracket (h.h2 r)
    change b (a s * s⁻¹) = 1
    rw [map_mul,map_inv,show b (a s) = b s from he,mul_inv_cancel]
  rcases h.rotations_cases hm with hx|hx|hx|hx
  · exact ⟨0,by rw [pow_zero,one_mul]; exact mul_inv_eq_one.mp hx⟩
  · exact ⟨2,mul_inv_eq_iff_eq_mul.mp hx⟩
  · exact ⟨1,by rw [pow_one]; exact mul_inv_eq_iff_eq_mul.mp hx⟩
  · exact ⟨3,by rw [h.third]; exact mul_inv_eq_iff_eq_mul.mp hx⟩

lemma aut_ext [Finite G] (h : Dihedral r s) {a b : MulAut G} (hr : a r = b r) (hs : a s = b s) :
    a = b := by
  let K := a.toMonoidHom.eqLocus b.toMonoidHom
  have hline := line h.hz h.hex (h.h2 r s) h.hne
  have hr' : r ∈ K := hr
  have hs' : s ∈ K := hs
  have hk : centralizer ({r,s} : Set G) ≤ K := by
    rw [h.hcent,← hline]
    exact zpowers_le.mpr (by rw [h.rs]; exact K.pow_mem hr' _)
  have ht := pair_generates h.h2 hline hr' hs' hk
  exact MulEquiv.ext fun x => show x ∈ K by rw [ht]; exact mem_top _

variable [Finite G]

lemma aut_pair (h : Dihedral r s) :
    ∃ A B : MulAut G, A r = r ∧ A s = r*s ∧ B r = r⁻¹ ∧ B s = s := by
  have hA : ⁅r,s⁆ = ⁅r,r*s⁆ := by
    let b := bracket (h.h2 r)
    change b s = b (r*s)
    rw [map_mul,show b r = 1 from commutatorElement_self _,one_mul]
  have hB : ⁅r,s⁆ = ⁅r⁻¹,s⁆ := by
    let b := bracket (h.h2 s)
    rw [← commutatorElement_inv s r, ← commutatorElement_inv s (r⁻¹)]
    change (b r)⁻¹ = (b r⁻¹)⁻¹
    rw [map_inv,inv_inv]
    exact inv_eq_of_mul_eq_one_left (by rw [← sq]; exact h.hex _ (h.h2 s r))
  have hA2 : s ^ 2 = (r*s) ^ 2 := by
    rw [mul_power h.h2,Nat.choose_self,pow_one,h.sr,← sq,h.hex _ (power_central h.h2 h.hex r),
      one_mul]
  have hB2 : r^2 = (r⁻¹)^2 := by
    rw [inv_pow]
    exact (inv_eq_of_mul_eq_one_left (by rw [← sq]; exact h.hex _ (power_central h.h2 h.hex r))).symm
  have hcomm : ∀ u v : G, ∀ a ∈ centralizer ({r,s} : Set G), Commute u a ∧ Commute v a := by
    intro u v a ha
    rw [h.hcent] at ha
    exact ⟨mem_center_iff.mp ha _, mem_center_iff.mp ha _⟩
  obtain ⟨A,Ar,As⟩ := transform (u := r) (v := r*s) h.h2 h.hz h.hex h.hne
    id rfl (fun _ => rfl) (fun _ _ _ _ => rfl) (fun z hz => ⟨z,hz,rfl⟩)
    (hcomm _ _) (fun K hu hv => ⟨hu,by simpa using K.mul_mem (K.inv_mem hu) hv⟩)
    hA rfl hA2
  obtain ⟨B,Br,Bs⟩ := transform (u := r⁻¹) (v := s) h.h2 h.hz h.hex h.hne
    id rfl (fun _ => rfl) (fun _ _ _ _ => rfl) (fun z hz => ⟨z,hz,rfl⟩)
    (hcomm _ _) (fun K hu hv => ⟨K.inv_mem_iff.mp hu,hv⟩)
    hB hB2 rfl
  exact ⟨A,B,Ar,As,Br,Bs⟩

end KernelElem.Dihedral
end

section
namespace KernelElem

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] {r s : G}

/-- The rotation and reflection generators in the automorphism group
satisfy the same relations as the generators they act on. -/
theorem Dihedral.fixed (h : Dihedral r s) (hG : IsPGroup 2 G) :
    Nonempty (MulAut G ≃* G) := by
  classical
  obtain ⟨A,B,Ar,As,Br,Bs⟩ := h.aut_pair
  have Anr (i : ℕ) : (A^i) r = r := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ,MulAut.mul_apply,Ar,ih]
  have Ans (i : ℕ) : (A^i) s = r^i * s := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,MulAut.mul_apply,As,map_mul,Anr,ih,← mul_assoc,pow_succ']
  have A4 : (A^2)^2 = 1 := by
    rw [← pow_mul]
    apply h.aut_ext
    · exact Anr _
    · rw [Ans,show (2:ℕ)*2 = 4 from rfl,h.fourth,one_mul,MulAut.one_apply]
  have A2 : A^2 ≠ 1 := by
    intro he
    have he' := Ans 2
    rw [he,MulAut.one_apply] at he'
    exact h.hr (mul_right_cancel (he'.symm.trans (one_mul s).symm))
  have B2 : B^2 = 1 := by
    rw [sq]
    apply h.aut_ext
    · rw [MulAut.mul_apply,Br,map_inv,Br,inv_inv,MulAut.one_apply]
    · rw [MulAut.mul_apply,Bs,Bs,MulAut.one_apply]
  have hBA : Commute B (A^2) := by
    apply h.aut_ext
    · rw [MulAut.mul_apply,Anr,Br,MulAut.mul_apply,Br,map_inv,Anr]
    · rw [MulAut.mul_apply,Ans,map_mul,map_pow,Br,Bs,MulAut.mul_apply,Bs,Ans,inv_pow]
      have hi : (r^2)⁻¹ = r^2 :=
        inv_eq_of_mul_eq_one_left (by rw [← sq]; exact h.hex _ (power_central h.h2 h.hex r))
      rw [hi]
  have hAB : ⁅A,B⁆ = A^2 := by
    rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
    apply h.aut_ext
    · rw [MulAut.mul_apply,Br,map_inv,Ar,MulAut.mul_apply,Ar,MulAut.mul_apply,Br,map_inv,Anr]
    · rw [MulAut.mul_apply,Bs,As,MulAut.mul_apply,As,map_mul,MulAut.mul_apply,Br,map_inv,Anr,
        MulAut.mul_apply,Bs,Ans,sq,← mul_assoc,inv_mul_cancel_left]
  let f : G → MulAut G := fun z => if z = 1 then 1 else A^2
  have hf1 : f 1 = 1 := ite_eq_left rfl
  have hfz : f (r^2) = A^2 := ite_eq_right h.hr
  have hfi (z : G) : f z⁻¹ = (f z)⁻¹ := by
    by_cases he : z = 1
    · rw [he,inv_one,hf1,inv_one]
    · simp only [f,inv_eq_one,he,ite_false]
      exact (inv_eq_of_mul_eq_one_left (by rw [← sq]; exact A4)).symm
  have hfm : ∀ a ∈ centralizer ({r,s} : Set G), ∀ b ∈ centralizer ({r,s} : Set G),
      f (a*b) = f a * f b := by
    rw [h.hcent]
    intro a ha b hb
    rcases h.central ha with rfl|rfl
    · rw [hf1,one_mul,one_mul]
    rcases h.central hb with rfl|rfl
    · rw [hf1,mul_one,mul_one]
    · rw [← sq,h.hex _ (power_central h.h2 h.hex r),hf1,hfz,← sq,A4]
  have huv : ∀ a ∈ centralizer ({r,s} : Set G), Commute A (f a) ∧ Commute B (f a) := by
    rw [h.hcent]
    intro a ha
    rcases h.central ha with rfl|rfl
    · rw [hf1]
      exact ⟨Commute.one_right _,Commute.one_right _⟩
    · rw [hfz]
      exact ⟨(Commute.refl A).pow_right _,hBA⟩
  obtain ⟨t,ht,hu,hv⟩ := pair_hom (u := A) (v := B) h.h2 h.hz h.hex h.hne
    f hf1 hfi hfm huv (by rw [h.rs,hfz,hAB]) hfz (by rw [h.hs,hf1,B2])
  have hi : Function.Injective t := by
    have hin : ∀ z ∈ t.ker, z ∈ center G → z = 1 := by
      intro z hz hc
      rcases h.central hc with he|he
      · exact he
      subst z
      exact (A2 (hfz.symm.trans ((hv _ (center_le_centralizer _ hc)).symm.trans
        (MonoidHom.mem_ker.mp hz)))).elim
    apply (injective_iff_map_eq_one t).mpr
    by_cases hk : t.ker ≤ center G
    · exact fun z he => hin z he (hk he)
    obtain ⟨z,hz,hne⟩ := CentralLift.central_element hG hk
    exact (hne (hin z hz.1 hz.2)).elim
  have hs : Function.Surjective t := by
    intro a
    obtain ⟨i,hs⟩ := h.aut_reflection a
    rcases h.aut_rotation a with he|he
    · refine ⟨r^i,?_⟩
      rw [map_pow,ht]
      exact h.aut_ext ((Anr i).trans he.symm) ((Ans i).trans hs.symm)
    · refine ⟨r^i * s,?_⟩
      rw [map_mul,map_pow,ht,hu]
      apply h.aut_ext
      · rw [MulAut.mul_apply,Br,map_inv,Anr,he]
      · rw [MulAut.mul_apply,Bs,Ans,hs]
  exact ⟨(MulEquiv.ofBijective t ⟨hi,hs⟩).symm⟩

/-- Rigidity of the kernel forces a fixed point. -/
theorem Rigid.fixed {p : ℕ} [Fact p.Prime] [Nontrivial G]
    (h : Rigid G) (hp : IsPGroup p G) (hq : IsPGroup p (MulAut G))
    (hz : center G ≤ phi G) (hex : ∀ x ∈ center G, x ^ p = 1) :
    p = 2 ∧ Nonempty (MulAut G ≃* G) := by
  obtain ⟨hc,x,_,y,_,hne,_⟩ := h.pair hp hz hex (splits hp)
  have h2 := class_two (fun hg => splits hg) hp h hz hex
  have he := two hp hq h2 hc hex hne
  subst he
  obtain ⟨r,s,hd⟩ := dihedral hq h2 hc hex hne
  exact ⟨rfl,hd.fixed hp⟩

end KernelElem
end

/-! ## The finite-period theorem for p-groups -/

section
namespace Periods
open Subgroup KernelElem
variable {G : Type} [Group G] [Finite G] {n p : ℕ}

/-- Every nontrivial periodic tower consisting of finite p-groups is
constant up to isomorphism, and the prime is two. -/
theorem prime_period [Fact p.Prime] [Nontrivial G] (r : term G n ≃* G) (hn : 0 < n)
    (hp : ∀ i < n, IsPGroup p (term G i)) :
    p = 2 ∧ Nonempty (MulAut G ≃* G) := by
  have nt (i : ℕ) : Nontrivial (term G i) := by
    by_contra hs
    have h := fixed_of_centerless_term r hn (i := i) (by
      have := not_nontrivial_iff_subsingleton.mp hs
      exact eq_bot_iff.mpr fun x _ => mem_bot.mpr (Subsingleton.elim _ _))
    have l : ∀ j, Nonempty (term G j ≃* G) := by
      intro j
      induction j with
      | zero => exact ⟨MulEquiv.refl G⟩
      | succ j ih => exact ⟨(MulAut.congr (Classical.choice ih)).trans (Classical.choice h)⟩
    exact hs (Classical.choice (l i)).symm.injective.nontrivial
  obtain ⟨i,hi,hz⟩ := periodic_rigid r hn hp nt
  have := nt i
  have ha := all_p r hn hp
  obtain ⟨ht,hf⟩ := hi.fixed (ha i) (ha (i+1)) hz (elementary_centers r hn hp i)
  exact ⟨ht,fixed_of_fixed_term r hn hf⟩

theorem fixed_prime_period [Fact p.Prime] (r : term G n ≃* G) (hn : 0 < n)
    (hp : ∀ i < n, IsPGroup p (term G i)) :
    Nonempty (MulAut G ≃* G) := by
  cases subsingleton_or_nontrivial G with
  | inr h => exact (prime_period r hn hp).2
  | inl h =>
    exact fixed_of_centerless_term r hn (i := 0)
      (show center G = ⊥ from eq_bot_iff.mpr fun x _ => mem_bot.mpr (Subsingleton.elim _ _))

end Periods
end

/-! ## Transport along an arbitrary finite cycle -/

section
namespace Periods
open Subgroup CyclicDescent
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {f : G →* G}
    {k : H →* H} {p n B : ℕ}

def isoTerm (e : G ≃* H) : ∀ i, term G i ≃* term H i
  | 0 => e
  | i+1 => MulAut.congr (isoTerm e i)

lemma down_transport (e : G ≃* H) (x : G) (i : ℕ) :
    isoTerm e i (down G i x) = down H i (e x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change MulAut.congr (isoTerm e i) (MulAut.conj (down G i x)) = MulAut.conj (down H i (e x))
    rw [conj_congr,ih]

lemma Stable.transport (h : Stable f) (h' : Stable k) (e : G ≃* H) {x : G} :
    e x ∈ k.ker ↔ x ∈ f.ker := by
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,h.eventual,h'.eventual]
  exact exists_congr fun i => by rw [← down_transport,map_eq_one_iff _ (isoTerm e i).injective]

omit [Finite G] in
lemma prime_pow (p : ℕ) {x : G} (hx : x ∈ primePart p f) :
    ∃ j : ℕ, x ^ (p ^ j) = 1 := by
  obtain ⟨j,hj⟩ := primePart_isPGroup p f ⟨x,hx⟩
  exact ⟨j,congrArg Subtype.val hj⟩

lemma Stable.map_part [Fact p.Prime] (h : Stable f) (h' : Stable k) (e : G ≃* H) :
    (primePart p f).map e.toMonoidHom = primePart p k := by
  have fwd {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
      {f : G →* G} {k : H →* H} (h : Stable f) (h' : Stable k) (e : G ≃* H)
      (x : G) (hx : x ∈ primePart p f) : e x ∈ primePart p k := by
    obtain ⟨j,hj⟩ := prime_pow p hx
    exact h'.mem_primePart ((h.transport h' e).mpr (primePart_le _ _ hx))
      ⟨j,by rw [← map_pow,hj,map_one]⟩
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact fwd h h' e x hx
  · intro y hy
    exact ⟨e.symm y,fwd h' h e.symm y hy,e.apply_symm_apply y⟩

lemma Stable.card_part [Fact p.Prime] (h : Stable f) (h' : Stable k) (e : G ≃* H) :
    Nat.card (primePart p f) = Nat.card (primePart p k) := by
  rw [← h.map_part h' e, card_map_of_injective (show Function.Injective e.toMonoidHom from e.injective)]

/-- A common bound on the orders is included to support extremal arguments. -/
structure Orbit (n B : ℕ) (G : Type) [Group G] [Finite G] : Prop where
  pos : 0 < n
  ret : Nonempty (term G n ≃* G)
  bound : ∀ i, Nat.card (term G i) ≤ B

lemma Orbit.next (o : Orbit n B G) : Orbit n B (MulAut G) :=
  ⟨o.pos,⟨nextReturn (Classical.choice o.ret)⟩,fun i =>
    (Nat.card_congr (drop G i).toEquiv).le.trans (o.bound (i+1))⟩

lemma Orbit.move (o : Orbit n B G) (e : G ≃* H) : Orbit n B H :=
  ⟨o.pos,⟨((isoTerm e.symm n).trans (Classical.choice o.ret)).trans e⟩,fun i =>
    (Nat.card_congr (isoTerm e.symm i).toEquiv).le.trans (o.bound i)⟩

lemma Orbit.stage (o : Orbit n B G) (i : ℕ) : Orbit n B (term G i) := by
  induction i with
  | zero => exact o
  | succ i ih => exact ih.next

lemma Orbit.stable (o : Orbit n B G) : ∃ f : G →* G, Stable f :=
  stable_decomposition (Classical.choice o.ret) o.pos

lemma Orbit.link (o : Orbit n B G) (hf : Stable f) :
    ∃ g : MulAut G →* MulAut G, Stable g ∧ Linked f g :=
  hf.next (Classical.choice o.ret) o.pos

lemma Orbit.local_nil [Fact p.Prime] (o : Orbit n B G) (hf : Stable f) :
    Group.IsNilpotent (over (primePart p f)) := by
  obtain ⟨_,hk,hl⟩ := o.link hf
  exact hl.over_nil hf hk (primePart_le p f)

lemma Orbit.of_return (r : term G n ≃* G) (hn : 0 < n) : ∃ B, Orbit n B G := by
  obtain ⟨B,hB⟩ := bounded r hn
  exact ⟨B,hn,⟨r⟩,hB⟩

end Periods
end

/-! ## Projection of automorphisms to individual primes -/

section
namespace Periods
open Subgroup CyclicDescent

variable {G : Type*} [Group G] {P R : Subgroup G}

lemma over_mono (h : P ≤ R) : over P ≤ over R := fun _ ha x => h (ha x)

lemma over_disjoint (h : Disjoint P R) : Disjoint (over P) (over R) := by
  refine disjoint_def.mpr fun {a} ha hb => ?_
  apply MulEquiv.ext
  intro x
  exact mul_inv_eq_one.mp (disjoint_def.mp h (ha x) (hb x))

lemma equal_of_quotients (h : Disjoint P R) {x y : G}
    (hp : (x : G ⧸ P) = y) (hr : (x : G ⧸ R) = y) : x = y :=
  inv_mul_eq_one.mp (disjoint_def.mp h (QuotientGroup.eq.mp hp) (QuotientGroup.eq.mp hr))

variable [Finite G] [P.Characteristic] [R.Characteristic]

/-- Split a displacement by prescribing its values modulo the two factors. -/
lemma split_displacement (h : Disjoint P R) {a : MulAut G} (ha : a ∈ over (P ⊔ R)) :
    ∃ b : MulAut G, b ∈ over P ∧ a * b⁻¹ ∈ over R := by
  have he (x : G) : ∃ y : G, (y : G ⧸ P) = x ∧ (y : G ⧸ R) = a x := by
    obtain ⟨r,hr,p,hp,hrp⟩ := mem_sup_of_normal_left.mp
      (show a x * x⁻¹ ∈ R ⊔ P by rw [sup_comm]; exact ha x)
    refine ⟨p*x,?_,?_⟩
    · rw [QuotientGroup.mk_mul,(QuotientGroup.eq_one_iff _).mpr hp,one_mul]
    · have hx : a x = r * (p*x) := by rw [← mul_assoc,hrp,inv_mul_cancel_right]
      rw [hx,QuotientGroup.mk_mul R r,(QuotientGroup.eq_one_iff _).mpr hr,one_mul]
  choose b hb hb' using he
  let e : G →* G := {
    toFun := b
    map_one' := equal_of_quotients h (hb 1) (by rw [hb',map_one])
    map_mul' x y := by
      apply equal_of_quotients h
      · rw [hb,QuotientGroup.mk_mul,QuotientGroup.mk_mul,hb,hb]
      · rw [hb',map_mul,QuotientGroup.mk_mul,QuotientGroup.mk_mul,hb',hb'] }
  have hi : Function.Injective e := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    change b x = 1 at hx
    have hxP : x ∈ P := (QuotientGroup.eq_one_iff _).mp
      ((hb x).symm.trans (by rw [hx,QuotientGroup.mk_one]))
    have hxR : a x ∈ R := (QuotientGroup.eq_one_iff _).mp
      ((hb' x).symm.trans (by rw [hx,QuotientGroup.mk_one]))
    exact disjoint_def.mp h hxP (characteristic_iff_comap_le.mp inferInstance a hxR)
  let u := MulEquiv.ofBijective e (Finite.injective_iff_bijective.mp hi)
  refine ⟨u,?_,?_⟩
  · intro x
    rw [← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem.mp (hb x)
  · intro x
    change a (u⁻¹ x) * x⁻¹ ∈ R
    rw [← div_eq_mul_inv,← QuotientGroup.eq_iff_div_mem,← hb']
    exact congrArg QuotientGroup.mk (MulAut.apply_inv_self G u x)

lemma over_sup (h : Disjoint P R) : over (P ⊔ R) = over P ⊔ over R := by
  refine le_antisymm ?_ (sup_le (over_mono le_sup_left) (over_mono le_sup_right))
  intro a ha
  obtain ⟨b,hb,hc⟩ := split_displacement h ha
  have h1 : over P ≤ over P ⊔ over R := le_sup_left
  have h2 : over R ≤ over P ⊔ over R := le_sup_right
  simpa only [inv_mul_cancel_right] using (over P ⊔ over R).mul_mem (h2 hc) (h1 hb)

lemma split_displacement_order (h : Disjoint P R) {a : MulAut G} (ha : a ∈ over (P ⊔ R)) :
    ∃ b : MulAut G, b ∈ over P ∧ a * b⁻¹ ∈ over R ∧ orderOf b ∣ orderOf a := by
  obtain ⟨b,hb,hc⟩ := split_displacement h ha
  let c := a * b⁻¹
  have hbc : Commute b c := commute_of_normal_of_disjoint _ _
    (over_normal P) (over_normal R) (over_disjoint h) b c hb hc
  have hpow : c ^ orderOf a * b ^ orderOf a = 1 := by
    rw [← hbc.symm.mul_pow,show c * b = a from inv_mul_cancel_right _ _,pow_orderOf_eq_one]
  have hmem : b ^ orderOf a ∈ over R := by
    rw [eq_inv_of_mul_eq_one_right hpow]
    exact inv_mem (pow_mem hc _)
  exact ⟨b,hb,hc,orderOf_dvd_of_pow_eq_one
    (disjoint_def.mp (over_disjoint h) (pow_mem hb _) hmem)⟩

end Periods
end

section
namespace Periods
open Subgroup CyclicDescent

variable {G : Type} [Group G] [Finite G] {p q : ℕ} [Fact p.Prime] {f : G →* G}

lemma Stable.prime_over_sup (h : Stable f) :
    over f.ker = over (primePart p f) ⊔ over (primeRest p f) := by
  have := h.primePart_characteristic (p := p)
  have := h.rest_characteristic p
  exact (congrArg over (prime_sup p f).symm).trans (over_sup h.prime_disjoint)

lemma Stable.prime_over_projection (h : Stable f) {a : MulAut G} (ha : a ∈ over f.ker) :
    ∃ b : MulAut G, b ∈ over (primePart p f) ∧ a * b⁻¹ ∈ over (primeRest p f) ∧
      orderOf b ∣ orderOf a := by
  have := h.primePart_characteristic (p := p)
  have := h.rest_characteristic p
  rw [← prime_sup p f] at ha
  exact split_displacement_order h.prime_disjoint ha

lemma Stable.mem_prime_of_order (h : Stable f) {y : G} (hy : y ∈ f.ker)
    (hp : orderOf y = p) : y ∈ primePart p f := by
  let z : f.ker := ⟨y,hy⟩
  have hc : Nat.card (zpowers z) = p :=
    (Nat.card_zpowers z).trans ((Subgroup.orderOf_coe z).symm.trans hp)
  have hz : IsPGroup p (zpowers z) := IsPGroup.of_card (n := 1) (hc.trans (pow_one p).symm)
  obtain ⟨Q,hQ⟩ := hz.exists_le_sylow
  have := h.nilpotent
  let P := Classical.arbitrary (Sylow p f.ker)
  have := P.unique_of_normal inferInstance
  rw [Subsingleton.elim Q P] at hQ
  exact mem_map_of_mem f.ker.subtype (hQ (mem_zpowers z))

lemma Stable.detect (h : Stable f) {y : G} (hy : y ∈ f.ker) (hne : y ≠ 1) :
    ∃ p, Nat.Prime p ∧ y ∉ primeRest p f := by
  have hcard : Nat.card (zpowers y) ≠ 1 := by
    rw [Nat.card_zpowers,Ne,orderOf_eq_one_iff]
    exact hne
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hcard
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hd
  have hz' : orderOf z.val = p := (Subgroup.orderOf_coe z).trans hz
  have hzP := h.mem_prime_of_order ((zpowers_le.mpr hy) z.property) hz'
  exact ⟨p,hp,fun hr => (orderOf_eq_prime_iff.mp hz').2
    (disjoint_def.mp h.prime_disjoint hzP ((zpowers_le.mpr hr) z.property))⟩

lemma Stable.detect_other (h : Stable f) {y : G} (hy : y ∈ f.ker)
    (hne : y ∉ primePart p f) :
    ∃ q, Nat.Prime q ∧ q ≠ p ∧ y ∉ primeRest q f := by
  have := h.primePart_characteristic (p := p)
  rw [← prime_sup p f] at hy
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_sup_of_normal_left.mp hy
  have hz1 : z ≠ 1 := by
    intro he
    rw [he,mul_one] at hne
    exact hne hx
  obtain ⟨q,hq,hqr⟩ := h.detect (primeRest_le _ _ hz) hz1
  have hqp : q ≠ p := fun he => hqr (he.symm ▸ hz)
  have hx' := primePart_le_primeRest f (Ne.symm hqp) hx
  refine ⟨q,hq,hqp,fun h => hqr ?_⟩
  simpa only [inv_mul_cancel_left] using (primeRest q f).mul_mem (inv_mem hx') h

lemma Stable.detect_projection (h : Stable f) {a : MulAut G} (ha : a ∈ over f.ker)
    {x : G} (hx : a x * x⁻¹ ∉ primeRest p f) :
    ∃ b : MulAut G, b ∈ over (primePart p f) ∧ b x ≠ x ∧ orderOf b ∣ orderOf a := by
  obtain ⟨b,hb,hc,ho⟩ := h.prime_over_projection (p := p) ha
  refine ⟨b,hb,fun e => hx ?_,ho⟩
  have hm : a (b⁻¹ x) * x⁻¹ ∈ primeRest p f := hc x
  have he : b⁻¹ x = x := by
    rw [← e,MulAut.inv_apply_self,e]
  rwa [he] at hm

theorem Stable.nontrivial_projection (h : Stable f) {a : MulAut G}
    (ha : a ∈ over f.ker) {x : G} (hx : a x ≠ x) :
    ∃ p, Nat.Prime p ∧ ∃ b : MulAut G, b ∈ over (primePart p f) ∧ b x ≠ x ∧
      orderOf b ∣ orderOf a := by
  obtain ⟨p,hp,hne⟩ := h.detect (ha x) (fun h => hx (mul_inv_eq_one.mp h))
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,h.detect_projection ha hne⟩

theorem Stable.other_projection (h : Stable f) {a : MulAut G}
    (ha : a ∈ over f.ker) {x : G} (hx : a x * x⁻¹ ∉ primePart p f) :
    ∃ q, Nat.Prime q ∧ q ≠ p ∧ ∃ b : MulAut G, b ∈ over (primePart q f) ∧ b x ≠ x ∧
      orderOf b ∣ orderOf a := by
  obtain ⟨q,hq,hne,h'⟩ := h.detect_other (ha x) hx
  have : Fact q.Prime := ⟨hq⟩
  exact ⟨q,hq,hne,h.detect_projection ha h'⟩

end Periods
end

/-! ## The effect of an automorphism of foreign prime order -/

section
namespace Periods
open Subgroup CyclicDescent
open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {P : Subgroup G} [P.Characteristic] [Group.IsNilpotent (over P)]

omit [Fact q.Prime] in
lemma trivial_on_p_image {B : Subgroup G} (hp : IsPGroup p B) (hb : Nontrivial B)
    (ht : ∀ d : G →* B, B ≤ d.ker → d = 1)
    {Y : Type*} [Group Y] (d : G →* Y) (hd : IsPGroup p d.range) (h : B ≤ d.ker) : d = 1 := by
  by_contra hne
  have : Finite d.range := Finite.of_surjective _ d.rangeRestrict_surjective
  have : Nontrivial d.range := d.range.nontrivial_iff_ne_bot.mpr (by
    intro he
    apply hne
    apply MonoidHom.ext
    intro x
    exact mem_bot.mp (he ▸ (show d x ∈ d.range from ⟨x,rfl⟩)))
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p
    (hp.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  obtain ⟨c,-,hc⟩ := CharacterGeneration.exists_character hd ((Nat.card_zpowers z).trans hz)
    (show (⊥ : Subgroup d.range) ≠ ⊤ from bot_ne_top)
  let b := (zpowers z).subtype.comp (c.comp d.rangeRestrict)
  have h' : b = 1 := ht b (by
    intro x hx
    have he : d.rangeRestrict x = 1 := Subtype.ext (MonoidHom.mem_ker.mp (h hx))
    change (c (d.rangeRestrict x)).val = 1
    rw [he,map_one,coe_one])
  apply hc
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := d.rangeRestrict_surjective x
  exact Subtype.ext (congrArg (fun f : G →* B => f y) h')

/-- No nontrivial p-group image can annihilate all displacements of a foreign-prime
automorphism. Such an image would give a shear commuting with that automorphism. -/
theorem foreign_force (hp : IsPGroup p P) (hne : p ≠ q) {a : over P} (ha : orderOf a = q) :
    ∃ f : G →* G, (∀ x, f x = a.val x * x⁻¹) ∧ f.range ≤ P ∧ f.range ≤ center G ∧
      Disjoint f.range f.ker ∧ ∀ {Y : Type*} [Group Y] (d : G →* Y),
        IsPGroup p d.range → f.range ≤ d.ker → d = 1 := by
  let f : G →* G := {
    toFun x := a.val x * x⁻¹
    map_one' := by simp
    map_mul' x y := by
      rw [map_mul,mul_inv_rev,mul_assoc (a.val x) x⁻¹,
        mem_center_iff.mp (foreign_central hp hne ha y) x⁻¹]
      group }
  have hfp : f.range ≤ P := by rintro _ ⟨x,rfl⟩; exact a.property x
  have hfc : f.range ≤ center G := by rintro _ ⟨x,rfl⟩; exact foreign_central hp hne ha x
  have hpf : IsPGroup p f.range := hp.of_injective (inclusion hfp) (inclusion_injective _)
  have hf : Nontrivial f.range := f.range.nontrivial_iff_ne_bot.mpr (by
    intro h
    have he : a = 1 := by
      apply Subtype.ext
      apply MulEquiv.ext
      intro x
      exact mul_inv_eq_one.mp (mem_bot.mp (h ▸ (show f x ∈ f.range from ⟨x,rfl⟩)))
    exact (Fact.out : q.Prime).ne_one (ha.symm.trans (orderOf_eq_one_iff.mpr he)))
  have hcop := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hne
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hpf
  have hpow (x : f.range) : x.val ^ (p^k) = 1 := by
    rw [← coe_pow,← hk,pow_card_eq_one',coe_one]
  have hdis : Disjoint f.range f.ker := by
    apply disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    have hfix : a.val (a.val x * x⁻¹) = a.val x * x⁻¹ := mul_inv_eq_one.mp hx
    have hu : a.val ^ q = 1 := by rw [← ha,← orderOf_coe,pow_orderOf_eq_one]
    have he : (f x)^q = 1 := by
      have h := CentralLift.iterate_eq a.val x hfix q
      rw [hu,MulAut.one_apply] at h
      exact mul_eq_right.mp h.symm
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hcop.pow_left k)
      (orderOf_dvd_of_pow_eq_one (hpow ⟨_,(show f x ∈ f.range from ⟨x,rfl⟩)⟩))
      (orderOf_dvd_of_pow_eq_one he))
  refine ⟨f,fun _ => rfl,hfp,hfc,hdis,?_⟩
  have ht (d : G →* f.range) (hd : f.range ≤ d.ker) : d = 1 := by
    obtain ⟨b,hb⟩ := Shears.realize hfc d (fun x hx => hd hx)
    have hm : b.val ∈ over P := fun x => by rw [hb]; exact hfp (d x).property
    let c : over P := ⟨b.val,hm⟩
    have hcp : c ^ (p^k) = 1 := by
      apply Subtype.ext
      apply MulEquiv.ext
      intro x
      have hh : b.val (b.val x * x⁻¹) = b.val x * x⁻¹ := by
        rw [hb]
        exact b.property.1 _ (d x).property
      change (b.val ^ (p^k)) x = x
      rw [CentralLift.iterate_eq b.val x hh,hb,hpow,one_mul]
    have hac : Commute a c := Group.IsNilpotent.commute_of_orderOf_coprime
      (by rw [ha]; exact Nat.Coprime.of_dvd_right (orderOf_dvd_of_pow_eq_one hcp) (hcop.symm.pow_right k))
    apply MonoidHom.ext
    intro x
    have h' : a.val (b.val x) = b.val (a.val x) :=
      congrArg (fun w : over P => w.val x) hac.eq
    have hda : d (a.val x) = d x := by
      apply mul_inv_eq_one.mp
      rw [← map_inv,← map_mul]
      exact hd ((show f x ∈ f.range from ⟨x,rfl⟩))
    apply Subtype.ext
    apply disjoint_def.mp hdis (d x).property
    change a.val (d x).val * (d x).val⁻¹ = 1
    rw [← hb, map_mul,map_inv,h',hb (a.val x),hda,hb,mul_inv_cancel]
  intro Y _ d hd h
  exact trivial_on_p_image hpf hf ht d hd h

end Periods
end

section
namespace Periods
open Subgroup CyclicDescent
open scoped IsMulCommutative

variable {G : Type*} [Group G] {P : Subgroup G} [P.Characteristic]

/-- Restriction to a characteristic subgroup. -/
def restrictOver (P : Subgroup G) [P.Characteristic] : over P →* MulAut P where
  toFun a := {
    toFun x := ⟨a.val x.val,characteristic_iff_le_comap.mp inferInstance a.val x.property⟩
    invFun x := ⟨a.val⁻¹ x.val,characteristic_iff_le_comap.mp inferInstance a.val⁻¹ x.property⟩
    left_inv _ := Subtype.ext (MulAut.inv_apply_self _ _ _)
    right_inv _ := Subtype.ext (MulAut.apply_inv_self _ _ _)
    map_mul' _ _ := Subtype.ext (map_mul a.val _ _) }
  map_one' := rfl
  map_mul' _ _ := rfl

omit [P.Characteristic] in
theorem central_retract (hc : P ≤ center G) {S : Subgroup G} (hs : P.IsComplement' S) :
    S.Normal ∧ ∃ r : G →* P, (∀ x : P, r x = x) ∧ ∀ s : S, r s = 1 := by
  have hn : S.Normal := by
    constructor
    intro x hx g
    obtain ⟨⟨a,b⟩,rfl⟩ := hs.2 g
    change a.val * b.val * x * (a.val * b.val)⁻¹ ∈ S
    rw [show a.val * b.val * x * (a.val * b.val)⁻¹ = a.val * (b.val * x * b.val⁻¹) * a.val⁻¹ by group,
      ← mem_center_iff.mp (hc a.property) _,mul_inv_cancel_right]
    exact S.mul_mem (S.mul_mem b.property hx) (S.inv_mem b.property)
  let r := hs.QuotientMulEquiv.toMonoidHom.comp (QuotientGroup.mk' S)
  refine ⟨hn,r,fun x => hs.QuotientMulEquiv.apply_symm_apply x,fun s => ?_⟩
  have h : QuotientGroup.mk' S s = 1 := (QuotientGroup.eq_one_iff _).mpr s.property
  change hs.QuotientMulEquiv (QuotientGroup.mk' S s) = 1
  rw [h,map_one]

variable [Finite G]

theorem restrictOver_surjective (hc : P ≤ center G) (r : G →* P) (hr : ∀ x : P, r x = x) :
    Function.Surjective (restrictOver P) := by
  intro b
  have : IsMulCommutative P := isMulCommutative_iff.mpr
    fun x y => Subtype.ext (mem_center_iff.mp (hc y.property) x)
  let d : G →* P := (b.toMonoidHom.comp r) * r⁻¹
  let a : G →* G := {
    toFun x := (d x).val * x
    map_one' := by simp
    map_mul' x y := by
      rw [map_mul,Subgroup.coe_mul, mul_assoc,mul_assoc, ← mul_assoc (d y).val,
        ← mem_center_iff.mp (hc (d y).property) x,mul_assoc] }
  have hi : Function.Injective a := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    change (d x).val * x = 1 at hx
    have h := congrArg r hx
    rw [map_mul,hr,map_one] at h
    change b (r x) * (r x)⁻¹ * r x = 1 at h
    rw [inv_mul_cancel_right,map_eq_one_iff _ b.injective] at h
    change (b (r x) * (r x)⁻¹).val * x = 1 at hx
    simpa [h] using hx
  let t := MulEquiv.ofBijective a ⟨hi,Finite.surjective_of_injective hi⟩
  have hm : t ∈ over P := by
    intro x
    change (d x).val * x * x⁻¹ ∈ P
    rw [mul_inv_cancel_right]
    exact (d x).property
  refine ⟨⟨t,hm⟩,MulEquiv.ext fun x => Subtype.ext ?_⟩
  change (b (r x.val) * (r x.val)⁻¹).val * x.val = (b x).val
  rw [hr,Subgroup.coe_mul,Subgroup.coe_inv,inv_mul_cancel_right]

end Periods
end

section
namespace Periods
open Subgroup CyclicDescent
open scoped IsMulCommutative
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {P : Subgroup G} [P.Characteristic]

/-- The inversion automorphism witnesses an exception on every nontrivial central
direct factor of odd prime power order. -/
theorem central_foreign (hp : IsPGroup p P) (hodd : p ≠ 2) (hn : Nontrivial P)
    (hc : P ≤ center G) {S : Subgroup G} (hs : P.IsComplement' S) :
    ¬ IsPGroup p (over P) := by
  intro h
  obtain ⟨-,r,hr,-⟩ := central_retract hc hs
  have : IsMulCommutative P := isMulCommutative_iff.mpr
    fun x y => Subtype.ext (mem_center_iff.mp (hc y.property) x)
  let i : MulAut P := MulEquiv.inv P
  obtain ⟨a,ha⟩ := restrictOver_surjective hc r hr i
  obtain ⟨n,hn'⟩ := h a
  have hi : i ^ p^n = 1 := by rw [← ha,← map_pow,hn',map_one]
  have h2 : i ^ 2 = 1 := by
    rw [sq]; exact MulEquiv.ext fun x => inv_inv x
  have hcop := (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hodd
  have hi1 : i = 1 := orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes
    (hcop.pow_left n) (orderOf_dvd_of_pow_eq_one hi) (orderOf_dvd_of_pow_eq_one h2)
  obtain ⟨x,hx⟩ := exists_ne (1 : P)
  obtain ⟨k,hk⟩ := hp x
  have hx' : x⁻¹ = x := congrArg (fun b : MulAut P => b x) hi1
  have hx2 : x ^ 2 = 1 := by rw [sq]; exact (congrArg (x * ·) hx'.symm).trans (mul_inv_cancel x)
  exact hx (orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes (hcop.pow_left k)
    (orderOf_dvd_of_pow_eq_one hk) (orderOf_dvd_of_pow_eq_one hx2))

end Periods
end

/-! ## Descent at the largest exceptional prime -/

section
namespace Periods
open Subgroup CyclicDescent

variable {G : Type} [Group G] [Finite G] {f : G →* G} {g : MulAut G →* MulAut G}
    {p q n B : ℕ}

/-- A prime label at which the displacement group admits a foreign prime. -/
def Exception (n B p : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G), Orbit n B G ∧
    ∃ f : G →* G, Stable f ∧ ¬ IsPGroup p (over (primePart p f))

omit [Finite G] in
lemma trivial_over {P : Subgroup G} (hp : P = ⊥) : over P = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  apply mem_bot.mpr
  apply MulEquiv.ext
  intro x
  exact mul_inv_eq_one.mp (mem_bot.mp (hp ▸ ha x))

omit [Finite G] in
lemma exception_nontrivial (hf : ¬ IsPGroup p (over (primePart p f))) :
    Nontrivial (primePart p f) := by
  apply (primePart p f).nontrivial_iff_ne_bot.mpr
  intro h
  apply hf
  rw [trivial_over h]
  exact fun x => ⟨0,Subsingleton.elim _ _⟩

lemma exception_bound [Fact p.Prime] (h : Exception n B p) : p ≤ B := by
  obtain ⟨G,_,_,o,f,_,hf⟩ := h
  have := exception_nontrivial hf
  have hd := (primePart_isPGroup p f).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  exact (Nat.le_of_dvd Nat.card_pos hd).trans ((card_le_card_group _).trans (o.bound 0))

lemma order_projection {a : MulAut G} (ha : a ∈ over f.ker)
    (hp : p.Prime) (hh : Stable f) (hm : ∃ j : ℕ, a ^ (p^j) = 1)
    (hx : a ∉ over (primePart p f)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ ¬ IsPGroup q (over (primePart q f)) ∧
      p ∣ Nat.card (over (primePart q f)) := by
  have hp' : Fact p.Prime := ⟨hp⟩
  change ¬ ∀ x : G, a x * x⁻¹ ∈ primePart p f at hx
  push Not at hx
  obtain ⟨x,hx⟩ := hx
  obtain ⟨q,hq,hne,b,hb,hbx,hdiv⟩ := hh.other_projection ha hx
  obtain ⟨k,hk⟩ := hm
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (hdiv.trans (orderOf_dvd_of_pow_eq_one hk))
  have hn : i ≠ 0 := by
    intro he
    rw [he,pow_zero,orderOf_eq_one_iff] at hi
    exact hbx (by rw [hi]; rfl)
  have hc : p ∣ Nat.card (over (primePart q f)) := by
    let c : over (primePart q f) := ⟨b,hb⟩
    have hs : orderOf c = p ^ i := (Subgroup.orderOf_coe c).symm.trans hi
    exact (dvd_pow_self p hn).trans (hs ▸ orderOf_dvd_natCard c)
  refine ⟨q,hq,hne,fun h => ?_,hc⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨m,he⟩ := IsPGroup.iff_card.mp h
  rw [he] at hc
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hc)).symm

lemma descent_no_exception [Fact p.Prime] (o : Orbit n B G) (h : Stable f)
    (hstep : ∀ {H : Type} [Group H] [Finite H] {u : H →* H} {v : MulAut H →* MulAut H},
      Orbit n B H → Stable u → Stable v → Linked u v →
      (¬ IsPGroup p (over (primePart p u))) →
      Nat.card (primePart p v) < Nat.card (primePart p u) ∧
      (Nontrivial (primePart p v) → ¬ IsPGroup p (over (primePart p v))))
    (hmono : ∀ {H : Type} [Group H] [Finite H] {u : H →* H} {v : MulAut H →* MulAut H},
      Orbit n B H → Stable u → Stable v → Linked u v → primePart p v ≤ over (primePart p u)) :
    IsPGroup p (over (primePart p f)) := by
  by_contra hf
  have := exception_nontrivial hf
  have bound (i : ℕ) (hi : 0 < i) :
      ∃ k : term G i →* term G i, Stable k ∧ Nat.card (primePart p k) < Nat.card (primePart p f) ∧
        (Nontrivial (primePart p k) → ¬ IsPGroup p (over (primePart p k))) := by
    induction i, hi using Nat.le_induction with
    | base =>
      obtain ⟨g,hg,hl⟩ := o.link h
      exact ⟨g,hg,hstep o h hg hl hf⟩
    | succ i _ ih =>
      obtain ⟨k,hk,hc,he⟩ := ih
      obtain ⟨l,hl,hlk⟩ := (o.stage i).link hk
      refine ⟨l,hl,?_⟩
      change Nat.card (primePart p l) < Nat.card (primePart p f) ∧
        (Nontrivial (primePart p l) → ¬ IsPGroup p (over (primePart p l)))
      by_cases hnt : Nontrivial (primePart p k)
      · obtain ⟨hh,hp⟩ := hstep (o.stage i) hk hl hlk (he hnt)
        exact ⟨hh.trans hc,hp⟩
      have hb := not_not.mp (mt (primePart p k).nontrivial_iff_ne_bot.mpr hnt)
      have hlb : primePart p l = ⊥ := eq_bot_iff.mpr
        ((hmono (o.stage i) hk hl hlk).trans (trivial_over hb).le)
      rw [hlb,card_bot]
      exact ⟨Finite.one_lt_card,fun ht => (not_nontrivial _ ht).elim⟩
  obtain ⟨k,hk,hc,_⟩ := bound n o.pos
  exact hc.ne (hk.card_part h (Classical.choice o.ret))

end Periods
end

/-! ## The p-part of the inverse image of the center of the quotient -/

section
namespace Periods
open Subgroup CyclicDescent

def pCenter (p : ℕ) (G : Type*) [Group G] : Subgroup G where
  carrier := {x | x ∈ center G ∧ ∃ j : ℕ, x ^ (p ^ j) = 1}
  one_mem' := ⟨one_mem _,0,one_pow _⟩
  mul_mem' := by
    rintro x y ⟨hx,i,hi⟩ ⟨hy,j,hj⟩
    refine ⟨mul_mem hx hy,i+j,?_⟩
    have hc : Commute x y := mem_center_iff.mp hy x
    rw [hc.mul_pow,pow_add,pow_mul,hi,one_pow,one_mul,mul_comm,pow_mul,hj,one_pow]
  inv_mem' := by
    rintro x ⟨hx,i,hi⟩
    exact ⟨inv_mem hx,i,by rw [inv_pow,hi,inv_one]⟩

lemma pCenter_p (p : ℕ) (G : Type*) [Group G] : IsPGroup p (pCenter p G) := by
  intro x
  obtain ⟨i,h⟩ := x.property.2
  exact ⟨i,Subtype.ext h⟩

lemma pCenter_le (p : ℕ) (G : Type*) [Group G] : pCenter p G ≤ center G := fun _ h => h.1

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {f : G →* G}
    {g : MulAut G →* MulAut G} {p n B : ℕ}

omit [Finite G] [Finite H] in
lemma pCenter_map (e : G ≃* H) {x : G} (hx : x ∈ pCenter p G) : e x ∈ pCenter p H := by
  obtain ⟨i,hi⟩ := hx.2
  exact ⟨center_transfer e hx.1,i,by rw [← map_pow,hi,map_one]⟩

noncomputable def block (p : ℕ) (f : G →* G) : Subgroup G :=
  primePart p f ⊔ (pCenter p f.range).map f.range.subtype

def Full (p : ℕ) (S : Type) [Group S] : Prop :=
  ∀ x : S, ∃ z ∈ pCenter p S, x * z⁻¹ ∈ pResidual p S

lemma full_of_iso [Fact p.Prime] (e : G ≃* H) (h : Full p G) : Full p H := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  obtain ⟨z,hz,hxz⟩ := h x
  refine ⟨e z,pCenter_map e hz,?_⟩
  rw [← map_inv,← map_mul]
  exact pResidual_map_le e.toMonoidHom ⟨_,hxz,rfl⟩

variable [Fact p.Prime]

lemma Stable.block_p (h : Stable f) : IsPGroup p (block p f) := by
  have := h.primePart_characteristic (p := p)
  exact IsPGroup.to_sup_of_normal_left (primePart_isPGroup p f) ((pCenter_p p f.range).map _)

lemma Stable.block_center (h : Stable f) {x : G} (hx : x ∈ block p f) :
    f.rangeRestrict x ∈ center f.range := by
  have := h.primePart_characteristic (p := p)
  obtain ⟨a,ha,b,⟨z,hz,rfl⟩,rfl⟩ := mem_sup_of_normal_left.mp hx
  have h1 : f.rangeRestrict a = 1 := Subtype.ext (primePart_le _ _ ha)
  have h2 : f.rangeRestrict z.val = z := by
    obtain ⟨z,⟨x,rfl⟩⟩ := z
    exact Subtype.ext (h.idem x)
  rw [map_mul,h1,one_mul,subtype_apply,h2]
  exact hz.1

lemma Stable.block_meet (h : Stable f) {x : G} (hx : x ∈ block p f) (hy : x ∈ f.ker) :
    x ∈ primePart p f := by
  obtain ⟨i,hi⟩ := h.block_p (p := p) ⟨x,hx⟩
  exact h.mem_primePart hy ⟨i,congrArg Subtype.val hi⟩

omit [Fact p.Prime] in
lemma linked_part_le (h : Stable f) (l : Linked f g)
    (sep : ∀ {a : MulAut G}, a ∈ over f.ker → (∃ i : ℕ, a ^ (p ^ i) = 1) →
      a ∈ over (primePart p f)) :
    primePart p g ≤ over (primePart p f) := fun _ ha =>
  sep (l.ker_le h (primePart_le p g ha)) (prime_pow p ha)

lemma Linked.block_eq (l : Linked f g) (h : Stable f) (k : Stable g)
    (sep : ∀ {a : MulAut G}, a ∈ over f.ker → (∃ i : ℕ, a ^ (p ^ i) = 1) →
      a ∈ over (primePart p f))
    (hp : IsPGroup p (over (primePart p f))) :
    block p g = over (primePart p f) := by
  obtain ⟨e,he⟩ := l.range_equiv h
  apply le_antisymm
  · apply sup_le (linked_part_le h l sep)
    rintro _ ⟨z,hz,rfl⟩
    have ht := pCenter_map e.symm hz
    have hz' : z.val ∈ over f.ker := by
      have hzz : MulAut.conj (e.symm z).val = z.val := by rw [← he,e.apply_symm_apply]
      rw [← hzz]
      exact l.central_over h _ ht.1
    obtain ⟨j,hj⟩ := hz.2
    exact sep hz' ⟨j,congrArg Subtype.val hj⟩
  · intro a ha
    have ha' : a ∈ over f.ker := over_mono (primePart_le _ _) ha
    obtain ⟨x,hx⟩ := l.image a
    obtain ⟨i,hi⟩ := hp ⟨a,ha⟩
    have hi' : a ^ (p ^ i) = 1 := congrArg Subtype.val hi
    have hb : g.rangeRestrict a ∈ pCenter p g.range := by
      have hc := l.over_central h x ha' hx
      have heq : e (f.rangeRestrict x) = g.rangeRestrict a := Subtype.ext ((he _).trans hx.symm)
      refine ⟨heq ▸ center_transfer e hc,i,?_⟩
      rw [← map_pow,hi',map_one]
    have hd : a * (g a)⁻¹ ∈ g.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,k.idem,mul_inv_cancel]
    have haG : g a ∈ over (primePart p f) := by
      apply sep
      · apply (l.over_iff h).mpr
        rw [k.idem]
        exact (l.over_iff h).mp ha'
      · exact ⟨i,by rw [← map_pow,hi',map_one]⟩
    obtain ⟨j,hj⟩ := hp ⟨_,(over (primePart p f)).mul_mem ha (inv_mem haG)⟩
    have hp' := k.mem_primePart (p := p) hd ⟨j,congrArg Subtype.val hj⟩
    have := k.primePart_characteristic (p := p)
    exact mem_sup_of_normal_left.mpr ⟨_,hp',_,⟨_,hb,rfl⟩,inv_mul_cancel_right _ _⟩
end Periods
end

/-! ## The exceptional abelian factor -/

section
namespace Periods
open Subgroup CyclicDescent
open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {P : Subgroup G} [P.Characteristic] [Group.IsNilpotent (over P)]

/-- A foreign-prime displacement then fills P. There are no maps to P from its
complement, and the local automorphism group is the full automorphism group of P. -/
theorem foreign_structure (hp : IsPGroup p P)
    (hact : IsPGroup p (MulAut.conjNormal (H := P)).range)
    {S : Subgroup G} (hs : P.IsComplement' S)
    (hne : p ≠ q) {a : over P} (ha : orderOf a = q) :
    P ≤ center G ∧ S.Normal ∧ (∀ d : S →* P, d = 1) ∧
    Function.Bijective (restrictOver P) ∧
      ∀ y : P, restrictOver P a y = y → y = 1 := by
  obtain ⟨f,hf,hp',hc,hd,ht⟩ := foreign_force hp hne ha
  have hca : MulAut.conjNormal (H := P) = 1 := by
    apply ht _ hact
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, ← mem_center_iff.mp (hc hx) y.val,mul_inv_cancel_right]
    rfl
  have hz : P ≤ center G := by
    intro y hy
    apply mem_center_iff.mpr
    intro x
    have h : x * y * x⁻¹ = y :=
      congrArg (fun u : G →* MulAut P => (u x ⟨y,hy⟩).val) hca
    exact mul_inv_eq_iff_eq_mul.mp h
  obtain ⟨hn,r,hr,-⟩ := central_retract hz hs
  have : IsMulCommutative P :=
    isMulCommutative_iff.mpr fun x y => Subtype.ext (mem_center_iff.mp (hz y.property) x)
  let B := f.range.subgroupOf P
  let π := (QuotientGroup.mk' B).comp r
  have hπ : π = 1 := ht _ ((hp.to_quotient B).to_subgroup _) (by
    intro x hx
    let t : P := ⟨x,hp' hx⟩
    change (r t.val : P ⧸ B) = 1
    rw [hr, QuotientGroup.eq_one_iff]
    exact mem_subgroupOf.mpr hx)
  have hle : P ≤ f.range := by
    intro x hx
    let t : P := ⟨x,hx⟩
    have h : (r t.val : P ⧸ B) = 1 := congrArg (fun d : G →* P ⧸ B => d t.val) hπ
    rw [hr,QuotientGroup.eq_one_iff] at h
    exact mem_subgroupOf.mp h
  refine ⟨hz,hn,?_,⟨?_,restrictOver_surjective hz r hr⟩,?_⟩
  · intro d
    let s := hs.symm.QuotientMulEquiv.toMonoidHom.comp (QuotientGroup.mk' P)
    have h : d.comp s = 1 := ht _ (hp.to_subgroup _) (by
      intro x hx
      have hm : QuotientGroup.mk' P x = 1 := (QuotientGroup.eq_one_iff _).mpr (hp' hx)
      change d (hs.symm.QuotientMulEquiv (QuotientGroup.mk' P x)) = 1
      rw [hm,map_one,map_one])
    apply MonoidHom.ext
    intro y
    have hy : s y.val = y := hs.symm.QuotientMulEquiv.apply_symm_apply y
    exact (congrArg d hy).symm.trans (congrArg (fun u : G →* P => u y.val) h)
  · apply (injective_iff_map_eq_one _).mpr
    intro b hb
    let d : G →* P := {
      toFun x := ⟨_, b.property x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' x y := by
        apply Subtype.ext
        change b.val (x*y) * (x*y)⁻¹ = b.val x * x⁻¹ * (b.val y * y⁻¹)
        rw [map_mul,mul_inv_rev,mul_assoc (b.val x) x⁻¹,
          mem_center_iff.mp (hz (b.property y)) x⁻¹]
        group }
    have h : d = 1 := ht _ (hp.to_subgroup _) (by
      intro x hx
      have he : b.val x = x :=
        congrArg (fun u : MulAut P => (u ⟨x,hp' hx⟩).val) hb
      exact Subtype.ext (mul_inv_eq_one.mpr he))
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    exact mul_inv_eq_one.mp (congrArg (fun u : G →* P => (u x).val) h)
  · intro y hy
    apply Subtype.ext
    apply disjoint_def.mp hd (hle y.property)
    rw [MonoidHom.mem_ker,hf,mul_inv_eq_one]
    exact congrArg Subtype.val hy

end Periods
end

section
namespace Periods
open Subgroup
variable {G : Type*} [CommGroup G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- If the p-torsion of an abelian p-group lies on one cyclic subgroup then the
group has at most one maximal subgroup. -/
lemma cyclic_of_line (hp : IsPGroup p G) (A : Subgroup G) [IsCyclic A]
    (h : ∀ x : G, x ^ p = 1 → x ∈ A) : IsCyclic G := by
  let f := (powMonoidHom p : G →* G)
  let i : f.ker → (powMonoidHom p : A →* A).ker := fun x =>
    ⟨⟨x.val,h _ x.property⟩,Subtype.ext x.property⟩
  have hi : Function.Injective i := fun _ _ he => Subtype.ext
    (congrArg (fun x : (powMonoidHom p : A →* A).ker => x.val.val) he)
  have hk := Nat.card_le_card_of_injective i hi
  rw [IsCyclic.card_powMonoidHom_ker A p] at hk
  have hk' := hk.trans (Nat.gcd_le_right _ (Fact.out : p.Prime).pos)
  have hm (M : Subgroup G) (hM : IsCoatom M) : f.range = M := by
    have hidx := hp.isCoatom_iff_index_eq_prime.mp hM
    apply eq_of_le_of_card_ge
    · rintro _ ⟨x,rfl⟩
      change x ^ p ∈ M
      rw [← hidx]
      exact M.pow_index_mem x
    · apply Nat.le_of_mul_le_mul_right _ (Fact.out : p.Prime).pos
      calc
        Nat.card M * p = Nat.card G := hidx ▸ M.card_mul_index
        _ = Nat.card f.range * Nat.card f.ker := by rw [← index_ker,index_mul_card]
        _ ≤ _ := Nat.mul_le_mul_left _ hk'
  exact isCyclic_of_isCoatom_subsingleton fun M N hM hN => (hm M hM).symm.trans (hm N hN)

/-- In the quotient by a maximal subgroup disjoint from a cyclic subgroup, the image
of that subgroup contains every element of prime order. -/
lemma quotient_cyclic_maximal (hp : IsPGroup p G) (A H : Subgroup G) [IsCyclic A]
    (hd : Disjoint A H) (hm : ∀ B : Subgroup G, Disjoint A B → H ≤ B → B ≤ H) :
    IsCyclic (G ⧸ H) := by
  let π := QuotientGroup.mk' H
  let X := A.map π
  have : IsCyclic X := isCyclic_of_surjective (π.subgroupMap A) (π.subgroupMap_surjective _)
  apply cyclic_of_line (hp.to_quotient H) X
  intro x hx
  by_contra h
  have hx1 : x ≠ 1 := fun he => h (he.symm ▸ X.one_mem)
  have hcard : Nat.card (zpowers x) = p :=
    (Nat.card_zpowers _).trans (orderOf_eq_prime hx hx1)
  have : Fact (Nat.card (zpowers x)).Prime := ⟨hcard.symm ▸ Fact.out⟩
  have hbot : X.subgroupOf (zpowers x) = ⊥ := by
    apply (eq_bot_or_eq_top_of_prime_card _).resolve_right
    intro he
    exact h (mem_subgroupOf.mp (show (⟨x,mem_zpowers x⟩ : zpowers x) ∈
      X.subgroupOf (zpowers x) by rw [he]; exact mem_top _))
  have hb : Disjoint A ((zpowers x).comap π) := by
    apply disjoint_def.mpr
    intro y hy hz
    have hmem : (⟨π y,hz⟩ : zpowers x) ∈ X.subgroupOf (zpowers x) :=
      mem_subgroupOf.mpr (mem_map_of_mem _ hy)
    rw [hbot,mem_bot] at hmem
    exact disjoint_def.mp hd hy ((QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hmem))
  have hle := hm _ hb ((show π.ker = H from QuotientGroup.ker_mk' H).ge.trans (ker_le_comap _ _))
  obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective H x
  have hyn : y ∈ H := hle (show π y ∈ zpowers x by rw [show π y = x from hy]; exact mem_zpowers x)
  exact hx1 (hy.symm.trans ((QuotientGroup.eq_one_iff _).mpr hyn))

/-- A cyclic subgroup of maximal order is a direct factor of a finite abelian p-group. -/
theorem cyclic_direct_factor (hp : IsPGroup p G) :
    ∃ A H : Subgroup G, IsCyclic A ∧ A.IsComplement' H ∧ Nat.card A = Monoid.exponent G := by
  obtain ⟨x,hx⟩ := Monoid.exists_orderOf_eq_exponent (G := G) Monoid.ExponentExists.of_finite
  let A := zpowers x
  obtain ⟨H,hH,hmax⟩ := (Set.toFinite {H : Subgroup G | Disjoint A H}).exists_maximal
    ⟨⊥,disjoint_bot_right⟩
  have hd : Disjoint A H := hH
  have : IsCyclic (G ⧸ H) := quotient_cyclic_maximal hp A H hd (fun _ h h' => hmax h h')
  obtain ⟨y,hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ H)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  have hi : Nat.card (G ⧸ H) ≤ Nat.card A := by
    rw [← hy,Nat.card_zpowers,hx]
    apply Nat.le_of_dvd Monoid.ExponentExists.of_finite.exponent_pos
    rw [orderOf_dvd_iff_pow_eq_one,← QuotientGroup.mk_pow,Monoid.pow_exponent_eq_one,
      QuotientGroup.mk_one]
  have hsur : Function.Surjective ((QuotientGroup.mk' H).comp A.subtype) := by
    apply Function.Injective.bijective_of_nat_card_le _ hi |>.2
    apply (injective_iff_map_eq_one _).mpr
    intro z hz
    exact Subtype.ext (disjoint_def.mp hd z.property ((QuotientGroup.eq_one_iff _).mp hz))
  refine ⟨A,H,inferInstance,isComplement'_of_disjoint_and_mul_eq_univ hd ?_,
    (Nat.card_zpowers x).trans hx⟩
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨a,ha⟩ := hsur z
  exact ⟨a.val,a.property,a.val⁻¹*z,QuotientGroup.eq.mp ha,mul_inv_cancel_left _ _⟩

end Periods
end

section
namespace Periods
open Subgroup
variable {G : Type*} [CommGroup G]

/-- Reflection in a direct summand of an abelian group. -/
lemma reflect_summand {A H : Subgroup G} (hs : A.IsComplement' H) :
    ∃ b : MulAut G, b ^ 2 = 1 ∧ (∀ x, b x * x⁻¹ ∈ A) ∧ ∀ x ∈ A, b x = x⁻¹ := by
  obtain ⟨-,r,hr,-⟩ := central_retract (show A ≤ center G by rw [center_eq_top]; exact le_top) hs
  let b := (MonoidHom.id G) / ((A.subtype.comp r)^2)
  have hb (x : G) : b x = x / (r x).val ^ 2 := rfl
  have hb' (x) : b (b x) = x := by
    rw [hb,hb,map_div,map_pow,hr,coe_div,coe_pow,div_pow]
    simp only [div_eq_mul_inv]
    group
  let a : MulAut G := { b with invFun := b, left_inv := hb', right_inv := hb' }
  refine ⟨a,by rw [sq]; exact MulEquiv.ext hb',?_,?_⟩
  · intro x
    change b x * x⁻¹ ∈ A
    rw [hb,div_eq_mul_inv,mul_comm x, mul_inv_cancel_right]
    exact A.inv_mem (A.pow_mem (r x).property _)
  · intro x hx
    change b x = x⁻¹
    rw [hb,show r x = ⟨x,hx⟩ from hr ⟨x,hx⟩]
    simp [sq]

variable [Finite G] {p q : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- Commuting with a shear preserves its displacement values equivariantly. -/
theorem preserve_shear [Group.IsNilpotent (MulAut G)]
    (B : Subgroup G) (he : ∀ z ∈ B, z ^ p = 1) (d : G →* B) (hd : B ≤ d.ker)
    (a : MulAut G) (hc : (orderOf a).Coprime p) (x : G) :
    a (d x).val = (d (a x)).val := by
  obtain ⟨b,hb⟩ := Shears.realize (show B ≤ center G by rw [center_eq_top]; exact le_top)
    d (fun x hx => hd hx)
  have hbp : b.val ^ p = 1 := by
    apply MulEquiv.ext
    intro y
    have h : b.val (b.val y * y⁻¹) = b.val y * y⁻¹ := by
      rw [hb]; exact b.property.1 _ (d y).property
    rw [CentralLift.iterate_eq _ _ h,hb,he _ (d y).property,one_mul,MulAut.one_apply]
  have hcomm : Commute a b.val := Group.IsNilpotent.commute_of_orderOf_coprime
    (Nat.Coprime.of_dvd_right (orderOf_dvd_of_pow_eq_one hbp) hc)
  have h : a (b.val x) = b.val (a x) := congrArg (fun t : MulAut G => t x) hcomm.eq
  rw [← hb,← hb,map_mul,h,map_inv]

variable [Fact q.Prime]

/-- A finite abelian p-group with nilpotent automorphism group and a fixed-point-free
automorphism of foreign prime order is cyclic. -/
theorem cyclic_of_foreign [Group.IsNilpotent (MulAut G)]
    (hp : IsPGroup p G) (hne : p ≠ q) (a : MulAut G) (ha : orderOf a = q)
    (hf : ∀ x, a x = x → x = 1) : IsCyclic G := by
  by_contra hcy
  have : Nontrivial G := by
    by_contra hn
    have := not_nontrivial_iff_subsingleton.mp hn
    exact hcy isCyclic_of_subsingleton
  obtain ⟨A,H,hA,hs,he⟩ := cyclic_direct_factor hp
  have han : A ≠ ⊤ := by
    intro h
    obtain ⟨x,hx⟩ := A.isCyclic_iff_exists_zpowers_eq.mp hA
    exact hcy (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,hx.trans h⟩)
  have hdvd : p ∣ Nat.card A := by
    apply (hp.to_subgroup A).card_eq_or_dvd.resolve_left
    intro h
    obtain ⟨x,hx⟩ := exists_ne (1 : G)
    have hx' := Monoid.pow_exponent_eq_one x
    rw [← he,h,pow_one] at hx'
    exact hx hx'
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let B := zpowers z.val
  have hba : B ≤ A := zpowers_le.mpr z.property
  have hcard : Nat.card B = p := (Nat.card_zpowers _).trans ((orderOf_coe _).trans hz)
  have hb (y : G) (hy : y ∈ B) : y ^ p = 1 := by
    rw [← hcard]
    exact congrArg (fun b : B => b.val) (pow_card_eq_one' (x := (⟨y,hy⟩ : B)))
  obtain ⟨d,hd,hne'⟩ := CharacterGeneration.exists_character hp hcard han
  obtain ⟨x,hx⟩ : ∃ x, d x ≠ 1 := by
    by_contra! h
    exact hne' (MonoidHom.ext h)
  have hdx : (d x).val ≠ 1 := fun h => hx (Subtype.ext h)
  have ho : orderOf (d x).val = p := orderOf_eq_prime (hb _ (d x).property) hdx
  have hker : B ≤ d.ker := fun y hy => hd _ (hba hy)
  by_cases htwo : p = 2
  · have hc : (orderOf a).Coprime p := by
      rw [ha]
      exact (Nat.coprime_primes (Fact.out : q.Prime) (Fact.out : p.Prime)).mpr hne.symm
    have h := preserve_shear B hb d hker a hc x
    have hy : d (a x) ≠ 1 := by
      intro h'
      apply hdx
      apply a.injective
      rw [h,h',coe_one,map_one]
    have ht : Nat.card B = 2 := hcard.trans htwo
    have hh : d (a x) = d x := by
      by_contra h'
      have : 3 ≤ Nat.card B := by
        classical
        let := Fintype.ofFinite B
        rw [Nat.card_eq_fintype_card]
        have hlo := Finset.card_le_univ ({1,d x,d (a x)} : Finset B)
        simpa [hx,hy,h',Ne.symm hx,Ne.symm hy,Ne.symm h'] using hlo
      omega
    rw [hh] at h
    exact hdx (hf _ h)
  · obtain ⟨b,hb2,hbA,hbi⟩ := reflect_summand hs
    have hc : (orderOf b).Coprime p := Nat.Coprime.of_dvd_left
      (orderOf_dvd_of_pow_eq_one hb2)
      ((Nat.coprime_primes Nat.prime_two (Fact.out : p.Prime)).mpr (Ne.symm htwo))
    have h := preserve_shear B hb d hker b hc x
    have h' := hd _ (hbA x)
    rw [map_mul,map_inv,mul_inv_eq_one] at h'
    rw [hbi _ (hba (d x).property),h'] at h
    have heq : (d x).val ^ 2 = 1 := by rw [sq]; exact (congrArg ((d x).val * ·) h.symm).trans (mul_inv_cancel _)
    exact htwo ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
      (ho ▸ orderOf_dvd_of_pow_eq_one heq))

end Periods
end

section
namespace Periods
open Subgroup CyclicDescent
open scoped IsMulCommutative
variable {G : Type*} [Group G] {P : Subgroup G} [P.Characteristic]

/-- The local subgroup is central in the full automorphism group when restriction
to the cyclic characteristic factor is injective. -/
theorem over_central_of_restrict [IsCyclic P] (hi : Function.Injective (restrictOver P)) :
    over P ≤ center (MulAut G) := by
  intro a ha
  apply mem_center_iff.mpr
  intro b
  let t : MulAut P := (b.subgroupMap P).trans
    (MulEquiv.subgroupCongr (characteristic_iff_map_eq.mp inferInstance b))
  let u : over P := ⟨a,ha⟩
  let v : over P := ⟨b * a * b⁻¹,Normal.conj_mem _ ha b⟩
  have h : restrictOver P v * t = t * restrictOver P u := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change b (a (b⁻¹ (b x.val))) = b (a x.val)
    rw [MulAut.inv_apply_self]
  have hcomm : t * restrictOver P u = restrictOver P u * t := by
    apply (IsCyclic.mulAutMulEquiv P).injective
    rw [map_mul,map_mul,mul_comm]
  have he : v = u := hi (mul_right_cancel (h.trans hcomm))
  exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val he)

variable [Finite G] {p : ℕ} [Fact p.Prime] [Group.IsNilpotent (over P)]

/-- A local subgroup with a foreign prime divisor acts on a central cyclic direct
factor. Its order drops and introduces no prime exceeding p. -/
theorem foreign_result (hp : IsPGroup p P)
    (hact : IsPGroup p (MulAut.conjNormal (H := P)).range)
    {S : Subgroup G} (hs : P.IsComplement' S) (hnot : ¬ IsPGroup p (over P)) :
    P ≤ center G ∧ S.Normal ∧ (∀ d : S →* P, d = 1) ∧
    Function.Bijective (restrictOver P) ∧ IsCyclic P ∧ over P ≤ center (MulAut G) ∧
      p ≠ 2 ∧ Nat.card (over P) < Nat.card P ∧
      ∀ r : ℕ, r.Prime → r ∣ Nat.card (over P) → r ≤ p := by
  obtain ⟨q,hq,hne,a,ha⟩ := foreign_prime hnot
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hc,hn,ht,hb,hf⟩ := foreign_structure hp hact hs hne ha
  let e := MulEquiv.ofBijective (restrictOver P) hb
  have : Group.IsNilpotent (MulAut P) := Group.nilpotent_of_mulEquiv e
  have : IsMulCommutative P := isMulCommutative_iff.mpr
    fun x y => Subtype.ext (mem_center_iff.mp (hc y.property) x)
  have horder : orderOf (e a) = q := (e.orderOf_eq a).trans ha
  have hcy : IsCyclic P := cyclic_of_foreign hp hne (e a) horder hf
  have hnt : Nontrivial P := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    have h1 : e a = 1 := MulEquiv.ext fun _ => Subsingleton.elim _ _
    exact hq.ne_one (horder.symm.trans (orderOf_eq_one_iff.mpr h1))
  have hh : Nat.card (over P) = (Nat.card P).totient :=
    (Nat.card_congr e.toEquiv).trans (IsCyclic.card_mulAut P)
  obtain ⟨n,hn',hnc⟩ := hp.nontrivial_iff_card.mp hnt
  have he := (hh.trans (congrArg Nat.totient hnc)).trans
    (Nat.totient_prime_pow (Fact.out : p.Prime) hn')
  refine ⟨hc,hn,ht,hb,hcy,over_central_of_restrict hb.1,?_,
    hh.trans_lt (Nat.totient_lt _ Finite.one_lt_card),?_⟩
  · intro htwo
    apply hnot
    apply IsPGroup.of_card (n := n - 1)
    simpa only [htwo, Nat.reduceSub, mul_one] using he
  · intro r hr hd
    rw [he,hr.dvd_mul] at hd
    rcases hd with hd | hd
    · exact Nat.le_of_dvd (Fact.out : p.Prime).pos (hr.dvd_of_dvd_pow hd)
    · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) hd).trans
        (Nat.sub_le _ _)

end Periods
end

/-! ## Separation of primes around a cycle -/

section
namespace Periods
open Subgroup CyclicDescent

variable {G : Type} [Group G] [Finite G] {f : G →* G}
    {g : MulAut G →* MulAut G} {p n B : ℕ} [Fact p.Prime]

lemma Orbit.foreign (o : Orbit n B G) (h : Stable f) (hn : ¬ IsPGroup p (over (primePart p f))) :
    over (primePart p f) ≤ center (MulAut G) ∧ p ≠ 2 ∧
    Nat.card (over (primePart p f)) < Nat.card (primePart p f) ∧
    ∀ q : ℕ, q.Prime → q ∣ Nat.card (over (primePart p f)) → q ≤ p := by
  have := h.primePart_characteristic (p := p)
  have := o.local_nil (p := p) h
  obtain ⟨m,hm⟩ := h.bound
  obtain ⟨-, -, -, -, -, hy⟩ := foreign_result (primePart_isPGroup p f)
    (action_isPGroup (primePart_isPGroup p f) ((primePart_le _ _).trans hm))
    h.primePart_split hn
  exact hy

lemma Orbit.separate_at (o : Orbit n B G) (h : Stable f)
    (hm : ∀ q, q.Prime → Exception n B q → q ≤ p)
    {a : MulAut G} (ha : a ∈ over f.ker) (hp : ∃ j : ℕ, a ^ (p ^ j) = 1) :
    a ∈ over (primePart p f) := by
  by_contra hx
  obtain ⟨q,hq,hne,hn,hd⟩ := order_projection ha Fact.out h hp hx
  have : Fact q.Prime := ⟨hq⟩
  have h₁ := (o.foreign h hn).2.2.2 p Fact.out hd
  have h₂ := hm q hq ⟨G,_,_,o,f,h,hn⟩
  exact hne (le_antisymm h₂ h₁)

/-- Distinct primes cannot contribute to one another on a finite cycle.
Otherwise the largest exceptional prime gives a strictly decreasing factor. -/
theorem no_exception (n B p : ℕ) [Fact p.Prime] : ¬ Exception n B p := by
  classical
  intro hx
  let R (q : ℕ) := q.Prime ∧ Exception n B q
  let q := Nat.findGreatest R B
  have hh : R q := Nat.findGreatest_spec (exception_bound hx) ⟨Fact.out,hx⟩
  have hq : Fact q.Prime := ⟨hh.1⟩
  have hm (r : ℕ) (hr : r.Prime) (he : Exception n B r) : r ≤ q := by
    have : Fact r.Prime := ⟨hr⟩
    exact Nat.le_findGreatest (P := R) (exception_bound he) ⟨hr,he⟩
  obtain ⟨X,_,_,o,f,h,hf⟩ := hh.2
  apply hf
  apply descent_no_exception o h
  · intro H _ _ u v ho hu hv l hn
    have hle := linked_part_le (p := q) hu l (fun ha hp => ho.separate_at hu hm ha hp)
    obtain ⟨hc,hod,hlt,_⟩ := ho.foreign hu hn
    have := hv.primePart_characteristic (p := q)
    exact ⟨lt_of_le_of_lt (card_le_of_le hle) hlt,fun hnt =>
      central_foreign (primePart_isPGroup q v) hod hnt (hle.trans hc) hv.primePart_split⟩
  · intro H _ _ u v ho hu _ l
    exact linked_part_le hu l (fun ha hp => ho.separate_at hu hm ha hp)

theorem Orbit.local_p (o : Orbit n B G) (h : Stable f) :
    IsPGroup p (over (primePart p f)) := by
  by_contra hn
  exact no_exception n B p ⟨G,_,_,o,f,h,hn⟩

theorem Orbit.block_next (o : Orbit n B G) (h : Stable f) (k : Stable g) (l : Linked f g) :
    block p g = over (primePart p f) :=
  l.block_eq h k (fun ha hp => o.separate_at h (fun q hq hn => by
    have : Fact q.Prime := ⟨hq⟩
    exact (no_exception n B q hn).elim) ha hp) (o.local_p h)

end Periods
end

/-! ## Extending the action of a complement -/

section
namespace Periods
open Subgroup CyclicDescent

variable {G S : Type*} [Group G] [Group S] {P C : Subgroup G} [P.Normal]

lemma complementary_pair (h : P.IsComplement' C) (x : G) :
    ∃ y ∈ P, ∃ z ∈ C, y * z = x :=
  mem_sup_of_normal_left.mp (h.sup_eq_top.symm ▸ mem_top _)

/-- Extend a homomorphism acting on P by fixing the given complement. -/
lemma extend_complement (h : P.IsComplement' C) (θ : S →* MulAut P)
    (hc : ∀ s, ∀ c ∈ C, Commute (θ s) (MulAut.conjNormal c)) :
    ∃ γ : S →* MulAut G, (∀ s, γ s ∈ over P) ∧
      (∀ s, ∀ x : P, γ s x = (θ s x).val) ∧ (∀ s, ∀ c ∈ C, γ s c = c) := by
  let φ := P.normalizerMonoidHom.comp (inclusion (show C ≤ normalizer (P : Set G) by
    rw [normalizer_eq_top]; exact le_top))
  let e : (P ⋊[φ] C) ≃* G := SemidirectProduct.mulEquivSubgroup h
  have comm (s : S) (c : C) : (φ c).trans (θ s) = (θ s).trans (φ c) :=
    (hc s c c.property).eq
  let u (s : S) : MulAut (P ⋊[φ] C) := SemidirectProduct.congr
    (φ₁ := φ) (φ₂ := φ) (θ s) (MulEquiv.refl C) (comm s)
  let g (s : S) := (e.symm.trans (u s)).trans e
  have hv (s : S) (x : P) (y : C) : g s (x.val * y.val) = (θ s x).val * y.val := by
    change e (u s (e.symm (e ⟨x,y⟩))) = _
    rw [e.symm_apply_apply]
    rfl
  have hm (s t : S) : g (s*t) = g s * g t := by
    apply MulEquiv.ext
    intro z
    obtain ⟨x,hx,y,hy,rfl⟩ := complementary_pair h z
    change g (s*t) ((⟨x,hx⟩ : P).val * (⟨y,hy⟩ : C).val) =
      g s (g t ((⟨x,hx⟩ : P).val * (⟨y,hy⟩ : C).val))
    rw [hv,hv,hv,map_mul,MulAut.mul_apply]
  refine ⟨MonoidHom.mk' g hm,?_,?_,?_⟩
  · intro s z
    obtain ⟨x,hx,y,hy,rfl⟩ := complementary_pair h z
    change g s ((⟨x,hx⟩ : P).val * (⟨y,hy⟩ : C).val) * (x*y)⁻¹ ∈ P
    rw [hv,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    exact P.mul_mem (θ s _).property (P.inv_mem hx)
  · intro s x
    change g s x = _
    simpa only [Subgroup.coe_one,mul_one] using hv s x 1
  · intro s c hc
    change g s c = _
    simpa only [Subgroup.coe_one,map_one,one_mul] using hv s 1 ⟨c,hc⟩

variable [Finite G] {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- On a subgroup S of G, the simultaneous displacement and conjugation map
has p-group image. It therefore factors through every maximal p-quotient. -/
lemma displacement_factor (hp : IsPGroup p P) (hb : P ≤ upperCentralSeries G n)
    {d : MulAut G} (hd : d ∈ over P) (S : Subgroup G) :
    ∃ v : S ⧸ pResidual p S → P, ∀ s : S, (v s).val = d s.val * s.val⁻¹ := by
  let a := MulAut.conjNormal (H := P)
  let φ := a.range.subtype
  let l : S →* (P ⋊[φ] a.range) := {
    toFun x := ⟨⟨d x * x.val⁻¹,hd x⟩,a.rangeRestrict x⟩
    map_one' := SemidirectProduct.ext
      (Subtype.ext (show d 1 * (1 : G)⁻¹ = 1 by simp)) (map_one _)
    map_mul' x y := by
      refine SemidirectProduct.ext (Subtype.ext ?_) (map_mul a.rangeRestrict x.val y.val)
      change d (x.val*y.val) * (x.val*y.val)⁻¹ =
        (d x * x.val⁻¹) * (x.val * (d y * y.val⁻¹) * x.val⁻¹)
      rw [map_mul]
      group }
  have h : IsPGroup p (P ⋊[φ] a.range) := by
    obtain ⟨j,hj⟩ := IsPGroup.iff_card.mp hp
    obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (action_isPGroup hp hb)
    exact IsPGroup.of_card (n := j+k) (by rw [SemidirectProduct.card,hj,hk,pow_add])
  obtain ⟨m,hm⟩ := pQuotient_factor l (h.to_subgroup _)
  exact ⟨fun z => (m z).left,fun s =>
    congrArg (fun y : P ⋊[φ] a.range => y.left.val) (hm s)⟩

end Periods
end

section
namespace Periods
open Subgroup CyclicDescent

variable {G : Type*} [Group G] {P C : Subgroup G}
lemma same_on_complement (h : P.IsComplement' C) [P.Normal]
    {a b : MulAut G} (ha : ∀ x ∈ P, a x = b x) (hb : ∀ x ∈ C, a x = b x) :
    a = b := by
  apply MulEquiv.ext
  intro z
  obtain ⟨x,hx,y,hy,rfl⟩ := complementary_pair h z
  rw [map_mul,map_mul,ha x hx,hb y hy]

/-- A comparison automorphism on P induces the desired conjugation on the
group of automorphisms acting trivially on G/P. -/
lemma compare_conj (h : P.IsComplement' C) [P.Characteristic]
    {d u γ : MulAut G} (hd : d ∈ over P) (hu : ∀ x ∈ C, u x ∈ C)
    (hg : ∀ x ∈ P, γ x = u x) (hγ : ∀ x ∈ C, γ x = x)
    (hv : ∀ x ∈ C, d (u x) * (u x)⁻¹ = d x * x⁻¹) :
    u * d * u⁻¹ = γ * d * γ⁻¹ := by
  let e := γ⁻¹ * u
  have he (x : G) (hx : x ∈ P) : e x = x := by
    dsimp only [e]
    rw [MulAut.mul_apply,← hg x hx,MulAut.inv_apply_self]
  have hc (x : G) (hx : x ∈ C) : e x = u x := by
    dsimp only [e]
    rw [MulAut.mul_apply]
    exact (congrArg (fun y : G => (γ⁻¹ : MulAut G) y) (hγ _ (hu _ hx)).symm).trans (MulAut.inv_apply_self G γ (u x))
  have hcomm : e * d = d * e := by
    apply same_on_complement h
    · intro x hx
      have hm : d x ∈ P := characteristic_iff_le_comap.mp inferInstance d hx
      rw [MulAut.mul_apply G e d,MulAut.mul_apply G d e,he x hx,he _ hm]
    · intro x hx
      have h' := he _ (hd x)
      rw [map_mul,map_inv,hc x hx] at h'
      rw [MulAut.mul_apply G e d,MulAut.mul_apply G d e,hc x hx]
      exact mul_right_cancel (h'.trans (hv x hx).symm)
  dsimp only [e] at hcomm
  calc
    _ = γ * (γ⁻¹ * u * d) * u⁻¹ := by group
    _ = _ := by rw [hcomm]; group

variable {p : ℕ} [Fact p.Prime] {X : Type} [Group X] [Finite X] {f : X →* X}

omit [Fact p.Prime] in
lemma Stable.separate_complement (h : Stable f) (u : X)
    (hu : u ∈ primeRest p f ⊔ f.range) :
    ∃ r ∈ primeRest p f, ∃ s : f.range, r * s.val = u := by
  have := h.rest_characteristic p
  obtain ⟨r,hr,s,hs,rfl⟩ := mem_sup_of_normal_left.mp hu
  exact ⟨r,hr,⟨s,hs⟩,rfl⟩

lemma Stable.over_displacement (h : Stable f) {d : MulAut X}
    (hd : d ∈ over (primePart p f)) (x : X) (hx : x ∈ primeRest p f) (s : f.range) :
    d (x * s.val) * (x * s.val)⁻¹ = d s.val * s.val⁻¹ := by
  have hR := h.rest_characteristic p
  have hdx : d x = x := by
    have hm : d x ∈ primeRest p f := characteristic_iff_le_comap.mp hR d hx
    exact mul_inv_eq_one.mp (disjoint_def.mp h.prime_disjoint (hd x)
      (mul_mem hm (inv_mem hx)))
  have hm := (h.prime_commute _ _ (hd s.val) hx).eq
  rw [map_mul,hdx,mul_inv_rev,← mul_assoc,mul_assoc x (d s.val),← hm,mul_inv_cancel_right]

lemma Stable.invariant_displacement (h : Stable f)
    [IsCyclic (f.range ⧸ pResidual p f.range)] (s : f.range)
    {d : MulAut X} (hd : d ∈ over (primePart p f)) (x : X)
    (hx : x ∈ primeRest p f ⊔ f.range) :
    d (MulAut.conj s.val x) * (MulAut.conj s.val x)⁻¹ = d x * x⁻¹ := by
  have := h.primePart_characteristic (p := p)
  have := h.rest_characteristic p
  obtain ⟨k,hk⟩ := h.bound
  obtain ⟨v,hv⟩ := displacement_factor (primePart_isPGroup p f) ((primePart_le p f).trans hk)
    hd f.range
  obtain ⟨r,hr,t,rfl⟩ := h.separate_complement x hx
  have hrt : MulAut.conj s.val r ∈ primeRest p f :=
    Normal.conj_mem _ hr _
  have hs : MulAut.conj s.val t.val = (s*t*s⁻¹).val := rfl
  rw [map_mul,hs,h.over_displacement hd _ hrt,h.over_displacement hd _ hr,← hv,← hv]
  let := IsCyclic.commGroup (α := f.range ⧸ pResidual p f.range)
  rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,
    mul_comm (s : f.range ⧸ pResidual p f.range),mul_inv_cancel_right]

lemma Stable.commute_slope (h : Stable f)
    [IsCyclic (f.range ⧸ pResidual p f.range)] [(primePart p f).Normal] (s : f.range)
    (x : X) (hx : x ∈ primeRest p f ⊔ f.range) :
    Commute (MulAut.conjNormal (H := primePart p f) s.val) (MulAut.conjNormal x) := by
  obtain ⟨r,hr,t,rfl⟩ := h.separate_complement x hx
  have hr' : MulAut.conjNormal (H := primePart p f) r = 1 := by
    apply MulEquiv.ext; intro y; apply Subtype.ext
    rw [MulAut.conjNormal_apply,← (h.prime_commute _ _ y.property hr).eq,mul_inv_cancel_right]
    rfl
  obtain ⟨k,hk⟩ := h.bound
  obtain ⟨b,hb⟩ := action_factor (primePart_isPGroup p f) ((primePart_le p f).trans hk) f.range
  let := IsCyclic.commGroup (α := f.range ⧸ pResidual p f.range)
  rw [map_mul,hr',one_mul,← hb,← hb]
  exact (show Commute (s : f.range ⧸ pResidual p f.range) (t : f.range ⧸ pResidual p f.range)
      from mul_comm _ _).map b

end Periods
end

section
namespace Periods
open Subgroup CyclicDescent

variable {p n : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] {f : G →* G}

lemma Stable.centralizes_rest (h : Stable f) {A : Subgroup G} (ha : IsPGroup p A) :
    A ≤ centralizer (primeRest p f : Set G) := by
  apply le_centralizer_iff.mp
  refine iSup_le fun q => iSup_le fun hq => ?_
  have : Fact q.val.Prime := ⟨support_prime q⟩
  have := h.primePart_characteristic (p := q.val)
  obtain ⟨k,hk⟩ := h.bound
  exact le_centralizer_iff.mp (centralizes_other_prime (primePart_isPGroup q.val f)
    ((primePart_le _ _).trans hk) (Ne.symm hq) ha)

lemma Stable.centralizes_complement (h : Stable f) {z : f.range}
    (hz : z ∈ center f.range) (he : ∃ k : ℕ, z ^ (p ^ k) = 1) :
    z.val ∈ centralizer (↑(primeRest p f ⊔ f.range) : Set G) := by
  obtain ⟨k,hk⟩ := he
  have hy : z.val ^ (p ^ k) = 1 := congrArg Subtype.val hk
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (orderOf_dvd_of_pow_eq_one hy)
  have ha : IsPGroup p (zpowers z.val) := IsPGroup.of_card ((Nat.card_zpowers _).trans hi)
  have hm := h.centralizes_rest ha (mem_zpowers z.val)
  apply mem_centralizer_iff.mpr
  intro x hx
  obtain ⟨r,hr,t,rfl⟩ := h.separate_complement x hx
  exact (show Commute r z.val from mem_centralizer_iff.mp hm _ hr).mul_left
    (show Commute t.val z.val from congrArg Subtype.val (mem_center_iff.mp hz t))

/-- On a stable complement S, the family γ acts as conjugation on Mₚ
and fixes the factors outside Mₚ pointwise. -/
structure PrimeAction (p : ℕ) (f : G →* G) (γ : f.range →* MulAut G) : Prop where
  local_mem : ∀ s, γ s ∈ over (primePart p f)
  onPart : ∀ s, ∀ x ∈ primePart p f, γ s x = MulAut.conj s.val x
  fixed : ∀ s, ∀ x ∈ primeRest p f ⊔ f.range, γ s x = x
  conjugation : ∀ s : f.range, ∀ d ∈ over (primePart p f),
    MulAut.conj s.val * d * (MulAut.conj s.val)⁻¹ = γ s * d * (γ s)⁻¹
  central : ∀ z ∈ center f.range, (∃ k : ℕ, z ^ (p ^ k) = 1) → γ z = MulAut.conj z.val

theorem Stable.gamma_of_cyclic (h : Stable f) [IsCyclic (f.range ⧸ pResidual p f.range)] :
    ∃ γ : f.range →* MulAut G, PrimeAction p f γ := by
  have := h.primePart_characteristic (p := p)
  let θ := (MulAut.conjNormal (H := primePart p f)).comp f.range.subtype
  have hs := h.primePart_split (p := p)
  obtain ⟨γ,hl,hP,hC⟩ := extend_complement hs θ h.commute_slope
  have he (s : f.range) (x : G) (hx : x ∈ primePart p f) :
      γ s x = MulAut.conj s.val x := hP s ⟨x,hx⟩
  refine ⟨γ,hl,he,hC,?_,?_⟩
  · intro s d hd
    have hmem : s.val ∈ primeRest p f ⊔ f.range :=
      (show f.range ≤ primeRest p f ⊔ f.range from le_sup_right) s.property
    apply compare_conj hs hd _ (he s) (hC s) (h.invariant_displacement s hd)
    intro c hc
    exact mul_mem (mul_mem hmem hc) (inv_mem hmem)
  · intro z hz ht
    apply same_on_complement hs (he z)
    intro x hx
    rw [hC _ _ hx,MulAut.conj_apply,← mem_centralizer_iff.mp
      (h.centralizes_complement hz ht) x hx,mul_inv_cancel_right]

theorem Stable.gamma (h : Stable f) (r : term G n ≃* G) (hn : 0 < n)
    (hd : p ∣ Nat.card f.ker) : ∃ γ : f.range →* MulAut G, PrimeAction p f γ := by
  have := h.p_image_cyclic r hn hd
  exact h.gamma_of_cyclic

end Periods
end

/-! ## The image of the central p-subgroup -/

section
namespace Periods
open Subgroup CyclicDescent

variable {G : Type} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime] {f : G →* G}
    {g : MulAut G →* MulAut G} {γ : f.range →* MulAut G}

lemma full_of_retract [IsCyclic (G ⧸ pResidual p G)]
    (a : G →* G) (ha : ∀ x, a x ∈ pCenter p G)
    (hr : ∀ z ∈ pCenter p G, a z = z) (hn : pCenter p G ≠ ⊥) :
    Full p G := by
  let Z := pCenter p G
  have : Nontrivial Z := Z.nontrivial_iff_ne_bot.mpr hn
  let T := G ⧸ pResidual p G
  let π := QuotientGroup.mk' (pResidual p G)
  have hT := pQuotient_isPGroup p G
  have hA : IsPGroup p a.range := (pCenter_p p G).of_injective
    (inclusion (show a.range ≤ Z by rintro _ ⟨x,rfl⟩; exact ha _)) (inclusion_injective _)
  obtain ⟨b,hb⟩ := pQuotient_factor a hA
  have hi : Function.Injective b := by
    rw [← MonoidHom.ker_eq_bot_iff]
    by_contra hc
    have : Nontrivial b.ker := b.ker.nontrivial_iff_ne_bot.mpr hc
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p
      ((pCenter_p p G).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
    obtain ⟨hp,hz1⟩ := orderOf_eq_prime_iff.mp hz
    have he : π z.val ^ p = 1 := by
      rw [← map_pow,show z.val ^ p = 1 from congrArg Subtype.val hp,map_one]
    have hm : π z.val ∈ b.ker := CentralLift.mem_of_pow_eq_one hT b.ker he
    have hz' : b z.val = 1 := hm
    rw [hb,hr _ z.property] at hz'
    exact hz1 (Subtype.ext hz')
  intro x
  refine ⟨a x,ha x,?_⟩
  rw [← QuotientGroup.eq_one_iff,QuotientGroup.mk_mul,QuotientGroup.mk_inv,mul_inv_eq_one]
  exact hi (by rw [hb,hb,hr _ (ha _)])

omit [Fact p.Prime] in
lemma Linked.over_pCenter (l : Linked f g) (h : Stable f)
    (hp : IsPGroup p (over (primePart p f))) {a : MulAut G} (ha : a ∈ over (primePart p f)) :
    g.rangeRestrict a ∈ pCenter p g.range := by
  obtain ⟨e,he⟩ := l.range_equiv h
  obtain ⟨x,hx⟩ := l.image a
  obtain ⟨i,hi⟩ := hp ⟨a,ha⟩
  have hi' : a ^ (p ^ i) = 1 := congrArg Subtype.val hi
  have hc := l.over_central h x (over_mono (primePart_le p f) ha) hx
  have heq : e (f.rangeRestrict x) = g.rangeRestrict a := Subtype.ext ((he _).trans hx.symm)
  refine ⟨heq ▸ center_transfer e hc,i,?_⟩
  rw [← map_pow,hi',map_one]

omit [Fact p.Prime] in
lemma PrimeAction.retract (hγ : PrimeAction p f γ) (h : Stable f)
    (l : Linked f g) (hp : IsPGroup p (over (primePart p f))) :
    ∃ a : f.range →* f.range, (∀ x, a x ∈ pCenter p f.range) ∧
      (∀ z ∈ pCenter p f.range, a z = z) ∧ ∀ s, g (γ s) = MulAut.conj (a s).val := by
  obtain ⟨e,he⟩ := l.range_equiv h
  let a := e.symm.toMonoidHom.comp (g.rangeRestrict.comp γ)
  have hu (s : f.range) : e (a s) = g.rangeRestrict (γ s) := e.apply_symm_apply _
  refine ⟨a,fun x => pCenter_map e.symm (l.over_pCenter h hp (hγ.local_mem x)),?_,?_⟩
  · intro z hz
    apply e.injective; apply Subtype.ext
    rw [hu,he,hγ.central z hz.1 hz.2]
    change g (MulAut.conj z.val) = _
    rw [l.natural]
    obtain ⟨z,⟨y,rfl⟩⟩ := z
    rw [h.idem]
  · intro s
    rw [← he,hu]
    rfl

omit [Fact p.Prime] in
lemma PrimeAction.killed (hγ : PrimeAction p f γ) (h : Stable f)
    (l : Linked f g) (hp : IsPGroup p (over (primePart p f)))
    (hz : pCenter p f.range = ⊥) (s : f.range) :
    γ s ∈ g.ker := by
  obtain ⟨a,ha,_,he⟩ := hγ.retract h l hp
  have h1 : a s = 1 := mem_bot.mp (hz ▸ ha s)
  rw [MonoidHom.mem_ker,he,h1,coe_one,map_one]

theorem Stable.split_dichotomy (h : Stable f) (r : term G n ≃* G) (hn : 0 < n)
    (hd : p ∣ Nat.card f.ker) {g : MulAut G →* MulAut G}
    (_k : Stable g) (l : Linked f g) (hp : IsPGroup p (over (primePart p f))) :
    Full p f.range ∨ pCenter p f.range = ⊥ := by
  have := h.p_image_cyclic r hn hd
  obtain ⟨γ,hγ⟩ := h.gamma_of_cyclic (p := p)
  obtain ⟨a,ha,hr,_⟩ := hγ.retract h l hp
  exact or_iff_not_imp_right.mpr (full_of_retract a ha hr)

end Periods
end

/-! ## Invariance of the prime support -/

section
namespace Periods
open Subgroup CyclicDescent

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    {f u : G →* G} {k : H →* H} {g : MulAut G →* MulAut G}
    {p n B : ℕ}

lemma Stable.retract (h : Stable f) (x : f.range) : f x.val = x.val := by
  obtain ⟨_,t,rfl⟩ := x
  exact h.idem t

lemma Stable.same_part [Fact p.Prime] (h : Stable f) (h' : Stable u) :
    primePart p f = primePart p u := by
  have ht := h.map_part (p := p) h' (MulEquiv.refl G)
  exact (map_id _).symm.trans ht

lemma Stable.same_range (h : Stable f) (h' : Stable k) (e : G ≃* H) :
    Nonempty (f.range ≃* k.range) := by
  let v := k.rangeRestrict.comp (e.toMonoidHom.comp f.range.subtype)
  have hi : Function.Injective v := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have hy : e x.val ∈ k.ker := congrArg Subtype.val hx
    exact Subtype.ext ((h.retract x).symm.trans ((h.transport h' e).mp hy))
  have hs : Function.Surjective v := by
    rintro ⟨_,y,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    refine ⟨f.rangeRestrict x,Subtype.ext ?_⟩
    have hh := (h.transport h' e (x := f x * x⁻¹)).mpr
      (by rw [MonoidHom.mem_ker,map_mul,map_inv,h.idem,mul_inv_cancel])
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at hh
    exact hh
  exact ⟨MulEquiv.ofBijective v ⟨hi,hs⟩⟩

lemma Orbit.ranges (o : Orbit n B G) (h : Stable f) (i : ℕ)
    {u : term G i →* term G i} (hu : Stable u) : Nonempty (f.range ≃* u.range) := by
  induction i with
  | zero => exact h.same_range hu (MulEquiv.refl _)
  | succ i ih =>
    obtain ⟨w,hw⟩ := (o.stage i).stable
    obtain ⟨g,hg,l⟩ := (o.stage i).link hw
    obtain ⟨e⟩ := ih hw
    obtain ⟨t,_⟩ := l.range_equiv hw
    obtain ⟨s⟩ := hg.same_range hu (MulEquiv.refl _)
    exact ⟨(e.trans t).trans s⟩

lemma Orbit.same_next_part [Fact p.Prime] (o : Orbit n B G) (h : Stable f) (k : Stable g)
    (hz : pCenter p f.range = ⊥) :
    primePart p g = over (primePart p f) := by
  obtain ⟨v,hv,l⟩ := o.link h
  obtain ⟨e,he⟩ := l.range_equiv h
  have hz' : pCenter p v.range = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have h1 := pCenter_map e.symm hx
    rw [hz,mem_bot] at h1
    exact mem_bot.mpr (e.symm.injective (h1.trans (map_one _).symm))
  have heq := o.block_next (p := p) h hv l
  rw [block,hz',Subgroup.map_bot,sup_bot_eq] at heq
  exact (k.same_part hv).trans heq

lemma part_nontrivial [Fact p.Prime] (h : Stable f) (hd : p ∣ Nat.card f.ker) :
    Nontrivial (primePart p f) := by
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have he : orderOf x.val = p := (orderOf_coe x).trans hx
  have hm := h.mem_prime_of_order x.property he
  exact ⟨⟨⟨_,hm⟩,1,fun h => (orderOf_eq_prime_iff.mp he).2 (congrArg Subtype.val h)⟩⟩

lemma part_dvd [Fact p.Prime] (h : Nontrivial (primePart p f)) :
    p ∣ Nat.card f.ker := by
  have hd := (primePart_isPGroup p f).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  exact hd.trans (card_dvd_of_le (primePart_le p f))

lemma Orbit.part_forward_zero [Fact p.Prime] (o : Orbit n B G)
    (h : Stable f) (hz : primePart p f = ⊥) (i : ℕ) :
    ∀ u : term G i →* term G i, Stable u → primePart p u = ⊥ := by
  induction i with
  | zero =>
    intro u hu
    exact (hu.same_part h).trans hz
  | succ i ih =>
    intro u hu
    obtain ⟨w,hw⟩ := (o.stage i).stable
    obtain ⟨v,hv,l⟩ := (o.stage i).link hw
    have hb := (o.stage i).block_next (p := p) hw hv l
    rw [trivial_over (ih w hw)] at hb
    exact (hu.same_part hv).trans (eq_bot_iff.mpr (le_sup_left.trans hb.le))

lemma Orbit.common_support [Fact p.Prime] (o : Orbit n B G)
    (h : Stable f) (hd : p ∣ Nat.card f.ker) (i : ℕ)
    {u : term G i →* term G i} (hu : Stable u) : p ∣ Nat.card u.ker := by
  apply part_dvd
  apply (primePart p u).nontrivial_iff_ne_bot.mpr
  intro ht
  have := part_nontrivial h hd
  have he (j : ℕ) : ∀ v : term G (i+j) →* term G (i+j), Stable v → primePart p v = ⊥ := by
    induction j with
    | zero => intro v hv; exact (hv.same_part hu).trans ht
    | succ j ih =>
      intro v hv
      obtain ⟨w,hw⟩ := (o.stage (i+j)).stable
      exact (o.stage (i+j)).part_forward_zero hw (ih w hw) 1 v hv
  obtain ⟨k,hk,⟨e⟩⟩ := late_return (Classical.choice o.ret) o.pos i
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨v,hv⟩ := (o.stage (i+j)).stable
  have he' := hv.map_part (p := p) h e
  rw [he j v hv,Subgroup.map_bot] at he'
  exact (primePart p f).nontrivial_iff_ne_bot.mp inferInstance he'.symm

lemma Orbit.dichotomy [Fact p.Prime] (o : Orbit n B G)
    (h : Stable f) (hd : p ∣ Nat.card f.ker) :
    Full p f.range ∨ pCenter p f.range = ⊥ := by
  obtain ⟨g,hg,l⟩ := o.link h
  exact h.split_dichotomy (Classical.choice o.ret) o.pos hd hg l (o.local_p h)

end Periods
end

/-! ## Choice of a centralizing complement -/

section
namespace Periods
open Subgroup CyclicDescent

variable {G : Type} [Group G] [Finite G] {p n B : ℕ} {f : G →* G}
    {g : MulAut G →* MulAut G} {γ : f.range →* MulAut G}

/-- A different splitting of the same quotient has the same stable kernel. -/
lemma Stable.change (h : Stable f) (v : G →* G) (hf : ∀ x, f (v x) = f x)
    (hv : ∀ x, v (f x) = v x) : Stable v := by
  have hi (x : G) : v (v x) = v x := by rw [← hv (v x),hf,hv]
  have he (x : G) : v x = 1 ↔ f x = 1 := by
    constructor
    · intro hx
      rw [← hf,hx,map_one]
    · intro hx
      rw [← hv,hx,map_one]
  have hk : v.ker = f.ker := by ext x; exact he x
  refine ⟨hi,fun x => (he x).trans (h.eventual x),hk.symm ▸ h.bound,?_,?_,?_⟩
  · rw [hk]; exact h.characteristic
  · apply isComplement'_of_disjoint_and_mul_eq_univ
    · apply disjoint_def.mpr
      rintro _ ha ⟨x,rfl⟩
      exact (hi x).symm.trans ha
    · apply Set.eq_univ_of_forall
      intro x
      refine ⟨x*(v x)⁻¹,?_,v x,⟨x,rfl⟩,inv_mul_cancel_right _ _⟩
      rw [SetLike.mem_coe,MonoidHom.mem_ker,map_mul,map_inv,hi,mul_inv_cancel]
  · intro a
    obtain ⟨s,hs⟩ := h.action a
    refine ⟨v.rangeRestrict s,fun x => ?_⟩
    change v (a x) = v s * v x * (v s)⁻¹
    rw [← hv (a x),hs,map_mul,map_mul,map_inv,hv]

omit [Finite G] in
lemma PrimeAction.inner_comm (hγ : PrimeAction p f γ) (s t : f.range) :
    Commute (γ s) (MulAut.conj t.val) := by
  have h := conj_congr (γ s) t.val
  change γ s * MulAut.conj t.val * (γ s)⁻¹ = _ at h
  have ht : t.val ∈ primeRest p f ⊔ f.range :=
    (show f.range ≤ primeRest p f ⊔ f.range from le_sup_right) t.property
  rw [hγ.fixed _ _ ht,mul_inv_eq_iff_eq_mul] at h
  exact h

omit [Finite G] in
lemma PrimeAction.comm (hγ : PrimeAction p f γ) (s t : f.range) : Commute (γ s) (γ t) := by
  have h := hγ.conjugation s (γ t) (hγ.local_mem t)
  rw [(hγ.inner_comm t s).symm.mul_inv_cancel] at h
  exact mul_inv_eq_iff_eq_mul.mp h.symm

omit [Finite G] in
lemma PrimeAction.twist (hγ : PrimeAction p f γ) :
    ∃ b : f.range →* MulAut G, (∀ s, b s = (γ s)⁻¹ * MulAut.conj s.val) ∧
      ∀ s, b s ∈ centralizer (over (primePart p f) : Set (MulAut G)) := by
  let b (s : f.range) := (γ s)⁻¹ * MulAut.conj s.val
  have hm (s t : f.range) : b (s*t) = b s * b t := by
    dsimp only [b]
    rw [map_mul,mul_inv_rev,coe_mul,map_mul,(hγ.comm s t).inv_inv.symm.eq]
    exact (hγ.inner_comm t s).inv_left.mul_mul_mul_comm _ _
  refine ⟨MonoidHom.mk' b hm,fun _ => rfl,fun s => mem_centralizer_iff.mpr ?_⟩
  intro d hd
  have h := hγ.conjugation s d hd
  change d * ((γ s)⁻¹ * MulAut.conj s.val) = (γ s)⁻¹ * MulAut.conj s.val * d
  calc
    _ = (γ s)⁻¹ * (γ s * d * (γ s)⁻¹) * MulAut.conj s.val := by group
    _ = _ := by rw [← h]; group

variable [Fact p.Prime]

theorem Orbit.adjusted (o : Orbit n B G) (h : Stable f) (k : Stable g) (l : Linked f g)
    (hd : p ∣ Nat.card f.ker) (hz : pCenter p f.range = ⊥) :
    ∃ v : MulAut G →* MulAut G, Stable v ∧
      v.range ≤ centralizer (primePart p v : Set (MulAut G)) := by
  obtain ⟨γ,hγ⟩ := h.gamma (Classical.choice o.ret) o.pos hd
  obtain ⟨b,hb,hc⟩ := hγ.twist
  obtain ⟨e,he⟩ := l.range_equiv h
  let a := e.symm.toMonoidHom.comp g.rangeRestrict
  let v := b.comp a
  have hag (x : MulAut G) : g (b (a x)) = g x := by
    have h1 : g (γ (a x)) = 1 := hγ.killed h l (o.local_p h) hz _
    have h2 : MulAut.conj (a x).val = g x := by
      rw [← he]
      exact congrArg Subtype.val (e.apply_symm_apply (g.rangeRestrict x))
    rw [hb,map_mul,map_inv,h1,inv_one,one_mul,h2,k.idem]
  have hva (x : MulAut G) : v (g x) = v x :=
    congrArg (fun y => b (e.symm y)) (show g.rangeRestrict (g x) = g.rangeRestrict x from
      Subtype.ext (k.idem x))
  have hs : Stable v := k.change v hag hva
  refine ⟨v,hs,?_⟩
  have heq : primePart p g = primePart p v := by
    have hm : (primePart p g).map (MonoidHom.id _) = primePart p v :=
      k.map_part (p := p) hs (MulEquiv.refl _)
    rwa [map_id] at hm
  have hle : primePart p v ≤ over (primePart p f) := by
    rw [← heq,← o.block_next h k l]
    exact le_sup_left
  rintro _ ⟨x,rfl⟩
  exact mem_centralizer_iff.mpr fun d hd => mem_centralizer_iff.mp (hc (a x)) d (hle hd)

end Periods
end

section
/-!
## A trivial local action and a nontrivial p-group quotient

Write `P[p]` for the set of elements killed by p, whether or not it is
a subgroup. Central shears distinguish the elements in each fiber of
the map from `P[p]` to its inner image.
-/

namespace Periods

open Subgroup CyclicDescent
open scoped commutatorElement

/-- Number of elements whose order divides p. -/
noncomputable def torsionCard (p : ℕ) (G : Type*) [Group G] : ℕ := Nat.card {x : G // x^p = 1}

namespace Extra

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
  {f : G →* G} {P : Subgroup G}

lemma character (h : Stable f) (ht : Nontrivial (f.range ⧸ pResidual p f.range))
    (W : Subgroup G) (hw : ∀ w ∈ W, w ^ p = 1) :
    ∃ s ∈ f.range, ∀ w : W, ∃ a : G →* W, a s = w ∧ ∀ x ∈ f.ker, a x = 1 := by
  let T := f.range ⧸ pResidual p f.range
  let π := QuotientGroup.mk' (pResidual p f.range)
  have hT := pQuotient_isPGroup p f.range
  have hd := hT.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hd
  let C := zpowers z
  have hC : Nat.card C = p := (Nat.card_zpowers z).trans hz
  obtain ⟨c,_,hc⟩ := CharacterGeneration.exists_character hT hC
    (show (⊥ : Subgroup T) ≠ ⊤ from bot_ne_top)
  obtain ⟨t,ht'⟩ : ∃ t : T, c t ≠ 1 := by
    by_contra! hh
    exact hc (MonoidHom.ext hh)
  have hord : orderOf (c t) = p := orderOf_eq_prime
    (by have hh : c t ^ Nat.card C = 1 := pow_card_eq_one'; rw [hC] at hh; exact hh) ht'
  have hgen : ∀ u : C, u ∈ zpowers (c t) := by
    intro u
    have he : zpowers (c t) = ⊤ := by
      rw [← card_eq_iff_eq_top,Nat.card_zpowers,hord,hC]
    rw [he]
    exact mem_top _
  obtain ⟨s,hs⟩ := QuotientGroup.mk'_surjective (pResidual p f.range) t
  have hs' : f.rangeRestrict s.val = s := by
    obtain ⟨_,y,rfl⟩ := s
    exact Subtype.ext (h.idem y)
  refine ⟨s.val,s.property,fun w => ?_⟩
  have hdiv : orderOf w ∣ orderOf (c t) := by
    rw [hord]
    exact orderOf_dvd_of_pow_eq_one (Subtype.ext (hw _ w.property))
  let e := monoidHomOfForallMemZpowers hgen hdiv
  refine ⟨e.comp (c.comp (π.comp f.rangeRestrict)),?_,?_⟩
  · change e (c (π (f.rangeRestrict s.val))) = w
    rw [hs',show π s = t from hs]
    exact monoidHomOfForallMemZpowers_apply_gen hgen hdiv
  · intro x hx
    have he : f.rangeRestrict x = 1 := Subtype.ext (MonoidHom.mem_ker.mp hx)
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,he,
      map_one,map_one,map_one]

def W (p : ℕ) (P : Subgroup G) : Subgroup G := P ⊓ StableCyclic.torsion p G

omit [Fact p.Prime] [Finite G] in
lemma W_central : W p P ≤ center G := fun _ hx => hx.2.1

omit [Fact p.Prime] [Finite G] in
lemma W_power : ∀ w ∈ W p P, w^p = 1 := fun _ hw => hw.2.2

omit [Fact p.Prime] [Finite G] in
lemma W_elem : CentralLift.Elementary p (W p P) :=
  ⟨fun x _ _ hy => mem_center_iff.mp (W_central hy) x,W_power⟩

/-- The class of shears used in the counting argument. -/
def U (p : ℕ) (P : Subgroup G) : Subgroup (MulAut G) :=
  CentralLift.axes (W p P) ⊓ StableCyclic.fixes P

lemma shears (h : Stable f) (hp : P ≤ f.ker)
    (ht : Nontrivial (f.range ⧸ pResidual p f.range)) :
    ∃ s ∈ f.range, ∀ w : W p P, ∃ b ∈ U p P, b s * s⁻¹ = w.val := by
  obtain ⟨s,hs,hc⟩ := character h ht (W p P) W_power
  refine ⟨s,hs,fun w => ?_⟩
  obtain ⟨a,ha,ha'⟩ := hc w
  obtain ⟨b,hb⟩ := Shears.realize W_central a (fun x hx => ha' x (hp hx.1))
  refine ⟨b.val,⟨b.property,?_⟩,(hb s).trans (congrArg Subtype.val ha)⟩
  intro x hx
  exact mul_inv_eq_one.mp ((hb x).trans (congrArg Subtype.val (ha' x (hp hx))))

omit [Fact p.Prime] [Finite G] in
lemma conjugate_difference {x y : G} (hx : x ∈ P) (hy : y ∈ P)
    (hx' : x^p = 1) (hy' : y^p = 1) (h : MulAut.conj x = MulAut.conj y) :
    x*y⁻¹ ∈ W p P := by
  have hc : x*y⁻¹ ∈ center G := by
    have he : MulAut.conj (x*y⁻¹) = 1 := by rw [map_mul,map_inv,h,mul_inv_cancel]
    apply mem_center_iff.mpr
    intro z
    have hz := congrArg (fun a : MulAut G => a z) he
    rw [MulAut.conj_apply,MulAut.one_apply] at hz
    exact (mul_inv_eq_iff_eq_mul.mp hz).symm
  have hxy : Commute x y⁻¹ := by
    have e := congrArg (fun a : MulAut G => a y) h
    rw [MulAut.conj_apply,MulAut.conj_apply,mul_inv_cancel_right] at e
    exact (show Commute x y from mul_inv_eq_iff_eq_mul.mp e).inv_right
  refine ⟨P.mul_mem hx (P.inv_mem hy),hc,?_⟩
  rw [hxy.mul_pow,hx',inv_pow,hy',inv_one,one_mul]

end Extra
end Periods
end

/-! ## Counting elements killed by p -/

section
namespace Periods

open Subgroup CyclicDescent
open scoped commutatorElement

namespace Extra

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
  {f : G →* G} {P : Subgroup G}

omit [Fact p.Prime] [Finite G] in
lemma product [P.Normal] {x : P} (hx : x^p = 1)
    {b : MulAut G} (hb : b ∈ U p P) :
    b * MulAut.conj x.val ∈ over P ∧ (b * MulAut.conj x.val) ^ p = 1 := by
  have hin : MulAut.conj x.val ∈ over P := by
    intro y
    rw [MulAut.conj_apply, mul_assoc x.val,mul_assoc x.val]
    exact P.mul_mem x.property (Normal.conj_mem _ (P.inv_mem x.property) _)
  have hshear : b ∈ over P := fun y => (hb.1.2 y).1
  have hcomm := Shears.central_commute W_central x.val b hb.1
  refine ⟨(over P).mul_mem hshear hin,?_⟩
  have hp : (x.val)^p = 1 := congrArg Subtype.val hx
  rw [hcomm.symm.mul_pow,(CentralLift.axes_elementary W_elem).power _ hb.1,
    ← map_pow,hp,map_one,one_mul]

/-- Choose a representative in each fiber of the inner image. Send an
element to its inner image times the shear recording its difference
from that representative. Evaluation on `s` recovers the difference. -/
theorem embed [P.Normal] (h : Stable f) (hp : P ≤ f.ker)
    (h0 : f.range ≤ centralizer (P : Set G))
    (ht : Nontrivial (f.range ⧸ pResidual p f.range)) :
    ∃ t : {x : P // x^p = 1} → {a : over P // a^p = 1}, Function.Injective t ∧
      ∀ x, ∃ b ∈ U p P, (t x).val.val = b * MulAut.conj x.val.val := by
  classical
  let X := {x : P // x^p = 1}
  let u (x : X) := MulAut.conj x.val.val
  choose r hr using fun e : Set.range u => e.property
  let v (x : X) : Set.range u := ⟨u x,x,rfl⟩
  let rep (x : X) := r (v x)
  have hrep (x : X) : u x = u (rep x) := (hr (v x)).symm
  let d (x : X) : W p P :=
    ⟨x.val.val * (rep x).val.val⁻¹,conjugate_difference x.val.property (rep x).val.property
      (congrArg Subtype.val x.property) (congrArg Subtype.val (rep x).property) (hrep x)⟩
  obtain ⟨s,hs,hshear⟩ := shears h hp ht
  choose b hb he using hshear
  let t : X → {a : over P // a^p = 1} := fun x =>
    ⟨⟨_,(product x.property (hb (d x))).1⟩,Subtype.ext (product x.property (hb (d x))).2⟩
  refine ⟨t,?_,fun x => ⟨b (d x),hb _,rfl⟩⟩
  have hfix (x : X) : u x s = s := by
    unfold u
    rw [MulAut.conj_apply,mem_centralizer_iff.mp (h0 hs) _ x.val.property,mul_inv_cancel_right]
  intro x y hxy
  have h' : b (d x) * u x = b (d y) * u y :=
    congrArg (fun a : {a : over P // a^p = 1} => a.val.val) hxy
  have hb' := congrArg (fun a : MulAut G => a s) h'
  rw [MulAut.mul_apply,MulAut.mul_apply,hfix,hfix] at hb'
  have he' : d x = d y := Subtype.ext
    ((he (d x)).symm.trans (hb' ▸ he (d y)))
  rw [he'] at h'
  have hv : v x = v y := Subtype.ext (mul_left_cancel h')
  have eq : x.val.val * (r (v x)).val.val⁻¹ = y.val.val * (r (v y)).val.val⁻¹ :=
    congrArg Subtype.val he'
  rw [hv] at eq
  exact Subtype.ext (Subtype.ext (mul_right_cancel eq))

omit [Fact p.Prime] [Finite G] in
lemma commutators {x y : G} {b c : MulAut G} (hb : b ∈ U p P) (hc : c ∈ U p P) :
    ⁅b * MulAut.conj x,c * MulAut.conj y⁆ = MulAut.conj ⁅x,y⁆ := by
  have hbc := (CentralLift.axes_elementary W_elem).comm b hb.1 c hc.1
  have hy := Shears.central_commute W_central y b hb.1
  have hx := Shears.central_commute W_central x c hc.1
  have hb' := Shears.central_commute W_central ⁅x,y⁆ b hb.1
  have hc' := Shears.central_commute W_central ⁅x,y⁆ c hc.1
  rw [commutatorElement_mul_left_eq_conj_mul,commutatorElement_eq_one_iff_commute.mpr
      (hbc.mul_right hy.symm),mul_one,commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_commute.mpr hx,one_mul,
      ← map_commutatorElement,hc'.symm.mul_inv_cancel,hb'.symm.mul_inv_cancel]

end Extra

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] {f : G →* G}

theorem Stable.extra_growth (h : Stable f)
    (h0 : f.range ≤ centralizer (primePart p f : Set G))
    (ht : Nontrivial (f.range ⧸ pResidual p f.range)) :
    torsionCard p (primePart p f) ≤ torsionCard p (over (primePart p f)) := by
  have := h.primePart_characteristic (p := p)
  obtain ⟨t,hi,_⟩ := Extra.embed h (primePart_le _ _) h0 ht
  exact Nat.card_le_card_of_injective t hi

theorem Stable.extra_decompose (h : Stable f)
    (h0 : f.range ≤ centralizer (primePart p f : Set G))
    (ht : Nontrivial (f.range ⧸ pResidual p f.range))
    (hle : torsionCard p (over (primePart p f)) ≤ torsionCard p (primePart p f))
    (a : MulAut G) (ha : a ∈ over (primePart p f)) (ha' : a^p = 1) :
    ∃ x ∈ primePart p f, x^p = 1 ∧ ∃ b ∈ Extra.U p (primePart p f),
      a = b * MulAut.conj x := by
  have := h.primePart_characteristic (p := p)
  obtain ⟨t,hi,hd⟩ := Extra.embed h (primePart_le _ _) h0 ht
  obtain ⟨x,hx⟩ := (hi.bijective_of_nat_card_le hle).2 ⟨⟨a,ha⟩,Subtype.ext ha'⟩
  obtain ⟨b,hb,he⟩ := hd x
  rw [hx] at he
  exact ⟨x.val.val,x.val.property,congrArg Subtype.val x.property,b,hb,he⟩

theorem Stable.extra_commutator (h : Stable f)
    (h0 : f.range ≤ centralizer (primePart p f : Set G))
    (ht : Nontrivial (f.range ⧸ pResidual p f.range))
    (hle : torsionCard p (over (primePart p f)) ≤ torsionCard p (primePart p f))
    (a : MulAut G) (ha : a ∈ over (primePart p f)) (ha' : a^p = 1)
    (b : MulAut G) (hb : b ∈ over (primePart p f)) (hb' : b^p = 1) :
    ∃ x ∈ primePart p f, x^p = 1 ∧ ∃ y ∈ primePart p f, y^p = 1 ∧
      ⁅a,b⁆ = MulAut.conj ⁅x,y⁆ := by
  obtain ⟨x,hx,hxp,c,hc,rfl⟩ := h.extra_decompose h0 ht hle a ha ha'
  obtain ⟨y,hy,hyp,d,hd,rfl⟩ := h.extra_decompose h0 ht hle b hb hb'
  exact ⟨x,hx,hxp,y,hy,hyp,Extra.commutators hc hd⟩

end Periods
end

section
namespace Periods.Extra

open Subgroup CyclicDescent
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- When the elements killed by p commute and account for all
automorphisms killed by p, they exhaust the group. -/
lemma exponent (hp : IsPGroup p G)
    (hc : ∀ x : G, x^p = 1 → ∀ y : G, y^p = 1 → Commute x y)
    (hi : ∀ a : MulAut G, a^p = 1 → ∃ x : G, x^p = 1 ∧ a = MulAut.conj x) :
    ∀ x : G, x^p = 1 := by
  let E : Subgroup G := {
    carrier := {x | x^p = 1}
    one_mem' := one_pow _
    mul_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [(hc x hx y hy).mul_pow,hx,hy,one_mul]
    inv_mem' := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [inv_pow,hx,inv_one] }
  have he : CentralLift.Elementary p E := ⟨hc,fun _ h => h⟩
  have hn : E.Normal := by
    constructor
    intro x hx y
    change (MulAut.conj y x)^p = 1
    rw [← map_pow,show x^p = 1 from hx,map_one]
  have hab : IsMulCommutative E :=
    isMulCommutative_iff.mpr fun x y => Subtype.ext (hc _ x.property _ y.property)
  have hv : KernelElem.Principal E := by
    intro d hd hm
    obtain ⟨a,ha⟩ := CentralLift.aut_of_crossed hd
      (fun x hx => by rw [hm x hx]; exact one_mem _) (fun x hx => hm x hx.1)
    have hae : a ∈ CentralLift.axes E :=
      ⟨fun x hx => mul_inv_eq_one.mp ((ha x).trans (hm x hx)),fun x => by rw [ha]; exact hd.mem x⟩
    obtain ⟨x,hx,rfl⟩ := hi a ((CentralLift.axes_elementary he).power _ hae)
    exact ⟨x,hx,fun g => (ha g).symm⟩
  obtain ⟨D,hd,hm⟩ := KernelElem.splits hp E hn hab hv
  have hbot : D = ⊥ := by
    by_contra hne
    have := D.nontrivial_iff_ne_bot.mpr hne
    have hdiv := (hp.to_subgroup D).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hdiv
    obtain ⟨hx1,hx2⟩ := orderOf_eq_prime_iff.mp hx
    have hin : x.val ∈ D ⊓ E := ⟨x.property,congrArg Subtype.val hx1⟩
    rw [hm,mem_bot] at hin
    exact hx2 (Subtype.ext hin)
  rw [hbot,bot_sup_eq] at hd
  intro x
  exact show x ∈ E from hd ▸ mem_top x

lemma two [Nontrivial G] (hp : IsPGroup p G) (hq : IsPGroup p (MulAut G))
    (hc : ∀ x : G, x^p = 1 → ∀ y : G, y^p = 1 → Commute x y)
    (hi : ∀ a : MulAut G, a^p = 1 → ∃ x : G, x^p = 1 ∧ a = MulAut.conj x) :
    p = 2 ∧ Nat.card G = 2 := by
  have he := exponent hp hc hi
  have hcomm (x y : G) : Commute x y := hc x (he x) y (he y)
  have ht : Subsingleton (MulAut G) := by
    by_contra hne
    have : Nontrivial (MulAut G) := not_subsingleton_iff_nontrivial.mp hne
    have hdiv := hq.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p hdiv
    obtain ⟨ha1,ha2⟩ := orderOf_eq_prime_iff.mp ha
    obtain ⟨x,_,rfl⟩ := hi a ha1
    exact ha2 (MulEquiv.ext fun y => (hcomm x y).mul_inv_cancel)
  obtain ⟨x,hx⟩ := exists_ne (1 : G)
  have hx2 : x^2 = 1 := by
    let a : MulAut G := {
      toFun := Inv.inv
      invFun := Inv.inv
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun x y => (hcomm x y).mul_inv }
    have heq : x⁻¹ = x := congrArg (fun b : MulAut G => b x) (ht.elim a 1)
    rw [sq]
    exact (congrArg (· * x) heq.symm).trans (inv_mul_cancel x)
  have hp2 : p = 2 := (orderOf_eq_prime (he x) hx).symm.trans (orderOf_eq_prime hx2 hx)
  let C := zpowers x
  have hC : Nat.card C = p := (Nat.card_zpowers _).trans (orderOf_eq_prime (he x) hx)
  have htop : C = ⊤ := by
    by_contra hne
    obtain ⟨c,hc',hc1⟩ := CharacterGeneration.exists_character hp hC hne
    have hz : C ≤ center G := fun z _ => mem_center_iff.mpr fun y => hcomm y z
    obtain ⟨a,ha⟩ := Shears.realize hz c hc'
    apply hc1
    apply MonoidHom.ext
    intro y
    have hy := ha y
    rw [ht.elim a.val 1,MulAut.one_apply,mul_inv_cancel] at hy
    exact Subtype.ext hy.symm
  exact ⟨hp2,(C.card_eq_iff_eq_top.mpr htop).symm.trans (hC.trans hp2)⟩

end Periods.Extra
end

section
namespace Periods

open Subgroup CyclicDescent

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G] {f : G →* G}

lemma Stable.extra_extend (h : Stable f)
    (h0 : f.range ≤ centralizer (primePart p f : Set G)) :
    ∃ γ : MulAut (primePart p f) →* over (primePart p f),
      Function.Injective γ ∧ ∀ a, ∀ x : primePart p f, (γ a).val x.val = (a x).val := by
  have := h.primePart_characteristic (p := p)
  have hc : primeRest p f ⊔ f.range ≤ centralizer (primePart p f : Set G) :=
    sup_le (fun _ hy => mem_centralizer_iff.mpr (fun _ hx => h.prime_commute _ _ hx hy)) h0
  have ht (s : MulAut (primePart p f)) (c : G) (h' : c ∈ primeRest p f ⊔ f.range) :
      Commute s (MulAut.conjNormal c) := by
    have he : MulAut.conjNormal c = (1 : MulAut (primePart p f)) := by
      apply MulEquiv.ext
      intro x
      apply Subtype.ext
      change c * x.val * c⁻¹ = x.val
      rw [← mem_centralizer_iff.mp (hc h') x.val x.property,mul_inv_cancel_right]
    rw [he]
    exact Commute.one_right _
  obtain ⟨g,hg,he,_⟩ := extend_complement h.primePart_split (MonoidHom.id _) ht
  let γ := g.codRestrict _ hg
  refine ⟨γ,?_,he⟩
  intro a b hab
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  exact (he a x).symm.trans ((congrArg (fun t : over (primePart p f) => t.val x.val) hab).trans
    (he b x))

theorem Stable.extra_fixed (h : Stable f)
    (h0 : f.range ≤ centralizer (primePart p f : Set G))
    (ht : Nontrivial (f.range ⧸ pResidual p f.range))
    (hle : torsionCard p (over (primePart p f)) ≤ torsionCard p (primePart p f))
    (hp : IsPGroup p (over (primePart p f))) (hn : Nontrivial (primePart p f))
    (hc : ∀ x ∈ primePart p f, x^p = 1 → ∀ y ∈ primePart p f, y^p = 1 → Commute x y) :
    p = 2 ∧ Nat.card (primePart p f) = 2 := by
  obtain ⟨γ,hγ,he⟩ := h.extra_extend h0
  apply Extra.two (primePart_isPGroup p f) (hp.of_injective γ hγ)
  · intro x hx y hy
    exact Subtype.ext (hc _ x.property (congrArg Subtype.val hx)
      _ y.property (congrArg Subtype.val hy))
  · intro a ha
    have hp' : (γ a).val^p = 1 :=
      congrArg Subtype.val (show (γ a)^p = 1 by rw [← map_pow,ha,map_one])
    obtain ⟨x,hx,hxp,b,hb,heq⟩ :=
      h.extra_decompose h0 ht hle _ (γ a).property hp'
    refine ⟨⟨x,hx⟩,Subtype.ext hxp,?_⟩
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    rw [← he,heq,MulAut.mul_apply,MulAut.conj_apply,
      hb.2 _ ((primePart p f).mul_mem ((primePart p f).mul_mem hx y.property)
        ((primePart p f).inv_mem hx))]
    rfl

end Periods
end

/-! ## Commutativity of the elements killed by p -/

section
namespace Periods

open Subgroup CyclicDescent
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G] {f : G →* G} {p n B : ℕ}

lemma torsion_congr (p : ℕ) {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) :
    torsionCard p X = torsionCard p Y := by
  refine Nat.card_congr {
    toFun := fun x => ⟨e x.val,by rw [← map_pow,x.property,map_one]⟩
    invFun := fun y => ⟨e.symm y.val,by rw [← map_pow,y.property,map_one]⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }

lemma Stable.uniform_kill (h : Stable f) : ∃ i, ∀ x ∈ f.ker, down G i x = 1 := by
  choose m hm using fun x : f.ker => (h.eventual x.val).mp x.property
  obtain ⟨i,hi⟩ := Finite.bddAbove_range m
  exact ⟨i,fun x hx => down_mono (hi ⟨⟨x,hx⟩,rfl⟩) (hm ⟨x,hx⟩)⟩

variable [Fact p.Prime]

/-- In the extra case, the number of elements killed by p is constant.
Every commutator of such elements therefore lifts to an earlier one.
After enough steps the whole initial kernel has been killed, so the
elements killed by p commute at a return to the initial group. -/
theorem Orbit.extra_cycle (o : Orbit n B G) (hf : Stable f)
    (hne : Nontrivial (primePart p f))
    (H : ∀ i, ∃ u : term G i →* term G i, Stable u ∧
      u.range ≤ centralizer (primePart p u : Set (term G i)) ∧
      Nontrivial (u.range ⧸ pResidual p u.range) ∧ IsPGroup p (over (primePart p u)) ∧
      ∀ v : MulAut (term G i) →* MulAut (term G i), Stable v →
        primePart p v = over (primePart p u)) :
    p = 2 ∧ Nat.card (primePart p f) = 2 := by
  choose u hu h0 ht hp hs using H
  have hstep (i : ℕ) : primePart p (u (i+1)) = over (primePart p (u i)) :=
    hs i (u (i+1)) (hu (i+1))
  let c (i : ℕ) := torsionCard p (primePart p (u i))
  have hcard (i : ℕ) : c (i+1) = torsionCard p (over (primePart p (u i))) :=
    torsion_congr _ (MulEquiv.subgroupCongr (hstep i))
  have hm : Monotone c := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hcard]
    exact (hu i).extra_growth (h0 i) (ht i)
  obtain ⟨r⟩ := o.ret
  have hh (i : ℕ) : c (n+i) = c i :=
    torsion_congr _ (((shift r i).subgroupMap _).trans
      (MulEquiv.subgroupCongr ((hu _).map_part (hu i) (shift r i))))
  have hle (i : ℕ) :
      torsionCard p (over (primePart p (u i))) ≤ torsionCard p (primePart p (u i)) := by
    rw [← hcard]
    exact (hm (show i+1 ≤ n+i by have := o.pos; omega)).trans_eq (hh i)
  have back (i : ℕ) : ∀ x ∈ primePart p (u i), x^p = 1 →
      ∀ y ∈ primePart p (u i), y^p = 1 →
      ∃ z ∈ (u 0).ker, ⁅x,y⁆ = down G i z := by
    induction i with
    | zero =>
      intro x hx _ y hy _
      exact ⟨⁅x,y⁆,primePart_le _ _ (by
        rw [commutatorElement_def]
        exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)),rfl⟩
    | succ i ih =>
      intro x hx hxp y hy hyp
      rw [hstep i] at hx hy
      obtain ⟨a,ha,ha',b,hb,hb',he⟩ := (hu i).extra_commutator (h0 i) (ht i) (hle i)
        x hx hxp y hy hyp
      obtain ⟨z,hz,hz'⟩ := ih a ha ha' b hb hb'
      exact ⟨z,hz,he.trans (congrArg MulAut.conj hz')⟩
  obtain ⟨i,hi⟩ := (hu 0).uniform_kill
  obtain ⟨j,hij,⟨e⟩⟩ := late_return r o.pos i
  have he := (hu j).card_part (p := p) hf e
  have hn : Nontrivial (primePart p (u j)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [he]; exact Finite.one_lt_card)
  have hc : ∀ x ∈ primePart p (u j), x^p = 1 →
      ∀ y ∈ primePart p (u j), y^p = 1 → Commute x y := by
    intro x hx hx' y hy hy'
    obtain ⟨z,hz,hz'⟩ := back j x hx hx' y hy hy'
    exact commutatorElement_eq_one_iff_commute.mp (hz'.trans (down_mono hij (hi _ hz)))
  obtain ⟨h1,h2⟩ := (hu j).extra_fixed (h0 j) (ht j) (hle j) (hp j) hn hc
  exact ⟨h1,he.symm.trans h2⟩

end Periods
end

section
namespace Periods
open Subgroup CyclicDescent

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    {f : G →* G} {k : H →* H} {g : MulAut G →* MulAut G}
    {n B p : ℕ} [Fact p.Prime]

/-- The complement may change when we identify two copies of a vertex.
Transport its retraction rather than the chosen subgroup alone. -/
lemma Stable.carry (h : Stable f) (k' : Stable k) (e : G ≃* H)
    (h0 : f.range ≤ centralizer (primePart p f : Set G)) :
    ∃ v : H →* H, Stable v ∧ v.range ≤ centralizer (primePart p v : Set H) := by
  let v := e.toMonoidHom.comp (f.comp e.symm.toMonoidHom)
  have hv (x : H) : v x = e (f (e.symm x)) := rfl
  have hi (x : H) : v (v x) = v x := by
    rw [hv,hv,e.symm_apply_apply,h.idem]
  have hk (x : H) : v x = 1 ↔ k x = 1 := by
    rw [hv,map_eq_one_iff _ e.injective]
    exact k'.transport h e.symm
  have hs : Stable v := k'.change v (fun x => by
    apply mul_inv_eq_one.mp
    rw [← map_inv, ← map_mul, ← hk,map_mul,map_inv,hi,mul_inv_cancel]) (fun x => by
    apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul,hk,map_mul,map_inv,k'.idem,mul_inv_cancel])
  refine ⟨v,hs,?_⟩
  rw [← h.map_part hs e]
  rintro _ ⟨x,rfl⟩
  exact centralizes_map h0 e.toMonoidHom (mem_map_of_mem _ (show f (e.symm x) ∈ f.range from ⟨_,rfl⟩))

omit [Fact p.Prime] [Finite G] [Finite H] in
lemma pCenter_transport (e : G ≃* H) (hz : pCenter p G = ⊥) : pCenter p H = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have hx' := pCenter_map e.symm hx
  rw [hz,mem_bot] at hx'
  exact mem_bot.mpr (e.symm.injective (hx'.trans (map_one _).symm))

omit [Fact p.Prime] [Finite G] in
lemma nontrivial_of_not_full (hn : ¬ Full p G) : Nontrivial (G ⧸ pResidual p G) := by
  apply QuotientGroup.nontrivial_iff.mpr
  intro he
  apply hn
  intro x
  exact ⟨1,one_mem _,by rw [he]; trivial⟩

lemma Orbit.centralizing_choice (o : Orbit n B G) (h : Stable f)
    (hd : p ∣ Nat.card f.ker) (hz : pCenter p f.range = ⊥) (i : ℕ) :
    ∃ v : term G i →* term G i, Stable v ∧
      v.range ≤ centralizer (primePart p v : Set (term G i)) := by
  have aux (j : ℕ) (hj : 0 < j) :
      ∃ v : term G j →* term G j, Stable v ∧
        v.range ≤ centralizer (primePart p v : Set (term G j)) := by
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨u,hu⟩ := (o.stage j).stable
      obtain ⟨g,hg,l⟩ := (o.stage j).link hu
      obtain ⟨t⟩ := o.ranges h j hu
      exact (o.stage j).adjusted hu hg l (o.common_support h hd j hu) (pCenter_transport t hz)
  obtain ⟨v,hv,hc⟩ := aux (n+i) (Nat.add_pos_left o.pos i)
  obtain ⟨u,hu⟩ := (o.stage i).stable
  exact hv.carry hu (shift (Classical.choice o.ret) i) hc

/-- If the central p-part of the complement fails to cover its largest
p-group quotient, the entire p-part of the eventual kernel has order two. -/
theorem Orbit.exceptional (o : Orbit n B G) (h : Stable f)
    (hd : p ∣ Nat.card f.ker) (hn : ¬ Full p f.range) :
    p = 2 ∧ Nat.card (primePart p f) = 2 := by
  have hz := (o.dichotomy h hd).resolve_left hn
  apply o.extra_cycle h (part_nontrivial h hd)
  intro i
  obtain ⟨v,hv,hc⟩ := o.centralizing_choice h hd hz i
  obtain ⟨e⟩ := o.ranges h i hv
  have ht := nontrivial_of_not_full (p := p) (G := v.range)
    (fun h' => hn (full_of_iso e.symm h'))
  exact ⟨v,hv,hc,ht,(o.stage i).local_p hv,
    fun _ k => (o.stage i).same_next_part hv k (pCenter_transport e hz)⟩

end Periods
end

/-! ## Automorphisms of a direct factor -/

section
namespace Periods
open Subgroup CyclicDescent
variable {X : Type*} [Group X] {R H P : Subgroup X}

/-- Multiplication identifies complementary normal subgroups with their direct product. -/
noncomputable def blockProduct [R.Normal] [H.Normal] (h : R.IsComplement' H) :
    R × H ≃* X := by
  let f : R × H →* X := {
    toFun t := t.1.val * t.2.val
    map_one' := one_mul _
    map_mul' t u := by
      have hc := commutator_le_inf H R (commutator_mem_commutator t.2.property u.1.property)
      have he : t.2.val * u.1.val = u.1.val * t.2.val :=
        commutatorElement_eq_one_iff_mul_comm.mp (disjoint_def.mp h.disjoint hc.2 hc.1)
      change t.1.val * u.1.val * (t.2.val * u.2.val) =
        t.1.val * t.2.val * (u.1.val * u.2.val)
      rw [mul_assoc,mul_assoc t.1.val,← mul_assoc u.1.val,← he,mul_assoc] }
  exact MulEquiv.ofBijective f h

theorem block_product [R.Normal] [H.Normal] (h : R.IsComplement' H) :
    Nonempty (X ≃* R × H) := ⟨(blockProduct h).symm⟩

lemma blockExtend [R.Normal] [H.Normal] (h : R.IsComplement' H) (b : MulAut R) :
    ∃ a : MulAut X, (∀ x : R, a x = (b x).val) ∧ ∀ y ∈ H, a y = y := by
  let e := blockProduct h
  let j := b.prodCongr (MulEquiv.refl H)
  let a := MulAut.congr e j
  have he (x : R) (y : H) : a (x.val * y.val) = (b x).val * y.val := by
    change e (j (e.symm (e (x,y)))) = e (j (x,y))
    rw [e.symm_apply_apply]
  refine ⟨a, fun x => ?_, fun y hy => ?_⟩
  · simpa using he x 1
  · simpa using he 1 ⟨y,hy⟩

lemma block_preserve (hPR : P ≤ R) (a : over P) (x : R) : a.val x.val ∈ R := by
  simpa only [inv_mul_cancel_right] using R.mul_mem (hPR (a.property x.val)) x.property

def blockRestrict (hPR : P ≤ R) : over P →* MulAut R where
  toFun a := {
    toFun x := ⟨_,block_preserve hPR a x⟩
    invFun x := ⟨_,block_preserve hPR a⁻¹ x⟩
    left_inv _ := Subtype.ext (MulAut.inv_apply_self _ _ _)
    right_inv _ := Subtype.ext (MulAut.apply_inv_self _ _ _)
    map_mul' _ _ := Subtype.ext (map_mul a.val _ _) }
  map_one' := rfl
  map_mul' _ _ := rfl

lemma blockRestrict_injective [H.Characteristic] (hPR : P ≤ R) (h : R.IsComplement' H) :
    Function.Injective (blockRestrict hPR) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  obtain ⟨⟨r,y⟩,rfl⟩ := h.2 x
  have hr : a.val r.val = r.val := congrArg (fun b : MulAut R => (b r).val) ha
  have hy : a.val y.val = y.val := by
    apply mul_inv_eq_one.mp
    apply disjoint_def.mp h.disjoint (hPR (a.property y.val))
    exact H.mul_mem (characteristic_iff_le_comap.mp inferInstance a.val y.property)
      (H.inv_mem y.property)
  change a.val (r.val * y.val) = r.val * y.val
  rw [map_mul,hr,hy]

lemma over_of_block (h : R.IsComplement' H) {a : MulAut X} (hf : ∀ y ∈ H, a y = y)
    (hr : ∀ x ∈ R, a x * x⁻¹ ∈ P) : a ∈ over P := by
  intro x
  obtain ⟨⟨r,y⟩,rfl⟩ := h.2 x
  change a (r.val*y.val) * (r.val*y.val)⁻¹ ∈ P
  rw [map_mul,hf _ y.property,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact hr _ r.property

theorem block_over [R.Normal] [H.Characteristic] (hPR : P ≤ R) (h : R.IsComplement' H) :
    Nonempty (over P ≃* over (P.subgroupOf R)) := by
  let t := (blockRestrict hPR).codRestrict (over (P.subgroupOf R))
    (fun a x => mem_subgroupOf.mpr (a.property x.val))
  refine ⟨MulEquiv.ofBijective t ⟨?_,?_⟩⟩
  · exact fun _ _ h' => blockRestrict_injective hPR h (congrArg Subtype.val h')
  · intro b
    obtain ⟨a,ha,hf⟩ := blockExtend h b.val
    have hm : a ∈ over P := over_of_block h hf (by
      intro x hx
      rw [show a x = _ from ha ⟨x,hx⟩]
      exact mem_subgroupOf.mp (b.property ⟨x,hx⟩))
    exact ⟨⟨a,hm⟩,Subtype.ext (MulEquiv.ext fun x => Subtype.ext (ha x))⟩

theorem block_full [R.Normal] [H.Characteristic] (hPR : P ≤ R) (h : R.IsComplement' H)
    (ha : ∀ a : MulAut X, (∀ y ∈ H, a y = y) → ∀ x ∈ R, a x * x⁻¹ ∈ P) :
    Nonempty (over P ≃* MulAut R) := by
  refine ⟨MulEquiv.ofBijective (blockRestrict hPR) ⟨blockRestrict_injective hPR h,?_⟩⟩
  intro b
  obtain ⟨a,hb,hf⟩ := blockExtend h b
  exact ⟨⟨a,over_of_block h hf (ha a hf)⟩,MulEquiv.ext fun x => Subtype.ext (hb x)⟩

end Periods
end

/-! ## Splitting the p-part from the p-residual -/

section
namespace Periods
open Subgroup CyclicDescent
variable {G : Type} [Group G] [Finite G] {f : G →* G} {p : ℕ} [Fact p.Prime]

/-- The complementary prime factors commute with the whole block. This forces the
displacement of an automorphism on the block to have trivial component on those factors. -/
lemma Stable.block_displacement (h : Stable f) (a : MulAut G) {x : G} (hx : x ∈ block p f) :
    a x * x⁻¹ ∈ primePart p f := by
  have := h.primePart_characteristic (p := p)
  obtain ⟨s,hs⟩ := h.action a
  have hcomm : s.val * f x = f x * s.val :=
    congrArg Subtype.val (mem_center_iff.mp (h.block_center hx) s)
  have hm : a x * x⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,hs,hcomm,mul_inv_cancel_right,mul_inv_cancel]
  rw [← prime_sup p f] at hm
  obtain ⟨u,hu,v,hv,he⟩ := mem_sup_of_normal_left.mp hm
  have hy : u*x ∈ block p f := (block p f).mul_mem
    ((show primePart p f ≤ block p f from le_sup_left) hu) hx
  have hc : Commute v x := mem_centralizer_iff.mp (h.centralizes_rest h.block_p hx) v hv
  have hc' : Commute (u*x) v := mem_centralizer_iff.mp
    (h.centralizes_rest h.block_p hy) v hv |>.symm
  have ha : a x = u*x*v := by
    rw [mul_assoc,← hc.eq,← mul_assoc,he,inv_mul_cancel_right]
  obtain ⟨i,hi⟩ := h.block_p (p := p) ⟨x,hx⟩
  obtain ⟨j,hj⟩ := h.block_p (p := p) ⟨u*x,hy⟩
  have hi' : a x ^ (p^(j+i)) = 1 := by
    rw [← map_pow,Nat.add_comm,pow_add,pow_mul,show x ^ (p^i) = 1 from congrArg Subtype.val hi,
      one_pow,map_one]
  have hj' : (u*x) ^ (p^(j+i)) = 1 := by
    rw [pow_add,pow_mul,show (u*x) ^ (p^j) = 1 from congrArg Subtype.val hj,one_pow]
  rw [ha,hc'.mul_pow,hj',one_mul] at hi'
  rw [← he]
  exact mul_mem hu (h.mem_primePart (primeRest_le p f hv) ⟨_,hi'⟩)

lemma Stable.block_normal (h : Stable f) : (block p f).Normal := by
  constructor
  intro x hx y
  have ht : MulAut.conj y x * x⁻¹ ∈ block p f :=
    (show primePart p f ≤ block p f from le_sup_left) (h.block_displacement _ hx)
  simpa only [inv_mul_cancel_right,MulAut.conj_apply] using (block p f).mul_mem ht hx

omit [Finite G] in
lemma rest_le_residual (p : ℕ) [Fact p.Prime] (f : G →* G) :
    primeRest p f ≤ pResidual p G := by
  let π := QuotientGroup.mk' (pResidual p G)
  refine iSup_le fun q => iSup_le fun hq => ?_
  have : Fact q.val.Prime := ⟨support_prime q⟩
  have hd := IsPGroup.disjoint_of_ne q.val p hq ((primePart q.val f).map π) ⊤
    ((primePart_isPGroup q.val f).map π) ((pQuotient_isPGroup p G).to_subgroup _)
  exact fun x hx => (QuotientGroup.eq_one_iff _).mp
    (disjoint_def.mp hd (mem_map_of_mem π hx) (mem_top _))

lemma Stable.block_disjoint (h : Stable f) :
    Disjoint (block p f) (primeRest p f ⊔ (pResidual p f.range).map f.range.subtype) := by
  have := h.rest_characteristic p
  apply disjoint_def.mpr
  intro x hx hy
  obtain ⟨r,hr,y,⟨z,hz,rfl⟩,rfl⟩ := mem_sup_of_normal_left.mp hy
  have hr1 : f.rangeRestrict r = 1 := Subtype.ext (primeRest_le p f hr)
  have hz' : f.rangeRestrict z.val = z := by
    obtain ⟨_,⟨t,rfl⟩⟩ := z
    exact Subtype.ext (h.idem t)
  have hm : z ∈ pCenter p f.range := by
    have hm : f.rangeRestrict (r * z.val) ∈ pCenter p f.range := by
      obtain ⟨k,hk⟩ := h.block_p (p := p) ⟨_,hx⟩
      refine ⟨h.block_center hx,k,?_⟩
      rw [← map_pow, show (r*z.val) ^ (p^k) = 1 from congrArg Subtype.val hk,map_one]
    rwa [map_mul,hr1,one_mul,hz'] at hm
  have hi := h.central_quotient_injective (pCenter p f.range) (pCenter_p p _) (pCenter_le p _)
  have he : (⟨z,hm⟩ : pCenter p f.range) = 1 :=
    hi ((show (z : f.range ⧸ pResidual p f.range) = 1 from
      (QuotientGroup.eq_one_iff _).mpr hz).trans (map_one _).symm)
  have hz1 : z = 1 := congrArg Subtype.val he
  rw [hz1,map_one,mul_one] at hx ⊢
  exact disjoint_def.mp h.prime_disjoint (h.block_meet hx (primeRest_le p f hr)) hr

end Periods
end

section
namespace Periods
open Subgroup CyclicDescent
variable {G : Type} [Group G] [Finite G] {f : G →* G} {p : ℕ} [Fact p.Prime]

lemma Stable.residual_centralizes (h : Stable f) :
    (primeRest p f ⊔ (pResidual p f.range).map f.range.subtype) ≤
      centralizer (block p f : Set G) := by
  refine sup_le (le_centralizer_iff.mp (h.centralizes_rest h.block_p)) ?_
  have := h.primePart_characteristic (p := p)
  obtain ⟨n,hn⟩ := h.bound
  obtain ⟨b,hb⟩ := action_factor (primePart_isPGroup p f) ((primePart_le p f).trans hn) f.range
  rintro _ ⟨z,hz,rfl⟩
  have h1 : MulAut.conjNormal (H := primePart p f) z.val = 1 := by
    rw [← hb,(QuotientGroup.eq_one_iff _).mpr hz,map_one]
  apply mem_centralizer_iff.mpr
  intro x hx
  obtain ⟨r,hr,y,⟨u,hu,rfl⟩,rfl⟩ := mem_sup_of_normal_left.mp hx
  have hr' : z.val * r * z.val⁻¹ = r :=
    congrArg (fun e : MulAut (primePart p f) => (e ⟨r,hr⟩).val) h1
  have hc : Commute r z.val := (mul_inv_eq_iff_eq_mul.mp hr').symm
  have hc' : Commute u.val z.val := congrArg Subtype.val (mem_center_iff.mp hu.1 z).symm
  exact hc.mul_left hc'

omit [Fact p.Prime] in
lemma Stable.block_sup (h : Stable f) (hfull : Full p f.range) :
    block p f ⊔ (primeRest p f ⊔ (pResidual p f.range).map f.range.subtype) = ⊤ := by
  let D := primeRest p f ⊔ (pResidual p f.range).map f.range.subtype
  have hker : f.ker ≤ block p f ⊔ D := by
    rw [← prime_sup p f]
    exact sup_le_sup le_sup_left le_sup_left
  have hrange : f.range ≤ block p f ⊔ D := by
    intro x hx
    let y : f.range := ⟨x,hx⟩
    obtain ⟨z,hz,hyz⟩ := hfull y
    have hy : (y*z⁻¹).val ∈ D := (show (pResidual p f.range).map f.range.subtype ≤ D
      from le_sup_right) (mem_map_of_mem _ hyz)
    have hz' : z.val ∈ block p f :=
      (show (pCenter p f.range).map f.range.subtype ≤ block p f from le_sup_right)
        (mem_map_of_mem _ hz)
    have hmem := (block p f ⊔ D : Subgroup G).mul_mem
      ((show D ≤ block p f ⊔ D from le_sup_right) hy)
      ((show block p f ≤ block p f ⊔ D from le_sup_left) hz')
    rw [coe_mul,coe_inv,inv_mul_cancel_right] at hmem
    exact hmem
  exact top_unique (h.split.sup_eq_top ▸ sup_le hker hrange)

lemma Stable.block_decomposition (h : Stable f) (hfull : Full p f.range) :
    (block p f).IsComplement' (primeRest p f ⊔ (pResidual p f.range).map f.range.subtype) := by
  have := h.block_normal (p := p)
  apply isComplement'_of_disjoint_and_mul_eq_univ h.block_disjoint
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp
    (show x ∈ block p f ⊔ (primeRest p f ⊔ (pResidual p f.range).map f.range.subtype)
      by rw [h.block_sup hfull]; exact mem_top _)
  exact ⟨a,ha,b,hb,rfl⟩

lemma Stable.residual_formula (h : Stable f) (hfull : Full p f.range) :
    pResidual p G = primeRest p f ⊔ (pResidual p f.range).map f.range.subtype := by
  let D := primeRest p f ⊔ (pResidual p f.range).map f.range.subtype
  have hD : block p f ≤ normalizer (D : Set G) :=
    (le_centralizer_iff.mp h.residual_centralizes).trans (centralizer_le_normalizer _)
  have : D.Normal := normalizer_eq_top_iff.mp
    (top_unique ((h.block_sup hfull).ge.trans (sup_le hD le_normalizer)))
  have hp : IsPGroup p (G ⧸ D) :=
    h.block_p.of_equiv (h.block_decomposition hfull).QuotientMulEquiv.symm
  apply le_antisymm _ (sup_le (rest_le_residual p f) (pResidual_map_le f.range.subtype))
  exact (pResidual_le (QuotientGroup.mk' D) (hp.to_subgroup _)).trans
    (QuotientGroup.ker_mk' _).le

theorem Stable.block_split (h : Stable f) (hfull : Full p f.range) :
    (block p f).IsComplement' (pResidual p G) := by
  rw [h.residual_formula hfull]
  exact h.block_decomposition hfull

theorem Stable.residual_eq (h : Stable f) (hfull : Full p f.range) (h2 : primePart p f = f.ker) :
    pResidual p G = (pResidual p f.range).map f.range.subtype := by
  have hbot : primeRest p f = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact mem_bot.mpr (disjoint_def.mp h.prime_disjoint
      (h2.ge (primeRest_le p f hx)) hx)
  rw [h.residual_formula hfull,hbot,bot_sup_eq]

theorem Stable.block_full (h : Stable f) (hfull : Full p f.range) :
    Nonempty (over (primePart p f) ≃* MulAut (block p f)) := by
  have := h.block_normal (p := p)
  exact Periods.block_full le_sup_left (h.block_split hfull)
    (fun a _ _ hx => h.block_displacement a hx)

end Periods
end

/-! ## A full automorphism cycle on a local factor -/

section
namespace Periods
open Subgroup CyclicDescent

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    {n B p : ℕ} [Fact p.Prime] {f : G →* G} {g : MulAut G →* MulAut G}

lemma pQuotient_transport (p : ℕ) [Fact p.Prime] (e : G ≃* H) :
    Nonempty ((G ⧸ pResidual p G) ≃* (H ⧸ pResidual p H)) := by
  refine ⟨QuotientGroup.congr _ _ e (le_antisymm (pResidual_map_le e.toMonoidHom) ?_)⟩
  intro x hx
  have he : e.symm x ∈ pResidual p G :=
    pResidual_map_le e.symm.toMonoidHom (mem_map_of_mem _ hx)
  exact ⟨e.symm x,he,e.apply_symm_apply x⟩

lemma block_nontrivial (h : Stable f) (hd : p ∣ Nat.card f.ker) :
    Nontrivial (block p f) := by
  have hn := part_nontrivial h hd
  exact (inclusion_injective (show primePart p f ≤ block p f from le_sup_left)).nontrivial

lemma Orbit.full_terms (o : Orbit n B G) (h : Stable f) (hf : Full p f.range) (i : ℕ) :
    ∃ u : term G i →* term G i, Stable u ∧ Nonempty (term (block p f) i ≃* block p u) := by
  induction i with
  | zero => exact ⟨f,h,⟨MulEquiv.refl _⟩⟩
  | succ i ih =>
    obtain ⟨u,hu,⟨e⟩⟩ := ih
    obtain ⟨v,hv,l⟩ := (o.stage i).link hu
    obtain ⟨a⟩ := o.ranges h i hu
    obtain ⟨t⟩ := hu.block_full (full_of_iso a hf)
    have he := (o.stage i).block_next (p := p) hu hv l
    exact ⟨v,hv,⟨((MulAut.congr e).trans t.symm).trans (MulEquiv.subgroupCongr he.symm)⟩⟩

theorem Orbit.full_cycle (o : Orbit n B G) (h : Stable f)
    (hd : p ∣ Nat.card f.ker) (hf : Full p f.range) (k : Stable g) (l : Linked f g) :
    p = 2 ∧ Nonempty (block p g ≃* block p f) := by
  have := block_nontrivial h hd
  have hpow (i : ℕ) (_ : i < n) : IsPGroup p (term (block p f) i) := by
    obtain ⟨u,hu,⟨e⟩⟩ := o.full_terms h hf i
    exact hu.block_p.of_equiv e.symm
  obtain ⟨u,hu,⟨e⟩⟩ := o.full_terms h hf n
  obtain ⟨s⟩ := o.ranges h n hu
  obtain ⟨v⟩ := pQuotient_transport p (Classical.choice o.ret)
  let b := (hu.block_split (full_of_iso s hf)).QuotientMulEquiv
  let r := ((e.trans b.symm).trans v).trans (h.block_split hf).QuotientMulEquiv
  obtain ⟨hp,⟨d⟩⟩ := prime_period r o.pos hpow
  obtain ⟨t⟩ := h.block_full hf
  exact ⟨hp,⟨((MulEquiv.subgroupCongr (o.block_next h k l)).trans t).trans d⟩⟩

end Periods
end

/-! ## Reassembly of the finite group -/

section
namespace Periods

open Subgroup

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
  {f : G →* G} {g : MulAut G →* MulAut G} {p : ℕ}

lemma residual_equiv [Fact p.Prime] (e : G ≃* H) :
    Nonempty (pResidual p G ≃* pResidual p H) := by
  have he : (pResidual p G).map e.toMonoidHom = pResidual p H := by
    apply le_antisymm (pResidual_map_le _)
    intro y hy
    exact ⟨e.symm y,pResidual_map_le e.symm.toMonoidHom ⟨_,hy,rfl⟩,e.apply_symm_apply y⟩
  exact ⟨(e.subgroupMap _).trans (MulEquiv.subgroupCongr he)⟩

omit [Finite G] in
lemma central_of_two {P : Subgroup G} [P.Normal] (hc : Nat.card P = 2) :
    P ≤ center G := by
  obtain ⟨_,_,hu⟩ := (Nat.card_eq_two_iff' (1 : P)).mp hc
  intro x hx
  by_cases he : x = 1
  · rw [he]; exact one_mem _
  apply mem_center_iff.mpr
  intro y
  apply mul_inv_eq_iff_eq_mul.mp
  have hne : y * x * y⁻¹ ≠ 1 := by
    intro h
    exact he ((MulAut.conj y).injective (h.trans (map_one (MulAut.conj y)).symm))
  exact congrArg Subtype.val
    ((hu ⟨_,Normal.conj_mem _ hx y⟩ (fun h => hne (congrArg Subtype.val h))).trans
      (hu ⟨x,hx⟩ (fun h => he (congrArg Subtype.val h))).symm)

lemma Stable.extra_product (h : Stable f) (hc : Nat.card f.ker = 2) :
    Nonempty (G ≃* f.ker × f.range) := by
  have := (central_retract (central_of_two hc) h.split).1
  exact block_product h.split

/-- In the extra case the two stable kernels have order two, and the
complements are isomorphic under the inner map. -/
theorem Linked.extra_fixed (l : Linked f g) (h : Stable f) (k : Stable g)
    (h2 : primePart 2 f = f.ker) (h2' : primePart 2 g = g.ker)
    (hc : Nat.card (primePart 2 f) = 2) (hc' : Nat.card (primePart 2 g) = 2) :
    Nonempty (MulAut G ≃* G) := by
  rw [h2] at hc
  rw [h2'] at hc'
  obtain ⟨e,_⟩ := l.range_equiv h
  obtain ⟨a⟩ := h.extra_product hc
  obtain ⟨b⟩ := k.extra_product hc'
  let t := (mulEquivOfPrimeCardEq hc' hc).prodCongr e.symm
  exact ⟨(b.trans t).trans a.symm⟩

end Periods
end

section
namespace Periods

open Subgroup

variable {G : Type} [Group G] [Finite G] {f : G →* G} {p : ℕ} [Fact p.Prime]

/-- When all of the stable kernel belongs to the block, the stable
retraction identifies the two residuals. -/
lemma Stable.residual_of_split (h : Stable f) (h2 : primePart p f = f.ker)
    (hs : (block p f).IsComplement' (pResidual p G)) :
    Nonempty (pResidual p G ≃* pResidual p f.range) := by
  let r := (f.rangeRestrict.comp (pResidual p G).subtype).codRestrict (pResidual p f.range)
    (fun x => pResidual_map_le f.rangeRestrict ⟨x.val,x.property,rfl⟩)
  have hi : Function.Injective r := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have hx' : x.val ∈ f.ker := congrArg (fun t : pResidual p f.range => t.val.val) hx
    have hle : f.ker ≤ block p f := h2.ge.trans le_sup_left
    exact Subtype.ext (disjoint_def.mp hs.disjoint (hle hx') x.property)
  have ht : Function.Surjective r := by
    intro y
    have hy : y.val.val ∈ pResidual p G :=
      pResidual_map_le f.range.subtype ⟨_,y.property,rfl⟩
    refine ⟨⟨_,hy⟩,Subtype.ext (Subtype.ext ?_)⟩
    change f y.val.val = y.val.val
    obtain ⟨⟨_,z,rfl⟩,_⟩ := y
    exact h.idem z
  exact ⟨MulEquiv.ofBijective r ⟨hi,ht⟩⟩

lemma Stable.assembled_product (h : Stable f) (h2 : primePart p f = f.ker)
    (hs : (block p f).IsComplement' (pResidual p G)) (hn : (block p f).Normal) :
    Nonempty (G ≃* block p f × pResidual p f.range) := by
  obtain ⟨t⟩ := h.residual_of_split h2 hs
  obtain ⟨e⟩ := block_product hs
  exact ⟨e.trans ((MulEquiv.refl _).prodCongr t)⟩

end Periods
end

section
namespace Periods

open Subgroup

variable {G : Type} [Group G] [Finite G] {f : G →* G}

/-- Once each nontrivial local factor is a 2-group, the 2-part accounts
for the whole stable kernel. -/
lemma Stable.all_two (_h : Stable f)
    (hm : ∀ p : ℕ, ∀ [Fact p.Prime], Nontrivial (primePart p f) → p = 2) :
    primePart 2 f = f.ker := by
  have hr : primeRest 2 f = ⊥ := by
    apply eq_bot_iff.mpr
    refine iSup_le fun q => iSup_le fun hq => ?_
    have : Fact q.val.Prime := ⟨support_prime q⟩
    have he : primePart q.val f = ⊥ := by
      by_contra hne
      exact hq (hm _ ((primePart q.val f).nontrivial_iff_ne_bot.mpr hne))
    exact he.le
  have he := prime_sup 2 f
  rw [hr,sup_bot_eq] at he
  exact he

end Periods
end

section
namespace Periods

open Subgroup

variable {G : Type} [Group G] [Finite G] {f : G →* G} {g : MulAut G →* MulAut G}

/-- Once the entire stable kernel belongs to the 2-block, the remaining
direct factor is determined by the stable complement. A fixed block then
gives an isomorphism of the two ambient groups. -/
theorem Linked.full_fixed (l : Linked f g) (h : Stable f) (k : Stable g)
    (h2 : primePart 2 f = f.ker) (h2' : primePart 2 g = g.ker)
    (hf : Full 2 f.range) (he : Nonempty (block 2 g ≃* block 2 f)) :
    Nonempty (MulAut G ≃* G) := by
  obtain ⟨e,_⟩ := l.range_equiv h
  obtain ⟨r⟩ := residual_equiv (p := 2) e
  obtain ⟨a⟩ := h.assembled_product h2 (h.block_split hf) h.block_normal
  obtain ⟨b⟩ := k.assembled_product h2' (k.block_split (full_of_iso e hf)) k.block_normal
  exact ⟨(b.trans ((Classical.choice he).prodCongr r.symm)).trans a.symm⟩

end Periods
end

/-! ## The finite-period theorem -/

section
namespace Periods
open Subgroup

variable {G : Type} [Group G] [Finite G] {f : G →* G} {n B : ℕ}

/-- Both possibilities for the p-part of the stable kernel force p = 2. -/
theorem Orbit.only_two (o : Orbit n B G) (h : Stable f) : primePart 2 f = f.ker := by
  apply h.all_two
  intro p _ hP
  have hd := part_dvd hP
  by_cases hf : Full p f.range
  · obtain ⟨g,k,l⟩ := o.link h
    exact (o.full_cycle h hd hf k l).1
  · exact (o.exceptional h hd hf).1

/-- Reassemble the original group and its full automorphism group from
the stable kernel and complement. -/
theorem Orbit.fixed (o : Orbit n B G) : Nonempty (MulAut G ≃* G) := by
  obtain ⟨f,h⟩ := o.stable
  obtain ⟨g,k,l⟩ := o.link h
  have h₂ := o.only_two h
  have k₂ := o.next.only_two k
  by_cases hz : primePart 2 f = ⊥
  · have hc : center G = ⊥ := eq_bot_iff.mpr (h.kills_center.trans (h₂.symm.trans hz).le)
    exact fixed_of_centerless_term (Classical.choice o.ret) o.pos (i := 0) hc
  have hd := part_dvd ((primePart 2 f).nontrivial_iff_ne_bot.mpr hz)
  by_cases hf : Full 2 f.range
  · exact l.full_fixed h k h₂ k₂ hf (o.full_cycle h hd hf k l).2
  · obtain ⟨e,_⟩ := l.range_equiv h
    have hd' : 2 ∣ Nat.card g.ker := o.common_support h hd 1 k
    have hf' : ¬ Full 2 g.range := fun hu => hf (full_of_iso e.symm hu)
    exact l.extra_fixed h k h₂ k₂ (o.exceptional h hd hf).2 (o.next.exceptional k hd' hf').2

end Periods

/-- **Finite periods are trivial.** If the nth full automorphism group
of a finite group G is isomorphic to G for some positive n, already
the first full automorphism group of G is isomorphic to G. -/
theorem no_nontrivial_finite_periods
    (G : Type) [Group G] [Finite G] (n : ℕ) (hn : 0 < n)
    (hr : Nonempty ((Tower.Iteration.tower G n).obj ≃* G)) :
    Nonempty (MulAut G ≃* G) := by
  obtain ⟨r⟩ := hr
  obtain ⟨_,o⟩ := Periods.Orbit.of_return r hn
  exact o.fixed

/-- The same conclusion for a cycle presented as an arbitrary family of
groups, in any universe. No choices of identifications at the intermediate
vertices are prescribed. Only the starting group needs a finiteness hypothesis. -/
theorem finite_automorphism_cycle {P : ℕ → Type*} [∀ i, Group (P i)] [Finite (P 0)]
    (n : ℕ) (hn : 0 < n) (step : ∀ i < n, Nonempty (MulAut (P i) ≃* P (i+1)))
    (hr : Nonempty (P n ≃* P 0)) : Nonempty (MulAut (P 0) ≃* P 0) := by
  obtain ⟨X,⟨e⟩⟩ : ∃ X : Type, Nonempty (X ≃ P 0) :=
    ⟨_,⟨(Finite.equivFin (P 0)).symm⟩⟩
  have : Finite X := Finite.of_injective _ e.injective
  let _ : Group X := e.group
  let t : X ≃* P 0 := e.mulEquiv
  have he (i : ℕ) (hi : i ≤ n) : Nonempty ((Tower.Iteration.tower X i).obj ≃* P i) := by
    induction i with
    | zero => exact ⟨t⟩
    | succ i ih =>
      obtain ⟨d⟩ := ih (by omega)
      obtain ⟨s⟩ := step i hi
      exact ⟨(MulAut.congr d).trans s⟩
  obtain ⟨r⟩ := hr
  obtain ⟨u⟩ := he n le_rfl
  obtain ⟨a⟩ := no_nontrivial_finite_periods X n hn ⟨(u.trans r).trans t.symm⟩
  exact ⟨((MulAut.congr t.symm).trans a).trans t⟩
end

#print axioms no_nontrivial_finite_periods
#print axioms finite_automorphism_cycle
