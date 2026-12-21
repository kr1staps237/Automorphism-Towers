import Tower.Split
import Tower.Variable
import Tower.Limit

/-!
# From a uniform computation of F₄ to a divergent tower

The hypotheses left by the structural argument are collected in FixedFactor,
Start and Recurrence. This file goes from isomorphisms for the *variable*
factor to the actual tower of full automorphism groups at every stage.
-/
namespace Tower.Iteration
open Tower.Split Tower.Cohom Subgroup

noncomputable section
def extra : ℕ → ℕ
  | 0 => 1
  | i+1 => i+1

def copies : ℕ → ℕ
  | 0 => 4
  | i+1 => 4 + extra i

def dim : ℕ → ℕ
  | 0 => 4
  | i+1 => copies i

def rank (m : ℕ) : ℕ := if m ≤ 1 then 5 else if m = 2 then 6 else m + 3

theorem copies_rank (i : ℕ) : copies i + 1 = rank (i+1) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | i+2 => simp [copies, extra, rank]; omega

theorem dim_large (i : ℕ) : i ≤ dim i := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | i+3 => simp [dim, copies, extra]; omega

local instance finiteSDP {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    {φ : B →* MulAut A} : Finite (A ⋊[φ] B) :=
  Finite.of_equiv (A × B) SemidirectProduct.equivProd.symm

structure FixedFactor (p : Fin 4 → ℕ) (J K : Type) [Group J] [Group K] where
  N : Fin 4 → Subgroup J
  normal : ∀ j, (N j).Normal
  primary : ∀ j, IsPGroup (p j) (N j)
  commuting : ∀ x y : J, (∀ j, x ∈ centralizer (N j : Set J)) →
    (∀ j, y ∈ centralizer (N j : Set J)) → x * y = y * x
  centerless : center J = ⊥
  chars : BinaryBasis J
  iso : MulAut J ≃* K

structure Start (J K A : Type) [Group J] [Group K] [Group A] where
  p : Fin 4 → ℕ
  prime : ∀ j, (p j).Prime
  odd : ∀ j, Odd (p j)
  first : FixedFactor p J K
  later : FixedFactor p K K
  order : Nat.card J ∣ Nat.card K
  small : IsPGroup 2 A
  size : Nat.card (center A) = 32
  exp : ∀ z : center A, z^2 = 1

/-- The groups Γ_i and their representations on the individual translation
modules. Only the action-on-B conditions are needed here. -/
structure Block (i : ℕ) where
  Γ : Type
  [grp : Group Γ]
  [fin : Finite Γ]
  σ : Γ →* MulAut (V (Fin (dim i)))
  input : Variable.Input (copies i) σ
  linear : G₂ (Fin (dim i)) →* Γ
  inj : Function.Injective linear

attribute [instance] Block.grp Block.fin

abbrev Block.H {i} (D : Block i) := Graph.H (copies i) D.σ

/-- These two equivalences are the initialization and the uniform
one-step computation for the family. They are real proof obligations. -/
structure Recurrence (A : Type) [Group A] where
  data : ∀ i, Block i
  init : F4 A ≃* (data 0).H
  next : ∀ i, F4 (data i).H ≃* (data (i+1)).H

variable {J K A : Type} [Group J] [Group K] [Group A]
variable (s : Start J K A) (r : Recurrence A)
variable [Finite J] [Finite K] [Finite A]

omit [Finite J] [Finite K] in
include s in
theorem cores (r : Recurrence A) (j : Fin 4) (i : ℕ) :
    TrivialCore (s.p j) (r.data i).H := by
  letI : Fact (s.p j).Prime := ⟨s.prime j⟩
  induction i with
  | zero =>
    have h := trivialCore_of_two_group (s.odd j) s.small
    exact (trivialCore_F4 (s.odd j) h s.exp).transport r.init
  | succ i ih =>
    exact (trivialCore_F4 (s.odd j) ih (r.data i).input.center_exponent).transport (r.next i)

def stage (J K : Type) {A : Type} [Group A] (r : Recurrence A) : ℕ → Type
  | 0 => J × A
  | i+1 => K × (r.data i).H

instance stageGroup : ∀ m, Group (stage J K r m)
  | 0 => inferInstanceAs (Group (J × A))
  | i+1 => inferInstanceAs (Group (K × (r.data i).H))

instance stageFinite : ∀ m, Finite (stage J K r m)
  | 0 => inferInstanceAs (Finite (J × A))
  | i+1 => inferInstanceAs (Finite (K × (r.data i).H))

def FixedFactor.apply {p : Fin 4 → ℕ} (D : FixedFactor p J K)
    (ht : ∀ j, TrivialCore (p j) A) (he : ∀ z : center A, z^2 = 1) :
    MulAut (J × A) ≃* (K × F4 A) :=
  splitWithCores p D.N D.normal D.primary D.commuting D.centerless D.chars D.iso ht he

def step (s : Start J K A) (r : Recurrence A) :
    ∀ m, stage J K r (m+1) ≃* MulAut (stage J K r m)
  | 0 =>
    ((s.first.apply (fun j => trivialCore_of_two_group (s.odd j) s.small) s.exp).trans
      (MulEquiv.prodCongr (MulEquiv.refl K) r.init)).symm
  | i+1 =>
    ((s.later.apply (fun j => cores s r j i) (r.data i).input.center_exponent).trans
      (MulEquiv.prodCongr (MulEquiv.refl K) (r.next i))).symm

omit [Finite J] [Finite K] [Finite A] in
theorem center_order (s : Start J K A) (r : Recurrence A) :
    ∀ m, Nat.card (center (stage J K r m)) = 2 ^ rank m := by
  intro m
  cases m with
  | zero =>
    change Nat.card (center (J × A)) = _
    rw [Nat.card_congr (centerProduct J A), Nat.card_prod, card_eq_one.mpr s.first.centerless, s.size]
    rfl
  | succ i =>
    change Nat.card (center (K × (r.data i).H)) = _
    rw [Nat.card_congr (centerProduct K _), Nat.card_prod, card_eq_one.mpr s.later.centerless,
        one_mul, ← copies_rank i]
    exact (r.data i).input.center_order

private theorem increase {B C Y Z : Type} [Group B] [Group C] [Group Y] [Group Z]
    [Finite B] [Finite C] [Finite Y] (e : F4 Y ≃* Z) (hd : Nat.card B ∣ Nat.card C)
    (h : 1 < Nat.card (center Y)) :
    Nat.card (B × Y) ∣ Nat.card (C × Z) ∧ Nat.card (B × Y) < Nat.card (C × Z) := by
  rw [Nat.card_prod, Nat.card_prod, ← Nat.card_congr e.toEquiv]
  have hh := proper_F4 Y h
  exact ⟨Nat.mul_dvd_mul hd hh.1,
    (Nat.mul_lt_mul_of_pos_left hh.2 Nat.card_pos).trans_le
      (Nat.mul_le_mul_right _ (Nat.le_of_dvd Nat.card_pos hd))⟩

include s in
theorem proper (r : Recurrence A) (m : ℕ) :
    Nat.card (stage J K r m) ∣ Nat.card (stage J K r (m+1)) ∧
    Nat.card (stage J K r m) < Nat.card (stage J K r (m+1)) := by
  cases m with
  | zero => exact increase (B := J) (C := K) r.init s.order (by rw [s.size]; decide)
  | succ i =>
    refine increase (B := K) (C := K) (r.next i) dvd_rfl ?_
    rw [(r.data i).input.center_order]
    simp

include s in
theorem divergence (r : Recurrence A) (B m : ℕ) (hm : B ≤ m) :
    B < Nat.card (stage J K r m) := by
  suffices m < Nat.card (stage J K r m) from hm.trans_lt this
  clear hm
  induction m with
  | zero => exact Nat.card_pos
  | succ m ih => exact (Nat.succ_le_of_lt ih).trans_lt (proper s r m).2

omit [Finite J] [Finite K] [Finite A] in
theorem eventually_embeds (J K : Type) [Group J] [Group K] (r : Recurrence A)
    (Y : Type) [Group Y] [Finite Y] (i : ℕ) (h : Nat.card Y ≤ i) :
    ∃ f : Y →* stage J K r (i+1), Function.Injective f := by
  have hdim : Nat.card Y ≤ Fintype.card (Fin (dim i)) := by
    rw [Fintype.card_fin]
    exact h.trans (dim_large i)
  obtain ⟨f,hf⟩ := universal Y hdim
  let l : (r.data i).Γ →* (r.data i).H := SemidirectProduct.inr
  let t := (MonoidHom.inr K (r.data i).H).comp (l.comp ((r.data i).linear.comp f))
  refine ⟨t,?_⟩
  have ht : Function.Injective (MonoidHom.inr K (r.data i).H) := by
    intro x y he
    exact congrArg Prod.snd he
  exact ht.comp (SemidirectProduct.inr_injective.comp ((r.data i).inj.comp hf))

theorem limit (s : Start J K A) (r : Recurrence A) :
    Countable (Limit.Omega (step s r)) ∧ Infinite (Limit.Omega (step s r)) ∧
    (∀ S : Set (Limit.Omega (step s r)), S.Finite → Finite (Subgroup.closure S)) ∧
    (∀ (Y : Type) [Group Y] [Finite Y], ∃ f : Y →* Limit.Omega (step s r),
      Function.Injective f) := by
  apply Limit.first_limit
  intro Y _ _
  exact ⟨Nat.card Y+1, eventually_embeds J K r Y (Nat.card Y) le_rfl⟩

/-- A concrete iterated tower. It takes the full MulAut at each successor. -/
structure FinGroup where
  obj : Type
  [grp : Group obj]
  [fin : Finite obj]
attribute [instance] FinGroup.grp FinGroup.fin

def tower (Y : Type) [Group Y] [Finite Y] : ℕ → FinGroup
  | 0 => {obj := Y}
  | m+1 => {obj := MulAut (tower Y m).obj}

def identify (s : Start J K A) (r : Recurrence A) :
    ∀ m, (tower (J × A) m).obj ≃* stage J K r m
  | 0 => MulEquiv.refl (J × A)
  | i+1 => (transportAut (identify s r i)).trans (step s r i).symm

omit [Finite K] in
theorem orders (s : Start J K A) (r : Recurrence A) (m : ℕ) :
    Nat.card (tower (J × A) m).obj = Nat.card (stage J K r m) :=
  Nat.card_congr (identify s r m).toEquiv

include s r in
omit [Finite K] in
theorem tower_centers (m : ℕ) :
    Nat.card (center (tower (J × A) m).obj) = 2 ^ rank m := by
  rw [Nat.card_congr (centerCongr (identify s r m)).toEquiv]
  exact center_order s r m

include s r in
theorem tower_steps (m : ℕ) :
    Nat.card (tower (J × A) m).obj ∣ Nat.card (tower (J × A) (m+1)).obj ∧
    Nat.card (tower (J × A) m).obj < Nat.card (tower (J × A) (m+1)).obj := by
  rw [orders s r m, orders s r (m+1)]
  exact proper s r m

def Diverges (Y : Type) [Group Y] [Finite Y] : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → B < Nat.card (tower Y m).obj

include s r in
theorem tower_diverges : Diverges (J × A) := by
  intro B
  refine ⟨B,fun m hm => ?_⟩
  rw [orders s r]
  exact divergence s r B m hm

include s r in
omit [Finite K] in
theorem tower_embeds (Y : Type) [Group Y] [Finite Y] (i : ℕ) (h : Nat.card Y ≤ i) :
    ∃ f : Y →* (tower (J × A) (i+1)).obj, Function.Injective f := by
  obtain ⟨f,hf⟩ := eventually_embeds J K r Y i h
  exact ⟨(identify s r (i+1)).symm.toMonoidHom.comp f,
    (identify s r (i+1)).symm.injective.comp hf⟩

end
end Tower.Iteration
