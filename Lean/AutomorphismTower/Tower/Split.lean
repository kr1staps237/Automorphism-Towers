import Tower.Growth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Automorphisms of a product with a characteristic second factor

This is the splitting part of Lemma 2. We isolate the group-specific inputs:
the second factor is characteristic, and homomorphisms from the first factor
to the center of the second are represented by four independent coordinates
fixed under precomposition by automorphisms of the first factor.
-/

namespace Tower.Split

open Subgroup

variable {J A K : Type} [Group J] [Group A] [Group K]

/-- The condition that every automorphism carries the right factor to itself.
The reverse inclusion follows by applying this condition to the inverse. -/
def RightCharacteristic (J A : Type) [Group J] [Group A] : Prop :=
  ∀ α : MulAut (J × A), ∀ a : A, (α (1,a)).1 = 1

theorem rightCharacteristic_iff :
    RightCharacteristic J A ↔ ((⊥ : Subgroup J).prod (⊤ : Subgroup A)).Characteristic := by
  rw [characteristic_iff_map_le]
  constructor
  · intro h α y hy
    rcases hy with ⟨⟨j,a⟩, ⟨hj,_⟩, rfl⟩
    change j = 1 at hj
    subst j
    exact ⟨h α a, mem_top _⟩
  · intro h α a
    exact (h α (mem_map_of_mem (f := α.toMonoidHom)
      (show ((1 : J),a) ∈ (⊥ : Subgroup J).prod (⊤ : Subgroup A) from
        ⟨rfl, mem_top _⟩))).1

/-- The parameter space for homomorphisms taking values in the center. -/
structure Coordinates (J A : Type) [Group J] [Group A] where
  encode : (Fin 4 → center A) ≃* (J →* center A)
  invariant : ∀ (u : Fin 4 → center A) (σ : MulAut J) (j : J), encode u (σ j) = encode u j
  equivariant : ∀ (u : Fin 4 → center A) (τ : MulAut A) (j : J),
    encode (diagonal 4 (centerAction A) τ u) j = centerAction A τ (encode u j)

section Extraction

variable (h : RightCharacteristic J A)

theorem fst_apply (α : MulAut (J × A)) (j : J) (a : A) :
    (α (j,a)).1 = (α (j,1)).1 * (α (1,a)).1 := by
  rw [← Prod.fst_mul, ← map_mul]
  simp

theorem snd_apply (α : MulAut (J × A)) (j : J) (a : A) :
    (α (j,a)).2 = (α (j,1)).2 * (α (1,a)).2 := by
  rw [← Prod.snd_mul, ← map_mul]
  simp

include h

theorem fst_only (α : MulAut (J × A)) (j : J) (a : A) :
    (α (j,a)).1 = (α (j,1)).1 := by rw [fst_apply, h, mul_one]

private theorem inv_fst (α : MulAut (J × A)) (j : J) :
    (α.symm ((α (j,1)).1,1)).1 = j := by
  rw [← fst_only h α.symm _ (α (j,1)).2, Prod.mk.eta, α.symm_apply_apply]

private theorem inv_snd (α : MulAut (J × A)) (a : A) :
    (α.symm (1,(α (1,a)).2)).2 = a := by
  have hp : (1, (α (1,a)).2) = α (1,a) := Prod.ext (h α a).symm rfl
  rw [hp, α.symm_apply_apply]

omit h in
private theorem fst_mul (α : MulAut (J × A)) (x y : J) :
    (α (x*y,1)).1 = (α (x,1)).1 * (α (y,1)).1 := by
  rw [← Prod.fst_mul, ← map_mul]
  simp

/-- The action on the quotient by the second factor. -/
def first (h : RightCharacteristic J A) (α : MulAut (J × A)) : MulAut J where
  toFun j := (α (j,1)).1
  invFun j := (α.symm (j,1)).1
  left_inv := inv_fst h α
  right_inv := inv_fst h α.symm
  map_mul' := fst_mul α

/-- The restriction to the characteristic factor. -/
def second (h : RightCharacteristic J A) (α : MulAut (J × A)) : MulAut A where
  toFun a := (α (1,a)).2
  invFun a := (α.symm (1,a)).2
  left_inv := inv_snd h α
  right_inv := inv_snd h α.symm
  map_mul' x y := by
    rw [← Prod.snd_mul, ← map_mul]
    simp

theorem central_value (α : MulAut (J × A)) (j : J) : (α (j,1)).2 ∈ center A := by
  rw [mem_center_iff]
  intro a
  obtain ⟨b, rfl⟩ := (second h α).surjective a
  change (α (1,b)).2 * (α (j,1)).2 = (α (j,1)).2 * (α (1,b)).2
  rw [← Prod.snd_mul, ← Prod.snd_mul, ← map_mul, ← map_mul]
  simp

def shear (h : RightCharacteristic J A) (α : MulAut (J × A)) : J →* center A where
  toFun j := ⟨(α (j,1)).2, central_value h α j⟩
  map_one' := by
    apply Subtype.ext
    change (α 1).2 = 1
    rw [map_one]
    rfl
  map_mul' x y := by
    apply Subtype.ext
    change (α (x*y,1)).2 = (α (x,1)).2 * (α (y,1)).2
    rw [← Prod.snd_mul, ← map_mul]
    simp

theorem factorization (α : MulAut (J × A)) (j : J) (a : A) :
    α (j,a) = (first h α j, (shear h α j).val * second h α a) :=
  Prod.ext (fst_only h α j a) (snd_apply α j a)
end Extraction

section Assembly

variable (C : Coordinates J A)

/-- The automorphism with the three prescribed coordinates. -/
def realize (p : MulAut J × F4 A) : MulAut (J × A) where
  toFun x := (p.1 x.1, (C.encode p.2.left x.1).val * p.2.right x.2)
  invFun y := (p.1.symm y.1,
    p.2.right.symm ((C.encode p.2.left (p.1.symm y.1)).val⁻¹ * y.2))
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by
    refine Prod.ext (map_mul _ _ _) ?_
    change (C.encode p.2.left (x.1 * y.1)).val * p.2.right (x.2 * y.2) =
      ((C.encode p.2.left x.1).val * p.2.right x.2) *
        ((C.encode p.2.left y.1).val * p.2.right y.2)
    rw [map_mul, map_mul, Subgroup.coe_mul, mul_assoc,
      ← mul_assoc (C.encode p.2.left y.1).val,
      ← mem_center_iff.mp (C.encode p.2.left y.1).property, mul_assoc, mul_assoc]

theorem realize_apply (p : MulAut J × F4 A) (j : J) (a : A) :
    realize C p (j,a) = (p.1 j, (C.encode p.2.left j).val * p.2.right a) := rfl

def assemble : (MulAut J × F4 A) →* MulAut (J × A) where
  toFun := realize C
  map_one' := by
    apply MulEquiv.ext
    rintro ⟨j,a⟩
    rw [realize_apply]
    change (j, (C.encode 1 j).val * a) = (j,a)
    rw [map_one]
    simp
  map_mul' p q := by
    apply MulEquiv.ext
    rintro ⟨j,a⟩
    change realize C (p*q) (j,a) = realize C p (realize C q (j,a))
    rw [realize_apply, realize_apply, realize_apply, Prod.snd_mul,
      SemidirectProduct.mul_left, SemidirectProduct.mul_right, C.invariant,
      map_mul, MonoidHom.mul_apply, C.equivariant, Subgroup.coe_mul,
      MulAut.mul_apply, map_mul, mul_assoc]
    rfl

theorem assemble_injective : Function.Injective (assemble C) := by
  intro p q he
  have h (j : J) (a : A) := DFunLike.congr_fun he (j,a)
  refine Prod.ext (MulEquiv.ext fun j => congrArg Prod.fst (h j 1)) ?_
  apply SemidirectProduct.ext
  · apply C.encode.injective
    apply MonoidHom.ext
    intro j
    apply Subtype.ext
    have hh := congrArg Prod.snd (h j 1)
    change (C.encode p.2.left j).val * p.2.right 1 =
      (C.encode q.2.left j).val * q.2.right 1 at hh
    simpa using hh
  · apply MulEquiv.ext
    intro a
    have hh := congrArg Prod.snd (h 1 a)
    change (C.encode p.2.left 1).val * p.2.right a =
      (C.encode q.2.left 1).val * q.2.right a at hh
    simpa using hh

theorem assemble_surjective (h : RightCharacteristic J A) : Function.Surjective (assemble C) := by
  intro α
  refine ⟨(first h α, ⟨C.encode.symm (shear h α), second h α⟩), ?_⟩
  apply MulEquiv.ext
  rintro ⟨j,a⟩
  change (first h α j, (C.encode (C.encode.symm (shear h α)) j).val * second h α a) =
    α (j,a)
  rw [C.encode.apply_symm_apply, ← factorization]

/-- The split product isomorphism of Lemma 2. -/
noncomputable def splitAut (h : RightCharacteristic J A) (κ : MulAut J ≃* K) :
    MulAut (J × A) ≃* (K × F4 A) :=
  (MulEquiv.ofBijective (assemble C)
    ⟨assemble_injective C, assemble_surjective C h⟩).symm.trans
      (κ.prodCongr (MulEquiv.refl _))

end Assembly

section BinaryCharacters

/-- Four characters on J, dual to four elements generating J together
with elements of odd order. In Lemma 2 these elements lift generators
of the scalar groups, and the odd-order elements include the translations. -/
structure BinaryBasis (J : Type) [Group J] where
  χ : Fin 4 → J → Bool
  unit : ∀ i, χ i 1 = false
  product : ∀ i x y, χ i (x * y) = (χ i x ^^ χ i y)
  fixed : ∀ i (σ : MulAut J) x, χ i (σ x) = χ i x
  lifts : Fin 4 → J
  dual : ∀ i j, χ i (lifts j) = decide (i = j)
  generate : Subgroup.closure (Set.range lifts ∪ {x : J | ∃ n : ℕ, x^(2*n+1) = 1}) = ⊤

namespace BinaryBasis
variable (B : BinaryBasis J) (h₂ : ∀ z : center A, z^2 = 1)

private theorem eq_of_odd (h₂ : ∀ z : center A, z^2 = 1)
    (f : J →* center A) {x : J} {n : ℕ} (hx : x^(2*n+1) = 1) : f x = 1 := by
  have e := congrArg f hx
  rw [map_pow, map_one, pow_succ, pow_mul, h₂, one_pow, one_mul] at e
  exact e

include h₂ in
theorem determined (f g : J →* center A) (hl : ∀ i, f (B.lifts i) = g (B.lifts i)) :
    f = g := by
  have h : ⊤ ≤ f.eqLocus g := by
    rw [← B.generate, Subgroup.closure_le]
    rintro x (⟨i,rfl⟩ | ⟨n,hx⟩)
    · exact hl i
    · exact (eq_of_odd h₂ f hx).trans (eq_of_odd h₂ g hx).symm
  exact MonoidHom.ext fun x => h (mem_top x)

/-- The homomorphism taking the i-th chosen lift to the i-th coordinate. -/
def makeHom (B : BinaryBasis J) (h₂ : ∀ z : center A, z^2 = 1)
    (u : Fin 4 → center A) : J →* center A where
  toFun x := ∏ i, if B.χ i x then u i else 1
  map_one' := by simp [B.unit]
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hi : u i * u i = 1 := by rw [← pow_two, h₂]
    rw [B.product]
    cases B.χ i x <;> cases B.χ i y <;> simp [hi]

@[simp] theorem makeHom_lifts (u : Fin 4 → center A) (i : Fin 4) :
    makeHom B h₂ u (B.lifts i) = u i := by
  change (∏ j, if B.χ j (B.lifts i) then u j else 1) = u i
  simp [B.dual, Finset.prod_ite_eq']

def makeEquiv : (Fin 4 → center A) ≃* (J →* center A) where
  toFun := makeHom B h₂
  invFun f i := f (B.lifts i)
  left_inv u := funext (makeHom_lifts B h₂ u)
  right_inv f := determined B h₂ _ f (fun i => makeHom_lifts B h₂ _ i)
  map_mul' u v := by
    apply determined B h₂
    intro i
    rw [MonoidHom.mul_apply, makeHom_lifts, makeHom_lifts, makeHom_lifts]
    rfl

def coordinates (B : BinaryBasis J) (h₂ : ∀ z : center A, z^2 = 1) :
    Coordinates J A where
  encode := makeEquiv B h₂
  invariant u σ x := by
    change (∏ i, if B.χ i (σ x) then u i else 1) = ∏ i, if B.χ i x then u i else 1
    simp only [B.fixed]
  equivariant u τ x := by
    change (∏ i, if B.χ i x then centerAction A τ (u i) else 1) =
      centerAction A τ (∏ i, if B.χ i x then u i else 1)
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    cases B.χ i x <;> simp

end BinaryBasis
end BinaryCharacters

section NormalSubgroups

/-- The condition $O_p(A)=1$ written without constructing the p-core. -/
def TrivialCore (p : ℕ) (A : Type) [Group A] : Prop :=
  ∀ H : Subgroup A, H.Normal → IsPGroup p H → H = ⊥

/-- If A has trivial p-core, the image of any normal p-subgroup of J under
an automorphism of J × A has trivial projection onto A. -/
theorem normal_image {p : ℕ} (h : TrivialCore p A)
    {N : Subgroup J} (hn : N.Normal) (hp : IsPGroup p N)
    (α : MulAut (J × A)) {t : J} (ht : t ∈ N) : (α (t,1)).2 = 1 := by
  let S := N.prod (⊥ : Subgroup A)
  have hS : S.Normal := Subgroup.prod_normal _ _
  have hP : IsPGroup p S := by
    intro x
    obtain ⟨k,hk⟩ := hp ⟨x.val.1,x.property.1⟩
    refine ⟨k, Subtype.ext (Prod.ext ?_ ?_)⟩
    · rw [Subgroup.coe_pow]
      exact (map_pow (MonoidHom.fst J A) x.val (p^k)).trans
        (by simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val hk)
    · have hx : (MonoidHom.snd J A) x.val = 1 := x.property.2
      rw [Subgroup.coe_pow]
      exact (map_pow (MonoidHom.snd J A) x.val (p^k)).trans (by rw [hx, one_pow]; rfl)
  let f := (MonoidHom.snd J A).comp α.toMonoidHom
  have hf : Function.Surjective f := by
    intro a
    exact ⟨α.symm (1,a), congrArg Prod.snd (α.apply_symm_apply (1,a))⟩
  have hm := mem_map_of_mem f (show (t,(1 : A)) ∈ S from ⟨ht,rfl⟩)
  rw [h _ (hS.map f hf) (hP.map f)] at hm
  exact hm

theorem centralizes_normal {p : ℕ} (h : TrivialCore p A) {N : Subgroup J}
    (hn : N.Normal) (hp : IsPGroup p N) (α : MulAut (J × A)) (a : A) :
    (α (1,a)).1 ∈ centralizer (N : Set J) := by
  rw [mem_centralizer_iff]
  intro t ht
  have ht' := normal_image h hn hp α.symm ht
  have e : α.symm (t,1) * (1,a) = (1,a) * α.symm (t,1) := by
    apply Prod.ext <;> simp [ht']
  have eh := congrArg α e
  rw [map_mul, map_mul, α.apply_symm_apply] at eh
  exact congrArg Prod.fst eh

/-- For the affine and dihedral products, take Nᵢ to be the translation
subgroup for the i-th prime. Its simultaneous centralizer with the other
translation groups is abelian. No maximality assumption on Nᵢ is needed. -/
theorem characteristic_of_normal {ι : Type} (p : ι → ℕ) (N : ι → Subgroup J)
    (hn : ∀ i, (N i).Normal) (hp : ∀ i, IsPGroup (p i) (N i))
    (ht : ∀ i, TrivialCore (p i) A)
    (hc : ∀ x y : J, (∀ i, x ∈ centralizer (N i : Set J)) →
      (∀ i, y ∈ centralizer (N i : Set J)) → x * y = y * x)
    (hz : center J = ⊥) : RightCharacteristic J A := by
  intro α a
  apply mem_bot.mp
  rw [← hz, mem_center_iff]
  intro x
  obtain ⟨⟨j,b⟩,he⟩ := α.surjective (x,1)
  have hfirst : (α (j,1)).1 * (α (1,a)).1 = (α (1,a)).1 * (α (j,1)).1 := by
    rw [← Prod.fst_mul, ← Prod.fst_mul, ← map_mul, ← map_mul]
    simp
  have hsecond := hc (α (1,b)).1 (α (1,a)).1
    (fun i => centralizes_normal (ht i) (hn i) (hp i) α b)
    (fun i => centralizes_normal (ht i) (hn i) (hp i) α a)
  have hx : (α (j,b)).1 = x := congrArg Prod.fst he
  rw [← hx, fst_apply, mul_assoc, hsecond, ← mul_assoc, hfirst, mul_assoc]

/-- Splitting with the group-specific hypotheses of the application displayed.
All data about the first factor are independent of A. -/
noncomputable def splitWithCores {ι : Type} (p : ι → ℕ) (N : ι → Subgroup J)
    (hn : ∀ i, (N i).Normal) (hp : ∀ i, IsPGroup (p i) (N i))
    (hc : ∀ x y : J, (∀ i, x ∈ centralizer (N i : Set J)) →
      (∀ i, y ∈ centralizer (N i : Set J)) → x * y = y * x)
    (hz : center J = ⊥) (B : BinaryBasis J) (κ : MulAut J ≃* K)
    (ht : ∀ i, TrivialCore (p i) A) (h₂ : ∀ z : center A, z^2 = 1) :
    MulAut (J × A) ≃* (K × F4 A) :=
  splitAut (B.coordinates h₂) (characteristic_of_normal p N hn hp ht hc hz) κ

end NormalSubgroups

section CorePreservation

variable {p : ℕ}

/-- A normal p-subgroup of Aut A can contain no nonidentity inner
automorphism if A has trivial p-core. In the preimage D, each Sylow
p-subgroup maps onto the given group of inner automorphisms. Its conjugation
action on D therefore accounts for every conjugation in D. -/
theorem inner_trivial [Finite A] [Fact p.Prime] (ht : TrivialCore p A)
    {P : Subgroup (MulAut A)} (hn : P.Normal) (hp : IsPGroup p P)
    {a : A} (ha : MulAut.conj a ∈ P) : MulAut.conj a = 1 := by
  let D := P.comap MulAut.conj
  have hD : D.Normal := hn.comap _
  let f : D →* P := (MulAut.conj.restrict D).codRestrict P (fun d => d.property)
  let S : Sylow p D := Classical.choice inferInstance
  have cover : ∀ x : D, ∃ y : D, y ∈ S.toSubgroup ∧ MulAut.conj y.val = MulAut.conj x.val := by
    intro x
    have htop : S.toSubgroup.map f.rangeRestrict = ⊤ := by
      rw [← Sylow.coe_mapSurjective f.rangeRestrict_surjective]
      exact ((S.mapSurjective f.rangeRestrict_surjective).is_maximal'
        ((hp.to_subgroup f.range).to_subgroup ⊤) le_top).symm
    have hx : f.rangeRestrict x ∈ S.toSubgroup.map f.rangeRestrict := by rw [htop]; exact mem_top _
    obtain ⟨y,hy,he⟩ := hx
    exact ⟨y,hy,congrArg (fun z : f.range => z.val.val) he⟩
  have hs : S.toSubgroup.Normal := by
    constructor
    intro d hd x
    obtain ⟨y,hy,he⟩ := cover x
    have eq : y * d * y⁻¹ = x * d * x⁻¹ := Subtype.ext (DFunLike.congr_fun he d.val)
    rw [← eq]
    exact S.toSubgroup.mul_mem (S.toSubgroup.mul_mem hy hd) (S.toSubgroup.inv_mem hy)
  have hc : S.toSubgroup.Characteristic := S.characteristic_of_normal hs
  have hbot := ht (S.toSubgroup.map D.subtype) inferInstance (S.isPGroup'.map _)
  obtain ⟨y,hy,he⟩ := cover ⟨a,ha⟩
  have hy' := mem_map_of_mem D.subtype hy
  rw [hbot, mem_bot] at hy'
  change y.val = 1 at hy'
  change MulAut.conj y.val = MulAut.conj a at he
  rw [← he, hy', map_one]

theorem displacement [Finite A] [Fact p.Prime] (ht : TrivialCore p A)
    {P : Subgroup (MulAut A)} (hn : P.Normal) (hp : IsPGroup p P)
    {α : MulAut A} (hα : α ∈ P) (a : A) : α a * a⁻¹ ∈ center A := by
  rw [← ker_conj, MonoidHom.mem_ker]
  apply inner_trivial ht hn hp
  have eq : MulAut.conj (α a) = α * MulAut.conj a * α⁻¹ := by
    apply MulEquiv.ext
    intro b
    simp [MulAut.mul_apply, MulAut.conj_apply]
  rw [map_mul, eq, map_inv, mul_assoc α, mul_assoc α]
  exact P.mul_mem hα (by simpa only [mul_assoc] using hn.conj_mem _ (P.inv_mem hα) (MulAut.conj a))

private theorem odd_involution {G : Type} [Group G] (ho : Odd p)
    {H : Subgroup G} (hp : IsPGroup p H) {g : G} (hg : g ∈ H) (h2 : g^2 = 1) : g = 1 := by
  obtain ⟨n,hn⟩ := hp ⟨g,hg⟩
  obtain ⟨k,hk⟩ := ho.pow (n := n)
  have he : g^(p^n) = 1 := by
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val hn
  rw [hk, pow_succ, pow_mul, h2, one_pow, one_mul] at he
  exact he

private theorem right_one_square (h₂ : ∀ z : center A, z^2 = 1)
    {x : F4 A} (hx : x.right = 1) : x^2 = 1 := by
  rw [pow_two]
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, hx, map_one, MulAut.one_apply]
    funext i
    exact (pow_two (x.left i)).symm.trans (h₂ _)
  · simp [hx]

open SemidirectProduct

private theorem fixes_center (ho : Odd p) (h₂ : ∀ z : center A, z^2 = 1)
    {R : Subgroup (F4 A)} (hn : R.Normal) (hp : IsPGroup p R)
    {r : F4 A} (hr : r ∈ R) (z : center A) : r.right z.val = z.val := by
  let v : F4 A := inl (fun _ => z)
  have hv : v.right = 1 := rfl
  have hh := R.mul_mem hr (hn.conj_mem _ (R.inv_mem hr) v)
  have he := odd_involution ho hp hh (right_one_square h₂ (by simp [hv]))
  have eq : r * v = v * r := by
    rw [mul_assoc v, ← mul_assoc r, ← mul_assoc] at he
    rw [← mul_inv_eq_iff_eq_mul, ← mul_inv_eq_one]
    exact he
  have el := congrArg SemidirectProduct.left eq
  rw [mul_left, mul_left, hv, map_one, MulAut.one_apply, mul_comm v.left] at el
  exact congrArg (fun y : Fin 4 → center A => (y 0).val) (mul_left_cancel el)

/-- The last assertion of Lemma 2, for any odd prime. -/
theorem trivialCore_F4 [Finite A] [Fact p.Prime] (ho : Odd p)
    (ht : TrivialCore p A) (h₂ : ∀ z : center A, z^2 = 1) : TrivialCore p (F4 A) := by
  intro R hn hp
  apply (eq_bot_iff_forall R).mpr
  intro r hr
  let P := R.map rightHom
  have hP : P.Normal := hn.map _ rightHom_surjective
  have hQ : IsPGroup p P := hp.map _
  have hr' : r.right ∈ P := mem_map_of_mem rightHom hr
  have hright : r.right = 1 := by
    apply odd_involution ho hQ hr'
    rw [pow_two]
    apply MulEquiv.ext
    intro x
    let z : center A := ⟨r.right x * x⁻¹, displacement ht hP hQ hr' x⟩
    have hz : r.right x = z.val * x := by simp [z]
    have hzz : z.val * z.val = 1 := by
      simpa only [Subgroup.coe_pow, Subgroup.coe_one, pow_two, Subgroup.coe_mul] using
        congrArg Subtype.val (h₂ z)
    change r.right (r.right x) = x
    rw [hz, map_mul, fixes_center ho h₂ hn hp hr, hz, ← mul_assoc, hzz, one_mul]
  exact odd_involution ho hp hr (right_one_square h₂ hright)

end CorePreservation

/-- Transport of the p-core hypothesis to the next chosen representative. -/
theorem TrivialCore.transport {p : ℕ} (ht : TrivialCore p A) (e : A ≃* J) :
    TrivialCore p J := by
  intro H hn hp
  have hm := ht _ (hn.map e.symm.toMonoidHom e.symm.surjective) (hp.map _)
  apply (eq_bot_iff_forall H).mpr
  intro x hx
  have hx' := mem_map_of_mem e.symm.toMonoidHom hx
  rw [hm, mem_bot] at hx'
  exact e.symm.injective (hx'.trans (map_one e.symm).symm)

/-- The p-core hypothesis at the initial 2-group. -/
theorem trivialCore_of_two_group {p : ℕ} (ho : Odd p) (h : IsPGroup 2 A) :
    TrivialCore p A := by
  intro H _ hp
  apply (eq_bot_iff_forall H).mpr
  intro x hx
  obtain ⟨n,hn⟩ := h x
  obtain ⟨m,hm⟩ := hp ⟨x,hx⟩
  have he : x^(p^m) = 1 := by
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val hm
  have hc : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    obtain ⟨k,hk⟩ := ho
    omega)
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn) (orderOf_dvd_of_pow_eq_one he)
  rw [((hc.pow_left n).pow_right m).gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

end Tower.Split
