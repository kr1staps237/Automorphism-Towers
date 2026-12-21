import Tower.Cohom

/-!
# The binary tensor action

For an elementary abelian 2-group C, write the tensor product of the natural
module and C as an indexed power of C. The group law on C is written
multiplicatively. Applying a row to a vector in that power multiplies
the entries selected by the row.
-/

namespace Tower.Linear
open Tower.Cohom Matrix

variable {ι C D : Type} [Fintype ι] [CommGroup C] [CommGroup D]

def mask (a : F) (c : C) : C := if a = 0 then 1 else c

def dot (w : Vec ι) (v : ι → C) : C := ∏ j, mask (w j) (v j)

@[simp] theorem dot_zero (v : ι → C) : dot 0 v = 1 := by simp [dot, mask]
@[simp] theorem dot_one (w : Vec ι) : dot w (1 : ι → C) = 1 := by simp [dot, mask]

theorem dot_mul (w : Vec ι) (v u : ι → C) : dot w (v * u) = dot w v * dot w u := by
  unfold dot
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : w j = 0 <;> simp [mask, h]

theorem dot_natural (f : C →* D) (w : Vec ι) (v : ι → C) :
    f (dot w v) = dot w (fun i => f (v i)) := by
  unfold dot
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : w j = 0 <;> simp [mask, h]

variable (hC : ∀ c : C, c*c=1) (hD : ∀ d : D, d*d=1)

private theorem binary (a : F) : a = 0 ∨ a = 1 := by revert a; decide

include hC in
theorem mask_add (a b : F) (c : C) :
    mask (a+b) c = mask a c * mask b c := by
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    simp [mask, CharTwo.add_self_eq_zero, hC]

include hC in
theorem dot_add (w z : Vec ι) (v : ι → C) : dot (w + z) v = dot w v * dot z v := by
  simp only [dot, Pi.add_apply, mask_add hC, Finset.prod_mul_distrib]

include hC in
omit [Fintype ι] in
theorem mask_sum (s : Finset ι) (f : ι → F) (c : C) :
    mask (∑ i ∈ s, f i) c = ∏ i ∈ s, mask (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mask]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, mask_add hC, ih]

/-- The action of an arbitrary square matrix, before restricting to units. -/
def applyMat (m : Matrix ι ι F) (v : ι → C) : ι → C := fun i => dot (m i) v

theorem applyMat_mul (m : Matrix ι ι F) (v u : ι → C) :
    applyMat m (v*u) = applyMat m v * applyMat m u :=
  funext fun i => dot_mul (m i) v u

include hC in
/-- Moving a matrix from the vector to the row transposes it. -/
theorem transpose_dot (m : Matrix ι ι F) (w : Vec ι) (v : ι → C) :
    dot w (applyMat m v) = dot (mᵀ *ᵥ w) v := by
  change (∏ j, mask (w j) (∏ i, mask (m j i) (v i))) =
    ∏ i, mask (∑ j, m j i * w j) (v i)
  simp only [mask_sum hC]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : w j = 0
  · simp [h, mask]
  · have ho := (binary (w j)).resolve_left h
    simp [ho, mask]

include hC in
theorem applyMat_comp (m n : Matrix ι ι F) (v : ι → C) :
    applyMat (m*n) v = applyMat m (applyMat n v) := by
  funext i
  change dot ((m*n) i) v = dot (m i) (applyMat n v)
  rw [transpose_dot hC]
  congr 1
  funext j
  change (∑ k, m i k * n k j) = ∑ k, n k j * m i k
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

variable [DecidableEq ι]

theorem applyMat_one (v : ι → C) : applyMat 1 v = v := by
  funext i
  change (∏ j, mask ((1 : Matrix ι ι F) i j) (v j)) = _
  rw [← Fintype.prod_ite_eq i v]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i = j <;> simp [Matrix.one_apply, mask, h]

/-- The tensor representation on a power of C. -/
def tensor : G₂ ι →* MulAut (ι → C) where
  toFun g :=
    { toFun := applyMat g.val
      invFun := applyMat (g⁻¹).val
      left_inv v := by rw [← applyMat_comp hC, ← Units.val_mul, inv_mul_cancel, Units.val_one, applyMat_one]
      right_inv v := by rw [← applyMat_comp hC, ← Units.val_mul, mul_inv_cancel, Units.val_one, applyMat_one]
      map_mul' := applyMat_mul _ }
  map_one' := MulEquiv.ext applyMat_one
  map_mul' g k := MulEquiv.ext (applyMat_comp hC g.val k.val)

theorem tensor_apply (g : G₂ ι) (v : ι → C) (i : ι) :
    tensor hC g v i = dot (g.val i) v := rfl

theorem tensor_natural (f : C →* D) (g : G₂ ι) (v : ι → C) :
    (fun i => f (tensor hC g v i)) = tensor hD g (fun i => f (v i)) :=
  funext fun i => dot_natural f (g.val i) v

theorem dot_invariant (g : G₂ ι) (w : Vec ι) (v : ι → C) :
    dot (act (twist g) w) (tensor hC g v) = dot w v := by
  change dot ((g⁻¹).valᵀ *ᵥ w) (applyMat g.val v) = _
  rw [transpose_dot hC, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mulVec]

@[simp] theorem dot_single (i : ι) (v : ι → C) :
    dot (Pi.single i 1) v = v i := by
  unfold dot
  rw [← Fintype.prod_ite_eq' i v]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i <;> simp [mask, Pi.single_apply, h]

theorem dot_mulSingle (w : Vec ι) (i : ι) (c : C) :
    dot w (Pi.mulSingle i c) = mask (w i) c := by
  unfold dot
  rw [← Fintype.prod_ite_eq' i (fun j => mask (w j) c)]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i <;> simp [mask, Pi.mulSingle_apply, h]

theorem tensor_tr (i j : ι) (hij : i ≠ j) (v : ι → C) (k : ι) :
    tensor hC (tr i j hij) v k = v k * if k = i then v j else 1 := by
  have row : (tr i j hij).val k = Pi.single k (1 : F) +
      if k = i then Pi.single j 1 else 0 := by
    funext l
    change Matrix.transvection i j (1 : F) k l = _
    by_cases hki : k = i <;>
      simp [Matrix.transvection, Matrix.one_apply, Matrix.single, Pi.single_apply,
        hki, eq_comm]
    exact fun h => (hki h.symm).elim
  rw [tensor_apply, row, dot_add hC, dot_single]
  by_cases hki : k = i <;> simp [hki]

theorem tensor_tr_vec (i j : ι) (hij : i ≠ j) (v : ι → C) :
    tensor hC (tr i j hij) v = v * Pi.mulSingle i (v j) := by
  funext k
  rw [tensor_tr, Pi.mul_apply, Pi.mulSingle_apply]

theorem tensor_fixed (hd : 4 ≤ Fintype.card ι) (v : ι → C)
    (hv : ∀ g, tensor hC g v = v) : v = 1 := by
  funext j
  obtain ⟨i,hij,_⟩ := fourth hd j j j
  have he := congrFun (hv (tr i j hij)) i
  rw [tensor_tr, if_pos rfl] at he
  exact mul_eq_left.mp he

theorem coord_prod (v : ι → C) : v = ∏ i, Pi.mulSingle i (v i) := by
  funext k
  simp [Finset.prod_apply, Pi.mulSingle_apply]

/-- A homomorphism invariant under all substitutions on the tensor power vanishes. -/
theorem tensor_coinvariant {E : Type} [Group E] (hd : 4 ≤ Fintype.card ι)
    (f : (ι → C) →* E) (hf : ∀ g v, f (tensor hC g v) = f v) :
    ∀ v, f v = 1 := by
  have basis (i : ι) (c : C) : f (Pi.mulSingle i c) = 1 := by
    obtain ⟨j,hji,_⟩ := fourth hd i i i
    have a := hf (tr i j hji.symm) (Pi.mulSingle j c)
    rw [tensor_tr_vec, Pi.mulSingle_eq_same, map_mul] at a
    exact mul_eq_left.mp a
  intro v
  rw [coord_prod v]
  suffices ∀ s : Finset ι, f (∏ i ∈ s, Pi.mulSingle i (v i)) = 1 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, map_mul, basis, ih, one_mul]

/-- Multiplicative crossed maps for the tensor representation. -/
def Cross (q : G₂ ι → ι → C) : Prop :=
  ∀ g h, q (g*h) = q g * tensor hC g (q h)

variable {q : G₂ ι → ι → C}
variable {hC}

theorem Cross.support (hq : Cross hC q) (hd : 4 ≤ Fintype.card ι)
    {i j l : ι} (hij : i ≠ j) (hli : l ≠ i) : q (tr i j hij) l = 1 := by
  obtain ⟨k,hki,hkj,hkl⟩ := fourth hd i j l
  have a := congrFun (congrArg q (tr_comm hij hkl hkj.symm hli)) k
  simp only [hq _ _, Pi.mul_apply, tensor_tr, if_neg hki, mul_one, if_true] at a
  rw [mul_comm (q (tr i j hij) k), ← mul_assoc] at a
  exact mul_eq_left.mp a.symm

theorem Cross.coeff (hq : Cross hC q) (hd : 4 ≤ Fintype.card ι)
    {i j k : ι} (hik : i ≠ k) (hjk : j ≠ k) :
    q (tr i k hik) i = q (tr j k hjk) j := by
  by_cases hij : i = j
  · subst j; rfl
  have a := congrFun (congrArg q (tr_relation hij hjk hik)) i
  simp only [hq _ _, Pi.mul_apply, tensor_tr, if_neg hij, if_true,
    hq.support hd hij hik.symm, hq.support hd hjk hij, mul_one, one_mul] at a
  exact mul_left_cancel ((mul_comm _ _).trans a.symm)

/-- The tensor representation has trivial first cohomology in every dimension at least four. -/
theorem Cross.principal (hq : Cross hC q) (hd : 4 ≤ Fintype.card ι) :
    ∃ v : ι → C, ∀ g : G₂ ι, q g = tensor hC g v * v⁻¹ := by
  have ex (j : ι) : ∃ i, i ≠ j := by
    obtain ⟨i, h, _⟩ := fourth hd j j j
    exact ⟨i, h⟩
  choose r hr using ex
  let v : ι → C := fun j => q (tr (r j) j (hr j)) (r j)
  refine ⟨v, ?_⟩
  have hrule : ∀ g, q g * v = tensor hC g v := by
    apply induction_tr
    · have a := hq 1 1
      simp at a
      simp [a]
    · intro i j hij
      funext k
      by_cases hki : k = i
      · subst k
        rw [Pi.mul_apply, tensor_tr, if_pos rfl, hq.coeff hd hij (hr j), mul_comm]
      · rw [Pi.mul_apply, tensor_tr, if_neg hki, hq.support hd hij hki, one_mul, mul_one]
    · intro g h hg hh
      rw [hq, map_mul, MulAut.mul_apply, ← hh, map_mul, ← hg, mul_right_comm, mul_comm]
  exact fun g => eq_mul_inv_iff_mul_eq.mpr (hrule g)

theorem Cross.unique (hd : 4 ≤ Fintype.card ι) {u v : ι → C}
    (hu : ∀ g, q g = tensor hC g u * u⁻¹) (hv : ∀ g, q g = tensor hC g v * v⁻¹) : u = v := by
  apply mul_inv_eq_one.mp
  apply tensor_fixed hC hd
  intro g
  rw [map_mul, map_inv, ← eq_mul_inv_iff_mul_eq.mp (hu g), ← eq_mul_inv_iff_mul_eq.mp (hv g),
    _root_.mul_inv_rev]
  simp [mul_assoc, mul_comm]

/-! ## Equivariant maps of powers -/

variable (hC)

/-- Coefficient of a homomorphism on a fixed coordinate. -/
def coeff (f : (ι → C) →* (ι → D)) (i : ι) : C →* D where
  toFun c := f (Pi.mulSingle i c) i
  map_one' := by rw [Pi.mulSingle_one, map_one]; rfl
  map_mul' c d := by rw [Pi.mulSingle_mul, map_mul]; rfl

theorem tensor_coeff (f : (ι → C) →* (ι → D))
    (hf : ∀ g v, f (tensor hC g v) = tensor hD g (f v)) {i j : ι} (hij : i ≠ j) (v : ι → C) :
    coeff f i (v j) = f v j := by
  have h := hf (tr i j hij) v
  rw [tensor_tr_vec, map_mul, tensor_tr_vec] at h
  have a := congrFun (mul_left_cancel h) i
  rw [Pi.mulSingle_eq_same] at a
  exact a

/-- Any intertwining group homomorphism acts by the same coefficient on each coordinate. -/
theorem tensor_hom (hd : 4 ≤ Fintype.card ι) (f : (ι → C) →* (ι → D))
    (hf : ∀ g v, f (tensor hC g v) = tensor hD g (f v)) :
    ∃! d : C →* D, ∀ v i, f v i = d (v i) := by
  have ex : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k⟩ := ex
  refine ⟨coeff f k, ?_, ?_⟩
  · intro v j
    obtain ⟨i,hik,hij,_⟩ := fourth hd k j j
    have a := tensor_coeff hC hD f hf hik (Pi.mulSingle k (v j))
    rw [Pi.mulSingle_eq_same] at a
    exact (tensor_coeff hC hD f hf hij v).symm.trans a
  · intro d h
    apply MonoidHom.ext
    intro c
    have a := h (Pi.mulSingle k c) k
    rw [Pi.mulSingle_eq_same] at a
    exact a.symm

/-- The coefficient of an intertwining isomorphism is itself an isomorphism. -/
theorem tensor_iso (hd : 4 ≤ Fintype.card ι) (f : (ι → C) ≃* (ι → D))
    (hf : ∀ g v, f (tensor hC g v) = tensor hD g (f v)) :
    ∃! d : C ≃* D, ∀ v i, f v i = d (v i) := by
  obtain ⟨d,hd',_⟩ := tensor_hom hC hD hd f.toMonoidHom hf
  change ∀ v i, f v i = d (v i) at hd'
  have ex : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k⟩ := ex
  have bij : Function.Bijective d := by
    constructor
    · intro c e h
      have eq : f (fun _ => c) = f (fun _ => e) := by
        funext i; rw [hd', hd', h]
      exact congrFun (f.injective eq) k
    · intro y
      obtain ⟨v,hv⟩ := f.surjective (fun _ => y)
      exact ⟨v k, (hd' v k).symm.trans (congrFun hv k)⟩
  refine ⟨MulEquiv.ofBijective d bij, hd', ?_⟩
  intro e he
  apply MulEquiv.ext
  intro c
  exact (he (fun _ => c) k).symm.trans (hd' (fun _ => c) k)

/-- Intertwiners from a natural tensor module into a contragredient one vanish. -/
theorem tensor_to_dual_zero (hd : 4 ≤ Fintype.card ι) (f : (ι → C) →* (ι → D))
    (hf : ∀ g v, f (tensor hC g v) = tensor hD (twist g) (f v)) : ∀ v, f v = 1 := by
  have basis (k : ι) (c : C) : f (Pi.mulSingle k c) = 1 := by
    funext i
    obtain ⟨j,hji,hjk,_⟩ := fourth hd i k k
    have h := hf (tr i j hji.symm) (Pi.mulSingle k c)
    rw [twist_tr, tensor_tr_vec, Pi.mulSingle_eq_of_ne hjk, Pi.mulSingle_one, mul_one] at h
    have a := congrFun h j
    rw [tensor_tr, if_pos rfl] at a
    exact mul_eq_left.mp a.symm
  intro v
  rw [coord_prod v, map_prod]
  exact Finset.prod_eq_one fun i _ => basis i (v i)

/-- Intertwiners in the opposite direction vanish as well. -/
theorem tensor_from_dual_zero (hd : 4 ≤ Fintype.card ι) (f : (ι → C) →* (ι → D))
    (hf : ∀ g v, f (tensor hC (twist g) v) = tensor hD g (f v)) : ∀ v, f v = 1 :=
  tensor_to_dual_zero hC hD hd f (fun g v => by simpa using hf (twist g) v)

open Multiplicative
/-! ## Binary coefficient and the contragredient summand -/

theorem binary_exp (x : Multiplicative F) : x*x = 1 :=
  toAdd.injective (CharTwo.add_self_eq_zero (toAdd x))

/-- Moving the multiplicative type tag through a product. -/
def binaryCoords : Multiplicative (Vec ι) ≃* (ι → Multiplicative F) where
  toFun w i := ofAdd (w.toAdd i)
  invFun v := ofAdd (fun i => (v i).toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

omit [DecidableEq ι] in
theorem dot_binary (w : Vec ι) (v : Vec ι) :
    dot w (binaryCoords (ofAdd v)) = ofAdd (∑ i, w i * v i) := by
  unfold dot
  rw [ofAdd_sum]
  apply Finset.prod_congr rfl
  intro i _
  have bin : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rcases bin (w i) with h|h <;> simp [h, mask]
  rfl

theorem tensor_binary (g : G₂ ι) (w : Multiplicative (Vec ι)) :
    binaryCoords (ofAdd (act g w.toAdd)) = tensor binary_exp g (binaryCoords w) := by
  funext i
  exact (dot_binary (g.val i) w.toAdd).symm

include hC in
theorem tensor_pure (g : G₂ ι) (x : Vec ι) (c : C) :
    tensor hC g (fun i => mask (x i) c) = fun i => mask (act g x i) c := by
  funext j
  change (∏ i, mask (g.val j i) (mask (x i) c)) = mask (∑ i, g.val j i * x i) c
  rw [mask_sum hC]
  apply Finset.prod_congr rfl
  intro i _
  have bin : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rcases bin (g.val j i) with h|h <;> simp [h, mask]

/-- A row transforms by the inverse transpose. This formula avoids requiring
a separate parabolic group in the statements on the two linear summands. -/
def onRow (g : G₂ ι) (w : Multiplicative (Vec ι)) : Multiplicative (Vec ι) :=
  ofAdd (act (twist g) w.toAdd)

@[simp] theorem onRow_one (g : G₂ ι) : onRow g 1 = 1 := by
  apply binaryCoords.injective
  unfold onRow
  rw [tensor_binary, map_one, map_one]

theorem tensor_to_row_zero (hd : 4 ≤ Fintype.card ι)
    (f : (ι → C) →* Multiplicative (Vec ι))
    (hf : ∀ g v, f (tensor hC g v) = onRow g (f v)) : ∀ v, f v = 1 := by
  let a := binaryCoords.toMonoidHom.comp f
  have ha (g : G₂ ι) (v : ι → C) : a (tensor hC g v) = tensor binary_exp (twist g) (a v) := by
    change binaryCoords (f (tensor hC g v)) = _
    rw [hf, onRow, tensor_binary]
    rfl
  intro v
  apply binaryCoords.injective
  rw [map_one]
  exact tensor_to_dual_zero hC binary_exp hd a ha v

theorem row_to_tensor_zero (hd : 4 ≤ Fintype.card ι)
    (f : Multiplicative (Vec ι) →* (ι → C))
    (hf : ∀ g w, f (onRow g w) = tensor hC g (f w)) : ∀ w, f w = 1 := by
  let a := f.comp binaryCoords.symm.toMonoidHom
  have ha (g : G₂ ι) (v : ι → Multiplicative F) :
      a (tensor binary_exp (twist g) v) = tensor hC g (a v) := by
    obtain ⟨w, rfl⟩ := binaryCoords.surjective v
    rw [← tensor_binary]
    exact hf g w
  intro w
  exact tensor_from_dual_zero binary_exp hC hd a ha (binaryCoords w)

theorem row_rigid (hd : 4 ≤ Fintype.card ι) (f : Multiplicative (Vec ι) →* Multiplicative (Vec ι))
    (hinj : Function.Injective f)
    (hf : ∀ g w, f (onRow g w) = onRow g (f w)) : ∀ w, f w = w := by
  let a : Vec ι →+ Vec ι :=
    { toFun x := toAdd (f (ofAdd x))
      map_zero' := map_one f
      map_add' := map_mul f }
  obtain ⟨c,hc⟩ := dual_scalar hd a fun g x => congrArg toAdd (hf g (ofAdd x))
  have bin : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases bin c with h|h
  · intro w
    apply hinj
    have hz (x : Multiplicative (Vec ι)) : f x = 1 := by
      apply toAdd.injective
      funext j
      change a x.toAdd j = 0
      rw [hc, h, zero_mul]
    rw [hz, hz]
  · intro w
    apply toAdd.injective
    funext j
    change a w.toAdd j = w.toAdd j
    rw [hc, h, one_mul]

/-- The linear step of the normalization lemma. On the quotient by the image
of the commutator map, every equivariant isomorphism acts by the coefficient
isomorphism on the tensor coordinates and fixes every row. -/
theorem block_iso (hd : 4 ≤ Fintype.card ι)
    (f : (ι → C) × Multiplicative (Vec ι) ≃* (ι → D) × Multiplicative (Vec ι))
    (hf : ∀ g v w, f (tensor hC g v, onRow g w) =
        (tensor hD g (f (v,w)).1, onRow g (f (v,w)).2)) :
    ∃! d : C ≃* D, ∀ v w, f (v,w) = (fun i => d (v i), w) := by
  let W := Multiplicative (Vec ι)
  let a : (ι → C) →* (ι → D) := (MonoidHom.fst _ _).comp
    (f.toMonoidHom.comp (MonoidHom.inl _ _))
  let b : W →* (ι → D) := (MonoidHom.fst _ _).comp
    (f.toMonoidHom.comp (MonoidHom.inr _ _))
  let c : (ι → C) →* W := (MonoidHom.snd _ _).comp
    (f.toMonoidHom.comp (MonoidHom.inl _ _))
  let r : W →* W := (MonoidHom.snd _ _).comp
    (f.toMonoidHom.comp (MonoidHom.inr _ _))
  have hL (g : G₂ ι) (v : ι → C) :
      f (tensor hC g v, 1) = (tensor hD g (f (v,1)).1, onRow g (f (v,1)).2) := by
    simpa only [onRow_one] using hf g v 1
  have hR (g : G₂ ι) (w : W) :
      f (1, onRow g w) = (tensor hD g (f (1,w)).1, onRow g (f (1,w)).2) := by
    simpa only [map_one] using hf g 1 w
  have hb := row_to_tensor_zero hD hd b (fun g w => congrArg Prod.fst (hR g w))
  have hc := tensor_to_row_zero hC hd c (fun g v => congrArg Prod.snd (hL g v))
  have dec (v : ι → C) (w : W) : f (v,w) = (a v, r w) := by
    have hh : (v,w) = ((v,1) : (ι → C) × W) * (1,w) := by simp
    rw [hh, map_mul]
    change (a v, c v) * (b w, r w) = _
    rw [hb, hc]
    simp
  have hai : Function.Injective a := by
    intro u v he
    have : f (u,1) = f (v,1) := by rw [dec, dec, he]
    exact congrArg Prod.fst (f.injective this)
  have has : Function.Surjective a := by
    intro y
    obtain ⟨⟨x,w⟩, hx⟩ := f.surjective (y,1)
    rw [dec] at hx
    exact ⟨x, congrArg Prod.fst hx⟩
  have hri : Function.Injective r := by
    intro u v he
    have : f (1,u) = f (1,v) := by rw [dec, dec, he]
    exact congrArg Prod.snd (f.injective this)
  have hr := row_rigid hd r hri (fun g w => congrArg Prod.snd (hR g w))
  obtain ⟨d,hd',hu⟩ := tensor_iso hC hD hd (MulEquiv.ofBijective a ⟨hai,has⟩)
    (fun g v => congrArg Prod.fst (hL g v))
  change ∀ v i, a v i = d (v i) at hd'
  refine ⟨d, ?_, ?_⟩
  · intro v w
    rw [dec, hr]
    exact Prod.ext (funext (hd' v)) rfl
  · intro e he
    apply hu
    intro v i
    exact congrFun (congrArg Prod.fst (he v 1)) i

theorem row_fixed (hd : 4 ≤ Fintype.card ι) (w : Multiplicative (Vec ι))
    (hw : ∀ g, onRow g w = w) : w = 1 := by
  apply binaryCoords.injective
  rw [map_one]
  apply tensor_fixed binary_exp hd
  intro g
  rw [← tensor_binary, ← twist_twist g]
  exact congrArg binaryCoords (hw (twist g))

theorem row_coinvariant {E : Type} [Group E] (hd : 4 ≤ Fintype.card ι)
    (f : Multiplicative (Vec ι) →* E) (hf : ∀ g w, f (onRow g w) = f w) :
    ∀ w, f w = 1 := by
  let a := f.comp binaryCoords.symm.toMonoidHom
  have ha (g : G₂ ι) (v : ι → Multiplicative F) : a (tensor binary_exp g v) = a v := by
    obtain ⟨w, rfl⟩ := binaryCoords.surjective v
    rw [← tensor_binary, ← twist_twist g]
    exact hf (twist g) w
  intro w
  exact tensor_coinvariant binary_exp hd a ha (binaryCoords w)

theorem row_crossed (hd : 4 ≤ Fintype.card ι)
    (q : G₂ ι → Multiplicative (Vec ι)) (hq : ∀ g k, q (g*k) = q g * onRow g (q k)) :
    ∃! w, ∀ g, q g = onRow g w * w⁻¹ := by
  let a : G₂ ι → Vec ι := fun g => (q g).toAdd
  have ha (g k : G₂ ι) : a (g*k) = a g + act (twist g) (a k) :=
    congrArg toAdd (hq g k)
  obtain ⟨w,hw⟩ := dual_principal hd ha
  have h (g : G₂ ι) : q g = onRow g (ofAdd w) * (ofAdd w)⁻¹ := by
    apply toAdd.injective
    exact (hw g).trans (sub_eq_add_neg _ _)
  refine ⟨ofAdd w, h, ?_⟩
  intro v hv
  apply mul_inv_eq_one.mp
  apply row_fixed hd
  intro g
  have hmul : onRow g (v * (ofAdd w)⁻¹) = onRow g v * (onRow g (ofAdd w))⁻¹ := by
    apply toAdd.injective
    change act (twist g) (v.toAdd + -w) = act (twist g) v.toAdd + -act (twist g) w
    rw [act_add]
    simp only [act, Matrix.mulVec_neg]
  rw [hmul, ← eq_mul_inv_iff_mul_eq.mp (hv g), ← eq_mul_inv_iff_mul_eq.mp (h g),
    _root_.mul_inv_rev]
  simp [mul_assoc, mul_comm]

/-- In the normalization calculation, the displacement modulo the image of
the commutator map admits a unique conjugating vector in the two summands. -/
theorem block_principal (hd : 4 ≤ Fintype.card ι)
    (q : G₂ ι → (ι → C) × Multiplicative (Vec ι))
    (hq : ∀ g k, q (g*k) = q g * (tensor hC g (q k).1, onRow g (q k).2)) :
    ∃! p : (ι → C) × Multiplicative (Vec ι),
      ∀ g, q g = (tensor hC g p.1, onRow g p.2) * p⁻¹ := by
  have hc : Cross hC (fun g => (q g).1) := fun g k => congrArg Prod.fst (hq g k)
  obtain ⟨v,hv⟩ := hc.principal hd
  obtain ⟨w,hw,hu⟩ := row_crossed hd (fun g => (q g).2)
    (fun g k => congrArg Prod.snd (hq g k))
  refine ⟨(v,w), fun g => Prod.ext (hv g) (hw g), ?_⟩
  intro p hp
  apply Prod.ext
  · exact Cross.unique hd (fun g => congrArg Prod.fst (hp g)) hv
  · exact hu p.2 (fun g => congrArg Prod.snd (hp g))

end Tower.Linear
