import Tower.Stabilizer
import Tower.Commutant
/-!
# The homomorphism from the next structured group to the automorphism group

The four component homomorphisms are the four rows of the table in Lemma 6.
All the compatibility identities are verified in the group of automorphisms.
-/
noncomputable section
namespace Tower.Model
open Shear Cohom Linear Construction Variable
open SemidirectProduct
variable {n : ℕ} {B G : Type} [CommGroup B] [Group G] {σ : G →* MulAut B}
variable (D : Data (diagonal n σ) σ) (hB : ∀ x : B, x*x = 1)
abbrev Target (n : ℕ) (σ : G →* MulAut B) := MulAut (Graph.H n σ)

def row (σ : G →* MulAut B) (hB : ∀ x : B, x*x = 1) :
    W (Fin n) →* rows (diagonal n σ) σ where
  toFun w := ⟨{ toFun := dot w.toAdd
                map_one' := dot_one _
                map_mul' := dot_mul _ }, fun g v => (dot_natural (σ g).toMonoidHom w.toAdd v).symm⟩
  map_one' := Subtype.ext (MonoidHom.ext fun x => dot_zero x)
  map_mul' w v := Subtype.ext (MonoidHom.ext fun x => dot_add hB w.toAdd v.toAdd x)

def pack (i : B →* G) :
    (Fin n → T σ i) →* cocycles (diagonal n σ) i where
  toFun x := ⟨fun g j => (x j).val g,fun g h => funext fun j => (x j).property.1 g h,
    fun v => funext fun j => (x j).property.2 v⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def unpack {i : B →* G} (q : cocycles (diagonal n σ) i) : Fin n → T σ i :=
  fun j => ⟨fun g => q.val g j,fun g h => congrFun (q.property.1 g h) j,
    fun v => congrFun (q.property.2 v) j⟩

def S : W (Fin n) →* Target n σ := (s D).comp (row σ hB)
def R : (Fin n → T σ D.i) →* Target n σ := (t (diagonal n σ) D.i).comp (pack D.i)

def middle (i : B →* G) : L i →* MulAut B where
  toFun p := p.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem middle_compat (p : L D.i) (g : G) (x : Fin n → B) :
    diagonal n (middle D.i) p (diagonal n σ g x) =
      diagonal n σ (p.val.2 g) (diagonal n (middle D.i) p x) :=
  funext fun j => equivariant D p g (x j)

def U : L D.i →* Target n σ where
  toFun p := Shear.lift (diagonal n σ) (diagonal n (middle D.i) p) p.val.2 (middle_compat D p)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem matrix_compat (k : G₂ (Fin n)) (g : G) (x : Fin n → B) :
    tensor hB k (diagonal n σ g x) = diagonal n σ ((1 : MulAut G) g) (tensor hB k x) :=
  (tensor_natural hB hB (σ g).toMonoidHom k x).symm

def K (σ : G →* MulAut B) (hB : ∀ x : B, x*x = 1) : G₂ (Fin n) →* Target n σ where
  toFun k := Shear.lift (diagonal n σ) (tensor hB k) 1 (matrix_compat hB k)
  map_one' := by
    apply MulEquiv.ext
    intro x
    exact SemidirectProduct.ext (DFunLike.congr_fun (map_one (tensor hB)) x.left) rfl
  map_mul' k k' := by
    apply MulEquiv.ext
    intro x
    exact SemidirectProduct.ext (DFunLike.congr_fun (map_mul (tensor hB) k k') x.left) rfl

theorem ks (k : G₂ (Fin n)) (w : W (Fin n)) :
    K σ hB k * S D hB w * (K σ hB k)⁻¹ = S D hB (dual _ k w) := by
  refine lift_s D _ _ (matrix_compat hB k) _ _ ?_
  intro x
  change D.i (dot w.toAdd x) = D.i (dot (act (twist k) w.toAdd) (tensor hB k x))
  rw [dot_invariant]

theorem ur (p : L D.i) (x : Fin n → T σ D.i) :
    U D p * R D x * (U D p)⁻¹ = R D (baseAct (Fin n) (datum D hB) p x) := by
  refine lift_t D _ _ (middle_compat D p) _ _ ?_
  intro g
  funext j
  change p.val.1 ((x j).val g) = p.val.1 ((x j).val (p.val.2.symm (p.val.2 g)))
  rw [MulEquiv.symm_apply_apply]

def ev (i : B →* G) (σ : G →* MulAut B) (g : G) : T σ i →* B where
  toFun q := q.val g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem kr (k : G₂ (Fin n)) (x : Fin n → T σ D.i) :
    K σ hB k * R D x * (K σ hB k)⁻¹ = R D (tensor (datum D hB).exp k x) := by
  refine lift_t D _ _ (matrix_compat hB k) _ _ ?_
  intro g
  exact (tensor_natural (datum D hB).exp hB (ev D.i σ g) k x).symm

theorem sr (w : W (Fin n)) (x : Fin n → T σ D.i) :
    S D hB w * R D x * (S D hB w)⁻¹ = R D x * U D (mark D (dot w.toAdd x)) := by
  have e : contract (row σ hB w) (pack D.i x) = dot w.toAdd x :=
    Subtype.ext (funext fun g => (dot_natural (ev D.i σ g) w.toAdd x).symm)
  have hh := conjugate D (row σ hB w) (pack D.i x)
  rw [e] at hh
  exact hh

theorem us (p : L D.i) (w : W (Fin n)) : U D p * S D hB w = S D hB w * U D p := by
  apply mul_inv_eq_iff_eq_mul.mp
  refine lift_s D _ _ (middle_compat D p) _ _ ?_
  intro x
  rw [p.property]
  exact congrArg D.i (dot_natural p.val.1.toMonoidHom w.toAdd x)

theorem ku (k : G₂ (Fin n)) (p : L D.i) : K σ hB k * U D p = U D p * K σ hB k := by
  apply MulEquiv.ext
  intro x
  exact SemidirectProduct.ext (tensor_natural hB hB p.val.1.toMonoidHom k x.left).symm rfl

def lower : Base (Fin n) (datum D hB) →* Target n σ :=
  SemidirectProduct.lift (R D) (U D) fun p => MonoidHom.ext fun x => (ur D hB p x).symm

def upper : Parabolic (Fin n) →* Target n σ :=
  SemidirectProduct.lift (S D hB) (K σ hB) fun k => MonoidHom.ext fun w => (ks D hB k w).symm

theorem compat_lower (p : Parabolic (Fin n)) (x : Base (Fin n) (datum D hB)) :
    lower D hB (Construction.action (datum D hB) p x) =
      upper D hB p * lower D hB x * (upper D hB p)⁻¹ := by
  change R D (tensor (datum D hB).exp p.right x.left) *
    U D (mark D (dot p.left.toAdd (tensor (datum D hB).exp p.right x.left)) * x.right) =
    (S D hB p.left * K σ hB p.right) * (R D x.left * U D x.right) *
      (S D hB p.left * K σ hB p.right)⁻¹
  rw [map_mul, ← mul_assoc, ← sr D hB, ← kr D hB, mul_inv_rev]
  have hu := us D hB x.right p.left
  have hk := ku D hB p.right x.right
  have hu' : U D x.right * (S D hB p.left)⁻¹ =
      (S D hB p.left)⁻¹ * U D x.right := (Commute.inv_right hu)
  have hk' : U D x.right * (K σ hB p.right)⁻¹ =
      (K σ hB p.right)⁻¹ * U D x.right := (Commute.inv_right hk.symm)
  simp only [mul_assoc,hu',hk',← mul_assoc (U D x.right) (K σ hB p.right)⁻¹]

def realize : Total (Fin n) (datum D hB) →* Target n σ :=
  SemidirectProduct.lift (lower D hB) (upper D hB)
    fun p => MonoidHom.ext fun x => compat_lower D hB p x

theorem unroll (x : Total (Fin n) (datum D hB)) :
    realize D hB x = R D x.left.left * U D x.left.right *
      (S D hB x.right.left * K σ hB x.right.right) := rfl

theorem upper_inr (p : Parabolic (Fin n)) (g : G) :
    upper D hB p (inr g) = inr g := by
  apply SemidirectProduct.ext
  · exact map_one (tensor hB p.right)
  · change D.i (dot p.left.toAdd (tensor hB p.right 1)) * g = g
    rw [map_one,dot_one,map_one,one_mul]

theorem lower_one (x : Total (Fin n) (datum D hB)) (h : realize D hB x = 1) :
    x.left = 1 := by
  have eq (g : G) : lower D hB x.left (inr g) = inr g := by
    have he := DFunLike.congr_fun h (inr g)
    change lower D hB x.left (upper D hB x.right (inr g)) = inr g at he
    rwa [upper_inr] at he
  have hp : x.left.right = 1 := L_ext D.inj
    (MulEquiv.ext fun g => congrArg SemidirectProduct.right (eq g))
  apply SemidirectProduct.ext _ hp
  funext j
  apply Subtype.ext
  funext g
  have he := eq g
  change (R D x.left.left * U D x.left.right) (inr g) = inr g at he
  rw [hp,map_one,mul_one] at he
  have he' := congrArg (fun z => z.left j) he
  change 1 * (x.left.left j).val g = 1 at he'
  exact (one_mul _).symm.trans he'

theorem in_range (x : Base (Fin n) (datum D hB)) (p : Parabolic (Fin n)) :
    lower D hB x * upper D hB p ∈ (realize D hB).range :=
  ⟨⟨x,p⟩,rfl⟩

section Concrete
variable {ι : Type} [DecidableEq ι] [Fintype ι] {τ : G →* MulAut (V ι)}
  (d : Input n τ)

theorem realize_inj : Function.Injective (realize d.data expV) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x h
  have hx := lower_one d.data expV x h
  apply SemidirectProduct.ext hx
  change lower d.data expV x.left * upper d.data expV x.right = 1 at h
  rw [hx,map_one,one_mul] at h
  have hm : tensor expV x.right.right = (1 : MulAut (Fin n → V ι)) :=
    MulEquiv.ext fun v => congrArg SemidirectProduct.left (DFunLike.congr_fun h (inl v))
  have hk : x.right.right = 1 := Commutant.matrix_inj (ι := ι) expV
    (hm.trans (map_one _).symm)
  apply SemidirectProduct.ext _ hk
  change S d.data expV x.right.left * K τ expV x.right.right = 1 at h
  rw [hk,map_one,mul_one] at h
  apply Multiplicative.toAdd.injective
  apply Commutant.row_inj (ι := ι)
  intro v
  have he := congrArg SemidirectProduct.right (DFunLike.congr_fun h (inl v))
  change d.data.i (dot x.right.left.toAdd v) * 1 = 1 at he
  change dot x.right.left.toAdd v = dot 0 v
  rw [dot_zero]
  exact d.data.inj (by rw [mul_one] at he; rw [he,map_one])

theorem coordinates {a : MulAut (Fin n → V ι)} {η : MulAut G}
    (he : ∀ g x, a (diagonal n τ g x) = diagonal n τ (η g) (a x))
    (hη : ∀ g, η g ∈ d.data.i.range ↔ g ∈ d.data.i.range) :
    ∃ p : L d.data.i, ∃ k : G₂ (Fin n),
      Shear.lift (diagonal n τ) a η he = U d.data p * K τ expV k := by
  obtain ⟨p,hp⟩ := (restrictEquiv d.data.inj).surjective ⟨η,hη⟩
  have hz : p.val.2 = η := congrArg Subtype.val hp
  let l := diagonal n (middle d.data.i) p
  have hh : ∀ g x, l (diagonal n τ g x) = diagonal n τ (η g) (l x) := by
    rw [← hz]
    exact middle_compat d.data p
  have hc : ∀ g x, (a.trans l.symm) (diagonal n τ g x) =
      diagonal n τ g ((a.trans l.symm) x) := by
    intro g x
    apply l.injective
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, he, hh]
  obtain ⟨k,hk⟩ := Commutant.matrix_exists d expV _ hc
  refine ⟨p,k,?_⟩
  apply MulEquiv.ext
  intro x
  refine SemidirectProduct.ext ?_ (DFunLike.congr_fun hz.symm x.right)
  change a x.left = l (tensor expV k x.left)
  rw [← hk,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]

theorem realize_surj [Finite G] : Function.Surjective (realize d.data expV) := by
  intro α
  obtain ⟨w,a,η,ha,q,hη,h⟩ := d.exhaust_stabilizer α
  obtain ⟨p,k,he⟩ := coordinates d ha hη
  obtain ⟨l,hl⟩ := Commutant.row_exists d w
  let u : W (Fin n) := Multiplicative.ofAdd l
  have hw : w = row τ expV u := Subtype.ext (MonoidHom.ext hl)
  have hk : Shear.lift (diagonal n τ) a η ha ∈ (realize d.data expV).range := by
    rw [he]
    have hh := in_range d.data expV (inr p) (inr k)
    change R d.data 1 * U d.data p * (S d.data expV 1 * K τ expV k) ∈ _ at hh
    rwa [map_one,map_one,one_mul,one_mul] at hh
  have hs : s d.data w ∈ (realize d.data expV).range := by
    rw [hw]
    have hh := in_range d.data expV 1 (inl u)
    rw [map_one,one_mul] at hh
    change S d.data expV u * K τ expV 1 ∈ _ at hh
    rwa [map_one,mul_one] at hh
  have ht : t (diagonal n τ) d.data.i q ∈ (realize d.data expV).range := by
    have hh := in_range d.data expV (inl (unpack q)) 1
    rw [map_one,mul_one] at hh
    change R d.data (unpack q) * U d.data 1 ∈ _ at hh
    rw [map_one,mul_one] at hh
    exact hh
  change α ∈ (realize d.data expV).range
  rw [h]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hs hk) ht

/-- The group isomorphism of Lemma 6, including the exhaustion argument. -/
def fullAut [Finite G] :
    Total (Fin n) (datum d.data expV) ≃* MulAut (Graph.H n τ) :=
  MulEquiv.ofBijective (realize d.data expV) ⟨realize_inj d,realize_surj d⟩

end Concrete
end Tower.Model
end
