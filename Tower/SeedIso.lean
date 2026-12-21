import Tower.SeedIsoSurj

/-!
# Identification of the initial automorphism group

The action of the total group on U × P exhausts all automorphisms.
The equivalence preserves both the action on the center and the
distinguished embedding of the binary module. It therefore supplies
the exact initial isomorphism for the recurrence in the marked model.
-/
noncomputable section
namespace Tower.SeedIso
open Start Construction Cohom Linear Multiplicative Natural Subgroup

theorem snd_exists (g : Γ) : ∃ m : XGroup, ∀ p, PGroup.autEquiv m p = (g (inc p)).2 := by
  let f := (MonoidHom.snd U PGroup).comp (g.toMonoidHom.comp (MonoidHom.inr U PGroup))
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro p hp
    have h : g (inc p) ∈ center Hseed := (central _).mpr (Or.inl hp)
    have hc : g.symm (g (inc p)) ∈ center Hseed := (centerCongr g.symm ⟨_,h⟩).property
    rw [g.symm_apply_apply] at hc
    rcases (central _).mp hc with h1|h1
    · exact h1
    · change p = PGroup.z at h1
      subst p
      have hz : g (inc PGroup.z) = inc PGroup.z := by
        change g (1,PGroup.z) = (1,PGroup.z)
        rw [← C_b, ← C_action, Start.fixes]
      exact (PGroup.involution.1 ((congrArg Prod.snd hz.symm).trans hp)).elim
  let a : MulAut PGroup := MulEquiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩
  exact ⟨PGroup.autEquiv.symm a, fun p => DFunLike.congr_fun (PGroup.autEquiv.apply_symm_apply a) p⟩

theorem ext_seed {a g : Γ} (hc : σ a = σ g) (hp : ∀ p, a (inc p) = g (inc p)) : a = g := by
  apply MulEquiv.ext
  intro h
  have he : h = inc h.2 * C (hor h.1) := by
    change h = (1*h.1,h.2*zz 0)
    rw [zz_zero,mul_one,one_mul]
  rw [he,map_mul,map_mul,hp,← C_action,← C_action,hc]

theorem realize_surj : Function.Surjective realize := by
  intro g
  obtain ⟨a,ha⟩ := parabolic_exists _ (Start.fixes g)
  obtain ⟨m,hm⟩ := snd_exists g
  let f := (MonoidHom.fst U PGroup).comp (g.toMonoidHom.comp (MonoidHom.inr U PGroup))
  obtain ⟨v,hv⟩ := eval_exists (f.comp (PGroup.autEquiv m).symm.toMonoidHom)
  let t : T := ⟨⟨v,m⟩,a⟩
  refine ⟨t,ext_seed ((realize_action t).trans ha) ?_⟩
  intro p
  change run t (inc p) = _
  rw [run_inc]
  change (eval v (PGroup.autEquiv m p), PGroup.autEquiv m p) = _
  rw [hv, MonoidHom.comp_apply]
  refine Prod.ext ?_ (hm p)
  change f ((PGroup.autEquiv m).symm (PGroup.autEquiv m p)) = f p
  rw [MulEquiv.symm_apply_apply]


theorem ev_mask (p : PGroup) (s : F) :
    (ev p (mask s z)).toAdd = if parity (inc p) then s else 0 := by
  rcases binary s with rfl|rfl
  · simp [mask]
  rw [show mask 1 z = z by simp [mask]]
  apply zz_inj
  apply mul_left_cancel (a := p)
  change p * zz (value p z).toAdd = _
  rw [← eval_eq]
  have hh : Start.twist b (inc p) = (1, PGroup.autEquiv XGroup.z p) :=
    DFunLike.congr_fun Start.i_b (inc p)
  unfold Start.twist at hh
  rw [C_b] at hh
  cases hp : parity (inc p) <;> rw [hp] at hh
  · rw [ite_eq_right (by decide : false ≠ true), zz_zero, mul_one]
    exact congrArg Prod.snd hh.symm
  · rw [ite_eq_left rfl, zz_one, mem_center_iff.mp ((PGroup.mem_center _).mpr (Or.inr rfl)) p]
    exact congrArg Prod.snd hh.symm

theorem eval_mask (v : V I) (p : PGroup) :
    eval (fun j => mask (v.toAdd.1 j) z) p =
      if parity (inc p) then ofAdd v.toAdd.1 else 1 := by
  apply toAdd.injective
  funext j
  change (ev p (mask (v.toAdd.1 j) z)).toAdd = _
  rw [ev_mask]
  cases parity (inc p) <;> rfl

theorem realize_i (v : V I) : realize (Marked.i d₀ z v) = Start.i v := by
  apply ext_seed
  · rw [realize_action, Marked.i_trivial, i_trivial]
  intro p
  change run (Marked.i d₀ z v) (inc p) = Start.twist v (inc p)
  rw [run_inc]
  unfold vecAct
  rw [Marked.i_vec, Marked.i_mid]
  have hy : PGroup.autEquiv (d₀.j (mask v.toAdd.2 z)) p =
      p * zz (if parity (inc p) then v.toAdd.2 else 0) := by
    rw [← ev_mask]
    exact eval_eq p _
  rw [hy]
  dsimp only
  rw [map_mul,eval_zz,mul_one,eval_mask]
  unfold Start.twist
  cases parity (inc p)
  · rw [ite_eq_right (by decide : false ≠ true), ite_eq_right (by decide : false ≠ true),
        ite_eq_right (by decide : false ≠ true), zz_zero, mul_one]
    rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, mem_center_iff.mp (zz_center _) p]
    change (ofAdd v.toAdd.1, zz v.toAdd.2*p) =
      (ofAdd v.toAdd.1 * 1, zz v.toAdd.2*p)
    rw [mul_one]

/-- The initial identification in the direction from Γ to the group built
from the marked pair (X,D). -/
def iso : Γ ≃* T := (MulEquiv.ofBijective realize ⟨realize_inj, realize_surj⟩).symm

theorem iso_action (g : Γ) : Natural.onTotal I d₀ (iso g) = σ g := by
  rw [← realize_action]
  exact congrArg σ (iso.symm_apply_apply g)

theorem iso_i (v : V I) : iso (Start.i v) = Marked.i d₀ z v :=
  by
    rw [← realize_i]
    exact iso.apply_symm_apply _

theorem iso_i_coords (u : Vec I) (s : F) :
    iso (Start.i (ofAdd (u,s))) =
      (⟨⟨fun j => mask (u j) z, d₀.j (mask s z)⟩,1⟩ : T) := iso_i _


/-- The initial block now has the same form as an arbitrary marked total group. -/
def block : Iteration.Block 0 where
  Γ := T
  σ := Natural.onTotal I d₀
  input := Marked.input d₀ z 4 d_inj d_nonzero d_center d_comm (by decide) le_rfl
  linear := mat d₀
  inj := mat_injective d₀

def initialIso : Start.block.H ≃* block.H := by
  change Graph.H 4 σ ≃* Graph.H 4 (Natural.onTotal I d₀)
  apply SemidirectProduct.congr (MulEquiv.refl _) iso
  intro g
  apply MulEquiv.ext
  intro v
  funext j
  change σ g (v j) = Natural.onTotal I d₀ (iso g) (v j)
  rw [iso_action]

/-- Initialization of the recurrence, with the marked pair (X,D) in the
first term and the genuine group U × P as the variable starting factor. -/
def init : F4 Hseed ≃* block.H := Start.init.trans initialIso

end Tower.SeedIso
