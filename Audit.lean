import FinitePeriods
import Tower

/-!
# The construction, statements and axioms

Run with lake env lean Audit.lean after lake build.
-/

open Tower

-- The concrete group, the action of the generator of C₄ and the four primes.
#print Affine.G₀
#print Affine.K₀
#print Affine.degrees
#print Start.Hseed
#print Start.U
#print PGroup.J
#check PGroup.J_order_four
#check PGroup.coords_mul
#check Affine.dihedral_presentation
#check Affine.metabelian
#check Affine.card_G₀

-- The full automorphism group at each stage and the unconditional conclusion.
#print Iteration.tower
#print Iteration.Diverges
#print Proof.divergence
#check Proof.recurrence
#check Proof.strict_orders
#check Proof.nonisomorphic
#print Iteration.rank
#check Proof.centers
#check Proof.center_exponent
set_option pp.funBinderTypes true in
#check Proof.embeds

-- The two counting recurrences and the logarithm of the order.
#check Proof.aux_recurrence
#check Proof.cardQ
#check Proof.order_recurrence
#check Proof.growth
#check Proof.log_order_bound
#check Proof.log_order_asymptotic
#check Compute.correct
#check Compute.first_orders
#check Compute.bit_lengths

-- Varying the four primes.
#check Family.multiplier
#check Family.divergence
#check Family.strict_orders
#check Family.centers
#check Family.affine_divergence
#check Family.same_tail

-- The direct limit under conjugation, its cardinality and its automorphisms.
#print Lag.Gω
#print Limit.Omega
#print Lag.canonical
#print Limit.step
#check Lag.first_limit
#check Lag.lag
#check Lag.continuum

-- Transitive axiom dependencies.
#print axioms Affine.card_G₀
#print axioms Affine.metabelian
#print axioms Proof.recurrence
#print axioms Proof.divergence
#print axioms Proof.strict_orders
#print axioms Proof.nonisomorphic
#print axioms Proof.centers
#print axioms Proof.center_exponent
#print axioms Proof.embeds
#print axioms Proof.growth
#print axioms Proof.log_order_bound
#print axioms Proof.log_order_asymptotic
#print axioms Compute.correct
#print axioms Compute.bit_lengths
#print axioms Family.divergence
#print axioms Family.multiplier
#print axioms Family.same_tail
#print axioms Lag.first_limit
#print axioms Lag.lag
#print axioms Lag.continuum

-- Conditional obstruction in Section 4 of the periodicity draft.
#print FromRestriction.RestrictionInputs
#check @FromRestriction.no_tower
#print axioms CoreDisplacement.Eplus_card
#print axioms CoreDisplacement.mem_core_iff
#print axioms CoreTower.Comparison.characteristic_tail
#print axioms CentralLift.cyclic_quotient_of_transfer
#print axioms CyclicDescent.strict
#print axioms Exchange.orbit
#print axioms TowerObstruction.impossible
#print axioms HighCenter.no_tower
#print axioms Derivations.card
#print axioms CoreDisplacement.K_nontrivial
#print axioms CoreDisplacement.complement_image
#print axioms KernelCounting.count
#print axioms FromRestriction.no_tower

-- The full finite-period theorem, in the concrete tower and for arbitrary cycles.
#check @no_nontrivial_finite_periods
#check @finite_automorphism_cycle
#print axioms no_nontrivial_finite_periods
#print axioms finite_automorphism_cycle
