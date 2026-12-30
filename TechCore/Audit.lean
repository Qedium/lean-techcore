import TechCore


-- ============================================================================
-- Axiom Verification (must depend only on propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms PureNSA.Q.archimedean
#print axioms PureNSA.R.archimedean
#print axioms PureNSA.R.ofBisection_bounds
#print axioms PureNSA.Ultrafilter.zorn_subset
#print axioms PureNSA.Ultrafilter.U_ultra
#print axioms PureNSA.hypNatEquiv_refl
#print axioms PureNSA.hypNatEquiv_symm
#print axioms PureNSA.hypNatEquiv_trans
#print axioms PureNSA.Hypernat.omega_isInfinite
#print axioms PureNSA.Ultrafilter.exists_nonprincipal_ultrafilter
#print axioms PureNSA.Ultrafilter.U_isFilter
#print axioms PureNSA.Ultrafilter.U_cofinite
#print axioms PureNSA.Ultrafilter.U_not_singleton
#print axioms PureNSA.Hyperreal.eps_pos
#print axioms PureNSA.Hyperreal.eps_lt_ofReal
#print axioms PureNSA.Hyperreal.standardPart_exists
#print axioms PureNSA.Hyperreal.st_add
#print axioms PureNSA.Hyperreal.st_mul
#print axioms PureNSA.Hyperreal.st_ofReal
#print axioms PureNSA.Hyperreal.nsaContinuousAt_comp
#print axioms PureNSA.Hyperreal.nsaContinuousAt_mul
#print axioms PureNSA.Hyperreal.hasNSADerivAt_sq
#print axioms PureNSA.Hyperreal.hasNSADerivAt_mul

-- Part 7–11 Core Theorem Axiom Verification
#print axioms PureNSA.Hyperreal.st_inv
#print axioms PureNSA.Hyperreal.st_div
#print axioms PureNSA.R.exists_lub
#print axioms PureNSA.R.monotone_bounded_converges
#print axioms PureNSA.R.nested_intervals
#print axioms PureNSA.Hyperreal.nsaSeqLim_unique
#print axioms PureNSA.Hyperreal.nsaSeqLim_add
#print axioms PureNSA.Hyperreal.nsaSeqLim_mul
#print axioms PureNSA.Hyperreal.nsaSeqLim_iff_seqLim
#print axioms PureNSA.Hyperreal.nsa_ivt
#print axioms PureNSA.Hyperreal.nsa_evt
#print axioms PureNSA.Hyperreal.nsa_evt_min
#print axioms PureNSA.Hyperreal.hasNSADerivAt_const
#print axioms PureNSA.Hyperreal.hasNSADerivAt_id
#print axioms PureNSA.Hyperreal.hasNSADerivAt_add
#print axioms PureNSA.Hyperreal.hasNSADerivAt_smul
#print axioms PureNSA.Hyperreal.hasNSADerivAt_pow
#print axioms PureNSA.Hyperreal.hasNSADerivAt_div
#print axioms PureNSA.Hyperreal.hasNSADerivAt_comp
#print axioms PureNSA.Hyperreal.fermat_interior_extremum
#print axioms PureNSA.Hyperreal.nsa_rolle
#print axioms PureNSA.Hyperreal.nsa_mvt
#print axioms PureNSA.Hyperreal.deriv_pos_mono
#print axioms PureNSA.Hyperreal.nsaIntegral_add
#print axioms PureNSA.Hyperreal.nsaIntegral_smul
#print axioms PureNSA.Hyperreal.nsaIntegral_const
#print axioms PureNSA.Hyperreal.nsa_uniform_cont_of_cont
#print axioms PureNSA.Hyperreal.nsa_ftc

-- v0.2.0 Automation Tactics, Undergraduate Core & Full Nonstandard Analysis Suite
#print axioms TechCore.Tactic.RExpr.eq_of_normalize_eq
#print axioms TechCore.Tactic.Examples.ring_r_cube_expand
#print axioms TechCore.Tactic.Examples.linarith_r_weighted
#print axioms TechCore.Tactic.Examples.norm_num_r_half
#print axioms TechCore.Tactic.Examples.positivity_r_sq_add_one
#print axioms PureNSA.ClassicalBridge.classicalContinuousAt_iff_nsaContinuousAt
#print axioms PureNSA.ClassicalBridge.hasClassicalDerivAt_iff_nsaDiffAt
#print axioms TechCore.Algebra.mul_inv_rev
#print axioms TechCore.Algebra.GroupHom.injective_iff_ker_trivial
#print axioms TechCore.LinearAlgebra.Mat2.det_mul
#print axioms TechCore.LinearAlgebra.Mat2.mul_inv_of_det_ne_zero
#print axioms TechCore.NumberTheory.bezout
#print axioms TechCore.NumberTheory.infinitely_many_primes
#print axioms TechCore.Topology.metricContinuous_iff_openPreimage
#print axioms TechCore.Topology.real_isComplete
#print axioms TechCore.Probability.FinProbSpace.bayes_theorem
#print axioms TechCore.Probability.FinProbSpace.markov_ineq
#print axioms PureNSA.InternalTransfer.overspill_nat
#print axioms PureNSA.InternalTransfer.underspill_nat
#print axioms PureNSA.InternalTransfer.robinson_sequential_lemma
#print axioms PureNSA.Topology.isOpen_iff_monad_subset
#print axioms PureNSA.Topology.robinson_compact_interval
#print axioms PureNSA.Topology.nsa_bolzano_weierstrass
#print axioms PureNSA.SContinuity.shadow_continuousAt
#print axioms PureNSA.SContinuity.nsaSeriesConverges_cauchy_iff
#print axioms PureNSA.Loeb.loebPreMeasure_add_disjoint
#print axioms TechCore.Tactic.Examples.ring_hyp_cube_expand
#print axioms TechCore.Tactic.Examples.ring_r_pow_succ
#print axioms TechCore.Tactic.Examples.ring_r_div_const_add
#print axioms TechCore.Tactic.Examples.ring_nf_r_hyp
#print axioms TechCore.Tactic.Examples.field_simp_r_sq_add_one
#print axioms TechCore.Tactic.Examples.field_simp_hyp_add_frac
