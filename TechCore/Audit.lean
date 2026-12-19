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
