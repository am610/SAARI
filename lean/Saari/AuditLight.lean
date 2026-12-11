import Saari.Definitions
import Saari.Conservation
import Saari.DimensionZero
import Saari.Collinear
import Saari.AlgebraicPillars
import Saari.MassStrata
import Saari.SurfaceAndRankOne
import Saari.JetFlow
import Saari.Spine
import Saari.EqualMassDimBound
import Saari.EqualMassHaar

/-!
# Axiom audit, light subset

Same checks as `Saari/Audit.lean`, restricted to the modules that build in minutes with a few GB
of memory (the supporting modules, the equal-mass dimension bound and the Haar-coordinate module).
It does NOT cover the equal-mass theorem itself: the three exclusions need the certificate-heavy
modules. Used by hosted continuous integration:

    python3 scripts/audit_axioms.py --file Saari/AuditLight.lean

Not imported by the root module `Saari`.
-/

/-! ## Equal-mass modules that are light -/

#print axioms Saari.equal_mass_sqDistZariskiDim_le_three
#print axioms Saari.saari_planar_four_equal_mass_of_exclusions
#print axioms Saari.saari_planar_four_equal_mass_global_of_exclusions
#print axioms Saari.saari_planar_four_equal_mass_of_positive_dim
#print axioms Saari.EqualMassExclusions.toEqualMassPositiveDimClosure
#print axioms Saari.EqualMass.unit_inertia_four_equal_sqDistZariskiDim_le_three
#print axioms Saari.EqualMass.unit_inertia_four_equal_U_sq_ge_54
#print axioms Saari.EqualMass.irreducible_gramMonicPoly
#print axioms Saari.EqualMass.unit_inertia_four_equal_U_ge_square
#print axioms Saari.EqualMass.exists_nonsquare_unitRect_of_gt_square_potential

/-! ## Flagship theorems of the supporting modules -/

#print axioms Saari.saariConjecturePlanar_iff_complex
#print axioms Saari.constant_inertia_phase_bounds
#print axioms Saari.constant_inertia_potential_derivs_zero
#print axioms Saari.relativeEquilibrium_of_J_eq_K
#print axioms Saari.relativeEquilibrium_is_central_configuration
#print axioms Saari.similarity_reduction
#print axioms Saari.equal_mass_K_ge_54
#print axioms Saari.saariConjecturePlanar_imp_global
#print axioms Saari.relativeEquilibrium_of_constant_distances
#print axioms Saari.saari_collinear_local_of_globalC
#print axioms Saari.saari_collinear_global
#print axioms Saari.planarGram_square_obstruction
#print axioms Saari.square_jet_rigidity
#print axioms Saari.constant_inertia_through_square_is_relative_equilibrium
#print axioms Saari.surface_divisor_forces_equal_masses
#print axioms Saari.seven_point_divisor_forces_equal_masses
#print axioms Saari.equal_mass_curve_r4_contradiction_from_indices
#print axioms Saari.finite_triangle_cubic_root_exclusion_complex
#print axioms Saari.weighted_jensen_K_lower_bound
#print axioms Saari.near_equal_box_center_gt_16
#print axioms Saari.newtonian_perm_reduction
#print axioms Saari.four_body_mass_strata_exhaustion
#print axioms Saari.two_orientation_pole_cancellation_obstruction
#print axioms Saari.distinct_partitions_equal_slow_pairs_force_triple
#print axioms Saari.partition_pairVal_product_strict_anti
#print axioms Saari.doubly_oriented_partition_must_be_outer
#print axioms Saari.balanced_tie_window_bounds
#print axioms Saari.antipodal_crossing_squares_and_reciprocals
#print axioms Saari.surface_crossing_force_potential_identity
#print axioms Saari.equal_mass_surface_half_harmonic_contradiction
#print axioms Saari.rank_one_residual_forces_collinear
#print axioms Saari.rank_one_virial_and_rel_accel
#print axioms Saari.rank_one_determinant_pos
#print axioms Saari.jetFlow17MvPoly_totalDegree_le_five
#print axioms Saari.jetInertia17MvPoly_totalDegree_le_two
#print axioms Saari.newtonian_lifts_to_jetFlow17
#print axioms Saari.upper_jet_stabilization_of_binyamini17
#print axioms Saari.polyFlow_const_of_equilibrium
#print axioms Saari.upper_jet_stabilization_of_nonSingular_binyamini17
#print axioms Saari.sqDistZariskiDim_similarity_eq
#print axioms Saari.sqDistZariskiDim_perm_eq
#print axioms Saari.sqDistZariskiDim_le_zero_imp_constant_distances
-- conditional reductions (hypothesis structures as explicit arguments)
#print axioms Saari.saari_planar_four_equal_mass_global_of_positive_dim
#print axioms Saari.saari_planar_four_body_of_positive_dim
#print axioms Saari.saari_planar_four_body_global_of_positive_dim
#print axioms Saari.saari_uniform_jet_cutoff_of_positive_dim
#print axioms Saari.saari_uniform_jet_cutoff_of_binyamini17
#print axioms Saari.saari_planar_four_body_of_stratified_closure
#print axioms Saari.saari_planar_four_body_global_of_stratified_closure
#print axioms Saari.saari_uniform_jet_cutoff_of_stratified_nonSingular_binyamini17
