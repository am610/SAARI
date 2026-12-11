import Saari

/-!
# Axiom audit of the headline theorems

This module is NOT imported by the root module `Saari`. Elaborate it with

    lake env lean Saari/Audit.lean

(or run `python3 scripts/audit_axioms.py`, which also checks the output): every `#print axioms`
line below must report a subset of the three standard axioms `propext`, `Classical.choice`,
`Quot.sound`.

The list has three parts: the equal-mass theorem and the statements it is assembled from; the main
intermediate results of the three exclusions; and the flagship theorems of the supporting modules,
including the conditional all-masses reductions of `Saari/Spine.lean` (for those, the audit says
that the *reduction* is axiom-free; their hypotheses remain hypotheses).
-/

open Saari

/-! ## The equal-mass theorem and its assembly -/

#print axioms Saari.saari_planar_four_equal_mass
#print axioms Saari.equalMassPositiveDimClosure
#print axioms Saari.equalMassExclusions
#print axioms Saari.equal_mass_sqDistZariskiDim_le_three
#print axioms Saari.equal_mass_no_dim_one
#print axioms Saari.equal_mass_no_dim_two
#print axioms Saari.equal_mass_no_dim_three
#print axioms Saari.saari_planar_four_equal_mass_of_exclusions
#print axioms Saari.saari_planar_four_equal_mass_global_of_exclusions
#print axioms Saari.saari_planar_four_equal_mass_of_positive_dim
#print axioms Saari.EqualMassExclusions.toEqualMassPositiveDimClosure

/-- The statement proved is the one defined in `Saari/Definitions.lean`. -/
example : SaariPlanarFourEqualMass = (∀ (G m₀ : ℝ) (a b : ℝ) (q v : ℝ → Fin 4 → Plane),
    IsNewtonianSolution G (fun _ => m₀) a b q v →
    HasConstantMomentOfInertia (fun _ => m₀) a b q →
    IsRelativeEquilibrium (fun _ => m₀) a b q) := rfl

/-- The global-time form follows from the same exclusions. -/
example : SaariPlanarFourEqualMassGlobal :=
  saari_planar_four_equal_mass_global_of_exclusions equalMassExclusions

/-- The three exclusions are verbatim the fields of `EqualMassExclusions`. -/
example : EqualMassExclusions :=
  ⟨equal_mass_no_dim_one, equal_mass_no_dim_two, equal_mass_no_dim_three⟩

/-! ## Main intermediate results (`namespace Saari.EqualMass`) -/

-- dimension bound
#print axioms Saari.EqualMass.unit_inertia_four_equal_sqDistZariskiDim_le_three
#print axioms Saari.EqualMass.unit_inertia_four_equal_U_sq_ge_54
#print axioms Saari.EqualMass.irreducible_gramMonicPoly
-- dimension three
#print axioms Saari.EqualMass.no_dim_three
#print axioms Saari.EqualMass.unit_inertia_four_equal_U_ge_square
#print axioms Saari.EqualMass.exists_nonsquare_unitRect_of_gt_square_potential
#print axioms Saari.EqualMass.unit_inertia_lifts_to_jetFlow17
#print axioms Saari.EqualMass.irreducible_gKPoly
#print axioms Saari.EqualMass.irreducible_sliceBPencil
#print axioms Saari.EqualMass.Fast.m430C_det_ne_zero
#print axioms Saari.EqualMass.m430MatC_det_ne_zero
#print axioms Saari.EqualMass.no_projective_velocity_at_nonsquare_unitRect
#print axioms Saari.EqualMass.exists_distPoly_vanishing_on_traj_ne_zero_at_unitRect
-- dimension one
#print axioms Saari.EqualMass.FiniteInertialLaurentModel.no_three_or_more_zeros
#print axioms Saari.EqualMass.FiniteInertialLaurentModel.IsNontrueTriangle.false
#print axioms Saari.EqualMass.FiniteInertialLaurentModel.three_or_more_zeros_classification
#print axioms Saari.EqualMass.FiniteInertialLaurentModel.exists_nontrue_triangle_of_three_zeros
#print axioms Saari.EqualMass.FiniteInertialLaurentModel.no_three_or_more_zeros_of_links
#print axioms Saari.EqualMass.NodeRun.goldenElimLink
#print axioms Saari.EqualMass.NodeRun.golden_triJet_false
#print axioms Saari.EqualMass.LeanRun.indepElimLink
#print axioms Saari.EqualMass.LeanRun.indep_triJet_false
#print axioms Saari.EqualMass.exists_dimOneCurveModel
#print axioms Saari.EqualMass.exists_nontrue_triangle_of_dim_one
-- dimension two
#print axioms Saari.EqualMass.noThreeOrMoreZeros
#print axioms Saari.EqualMass.exists_dimTwoSurfaceModel
#print axioms Saari.EqualMass.DimTwoClosure.no_dim_two_of_dim_one
#print axioms Saari.EqualMass.DimTwoClosure.finiteShapeLocalExclusions
#print axioms Saari.EqualMass.DimTwoFourAdj.infiniteShapeLocalExclusions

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
