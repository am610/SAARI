import Saari.Definitions
import Saari.Conservation
import Saari.DimensionZero
import Saari.Collinear
import Saari.AlgebraicPillars
import Saari.MassStrata
import Saari.SurfaceAndRankOne
import Saari.JetFlow
import Saari.Spine
import Saari.EqualMassTheorem

/-!
# Saari's Conjecture for Four Equal Masses in the Plane (`0 sorry`, `0 axiom`)

Root module of the Lean 4 companion to `saari_equal_mass.tex`. The headline result is

  `Saari.saari_planar_four_equal_mass : SaariPlanarFourEqualMass`  (`Saari/EqualMassTheorem.lean`),

proved with no hypothesis: every collision-free planar Newtonian four-body solution with four equal
positive masses and constant moment of inertia about the center of mass, on any open time interval,
is a relative equilibrium there.

## The equal-mass proof

- `Saari.EqualMassTheorem`: final assembly (`equalMassExclusions`, `equalMassPositiveDimClosure`,
  `saari_planar_four_equal_mass`).
- `Saari.EqualMassDimBound`: Unconditional equal-mass velocity-fiber bound
  `sqDistZariskiDim a b z ≤ 3` (`equal_mass_sqDistZariskiDim_le_three`, the former hypothesis
  `EqualMassPositiveDimClosure.dim_le_three`) via the inertia hyperplane, the fraction-free planar
  Gram cubic (`planarGramClearedMvPoly6`, `irreducible_gramMonicPoly`) and the quadratic-tower
  potential-clearing polynomial (`potentialClearingMvPoly6`); the three-field interface
  `EqualMassExclusions` and `saari_planar_four_equal_mass_of_exclusions`.
- `Saari.EqualMassHaar` (`namespace Saari.EqualMass`): Haar coordinates, global square potential
  minimum `4√2 + 2 ≤ U` (`unit_inertia_four_equal_U_ge_square`), unit-inertia rectangle family
  (`exists_nonsquare_unitRect_of_gt_square_potential`), projective Nullstellensatz minor
  elimination, and rectangle velocity reductions for the `d = 3` exclusion.
- `Saari.EqualMassJetFlow` (`namespace Saari.EqualMass`): unit-mass 17-variable rotating-frame
  polynomial jet flow (`unit_inertia_lifts_to_jetFlow17`), Lie-derivative tower
  (`aeval_jetInertiaDeriv_eq_zero`) and velocity-homogenized systems (`homogJetPoly`,
  `homogJetPoly_zero_dichotomy`) for the `d = 3` exclusion.
- `Saari.EqualMassDimThree` and `Saari/EqualMassDimThree/*.lean` (`namespace Saari.EqualMass`):
  exclusion of dimension three (`equal_mass_no_dim_three`): rectangle flow and its exact
  elimination certificates, absolute irreducibility of the potential-level pencil, and the
  430 × 430 determinant certificate.
- `Saari/EqualMassDimOne/*.lean` (`namespace Saari.EqualMass`): the algebraic core of the
  dimension-one exclusion over an arbitrary algebraically closed field
  (`FiniteInertialLaurentModel.no_three_or_more_zeros`), including the exact march certificates
  for the two triangular profiles.
- `Saari/EqualMassDimOne/Interface/*.lean`: passage from a trajectory with a one-dimensional
  squared-distance closure to a Laurent model, and `equal_mass_no_dim_one`.
- `Saari.EqualMassDimTwo` and `Saari/EqualMassDimTwo/*.lean` (`namespace Saari.EqualMass`):
  exclusion of dimension two (`equal_mass_no_dim_two`).

## Supporting modules (shared with the all-masses reduction)

- `Saari.Definitions`: Audited Euclidean `Plane = ℝ²` and Complex `ℂ` definitions of local `(a, b)`
  and global (`t ∈ ℝ`) Newtonian `n`-body solutions, constant moment of inertia about the center of
  mass, uniform `SO(2)` relative equilibrium (with `ω ≠ 0` and linear center-of-mass motion in the
  global formulation), `iteratedDeriv` single-instant inertia-jet predicates
  (`SaariUniformJetCutoffFourBody`), and `saariConjecturePlanar_iff_complex`.
- `Saari.Conservation`: Force antisymmetry, unit-gravity scaling (`unit_gravity_reduction`),
  spatiotemporal & mass similarity scaling (`similarity_reduction`), center-of-mass reduction,
  angular momentum and energy conservation, Euler homogeneity, Lagrange–Jacobi identity,
  constant-inertia virial & phase-space bounds (`constant_inertia_phase_bounds`), genuine
  `HasDerivAt` links for `U'` and `U''` (`constant_inertia_potential_derivs_zero`), Sundman
  inequality `L² ≤ 2 I T`, `J = K` relative-equilibrium rigidity, central-configuration equation
  for local relative equilibria (`relativeEquilibrium_is_central_configuration`), `K = I U² ≥ 54`
  for four unit masses with `G = 1`, and global `t ∈ ℝ` gluing (`saariConjecturePlanar_imp_global`).
- `Saari.DimensionZero`: Weighted single-body and pairwise Lagrange identities and the complete
  trig-free proof of dimension-zero mutual-distance rigidity (`relativeEquilibrium_of_constant_distances`)
  for all `n ≥ 2` and all positive masses `mᵢ > 0`.
- `Saari.Collinear`: Unconditional global collinear Saari rigidity theorem (`saari_collinear_global`,
  Diacu–Pérez-Chavela–Santoprete 2005) for all `n ≥ 2` and all positive masses `mᵢ > 0`.
- `Saari.AlgebraicPillars`: Planar 4-body Gram odd-cubic decomposition and square obstruction,
  unit-mass square central configuration, 4th-order `HasDerivAt` bridge and end-to-end trajectory
  rigidity (`constant_inertia_through_square_is_relative_equilibrium`), symplectic 2D isotropicity,
  full 14-vertex 7-point circular-plane double-cover equal-mass forcing
  (`seven_point_divisor_forces_equal_masses`), equal-mass `d = 1` coincident-center index bound and
  4th-order sign contradiction (`equal_mass_curve_r4_contradiction_from_indices`), and
  finite-triangle clearing identities and complex-equation cubic-root exclusion
  (`finite_triangle_cubic_root_exclusion_complex`).
- `Saari.MassStrata`: General `n`-body weighted Jensen bound (`weighted_jensen_K_lower_bound`),
  certified `16 < C` physical center bound across the entire 256-box near-equal domain
  (`near_equal_box_center_gt_16`), body-label permutation symmetry (`newtonian_perm_reduction`),
  exhaustive five-stratum positive-mass classification (`four_body_mass_strata_exhaustion`),
  two-orientation pole-cancellation obstruction (`two_orientation_pole_cancellation_obstruction`),
  equal-mass slow-pair triple-mass forcing (`distinct_partitions_equal_slow_pairs_force_triple`),
  and distinct-mass three-partition tie ordering and search-window bounds
  (`partition_pairVal_product_strict_anti`, `doubly_oriented_partition_must_be_outer`,
  `balanced_tie_window_bounds`).
- `Saari.SurfaceAndRankOne`: Equal-mass `d = 2` antipodal crossing-square non-cancellation
  (`antipodal_crossing_squares_and_reciprocals`), external relative force-potential identity
  (`surface_crossing_force_potential_identity`), half-harmonic `(3/8)λ³` vs `(3/4)λ³` radial-operator
  contradiction (`equal_mass_surface_half_harmonic_contradiction`), and persistent rank-one static
  torque vanishing, collinear residual force reduction, Euler–virial identity, and strict `(λ, p)`
  determinant positivity (`rank_one_residual_forces_collinear`, `rank_one_virial_and_rel_accel`,
  `rank_one_determinant_pos`).
- `Saari.JetFlow`: Explicit 17-variable rotating-frame polynomial vector field (`jetFlow17MvPoly`,
  degree `≤ 5`) and quadratic inertia observable (`jetInertia17MvPoly`, degree `≤ 2`), smooth
  lifting of collision-free Newtonian four-body trajectories (`newtonian_lifts_to_jetFlow17`),
  unconditional autonomous polynomial-ODE equilibrium uniqueness (`polyFlow_const_of_equilibrium`),
  and reduction of `upper_jet_stabilization` to non-singular points in Binyamini's Corollary 1
  (`upper_jet_stabilization_of_nonSingular_binyamini17`, `2^18 * 81^17`).
- `Saari.Spine`: Canonical complex Zariski squared-distance vanishing ideal (`sqDistVanishingIdeal`),
  Krull dimension (`sqDistZariskiDim`), similarity and body-permutation invariance
  (`sqDistZariskiDim_similarity_eq`, `sqDistZariskiDim_perm_eq`), unconditional Nullstellensatz
  dimension-zero bridge (`sqDistZariskiDim_le_zero_imp_constant_distances`), normalized (`G = 1,
  I = 1, c = 0`) and canonical five-stratum top-level reductions
  (`saari_planar_four_equal_mass_of_positive_dim`, `saari_planar_four_body_of_positive_dim`,
  `saari_planar_four_body_of_stratified_closure`, `saari_planar_four_body_global_of_stratified_closure`),
  and the Uniform Derivative-Test Corollary (`saari_uniform_jet_cutoff_of_positive_dim`,
  `saari_uniform_jet_cutoff_of_binyamini17`,
  `saari_uniform_jet_cutoff_of_stratified_nonSingular_binyamini17`).

Every module above is in the import closure of `Saari.EqualMassTheorem`. The all-masses statements
of `Saari.Spine` (and the mass-stratum material of `Saari.MassStrata` that feeds them) are
reductions conditional on explicit hypothesis structures (`FourBodyPositiveDimClosure`,
`StratifiedFourBodyPositiveDimClosure`); they are not part of the equal-mass result.
-/
