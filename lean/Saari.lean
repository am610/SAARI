import Saari.Definitions
import Saari.Conservation
import Saari.DimensionZero
import Saari.Collinear
import Saari.AlgebraicPillars
import Saari.JetFlow
import Saari.Spine

/-!
# Saari Planar Four-Body Formalization Suite (`0 sorry`, `0 axiom`)

Root module importing the complete kernel-verified Lean 4 formalization library for `SAARI`:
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
- `Saari.JetFlow`: Explicit 17-variable rotating-frame polynomial vector field (`jetFlow17MvPoly`,
  degree `≤ 5`) and quadratic inertia observable (`jetInertia17MvPoly`, degree `≤ 2`), smooth
  lifting of collision-free Newtonian four-body trajectories (`newtonian_lifts_to_jetFlow17`), and
  reduction of `upper_jet_stabilization` to Binyamini's Corollary 1 (`2^18 * 81^17`).
- `Saari.Spine`: Canonical complex Zariski squared-distance vanishing ideal (`sqDistVanishingIdeal`),
  Krull dimension (`sqDistZariskiDim`), similarity-scaling invariance (`sqDistZariskiDim_similarity_eq`),
  unconditional Nullstellensatz dimension-zero bridge (`sqDistZariskiDim_le_zero_imp_constant_distances`),
  normalized (`G = 1, I = 1, c = 0`) dimension-stratified top-level reductions
  (`saari_planar_four_equal_mass_of_positive_dim`, `saari_planar_four_body_of_positive_dim`,
  `saari_planar_four_body_global_of_positive_dim`), and the Uniform Derivative-Test Corollary
  (`saari_uniform_jet_cutoff_of_positive_dim`, `saari_uniform_jet_cutoff_of_binyamini17`).
-/
