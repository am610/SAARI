import Saari.Definitions
import Saari.Conservation
import Saari.DimensionZero
import Saari.AlgebraicPillars
import Saari.Spine

/-!
# Saari Planar Four-Body Formalization Suite (`0 sorry`, `0 axiom`)

Root module importing the complete kernel-verified Lean 4 formalization library for `/home/pcao3/SAARI`:
- `Saari.Definitions`: Audited Euclidean `Plane = ℝ²` and Complex `ℂ` definitions of Newtonian
  `n`-body solutions, constant moment of inertia about the center of mass, relative equilibrium,
  and the `ℝ`-linear isometry equivalence `saariConjecturePlanar_iff_complex`.
- `Saari.Conservation`: Force antisymmetry, center-of-mass reduction, angular momentum and energy
  conservation, Euler homogeneity, Lagrange–Jacobi identity, constant-inertia virial bounds,
  Sundman inequality `L² ≤ 2 I T`, `J = K` relative-equilibrium rigidity, and sharp equal-mass
  bound `K = I U² ≥ 54`.
- `Saari.DimensionZero`: Weighted single-body and pairwise Lagrange identities and the complete
  trig-free proof of dimension-zero mutual-distance rigidity (`relativeEquilibrium_of_constant_distances`)
  for all `n ≥ 2` and all positive masses `mᵢ > 0`.
- `Saari.AlgebraicPillars`: Planar 4-body Gram odd-cubic decomposition and square obstruction,
  unit-mass square central configuration and 4th-order sum-of-squares velocity rigidity,
  symplectic 2D isotropicity, circular-plane singleton non-orthogonality and bipartite double-cover
  equal-mass forcing (`surface_divisor_forces_equal_masses`), equal-mass `d = 1` 4th-order sign
  contradiction (`equal_mass_curve_r4_contradiction`), and finite-triangle leading profile
  identities and `q = 0` analytic exclusion (`finite_triangle_cubic_root_exclusion`).
- `Saari.Spine`: Unit-gravity normalization (`G > 0` → `G = 1`) and dimension-stratified top-level
  proof reductions for `SaariPlanarFourEqualMass` and `SaariPlanarFourBody`.
-/
