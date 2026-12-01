# Lean 4 Formalization (`Saari`)

This directory contains a 2,881-line kernel-verified Lean 4 formalization suite (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`) for the planar Newtonian four-body Saari problem (`manuscript/main.tex` and `saari_equal_mass.tex`), compiled with **zero `sorry`s, zero compiler warnings, and zero custom axioms**.

## Scope: Unconditional Theorems vs. Conditional Top-Level Reduction

- **Unconditionally proved in Lean 4 (`Definitions.lean`, `Conservation.lean`, `DimensionZero.lean`, `AlgebraicPillars.lean`):**
  - Isometric equivalence between the Euclidean (`Plane := EuclideanSpace ℝ (Fin 2)`) and complex (`ℂ`) formulations of Saari's conjecture for every $n$,
  - Center-of-mass reduction, conservation of angular momentum and energy, Euler virial homogeneity, Lagrange–Jacobi identity, constant-inertia virial & separation bounds, Sundman inequality, $J = K$ relative-equilibrium rigidity, and the sharp equal-mass bound $K = I U^2 \ge 54$,
  - **Complete dimension-zero mutual-distance rigidity (`d = 0`)** for every $n \ge 2$ and every positive mass vector (both noncollinear and collinear configurations), and
  - Selected algebraic, symplectic, and local obstruction lemmas across $d \in \{1, 2, 3\}$ (`planarGram_square_obstruction`, `square_jet_rigidity`, `surface_divisor_forces_equal_masses`, `equal_mass_curve_r4_contradiction`, `finite_triangle_cubic_root_exclusion`).
- **Conditional top-level reduction (`Spine.lean`):**
  - `saari_planar_four_equal_mass_of_positive_dim` and `saari_planar_four_body_of_positive_dim` prove `SaariPlanarFourEqualMass` and `SaariPlanarFourBody` **conditionally** on the explicit typed hypothesis structures `EqualMassPositiveDimClosure` and `FourBodyPositiveDimClosure`, which package the remaining positive-dimension ($d \in \{1, 2, 3\}$) complex algebraic-geometric and ball-contraction exclusions established in the prose manuscripts and computational certificates.

## Module Structure

| Module | Lines | Summary |
|---|---:|---|
| [`Saari/Definitions.lean`](Saari/Definitions.lean) | 289 | Audited collision-free `HasDerivAt` Newtonian $n$-body trajectories on `Set.Ioo a b`, center-of-mass `momentOfInertia`, uniform $\mathrm{SO}(2)$ `IsRelativeEquilibrium`, and isometric equivalence `saariConjecturePlanar_iff_complex` ($\mathbb{R}^2 \simeq_{\mathbb{R}} \mathbb{C}$) |
| [`Saari/Conservation.lean`](Saari/Conservation.lean) | 888 | Force antisymmetry, center-of-mass reduction, angular momentum and energy conservation, Euler virial pairing, Lagrange–Jacobi identity, constant-inertia virial bounds, Sundman inequality $L^2 \le 2 I T$, $J = K$ relative-equilibrium rigidity, and sharp equal-mass bound $K = I U^2 \ge 54$ |
| [`Saari/DimensionZero.lean`](Saari/DimensionZero.lean) | 417 | Single-body and pairwise weighted Lagrange identities and complete branch-cut-free proof of `relativeEquilibrium_of_constant_distances` ($d = 0$ mutual-distance rigidity for all $n \ge 2$ and all positive masses $m_i > 0$) |
| [`Saari/AlgebraicPillars.lean`](Saari/AlgebraicPillars.lean) | 980 | Planar 4-body Gram odd-cubic identity & rational square obstruction ($d = 3, 2$), exact square central configuration & 4th-order SOS velocity rigidity + stretching counterexample, 2D symplectic isotropicity, singleton non-orthogonality & bipartite conjugation double-cover equal-mass forcing (`surface_divisor_forces_equal_masses`), equal-mass $d = 1$ 4th-order $r_4$ sign contradiction, and finite-triangle clearing identities & $q = 0$ exclusion |
| [`Saari/Spine.lean`](Saari/Spine.lean) | 278 | Unit-gravity scaling ($G > 0 \to G = 1$) and dimension-stratified reductions `saari_planar_four_equal_mass_of_positive_dim` and `saari_planar_four_body_of_positive_dim` |
| [`Saari.lean`](Saari.lean) | 29 | Root module importing the full library |

## Build & Verify Axioms

From the repository root (or inside `lean/`), run `make` to compile the full Lean 4 library, scan all sources for `sorry`/`admit`/custom `axiom`s, and audit the kernel axiom dependencies of all flagship theorems:

```sh
make              # full build + 0-sorry scan + kernel #print axioms audit
make lean-rebuild # clean Saari build outputs and re-verify from scratch against Mathlib
make lean-cache   # optional on a fresh clone: download precompiled Mathlib v4.33.1 oleans
```

Or invoke [`lake`](https://github.com/leanprover/elan) directly:

```sh
cd lean
lake exe cache get   # optional: download precompiled Mathlib v4.33.1 oleans
lake build
```

To verify that all theorems depend strictly on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`):

```sh
lake env lean --stdin << 'EOF'
import Saari
#print axioms Saari.saariConjecturePlanar_iff_complex
#print axioms Saari.relativeEquilibrium_of_J_eq_K
#print axioms Saari.equal_mass_K_ge_54
#print axioms Saari.relativeEquilibrium_of_constant_distances
#print axioms Saari.planarGram_square_obstruction
#print axioms Saari.square_jet_rigidity
#print axioms Saari.surface_divisor_forces_equal_masses
#print axioms Saari.equal_mass_curve_r4_contradiction
#print axioms Saari.finite_triangle_cubic_root_exclusion
#print axioms Saari.saari_planar_four_equal_mass_of_positive_dim
#print axioms Saari.saari_planar_four_body_of_positive_dim
EOF
```
