# Lean 4 Formalization (`Saari`)

This directory contains a 6,474-line kernel-verified Lean 4 formalization suite (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`) for the planar Newtonian four-body Saari problem (`manuscript/main.tex` and `saari_equal_mass.tex`), compiled with **zero `sorry`s, zero compiler warnings, and zero custom axioms**, and checked by the AIProver (`arXiv:2610.05367`) mechanical certificate and single-shot automation non-triviality gate [`aiprover_harness.py`](aiprover_harness.py).

## Scope: Unconditional Theorems vs. Conditional Top-Level Reduction

- **Unconditionally proved in Lean 4 (`Definitions.lean`, `Conservation.lean`, `DimensionZero.lean`, `Collinear.lean`, `AlgebraicPillars.lean`, `JetFlow.lean`, and Zariski `d ≤ 0` + similarity invariance in `Spine.lean`):**
  - Isometric equivalence between the Euclidean (`Plane := EuclideanSpace ℝ (Fin 2)`) and complex (`ℂ`) formulations of Saari's conjecture (`saariConjecturePlanar_iff_complex`) and bounded-interval-to-global (`t ∈ ℝ`) gluing (`saariConjecturePlanar_imp_global`, `saariPlanarFourEqualMass_imp_global`) with `ω ≠ 0` and uniform linear center-of-mass motion,
  - Unit-gravity scaling (`unit_gravity_reduction`), general spatiotemporal-mass similarity scaling (`similarity_reduction`), center-of-mass reduction, conservation of angular momentum and energy, Euler virial homogeneity, Lagrange–Jacobi identity, constant-inertia virial, separation lower bounds & position/velocity upper bounds (`constant_inertia_phase_bounds`), genuine `HasDerivAt` links for `U'` and `U''` (`constant_inertia_potential_derivs_zero`), Sundman inequality, $J = K$ relative-equilibrium rigidity, central-configuration force law with $\omega \ne 0$ for every local relative equilibrium (`relativeEquilibrium_is_central_configuration`), and the lower bound $K = I U^2 \ge 54$ for four unit masses with $G=1$,
  - **Canonical complex Zariski vanishing ideal, similarity invariance (`sqDistZariskiDim_similarity_eq`) & Nullstellensatz dimension-zero bridge (`sqDistZariskiDim_le_zero_imp_constant_distances`)** in `MvPolynomial (Fin 6) ℂ` together with **complete dimension-zero mutual-distance rigidity (`d = 0`)** (`relativeEquilibrium_of_constant_distances`) and **global persistent-collinearity Saari rigidity (`saari_collinear_global`, Diacu–Pérez-Chavela–Santoprete 2005)** for every $n \ge 2$ and every positive mass vector,
  - **End-to-end trajectory rigidity through any square** (`constant_inertia_through_square_is_relative_equilibrium`) for four identical positive masses at any scale, orientation, and center-of-mass state,
  - **17-variable rotating-frame polynomial ODE flow & Binyamini jet reduction (`JetFlow.lean`):** explicit polynomials `jetFlow17MvPoly` (degree $\le 5$, `jetFlow17MvPoly_totalDegree_le_five`) and `jetInertia17MvPoly` (degree $\le 2$, `jetInertia17MvPoly_totalDegree_le_two`), `HasDerivAt` lifting of every collision-free planar four-body solution (`newtonian_lifts_to_jetFlow17`), and reduction of `upper_jet_stabilization` at order $2^{18} 81^{17}$ to Binyamini's Corollary 1 (`upper_jet_stabilization_of_binyamini17`), and
  - Strengthened algebraic, symplectic, and local obstruction pillars across $d \in \{1, 2, 3\}$ (`planarGram_square_obstruction`, `square_jet_rigidity`, `seven_point_divisor_forces_equal_masses` on the full 14-vertex double cover of all 7 circular multi-edge points, `equal_mass_curve_r4_contradiction_from_indices`, and `finite_triangle_cubic_root_exclusion_complex`).
- **Conditional top-level reductions (`Spine.lean`):**
  - `saari_planar_four_equal_mass_of_positive_dim`, `saari_planar_four_equal_mass_global_of_positive_dim`, `saari_planar_four_body_of_positive_dim`, and `saari_planar_four_body_global_of_positive_dim` prove both local `(a, b)` and global `t ∈ ℝ` planar four-body Saari theorems **conditionally** on the normalized ($G = 1, I = 1, c = 0$) typed hypothesis structures `EqualMassPositiveDimClosure` and `FourBodyPositiveDimClosure` (with arbitrary $G, M, I_0$ discharged unconditionally inside Lean via `similarity_reduction` + `sqDistZariskiDim_similarity_eq`).
  - `saari_uniform_jet_cutoff_of_positive_dim` and `saari_uniform_jet_cutoff_of_binyamini17` prove `SaariUniformJetCutoffFourBody` ($14 \le N_* \le 2^{18} 81^{17}$) via `Nat.find`.

## Module Structure

| Module | Lines | Summary |
|---|---:|---|
| [`Saari/Definitions.lean`](Saari/Definitions.lean) | 354 | Audited local `(a, b)` and global `ℝ` collision-free `HasDerivAt` Newtonian $n$-body trajectories, center-of-mass `momentOfInertia`, uniform $\mathrm{SO}(2)$ `IsRelativeEquilibrium` / `IsRelativeEquilibriumGlobal` ($\omega \ne 0$, linear CoM motion), `iteratedDeriv` jet-cutoff predicates (`SaariUniformJetCutoffFourBody`), and `saariConjecturePlanar_iff_complex` |
| [`Saari/Conservation.lean`](Saari/Conservation.lean) | 1,692 | Force antisymmetry, `unit_gravity_reduction`, `similarity_reduction`, center-of-mass reduction, angular momentum & energy conservation, Euler virial pairing, Lagrange–Jacobi identity, constant-inertia virial & phase bounds (`constant_inertia_phase_bounds`), `HasDerivAt` links for $U'$ and $U''$, Sundman inequality $L^2 \le 2 I T$, $J = K$ rigidity, central-configuration force law (`relativeEquilibrium_is_central_configuration`), $K = I U^2 \ge 54$, and global `ℝ` gluing (`saariConjecturePlanar_imp_global`) |
| [`Saari/DimensionZero.lean`](Saari/DimensionZero.lean) | 417 | Single-body and pairwise weighted Lagrange identities and complete branch-cut-free proof of `relativeEquilibrium_of_constant_distances` ($d = 0$ mutual-distance rigidity for all $n \ge 2$ and all positive masses $m_i > 0$) |
| [`Saari/Collinear.lean`](Saari/Collinear.lean) | 659 | Complete branch-cut-free proof of `saari_collinear_global` (global collinear Saari rigidity for all $n \ge 2$ and all positive masses $m_i > 0$) |
| [`Saari/AlgebraicPillars.lean`](Saari/AlgebraicPillars.lean) | 1,578 | Planar 4-body Gram odd-cubic identity & rational square obstruction ($d = 3, 2$), exact square central configuration, `HasDerivAt` 4th-derivative bridge & full trajectory rigidity (`constant_inertia_through_square_is_relative_equilibrium`), 2D symplectic isotropicity, full 14-vertex 7-point circular pairing divisor equal-mass theorem (`seven_point_divisor_forces_equal_masses`), equal-mass $d = 1$ index bound & $r_4$ sign contradiction, and complex-equation finite-triangle $q = 0$ exclusion |
| [`Saari/JetFlow.lean`](Saari/JetFlow.lean) | 784 | Explicit 17-variable rotating-frame polynomial vector field (`jetFlow17MvPoly`, degree $\le 5$) and quadratic inertia observable (`jetInertia17MvPoly`, degree $\le 2$), `HasDerivAt` trajectory lifting (`newtonian_lifts_to_jetFlow17`), and Binyamini jet reduction (`upper_jet_stabilization_of_binyamini17`) |
| [`Saari/Spine.lean`](Saari/Spine.lean) | 940 | Canonical `MvPolynomial (Fin 6) ℂ` Zariski vanishing ideal (`sqDistVanishingIdeal`), Krull dimension (`sqDistZariskiDim`), similarity invariance (`sqDistZariskiDim_similarity_eq`), unconditional Nullstellensatz $d \le 0$ bridge (`sqDistZariskiDim_le_zero_imp_constant_distances`), normalized ($G=1, I=1, c=0$) local & global positive-dimension reductions, and `saari_uniform_jet_cutoff_of_positive_dim` / `saari_uniform_jet_cutoff_of_binyamini17` ($14 \le N_* \le 2^{18} 81^{17}$) |
| [`Saari.lean`](Saari.lean) | 50 | Root module importing the full library |
| **Total** | **6,474** | **0 errors, 0 warnings, 0 `sorry`, 0 custom axioms (30/30 flagship theorems pass AIProver non-triviality probe)** |

## Build & Verify Axioms

From the repository root, run `make` (or `make lean-aiprover`) to compile the full Lean 4 library, scan all sources for disqualified constructs, audit kernel axiom dependencies of all 30 flagship theorems, and run the single-shot automation non-triviality probe:

```sh
make               # full build + 0-sorry scan + kernel #print axioms audit
make lean-aiprover # full AIProver (arXiv:2610.05367) TC + CP + non-triviality probe harness
make lean-rebuild  # clean Saari build outputs and re-verify from scratch against Mathlib
make lean-cache    # optional on a fresh clone: download precompiled Mathlib v4.33.1 oleans
```

Or invoke [`lake`](https://github.com/leanprover/elan) directly:

```sh
cd lean
lake exe cache get   # optional: download precompiled Mathlib v4.33.1 oleans
lake build
```
