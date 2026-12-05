# Lean 4 Formalization (`Saari`)

This directory contains a 4,370-line kernel-verified Lean 4 formalization suite (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`) for the planar Newtonian four-body Saari problem (`manuscript/main.tex` and `saari_equal_mass.tex`), compiled with **zero `sorry`s, zero compiler warnings, and zero custom axioms**.

## Scope: Unconditional Theorems vs. Conditional Top-Level Reduction

- **Unconditionally proved in Lean 4 (`Definitions.lean`, `Conservation.lean`, `DimensionZero.lean`, `AlgebraicPillars.lean`, and Zariski `d ≤ 0` in `Spine.lean`):**
  - Isometric equivalence between the Euclidean (`Plane := EuclideanSpace ℝ (Fin 2)`) and complex (`ℂ`) formulations of Saari's conjecture (`saariConjecturePlanar_iff_complex`) and bounded-interval-to-global (`t ∈ ℝ`) gluing (`saariConjecturePlanar_imp_global`, `saariPlanarFourEqualMass_imp_global`) with `ω ≠ 0` and uniform linear center-of-mass motion,
  - Unit-gravity scaling (`unit_gravity_reduction`), center-of-mass reduction, conservation of angular momentum and energy, Euler virial homogeneity, Lagrange–Jacobi identity, constant-inertia virial & separation bounds, genuine `HasDerivAt` links for `U'` and `U''` (`constant_inertia_potential_derivs_zero`), Sundman inequality, $J = K$ relative-equilibrium rigidity, and the lower bound $K = I U^2 \ge 54$ for four unit masses with $G=1$,
  - **Canonical complex Zariski vanishing ideal & Nullstellensatz dimension-zero bridge (`sqDistZariskiDim_le_zero_imp_constant_distances`)** in `MvPolynomial (Fin 6) ℂ` (proving `planarGramMvPoly` and `lagrangeInertiaMvPoly` membership, $0 \le \dim_{\mathbb{C}} Z \le 6$, and $\dim_{\mathbb{C}} Z \le 0 \implies$ constant mutual distances) together with **complete dimension-zero mutual-distance rigidity (`d = 0`)** (`relativeEquilibrium_of_constant_distances`) for every $n \ge 2$ and every positive mass vector,
  - **End-to-end trajectory rigidity through any square** (`constant_inertia_through_square_is_relative_equilibrium`) for four identical positive masses at any scale, orientation, and center-of-mass state, and
  - Strengthened algebraic, symplectic, and local obstruction pillars across $d \in \{1, 2, 3\}$ (`planarGram_square_obstruction`, `square_jet_rigidity`, `seven_point_divisor_forces_equal_masses` on the full 14-vertex double cover of all 7 circular multi-edge points, `equal_mass_curve_r4_contradiction_from_indices`, and `finite_triangle_cubic_root_exclusion_complex`).
- **Conditional top-level reductions (`Spine.lean`):**
  - `saari_planar_four_equal_mass_of_positive_dim`, `saari_planar_four_equal_mass_global_of_positive_dim`, `saari_planar_four_body_of_positive_dim`, and `saari_planar_four_body_global_of_positive_dim` prove both local `(a, b)` and global `t ∈ ℝ` planar four-body Saari theorems **conditionally** on the explicit typed hypothesis structures `EqualMassPositiveDimClosure` and `FourBodyPositiveDimClosure` (which state the velocity-fiber bound $\dim_{\mathbb{C}} Z \le 3$ and positive-dimension $d \in \{1, 2, 3\}$ exclusions directly in terms of `sqDistZariskiDim`).
  - `saari_uniform_jet_cutoff_of_positive_dim` proves `SaariUniformJetCutoffFourBody` ($14 \le N_* \le 2^{18} 81^{17}$) via `Nat.find` from `FourBodyPositiveDimClosure` and `FourBodyJetClosure`.

## Module Structure

| Module | Lines | Summary |
|---|---:|---|
| [`Saari/Definitions.lean`](Saari/Definitions.lean) | 354 | Audited local `(a, b)` and global `ℝ` collision-free `HasDerivAt` Newtonian $n$-body trajectories, center-of-mass `momentOfInertia`, uniform $\mathrm{SO}(2)$ `IsRelativeEquilibrium` / `IsRelativeEquilibriumGlobal` ($\omega \ne 0$, linear CoM motion), `iteratedDeriv` jet-cutoff predicates (`SaariUniformJetCutoffFourBody`), and `saariConjecturePlanar_iff_complex` |
| [`Saari/Conservation.lean`](Saari/Conservation.lean) | 1,339 | Force antisymmetry, `unit_gravity_reduction`, center-of-mass reduction, angular momentum & energy conservation, Euler virial pairing, Lagrange–Jacobi identity, constant-inertia virial bounds, `HasDerivAt` links for $U'$ and $U''$, Sundman inequality $L^2 \le 2 I T$, $J = K$ rigidity, $K = I U^2 \ge 54$ for four unit masses with $G=1$, and global `ℝ` gluing (`saariConjecturePlanar_imp_global`) |
| [`Saari/DimensionZero.lean`](Saari/DimensionZero.lean) | 417 | Single-body and pairwise weighted Lagrange identities and complete branch-cut-free proof of `relativeEquilibrium_of_constant_distances` ($d = 0$ mutual-distance rigidity for all $n \ge 2$ and all positive masses $m_i > 0$) |
| [`Saari/AlgebraicPillars.lean`](Saari/AlgebraicPillars.lean) | 1,578 | Planar 4-body Gram odd-cubic identity & rational square obstruction ($d = 3, 2$), exact square central configuration, `HasDerivAt` 4th-derivative bridge & full trajectory rigidity (`constant_inertia_through_square_is_relative_equilibrium`), 2D symplectic isotropicity, full 14-vertex 7-point circular pairing divisor equal-mass theorem (`seven_point_divisor_forces_equal_masses`), equal-mass $d = 1$ index bound & $r_4$ sign contradiction, and complex-equation finite-triangle $q = 0$ exclusion |
| [`Saari/Spine.lean`](Saari/Spine.lean) | 643 | Canonical `MvPolynomial (Fin 6) ℂ` Zariski vanishing ideal (`sqDistVanishingIdeal`) & Krull dimension (`sqDistZariskiDim`), unconditional Nullstellensatz $d \le 0$ bridge (`sqDistZariskiDim_le_zero_imp_constant_distances`), local & global positive-dimension reductions, and `saari_uniform_jet_cutoff_of_positive_dim` ($14 \le N_* \le 2^{18} 81^{17}$) |
| [`Saari.lean`](Saari.lean) | 39 | Root module importing the full library |
| **Total** | **4,370** | **0 errors, 0 warnings, 0 `sorry`, 0 custom axioms** |

## Build & Verify Axioms

From the repository root (or inside `lean/`), run `make` to compile the full Lean 4 library, scan all sources for `sorry`/`admit`/custom `axiom`s, and audit the kernel axiom dependencies of all 19 flagship theorems:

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
