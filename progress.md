# SAARI Proof Validation & Lean 4 Formalization Progress

**Repository:** `/home/pcao3/SAARI`  
**Toolchain:** `leanprover/lean4:v4.33.1` + Mathlib `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`)  
**Lean Build Status:** **PASS** (`6,474` lines across 8 files, `0` errors, `0` warnings, `0` `sorry`, `0` custom `axiom`s; `30/30` flagship theorems pass AIProver non-triviality probe)  
**Computational Certificate Status:** **PASS** (`61/61` unit tests across `10` test modules + characteristic-zero resultant, Singular elimination, and `flint.arb` ball/Krawczyk verifiers replayed with `0` discrepancies)

---

## 1. Executive Summary & Verification Scope

This document records the verification, computational hardening, and partial formalization status of the planar Newtonian four-body Saari proofs in this repository:

1. **Lean 4 Kernel-Verified Formalization (`lean/`):**
   - **Unconditionally proved in Lean 4 (`Definitions.lean`, `Conservation.lean`, `DimensionZero.lean`, `AlgebraicPillars.lean`):**
     - Canonical audited Euclidean (`Plane := EuclideanSpace ℝ (Fin 2)`) and complex (`ℂ`) formulations of Saari's conjecture and their isometric equivalence (`saariConjecturePlanar_iff_complex`),
     - Internal force antisymmetry, center-of-mass reduction, angular momentum and energy conservation, Euler virial homogeneity, Lagrange–Jacobi identity, constant-inertia virial and separation lower bounds, Sundman inequality, $J = K$ relative-equilibrium rigidity, and the lower bound $K = I U^2 \ge 54$ for four unit masses with $G=1$,
     - Complete trigonometry-free proof of **dimension-zero mutual-distance rigidity (`d = 0`) for all $n \ge 2$ and all positive masses** (`relativeEquilibrium_of_constant_distances`), covering both noncollinear and collinear configurations, and
     - Core algebraic, symplectic, and local obstruction lemmas across $d \in \{1, 2, 3\}$ (`planarGram_square_obstruction`, `square_jet_rigidity`, `skewSymmetric_2D_eq_zero_of_kernel`, `surface_divisor_forces_equal_masses`, `equal_mass_curve_r4_contradiction`, `finite_triangle_distinct_clearing`, `finite_triangle_degenerate_clearing`, and `finite_triangle_cubic_root_exclusion`).
   - **Conditional top-level proof spine (`Spine.lean`):**
     - `saari_planar_four_equal_mass_of_positive_dim` and `saari_planar_four_body_of_positive_dim` prove `SaariPlanarFourEqualMass` and `SaariPlanarFourBody` **conditionally** on the explicit typed hypothesis structures `EqualMassPositiveDimClosure` and `FourBodyPositiveDimClosure`, which package the remaining positive-dimension ($d \in \{1, 2, 3\}$) complex algebraic-geometric and ball-contraction exclusions from the prose manuscripts.
   - Every theorem in `lean/` compiles with **`0 sorry` and `0` custom axioms**, depending strictly on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

2. **Manuscript Audit, Editorial Synchronization & Computational Certificates (`manuscript/main.tex` & `saari_equal_mass.tex`):**
   - **`manuscript/main.tex`** (`31,514` lines — working proof draft of the planar four-body Saari conjecture for **all positive masses** plus jet-order bounds $14 \le N_* \le 2^{18}\cdot 81^{17}$) and **`saari_equal_mass.tex` / `manuscript/equal_mass_planar.tex` / `manuscript/equal_mass_supplement.tex`**: All referenced verification scripts exist and replay cleanly; stale transitional draft sentences (`manuscript/main.tex` L1373–1380 and `manuscript/equal_mass_supplement.tex` L1413–1415, L5652–5657) have been updated and `manuscript/equal_mass_support/dimension_two_proof.tex` is synchronized with `saari_equal_mass.tex`; forward references and `\hyperref[...]` proof-graph links (`56` spine nodes, `736` total nodes) are synchronized; and independent human mathematical peer review of the global positive-dimension analytic/algebraic-geometric arguments remains pending.

---

## 2. English-to-Lean Statement Audit (`lean/Saari/Definitions.lean`)

Before proving theorems, `Saari/Definitions.lean` was designed against a 6-point formalization audit so that no vacuous-truth or Mathlib junk-value pathology can weaken the theorem statement:

| # | Potential Formalization Pitfall | Safeguard in `Saari/Definitions.lean` |
|---|---|---|
| 1 | Origin-dependent moment of inertia (fails for uniformly translating binary/four-body systems) | `momentOfInertia` and `momentOfInertiaC` subtract `centerOfMass m (q t)` (`I(q) = ∑ᵢ mᵢ ‖qᵢ - c(q)‖²`). |
| 2 | Empty or degenerate 1-point time domain (`a ≥ b`) making `∀ t ∈ Ioo a b` vacuous | `IsNewtonianSolution` carries explicit `hab : a < b` on the open interval `Set.Ioo a b`. |
| 3 | Mathlib junk derivatives (`deriv f t = 0` when `f` is non-differentiable) | `IsNewtonianSolution` carries explicit velocity `v` and requires `HasDerivAt` for both `q` (`hasDeriv_pos`) and `v` (`hasDeriv_vel`) at every `t ∈ Ioo a b`. |
| 4 | Division-by-zero (`x / 0 = 0` in Lean `ℝ`) silently allowing collisions | Explicit `collisionFree : ∀ t ∈ Ioo a b, Function.Injective (q t)`. |
| 5 | Sign/positivity ambiguity in Newton's law (repulsive gravity or zero/negative masses) | Explicit `hG : 0 < G`, `hm : ∀ i, 0 < m i`, and attractive acceleration directed along `q j - q i`. |
| 6 | Non-uniform `SO(2)` rotation (`θ(t)` varying nonlinearly or body-dependently) | `IsRelativeEquilibrium` requires a single constant angular speed `ω : ℝ` such that `q t i - c(q t) = rot2D (ω * (t - t₀)) (q t₀ i - c(q t₀))` for all `t ∈ Ioo a b` and all `i`. |

Furthermore, `planeEquivComplex : Plane ≃ₗᵢ[ℝ] ℂ` establishes an explicit $\mathbb{R}$-linear isometry between `Plane := EuclideanSpace ℝ (Fin 2)` and `ℂ`, and `saariConjecturePlanar_iff_complex` proves (`0 sorry`) that `SaariConjecturePlanar n ↔ SaariConjectureComplex n` for every $n \in \mathbb{N}$.

---

## 3. Lean 4 Formalization Architecture & Proved Theorem Inventory

### 3.1 Module Breakdown

| File | Lines | `sorry` | Custom Axioms | Verification Status & Scope |
|---|---:|---:|---:|---|
| `lean/Saari/Definitions.lean` | 354 | 0 | 0 | **Unconditional:** Audited local `(a, b)` & global `ℝ` `Plane = ℝ²` & `ℂ` definitions, `SaariUniformJetCutoffFourBody`, `planeEquivComplex`, `saariConjecturePlanar_iff_complex` |
| `lean/Saari/Conservation.lean` | 1,692 | 0 | 0 | **Unconditional:** Force antisymmetry, `unit_gravity_reduction`, `similarity_reduction`, center-of-mass reduction, angular momentum & energy conservation, Euler virial pairing, Lagrange–Jacobi, constant-$I$ virial, collision & phase bounds (`constant_inertia_phase_bounds`), `HasDerivAt` links for $U', U''$, Sundman inequality, $J = K$ rigidity, central-configuration equation (`relativeEquilibrium_is_central_configuration`), $K = I U^2 \ge 54$, global `ℝ` gluing (`saariConjecturePlanar_imp_global`) |
| `lean/Saari/DimensionZero.lean` | 417 | 0 | 0 | **Unconditional:** Weighted single-body & pairwise Lagrange identities, planar orthogonal decomposition, complete trig-free proof of `relativeEquilibrium_of_constant_distances` ($d = 0$, all $n \ge 2$, all $m_i > 0$) |
| `lean/Saari/Collinear.lean` | 659 | 0 | 0 | **Unconditional:** Complete branch-cut-free proof of `saari_collinear_global` (global collinear Saari rigidity for all $n \ge 2$ and all positive masses $m_i > 0$) |
| `lean/Saari/AlgebraicPillars.lean` | 1,578 | 0 | 0 | **Unconditional:** Planar 4-body Gram odd-cubic identity & rational square obstruction ($d = 3, 2$), square central configuration, `HasDerivAt` 4th-derivative bridge & full trajectory rigidity (`constant_inertia_through_square_is_relative_equilibrium`), 2D symplectic isotropicity, full 14-vertex 7-point circular pairing divisor equal-mass theorem (`seven_point_divisor_forces_equal_masses`), equal-mass $d = 1$ index bound & $r_4$ sign contradiction, complex-equation finite-triangle $q = 0$ exclusion |
| `lean/Saari/JetFlow.lean` | 784 | 0 | 0 | **Unconditional ODE Lift + Binyamini Reduction:** 17-variable rotating-frame polynomial vector field (`jetFlow17MvPoly`, degree $\le 5$), quadratic inertia observable (`jetInertia17MvPoly`, degree $\le 2$), `HasDerivAt` trajectory lift (`newtonian_lifts_to_jetFlow17`), and `upper_jet_stabilization_of_binyamini17` |
| `lean/Saari/Spine.lean` | 940 | 0 | 0 | **Unconditional Zariski $d \le 0$ & Similarity Scaling + Normalized Conditional $d \in \{1,2,3\}$ Reduction:** `sqDistVanishingIdeal`, `sqDistZariskiDim`, `sqDistZariskiDim_similarity_eq`, unconditional `sqDistZariskiDim_le_zero_imp_constant_distances`, normalized ($G=1, I=1, c=0$) local & global reductions (`saari_planar_four_equal_mass_of_positive_dim`, `saari_planar_four_body_of_positive_dim`, `saari_planar_four_body_global_of_positive_dim`), and `saari_uniform_jet_cutoff_of_positive_dim` / `saari_uniform_jet_cutoff_of_binyamini17` ($14 \le N_* \le 2^{18} 81^{17}$) |
| `lean/Saari.lean` | 50 | 0 | 0 | Root umbrella module importing all seven modules |
| **Total** | **6,474** | **0** | **0** | **100% clean build (`lake build`, 0 warnings; AIProver gate PASS)** |

### 3.2 Key Kernel-Verified Theorems (`0 sorry`)

1. **Foundations & Equivalence (`Saari/Definitions.lean` — Unconditional):**
   - `planeEquivComplex : Plane ≃ₗᵢ[ℝ] ℂ`
   - `saariConjecturePlanar_iff_complex (n : ℕ) : SaariConjecturePlanar n ↔ SaariConjectureComplex n`

2. **Analytical Mechanics, First Integrals, Bounds & Rigidity (`Saari/Conservation.lean` — Unconditional):**
   - `sum_mass_mul_newtonianAccelC`: $\sum_i m_i F_i(z) = 0$.
   - `center_of_mass_reduction`: Galilean reduction to $\sum_i m_i z_i = \sum_i m_i w_i = 0$ preserving $I$ and `IsRelativeEquilibriumC`.
   - `angularMomentumC_const` & `totalEnergyC_const`: Conservation of $L(t)$ and $H(t) = T(t) - U(t)$ on $(a, b)$.
   - `euler_virial_pairing`: Euler homogeneity $\sum_i m_i \langle z_i, F_i(z)\rangle = -U(z)$.
   - `lagrange_jacobi`: $\dot I = 2 \sum_i m_i \langle z_i, w_i\rangle$ and $\ddot I = 4 T - 2 U$.
   - `constant_inertia_virial_and_bounds`: Constant $I(t) = I_0$ ($n \ge 2$) implies $I_0 > 0$, $2 T(t) = U(t) = U_0 > 0$, and uniform pairwise separation $r_{ij}(t) \ge G m_i m_j / U_0$.
   - `rotational_kinetic_identity` & `sundman_inequality`: $\sum_i m_i \|w_i - \omega i z_i\|^2 = 2 T - 2 \omega L + \omega^2 I$ and $L^2 \le 2 I T$ ($J \le K$).
   - `relativeEquilibrium_of_J_eq_K`: Equality $U_0 L_0^2 = I_0 U_0^2$ ($J = K$) along any constant-inertia $n$-body orbit ($n \ge 2$) forces uniform $\mathrm{SO}(2)$ rigid rotation $z_k(t) = e^{i\omega(t-t_0)} z_k(t_0)$.
   - `equal_mass_K_ge_54`: $I(z) U(z)^2 \ge 54$ for every collision-free planar configuration of four unit masses with $G=1$.

3. **Dimension-Zero Mutual-Distance Rigidity (`Saari/DimensionZero.lean` — Unconditional):**
   - `weighted_distance_sum_from_body`: $\sum_j m_j \|z_j - z_i\|^2 = I(z) + M \|z_i\|^2$ for centered $z$.
   - `weighted_lagrange_identity`: $\sum_{i,j} m_i m_j \|z_j - z_i\|^2 = 2 M I(z)$ for centered $z$.
   - `relativeEquilibriumC_of_constant_distances` & `relativeEquilibrium_of_constant_distances`: Any collision-free planar $n$-body Newtonian solution ($n \ge 2$, arbitrary positive masses $m_i > 0$) with constant pairwise mutual distances on $(a, b)$ is a uniform $\mathrm{SO}(2)$ relative equilibrium.

4. **Algebraic, Symplectic, Square & Local Obstruction Lemmas (`Saari/AlgebraicPillars.lean` — Unconditional):**
   - `planarGramDet_klein_four`, `planarGramDet_decomp`, `planarGramDet_of_complex_eq_zero`, `planarGram_square_obstruction`: Klein-four invariance, odd-cubic decomposition, identical vanishing on planar configurations, and partial-potential rational square obstruction.
   - `square_central_configuration`, `square_fourth_plus_lambda_second_sos`, `square_jet_rigidity`, `square_stretching_false_lead`: Complete verification of `manuscript/main.tex` Section `sec:square`.
   - `skewSymmetric_2D_eq_zero_of_kernel`, `massInner_ind_eq`, `singleton_ind_not_orthogonal`, `doublePair_orthog_iff`, `bipartite_double_cover_no_conjugate_path`, `surface_divisor_forces_equal_masses`: Complete formal proof of `manuscript/main.tex` Section `sec:surface-forces-equal-masses`.
   - `equal_mass_curve_r4_contradiction`: Complete proof of the 4th-order sign contradiction ($r_4 > 0$ vs $r_4 < 0$ for $\theta \in (3/4, 1)$) from `manuscript/main.tex` Section `sec:equal-mass-no-orbit-curve`.
   - `finite_triangle_distinct_clearing`, `finite_triangle_degenerate_clearing`, `finite_triangle_cubic_root_exclusion`: Exact polynomial clearing identities and norm-triangle exclusion ruling out the $q = 0$ cubic-root profile for all $K \ge 54$.

5. **Top-Level Proof Spine (`Saari/Spine.lean` — Conditional on Positive-Dimension Closure):**
   - `unit_gravity_reduction`: Unconditionally reduces general $G > 0$ to $G = 1$ via $m'_i = G m_i$.
   - `saari_planar_four_equal_mass_of_positive_dim`: Proves `SaariPlanarFourEqualMass` conditionally from `EqualMassPositiveDimClosure` (automatically supplying $K \ge 54$ via `equal_mass_K_ge_54` and discharging $d = 0$ via `relativeEquilibriumC_of_constant_distances`).
   - `saari_planar_four_body_of_positive_dim`: Proves `SaariPlanarFourBody` (`SaariConjecturePlanar 4`) conditionally from `FourBodyPositiveDimClosure` (discharging $\mathbb{R}^2 \leftrightarrow \mathbb{C}$, $G \to 1$, center-of-mass reduction, $d = 0$ distance rigidity, and the $d = 2$ unequal-to-equal-mass reduction via `surface_divisor_forces_equal_masses`).

### 3.3 Build & Axiom Verification Commands

```bash
export PATH="/home/pcao3/.elan/bin:/home/pcao3/.local/bin:$PATH"
cd /home/pcao3/SAARI/lean
lake build
```

Verified kernel `#print axioms` output across all core theorems:
```text
'Saari.saariConjecturePlanar_iff_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Saari.relativeEquilibrium_of_J_eq_K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Saari.equal_mass_K_ge_54' depends on axioms: [propext, Classical.choice, Quot.sound]
'Saari.relativeEquilibrium_of_constant_distances' depends on axioms: [propext, Classical.choice, Quot.sound]
'Saari.planarGram_square_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Saari.square_jet_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Saari.surface_divisor_forces_equal_masses' depends on axioms: [propext, Classical.choice, Quot.sound]
'Saari.equal_mass_curve_r4_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Saari.finite_triangle_distinct_clearing' depends on axioms: [propext, Quot.sound]
'Saari.finite_triangle_degenerate_clearing' depends on axioms: [propext, Quot.sound]
'Saari.finite_triangle_cubic_root_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Saari.saari_planar_four_equal_mass_of_positive_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Saari.saari_planar_four_body_of_positive_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Roadmap to Unconditional Positive-Dimension Closure in Lean 4

`Saari/Spine.lean` isolates the remaining complex algebraic-geometric and certified-computation stages into `EqualMassPositiveDimClosure` and `FourBodyPositiveDimClosure`. Instantiating those structures unconditionally in Lean 4 decomposes into four formalization subprojects:

1. **Complex Zariski Squared-Distance Stratification (`dimOf` & `dim_zero`):**
   Connect real-analytic Newtonian trajectories on $(a, b)$ to the complex Zariski closure $X \subseteq \mathbb{C}^6$ of their mutual squared distances ($0 \le \dim X \le 3$).
2. **Global Quadric Divisor Valuation for $d = 3$ (`no_dim_three`):**
   Combine `planarGram_square_obstruction` with valuation order along smooth affine conic sections of the signed-potential quadric.
3. **Puiseux / Laurent Local Jet Recurrences & Polar Divisor Topology (`dim_two_pairing_divisor`, `no_dim_two_equal_mass`, `no_dim_one_equal_mass`):**
   Formalize meromorphic Laurent/Puiseux expansions along boundary divisors of normalized algebraic curves/surfaces, linking local coefficients to `surface_divisor_forces_equal_masses`, `equal_mass_curve_r4_contradiction`, `finite_triangle_cubic_root_exclusion`, and the resultant certificates for the golden-ratio and independent-column profiles.
4. **Unequal-Mass $d = 1$ Strata & Certified Ball Arithmetic (`no_dim_one_unequal_mass` & $N_* \ge 14$):**
   Check polynomial certificate identities (`verification/*_certificate.json`) in Lean and formalize interval/ball Krawczyk contraction for `critical_equal_index_exclusion.py`, `fifth_equal_index_exclusion.py`, and `inertia_jet_witness.py`.

---

## 5. Computational Certificate Suite & Hardening Summary

### 5.1 Unit Test Suite (`61/61` Tests Across `10` Modules)
All repository unit tests and standalone verifiers execute in Python 3.12 (`sympy 1.14.0`, `python-flint 0.9.0`, `numpy 1.26.4`, `scipy 1.17.1`, `Singular 4.4.1`):
- `python -m unittest discover -v` (`61` test methods across `10` modules):
  - `test_audit_extensions.py` (`5` tests: `central_equal_mass` rank-lift & pure 11th-power span, `gram_flow` audit, `normalized_flow` identities & Bézout bounds, `balanced_tie_exclusion` & `single_repeated_tie_exclusion` `ArbJet1` strict monotonicity & domain handoffs, and committed `doubled_mass` / `triple_mass` Singular `.sing`/`.log` replays),
  - `test_central_mass_family.py` (`7` tests),
  - `test_central_triangle_frame.py` (`5` tests),
  - `test_configurations.py` (`4` tests),
  - `test_dynamics.py` (`4` tests),
  - `test_exceptional_triangle.py` (`7` tests),
  - `test_finite_triangle.py` (`4` tests),
  - `test_parallelograms.py` (`13` tests),
  - `test_rectangles.py` (`10` tests),
  - `test_slice.py` (`2` tests).
- Standalone global, Krawczyk, and mass-stratum verifiers:
  - `inertia_jet_witness.py` ($N_* \ge 14$ via 160-bit Arb Krawczyk contraction),
  - `doubled_mass_elimination.py --singular Singular`, `triple_equal_index_elimination.py`, `triple_mass_elimination.py --singular Singular`, `critical_equal_index_exclusion.py --singular Singular`, `fifth_equal_index_exclusion.py`, `near_equal_unequal_index.py`, `balanced_tie_exclusion.py`, `single_repeated_tie_exclusion.py`,
  - `rectangle_global.py --recompute-base-resultants`, `rhombus_global.py`, `central_equal_mass.py`, `central_neighborhoods.py`, `gram_flow.py`, `normalized_flow.py`,
  - `finite_triangle_jets.py`, `finite_triangle_elimination.py`, `finite_triangle_golden_audit.py`, `finite_triangle_independent_audit.py`.

### 5.2 Audit Findings & Technical Fixes Implemented
1. **Characteristic-Zero Finite-Triangle Resultant Certificates (`finite_triangle_elimination.py`, `finite_triangle_golden_audit.py`, `finite_triangle_independent_audit.py`):**
   - Upgraded from single-prime modular checks to full **characteristic-zero** generation of `F_2..F_5` and primitive integral `G_3, G_4, G_5` over $\mathbb{Q}(\varphi)$ and $\mathbb{Q}[A]/(P)$, exact integer height bounds $22! M^{21} \|G_3\|_1^{14} \|G_j\|_1^8$, completely split prime CRT reconstruction + Vandermonde root inversion + `4096`-slope evaluation/interpolation (with full $22 \times 22$ Sylvester evaluation on $h$-degree drops and fresh-slope checks), exact characteristic-zero boundary divisions (verifying power-of-`3` denominators over $\mathbb{Q}(\varphi)$ and exact `9`-rescaled monic $\mathbb{Z}[A]/(P)[u]$ identity `R_u == Q_u * D_u` in FLINT `fmpz_mpoly`), and degree-preserving modular coprimality at `(89, phi -> 10)` and `(113, A -> 100)`.
2. **Interval Monotonicity & Near-Equal Chart Handoff Certifications (`balanced_tie_exclusion.py` & `single_repeated_tie_exclusion.py`):**
   - Added first-order `flint.arb` jet automatic differentiation (`ArbJet1`) proving strict monotonicity `d(tie_value)/dx > 0` across `[1.0013, 1.0032] x [0, 1]` (plus implicit-derivative sign checks on `balanced_root` and `[0, 1/20]` / `[997/1000, 1]` endpoint handoff containment) in `balanced_tie_exclusion.py`, and proving `d(tie_value)/d(adjacent) > 0` across `[2^-10, 2^20]` (together with symbolic equivalence of the scale-normalized formula) in `single_repeated_tie_exclusion.py`.
   - Added symbolic chart-equivalence verification (`verify_near_equal_chart_identification`) and strict box-containment checks (`near_equal_certified_bounds`) in `single_repeated_tie_exclusion.py` so every box delegated to `near_equal_unequal_index.py` is certified to lie inside its 256-box grid `[1 +- 0.0032] x [4^(1/3) +- 0.0034] x [0.5 +- 0.0016]`.
3. **Macaulay Rank-Lift Span, Singular Replay Logs & Bézout Documentation (`central_equal_mass.py`, `normalized_flow.py`, `verification/audit/`):**
   - Added explicit verification in `central_equal_mass.py` that shape-degree `<= 1` rows vanish and that all pure shape powers `a^11, b^11, c^11, d^11` lie in the Macaulay column span, documenting how the characteristic-zero upper bound and modular rank lower bound trap `colspan_K(M_0) == W_allowed`.
   - Committed all 12 Singular `.sing` inputs and `.log` outputs for `doubled_mass_elimination.py` (`4` sign patterns) and `triple_mass_elimination.py` (`8` mode/sign patterns) under `verification/audit/`, and documented the closed-form Bézout arithmetic in `normalized_flow.py`.
4. **Manuscript & Documentation Synchronization:**
   - Replaced stale transitional draft text at `manuscript/main.tex` L1373–1380 and `manuscript/equal_mass_supplement.tex` L1413–1415, clarified the boundary between unconditional Lean 4 theorems and the conditional `Spine.lean` reduction across `manuscript/main.tex`, `saari_equal_mass.tex`, `manuscript/equal_mass_planar.tex`, `manuscript/nature_ai_methods.tex`, `lean/README.md`, `README.md`, and `progress.md`, and regenerated `animations/proof_graph.json` and `animations/saari_dependency_graph.html`.
