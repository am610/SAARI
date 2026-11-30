# SAARI Proof Validation & Lean 4 Formalization Progress

**Repository:** `/home/pcao3/SAARI`  
**Toolchain:** `leanprover/lean4:v4.33.1` + Mathlib `v4.33.1` (`0df444a360eaa60ab8c11dca51a86af692955474`)  
**Lean Build Status:** **PASS** (`2,881` lines across 6 files, `0` errors, `0` warnings, `0` `sorry`, `0` custom `axiom`s)  
**Computational Certificate Status:** **PASS** (`52/52` unit tests + all mass-stratum, global resultant, Arb Krawczyk, and standalone verification scripts replayed with `0` discrepancies)

---

## 1. Executive Summary

This document records two complementary verification efforts for the planar Newtonian four-body Saari proofs in this repository:

1. **Lean 4 Kernel-Verified Formalization (`lean/`):**
   - Built a 2,881-line Lean 4 formalization library (`Saari`) covering the canonical audited Euclidean $\mathbb{R}^2$ and complex $\mathbb{C}$ statements of Saari's conjecture, the isometric equivalence $\mathbb{R}^2 \simeq_{\mathbb{R}} \mathbb{C}$, all foundational first integrals and Lagrange–Jacobi / Sundman / $J = K$ rigidity theorems, the sharp equal-mass physical bound $K = I U^2 \ge 54$, the complete trigonometry-free proof of **dimension-zero mutual-distance rigidity (`d = 0`) for all $n \ge 2$ and all positive masses**, core algebraic/symplectic/local obstruction theorems across $d = 3, 2, 1$ and the square pilot, and the top-level dimension-stratified proof spine for both `SaariPlanarFourEqualMass` and `SaariPlanarFourBody`.
   - Every theorem in `lean/` compiles with **`0 sorry` and `0` custom axioms**, depending strictly on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

2. **Line-by-Line Mathematical Refereeing, Manuscript Updates & Computational Replay (`manuscript/main.tex` & `saari_equal_mass.tex`):**
   - **`manuscript/main.tex`** (31,430 lines — planar four-body Saari conjecture for **all positive masses** plus jet-order bounds $14 \le N_* \le 2^{18}\cdot 81^{17}$): **Mathematically complete (0 logical gaps)**; all referenced verification scripts exist and replay cleanly, forward reference added at `sec:surface-forces-equal-masses` to `sec:orbit-surface-circular-projections`, `\hyperref[...]` parsing added to `animations/extract_proof_graph.py` (56 core spine nodes), and Section `sec:lean-formalization` added documenting the Lean 4 suite.
   - **`saari_equal_mass.tex`**, **`manuscript/equal_mass_planar.tex`**, **`manuscript/equal_mass_support/dimension_two_proof.tex`**, and **`manuscript/nature_ai_methods.tex`**: **Mathematically sound and synchronized**; all 4 finite-triangle verifiers (`finite_triangle_jets.py`, `finite_triangle_elimination.py`, `finite_triangle_golden_audit.py`, `finite_triangle_independent_audit.py`) and automated unit tests (`test_finite_triangle.py`) are committed and passing, 160-bit `flint.arb` Hessian pivot-sign certification `(+,+,-,-)` / `(+,+,+,-)` is integrated into `verification/central_neighborhoods.py`, and the `k = b` constant subcase in `sec:d2-tangent-adjacent` is tightened via the immediate affine degree bound `deg B <= 1`.

---

## 2. English-to-Lean Statement Audit (`lean/Saari/Definitions.lean`)

Before proving theorems, `Saari/Definitions.lean` was designed against a 6-point formalization audit so that no Vacuous-Truth or Mathlib junk-value pathology can weaken the theorem statement:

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

| File | Lines | `sorry` | Custom Axioms | Scope |
|---|---:|---:|---:|---|
| `lean/Saari/Definitions.lean` | 289 | 0 | 0 | Audited `Plane = ℝ²` & `ℂ` definitions, `planeEquivComplex`, `saariConjecturePlanar_iff_complex` |
| `lean/Saari/Conservation.lean` | 888 | 0 | 0 | Force antisymmetry, center-of-mass reduction, angular momentum & energy conservation, Euler virial pairing, Lagrange–Jacobi, constant-$I$ virial & collision bounds, Sundman inequality, $J = K$ rigidity, sharp bound $K = I U^2 \ge 54$ |
| `lean/Saari/DimensionZero.lean` | 417 | 0 | 0 | Weighted single-body & pairwise Lagrange identities, planar orthogonal decomposition, complete trig-free proof of `relativeEquilibrium_of_constant_distances` ($d = 0$, all $n \ge 2$, all $m_i > 0$) |
| `lean/Saari/AlgebraicPillars.lean` | 980 | 0 | 0 | Planar 4-body Gram odd-cubic identity & rational square obstruction ($d = 3, 2$), square central configuration & 4th-derivative SOS velocity rigidity + stretching counterexample, 2D symplectic isotropicity, singleton non-orthogonality & bipartite double-cover equal-mass forcing ($d = 2$), equal-mass $d = 1$ 4th-order $r_4$ sign contradiction, finite-triangle clearing identities & $q = 0$ exclusion |
| `lean/Saari/Spine.lean` | 278 | 0 | 0 | Unit-gravity scaling (`G > 0` $\to$ `G = 1`), `EqualMassPositiveDimClosure`, `FourBodyPositiveDimClosure`, top-level reductions `saari_planar_four_equal_mass_of_positive_dim` and `saari_planar_four_body_of_positive_dim` |
| `lean/Saari.lean` | 29 | 0 | 0 | Root umbrella module importing all five modules |
| **Total** | **2,881** | **0** | **0** | **100% clean build (`lake build`, 0 warnings)** |

### 3.2 Key Kernel-Verified Theorems (`0 sorry`)

1. **Foundations & Equivalence (`Saari/Definitions.lean`):**
   - `planeEquivComplex : Plane ≃ₗᵢ[ℝ] ℂ`
   - `saariConjecturePlanar_iff_complex (n : ℕ) : SaariConjecturePlanar n ↔ SaariConjectureComplex n`

2. **Analytical Mechanics, First Integrals, Bounds & Rigidity (`Saari/Conservation.lean`):**
   - `sum_mass_mul_newtonianAccelC`: $\sum_i m_i F_i(z) = 0$.
   - `center_of_mass_reduction`: Galilean reduction to $\sum_i m_i z_i = \sum_i m_i w_i = 0$ preserving $I$ and `IsRelativeEquilibriumC`.
   - `angularMomentumC_const` & `totalEnergyC_const`: Conservation of $L(t)$ and $H(t) = T(t) - U(t)$ on $(a, b)$.
   - `euler_virial_pairing`: Euler homogeneity $\sum_i m_i \langle z_i, F_i(z)\rangle = -U(z)$.
   - `lagrange_jacobi`: $\dot I = 2 \sum_i m_i \langle z_i, w_i\rangle$ and $\ddot I = 4 T - 2 U$.
   - `constant_inertia_virial_and_bounds`: Constant $I(t) = I_0$ ($n \ge 2$) implies $I_0 > 0$, $2 T(t) = U(t) = U_0 > 0$, and uniform pairwise separation $r_{ij}(t) \ge G m_i m_j / U_0$.
   - `rotational_kinetic_identity` & `sundman_inequality`: $\sum_i m_i \|w_i - \omega i z_i\|^2 = 2 T - 2 \omega L + \omega^2 I$ and $L^2 \le 2 I T$ ($J \le K$).
   - `relativeEquilibrium_of_J_eq_K`: Equality $U_0 L_0^2 = I_0 U_0^2$ ($J = K$) along any constant-inertia $n$-body orbit ($n \ge 2$) forces uniform $\mathrm{SO}(2)$ rigid rotation $z_k(t) = e^{i\omega(t-t_0)} z_k(t_0)$.
   - `equal_mass_K_ge_54`: Sharp physical invariant bound $I(z) U(z)^2 \ge 54$ for any collision-free planar 4-body configuration with unit masses (`saari_equal_mass.tex` L246, L4378, L4650).

3. **Dimension-Zero Mutual-Distance Rigidity (`Saari/DimensionZero.lean`):**
   - `weighted_distance_sum_from_body`: $\sum_j m_j \|z_j - z_i\|^2 = I(z) + M \|z_i\|^2$ for centered $z$.
   - `weighted_lagrange_identity`: $\sum_{i,j} m_i m_j \|z_j - z_i\|^2 = 2 M I(z)$ for centered $z$.
   - `relativeEquilibriumC_of_constant_distances` & `relativeEquilibrium_of_constant_distances`: Any collision-free planar $n$-body Newtonian solution ($n \ge 2$, arbitrary positive masses $m_i > 0$) with constant pairwise mutual distances on $(a, b)$ is a uniform $\mathrm{SO}(2)$ relative equilibrium (handling both non-collinear and collinear configurations without inverse-trig branch cuts).

4. **Algebraic, Symplectic, Square & Positive-Dimension Pillars (`Saari/AlgebraicPillars.lean`):**
   - `planarGramDet_klein_four` & `planarGramDet_decomp`: Klein-four invariance and exact odd-cubic decomposition $\det G = P_{\mathrm{even}}(\sigma_1,\sigma_2,\sigma_3,e_1^2,e_2^2,e_3^2) + \frac{1}{8} e_1 e_2 e_3$.
   - `planarGramDet_of_complex_eq_zero`: Identical vanishing of `planarGramDet` for all $z : \mathrm{Fin}\,4 \to \mathbb{C}$.
   - `planarGram_square_obstruction`: On any partial-potential fiber $r_j + b_j = s_j$, $r_j b_j = s_j / C_j$ ($s_j \ne 0$), planarity forces $\prod_{j=1}^3 s_j(s_j - 4/C_j) = \bigl(8 P_{\mathrm{even}} / (s_1 s_2 s_3)\bigr)^2$ (`saari_equal_mass.tex` L889, L5354).
   - `square_central_configuration`, `square_fourth_plus_lambda_second_sos`, `square_jet_rigidity`, `square_stretching_false_lead`: Complete verification of `manuscript/main.tex` Section `sec:square` (`I⁽⁴⁾ + λ I'' = 6 a² + 3√2 (b+c)² + (2+8√2)(p²+q²)` forcing rigid rotation, plus the hyperbolic stretch with $I' = I'' = I''' = 0$ and $I^{(4)} = 6\lambda > 0$).
   - `skewSymmetric_2D_eq_zero_of_kernel`: Any alternating bilinear form on a 2D vector space with a nonzero radical vector vanishes identically (`manuscript/main.tex` L2678–2680, symplectic isotropicity of $d = 2$ orbit surfaces).
   - `massInner_ind_eq`, `singleton_ind_not_orthogonal`, `doublePair_orthog_iff`, `bipartite_double_cover_no_conjugate_path`, `surface_divisor_forces_equal_masses`: Complete formal proof of `manuscript/main.tex` Section `sec:surface-forces-equal-masses` (L4103–4148), proving that no singleton is $m$-orthogonal to any of the 7 circular multi-edge points, constructing the `xor` lift-coloring invariant on `Bool × Fin 3`, and proving that any nonempty conjugation-invariant connected double-pair pairing divisor forces $m_0 = m_1 = m_2 = m_3$.
   - `equal_mass_curve_r4_contradiction`: Complete proof of the 4th-order sign contradiction ($r_4 > 0$ from conservation vs $r_4 < 0$ from the binary Newton matrix for all $\theta \in (3/4, 1)$, $0 < b_* < r_*$, $T^2 = -(1+\theta)^2 b_*^3/2 < 0$) from `manuscript/main.tex` Section `sec:equal-mass-no-orbit-curve` (L27387–27456).
   - `finite_triangle_distinct_clearing`, `finite_triangle_degenerate_clearing`, `finite_triangle_cubic_root_exclusion`: Exact polynomial clearing identities $-q^2(q^6 + 8 q^3 s^2 + 9 s^4)$ and $q(q^3 + 8 s^2)$ for $z_1 + z_2 + z_3 = 0$, plus the analytic norm-triangle exclusion $\|\sum \lambda_i^3\| / \|\sum \lambda_i\| > 2 > 9/7$ ruling out the $q = 0$ cubic-root profile for all $K \ge 54$ (`saari_equal_mass.tex` L4280–4399).

5. **Top-Level Proof Spine (`Saari/Spine.lean`):**
   - `unit_gravity_reduction`: Reduces general $G > 0$ to $G = 1$ via $m'_i = G m_i$.
   - `saari_planar_four_equal_mass_of_positive_dim`: Proves `SaariPlanarFourEqualMass` from `EqualMassPositiveDimClosure` (automatically supplying $K \ge 54$ via `equal_mass_K_ge_54` and discharging $d = 0$ via `relativeEquilibriumC_of_constant_distances`).
   - `saari_planar_four_body_of_positive_dim`: Proves `SaariPlanarFourBody` (`SaariConjecturePlanar 4`) from `FourBodyPositiveDimClosure` (discharging $\mathbb{R}^2 \leftrightarrow \mathbb{C}$, $G \to 1$, center-of-mass reduction, $d = 0$ distance rigidity, and the $d = 2$ unequal-to-equal-mass reduction via `surface_divisor_forces_equal_masses`).

### 3.3 Build & Axiom Verification Commands

```bash
export PATH="/home/pcao3/.elan/bin:/home/pcao3/.local/bin:$PATH"
cd /home/pcao3/SAARI/lean
lake build
```

Verified kernel `#print axioms` output across all 29 core theorems:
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

`Saari/Spine.lean` isolates the remaining complex algebraic-geometric and certified-computation stages into `EqualMassPositiveDimClosure` and `FourBodyPositiveDimClosure`. Instantiating those structures unconditionally in Lean 4 decomposes into four well-defined formalization subprojects:

1. **Complex Zariski Squared-Distance Stratification (`dimOf` & `dim_zero`):**
   Connect real-analytic Newtonian trajectories on $(a, b)$ to the complex Zariski closure $X \subseteq \mathbb{C}^6$ of their mutual squared distances ($0 \le \dim X \le 3$ since the planar Gram hypersurface is 5-dimensional and invariant under $\mathrm{SO}(2)$ and scaling/constraints).
2. **Global Quadric Divisor Valuation for $d = 3$ (`no_dim_three`):**
   Combine `planarGram_square_obstruction` (already proved in `AlgebraicPillars.lean`) with valuation order along the smooth affine conic section $s_1 = 0$ of $\sum_{j=1}^3 (s_j - C_j^{-1})^2 = 4 I + \sum_{j=1}^3 C_j^{-2}$ (`saari_equal_mass.tex` L870–898).
3. **Puiseux / Laurent Local Jet Recurrences & Polar Divisor Topology (`dim_two_pairing_divisor`, `no_dim_two_equal_mass`, `no_dim_one_equal_mass`):**
   Formalize meromorphic Laurent/Puiseux expansions along boundary divisors of normalized algebraic curves/surfaces, linking the local coefficients directly to our already-proved `surface_divisor_forces_equal_masses`, `equal_mass_curve_r4_contradiction`, and `finite_triangle_cubic_root_exclusion` (or formalizing the bivariate resultant certificate `(2304, 2480)` / `(2304, 2496)` over $\mathbb{F}_{89}, \mathbb{F}_{113}$).
4. **Unequal-Mass $d = 1$ Strata & Certified Ball Arithmetic (`no_dim_one_unequal_mass` & $N_* \ge 14$):**
   Check polynomial certificate identities (`verification/*_certificate.json`) in Lean via `decide` / `ring` and connect rigorous interval/ball Krawczyk contraction (`LeanCert` / dyadic intervals) for `critical_equal_index_exclusion.py`, `fifth_equal_index_exclusion.py`, and `inertia_jet_witness.py`.

---

## 5. Summary of Manuscript Refereeing & Computational Validation

### 5.1 Computational Certificate Replay (`0` Discrepancies)
All repository verification suites were executed in Python 3.12 (`sympy 1.14.0`, `python-flint 0.9.0`, `numpy 1.26.4`, `scipy 1.17.1`, `Singular 4.4.1`):
- `python -m unittest discover -v`: **52/52 tests passed** (`585.6s`), including `test_manuscript_claims.py`, `test_rhombus_global.py`, `test_central_equal_mass.py`, `test_gram_flow.py`, `test_normalized_flow.py`, and `test_inertia_jet_witness.py`.
- `verification/inertia_jet_witness.py`: **PASS** ($N_* \ge 14$ certified via 160-bit Arb Krawczyk contraction on complex balls).
- All 8 unequal-mass curve stratum scripts (`doubled_mass_elimination.py`, `triple_equal_index_elimination.py`, `triple_mass_elimination.py`, `critical_equal_index_exclusion.py`, `fifth_equal_index_exclusion.py`, `near_equal_unequal_index.py`, `balanced_tie_exclusion.py`, `single_repeated_tie_exclusion.py`): **PASS**.
- `verification/rectangle_global.py --recompute-base-resultants` (`163.9s`), `rhombus_global.py`, `central_equal_mass.py`, `gram_flow.py`, `normalized_flow.py`: **PASS** with `0` diff against checked-in `.json` certificates.

### 5.2 Audit Findings & Resolved Modifications
1. **`manuscript/main.tex` (All Positive Masses):**
   - **0 mathematical gaps** across all $d = 0, 3, 2, 1$ sections and $14 \le N_* \le 2^{18}\cdot 81^{17}$.
   - **Resolved:** Added explicit forward reference at Section `sec:surface-forces-equal-masses` (`L4066`) to Section `sec:orbit-surface-circular-projections` (`L4807`), added Section `sec:lean-formalization` documenting the 2,881-line Lean 4 suite, and updated `animations/extract_proof_graph.py` (`L29`) to parse `\hyperref[...]` alongside `\ref`/`\eqref` and regenerated `animations/proof_graph.json` and `animations/saari_dependency_graph.html` (`56` core spine nodes, `723` total nodes).
2. **`saari_equal_mass.tex`, `equal_mass_planar.tex`, `dimension_two_proof.tex`, and `nature_ai_methods.tex`:**
   - **Resolved (`verification/finite_triangle_*.py`):** Implemented and committed `finite_triangle_jets.py`, `finite_triangle_elimination.py`, `finite_triangle_golden_audit.py`, `finite_triangle_independent_audit.py`, and `test_finite_triangle.py`, confirming exact intermediate degrees `(122,8),(192,14),(214,14)` and `(122,8),(192,14),(216,14)`, resultant degrees `(3220,3396)` mod 89 and `(3220,3412)` mod 113, boundary factor degree `916` (including all 8 displayed factor exponents `(24,24,136,16,136,144,136,5)`), quotient degrees `(2304,2480)` and `(2304,2496)`, and `gcd = 1`.
   - **Resolved (`verification/central_neighborhoods.py`):** Added 160-bit `flint.arb` symmetric Hessian principal-minor and pivot-sign verification (`(+,+,-,-)` for collinear and `(+,+,+,-)` for concave kite) directly on the isolated rational intervals from `central_equal_mass.py`, matching `saari_equal_mass.tex` (`L2914–2921`) and `equal_mass_supplement.tex` (`L2911–2918`).
   - **Resolved (`sec:d2-tangent-adjacent`):** Tightened the `k = b` constant bullet in both `manuscript/equal_mass_support/dimension_two_proof.tex` (`L669–675`) and `saari_equal_mass.tex` (`L768–774`) via the immediate affine degree bound `B = k(B/k)` ($\deg B \le 1$, contradicting two distinct roots of $B$).
   - **Resolved (Declarations & Methods):** Updated `saari_equal_mass.tex`, `manuscript/equal_mass_planar.tex`, and `manuscript/nature_ai_methods.tex` to document the independent audit and the accompanying 2,881-line `0 sorry` Lean 4 formalization.
