# AIProver Lean 4 & Manuscript Proof Verification Report (`arXiv:2610.05367`)

**Date:** December 5, 2026  
**Protocol Reference:** *AIProver: Agentic Auto-Formalization of Mathematical Research via Certificate-Driven Evolving Harness* (`arXiv:2610.05367`, Sec. 3, Sec. 4.2.1, App. A.4, App. B, App. F)  
**Toolchain:** `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`  
**Snapshot note:** All file, line, and theorem counts below record the suite as audited on this date (`8` Lean files, `6,474` lines, `30` flagship theorems). The current [`../lean/`](../lean/README.md) directory is a larger suite (`327` modules, `157,627` lines, Lean `v4.35.0`, Mathlib `v4.35.0`) that proves the four-equal-mass theorem with no hypothesis (`Saari.saari_planar_four_equal_mass`); the harness was not rerun on it, and its build is not warning-free. See [`../lean/README.md`](../lean/README.md) for the current inventory.

---

## Executive Summary & Final Gate Certificates

- **(a) Type-Correctness ($\xi_{\mathrm{TC}} = 1$ — PASS):** `lake build` (`2,998` jobs) and `make lean-verify` succeed with `0` errors and `0` warnings.
- **(b) Completeness & Disqualified-Construct Gate ($\xi_{\mathrm{CP}} = 1$ — PASS):** Across all `8` Lean files (`6,474` lines): `0 sorry`, `0 admit`, `0` custom `axiom`s, `0 native_decide`, `0 maxHeartbeats 0`, and `0` bare `trivial` proofs; `30/30` flagship theorems depend strictly on Lean's standard foundational axioms `{Classical.choice, Quot.sound, propext}`.
- **(b+) Automation Non-Triviality Probe ($\xi_{\mathrm{probe}} = 1$ — PASS):** `30/30` flagship theorems resisted single-shot tactic automation (`tauto`, `simp_all +arith`, `noncomm_ring`, `decide`, `grind`) in [`../lean/aiprover_harness.py`](../lean/aiprover_harness.py) (`make lean-aiprover`).
- **(c) Semantic Correctness ($\xi_{\mathrm{SC}} = 1$ — PASS):** Isolated two-phase blind back-translation (`NL ↔ NL'`) from comment-stripped Lean sources verified all original and newly added declarations (`24/24` new/updated declarations and all closure fields) across all 7 `playbook.md` failure modes (gloss vs. notion, under-specification, over-generalization & negative-position polarity, numeric types/coercions, scaling conventions, representation drift, and vacuity/junk derivatives).
- **(d) Proof Faithfulness ($\xi_{\mathrm{PF}} = 1$ — PASS):** Mathematical proofs in [`../manuscript/main.tex`](../manuscript/main.tex) and [`../saari_equal_mass.tex`](../saari_equal_mass.tex), CAS/interval handshakes in [`../verification/`](../verification/), and Lean formalization boundaries were audited and synchronized.

---

## 1. Impact on the Paper's Conclusions

**All mathematical and methodological conclusions of the papers remain unchanged (with stronger supporting formal evidence):**

1. **Mathematical theorems & bounds ([`../manuscript/main.tex`](../manuscript/main.tex) L16–110, [`../saari_equal_mass.tex`](../saari_equal_mass.tex) L38–88):**
   - The main theorems (every collision-free planar Newtonian four-body constant-inertia solution is a uniform $\mathrm{SO}(2)$ relative equilibrium, both for four equal masses and for all positive masses) and the uniform single-instant derivative-cutoff bounds ($14 \le N_* \le 2^{18}\cdot 81^{17}$) are **completely unchanged**.
   - The refereeing audit found **zero mathematical gaps or unclosed case splits** across the $d \le 3$, $d = 3, 2, 1$, resultant, and Arb interval proofs. Removing a stale pre-solution paragraph in [`../manuscript/equal_mass_supplement.tex`](../manuscript/equal_mass_supplement.tex) (L5650–5656) eliminated an older draft artifact that contradicted the supplement's own $d = 2$ exclusion proof immediately following it.
2. **Verification scope & methods conclusions ([`../manuscript/main.tex`](../manuscript/main.tex) L31207–31325, [`../manuscript/nature_ai_methods.tex`](../manuscript/nature_ai_methods.tex) L140–184, [`../manuscript/nature_ai_methods_condensed.tex`](../manuscript/nature_ai_methods_condensed.tex) L227–284):**
   - The qualitative epistemic status of the full four-body proof is **unchanged**: Lean 4 still does *not* prove the global positive-dimension ($d \in \{1, 2, 3\}$) complex algebraic-geometric/CAS exclusions or Binyamini's general multiplicity theorem, so the complete four-body proof remains a prose + 112-script CAS/Arb + partial Lean 4 argument awaiting independent human peer review.
   - Quantitatively, the unformalized boundary is narrower: global persistent collinearity ([`../lean/Saari/Collinear.lean`](../lean/Saari/Collinear.lean)), the 17-variable degree-$\le 5$ rotating-frame polynomial ODE lift ([`../lean/Saari/JetFlow.lean`](../lean/Saari/JetFlow.lean)), and the $(G = 1, I = 1, c = 0)$ similarity normalizations ([`../lean/Saari/Conservation.lean`](../lean/Saari/Conservation.lean), [`../lean/Saari/Spine.lean`](../lean/Saari/Spine.lean)) are now unconditionally kernel-verified in Lean (`6,474` lines, up from `4,370`).

---

## 2. Lean 4 Semantic & Proof-Faithfulness Findings and Resolutions

### `[SC-1]` Negative-Position Scaling & Polarity Alignment in `Spine.lean` — **RESOLVED**
- **Finding:** `EqualMassPositiveDimClosure` and `FourBodyPositiveDimClosure` appear in *negative* position (hypotheses of the top-level reduction theorems), yet previously quantified over unnormalized masses `m₀ > 0` / arbitrary total mass `M` and arbitrary constant inertia `I₀` (requiring a hybrid unit-mass `54 ≤ I_{(1,1,1,1)} U_{(1,1,1,1)}^2` condition alongside mass-`m₀` dynamics in `no_dim_one`), whereas [`../saari_equal_mass.tex`](../saari_equal_mass.tex) normalizes $G = 1, m_i = 1, c = 0, I = 1$ and [`../manuscript/main.tex`](../manuscript/main.tex) normalizes $G = 1, \sum m_i = 1, c = 0, I = 1$.
- **Resolution (`0 sorry`):**
  1. Proved general Kepler spatiotemporal-mass similarity scaling `similarity_reduction` in [`../lean/Saari/Conservation.lean`](../lean/Saari/Conservation.lean) ($\alpha = \sqrt{G/(\mu r^3)}$, $m'_i = \mu m_i$, $Z_i(\tau) = r^{-1} z_i(\tau/\alpha)$, scaling inertia by $\mu/r^2$ and preserving `IsRelativeEquilibriumC`).
  2. Proved coordinate-ring Zariski dimension invariance `sqDistZariskiDim_similarity_eq` in [`../lean/Saari/Spine.lean`](../lean/Saari/Spine.lean) via an explicit $\mathbb{C}$-algebra automorphism of $\mathbb{C}[s_0,\dots,s_5]$ and `ringKrullDim_eq_of_ringEquiv`.
  3. Normalized `EqualMassPositiveDimClosure` to **`G = 1`, `m = (1,1,1,1)`, `c = 0`, `I = 1`** (supplying `54 ≤ U²` directly) and `FourBodyPositiveDimClosure` to **`G = 1`, `totalMass m = 1`, `c = 0`, `I = 1`** (reducing equal-mass subcases inside Lean via `unit_mass_of_quarter_mass`).

### `[SC-2]` Local Relative-Equilibrium Central-Configuration Completeness — **RESOLVED**
- **Finding:** Local `IsRelativeEquilibrium` stated uniform $\mathrm{SO}(2)$ rotation in the center-of-mass frame without explicitly bundling $\omega \ne 0$, linear center-of-mass drift, or the central-configuration force law.
- **Resolution (`0 sorry`):** Proved `constant_inertia_phase_bounds`, `relativeEquilibriumC_is_central_configuration`, and `relativeEquilibrium_is_central_configuration` in [`../lean/Saari/Conservation.lean`](../lean/Saari/Conservation.lean), proving unconditionally for all $n \ge 2$ that every Newtonian trajectory satisfying `IsRelativeEquilibrium` automatically has $\omega \ne 0$, uniform linear center-of-mass motion, and `newtonianAccel G m (q t) i = -(ω ^ 2) • (q t i - centerOfMass m (q t))`.

### `[PF-1]` Unconditional Global Collinear Saari Theorem (`Saari/Collinear.lean`) — **NEW MODULE (`0 sorry`)**
- **Finding:** Persistent collinearity (`sec:persistent-symmetry`; Diacu–Pérez-Chavela–Santoprete 2005) is used in the setup of both manuscripts to guarantee noncollinear points on any nonrigid orbit, yet was previously unformalized.
- **Resolution (`0 sorry`):** Added [`../lean/Saari/Collinear.lean`](../lean/Saari/Collinear.lean) (`659` lines), proving `saari_collinear_local_of_globalC` and `saari_collinear_global` in full generality for **all $n \ge 2$ and all positive masses $m_i > 0$**, completely free of inverse trigonometric branch cuts.

### `[PF-2]` 17-Variable Rotating-Frame Polynomial ODE & Binyamini Jet Reduction (`Saari/JetFlow.lean`) — **NEW MODULE (`0 sorry`)**
- **Finding:** `FourBodyJetClosure.upper_jet_stabilization` was previously a black-box four-body hypothesis at $2^{18}\cdot 81^{17}$, leaving the polynomial-ODE reduction of `sec:finite-inertia-order` ([`../manuscript/main.tex`](../manuscript/main.tex) L29816–29862) outside Lean.
- **Resolution (`0 sorry`):** Added [`../lean/Saari/JetFlow.lean`](../lean/Saari/JetFlow.lean) (`784` lines) and wired it into [`../lean/Saari/Spine.lean`](../lean/Saari/Spine.lean):
  - Formalized `jetFlow17MvPoly` and `jetInertia17MvPoly` in `MvPolynomial (Fin 17) ℝ`,
  - Kernel-proved `jetFlow17MvPoly_totalDegree_le_five` ($\delta \le 5$), `jetInertia17MvPoly_totalDegree_le_two` ($\deg P \le 2 \le 17$), and `binyamini_four_body_bound_eq` ($2^{17+1}(17 + 16\cdot 4)^{17} = 2^{18}\cdot 81^{17}$),
  - Kernel-proved `newtonian_lifts_to_jetFlow17` (`HasDerivAt` integral-curve lifting of every collision-free 4-body Newtonian solution, covering collinear states as well),
  - Kernel-proved `upper_jet_stabilization_of_binyamini17` and `saari_uniform_jet_cutoff_of_binyamini17` reducing the upper jet cutoff directly to `BinyaminiPolyJetBound17` (Binyamini 2016, *Duke Math. J.* 165, Cor. 1, with `aeval (γ t₀) P = 0` included so equilibrium trajectories $V(\gamma(t_0)) = 0$ are also covered by ODE uniqueness).

---

## 3. Manuscript Refereeing & CAS/Interval Handshake Audit

### Verified Mathematical Pillars
1. **Setup, Irreducibility, Square Classes & $d \le 3$:**
   - Real-analyticity of collision-free Newtonian solutions implies irreducibility of the squared-distance Zariski closure $V \subset \mathbb{C}^6$ and its signed-distance finite cover $V'$.
   - Square-class Kummer 2-group independence (`sec:persistent-rank-one`) and order-59 Wronskian zero-kinetic projective velocity exclusion (`affine_line_potential.py`: $\ell \le 6 \implies (3\ell^2 + \ell)/2 \le 57$, inertia order $57 + 2 = 59$) are mathematically sound and yield $\dim_{\mathbb{C}} V \le 3$.
2. **Dimension $d = 3$ Exclusions (General & Equal Masses):**
   - *General masses (`sec:no-dimension-three`):* Bertini regularity of generic hyperplane slices of the signed-potential hypersurface, smooth collar continuation to the smooth affine conic connecting $\varepsilon_{14} = \pm 1$, and exclusion of generic adjacent collision boundary points via `adjacent_boundary.py` hold for all positive masses.
   - *Equal masses (`sec:d3-exclusion`):* Morse indices on normalized shape space $\mathbb{CP}^2 \setminus \Delta$ (square $0$, concave kite $1$, centered equilateral triangle $2$, collinear $2$) give attaching spheres of codimension $3 - \mathrm{ind} \ge 1$ in the 2-manifold boundary (codimension $\ge 2$ in the 3-manifold sublevel), preserving $S_4$-transitivity on regular noncollinear level components containing a nonsquare rectangle excluded by `rectangle_global.py`.
3. **Dimension $d = 2$ Exclusions:**
   - *General-to-equal-mass forcing (`sec:surface-forces-equal-masses`):* Closedness of the canonical momentum 1-form on the smooth projective normalization $\widetilde{S}$, residue pairing on boundary divisors, Hodge-index / ample $(1,1)$ connectedness of the circular multi-edge pullback divisor, and the 14-vertex bipartite conjugation double-cover argument forcing $m_1 = m_2 = m_3 = m_4$ (`seven_point_divisor_forces_equal_masses`) are complete.
   - *Equal-mass surface exclusion (`dimension_two_proof.tex`):* Tangential vs. radial collision graph exclusions (finite binary, finite triangle, four-body homothety, coincident-center infinity) are sound and synchronized verbatim across `saari_equal_mass.tex` and `manuscript/equal_mass_support/dimension_two_proof.tex`.
4. **Dimension $d = 1$ Strata, Resultants & Arb Box Handoffs:**
   - Exhaustiveness of the 5-stratum partition of $(0,\infty)^4 / S_4$: $(a,a,a,a)$, $(a,a,a,b)$, $(a,a,b,b)$, $(a,a,b,c)$ ($b \ne c$, including the balanced tie $2a = b + c$), and distinct $(a,b,c,d)$.
   - Equal-mass finite-triangle resultant handshakes (`finite_triangle_jets.py`, `finite_triangle_elimination.py`, `finite_triangle_golden_audit.py`, `finite_triangle_independent_audit.py`) cover all degenerate/boundary loci ($J = 0$, $u = 0$, $u = \pm 1$, $cq^2 = 1$, $a = 0$, and Sylvester leading-coefficient drops via full $22\times 22$ matrix rank checks).
   - Unequal-mass interval covers (`near_equal_unequal_index.py` on spread $\le 1.0063$, `balanced_tie_exclusion.py` on $[1.0032, \infty)$ with strictly overlapping handoff $[1.0032, 1.0063]$, and `single_repeated_tie_exclusion.py` across $(0, 2^{-9}] \cup [2^{-9}, 2^{20}] \cup [2^{20}, \infty)$ handing sub-boxes with spread $< 1.0063$ to `near_equal_unequal_index.py`) are gapless.
5. **Uniform Single-Instant Derivative Cutoff ($14 \le N_* \le 2^{18}\cdot 81^{17}$):**
   - Hand-recomputed Binyamini (2016, `arXiv:1406.1858`, Cor. 1) $2^{n+1}(d + (n-1)(\delta - 1))^n$ at $n = 17, \delta = 5, d = 17 \ge n - 1 = 16$: $2^{18}(17 + 16\cdot 4)^{17} = 2^{18}\cdot 81^{17}$, paired with the 160-bit Arb Krawczyk witness of order 13 in `inertia_jet_witness.py`.

### Manuscript, Verification & Editorial Fixes Applied
1. [`../manuscript/equal_mass_supplement.tex`](../manuscript/equal_mass_supplement.tex): Removed stale pre-solution transitional paragraph above `\input{equal_mass_support/dimension_two_proof.tex}` (L5650), replaced placeholder `\author{Working research note}` (L21), clarified fixed-order minor scope of $\Phi = 0$ (L1655), and clarified superseding of the generic-fibre route (L4106).
2. [`../manuscript/equal_mass_support/dimension_two_proof.tex`](../manuscript/equal_mass_support/dimension_two_proof.tex): Synchronized all 3 expanded local proof paragraphs from `saari_equal_mass.tex`.
3. [`../manuscript/main.tex`](../manuscript/main.tex) & [`../saari_equal_mass.tex`](../saari_equal_mass.tex): Added spine cross-references `\ref{sec:generic-mass-saari}`, `\ref{sec:equal-smaller-cycle-binary}`, and `\ref{sec:unequal-index-degree}`, explicit real-analyticity irreducibility justification, near-equal spread $< 1.0063$ handoff note in `\ref{sec:single-repetition-completion}`, fixed-order $\Phi = 0$ scope clarifications, and synchronized `\ref{sec:lean-formalization}` + acknowledgements across all manuscripts.
4. [`../verification/`](../verification/): Fixed docstring misattribution in [`../verification/normalized_flow.py`](../verification/normalized_flow.py) and added Python `< 3.8` `math.comb` fallbacks (`sympy.binomial`) in [`../verification/central_triangle_frame.py`](../verification/central_triangle_frame.py), [`../verification/macaulay_certificate.py`](../verification/macaulay_certificate.py), and [`../verification/central_equal_mass.py`](../verification/central_equal_mass.py).

---

## 4. Final Lean 4 Module & Certificate Inventory

| File | Lines | `sorry` | Custom Axioms | Scope |
|---|---:|---:|---:|---|
| [`../lean/Saari/Definitions.lean`](../lean/Saari/Definitions.lean) | 354 | 0 | 0 | Audited local `(a,b)` & global `ℝ` definitions (`Plane = ℝ²` & `ℂ`), `SaariUniformJetCutoffFourBody`, `saariConjecturePlanar_iff_complex` |
| [`../lean/Saari/Conservation.lean`](../lean/Saari/Conservation.lean) | 1,692 | 0 | 0 | `unit_gravity_reduction`, `similarity_reduction`, CoM reduction, conservation laws, Lagrange–Jacobi, `constant_inertia_phase_bounds`, Sundman, $J=K$ rigidity, `relativeEquilibrium_is_central_configuration`, $K \ge 54$, global `ℝ` gluing |
| [`../lean/Saari/DimensionZero.lean`](../lean/Saari/DimensionZero.lean) | 417 | 0 | 0 | Weighted Lagrange identities & branch-cut-free $d = 0$ rigidity (`relativeEquilibrium_of_constant_distances`) for all $n \ge 2$, $m_i > 0$ |
| [`../lean/Saari/Collinear.lean`](../lean/Saari/Collinear.lean) | 659 | 0 | 0 | **New:** Unconditional global collinear Saari theorem (`saari_collinear_global`) for all $n \ge 2$, $m_i > 0$ |
| [`../lean/Saari/AlgebraicPillars.lean`](../lean/Saari/AlgebraicPillars.lean) | 1,578 | 0 | 0 | Planar Gram square obstruction, full equal-mass square rigidity, 14-vertex 7-point circular pairing-divisor equal-mass forcing, $d=1$ $r_4$ sign contradiction, finite-triangle $q=0$ exclusion |
| [`../lean/Saari/JetFlow.lean`](../lean/Saari/JetFlow.lean) | 784 | 0 | 0 | **New:** 17-variable rotating-frame polynomial ODE (`jetFlow17MvPoly`, deg $\le 5$), `jetInertia17MvPoly` (deg $\le 2$), `newtonian_lifts_to_jetFlow17`, `upper_jet_stabilization_of_binyamini17` |
| [`../lean/Saari/Spine.lean`](../lean/Saari/Spine.lean) | 940 | 0 | 0 | Zariski ideal & Krull dim (`sqDistZariskiDim`), `sqDistZariskiDim_similarity_eq`, Nullstellensatz $d \le 0$ bridge, normalized ($G=1, I=1, c=0$) equal-mass & 4-body reductions, `saari_uniform_jet_cutoff_of_binyamini17` |
| [`../lean/Saari.lean`](../lean/Saari.lean) | 50 | 0 | 0 | Root umbrella module |
| **Total** | **6,474** | **0** | **0** | **`make lean-verify` & `make lean-aiprover` PASS (`30/30` flagship theorems)** |
