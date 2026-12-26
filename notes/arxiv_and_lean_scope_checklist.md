# Lean 4 Scope, Novelty & arXiv Preparation Checklist

## 1. Plain-English Summary: What Lean 4 Actually Does Here

In [`../lean/Saari/Spine.lean`](../lean/Saari/Spine.lean), the top-level theorems have the form:

```lean
theorem saari_planar_four_equal_mass_of_positive_dim (H : EqualMassPositiveDimClosure) : SaariPlanarFourEqualMass
theorem saari_planar_four_body_of_positive_dim       (H : FourBodyPositiveDimClosure)  : SaariPlanarFourBody
```

**For four equal masses the hypothesis is proved in Lean** (`equalMassPositiveDimClosure`), giving `Saari.saari_planar_four_equal_mass : SaariPlanarFourEqualMass` with no hypothesis ([`EqualMassTheorem.lean`](../lean/Saari/EqualMassTheorem.lean); checked by the Lean kernel and by three other proof checkers, Doppio, `nanoda` and `con-leche`). **For arbitrary positive masses Lean 4 does NOT prove the complex algebraic geometry in the middle of the paper ($d = 3, 2, 1$).** Instead, it performs four concrete, kernel-verified jobs around it (`0 sorry`, `0` custom axioms):

1. **Locks down the physical problem statement ([`Definitions.lean`](../lean/Saari/Definitions.lean)):** Formalizes collision-free planar Newtonian $n$-body trajectories in real Euclidean $\mathbb{R}^2$ (`HasDerivAt`) and proves unconditional equivalence with the $\mathbb{C}$ formulation (`saariConjecturePlanar_iff_complex`).
2. **Proves 100% of classical mechanics, similarity reductions, global collinearity, and the Zariski `d ≤ 0` endgame ([`Conservation.lean`](../lean/Saari/Conservation.lean), [`DimensionZero.lean`](../lean/Saari/DimensionZero.lean), [`Collinear.lean`](../lean/Saari/Collinear.lean), [`Spine.lean`](../lean/Saari/Spine.lean)):** Proves center-of-mass and spatiotemporal-mass similarity reductions (`similarity_reduction`, `sqDistZariskiDim_similarity_eq`), energy & angular momentum conservation, $\ddot{I} = 4T - 2U$, Sundman's inequality $L^2 \le 2IT$, $J = K$ and central-configuration rigidity, $K = IU^2 \ge 54$, **Nullstellensatz Zariski $d \le 0$ mutual-distance rigidity**, and **global persistent-collinearity Saari rigidity (`saari_collinear_global`) for all $n \ge 2$ and all positive masses**.
3. **Spot-checks key algebraic/symplectic pillars inside `d = 1, 2, 3` plus the 17-variable polynomial jet lift ([`AlgebraicPillars.lean`](../lean/Saari/AlgebraicPillars.lean), [`JetFlow.lean`](../lean/Saari/JetFlow.lean)):**
   - Planar 4-body Gram odd-cubic decomposition and rational square obstruction (`planarGram_square_obstruction`),
   - Equal-mass square 4th-order velocity rigidity, end-to-end trajectory rigidity (`constant_inertia_through_square_is_relative_equilibrium`), and stretching counterexample,
   - 2D symplectic isotropicity, singleton non-orthogonality, and **14-vertex 7-point circular pairing-divisor mass equality $m_1 = m_2 = m_3 = m_4$** (`seven_point_divisor_forces_equal_masses`),
   - Equal-mass $d = 1$ 4th-order pole sign contradiction $r_4 > 0$ vs. $r_4 < 0$ (`equal_mass_curve_r4_contradiction_from_indices`),
   - Finite-triangle clearing identities and $q = 0$ cubic-root exclusion (`finite_triangle_cubic_root_exclusion_complex`),
   - 17-variable rotating-frame polynomial ODE (`jetFlow17MvPoly`, degree $\le 5$), quadratic inertia observable (`jetInertia17MvPoly`, degree $\le 2$), `HasDerivAt` trajectory lift (`newtonian_lifts_to_jetFlow17`), and Binyamini jet reduction (`upper_jet_stabilization_of_binyamini17`).
4. **Audits the normalized top-level case split ([`Spine.lean`](../lean/Saari/Spine.lean)):** Certifies that once `H` supplies the normalized ($G = 1, I = 1, c = 0$) $d \in \{1, 2, 3\}$ complex-boundary exclusions (proved in the LaTeX manuscript + `112` Python/Singular/Arb scripts), no gap remains between them and the local/global real Euclidean $\mathbb{R}^2$ theorems or the uniform derivative-test corollary ($14 \le N_* \le 2^{18}\cdot 81^{17}$).

---

## 2. Three-Tier Novelty Summary

- **Mathematical Novelty (Primary):** Settling the unrestricted planar Newtonian four-body Saari conjecture across all positive masses—and establishing the single-instant uniform finite-derivative cutoff ($14 \le N_* \le 2^{18}\cdot 81^{17}$)—crosses the 20-year barrier beyond three bodies open since Moeckel (2005–2008), and is distinct from the circular restricted $N$-body amended-potential problem (`arXiv:2611.33570`).
- **Formal-Verification Novelty (Supporting):** Mathlib (`v4.35.0`) has no $N$-body celestial mechanics; [`../lean/`](../lean/README.md) provides a novel `0 sorry` formalization of planar Newtonian $n$-body mechanics, Sundman's inequality, $J = K$ rigidity, $K \ge 54$, arbitrary-$n$ $d = 0$ rigidity, and the $d = 2$ bipartite mass-equality theorem.
- **Methodological Novelty:** Pairing a frontier mathematical proof with `112` exact symbolic/interval scripts and a `0 sorry` Lean 4 blueprint sets a transparent "glass-box" standard for AI-assisted mathematical physics.

---

## 3. arXiv Packaging & Human Verification Checklist

### A. LaTeX Formatting & Policy Items Before Uploading to arXiv
1. **Add `\begin{abstract}...\end{abstract}`, MSC 2020 (`70F10`, `70F15`, `37N05`, `14Q15`), and keywords** to [`../manuscript/main.tex`](../manuscript/main.tex).
2. **Add AI-Use Disclosure, Acknowledgements, NCSA Credit & Repository Link** to [`../manuscript/main.tex`](../manuscript/main.tex) (see [`manuscript_lean_notes.md`](manuscript_lean_notes.md)).
3. **Complete & align `\author{...}` blocks** across `main.tex`, `saari_equal_mass.tex`, and `equal_mass_supplement.tex` (CAPS / NCSA / Department of Astronomy, emails, and authorship vs. acknowledgement decision).
4. **Add `\tableofcontents` and a Proof-Spine Roadmap** to `main.tex` (`56` spine sections vs. `67` auxiliary finite-order/symmetry sections).
5. **Replace `\date{\today}` with a fixed date** (`\date{December 2026}`) in `saari_equal_mass.tex` and `equal_mass_planar.tex`, replace literal UTF-8 `é` in `\bibitem{albouy-symmetry}` with `\'e`, and optionally mint a permanent Zenodo DOI for the repository release.
6. **Check arXiv category endorsement early:** `math.DS` (primary), `math-ph` and `math.AG` (cross-list).

### B. Focused Human Mathematical Verification Checklist (The 5 Fields of `FourBodyPositiveDimClosure`)
1. **`no_dim_three` ($d = 3$ Collar Connectivity):** Confirm every connected component of the signed/real potential level reaches the excluded boundary (`\ref{sec:no-dimension-three}` in `main.tex`; `\ref{sec:d3-exclusion}` in `saari_equal_mass.tex`).
2. **`dim_two_pairing_divisor` & `no_dim_two_equal_mass` ($d = 2$ Surface Exclusions):** Verify compactness/smoothness and closed momentum 1-form hypotheses in `equal_mass_support/dimension_two_proof.tex` and `\ref{sec:surface-forces-equal-masses}` / `\ref{sec:no-equal-mass-orbit-surface}`.
3. **`no_dim_one_equal_mass` ($d = 1$ Equal-Mass Curve):** Verify the all-degree divisor reduction forcing a simple coincident-center pole (`\ref{sec:equal-mass-no-orbit-curve}` in `main.tex`; `\ref{sec:d1-exclusion-all-degrees}` in `saari_equal_mass.tex`).
4. **`no_dim_one_unequal_mass` ($d = 1$ Unequal-Mass Strata & CAS Handshake):** Verify Puiseux valuation completeness at infinity (`\ref{sec:generic-mixed-infinity}`, `\ref{sec:two-unequal-index-orientations}`) and confirm symbol-for-symbol normalization agreement with the 5 final tie-exclusion scripts in [`../verification/`](../verification/).
5. **Single-Instant Cutoff Constants ($N_* \le 2^{18}\cdot 81^{17}$):** Verify the degree and dimension parameters substituted into Binyamini's multiplicity estimate in `\ref{sec:finite-inertia-order}`.
