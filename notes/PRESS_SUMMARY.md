# Press Summary: *The Impossible Dance*

**After 56 Years, Researcher and AI Agents Crack Newton’s Planar Four-Body “Impossible Dance”**

*A new open-source working proof—backed by 112 replayable symbolic and interval-arithmetic certificates and a 8,656-line Lean 4 formalization of its mechanical core and proof spine—shows that four gravitating bodies in a plane with any positive masses can never change shape while keeping a constant moment of inertia, crossing the 20-year barrier beyond three bodies.*

- **Author:** Ayan Mitra (University of Illinois Urbana-Champaign, IL, USA)
- **Collaborating Verification & HPC Lead:** Phuong M. Cao (National Center for Supercomputing Applications, UIUC)
- **Repository:** <https://github.com/am610/SAARI>
- **Project Webpage & Visuals:** <https://saariproject.web.illinois.edu/>
- **Full Media & Press Kit (Photos, 1080p Video, Bios, FAQ, Print Figures):** [`../press-kit/`](../press-kit/) · [`../press-kit/index.html`](../press-kit/index.html)
- **Primary Manuscripts:** [`../manuscript/main.tex`](../manuscript/main.tex) (all positive masses & derivative cutoff) · [`../saari_equal_mass.tex`](../saari_equal_mass.tex) / [`../manuscript/equal_mass_planar.tex`](../manuscript/equal_mass_planar.tex) (self-contained equal-mass proof)

---

## One-Paragraph Summary

**Can four gravitating stars or spacecraft continuously change their formation while keeping their overall spread—their moment of inertia—perfectly constant?** Posed by mathematician Donald G. Saari in 1969/1970 and settled for three bodies by Richard Moeckel two decades ago, the four-body problem has stood as a benchmark barrier in celestial mechanics because moving from three to four bodies doubles the pairwise mutual distances from three to six. In a new open-source working manuscript (*The Impossible Dance*, [`../manuscript/main.tex`](../manuscript/main.tex)), University of Illinois researcher Ayan Mitra, working with agentic AI systems, presents a proposed complete proof that **every collision-free planar Newtonian four-body motion with constant center-of-mass moment of inertia must rotate rigidly like a wheel, for every positive choice of the four masses**. The manuscript further proves a **single-instant rigidity law**: vanishing of a uniform finite number $N_*$ of inertia derivatives at one collision-free instant already forces rigid rotation across all positive mass vectors, with **at least 14 derivatives required** ($14 \le N_* \le 2^{18}\cdot 81^{17}$) due to a newly certified 13th-order unequal-mass "false-equilibrium" configuration. Every computational elimination and interval bound is accompanied by 112 replayable open-source verification scripts ([`../verification/`](../verification/)) and a 8,656-line `0 sorry` Lean 4 formalization ([`../lean/`](../lean/)) of the mechanical foundations, $d = 0$ mutual-distance rigidity, key algebraic and symplectic obstructions, and the dimension-stratified proof spine.

---

## Three Key Advances

### 1. Crossing the 20-Year Four-Body Barrier in Celestial Mechanics
In center-of-mass coordinates, the scalar moment of inertia $I(t) = \sum_{i=1}^n m_i |q_i(t)|^2$ measures the overall spread of a gravitating system. When Chenciner and Montgomery discovered the three-body figure-eight choreography in 2000—whose moment of inertia stays *nearly* constant while the three bodies weave a nonrigid braid—interest surged in Saari’s 1969/1970 question of whether an *exact* constant-inertia nonrigid dance is possible. McCord (2004) and Moeckel (2005, 2008) ruled this out for three bodies, where three mutual distances determine a single triangle. For **four positive-mass bodies**, six mutual distances interact subject to a cubic Cayley–Menger / Gram determinant, allowing complex algebraic distance closures of dimensions $d \in \{0, 1, 2, 3\}$, finite three-body complex triangles, and resonant binary pairs at infinity. *The Impossible Dance* eliminates every positive-dimensional stratum ($d = 3, 2, 1$) across all five positive-mass equality patterns (`[4]`, `[2+2]`, `[3+1]`, `[2+1+1]`, and `[1+1+1+1]`).

### 2. A Single-Instant “14-Derivative Cosmic Snapshot” Test
Classical formulations of Saari’s conjecture require watching $I(t)$ remain constant along an entire time interval. Combining the main theorem with polynomial vector-field multiplicity bounds (following Binyamini, 2016) and a 160-bit `flint.arb` Krawczyk contraction witness ([`../verification/inertia_jet_witness.py`](../verification/inertia_jet_witness.py)), the manuscript establishes a uniform finite derivative cutoff $N_*$:
- Checking a finite number of derivatives $I'(0) = I''(0) = \dots = I^{(N_*)}(0) = 0$ at **one single collision-free instant** suffices to lock any planar four-body system with positive masses into a relative equilibrium ($N_* \le 2^{18}\cdot 81^{17}$).
- Conversely, **13 derivatives are provably insufficient**: an explicit collision-free positive-mass state cancels $I'(0) = \dots = I^{(13)}(0) = 0$ while $I^{(14)}(0) < 0$ pulls it off the constant-inertia surface ($N_* \ge 14$).

### 3. “Glass-Box” Human–AI Mathematical Research
Rather than releasing an unverified narrative draft, the project pairs human problem formulation and architectural direction with multi-agent symbolic, numerical, and formal verification:
- **Reproducible Symbolic & Interval Certificates ([`../verification/`](../verification/)):** 112 Python, Singular, and FLINT/Arb scripts (`20,187` lines of code; `61/61` automated unit tests across `10` test modules), including characteristic-zero Sylvester resultant reconstructions of degrees `3,220` and `3,412` over $\mathbb{Q}(\varphi)$ and a degree-12 number field $\mathbb{Q}[A]/(P)$, exact Singular eliminations over $\mathbb{Q}(i)$, and 160-to-1,024-bit outward-rounded ball enclosures.
- **Interactive Proof Dependency Graph ([`../animations/saari_dependency_graph.html`](../animations/saari_dependency_graph.html)):** Maps all `736` manuscript and code nodes (`56` core spine sections and `1,186` dependency edges) for line-by-line referee navigation.
- **Lean 4 Kernel Verification ([`../lean/`](../lean/)):** An `8,656`-line Lean 4 library (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`, `0 sorry`, `0` custom axioms) mechanically verifying the statement, analytical mechanics, $d = 0$ rigidity, selected $d = 1, 2, 3$ algebraic obstructions, and conditional top-level proof spine.

---

## Technical Scope & Fact-Checking Sheet (For Journalists & Reviewers)

To ensure accurate reporting, please note the exact mathematical and verification boundaries of the current release:

| Question | Exact Status |
| --- | --- |
| **What physical problem is solved?** | The **unrestricted planar Newtonian four-body problem** ($\mathbb{R}^2$, $N = 4$) for **all strictly positive masses** ($m_1, m_2, m_3, m_4 > 0$), where all four bodies mutually gravitate and the true center-of-mass scalar moment of inertia $I(t)$ is constant. (This is distinct from the circular restricted $N$-body problem where $N - 1$ primaries are fixed in a rotating frame and a massless test particle has constant amended potential.) |
| **What remains open?** | The **spatial ($\mathbb{R}^3$) four-body** constant-scalar-inertia conjecture and the **$N \ge 5$ positive-mass** conjecture remain open. Narrowing the gap $14 \le N_* \le 2^{18}\cdot 81^{17}$ on the single-instant derivative order is also open. |
| **Peer-review status** | Released as an **open-source working preprint** accompanied by full computational replay scripts; independent human mathematical peer review of the global positive-dimension analytic and algebraic-geometric arguments is currently pending. |
| **What is proved *unconditionally* in Lean 4?** | [`Saari/Definitions.lean`](../lean/Saari/Definitions.lean), [`Saari/Conservation.lean`](../lean/Saari/Conservation.lean), [`Saari/DimensionZero.lean`](../lean/Saari/DimensionZero.lean), and [`Saari/AlgebraicPillars.lean`](../lean/Saari/AlgebraicPillars.lean) prove (`0 sorry`, standard Lean axioms only): (1) equivalence of the $\mathbb{R}^2$ and $\mathbb{C}$ formulations of Saari's conjecture, (2) center-of-mass reduction, energy/angular-momentum conservation, Lagrange–Jacobi, Sundman's inequality, $J = K$ rigidity, and the lower bound $K = I U^2 \ge 54$ for four unit masses with $G=1$, (3) **complete dimension-zero mutual-distance rigidity ($d = 0$) for all $n \ge 2$ and all positive masses**, and (4) selected $d = 1, 2, 3$ algebraic/symplectic lemmas (planar Gram square obstruction, unit-square 4th-order velocity rigidity, bipartite conjugation double-cover forcing $m_1 = m_2 = m_3 = m_4$ on a connected pairing divisor, equal-mass $d = 1$ $r_4$ sign contradiction, and finite-triangle cubic-root exclusion). |
| **What is *conditional* in Lean 4?** | [`Saari/Spine.lean`](../lean/Saari/Spine.lean) proves a **conditional top-level reduction** (`saari_planar_four_equal_mass_of_positive_dim` and `saari_planar_four_body_of_positive_dim`) from Saari's conjecture to explicit Lean hypothesis structures (`EqualMassPositiveDimClosure` and `FourBodyPositiveDimClosure`) packaging the remaining $d \in \{1, 2, 3\}$ complex algebraic-geometric and ball-contraction exclusions proved in the prose manuscript and Python/Singular/Arb verifiers. |
