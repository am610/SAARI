# Media Captions, Video Shot List & Credits

All assets listed below are stored locally inside [`press-kit/`](.) for immediate publication download.

---

## 1. Researcher & Historical Photographs (`photos/`)

### [`photos/ayan_mitra.jpg`](photos/ayan_mitra.jpg) — Primary Portrait of Dr. Ayan Mitra
- **Specs:** `2048 × 1536` px · JPEG · 208 KB
- **Ready-to-Publish Caption:** Dr. Ayan Mitra, NSF/DOE Vera C. Rubin Observatory LSST DESC Pipeline Scientist and CAPS Fellow at the National Center for Supercomputing Applications (NCSA), University of Illinois Urbana-Champaign, lead author of *The Impossible Dance*.
- **Alt Text:** Outdoor coastal portrait of astrophysicist Dr. Ayan Mitra wearing glasses, a Panama hat, and a cream linen blazer.
- **Credit:** Courtesy of Ayan Mitra / NCSA, University of Illinois Urbana-Champaign.

### [`photos/ayan_mitra_ncsa_caps.jpg`](photos/ayan_mitra_ncsa_caps.jpg) — Alternate NCSA CAPS Portrait of Dr. Ayan Mitra
- **Specs:** `1000 × 1500` px · JPEG · 88 KB
- **Ready-to-Publish Caption:** Dr. Ayan Mitra, NSF/DOE Rubin LSST DESC Pipeline Scientist and Center for Astrophysical Surveys (CAPS) Fellow at the National Center for Supercomputing Applications (NCSA), University of Illinois Urbana-Champaign.
- **Alt Text:** Portrait of Dr. Ayan Mitra in a dark winter blazer and tie with arms crossed along a snowy campus walkway.
- **Credit:** Center for Astrophysical Surveys (CAPS) / NCSA, University of Illinois Urbana-Champaign.

### [`photos/phuong_cao.jpg`](photos/phuong_cao.jpg) — Studio Portrait of Dr. Phuong M. Cao
- **Specs:** `1826 × 1826` px · JPEG · 717 KB
- **Ready-to-Publish Caption:** Dr. Phuong M. Cao, Computer Scientist and Research Scientist at the National Center for Supercomputing Applications (NCSA), University of Illinois Urbana-Champaign, who collaborated on formal Lean 4 verification and high-performance computational auditing of *The Impossible Dance*.
- **Alt Text:** Studio headshot of computer scientist Dr. Phuong M. Cao wearing rimless glasses, a blue suit jacket, white shirt, and patterned blue tie.
- **Credit:** Courtesy of Phuong M. Cao / NCSA, University of Illinois Urbana-Champaign.

### [`photos/donald_saari_historical.png`](photos/donald_saari_historical.png) — Historical Lecture Still of Prof. Donald G. Saari
- **Specs:** `312 × 345` px · PNG · 82 KB
- **Ready-to-Publish Caption:** Mathematician Donald G. Saari (Distinguished Research Professor Emeritus, UC Irvine), who posed the constant-moment-of-inertia conjecture for Newton’s $N$-body problem in 1969/1970.
- **Alt Text:** Archival lecture photograph of mathematician Donald G. Saari holding a whiteboard marker during a university lecture.
- **Credit:** Archival lecture still via UC Irvine OpenCourseWare (historical reference; Prof. Saari is unaffiliated with the 2026 preprint).

---

## 2. Scientific Animation & Interactive Proof Graph (`animations/`)

### [`animations/saari_equal_mass.mp4`](animations/saari_equal_mass.mp4) & [`animations/saari_equal_mass.webm`](animations/saari_equal_mass.webm)
- **Specs:** `1920 × 1080` (1080p Full HD, 16:9) · 1 min 32 sec · Silent with burned-in editorial captions · Poster frame: [`animations/saari_equal_mass_poster.png`](animations/saari_equal_mass_poster.png)
- **Ready-to-Publish Caption:** Side-by-side Newtonian simulation of four equal gravitating masses launched from a centered equilateral triangle, followed by geometric visualizations of the proof’s three complex dimension reductions ($d = 3 \to 2 \to 1 \to 0$). While the left orbit rotates rigidly at constant moment of inertia $I(t) \equiv 1$, the right "false-equilibrium" orbit cancels the first seven time derivatives of $I(t)$ before its certified positive eighth derivative pulls the system off the constant-inertia surface.
- **Chapter Shot List:**
  - `0:00 – 0:06` (**The Theorem**): Title card introducing Saari’s conjecture for four equal planar masses.
  - `0:06 – 0:28` (**Two Motions**): Rigid relative equilibrium rotation vs. nonrigid trajectory from the same initial central triangle.
  - `0:28 – 0:39` (**The Eighth-Order Drift**): Zoomed moment-of-inertia trace showing seven vanishing derivatives ($I'(0) = \dots = I^{(7)}(0) = 0$) and certified eighth-order upward drift ($I^{(8)}(0) > 0$).
  - `0:39 – 0:54` (**Dimension $d = 3$ · A Rectangle on the Level**): Fixed-potential parallelogram sweep reaching a nonsquare rectangle excluded by velocity-fiber obstructions.
  - `0:54 – 1:10` (**Dimension $d = 2$ · The Tangential Divisor**): Complex phase-surface divisor diagrams and exclusion of all six boundary profiles.
  - `1:10 – 1:26` (**Dimension $d = 1$ · The Conic Obstruction**): Planar Gram square-root parity obstruction on the normalized pair-sum conic and exclusion of finite complex triangles.
  - `1:26 – 1:32` (**Conclusion**): Collapse to $d = 0$ mutual-distance constancy and uniform rigid rotation.
- **Credit:** Ayan Mitra / NCSA, University of Illinois Urbana-Champaign (`github.com/am610/SAARI`).

### [`animations/saari_scifi_proof.mp4`](animations/saari_scifi_proof.mp4) & [`animations/saari_scifi_proof.webm`](animations/saari_scifi_proof.webm) — Sci-Fi Visual Edition (1080p)
- **Specs:** `1920 × 1080` (1080p Full HD, 16:9) · 1 min 14 sec · Silent with on-screen captions · Poster frame: [`animations/saari_scifi_proof_poster.png`](animations/saari_scifi_proof_poster.png) · Interactive player: [`animations/saari_scifi_proof.html`](animations/saari_scifi_proof.html) · Generator: [`animate_saari_scifi.py`](animate_saari_scifi.py)
- **Ready-to-Publish Caption:** Bioluminescent sci-fi visual edition of the planar four-body Saari proof, rendering live Newtonian gravitational potential wells $-U(x,y;t)$ beneath exact rotating relative-equilibrium and 7th-order deforming trajectories, followed by the $t^8$ Taylor breakout and the $d = 3 \to 2 \to 1 \to 0$ complex algebraic dimension reductions.
- **Credit:** Ayan Mitra & Phuong M. Cao / NCSA, University of Illinois Urbana-Champaign.

### [`animations/saari_dependency_graph.html`](animations/saari_dependency_graph.html) — Interactive Proof Dependency Graph
- **Specs:** Standalone HTML5 interactive canvas (`736` nodes, `56` spine sections, `1,186` directed edges; built-in 4K PNG export button in top-right toolbar)
- **Ready-to-Publish Caption:** Interactive dependency map of *The Impossible Dance* generated directly from the LaTeX manuscript and 112 verification scripts. The bright white-magenta trunk traces the 56-section main proof spine; violet filaments represent supporting lemmas and symbolic/interval verifiers; faint gray background nodes show the ~40% of exploratory derivations traversed during human–AI discovery that were ultimately pruned from the final theorem.
- **Credit:** Ayan Mitra et al. / NCSA, University of Illinois Urbana-Champaign.

---

## 3. Sci-Fi & Textbook Pure-Math Proof Illustrations (`figures/`)

*(Generated reproducibly from exact Newtonian integrations and manuscript geometry with zero synthetic noise by [`generate_scifi_proof_illustrations.py`](generate_scifi_proof_illustrations.py); supplied in 300 DPI `.png` and print-ready vector `.pdf`.)*

1. **[`saari_scifi_potential_wells.png`](figures/saari_scifi_potential_wells.png) / [`.pdf`](figures/saari_scifi_potential_wells.pdf) — 3D Newtonian Potential Wells (Rigid Rotation vs. 7th-Order Deformation):**
   Side-by-side 3D rendering of the planar four-body Newtonian potential sheet $-U(q)$ at $t = 0.62$ for two trajectories launched from the exact same centered equilateral triangle ($I(0)=1$): **(1)** uniform rigid rotation ($d = 0$), which preserves every pairwise distance forever, versus **(2)** the certified 7th-order nonrigid trajectory ($I^{(1)}(0)=\dots=I^{(7)}(0)=0$), whose potential wells shear asymmetrically as $I^{(8)}(0) > 0$ drives the system off the constant-inertia surface. *Credit: Ayan Mitra & Phuong M. Cao / NCSA, University of Illinois Urbana-Champaign.*

2. **[`saari_scifi_dimension_spectrum.png`](figures/saari_scifi_dimension_spectrum.png) / [`.pdf`](figures/saari_scifi_dimension_spectrum.pdf) — Collapsing Algebraic Dimension (`d = 3 → 2 → 1 → 0`):**
   Visual summary of the manuscript's dimension-stratified proof spine across all positive masses: fixed-potential collar continuation rules out threefolds ($d = 3$); closed canonical momentum forms and connectedness of the ample $(1,1)$ pairing divisor force equal masses and eliminate surfaces ($d = 2$); fourth-order pole sign contradictions, conic Gram parity, and exact Singular/Arb mass-tie certificates eliminate curves ($d = 1$); leaving only rigid relative equilibria ($d = 0$). *Credit: Ayan Mitra & Phuong M. Cao / NCSA, University of Illinois Urbana-Champaign.*

3. **[`saari_textbook_deforming_vs_rigid.png`](figures/saari_textbook_deforming_vs_rigid.png) / [`.pdf`](figures/saari_textbook_deforming_vs_rigid.pdf) — Textbook Orbital Snapshots, Mutual Distances & 8th-Order Inertia Drift:**
   Clean white-background textbook diagram from exact DOP853 integration of four equal unit masses: **(top)** four sequential geometric snapshots comparing the rotating equilibrium triangle (open circles, dashed lines) against the deforming 7th-order trajectory (solid black spheres); **(middle)** exact evolution of all six pairwise mutual distances $r_{ij}(t)$; **(bottom)** exact moment-of-inertia drift $I(t)-I(0)$ peeling off the flat equilibrium baseline along $\frac{I^{(8)}(0)}{8!}t^8$. *Credit: Ayan Mitra & Phuong M. Cao / NCSA, University of Illinois Urbana-Champaign.*

4. **[`saari_pure_math_jet_atlas.png`](figures/saari_pure_math_jet_atlas.png) / [`.pdf`](figures/saari_pure_math_jet_atlas.pdf) — Three-Regime Pairwise Potential & High-Order Taylor-Jet Atlas:**
   Pure-mathematics comparison of azimuthal Newtonian potential evolution (`viridis` field above) and exact center-of-mass inertia change $I(t)-I(0)$ (curves below) across three certified regimes: **(left)** exact relative equilibrium ($I(t)\equiv 1$); **(center)** equal-mass 7th-order nonrigid control ($I^{(8)}(0) > 0$); **(right)** certified unequal-mass 13th-order witness (`verification/inertia_jet_witness.py`) exhibiting a flat 13-derivative plateau before $I^{(14)}(0) < 0$ pulls $I(t)$ downward. *Credit: Ayan Mitra & Phuong M. Cao / NCSA, University of Illinois Urbana-Champaign.*

---

## 4. Mathematical Proof Verification Figures (`figures/`)

*(Each figure has both a `.png` raster file and a print-ready vector `.pdf` file in [`figures/`](figures/).)*

1. **[`potential_connector.png`](figures/potential_connector.png) / [`.pdf`](figures/potential_connector.pdf) — Dimension $d = 3$ Signed-Potential Connector:**
   Real slice of the smooth algebraic conic connecting disjoint positive-potential branches across signed reciprocal-distance space to an adjacent binary collision boundary, where rescaled Newtonian equations force an acceleration contradiction for all positive masses.
2. **[`curve_force_signs.png`](figures/curve_force_signs.png) / [`.pdf`](figures/curve_force_signs.pdf) — Dimension $d = 1$ Fourth-Order Force Sign Contradiction:**
   Comparison of the fourth-order bounded-pair correction required by energy/angular-momentum conservation against the binary Newtonian force across all pole exponents, establishing an unconditional sign contradiction on equal-mass constant-inertia curves.
3. **[`invariant_ties.png`](figures/invariant_ties.png) / [`.pdf`](figures/invariant_ties.pdf) — Distinct-Mass Invariant Ties (`J = U L^2`):**
   Exact loci where the scale-free conserved invariant $J = U L^2$ ties across competing two-body partitions on the distinct-mass family $(1, 2, x, 6)$, certified and excluded via exact algebraic and interval arithmetic.
4. **[`single_repeated_ties.png`](figures/single_repeated_ties.png) / [`.pdf`](figures/single_repeated_ties.pdf) — Single-Repetition Mass Stratum `(a, a, b, c)`:**
   Certified mass-ratio curves on the single-repeated positive-mass stratum where asymptotic expansions at infinity require degenerate invariant ties, closed globally by outward-rounded `flint.arb` monotonicity and box-exclusion certificates.
5. **[`equal_mass_central_ranks.png`](figures/equal_mass_central_ranks.png) / [`.pdf`](figures/equal_mass_central_ranks.pdf) — Local Macaulay Quotient Ranks at Equal-Mass Central Configurations:**
   Exact polynomial ideal rank diagnostics across all four planar equal-mass central configurations (square, equilateral triangle with center, symmetric collinear, and isosceles/equilateral-type convex/concave shapes), certifying local open-neighborhood rigidity.
6. **[`parallelogram_potential_levels.png`](figures/parallelogram_potential_levels.png) / [`.pdf`](figures/parallelogram_potential_levels.pdf) — Fixed-Potential Parallelogram Level Curves:**
   Constant-potential slices through planar parallelogram configurations illustrating how continuous shape families reach rectangular boundary cross-sections.
7. **[`rectangle_branch_survivors.png`](figures/rectangle_branch_survivors.png) / [`.pdf`](figures/rectangle_branch_survivors.pdf) & [`rectangle_coverage.png`](figures/rectangle_coverage.png) / [`.pdf`](figures/rectangle_coverage.pdf) — Rectangular Branch & Interval Coverage:**
   Algebraic branch pruning and rigorous interval-arithmetic coverage certificates excluding candidate constant-inertia velocity fibers along rectangular cross-sections.
8. **[`continuation_scope.png`](figures/continuation_scope.png) / [`.pdf`](figures/continuation_scope.pdf) — Global Mass-Stratum Continuation Architecture:**
   Overview of how analytic continuation and algebraic elimination cover all five positive-mass equality strata from `[4]` (equal masses) to `[1+1+1+1]` (distinct masses).
