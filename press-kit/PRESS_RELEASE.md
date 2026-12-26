# FOR IMMEDIATE RELEASE

**Media Contacts:**
- **Dr. Ayan Mitra** · Lead Author · NSF/DOE Rubin LSST DESC Pipeline Scientist & CAPS Fellow, NCSA, University of Illinois Urbana-Champaign · `ayan@illinois.edu`
- **Dr. Phuong M. Cao** · Collaborating Research Scientist (Formal Verification & HPC) · NCSA, University of Illinois Urbana-Champaign · `pcao3@illinois.edu`
- **Press Kit & Multimedia:** <https://saariproject.web.illinois.edu/press-kit/> · <https://github.com/am610/SAARI>

---

# After 56 Years, Illinois Researchers and AI Agents Crack Newton’s Planar Four-Body “Impossible Dance”

### *Open-source working proof—backed by 144 exact symbolic and interval-arithmetic certificates and a 159,446-line Lean 4 formalization—shows four gravitating bodies in a plane can never change shape while keeping a constant moment of inertia, crossing a 20-year barrier beyond three bodies.*

**URBANA-CHAMPAIGN, Ill. (November 30, 2026)** — For more than half a century, a deceptively simple question about Isaac Newton’s law of gravity resisted every mathematical attack beyond three bodies: *Can four stars, moons, or spacecraft continuously shift their geometric formation in a flat plane while keeping their overall spatial spread—their moment of inertia—perfectly constant?*

In an open-source research release titled ***The Impossible Dance***, astrophysicist **Dr. Ayan Mitra** of the **National Center for Supercomputing Applications (NCSA)** and the **Center for Astrophysical Surveys (CAPS)** at the **University of Illinois Urbana-Champaign**, working with agentic AI systems and collaborating NCSA computer scientist **Dr. Phuong M. Cao** on formal and supercomputing verification, presents a proposed complete proof settling the question in the negative for **every positive choice of four masses**.

Whenever four mutually gravitating bodies move in a plane without collisions and maintain a constant center-of-mass moment of inertia, they have no choice: every pairwise distance between them must freeze, locking the four bodies into uniform rigid rotation like painted horses on a carousel.

---

## A 56-Year Puzzle Rekindled by the Figure-Eight Orbit

First posed by mathematician **Donald G. Saari** at a 1969 celestial mechanics symposium in São Paulo and published in 1970, **Saari’s conjecture** asks whether holding a single aggregate measure of system size—$I(t) = \sum m_i |q_i(t)|^2$—constant forces an entire gravitational system into rigid rotation (a *relative equilibrium*).

The puzzle gained dramatic urgency in 2000 when mathematicians Alain Chenciner and Richard Montgomery discovered the famous three-body **figure-eight choreography**, in which three equal masses chase one another around an eight-shaped curve. Numerical simulations revealed that the figure-eight’s moment of inertia stays *almost* constant—wobbling by less than a fraction of a percent while its triangle continuously deforms. Mathematicians raced to learn whether a genuine, exact shape-shifting constant-inertia orbit might hide nearby.

Between 2004 and 2008, Christopher McCord and **Richard Moeckel** closed the door for **three bodies** of any positive masses, using computer-assisted algebraic geometry. Yet for the next two decades, **four bodies stood as a formidable wall**. Moving from three bodies to four doubles the number of mutual distances from three to six, replacing a single triangle with an intricate web of six coupled inverse-square forces constrained by a cubic Cayley–Menger determinant.

“With three bodies, three mutual distances determine one triangle,” said **Dr. Ayan Mitra**, NSF/DOE Vera C. Rubin Observatory LSST Dark Energy Science Collaboration Pipeline Scientist and CAPS Fellow at NCSA. “With four bodies, six distances can trade off against each other in complex algebraic surfaces of dimension one, two, or three. You can even configure four unequal masses so that the first *thirteen* time derivatives of their moment of inertia all vanish at once—looking frozen to remarkably high precision—before Newton’s law finally tears the constant-size illusion apart at the fourteenth derivative.”

---

## Three Breakthroughs in *The Impossible Dance*

1. **Settling Unrestricted Planar Four-Body Gravity Across All Positive Masses:**
   Unlike restricted models in which primary bodies are artificially bolted onto a rotating frame and a massless dust grain moves in their field, *The Impossible Dance* treats the **full, unrestricted Newtonian four-body problem**, where all four bodies carry positive mass and pull on one another simultaneously. By continuing hypothetical nonrigid orbits into complexified distance space, the proof rules out three-dimensional ($d = 3$), two-dimensional ($d = 2$), and one-dimensional ($d = 1$) algebraic closures across all five positive-mass symmetry patterns (`[4]`, `[2+2]`, `[3+1]`, `[2+1+1]`, and `[1+1+1+1]`), collapsing every constant-inertia orbit to rigid dimension zero ($d = 0$).

2. **A Single-Instant “14-Derivative Cosmic Snapshot” Law:**
   Classical statements of Saari’s conjecture require watching a system over a continuous interval of time. Combining the main rigidity theorem with polynomial vector-field multiplicity bounds, the manuscript proves that **a single instantaneous snapshot suffices**: there exists a uniform finite derivative order $N_*$ ($14 \le N_* \le 2^{18}\cdot 81^{17}$) such that if the first $N_*$ derivatives of $I(t)$ vanish at one collision-free instant, the four bodies are already locked into rigid rotation regardless of their mass ratios. Conversely, a rigorous 160-bit interval-arithmetic Krawczyk witness exhibits a collision-free unequal-mass configuration whose first **13** inertia derivatives vanish while its **14th** derivative is strictly negative—proving that at least 14 derivatives are mathematically unavoidable ($N_* \ge 14$).

3. **“Glass-Box” Human–AI Discovery, Supercomputing Algebra, and Lean 4 Proof Verification:**
   To confront the legitimate skepticism surrounding long, AI-assisted mathematical manuscripts, the team engineered an open, multi-layered verification architecture on high-performance computing infrastructure at NCSA:
   - **112 Replayable Symbolic & Interval Certificates (`20,202` lines of code, `61/61` automated unit tests):** Every computational elimination uses exact rational arithmetic over number fields ($\mathbb{Q}$, $\mathbb{Q}(i)$, $\mathbb{Q}(\varphi)$, and a degree-12 central-triangle extension $\mathbb{Q}[A]/(P)$ reconstructed across 123 primes to 7,258 Chinese-remainder bits), Singular standard bases, or outward-rounded 160-to-1,024-bit FLINT/Arb ball arithmetic—never uncertified floating-point approximations.
   - **Interactive 744-Node Proof Map:** A live browser visualization exposes both the 73-node logical trunk and the ~40% of exploratory dead ends traversed during discovery, enabling referees to inspect exact line-by-line dependencies.
   - **159,446-Line `0 sorry` Lean 4 Formalization:** Built against Mathlib (`v4.35.0`) with zero placeholders and zero custom axioms, the Lean 4 library proves the conjecture for four equal masses in full, with no hypothesis (`Saari.saari_planar_four_equal_mass`, checked by the Lean kernel and by three other proof checkers, Doppio, `nanoda` and `con-leche`), and unconditionally machine-checks the equivalence of the $\mathbb{R}^2$ and $\mathbb{C}$ problem statements, center-of-mass conservation laws, Sundman’s inequality, the lower bound $K = I U^2 \ge 54$ for four unit masses with $G=1$, **complete $d = 0$ mutual-distance rigidity for all $n \ge 2$ bodies**, key $d = 1, 2, 3$ algebraic and symplectic obstructions (including Hodge/connected-pairing mass forcing $m_1 = m_2 = m_3 = m_4$ and the equal-mass $d = 1$ fourth-order force sign contradiction), and, for arbitrary positive masses, the conditional top-level dimension-stratified proof spine.

“AI agents can explore vast algebraic landscapes far faster than a human working alone, right alongside the risk of subtle translation bugs between prose and calculation,” said **Dr. Phuong M. Cao**, Research Scientist at NCSA specializing in formal verification and dependable supercomputing. “Our goal was a *glass-box* standard: pair every computational bottleneck with deterministic characteristic-zero computer algebra, rigorous interval enclosures, and 159,446 lines of kernel-checked Lean 4 so any mathematician in the world can audit and replay the evidence on their own machine.”

---

## Implications From Quadruple Star Systems to Satellite Swarms

While rooted in pure celestial mechanics, the theorem and its high-order Taylor/virial machinery bear directly on modern astrodynamics:
- **Spacecraft Formation Flight:** Four-spacecraft constellations—such as NASA’s **Magnetospheric Multiscale (MMS)** mission—and next-generation orbital optical-crosslink clusters cannot rely on mutual gravity for fuel-free shape-shifting at constant formation spread; the manuscript’s external-perturbation virial identity isolates the exact planetary gravity-gradient drift that station-keeping thrusters must counter.
- **Quadruple Stars & Co-Orbital Moons:** Compact planar four-body gravitational systems cannot sustain nonrigid constant-inertia oscillations, and open-neighborhood Macaulay rank bounds around equal-mass central configurations quantify how strongly nonrigid perturbations force moment-of-inertia drift.

---

## Open Science Availability & Peer-Review Note

In keeping with open mathematical standards, *The Impossible Dance* is released as an **open-source working preprint** prior to formal journal peer review. All LaTeX manuscripts, 112 Python/Singular/Arb verification scripts, Singular audit logs, Lean 4 formalization files, 1080p scientific animations, and interactive dependency maps are publicly available today:

- **Repository:** <https://github.com/am610/SAARI>
- **Project Feature & Visuals:** <https://saariproject.web.illinois.edu/>
- **Press Kit Downloads:** <https://saariproject.web.illinois.edu/press-kit/>

*Mathematical scope note:* The release addresses the **unrestricted planar ($\mathbb{R}^2$) Newtonian four-body problem** for all strictly positive masses ($m_i > 0$). The spatial three-dimensional ($\mathbb{R}^3$) four-body constant-scalar-inertia conjecture and the $N \ge 5$ positive-mass conjecture remain open problems.

### About NCSA
The **National Center for Supercomputing Applications (NCSA)** at the **University of Illinois Urbana-Champaign** provides supercomputing, cyberinfrastructure, and interdisciplinary research leadership for scientists and engineers across the nation.

`###`
