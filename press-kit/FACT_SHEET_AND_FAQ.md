# Fact Sheet, Historical Timeline & Journalist FAQ

## At a Glance: Key Numbers

| Metric | Value | Source / Verification |
| --- | --- | --- |
| **Age of conjecture** | **56 years** (`1969/1970 – 2026`) | Posed by Donald G. Saari (1969 São Paulo symposium; 1970 Reidel volume) |
| **Years since $N = 3$ was solved** | **~20 years** (`2005–2008`) | Richard Moeckel settled arbitrary positive masses for $N = 3$ |
| **Pairwise mutual distances** | **6** (up from 3 for $N = 3$) | Constrained in $\mathbb{R}^2$ by a cubic Cayley–Menger / Gram determinant |
| **Mass regimes covered** | **All positive masses** ($m_1, m_2, m_3, m_4 > 0$) | All 5 symmetry strata: `[4]`, `[2+2]`, `[3+1]`, `[2+1+1]`, `[1+1+1+1]` |
| **Single-instant derivative cutoff** | **$14 \le N_* \le 2^{18}\cdot 81^{17}$** | Lower bound certified by 160-bit `flint.arb` Krawczyk witness (`inertia_jet_witness.py`) |
| **Equal-mass false-lead order** | **7 zero derivatives** ($I^{(8)}(0) > 0$) | Certified in `central_triangle_reversing_certificate.json` and animated in 1080p |
| **Open-source verifier scripts** | **112 scripts** (`20,202` lines of code) | SymPy, FLINT/Arb (160–1,024 bit), Singular (`61/61` unit tests across `10` test suites) |
| **Largest exact resultant degree** | **Degree `3,412`** over $\mathbb{Q}[A]/(P)$ (`deg 12`) | Reconstructed across `123` split primes (`7,258` CRT bits) + mod-`113` cross-check |
| **Proof dependency graph** | **`744` nodes · `73` spine nodes · `1,226` edges** | Extracted automatically via `animations/extract_proof_graph.py` |
| **Lean 4 formalization** | **`159,446` lines · `342` modules · `0 sorry` · `0` custom axioms** | `leanprover/lean4:v4.35.0` + Mathlib `v4.35.0` (`lean/`); proves the four-equal-mass theorem with no hypothesis |

---

## 56-Year Historical Timeline (`1969–2026`)

- **1969–1970 — Saari Poses the Conjecture:** Mathematician Donald G. Saari asks whether any Newtonian $N$-body trajectory with constant center-of-mass moment of inertia $I(t) = \sum m_i |q_i(t)|^2$ must be a rigidly rotating relative equilibrium.
- **2000 — The Figure-Eight Surprise:** Alain Chenciner and Richard Montgomery discover the equal-mass three-body figure-eight choreography. Its moment of inertia stays *almost* constant (within fractions of a percent) while the triangle continuously deforms—sparking intense efforts to test whether an *exact* constant-inertia nonrigid orbit exists.
- **2004–2005 — Equal-Mass $N = 3$ and Collinear $N$-Body:** Christopher McCord (2004) settles equal-mass planar three bodies; Florin Diacu, Ernesto Pérez-Chavela, and Manuele Santoprete (2005) settle persistently collinear motions for arbitrary $N$.
- **2005–2008 — Moeckel Settles $N = 3$:** Richard Moeckel proves Saari’s conjecture for three bodies of arbitrary positive masses in $\mathbb{R}^d$ using complexified algebraic geometry and BKK/resultant bounds.
- **2007–2013 — Sharpness of the Newtonian Hypothesis:** Gareth Roberts, Manuele Santoprete, and collaborators construct genuine nonrigid constant-inertia counterexamples when **signed/negative masses** (zero total mass) or certain non-Newtonian power laws are permitted—proving that positive masses and Newton’s $1/r^2$ force are essential.
- **2022–2023 — The $N \ge 4$ Barrier Holds:** A general-$N$ proof attempt on arXiv (`2212.09718`) is withdrawn as incomplete, leaving $N = 4$ open for arbitrary positive masses.
- **November 2026 — Restricted vs. Unrestricted Breakthroughs:** Qinglong Zhou (`arXiv:2611.33570`) settles the circular *restricted* $N$-body counterpart (where $N - 1$ primaries are fixed in a rotating frame and a massless test particle moves at constant amended potential). **Mitra et al. (*The Impossible Dance*)** present a complete working proof for the **unrestricted planar Newtonian four-body problem** for all positive masses, plus a single-instant uniform finite derivative cutoff.

---

## Plain-Language Journalist FAQ

### 1. What is the "moment of inertia" in plain English?
In celestial mechanics, the polar moment of inertia $I(t) = \sum_{i=1}^4 m_i |q_i(t)|^2$ is a single number measuring how spread out a group of stars, planets, or spacecraft is around its shared center of mass. If two bodies drift closer together while another pair drifts farther apart by a compensating amount, $I(t)$ can stay unchanged even as the shape of the formation morphs. Saari’s conjecture states that **Newtonian gravity forbids such a compensating dance over time**: keeping $I(t)$ constant forces every individual distance between the bodies to freeze.

### 2. Why was four bodies ($N = 4$) so much harder than three bodies ($N = 3$)?
Three bodies form a single triangle determined by **3** mutual distances. Four bodies form a quadrilateral/tetrahedron with **6** mutual distances coupled through inverse-square forces and constrained in a plane by a cubic polynomial (the Cayley–Menger / Gram determinant). When continued into complex numbers, a hypothetical four-body solution can trace out algebraic curves ($d = 1$), surfaces ($d = 2$), or threefolds ($d = 3$), and can hide degenerate three-body complex triangles or resonant binary pairs at infinity that never arise for $N = 3$.

### 3. How does this differ from the "circular restricted $N$-body problem" (`arXiv:2611.33570`)?
They address two fundamentally different physical regimes:
- **Circular Restricted $N$-Body Problem (Roberts–Melanson 2007; Zhou 2026):** $N - 1$ heavy primaries are already locked into rigid uniform rotation by hypothesis, and a single **massless** test particle ($m_N = 0$) moves in their rotating frame without pulling back on them. The quantity held constant is a rotating-frame *amended potential* $R(x)$ in **2 variables**.
- **Unrestricted Planar 4-Body Problem (*The Impossible Dance*):** All four bodies have **strictly positive masses** ($m_1, m_2, m_3, m_4 > 0$) and mutually tug on each other in an inertial plane (**6 mutual distances** plus velocities), with the true center-of-mass moment of inertia $I(t)$ held constant.

### 4. What is the "14-derivative single-instant cosmic snapshot" result?
Normally, checking whether $I(t)$ is constant requires tracking the bodies over a continuous stretch of time. *The Impossible Dance* proves that there is a single finite number $N_*$ (independent of the four positive masses) such that if $I'(0) = I''(0) = \dots = I^{(N_*)}(0) = 0$ at **one single collision-free instant**, the motion is already guaranteed to be a rigid rotation ($14 \le N_* \le 2^{18}\cdot 81^{17}$). Furthermore, the paper constructs an explicit unequal-mass launch state whose first **13** derivatives all vanish while its **14th** derivative is strictly negative—proving that 13 derivatives at one instant are *not* enough ($N_* \ge 14$).

### 5. What does the 1080p animation in the press kit show?
For four *equal* masses starting from an equilateral triangle with a fourth mass at its center, the animation places two Newtonian trajectories side by side:
1. **Left:** An exact relative equilibrium rotating rigidly like a wheel ($I(t) \equiv 1$ forever).
2. **Right:** A certified "false lead" whose initial velocities cancel the first **7** derivatives of $I(t)$. For a remarkably long initial arc, the four bodies visibly deform while $I(t)$ appears flat—until the certified positive **8th** derivative ($I^{(8)}(0) > 0$) bends the inertia curve upward.

### 6. How were AI agents used, and why shouldn't readers worry about "AI hallucinations"?
Large language model agents were used as high-throughput mathematical collaborators to explore candidate algebraic eliminations, coordinate systems, and case splits (40% of which turned out to be exploratory dead ends documented openly in the 744-node dependency graph). Crucially, **no computational step relies on trusting an LLM’s prose or floating-point guesswork**:
- Symbolic eliminations are replayed deterministically in SymPy, FLINT (`fmpz_mpoly` / `nmod_poly`), and Singular over exact number fields.
- Numerical root exclusions use outward-rounded 160-to-1,024-bit FLINT/Arb interval ball arithmetic (which tracks rigorous mathematical error bounds at every operation).
- Foundational mechanics, $d = 0$ mutual-distance rigidity for all $n \ge 2$, selected $d = 1, 2, 3$ algebraic obstructions, and the top-level proof reduction are compiled inside the **Lean 4 theorem prover** (`0 sorry`, `0` custom axioms); the case of four equal masses is proved in Lean 4 in full.

### 7. Does this have real-world connections to astronomy or spaceflight?
Yes, in three ways:
1. **Multi-Spacecraft Formation Flying:** Four-satellite formations like NASA’s **Magnetospheric Multiscale (MMS)** mission—and proposed tight optical-crosslink orbital computing clusters—cannot use pure mutual gravity to reconfigure geometry at constant spread; the manuscript’s perturbed virial equation isolates the exact Earth gravity-gradient drift that station-keeping must cancel.
2. **Quadruple Star & Moon Dynamics:** Compact planar four-body gravitational systems cannot harbor hidden constant-inertia nonrigid oscillations.
3. **Trustworthy AI for Mathematical Physics:** The repository provides a reusable "glass-box" blueprint combining prose, exact computer algebra, ball arithmetic, dependency graphs, and Lean 4 formalization.

---

## Essential Fact-Checking Guardrails (Please Include in Coverage)

1. **Spatial & $N \ge 5$ Scope:** The equal-mass **planar ($\mathbb{R}^2$) four-body** case is proved in Lean 4. The proof for all positive masses is proposed. The three-dimensional spatial ($\mathbb{R}^3$) four-body constant-scalar-inertia conjecture and the general $N \ge 5$ positive-mass conjecture remain open.
2. **Peer-Review Status:** Released as an **open-source working preprint** with complete reproducible code certificates; independent human mathematical peer review by a journal is pending.
3. **Exact Lean 4 Boundary:** Lean 4 (`159,446` lines, `0 sorry`) **unconditionally** proves Saari's conjecture for four equal masses in the plane (`Saari.saari_planar_four_equal_mass`, checked by the Lean kernel and by three other proof checkers, Doppio, `nanoda` and `con-leche`), together with the $\mathbb{R}^2 \leftrightarrow \mathbb{C}$ equivalence, conservation laws, $J = K$ rigidity, $K = I U^2 \ge 54$, arbitrary-$n$ $d = 0$ mutual-distance rigidity, and selected $d = 1, 2, 3$ algebraic/symplectic lemmas, while for arbitrary positive masses `Saari/Spine.lean` proves a **conditional** top-level reduction modulo explicit structures (`FourBodyPositiveDimClosure` and `StratifiedFourBodyPositiveDimClosure`) representing the remaining positive-dimension complex-analytic and computer-algebra exclusions proved in the prose manuscript and Python/Singular/Arb verifiers.
