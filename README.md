# The Impossible Dance

**Saari’s conjecture for four bodies in the plane · Mitra, Cao + AI-assisted proof draft**
*Ayan Mitra · Phuong M. Cao · University of Illinois Urbana-Champaign, IL, USA*

Can four gravitating bodies keep the same moment of inertia while changing shape? This working manuscript gives a proof that every collision-free planar Newtonian four-body solution with constant center-of-mass inertia must rotate uniformly as a rigid configuration—covering every positive choice of the four masses.

[**arXiv:2612.01111**](https://arxiv.org/abs/2612.01111) · [Project webpage](https://saariproject.web.illinois.edu/) · [Interactive orbit simulation](https://saariproject.web.illinois.edu/animations/saari-orbit-animation.html) · [Full manuscript](manuscript/main.tex) · [Lean 4 formalization](lean/README.md) · [Replay the certificates](verification/README.md)

https://github.com/user-attachments/assets/7ea2a574-f1d5-489e-a216-2fd5a0910bd3

*Both trajectories start from the same centered equilateral triangle of four equal masses. The deforming orbit cancels the first seven derivatives of the moment of inertia before its certified positive eighth derivative pulls it off the constant-inertia surface.* [Browser player](https://saariproject.web.illinois.edu/animations/saari_equal_mass.html)

| Open since | Manuscript | Verifiers | Lean 4 Core | Proof graph |
| --- | --- | --- | --- | --- |
| **56 years** (1969/1970) | **32,154** lines (`manuscript/main.tex`) | **112** Python, Singular & Arb scripts | **159,446** lines, 342 modules (no `sorry`, no custom axioms): four-equal-mass theorem proved | **73** core spine / **744** total nodes |

## The question & 56-year timeline

In center-of-mass coordinates, the moment of inertia $I(t)=\sum_i m_i|q_i(t)|^2$ measures the overall spread of the bodies. A relative equilibrium keeps every pairwise distance fixed and rotates uniformly; Donald G. Saari asked in 1969/1970 whether holding only the single aggregate quantity $I(t)$ constant forces rigid rotation.

| Year | Milestone |
| --- | --- |
| **1969–1970** | **Donald G. Saari** poses the conjecture in São Paulo and publishes it in [*Periodic Orbits, Stability and Resonances*](https://doi.org/10.1007/978-94-010-3323-7_7) (revisited in his [2008 reflections](https://doi.org/10.3934/dcdss.2008.1.653)). |
| **2000** | **Chenciner & Montgomery** discover the three-body figure-eight choreography, whose nearly constant moment of inertia reignites interest in whether an exact nonrigid dance exists. |
| **2002–2005** | **McCord** (and Llibre & Piña) prove the planar equal-mass three-body case; **Diacu, Pérez-Chavela & Santoprete** settle the persistently collinear $n$-body case ([*Trans. AMS*](https://doi.org/10.1090/S0002-9947-04-03606-2)). |
| **2005–2008** | **Richard Moeckel** proves the three-body conjecture for all positive masses in any Euclidean dimension ([*DCDS-S*](https://doi.org/10.3934/dcdss.2008.1.631)). |
| **2007–2013** | **Schmah & Stoica** establish generic truth, **Roberts & Melanson** ([*Celest. Mech. Dyn. Astron.*](https://doi.org/10.1007/s10569-006-9061-6)) formulate and prove the circular restricted three-body amended-potential analogue, while **Lawson & Stoica** ([*J. Geom. Phys.*](https://doi.org/10.1016/j.geomphys.2006.10.003)), Roberts, and Santoprete show how sharp the Newtonian positive-mass hypothesis is via counterexamples to generalizations. |
| **2022–2023** | The $n \ge 4$ positive-mass barrier holds after an attempted general-$n$ proof is withdrawn; moving from three to four bodies doubles the mutual distances from 3 to 6. |
| **2026** | **Qinglong Zhou** ([arXiv:2611.33570](https://arxiv.org/abs/2611.33570v1)) resolves the planar circular restricted $N$-body amended-potential counterpart for all $N \ge 3$. |
| **2026** | **Mitra, Cao, manuscript proof with a Lean 4-verified reduction spine** ([arXiv:2612.01111](https://arxiv.org/abs/2612.01111), [Lean 4](lean/README.md): the four-equal-mass theorem is proved in Lean 4 with no hypothesis (`Saari.saari_planar_four_equal_mass`); for unequal masses the supporting theorems and top-level reductions are kernel-checked, and the positive-dimension exclusions enter Lean as hypotheses) resolves the unrestricted planar Newtonian four-body conjecture for all positive masses and proves a uniform finite single-instant derivative cutoff. |

## The proof in outline

The inertia, Newtonian potential, and planar Gram identities trap the complex algebraic distance closure of any hypothetical nonrigid orbit into an irreducible variety of dimension $d \in \{0,1,2,3\}$. Each positive dimension is eliminated at its complex boundary:

| Dimension | How the manuscript eliminates it |
| --- | --- |
| **3** | A smooth collar connects each component of a signed-potential level to a generic adjacent complex collision boundary, where rescaled Newton equations fail for all positive masses. |
| **2** | A closed canonical momentum form and a comparison of orders along the boundary divisor force equal masses ($m_1=m_2=m_3=m_4$), with connectedness of the ample $(1,1)$ pairing divisor as a second proof; equal-mass binary equations then rule out all boundary profiles. |
| **1** | At every pole place, two complementary distances stay finite. A fourth-order sign contradiction eliminates equal-mass curves, equal-frequency poles fail globally, and exact SymPy/Singular/Arb certificates close every remaining mass-tie stratum. |
| **0** | All six pairwise distances stay constant in time, and conservation of angular momentum locks the system into uniform rigid rotation. |

### A finite test at one instant

The manuscript also proves that vanishing of a uniform finite number $N_*$ of inertia derivatives at a single collision-free instant forces relative equilibrium, with $14 \le N_* \le 2^{18}81^{17}$ (combining an exact unequal-mass lower-bound witness in [`verification/inertia_jet_witness.py`](verification/inertia_jet_witness.py) with a polynomial-flow multiplicity bound following [Binyamini (2016)](https://doi.org/10.1215/00127094-3165220)).

## Key visuals & proof graph

The interactive [**proof dependency graph**](https://saariproject.web.illinois.edu/animations/saari_dependency_graph.html) maps **744** nodes and **1,226** edges from the full manuscript and verification code. The core spine has **73** nodes (21 sections and 52 paragraphs). Four figures from the exact arithmetic and interval certificates are shown below. [Verification files](verification/)

<table>
  <tr>
    <td width="50%" valign="top">
      <a href="manuscript/figures/potential_connector.pdf"><img src="manuscript/figures/potential_connector.png" alt="Signed-potential connecting curve for d = 3" width="100%"></a>
      <br><strong>Signed-potential connector (d = 3)</strong><br>
      <sub>Real slice of the smooth conic connecting disjoint boundary branches to excluded adjacent collision boundaries.</sub>
    </td>
    <td width="50%" valign="top">
      <a href="manuscript/figures/curve_force_signs.pdf"><img src="manuscript/figures/curve_force_signs.png" alt="Fourth-order force sign contradiction for d = 1" width="100%"></a>
      <br><strong>All-degree sign contradiction (d = 1)</strong><br>
      <sub>Opposite signs of the fourth-order bounded-length correction from conservation laws versus the binary Newton force.</sub>
    </td>
  </tr>
  <tr>
    <td width="50%" valign="top">
      <a href="manuscript/figures/invariant_ties.pdf"><img src="manuscript/figures/invariant_ties.png" alt="Distinct-mass invariant ties on slice (1, 2, x, 6)" width="100%"></a>
      <br><strong>Distinct-mass invariant ties</strong><br>
      <sub>Crossings of the conserved invariant <code>J = UL²</code> across competing partitions on <code>(1,2,x,6)</code>, excluded by exact arithmetic (<a href="verification/tied_partition_slice.py">verifier</a>).</sub>
    </td>
    <td width="50%" valign="top">
      <a href="manuscript/figures/single_repeated_ties.pdf"><img src="manuscript/figures/single_repeated_ties.png" alt="Single-repetition mass family curves" width="100%"></a>
      <br><strong>Single-repetition mass family</strong><br>
      <sub>Required adjacent mass curves for the <code>(a,a,b,c)</code> stratum across the full positive mass range.</sub>
    </td>
  </tr>
</table>

## Astronomy & spaceflight outlook

- **Formation-flying spacecraft & orbital clusters**: Pure mutual gravity admits no nonrigid constant-inertia dance; in Earth orbit, the virial equation $I'' = 4T - 2U + 2\sum_i m_i \rho_i \cdot a_i^{\text{ext}}$ isolates the external gravity-gradient drift relevant to four-spacecraft formations (such as NASA's MMS tetrahedron) and compact orbital clusters.
- **Quadruple stars & co-orbital moons**: Compact planar four-body astrophysical systems cannot sustain constant moment of inertia unless locked into a rigid central configuration, with open-neighborhood rigidity and uniform angular momentum gaps quantifying how perturbations distort $I(t)$.
- **Short-arc rigidity & reproducible human–AI math**: The uniform single-instant derivative cutoff shows rigidity is already encoded in a bounded Taylor jet, and every symbolic elimination and Arb ball-arithmetic certificate in this repo can be replayed independently.

## Browse the repository & replay

| Directory | Start here |
| --- | --- |
| [**Project webpage**](https://saariproject.web.illinois.edu/) | Full editorial walkthrough, Donald Saari's 1970 archival card, embedded animation, and interactive proof graph. |
| [**Media & Press Kit**](press-kit/) | Full press release ([`PRESS_RELEASE.md`](press-kit/PRESS_RELEASE.md)), FAQ, researcher bios & high-res portraits of Dr. Ayan Mitra and Dr. Phuong M. Cao, 1080p videos, vector figures, and [press portal](press-kit/index.html). |
| [**Manuscripts**](manuscript/) | Full all-mass manuscript, short equal-mass article, combined Overleaf source [`saari_equal_mass.tex`](saari_equal_mass.tex), and supplement. See [build instructions](manuscript/README.md). |
| [**Lean 4 Formalization**](lean/) | 159,446-line Lean 4 suite (342 modules; Lean `v4.35.0`, Mathlib `v4.35.0`, Apache 2.0) that proves Saari's conjecture for four equal masses in the plane with no hypothesis: `Saari.saari_planar_four_equal_mass : SaariPlanarFourEqualMass`. No `sorry`, `admit`, `native_decide` or `axiom` in the sources; the theorem depends only on `propext`, `Classical.choice`, `Quot.sound`. Checked by the Lean kernel and by three other proof checkers, Doppio, `nanoda` and `con-leche`; a full build takes an estimated 8.6 hours of CPU time in total and up to 18 GiB of memory for one module. The suite also contains mechanics, dimension-zero and collinear rigidity, and, for arbitrary positive masses, reductions that are conditional on explicit hypothesis structures (not part of the equal-mass result). See [`lean/README.md`](lean/README.md) and [`lean/STATEMENT_MAP.md`](lean/STATEMENT_MAP.md). |
| [**Verification**](verification/) | 112 exact Python, Singular, and Arb checks, input certificates, and [detailed research notes](verification/research-notes.md). |
| [**Animation source**](animations/) | Rendering scripts, video files, and visualization source. |

```bash
# Compile the full working manuscript and combined equal-mass article
latexmk -cd -pdf manuscript/main.tex
latexmk -pdf saari_equal_mass.tex

# Build and audit the Lean 4 suite (hours; needs a large-memory machine, see lean/README.md)
make lean-cache     # precompiled Mathlib, once
make

# Check the built proof with three other proof checkers (15 to 49 GB of memory, see verification/proof-checkers.md)
make lean-doppio    # x86-64 Linux only
make lean-nanoda
make lean-con-leche

# Replay the mass-stratum and equal-mass finite-triangle exclusion certificates
cd verification
python3 critical_equal_index_exclusion.py --singular Singular
python3 fifth_equal_index_exclusion.py
python3 near_equal_unequal_index.py
python3 balanced_tie_exclusion.py
python3 single_repeated_tie_exclusion.py
python3 finite_triangle_jets.py
python3 finite_triangle_golden_audit.py
python3 finite_triangle_independent_audit.py
```

### Expected time for a full Lean proof run

A full run compiles all 342 modules of [`lean/`](lean/) and then audits the axioms of the headline theorems. The times below were measured on the earlier version (327 modules). The certificates rewritten since then add about 1.2 hours of CPU time, so expect about 8.6 hours in total. Measured on the machine below, with Mathlib taken from its prebuilt cache (not compiled):

| Quantity | Measured |
| --- | --- |
| Wall-clock time, full rebuild on 8 cores | about 2 hours (1 h 52 min for 307 of the 327 modules; the other 20 are small) |
| CPU time, full rebuild | 26,600 s (7.4 h) in the latest rebuild of all 327 modules, built one or two at a time with 1–2 Lean threads; 22,900 s in the 8-core run |
| Single core | about 7 to 8 hours (the CPU time above) |
| Peak memory of one Lean process | 17–18 GiB (`Saari.EqualMassDimOne.TTUnifP0`); ten rewritten modules need 15–17.5 GiB each |
| Source scan and axiom audit after the build | under a minute (about 10 s each) |
| Lean warnings | none (Lake prints advisories about Mathlib imports) |

A machine with fewer cores should expect between the two figures: a little over 2 hours on 8 cores, 8 to 9 hours on one. Heavy modules built at the same time add up in memory, so with less than 64 GB of RAM build them one at a time; see [`lean/README.md`](lean/README.md), "Resource requirements".

**System used for these measurements:** dual-socket Intel Xeon E5-2660 v4 (2 × 14 cores, 56 hardware threads, 2.0 GHz base, 35 MB L3 cache per socket), 125 GB RAM, Linux x86-64; Lean `v4.35.0`, Mathlib `v4.35.0`. The machine was shared with other jobs during the run.

For the pinned environment and full test suite, see the [verification guide](verification/README.md).
