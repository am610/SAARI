# The Impossible Dance

**Saari’s conjecture for four bodies in the plane · An AI-assisted proof draft**

Can four gravitating bodies keep the same moment of inertia while changing shape? The working manuscript gives a proof that a collision-free planar Newtonian four-body solution with constant center-of-mass inertia must rotate uniformly as a fixed configuration. The result covers every positive choice of the four masses.

[Full manuscript](manuscript/main.tex) · [Short equal-mass article](manuscript/equal_mass_planar.tex) · [Watch the animation](animations/media/saari_equal_mass.mp4) · [Replay the certificates](verification/README.md)

[![The same equilateral-triangle-and-center configuration evolves into uniform rotation or a deforming motion. A graph shows the inertia drift of the deforming trajectory.](animations/media/saari_equal_mass_poster.png)](animations/media/saari_equal_mass.mp4)

*The equal-mass illustration starts both motions from the same shape. The deforming example has seven vanishing inertia derivatives at its initial instant. Its certified eighth derivative is positive, and the integration shows the drift as it develops.* [Browser player and proof graph](animations/README.md)

## The question

In center-of-mass coordinates, the moment of inertia is $I(t)=\sum_i m_i|q_i(t)|^2$. It measures the overall spread of the bodies. A relative equilibrium keeps every pair distance fixed and rotates that configuration at constant angular speed. Saari asked whether Newton’s equations make the converse true when only the aggregate quantity $I$ is held fixed.

Donald Saari traces the conjecture to 1969, and his paper on bounded Newtonian solutions appeared in 1970. Diacu, Pérez-Chavela, and Santoprete established the persistently collinear case, and Richard Moeckel proved the three-body case in any Euclidean dimension. The four-body setting adds new ways for the individual separations to vary while preserving the same inertia and potential. [Saari’s original paper](https://doi.org/10.1007/978-94-010-3323-7_7) · [Saari’s reflections](https://www.aimsciences.org/article/doi/10.3934/dcdss.2008.1.653) · [Collinear theorem](https://scholars.wlu.ca/math_faculty/47/) · [Moeckel’s three-body proof](https://www.aimsciences.org/article/doi/10.3934/dcdss.2008.1.631)

This project began with exact inertia derivative tests at squares, rectangles, and rhombi. Those tests gave finite-order rigidity results and examples of how long a changing shape can evade detection. The argument grew to cover general shapes by following their pair distances to complex boundary configurations. The detailed computations and intermediate results are kept in the [research notes](verification/research-notes.md).

## The proof in outline

The proof starts with the inertia, Newtonian potential, and planar distance identities. A hypothetical changing shape then has a complex algebraic distance closure of dimension at most three. Each positive dimension leads to a boundary problem.

| Dimension | What the manuscript uses |
| --- | --- |
| **3** | A component of the signed potential level approaches an adjacent complex collision. The rescaled Newton equations exclude that boundary. |
| **2** | A closed momentum form and a connected infinity divisor force equal masses. The remaining boundary types give incompatible binary force equations. |
| **1** | At each pole place two complementary distances stay finite. The binary equations, conserved quantities, and exact checks of the remaining mass ties exclude the curve. |

Dimension zero means that all pair distances are fixed. Angular momentum then gives uniform rotation. The [working manuscript](manuscript/main.tex) starts with the theorem and traces the dependencies of the full proof.

### A finite test at one instant

The manuscript also proves that some uniform finite number of vanishing inertia derivatives at one collision-free instant forces relative equilibrium. The least sufficient order $N_*$ obeys $14\leq N_*\leq 2^{18}81^{17}$. An exact unequal-mass initial condition gives the lower bound. A polynomial-flow multiplicity estimate gives the upper bound. [Exact lower-bound witness](verification/inertia_jet_witness.py)

<details>
<summary>See a mass-slice example from the verification</summary>

![Two candidate angular momentum invariant gaps cross zero as the third mass varies.](manuscript/figures/invariant_ties.png)

*On the mass slice $(1,2,x,6)$, two comparisons of the invariant $J=UL^2$ meet the equal-index reference. The open circles mark candidate ties. The linked verifier checks those local candidates with exact arithmetic.* [Mass-slice verifier](verification/tied_partition_slice.py) · [Vector figure](manuscript/figures/invariant_ties.pdf)

</details>

## Browse the repository

| Directory | Start here |
| --- | --- |
| [**Manuscripts**](manuscript/) | The full all-mass manuscript, short equal-mass article, and its matching supplement. See the [build instructions](manuscript/README.md). |
| [**Verification**](verification/) | Exact Python and Singular checks, input certificates, and the [detailed research record](verification/research-notes.md). |
| [**Animations**](animations/) | The equal-mass film, a static browser player, and the interactive proof dependency graph. |

To compile from the repository root, run `latexmk -cd -pdf manuscript/main.tex`. For the pinned environment, test suite, and mass-family replay commands, use the [verification guide](verification/README.md).
