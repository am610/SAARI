# LaTeX Notes to Add to Ayan’s Original Manuscripts

These LaTeX blocks document the `159,446`-line Lean 4 formalization ([`../lean/`](../lean/README.md)), its exact unconditional-vs-conditional scope, and collaborator/NCSA acknowledgements without Modifying the manuscript files automatically. Raw `.tex` versions are also saved beside this file in [`lean_note_short.tex`](lean_note_short.tex) and [`lean_section_full.tex`](lean_section_full.tex).

---

## Option A — Concise 1-Paragraph Note
*(Recommended right after Section 1 / line 96 of [`../manuscript/main.tex`](../manuscript/main.tex) or right after Theorem 1 / line 45 of [`../saari_equal_mass.tex`](../saari_equal_mass.tex); also available as [`lean_note_short.tex`](lean_note_short.tex).)*

```latex
\paragraph{Note on Lean~4 formal verification.}
Alongside the $112$ exact symbolic and interval-arithmetic verification
scripts in \path{verification/}, this work is accompanied by an
$159{,}446$-line kernel-verified Lean~4 library (\path{lean/}, built on
Lean~\texttt{v4.35.0} and Mathlib~\texttt{v4.35.0} with zero
\texttt{sorry}s and zero custom axioms, reproducible via \texttt{make}
at \href{https://github.com/am610/SAARI}{\texttt{github.com/am610/SAARI}}).
For four equal masses Lean~4 proves Saari's conjecture with no
hypothesis (\texttt{Saari.saari\_planar\_four\_equal\_mass}), checked by
the Lean kernel and by three other proof checkers, Doppio, \texttt{nanoda} and \texttt{con-leche}. Lean~4 also unconditionally proves the equivalence between the Euclidean
($\mathbb{R}^2$) and complex ($\mathbb{C}$) formulations of Saari's
conjecture, center-of-mass and unit-gravity reductions, conservation of
energy and angular momentum, the Lagrange--Jacobi identity, Sundman's
inequality, $J=K$ relative-equilibrium rigidity, the lower bound $K=IU^2\ge54$
for four unit masses with $G=1$, complete dimension-zero mutual-distance rigidity
($d=0$) for all $n\ge2$ and all positive masses, and five
finite-dimensional algebraic and symplectic lemmas entering dimensions
$d\in\{1,2,3\}$ (the planar Gram square obstruction, unit-square
fourth-order velocity rigidity, the $d=2$ connected pairing-divisor
theorem forcing $m_1=m_2=m_3=m_4$, the equal-mass $d=1$ fourth-order
pole sign contradiction, and finite-triangle $q=0$ exclusion). For
unequal masses, the
remaining global positive-dimension ($d\in\{1,2,3\}$) complex
algebraic-geometric and computer-assisted exclusions proved in this
manuscript enter the top-level Lean~4 reduction (\path{Saari/Spine.lean})
as explicit typed hypotheses (\texttt{FourBodyPositiveDimClosure} and
\texttt{StratifiedFourBodyPositiveDimClosure}), providing a machine-checked
boundary between kernel-verified mechanics/algebra and the analytic and
symbolic-interval proof.
```

---

## Option B — Full Standalone `\section*{Formal verification in Lean~4 and acknowledgements}` Block
*(Recommended at the end of [`../manuscript/main.tex`](../manuscript/main.tex) prior to `\appendix`, replacing the provisional closing sentence at lines 31267–31274; also available as [`lean_section_full.tex`](lean_section_full.tex).)*

```latex
\section*{Formal verification in Lean~4 and acknowledgements}

To complement the $112$ exact symbolic and ball-arithmetic scripts in
\path{verification/} ($20{,}187$ lines of Python, Singular, and
FLINT/Arb code), the repository includes a $159{,}446$-line Lean~4
formalization in \path{lean/} (\texttt{leanprover/lean4:v4.35.0},
Mathlib~\texttt{v4.35.0}, $342$ modules, zero \texttt{sorry}s, zero custom axioms;
the audited theorems depend only on \texttt{propext},
\texttt{Classical.choice}, and \texttt{Quot.sound}). For four equal
masses it proves Saari's conjecture with no hypothesis
(\texttt{Saari.saari\_planar\_four\_equal\_mass}), checked by the Lean
kernel and by three other proof checkers, Doppio, \texttt{nanoda} and \texttt{con-leche}. Its supporting modules include:
\begin{enumerate}
\item \emph{Problem specification (\path{Saari/Definitions.lean}):}
  Formalizes collision-free planar Newtonian $n$-body solutions in
  $\mathbb{R}^2$ with explicit \texttt{HasDerivAt} derivatives and proves
  isometric equivalence with the $\mathbb{C}$ formulation.
\item \emph{Analytical mechanics and $d=0$ rigidity
  (\path{Saari/Conservation.lean}, \path{Saari/DimensionZero.lean}):}
  Unconditionally proves center-of-mass reduction, energy and angular
  momentum conservation, $\ddot I = 4T - 2U$, Sundman's inequality,
  $J=K$ rigidity, $K=IU^2\ge54$, and branch-cut-free mutual-distance
  rigidity ($d=0$) for all $n\ge2$ and all positive masses.
\item \emph{Algebraic and symplectic pillars
  (\path{Saari/AlgebraicPillars.lean}):}
  Unconditionally proves the planar four-body Gram square obstruction,
  unit-square fourth-order velocity rigidity, $d=2$ bipartite
  pairing-divisor mass equality ($m_1=m_2=m_3=m_4$), the equal-mass
  $d=1$ fourth-order pole sign contradiction, and finite-triangle $q=0$
  exclusion.
\item \emph{Conditional proof spine (\path{Saari/Spine.lean}):}
  Proves conditional top-level reductions from the equal-mass and
  general positive-mass planar four-body conjectures to explicit
  structures (\texttt{EqualMassPositiveDimClosure} and
  \texttt{FourBodyPositiveDimClosure}) packaging the
  $d\in\{1,2,3\}$ complex-boundary and computer-algebra exclusions
  established in this manuscript. The equal-mass structure is proved
  in Lean (\texttt{equalMassPositiveDimClosure}); the general-mass
  structure remains a hypothesis.
\end{enumerate}

\paragraph{AI use declaration and acknowledgements.}
OpenAI Codex contributed to the mathematical exploration, exact symbolic
and interval-arithmetic verification scripts, and manuscript drafting.
Google Antigravity performed an independent mathematical and
computational audit, implemented characteristic-zero resultant
reconstructions and interval monotonicity checks, and constructed the first
version of the Lean~4 formalization in \path{lean/}. The author thanks Phuong~M.~Cao
(National Center for Supercomputing Applications, University of Illinois
Urbana-Champaign) for collaboration on high-performance computational
auditing and formal verification infrastructure. Computations were
performed on NCSA supercomputing resources at UIUC. The author conceived
the problem and initial approach and takes full responsibility for the
results presented here. All sources, certificates, and the
\texttt{Makefile}-automated Lean~4 build are available at
\href{https://github.com/am610/SAARI}{\texttt{https://github.com/am610/SAARI}}.
```

---

## Option C — Short Sync Snippet for `saari_equal_mass.tex` & `manuscript/equal_mass_planar.tex`
*(Updates the script count from `110` $\to$ `112` / `20,187` lines and adds the collaborator + `make` build note to the existing `\section*{Acknowledgement}` and `\section*{Computational Resources}` blocks around lines 2448–2458 of [`../saari_equal_mass.tex`](../saari_equal_mass.tex) and lines 259–269 of [`../manuscript/equal_mass_planar.tex`](../manuscript/equal_mass_planar.tex).)*

```latex
% Append to \section*{Acknowledgement}:
The author thanks Phuong~M.~Cao (NCSA, University of Illinois
Urbana-Champaign) for collaboration on independent computational
auditing and the Lean~4 formalization pipeline.

% Update in \section*{Computational Resources}:
The Lean~4 formalization (\path{lean/}, verifiable via \texttt{make}),
the $112$ verification scripts (\path{verification/}, $20{,}187$ lines),
and all computational certificates are maintained in the
\href{https://github.com/am610/SAARI}{SAARI GitHub repository}.
```
