module

public import SaariSymLean.SymbolicPillars
public import SaariSymLean.RootIsolation
public import SaariSymLean.BoxCertificates

/-!
# `SaariSymLean`: Kernel-Checked CAS & Rigorous Numerics for *The Impossible Dance*

Root module modeling **SymLean** (`lean-dojo/SymLean`, <https://leandojo.org/leanpde.html>) as an
in-kernel alternative to the external Python (`SymPy`, `python-flint` `arb`/`acb`) and `Singular`
scripts in `verification/`:

- `SaariSymLean.SymbolicPillars`: Symbolic polynomial clearing identities, Buchberger lexicographic
  Gröbner bases & Rabinowitsch unit-ideal eliminations (`Ideal.span`), polynomial `gcd`
  coprimality, and third-order half-harmonic radial ODE operators via `cas` and `#cas`.
- `SaariSymLean.RootIsolation`: Kernel-certified real root counts (`Fintype.card (p.rootSet ℝ)`)
  and isolating intervals for the balanced-tie cubic (`4 X³ + 3 X² - 3`), cube roots (`X³ - 2`,
  `X³ - 4`), the degree-12 independent finite-triangle polynomial (`finite_triangle_jets.py`), and
  the degree-30 equal-index resultant polynomial (`one_equal_cycle.py`) via `cas`.
- `SaariSymLean.BoxCertificates`: Multi-dimensional rational-box certificates (`cega`,
  `CAS.Certificate.EnclosedOn`), FloatLib real-power intervals (`interval`), and a `LeanPDE`-style
  96-bit `CAS.Cert` `GridBall` dyadic mesh verifier (`Cond.holds_of_run` + `decide +kernel`).
-/
