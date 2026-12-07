# `SaariSymLean` — Modeling SymLean (`LeanPDE`) for *The Impossible Dance*

This directory installs **SymLean** ([`lean-dojo/SymLean`](https://github.com/lean-dojo/SymLean), part of [**LeanPDE**](https://leandojo.org/leanpde.html), *arXiv:2612.04720*) on `leanprover/lean4:v4.36.0` alongside **FloatLib** and **Mathlib `v4.36.0`**, and models how SymLean replaces external untrusted computer-algebra and interval-arithmetic scripts (`verification/*.py`, `verification/audit/*.sing`) with **proofs and numerical certificates checked directly inside Lean 4's kernel**.

Note: the main `SAARI` formalization in [`../lean/`](../lean/) remains pinned independently to `leanprover/lean4:v4.33.1`.

---

## 1. Architectural Comparison: Current Hybrid Pipeline vs. SymLean (`LeanPDE`) Model

| Verification Layer in *The Impossible Dance* (`arXiv:2612.01111`) | Current `SAARI` Stack (`verification/` + `lean/`) | SymLean / `LeanPDE` Alternative (`symlean/`) |
|---|---|---|
| **Polynomial clearing, `gcd`, & algebraic number-field reductions** (`finite_triangle_jets.py`, `one_equal_cycle.py`) | External `SymPy` scripts (`sp.expand`, `sp.factor`, `sp.gcd`) outside Lean | In-kernel `cas` proofs of degree-8/degree-16 clearing identities, `ℚ[X]` polynomial `gcd`, and quotient-ideal eliminations (`SymbolicPillars.lean`) |
| **Multivariate Gröbner bases & Rabinowitsch eliminations** (`verification/audit/*.sing`) | External `Singular 4.4` scripts (`std`, `slimgb` checking `1 ∈ I`) | In-kernel Buchberger `cas` & `#cas [groebner]` proving `Ideal.span` equality, `MonomialOrder.lex` Gröbner property, and `(1 : ℂ) ∈ Ideal.span {…}` (`SymbolicPillars.lean`) |
| **Linear differential operators & radial ODEs** (`sec:no-equal-mass-orbit-surface`) | Manual `HasDerivAt` / algebra or external `SymPy` | In-kernel `cas` on `iteratedDeriv` / `deriv` and `#cas [dsolve]` proving the `(3/8)λ³` vs `(3/4)λ³` half-harmonic mismatch (`SymbolicPillars.lean`) |
| **High-degree resultant real-root counting & isolation** (`one_equal_cycle.py`, `balanced_tie_exclusion.py`, `finite_triangle_jets.py`) | External `SymPy` Sturm chains (`count_roots`, `intervals`) & `acb_poly.roots` | In-kernel `cas` certifying `Fintype.card (P.rootSet ℝ)` and rational isolating intervals up to **degree 12** and **degree 30** (`RootIsolation.lean`) |
| **Multi-dimensional parameter-box exclusions** (`near_equal_unequal_index.py`, `balanced_tie_exclusion.py`) | External 160-bit `python-flint` (`arb`) scripts or 180-line manual `linarith` chains | One-line `cega` rational-box proofs (`16.8 < C` on the 3D near-equal hyperrectangle), `EnclosedOn` on `ℝ^3`, and `FloatLib` `interval` on `4^(1/3)` (`BoxCertificates.lean`) |
| **Large subdivided mesh / multi-box tables** (256-box near-equal & multi-cell tie sweeps) | Python loops over `arb` boxes (`256` boxes in `near_equal_unequal_index.py`) | Sharded 96-bit `CAS.Cert` `GridBall` checkers (`cert_shard` + `cert_aggregate` + `exists_cell` + `Cond.holds_of_run`) evaluated in Lean's kernel (`BoxCertificates.lean`) |

---

## 2. Module Overview (`symlean/`)

| File | Description |
|---|---|
| [`SaariSymLean/SymbolicPillars.lean`](SaariSymLean/SymbolicPillars.lean) | Degree-8 Heron & degree-16 distinct-cube clearing (`cas`), golden-profile & cubic-root `Ideal.span` memberships (`cas`), `MvPolynomial (Fin 3) ℚ` lexicographic Gröbner basis (`golden_profile_groebner_span_eq`, `golden_profile_is_lex_groebner`), Rabinowitsch unit-ideal equilateral Gram obstruction `(1 : ℂ) ∈ Ideal.span {…}`, `one_equal_cycle` clearing & `ℚ[X]` coprimality, and `d = 2` half-harmonic `iteratedDeriv 3` radial operators + `#cas [groebner]` / `#cas [dsolve]` |
| [`SaariSymLean/RootIsolation.lean`](SaariSymLean/RootIsolation.lean) | Exact **degree-15** balanced-tie resultant `R_Γ(w)` (`Γ(w) = Γ(1)` eliminating `z = ∛2`) ideal membership, Taylor shift, root count (`= 1`), and `10⁻⁷` isolation in `(1.0020575, 1.0020576)`, `∛2` & `∛4` root isolations, degree-12 `finite_triangle_jets.py` minimal polynomial (`0` real roots and global strict positivity `∀ A : ℝ, 0 < P₁₂ A`), and the exact **degree-30** `one_equal_cycle.py` resultant roots in `(0.3187, 0.3188)` and `(0.6812, 0.6813)` with `cega` interior negativity on `[0.32, 0.68]` |
| [`SaariSymLean/BoxCertificates.lean`](SaariSymLean/BoxCertificates.lean) | One-line 3D `cega` proof of `16.8 < C` across the near-equal mass box (`near_equal_3d_box_center_gt_16_8_cega`), `CAS.Certificate.EnclosedOn` on `ℝ^3`, `FloatLib` `interval` enclosure of `(4 : ℝ)^(1/3)`, 3D balanced-tie ratio box (`cega`), and a `LeanPDE`-style 16-cell 96-bit multi-shard `GridBall` verifier (`cert_shard` + `cert_aggregate saariGammaAll` + `balanced_gamma_envelope_via_shards`) |
| [`scripts/verify_symlean.sh`](scripts/verify_symlean.sh) | Builds `SaariSymLean` in kernel-certificate mode, scans for forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`), and verifies via `#print axioms` that all 29 theorems depend strictly on `{propext, Classical.choice, Quot.sound}` |
| [`scripts/lean-cc.sh`](scripts/lean-cc.sh) | `LEAN_CC` C-compiler/linker wrapper pairing Lean `v4.36.0`'s bundled sysroot/headers with `clang`/`lld` `22.1.4` on older `glibc` Linux hosts |

---

## 3. Build & Run Verification

```bash
cd symlean
bash scripts/verify_symlean.sh
```

Or build interactively with `lake`:

```bash
cd symlean
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_CC="$PWD/scripts/lean-cc.sh"
export LEAN_AR="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/llvm-ar"
lake build
```

---

## 4. Roadmap to Full End-to-End `SAARI` Closure via SymLean

To close the remaining positive-dimension hypotheses of `StratifiedFourBodyPositiveDimClosure` in [`../lean/Saari/Spine.lean`](../lean/Saari/Spine.lean) using the `LeanPDE` / `SymLean` paradigm:

1. **Port `lean/Saari/*.lean` from `v4.33.1` to `v4.36.0`** so `Saari` and `CAS` share one Lake workspace.
2. **Discharge univariate & bivariate resultant exclusions via `RootIsolation` (`cas` / `of_exprRootCheck`):**
   - `fifth_equal_index_exclusion.py` & `one_equal_cycle.py` (degree-30 and degree-63 resultant root isolations, following `one_equal_cycle_deg30_*`).
   - `critical_equal_index_exclusion.py` & `triple_mass_elimination_*.sing` (lexicographic elimination ideals + Sturm/Descartes root certificates).
3. **Discharge multi-box Arb Krawczyk / interval exclusions via `CAS.Cert.Shard` (`cert_shard` + `cega`):**
   - Convert the 256-box certificate of `near_equal_unequal_index.py` and the subdivided parameter boxes of `balanced_tie_exclusion.py` and `single_repeated_tie_exclusion.py` into sharded `GridBall` modules (`batch := 64`, `-j1` per shard module across parallel Lake jobs, exactly as in `BlowupZoo`'s `NavierStokesNonuniqueness`).
   - Certify the order-13 non-equilibrium initial-state jet witness (`inertia_jet_witness.py`: $I'(0) = \dots = I^{(13)}(0) = 0,\; I^{(14)}(0) \ne 0$) via `CAS.Cert` ball recurrence evaluation + interval Krawczyk contraction.
