# Verification and reproducibility

The [working manuscript](../manuscript/main.tex) gives the proof. This directory contains the Python verifiers, JSON certificates, and [Singular inputs and audit logs](audit/). The [research notes](research-notes.md) preserve the detailed record of the reductions, controls, and certificates.

## Install and check

Start from the repository root. The setup below enters `verification/`, which is the working directory for the replay commands. The replay environment used Python 3.12 and Singular 4.4.1. Make `Singular` available on `PATH` for the commands that invoke it.

```sh
cd verification
python -m pip install -r requirements.txt -r requirements-audit.txt
python -m unittest discover
python inertia_jet_witness.py
```

The last command checks the single-instant lower bound on the least sufficient inertia derivative order.

## Replay the mass-family exclusions

```sh
python doubled_mass_elimination.py --singular Singular
python triple_equal_index_elimination.py
python triple_mass_elimination.py --singular Singular
python critical_equal_index_exclusion.py --singular Singular
python fifth_equal_index_exclusion.py
python near_equal_unequal_index.py
python balanced_tie_exclusion.py
python single_repeated_tie_exclusion.py
```

The calculations use exact coefficients and rigorous ball enclosures for root and sign bounds. Run the near-equal verifier before the single-repetition check. The latter uses the near-equal enclosures in part of its domain.

## Replay the equal-mass finite-triangle and central-Hessian checks

```sh
python central_neighborhoods.py
python finite_triangle_jets.py
python finite_triangle_elimination.py
python finite_triangle_golden_audit.py
python finite_triangle_independent_audit.py
```

For the kernel-verified Lean 4 formalization of the mechanical foundations, dimension-zero rigidity, algebraic pillars, and dimension-stratified proof spine, see [`../lean/README.md`](../lean/README.md).

## Check the Lean proof

From the root of the repository, `make lean-cache && make lean-verify` builds the proof with Lean and audits its axioms. `make lean-doppio`, `make lean-nanoda` and `make lean-con-leche` then check the built proof with three other proof checkers. See [`proof-checkers.md`](proof-checkers.md#run-them-yourself) for the requirements and results.

## Regenerate figures

Use `requirements-plots.txt` for the plotting dependencies. The plot scripts write PDFs and PNGs to [the manuscript’s figure directory](../manuscript/figures/) by default. Each accepts an alternate output directory.

```sh
python -m pip install -r requirements-plots.txt
python plot_invariant_ties.py
```

See the [figure index](research-notes.md#figures) for the remaining plots and the [animation guide](../animations/README.md) to regenerate the movie.
