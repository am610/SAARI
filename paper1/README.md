# Paper 1 preparation

The theorem scope is frozen at research commit `b6049d1cf4a1cb13144c015cc08e3b6c92dd5b3b`. The paper leads with uniform collision separation, central neighborhoods, and the angular momentum gap. The fixed-distance proofs, exact derivative calculations, and degree-eight and degree-twelve exclusions are included as technical appendices. Degree-sixteen continuation belongs to the research branch.

## Build the paper and source archive

From the repository root, with pdfLaTeX installed, run

```sh
python3 paper1/build.py --output /tmp/saari-paper1-build
```

The command builds the repository layout and a clean standalone directory using only the six TeX source files. It writes the PDF, source archive, three-pass build logs for each layout, and a JSON summary with the archive SHA-256. To build the archive directly, unpack it into a directory and run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` three times from that directory.

## Replay the proof checks

Install the pinned versions in `requirements.txt` and `requirements-audit.txt` and have Singular available. Run

```sh
python3 paper1/verify.py --logs /tmp/saari-paper1-audit --singular Singular
```

The verifier unpacks the frozen Git snapshot into a temporary directory. It replays the unit tests, the exact calculations cited in the paper, and the proof checks below. The report gives each command, exit status, and log. `--recompute-cas` also reruns the saved characteristic-zero standard-basis calculation for the centered triangle. The default replay checks the saved exact basis results and the separately archived arithmetic witness.

On November 24, 2026, all 33 replay commands passed in Python 3.12.16 with Singular 4.4.1, including 52 unit tests and the independently reconstructed central-triangle projection. The replay used the saved standard-basis artifacts. The repository and standalone builds each produced 135 pages, with 27 pages before the technical appendices and no unresolved references or overfull boxes.

| Result | Principal executable checks |
| --- | --- |
| Collision separation and the cluster limits | `cluster_harmonics.py` checks the Hessians, spectra, and harmonic coefficients. The limiting arguments are in the main text. |
| Equal and near-equal central neighborhoods | `square_neighborhood.py`, `central_neighborhoods.py`, `central_equal_mass.py`, and the central-triangle frame checks. The normalization and angular momentum gap are proved in the main text. |
| Fixed separations, affine dependence, and parallelograms | `fixed_disjoint_pairs.py`, `fixed_adjacent_pairs.py`, `fixed_center_radii.py`, `fixed_incident_center.py`, `fixed_disjoint_center.py`, `affine_dependence.py`, and `parallelogram_infinity.py`. |
| Finite complex velocity fibers and the dimension-three reduction | `affine_line_potential.py`, `configuration_generic.py`, `spin_projection.py`, `gram_flow.py`, and `normalized_flow.py`. The component and periodicity arguments are in Appendix A. |
| Degree-eight and degree-twelve exclusions | `finite_complex_limits.py`, `true_triple_puiseux.py`, `degree_eight_coincidence.py`, and `distance_curve_degree.py`. The divisor and local force proofs are in Appendix C. |
| Rectangle and rhombus reductions | `rectangle_pilot.py`, `rectangle_family.py`, `rectangle_symbolic.py`, `rectangle_exceptions.py`, `rectangle_global.py`, and `rhombus_global.py`. |

The author line is still the inherited working-note placeholder. The source archive is a preparation artifact.
