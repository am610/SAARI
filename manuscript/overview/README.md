# Saari’s conjecture for four equal masses in the plane

This [six-page illustrated paper](saari-overview.pdf) by Ayan Mitra and Phuong M. Cao explains
the [equal-mass theorem](https://arxiv.org/abs/2612.01111). Sections 4 through 6
summarize the proof. The [statement map](https://github.com/am610/SAARI/blob/c3041d247085eeef902f0a6b371d79aace944865/lean/STATEMENT_MAP.md)
documents how the written and formal proofs differ.

## Build

Open this directory in VS Code with LaTeX Workshop, or run `make pdf` here.
The Makefile calls pdfLaTeX through latexmk, stores intermediate files in
`~/Library/Caches/latex-build/saari-overview/` and publishes the PDF and SyncTeX
next to the root source. In Overleaf select `saari-overview.tex` and pdfLaTeX.
All five figures are editable TikZ drawings. A standard full TeX Live
installation supplies the fonts and packages.

## Reproduce the orbital example

Figure 1 uses the smaller real root in the
[reversing-symmetry certificate](https://github.com/am610/SAARI/blob/c3041d247085eeef902f0a6b371d79aace944865/verification/central_triangle_reversing_certificate.json).
The initial triangle has unit side length, so the initial inertia is one.
The analytic solution gives panel A. The script integrates Newton's equations
using fourth-order Runge–Kutta with 2,000 steps to time 0.20 for panels B to D.
It checks the result against 1,000 steps, monitors energy, angular momentum
and the center of mass, and writes the plotted points and reported changes.
Panel D shows one million times the increase in inertia.

The generated data are included. To regenerate them with Python 3 and
the standard library, run the following commands from this directory.

```sh
python3 tools/orbits.py
make pdf
```

The derivative argument uses the exact launch data. The
[algebraic calculation](https://github.com/am610/SAARI/blob/c3041d247085eeef902f0a6b371d79aace944865/verification/central_triangle_reversing.py)
is separate from the numerical illustration.
