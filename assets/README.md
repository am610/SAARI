# Story Figures & Visual Assets (`assets/`)

This directory contains the narrative dark-field visual plates embedded in [`../index.html`](../index.html) and their reproducible Python generators:

- [`generate_story_figures.py`](generate_story_figures.py) — Master script generating all seven narrative plates (`plate1` through `plate7`) in [`story_figures/`](story_figures/).
- [`generate_plate1_what_is_saari.py`](generate_plate1_what_is_saari.py) — Standalone, CLI-parameterized generator specifically for [`story_figures/plate1_what_is_saari.png`](story_figures/plate1_what_is_saari.png) (`--dpi`, `--pdf`, `--elev`, `--azim`, `--ripple-amp`, `--warp-amp`, `--title`, `--output`).
- **Step-by-Step Guide & Customization Cookbook:** [`../notes/how_to_generate_plate1.md`](../notes/how_to_generate_plate1.md).

## Proof verification diagram

Edit [the TikZ source](story_figures/human_ai_pipeline.tex) and run
`make -C assets/story_figures pdf` from the repository root. The build uses
Python 3, latexmk, pdfLaTeX, and Poppler's `pdftocairo`. It publishes the PDF
and SyncTeX together and generates [wide](story_figures/human_ai_pipeline.svg)
and [phone](story_figures/human_ai_pipeline_phone.svg) layouts for the home
page and press kit. Keep the SVG description in `export_svg.py`
and the alt text on both pages in sync with the figure.
