# Story Figures & Visual Assets (`assets/`)

This directory contains the narrative dark-field visual plates embedded in [`../index.html`](../index.html) and their reproducible Python generators:

- [`generate_story_figures.py`](generate_story_figures.py) — Master script generating all seven narrative plates (`plate1` through `plate7`) in [`story_figures/`](story_figures/).
- [`generate_plate1_what_is_saari.py`](generate_plate1_what_is_saari.py) — Standalone, CLI-parameterized generator specifically for [`story_figures/plate1_what_is_saari.png`](story_figures/plate1_what_is_saari.png) (`--dpi`, `--pdf`, `--elev`, `--azim`, `--ripple-amp`, `--warp-amp`, `--title`, `--output`).
- **Step-by-Step Guide & Customization Cookbook:** [`../notes/how_to_generate_plate1.md`](../notes/how_to_generate_plate1.md).
