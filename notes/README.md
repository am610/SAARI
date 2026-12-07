# Manuscript & arXiv Preparation Notes (`notes/`)

This folder collects copy-paste-ready (and `\input`-ready) LaTeX additions for Ayan Mitra's manuscripts ([`../manuscript/main.tex`](../manuscript/main.tex), [`../saari_equal_mass.tex`](../saari_equal_mass.tex), and [`../manuscript/equal_mass_planar.tex`](../manuscript/equal_mass_planar.tex)), together with the Lean 4 unconditional-vs-conditional scope summary and arXiv submission checklist.

## Contents

| File | Purpose |
| --- | --- |
| [`PRESS_SUMMARY.md`](PRESS_SUMMARY.md) | One-page executive press summary, three key advances, and technical fact-checking table |
| [`manuscript_lean_notes.md`](manuscript_lean_notes.md) | Side-by-side guide with exact line locations and copy-paste LaTeX blocks (Option A short note, Option B full section + acknowledgements, and Option C equal-mass sync snippet) |
| [`lean_note_short.tex`](lean_note_short.tex) | Standalone `\input`-ready LaTeX snippet for **Option A** (1-paragraph Lean 4 verification remark for right after Theorem 1 / Section 1) |
| [`lean_section_full.tex`](lean_section_full.tex) | Standalone `\input`-ready LaTeX snippet for **Option B** (`\section*{Formal verification in Lean~4 and acknowledgements}` for the end of `manuscript/main.tex`) |
| [`arxiv_and_lean_scope_checklist.md`](arxiv_and_lean_scope_checklist.md) | Plain-English breakdown of what Lean 4 proves vs. assumes, three-tier novelty summary, arXiv formatting TODOs, and the 5-item human verification checklist |
| [`aiprover_verification_report.md`](aiprover_verification_report.md) | AIProver (`arXiv:2610.05367`) Lean 4 & manuscript proof verification report ($\xi_{\mathrm{TC}}, \xi_{\mathrm{CP}}, \xi_{\mathrm{probe}}, \xi_{\mathrm{SC}}, \xi_{\mathrm{PF}}$), blind back-translation audit, and conclusion-impact assessment |
| [`how_to_generate_plate1.md`](how_to_generate_plate1.md) | Detailed step-by-step architecture, formulas, and customization cookbook for reproducing and modifying `assets/story_figures/plate1_what_is_saari.png` |
