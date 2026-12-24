# Manuscript

| Main document | Scope |
| --- | --- |
| [`main.tex`](main.tex) | Full research manuscript for four positive masses in the plane |
| [`equal_mass_planar.tex`](equal_mass_planar.tex) | Short proof-first article for four equal masses |
| [`equal_mass_supplement.tex`](equal_mass_supplement.tex) | Technical supplement for the short article |
| [`../saari_equal_mass.tex`](../saari_equal_mass.tex) | Self-contained combined equal-mass submission source |
| [`nature_ai_methods.tex`](nature_ai_methods.tex) | Methods & auditing case study manuscript |
| [`nature_ai_methods_condensed.tex`](nature_ai_methods_condensed.tex) ([PDF](nature_ai_methods_condensed.pdf)) | Condensed 4-page version of the case study for general readers (compile with XeLaTeX, LuaLaTeX or tectonic) |

In Overleaf, use **Settings → Compiler → Main document** to switch between the full manuscript and the short article. If you pulled the GitHub repository, select `manuscript/main.tex` or `manuscript/equal_mass_planar.tex`. If uploading the contents of this directory as a standalone project, select `main.tex` or `equal_mass_planar.tex` at the project root. Keep the `figures/` and `equal_mass_support/` directories with the TeX sources.

The short article uses checked-in reference labels from its matching supplement, so it compiles in a clean project. To follow the article’s external PDF links after downloading both, save the supplement as `equal_mass_supplement.pdf` beside the article PDF.

## Local build

Run from the repository root.

```sh
latexmk -cd -pdf manuscript/main.tex
latexmk -cd -pdf manuscript/equal_mass_planar.tex
latexmk -cd -pdf manuscript/equal_mass_supplement.tex
```

After editing `saari_equal_mass.tex`, regenerate its web version, `main.html`. This needs latexmk and pandoc.

```sh
python3 manuscript/build_html.py
```

For standalone use, run `latexmk -pdf` with the chosen filename inside this directory.

The equal-mass proofs come from the audited research revision `0943aa7`. If you renumber sections in the supplement, rebuild it and refresh the article's external labels from the repository root.

```sh
python verification/update_equal_mass_references.py manuscript/equal_mass_supplement.aux
```

The PDF and PNG figures share their scientific inputs. The [verification guide](../verification/README.md) and [figure index](../verification/research-notes.md#figures) identify their plotting scripts.
