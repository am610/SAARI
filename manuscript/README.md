# Manuscript

[Saari’s conjecture for four bodies in the plane](main.tex) is the working manuscript. It opens with the theorem and its proof dependencies, followed by the geometric arguments and exact checks. The references are included in the TeX source.

Build from the repository root with this command.

```sh
latexmk -cd -pdf -interaction=nonstopmode -halt-on-error manuscript/main.tex
```

For a standalone build, copy this directory and run `latexmk -pdf main.tex` inside it. For Overleaf, upload `main.tex` and the `figures/` directory together. If you import the full repository, select `manuscript/main.tex` as the main document.

The PDF and PNG figures share their scientific inputs. The [verification guide](../verification/README.md) and [figure index](../verification/research-notes.md#figures) identify their plotting scripts.
