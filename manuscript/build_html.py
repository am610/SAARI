#!/usr/bin/env python3
"""Regenerate ../main.html from ../saari_equal_mass.tex.

Requires latexmk and pandoc. LaTeX runs in a temporary directory, and its
section and equation numbers are written into the HTML so both versions agree.
Run from any directory: python3 manuscript/build_html.py
"""
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "saari_equal_mass.tex"
OUTPUT = ROOT / "main.html"


def main():
    tex = SOURCE.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(
            ["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error",
             f"-outdir={tmp}", SOURCE.name],
            cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
        aux = (Path(tmp) / "saari_equal_mass.aux").read_text(encoding="utf-8")
        labels = dict(re.findall(r"\\newlabel\{([^}]+)\}\{\{([^{}]*)\}", aux))
        cites = {key: str(n) for n, key in
                 enumerate(re.findall(r"\\bibitem\{([^}]+)\}", tex), 1)}

        def ref(m):
            return rf"\href{{\#{m[1]}}}{{{labels[m[1]]}}}"

        def cite(m):
            nums = ", ".join(rf"\href{{\#ref-{k.strip()}}}{{{cites[k.strip()]}}}"
                             for k in m[2].split(","))
            return f"{{[}}{nums}{', ' + m[1] if m[1] else ''}{{]}}"

        tex = re.sub(r"\\eqref\{([^}]+)\}", lambda m: "(" + ref(m) + ")", tex)
        tex = re.sub(r"\\ref\{([^}]+)\}", ref, tex)
        tex = re.sub(r"\\cite(?:\[([^\]]*)\])?\{([^}]+)\}", cite, tex)
        tex = re.sub(r"\{\\rm\s+([^{}]*)\}", r"{\\mathrm{\1}}", tex)
        tex = re.sub(r"\{\\cal\s+([^{}]*)\}", r"{\\mathcal{\1}}", tex)
        tex = re.sub(
            r"\\begin\{equation\}(.*?)\\label\{([^}]+)\}(.*?)\\end\{equation\}",
            lambda m: rf"\hypertarget{{{m[2]}}}{{}}" + "\n\\begin{equation}"
                      + rf"\tag{{{labels[m[2]]}}}{m[1]}{m[3]}\end{{equation}}",
            tex, flags=re.S)

        # Prefix headings with the numbers LaTeX assigns.
        count, appendix = [0, 0, 0], False

        def number(m):
            nonlocal count, appendix
            if m[0] == r"\appendix":
                count, appendix = [0, 0, 0], True
                return ""
            level = m[1].count("sub")
            count[level] += 1
            count[level + 1:] = [0] * (2 - level)
            top = chr(64 + count[0]) if appendix else str(count[0])
            label = ".".join([top, *map(str, count[1:level + 1])])
            return rf"\{m[1]}section{{{label} "

        tex = re.sub(r"\\appendix\b|\\((?:sub)*)section\{", number, tex)

        tex = re.sub(r"\\begin\{thebibliography\}\{\d+\}",
                     lambda m: "\\section*{References}\n", tex)
        tex = tex.replace(r"\end{thebibliography}", "")
        tex = re.sub(r"\\bibitem\{([^}]+)\}",
                     lambda m: rf"\par\hypertarget{{ref-{m[1]}}}{{{{[}}{cites[m[1]]}{{]}}}} ",
                     tex)

        prepared = Path(tmp) / "prepared.tex"
        prepared.write_text(tex, encoding="utf-8")
        subprocess.run(["pandoc", str(prepared), "--mathml", "-s",
                        "-o", str(OUTPUT)], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
