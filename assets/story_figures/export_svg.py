"""Publish both TikZ layouts as self-contained SVGs with accessible text."""

from pathlib import Path
import subprocess
import sys
import tempfile
from xml.etree import ElementTree as ET

ET.register_namespace("", "http://www.w3.org/2000/svg")
ET.register_namespace("xlink", "http://www.w3.org/1999/xlink")


def export(pdf, width):
    # Poppler outlines the glyphs, so browsers do not need the TeX fonts.
    root = ET.fromstring(subprocess.check_output(["pdftocairo", "-svg", pdf, "-"]))
    _, _, w, h = map(float, root.attrib["viewBox"].split())
    root.attrib.update(width=str(width), height=str(round(width * h / w)), role="img")
    root.set("aria-labelledby", "title desc")
    title = ET.Element("title", id="title")
    title.text = "Verification of the planar four-body proof"
    desc = ET.Element("desc", id="desc")
    desc.text = """Mitra and Cao track six distances at constant moment of inertia.
The drawing shows four bodies moving from an equilateral triangle with one body
at its center to a different shape. Open circles mark their starting points.
AI tools helped draft lemmas and scripts. The authors revised drafts after failed checks.
Lean verified 342 proof modules, and 90 theorems passed an axiom audit.
The leanchecker-paranoid tool replayed the two modules containing the equal-mass
theorem and its reduction. Refuto found no refutations in time-limited tests of
two statements and five claims about the definitions.
For four equal masses moving without collisions, all six distances stay fixed.
Singular and Arb check calculations for unequal masses. That case still requires
additional assumptions in Lean."""
    root.insert(0, title)
    root.insert(1, desc)
    title.tail = desc.tail = "\n"
    output = ET.tostring(root, encoding="utf-8") + b"\n"
    svg = Path(pdf).with_suffix(".svg").name
    if Path(svg).exists() and Path(svg).read_bytes() == output:
        return
    with tempfile.TemporaryDirectory(dir=".", prefix=".publish-") as tmp:
        staged = Path(tmp) / svg
        staged.write_bytes(output)
        staged.replace(svg)


if __name__ == "__main__":
    export(sys.argv[1], 1120)
    export(sys.argv[2], 558)
