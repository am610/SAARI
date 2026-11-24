"""Build Paper 1 in the repository and in a standalone source directory."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
SOURCES = ("main.tex", "paper1/derivative-proofs.tex", "paper1/fixed-separations.tex",
           "paper1/distance-curves.tex", "paper1/rectangle-polynomials.tex", "paper1/references.tex")


def build(source, output, report, name):
    output.mkdir()
    for run in range(1, 4):
        command = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                   f"-output-directory={output}", "main.tex"]
        with (report / f"{name}-pass{run}.log").open("w") as log:
            subprocess.run(command, cwd=source, stdout=log, stderr=subprocess.STDOUT, check=True)
    log = (output / "main.log").read_text()
    if re.search(r"undefined (?:references|citations)|Label\(s\) may have changed", log, re.I):
        raise RuntimeError(f"Unresolved references remain in the {name} build")
    pages = re.search(r"Output written on .*?\(((?:\d\s*)+)p\s*a\s*g\s*e\s*s", log, re.S)
    toc = (output / "main.toc").read_text()
    appendix = re.search(r"Exact derivative and structural proofs\}\{(\d+)\}", toc)
    if pages is None or appendix is None:
        raise RuntimeError(f"The {name} build did not report paper and appendix lengths")
    return {"pages": int(re.sub(r"\s", "", pages.group(1))), "main_text_pages": int(appendix.group(1))-1,
            "overfull_boxes": len(re.findall(r"Overfull \\[hv]box", log))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = args.output.resolve()
    result.mkdir(parents=True, exist_ok=True)
    source_archive = result / "saari-paper1-source.tar.gz"
    with TemporaryDirectory(prefix="saari-paper1-build-") as temp:
        work = Path(temp)
        standalone = work / "standalone"
        for name in SOURCES:
            destination = standalone / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / name, destination)
        repository_result = build(ROOT, work / "root-build", result, "repository")
        standalone_result = build(standalone, work / "standalone-build", result, "standalone")
        if repository_result != standalone_result:
            raise RuntimeError("The two source layouts produced different pagination or warnings")
        shutil.copy2(work / "standalone-build/main.pdf", result / "saari-paper1.pdf")
        with tarfile.open(source_archive, "w:gz") as archive:
            for name in SOURCES:
                archive.add(standalone / name, arcname=name)

    summary = {"repository": repository_result, "standalone": standalone_result,
               "source_sha256": sha256(source_archive.read_bytes()).hexdigest()}
    (result / "build.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
