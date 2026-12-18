import fcntl
import filecmp
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

tex, engine, directory = sys.argv[1:4]
build = Path(directory).resolve()
build.mkdir(parents=True, exist_ok=True)
stem = Path(tex).stem

sync = "--no-synctex" not in sys.argv[4:]
with (build / "build.lock").open("a") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    subprocess.run([
        "latexmk", engine, *(["-synctex=1"] if sync else []), "-interaction=nonstopmode",
        "-halt-on-error", "-file-line-error", f"-outdir={build}", tex
    ], check=True)
    with tempfile.TemporaryDirectory(dir=".", prefix=".publish-") as tmp:
        pending = []
        for suffix in ((".synctex.gz", ".pdf") if sync else (".pdf",)):
            dest = Path(stem + suffix)
            source = build / dest
            if dest.exists() and filecmp.cmp(source, dest, shallow=False):
                continue
            staged = Path(tmp) / dest
            shutil.copyfile(source, staged)
            pending.append((staged, dest))
        for staged, dest in pending:
            staged.replace(dest)
