#!/usr/bin/env python3
"""Source purity scan for the Saari Lean suite.

Scans `Saari.lean` and every `.lean` file below `Saari/` (all subdirectories), with comments and
string literals removed, for the forbidden tokens `sorry`, `admit`, `native_decide`, and for
`axiom` declarations. Exit status 1 if any is found.

Usage: python3 scripts/purity_scan.py [LEAN_DIR]      (default: the parent of this script's dir)
"""
import io, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import leanlex

FORBIDDEN = ("sorry", "admit", "native_decide", "axiom")

def lean_files(lean_dir):
    files = [os.path.join(lean_dir, "Saari.lean")]
    for dirpath, _dirs, names in os.walk(os.path.join(lean_dir, "Saari")):
        files += [os.path.join(dirpath, n) for n in names if n.endswith(".lean")]
    return [files[0]] + sorted(files[1:])

def main():
    lean_dir = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.dirname(HERE)
    out = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8")
    files = lean_files(lean_dir)
    bad = []; nlines = 0; dirs = set()
    for path in files:
        with open(path, encoding="utf-8") as fh:
            text = fh.read()
        nlines += text.count("\n")
        dirs.add(os.path.dirname(os.path.relpath(path, lean_dir)))
        code = leanlex.code_only(text)
        for no, line in enumerate(code.split("\n"), 1):
            for tok in FORBIDDEN:
                if re.search(r"(?<![\w.'])%s(?![\w'])" % tok, line):
                    bad.append((os.path.relpath(path, lean_dir), no, tok, line.strip()[:120]))
    for rel, no, tok, snippet in bad:
        out.write("FORBIDDEN %s:%d: `%s`: %s\n" % (rel, no, tok, snippet))
    if bad:
        out.write("FAIL: %d forbidden token(s) in %d Lean files.\n" % (len(bad), len(files)))
        out.flush(); return 1
    out.write("OK: no %s in %d Lean files (%d lines, %d directories: %s).\n" % (
        ", ".join("`%s`" % t for t in FORBIDDEN), len(files), nlines, len(dirs),
        ", ".join(sorted(d or "." for d in dirs))))
    out.flush(); return 0

if __name__ == "__main__":
    sys.exit(main())
