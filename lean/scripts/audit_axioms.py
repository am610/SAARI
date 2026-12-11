#!/usr/bin/env python3
"""Kernel axiom audit of the headline theorems (`Saari/Audit.lean`).

Elaborates `Saari/Audit.lean` (or the file given with `--file`, e.g. `Saari/AuditLight.lean`) with `lake env lean` (the library must already be built) and fails
unless (1) Lean exits with status 0 and reports no error, (2) every `#print axioms` command of the
file produced a report, and (3) every report lists only axioms among
`propext`, `Classical.choice`, `Quot.sound` (so, in particular, no `sorryAx`, no
`Lean.ofReduceBool` / `Lean.trustCompiler`, no user axiom).

Usage: python3 scripts/audit_axioms.py [LEAN_DIR] [--file Saari/AuditLight.lean] [--log FILE]
Environment: LAKE (default `lake`).
"""
import io, os, re, subprocess, sys
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def main():
    args = [a for a in sys.argv[1:]]
    log = None
    if "--log" in args:
        k = args.index("--log"); log = args[k + 1]; del args[k:k + 2]
    audit_file = os.path.join("Saari", "Audit.lean")
    if "--file" in args:
        k = args.index("--file"); audit_file = args[k + 1]; del args[k:k + 2]
    here = os.path.dirname(os.path.abspath(__file__))
    lean_dir = os.path.abspath(args[0]) if args else os.path.dirname(here)
    out = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8")
    src = open(os.path.join(lean_dir, audit_file), encoding="utf-8").read()
    wanted = re.findall(r"^#print axioms (\S+)", src, flags=re.M)
    # `-DElab.async=false`: elaborate the `#print axioms` commands one after another.  With the
    # default (asynchronous) elaboration Lean starts one thread per command, which fails with
    # "failed to create thread" under an address-space limit (`ulimit -v`).
    proc = subprocess.run([os.environ.get("LAKE", "lake"), "env", "lean", "-DElab.async=false",
                           audit_file],
                          cwd=lean_dir, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    txt = proc.stdout.decode("utf-8", errors="replace")
    if log:
        with open(log, "w", encoding="utf-8") as fh:
            fh.write(txt)
    reports = {}
    for name, axs in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]", txt, flags=re.S):
        reports[name] = {a.strip() for a in axs.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", txt):
        reports[name] = set()
    problems = []
    if proc.returncode != 0:
        problems.append("lean exited with status %d" % proc.returncode)
    if re.search(r"(^|\s)error:", txt):
        problems.append("lean reported an error")
    if "sorryAx" in txt:
        problems.append("sorryAx occurs in the output")
    for name in wanted:
        if name not in reports:
            problems.append("no axiom report for %s" % name)
        elif reports[name] - ALLOWED:
            problems.append("%s depends on %s" % (name, sorted(reports[name] - ALLOWED)))
    if problems:
        out.write(txt[-4000:] + "\n")
        for p in problems:
            out.write("FAIL: %s\n" % p)
        out.flush(); return 1
    out.write("OK (%s): %d audited theorems depend only on axioms among %s.\n" % (audit_file, len(wanted), sorted(ALLOWED)))
    out.flush(); return 0

if __name__ == "__main__":
    sys.exit(main())
