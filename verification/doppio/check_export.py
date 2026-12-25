#!/usr/bin/env python3
"""Check what a Lean export (ndjson) declares, before a proof checker reads it.

A checker's yes is about the file it was given. `leanexport` exits with 0 for a theorem name that does
not exist and writes a nearly empty file, which every checker accepts. So this script fails unless each
requested name is in the export as a theorem and the only axioms are Lean's three standard ones.

Usage: python3 check_export.py EXPORT.ndjson NAMES.txt [SUMMARY.json]
"""
import hashlib, json, re, sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
KINDS = ("axiom", "def", "inductive", "opaque", "quot", "thm")


def main():
    export, names_file = sys.argv[1:3]
    wanted = open(names_file, encoding="utf-8").read().split()
    names, count, theorems, axioms = {0: ""}, dict.fromkeys(KINDS, 0), set(), set()
    digest, size = hashlib.sha256(), 0
    is_name = re.compile(rb'"in":')
    is_decl = re.compile(rb'^\{"(%s)":' % "|".join(KINDS).encode())
    with open(export, "rb") as fh:
        for line in fh:
            digest.update(line)
            size += len(line)
            decl = is_decl.match(line)
            if decl:
                kind = decl.group(1).decode()
                count[kind] += 1
                if kind == "thm":
                    theorems.add(names[json.loads(line)["thm"]["name"]])
                elif kind == "axiom":
                    axioms.add(names[json.loads(line)["axiom"]["name"]])
            elif is_name.search(line[:40]) or b'"in":' in line[-24:]:
                rec = json.loads(line)
                if "in" in rec:
                    part = rec.get("str") or rec.get("num")
                    last = part["str"] if "str" in rec else str(part["i"])
                    prefix = names[part["pre"]]
                    names[rec["in"]] = prefix + "." + last if prefix else last
    problems = ["not in the export as a theorem: " + n for n in wanted if n not in theorems]
    problems += ["axiom not allowed: " + a for a in sorted(axioms - ALLOWED)]
    if not wanted:
        problems.append("no theorem names given")
    if len(sys.argv) > 3:
        with open(sys.argv[3], "w", encoding="utf-8") as fh:
            json.dump({"requested_theorems": len(wanted), "declarations": count, "axioms": sorted(axioms),
                       "bytes": size, "sha256": digest.hexdigest(), "problems": problems}, fh, indent=1)
    for p in problems:
        print("FAIL: " + p)
    if not problems:
        print("OK: %d requested theorems, %d theorems and %d declarations in all, axioms %s"
              % (len(wanted), count["thm"], sum(count.values()), ", ".join(sorted(axioms)) or "none"))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
