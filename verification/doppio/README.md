# Checking the Lean proof with Doppio

[Doppio](https://github.com/leanprover/doppio) is a separately written checker for Lean proofs. It is a small x86-64
program with a Lean proof about its own machine code: if it accepts a file, the theorems and definitions in that file
have a model in every set theory, and none of them proves `False`. Its authors call it an experimental, unsupported
research preview.

`lake build` checks the Saari proof with Lean's own kernel. Here the finished proof is exported to a file, with
everything it rests on down to Lean's core library, and Doppio checks that file from the beginning.

**Result (December 25, 2026): accepted.** Doppio ends with `verdict 0` and status 0 on the main theorem and on all 90
audited theorems. See [`proof-checkers.md`](../proof-checkers.md) for the runs and for the other checkers.

An earlier version of the proof got no verdict: Doppio declines a multiplication when the lengths of the two numbers,
in 64-bit words, have a product above `2^30`. The certificates of `lean/Saari/EqualMassDimOne/TriangleElim*` were
rewritten to use only shorter numbers. The theorems they prove did not change.

## Run it

You need x86-64 Linux, `git`, `python3`, [elan](https://github.com/leanprover/elan) and a built library.

```sh
cd lean && lake exe cache get && cd ..      # Mathlib v4.35.0, once
make lean-build-limited MEM=24              # the full build, on a machine with about 30 GB of RAM
make lean-purity                            # source scan and axiom audit
make lean-doppio                            # export and check with Doppio
```

With 64 GB of RAM or more, `make lean-build` works in place of `make lean-build-limited`.

## What `run.sh` checks

1. The Doppio binary has the SHA-256 that its soundness theorem names. The commit and hash are pinned in `doppio.conf`.
2. Controls: Doppio accepts a small true theorem and refuses a `sorry`, an extra axiom and a false proof.
3. `Saari.saari_planar_four_equal_mass` is exported alone. `check_export.py` confirms that the theorem is in the file
   and that the file has no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Doppio then checks the file.
4. The same for all 90 theorems of `lean/Saari/Audit.lean`.

Step 3 matters because `leanexport` exits with 0 for a misspelled name and writes a nearly empty file, which Doppio
accepts.

## Versions

The proof stays on Lean and Mathlib v4.35.0. Doppio's own proof is built with Lean v4.37.0, but checking a file needs only
its binary, which does not depend on the Lean version of the export. We did not rebuild Doppio's own proof; its
`check.sh` does that.

## What this does not show

Doppio confirms that the proof is right, not that the statement says what the paper means. For that, read
`lean/Saari/Definitions.lean` and `lean/STATEMENT_MAP.md`. The export itself is made by Lean's `leanexport`, which is
trusted here.
