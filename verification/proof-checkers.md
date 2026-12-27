# Other proof checkers on the Lean proof

Lean's own kernel accepts the proof of `Saari.saari_planar_four_equal_mass`. On December 25, 2026 we ran three other
checkers on the same theorem, with everything it rests on down to Lean's core library. All three accept the current version of the proof.

The proof has two versions here. Doppio could not finish the first one, so we rewrote some of its certificates to use
shorter numbers. The statement of the theorem did not change.

| Checker | First version (commit `77e387a`) | Current version |
|---|---|---|
| Doppio | No verdict: declined a multiplication above its size limit | **Accepted**: `verdict 0` |
| `nanoda` 0.4.19 | **Accepted**: `Checked 85544 declarations with no errors` | **Accepted**: `Checked 85792 declarations with no errors` |
| `con-leche` | No verdict: ran out of its step limit (build from Lean 4.35.0) | **Accepted**: `accepted 83356 declarations (--verified)` (newer build, one option changed) |

Every accepted run ended with exit status 0. On December 26 we ran the current version
again with the commands below, and all three accepted it again. We ran the checkers ourselves. The table is about the theorem for
four equal masses. All three checkers also accepted the 90 theorems of `lean/Saari/Audit.lean`, exported to one file.

## Run them yourself

You need `git`, `python3`, [elan](https://github.com/leanprover/elan) and, for Doppio, x86-64 Linux. From the root of the repository:

```sh
make lean-cache                     # precompiled Mathlib v4.35.0, once
make lean-build-limited MEM=24      # build within 24 GiB; with 64 GB of RAM or more, `make lean-build` also works
make lean-purity                    # source scan and axiom audit

make lean-doppio                    # x86-64 Linux only
make lean-nanoda
make lean-con-leche
make lean-checkers                  # or all three, one after the other
```

| Command | Checker | Where it comes from | Memory | Time for the main theorem |
|---|---|---|---:|---:|
| `make lean-doppio` | Doppio | downloaded; commit and SHA-256 pinned in [`doppio.conf`](doppio/doppio.conf) | 15 GB | 70 min |
| `make lean-nanoda` | `nanoda` 0.4.19 | part of the Lean 4.35.0 toolchain | 20 GB | 1 h 25 min |
| `make lean-con-leche` | `con-leche` | commit `542178dc`, downloaded and built with Lean 4.37.0 | 49 GB | 34 min |

Each command runs [`checkers/run.sh`](checkers/run.sh), which stops at the first failure:

1. It confirms that the built library is up to date with the sources.
2. It tries the checker on small test proofs. The checker has to accept two true theorems and refuse a `sorry`, an extra axiom and
   a false proof.
3. It exports the main theorem with everything it rests on. [`check_export.py`](doppio/check_export.py) confirms that the theorem
   is in the file and that the file has no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. This matters because
   `leanexport` exits with 0 for a misspelled name and writes a nearly empty file, which a checker accepts.
4. It runs the checker on that file, then does the same for all 90 theorems of `lean/Saari/Audit.lean`, which takes about as long
   again.

A run that ends with `CHECKED:` and exit status 0 passed. Exports and logs (about 6 GB) go to `verification/checkers/out/`, and the
three checkers share the exports. To check only the main theorem, put `SETS=headline` before the command. `JOBS` sets the number of threads for
`nanoda` (2 by default) and `con-leche` (4 by default); more threads need more memory.

## Input

We built all modules from the sources with Lean and Mathlib v4.35.0, using the precompiled Mathlib. The source scan
passed, and the axiom audit passed for all 90 theorems. `leanexport`, which comes with Lean, then wrote the theorem and
its dependencies to one file:

```sh
cd lean
lake env leanexport Saari.EqualMassTheorem -- Saari.saari_planar_four_equal_mass > headline.ndjson
```

| File | Modules | Bytes | SHA-256 |
|---|---:|---:|---|
| First version, main theorem | 327 | 2,927,623,751 | `57da33301f93b46358a41b5368eb48100218fb0a0e88cde3b933898d434ff332` |
| Current version, main theorem | 342 | 2,940,649,388 | `e676fb31b81a77b133b840fb7594c271d19e77477fd6d3e63192d30efcaa64b6` |
| Current version, 90 audited theorems | 342 | 2,971,165,269 | `aa98ec6fb95f6da4b061156a838c3837a45d001e74a6d083e0b3ca664f383f35` |

`leanexport` needs the Lean toolchain's `bin` folder on `PATH`.

Before the main run, each checker was given small test proofs. Each accepted a true theorem and refused a `sorry`, an
extra axiom and a false proof. [`checkers/run.sh`](checkers/run.sh) generates these tests.

## `nanoda`: accepted

The checker is `nanoda_bin` from the Lean 4.35.0 toolchain, SHA-256
`cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5`. Its one argument is this configuration file:

```json
{"export_file_path": "headline.ndjson", "use_stdin": false,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "num_threads": 2,
 "pp_declars": ["Saari.saari_planar_four_equal_mass"], "pp_to_stdout": true, "print_success_message": true}
```

Output on the current version, without the three axioms it also prints:

```
theorem Saari.saari_planar_four_equal_mass : Saari.SaariPlanarFourEqualMass := _
Checked 85792 declarations with no errors
```

| Run on the current version | Declarations | Time | Memory |
|---|---:|---:|---:|
| Main theorem | 85792 | 1 h 25 min | 20 GB |
| 90 audited theorems | 86379 | 1 h 22 min | 20 GB |

Both runs used two threads. An earlier run with four threads, on the first version, ran
out of memory on a machine with 31 GB. With `nat_extension` on, `nanoda` does large whole-number calculations with its own
built-in arithmetic, which is trusted here.

## `con-leche`: accepted

The `con-leche` in the Lean 4.35.0 toolchain (SHA-256
`23a32522ea2c79f4ec8b48916272b37a423bda171e57cd83cfcf142eec50e621`) stops at a fixed step limit, at
`Saari.EqualMass.RP.GoldenY.gnode00._proof_1_1`. Newer versions no longer have that limit. We built commit
`542178dc` of [con-leche](https://github.com/leanprover/con-leche) with Lean 4.37.0 and ran it with its loop optimizer off:

```sh
git clone https://github.com/leanprover/con-leche && cd con-leche && git checkout 542178dc && lake build con-leche
.lake/build/bin/con-leche --verified --jobs=4 --no-loop-partial-evaluation headline.ndjson
```

With the optimizer on, which is the default, the node checks `gnode00` and `ynode00`, run at the same time,
exceeded a 55 GB memory limit. With it off, they take 13 and 30 seconds and at most 7 GB. Con-leche's theorem `model_exists` covers both settings. We did not rebuild
con-leche's own proof.

| Run on the current version | Declarations | Time | Memory |
|---|---:|---:|---:|
| Main theorem | 83356 | 34 min | 49 GB |
| 90 audited theorems | 83926 | 33 min | 46 GB |

## Doppio: accepted

Doppio declines products of whole numbers above a fixed size. On the first version it stopped at
`Saari.EqualMass.Elim.GoldenData.heavy4._proof_1_1`, about 1.14 times over that size, and a later calculation was about
2,900 times over. We rewrote these certificates in three ways:

- Long numbers are kept as lists of short digits, so no product is near the limit.
- The large resultants are compared at 9 or 15 small integers, which determines them because their degree is known.
- The quotients in the elimination step are stored as data (10 MB in `TriangleElimQuot3/4/5.lean`) and checked by the
  kernel. `lean/scripts/gen_quotients.lean` recomputes them.

| Run on the current version | Result | Time | Memory |
|---|---|---:|---:|
| Main theorem | `verdict 0`, exit status 0 | 70 min | 15 GB |
| 90 audited theorems | `verdict 0`, exit status 0 | 70 min | 15 GB |

We ran the two files at the same time on one machine, with Doppio's default work limit. [`doppio/`](doppio/) has
more about Doppio.

## What this does not show

A checker confirms that the proof is right for the statement as written in Lean. It does not confirm that the statement
says what the paper means. For that, read [`Definitions.lean`](../lean/Saari/Definitions.lean) and
[`STATEMENT_MAP.md`](../lean/STATEMENT_MAP.md). The export by `leanexport` is trusted here.
