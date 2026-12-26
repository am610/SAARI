# Other proof checkers on the Lean proof

Lean's own kernel accepts the proof of `Saari.saari_planar_four_equal_mass`. On December 25, 2026 we ran three other
checkers on the same theorem, with everything it rests on down to Lean's core library. Doppio accepted the current version of the proof, and
`nanoda` accepted the version before it. The third, `con-leche`, stopped at a limit built into it and gave no verdict.

The proof has two versions here. Doppio could not finish the first one, so we rewrote some of its certificates to use
shorter numbers. The statement of the theorem did not change.

| Checker | First version (commit `77e387a`) | Current version |
|---|---|---|
| Doppio | No verdict: declined a multiplication above its size limit, exit status 2 | **Accepted**: `verdict 0`, exit status 0 |
| `nanoda` 0.4.19 | **Accepted**: `Checked 85544 declarations with no errors`, exit status 0 | Not finished yet |
| `con-leche` | No verdict: ran out of its step limit, exit status 3 | Not run |

We ran the checkers ourselves. The table is about the theorem for four equal masses. Doppio also accepted all 90 theorems
of `lean/Saari/Audit.lean` in one file.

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
extra axiom and a false proof. [`doppio/run.sh`](doppio/run.sh) generates these tests.

## `nanoda`: accepted

The checker is `nanoda_bin` from the Lean 4.35.0 toolchain, SHA-256
`cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5`. Its one argument is this configuration file:

```json
{"export_file_path": "headline.ndjson", "use_stdin": false,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true, "num_threads": 2,
 "pp_declars": ["Saari.saari_planar_four_equal_mass"], "pp_to_stdout": true, "print_success_message": true}
```

Output, without the three axioms it also prints:

```
theorem Saari.saari_planar_four_equal_mass : Saari.SaariPlanarFourEqualMass := _
Checked 85544 declarations with no errors
```

This output is from the first version. The run took 1 h 22 min with two threads and about 25 GB of memory. An earlier run with four threads ran out of memory
on a machine with 31 GB. With `nat_extension` on, `nanoda` does large whole-number calculations with its own built-in
arithmetic, which is trusted here.

## `con-leche`: no verdict

The checker is `con-leche` from the same toolchain, SHA-256
`23a32522ea2c79f4ec8b48916272b37a423bda171e57cd83cfcf142eec50e621`. We ran `--verified` on two machines and `--trusted` on
one, on the first version. All three runs stopped at the same place after 13 to 15 minutes:

```
con-leche: internal error: fuel exhausted: defeq loop [at theorem Saari.EqualMass.RP.GoldenY.gnode00._proof_1_1, fold position 70870]
```

No command-line option changes this limit.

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

We ran the two files at the same time on one machine, with Doppio's default work limit. [`doppio/`](doppio/) has the
setup.

## What this does not show

A checker confirms that the proof is right for the statement as written in Lean. It does not confirm that the statement
says what the paper means. For that, read [`Definitions.lean`](../lean/Saari/Definitions.lean) and
[`STATEMENT_MAP.md`](../lean/STATEMENT_MAP.md). The export by `leanexport` is trusted here.
