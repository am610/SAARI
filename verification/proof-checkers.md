# Other proof checkers on the Lean proof

Lean's own kernel accepts the proof of `Saari.saari_planar_four_equal_mass`. On December 25, 2026 we ran three other
checkers on the same theorem, with everything it rests on down to Lean's core library. One accepted it. The other two
stopped at limits built into them and gave no verdict.

| Checker | Result on the main theorem |
|---|---|
| `nanoda` 0.4.19 | **Accepted**: `Checked 85544 declarations with no errors`, exit status 0 |
| `con-leche` | No verdict: ran out of its step limit, exit status 3 |
| Doppio | No verdict: declined a multiplication above its size limit, exit status 2 |

We ran the checkers ourselves. These runs cover the theorem for four equal masses only.

## Input

We built all 327 modules from the sources at commit `77e387a` with Lean and Mathlib v4.35.0, using the precompiled
Mathlib. The source scan passed, and the axiom audit passed for all 90 theorems. `leanexport`, which comes with Lean,
then wrote the theorem and its dependencies to one file:

```sh
cd lean
lake env leanexport Saari.EqualMassTheorem -- Saari.saari_planar_four_equal_mass > headline.ndjson
```

The file has 2,927,623,751 bytes and SHA-256 `57da33301f93b46358a41b5368eb48100218fb0a0e88cde3b933898d434ff332`. All three
checkers read this file. `leanexport` needs the Lean toolchain's `bin` folder on `PATH`.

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

The run took 1 h 22 min with two threads and about 25 GB of memory. An earlier run with four threads ran out of memory
on a machine with 31 GB. With `nat_extension` on, `nanoda` does large whole-number calculations with its own built-in
arithmetic, which is trusted here.

## `con-leche`: no verdict

The checker is `con-leche` from the same toolchain, SHA-256
`23a32522ea2c79f4ec8b48916272b37a423bda171e57cd83cfcf142eec50e621`. We ran `--verified` on two machines and `--trusted` on
one. All three runs stopped at the same place after 13 to 15 minutes:

```
con-leche: internal error: fuel exhausted: defeq loop [at theorem Saari.EqualMass.RP.GoldenY.gnode00._proof_1_1, fold position 70870]
```

No command-line option changes this limit.

## Doppio: no verdict

Doppio declines products of whole numbers above a fixed size. It stopped at
`Saari.EqualMass.Elim.GoldenData.heavy4._proof_1_1`, about 1.14 times over that size. At least one later calculation is
about 2,900 times over, so a pass would need a different form of these certificates. Raising Doppio's work limit with
`--work-gib 20` did not help. [`doppio/`](doppio/) has the setup.

## What this does not show

A checker confirms that the proof is right for the statement as written in Lean. It does not confirm that the statement
says what the paper means. For that, read [`Definitions.lean`](../lean/Saari/Definitions.lean) and
[`STATEMENT_MAP.md`](../lean/STATEMENT_MAP.md). The export by `leanexport` is trusted here.
