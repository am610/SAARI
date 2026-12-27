# Lean 4 formalization (`Saari`): Saari's conjecture for four equal masses in the plane

This directory is the Lean 4 companion of the paper *Saari's conjecture for four equal masses in
the plane* (`saari_equal_mass.tex`, arXiv:2612.01111). Its headline result is

```lean
theorem Saari.saari_planar_four_equal_mass : SaariPlanarFourEqualMass   -- Saari/EqualMassTheorem.lean
```

proved with no hypothesis, where (`Saari/Definitions.lean`)

```lean
def SaariPlanarFourEqualMass : Prop :=
  ∀ (G m₀ : ℝ) (a b : ℝ) (q v : ℝ → Fin 4 → Plane),
    IsNewtonianSolution G (fun _ => m₀) a b q v →
    HasConstantMomentOfInertia (fun _ => m₀) a b q →
    IsRelativeEquilibrium (fun _ => m₀) a b q
```

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`
(commit `56a005855ea17e0b0958f73ec801ae140b0a1679`).
Size: 342 modules, 159,446 lines (root module included; the two audit files are not counted).

## For the paper: what is proved, in one paragraph

> The theorem is formalized in Lean 4 (v4.35.0) with Mathlib (v4.35.0): 342 modules, about
> 159,000 lines. The Lean statement `Saari.saari_planar_four_equal_mass` says: for every
> gravitational constant `G > 0`, every common mass `m₀ > 0`, every open time interval `(a, b)`
> and every pair of functions `q, v : ℝ → (ℝ²)⁴` such that on `(a, b)` the four positions are
> pairwise distinct, `q' = v` and `v'` is the Newtonian acceleration, if the moment of inertia
> about the center of mass is constant on `(a, b)`, then there are `t₀ ∈ (a, b)` and `ω ∈ ℝ` such
> that for all `t ∈ (a, b)` the configuration relative to the center of mass is the rotation by
> the angle `ω (t − t₀)` of the configuration at `t₀`. "Unconditional" means that this theorem has
> no hypothesis beyond those in its statement: the Lean sources contain no `sorry`, `admit`,
> `native_decide` or `axiom` declaration, and Lean reports that the theorem depends only on the
> three standard axioms `propext`, `Classical.choice` and `Quot.sound`. Lean's kernel
> checked the proof. Three separately written proof checkers, Doppio, `nanoda` and `con-leche`, also accept
> the theorem and everything it depends on (see
> [`proof-checkers.md`](../verification/proof-checkers.md)). Caveats: several modules
> verify exact computational certificates inside the kernel (`decide`), and a full build needs
> an estimated 8.6 hours of CPU time in total (7.4 hours measured before the certificates were rewritten,
> plus 1.2 hours for the new ones), 18 GiB of resident memory for the heaviest module, and
> a 60 GB address-space allowance for seven modules (see "Resource requirements").

The Lean statement is local in time (an arbitrary open interval; completeness of the orbit is not
assumed) and does not normalize `G`, the mass, the center of mass or the inertia; those reductions
are proved in Lean (`Saari/Conservation.lean`, `Saari/Spine.lean`). The global-time form
`SaariPlanarFourEqualMassGlobal` follows from the same exclusions
(`saari_planar_four_equal_mass_global_of_exclusions equalMassExclusions`; checked in
`Saari/Audit.lean`). A row-by-row comparison of the paper with the Lean declarations is in
[`STATEMENT_MAP.md`](STATEMENT_MAP.md) (in this directory).

## What is unconditional

Everything in the import closure of `Saari.EqualMassTheorem` that is stated without a hypothesis
structure is proved outright. The assembly:

| Statement | Declaration | Module |
|---|---|---|
| Equal-mass theorem | `saari_planar_four_equal_mass : SaariPlanarFourEqualMass` | `Saari/EqualMassTheorem.lean` |
| Closure structure, all four fields | `equalMassPositiveDimClosure : EqualMassPositiveDimClosure`, `equalMassExclusions : EqualMassExclusions` | `Saari/EqualMassTheorem.lean` |
| `d ≤ 3` | `equal_mass_sqDistZariskiDim_le_three` | `Saari/EqualMassDimBound.lean` |
| `d ≠ 1` (given `54 ≤ U²`, supplied by the reduction) | `equal_mass_no_dim_one` | `Saari/EqualMassDimOne/Interface/NoDimOne.lean` |
| `d ≠ 2` | `equal_mass_no_dim_two` | `Saari/EqualMassDimTwo.lean` |
| `d ≠ 3` | `equal_mass_no_dim_three` | `Saari/EqualMassDimThree.lean` |
| `d ≤ 0` ⇒ constant distances ⇒ relative equilibrium | `sqDistZariskiDim_le_zero_imp_constant_distances`, `relativeEquilibrium_of_constant_distances` | `Saari/Spine.lean`, `Saari/DimensionZero.lean` |
| Reduction to `G = 1`, unit masses, centered, `I = 1` | `saari_planar_four_equal_mass_of_positive_dim` | `Saari/Spine.lean` |

Here `d = sqDistZariskiDim a b z` is the Krull dimension of `ℂ[s₀, …, s₅]` modulo the vanishing
ideal of the squared-distance trajectory. The exclusion of `d = 2` uses the exclusion of `d = 1`
twice (once for the trajectory, once as a local statement over every algebraically closed field
containing `ℂ`: `EqualMass.FiniteInertialLaurentModel.no_three_or_more_zeros`).

The supporting modules (`Definitions`, `Conservation`, `DimensionZero`, `Collinear`,
`AlgebraicPillars`, `SurfaceAndRankOne`, `JetFlow`, and the unconditional part of `Spine`:
Zariski dimension, similarity and permutation invariance, the dimension-zero bridge) are also
proved outright; their flagship theorems are listed in `Saari/Audit.lean`.

## Also contained, conditional, not part of this paper's claim

`Saari/Spine.lean` and `Saari/MassStrata.lean` predate the equal-mass proof and also contain
material on arbitrary positive masses. The all-masses theorems there are **reductions**: they take
a hypothesis structure as an argument and nothing in this suite proves that structure.
`saari_planar_four_body_of_stratified_closure (H : StratifiedFourBodyPositiveDimClosure) :
SaariPlanarFourBody` has nine hypothesis fields: `dim_le_three`, `no_dim_one_equal_mass`,
`no_dim_one_triple_mass`, `no_dim_one_doubled_mass`, `no_dim_one_single_repeated`,
`no_dim_one_distinct_ordered`, `dim_two_pairing_divisor`, `no_dim_two_equal_mass`, `no_dim_three`
(likewise `FourBodyPositiveDimClosure`, and `InertiaJetCutoffClosure` /
`BinyaminiNonSingularJetBound17` for the jet-cutoff corollaries). No claim about unequal masses is
made by this release. These modules stay because the equal-mass proof imports them.

## Module map

| Path | Modules | Lines | Content |
|---|---:|---:|---|
| `Saari.lean` | 1 | 119 | Root module (imports the nine supporting modules and `Saari.EqualMassTheorem`) |
| `Saari/EqualMassTheorem.lean` | 1 | 32 | Final assembly |
| `Saari/EqualMassDimBound.lean` | 1 | 1,122 | `d ≤ 3`; the interface `EqualMassExclusions` |
| `Saari/EqualMassHaar.lean`, `Saari/EqualMassJetFlow.lean` | 2 | 3,097 | Shared base of the exclusions: Haar coordinates, rectangle family, 17-variable polynomial jet flow, Lie-derivative tower |
| `Saari/EqualMassDimThree.lean` + `Saari/EqualMassDimThree/` | 1 + 19 | 53 + 24,163 | Exclusion of dimension three |
| `Saari/EqualMassDimOne/` | 189 | 72,389 | Algebraic core of the exclusion of dimension one |
| `Saari/EqualMassDimOne/Interface/` | 6 | 4,441 | From a trajectory to the algebraic model; `equal_mass_no_dim_one` |
| `Saari/EqualMassDimTwo.lean` + `Saari/EqualMassDimTwo/` | 1 + 112 | 48 + 45,398 | Exclusion of dimension two |
| Supporting modules (below) | 9 | 8,584 | Mechanics, dimension zero, reductions |
| **Total** | **342** | **159,446** | |

Not counted: `Saari/Audit.lean` (138 lines) and `Saari/AuditLight.lean` (91 lines), which are not
imported by the root.

### `Saari/EqualMassDimThree/` (19 modules, 24,163 lines; `namespace Saari.EqualMass`)

| Modules | Lines | Content |
|---|---:|---|
| `Kronecker` | 988 | Kronecker-packed polynomial verifier and mod-`p` common-root exclusion |
| `RectFlow` | 5,452 | The jet flow on the unit-inertia rectangle family; the homogeneous velocity system |
| `RectModBridge`, `RectCertHelpers`, `RectShared` | 1,808 | From certificates modulo a prime to statements over `ℂ` |
| `RectCertsBase`, `RectCertsP`, `RectCertsQ` | 4,331 | Exact elimination certificates for the rectangle charts (`decide`) |
| `RectElim` | 1,000 | `no_projective_velocity_at_nonsquare_unitRect` |
| `RuppertDefs`, `RuppertCerts`, `Ruppert` | 3,599 | Irreducibility of a slice pencil by Ruppert's criterion |
| `FastPack`, `FastSound`, `FastGen`, `FastCert`, `FastDet` | 1,272 | Verified modular elimination; the 430 × 430 determinant (`Fast.m430C_det_ne_zero`) |
| `Irred` | 4,390 | `irreducible_gKPoly`: the complex potential level is irreducible |
| `Closure` | 1,323 | `EqualMass.no_dim_three` |

### `Saari/EqualMassDimOne/` (189 modules, 72,389 lines; `namespace Saari.EqualMass`)

| Modules | Count | Lines | Content |
|---|---:|---:|---|
| `Prelude`, `Laurent`, `Normalize` | 3 | 4,930 | Complexified jet polynomials, Laurent phase arcs, time normalization |
| `Infinity`, `InfinityBase`, `InfinityStar`, `InfinityZerosBase`, `InfinityZeros` | 5 | 9,279 | Shape infinity: no distance zero there; the conic elimination identity |
| `LocalBase`, `Local`, `ThreeFive` | 3 | 11,768 | Local finite-time collision analysis: exclusion of four and five vanishing distances, reduction of three |
| `TrueTriple`, `TrueTripleJets`, `TTBase`, `TTGen`, `TTUnifP0`, `TTUnifQ0` | 6 | 11,519 | Exclusion of finite complex true-triple collisions |
| `Triangle*` except `TriangleElim*`, `TriangleMarch*` | 33 | 9,970 | Nontrue triangles: charts, gauges, the two profiles, coprimality, classification (`TrianglesCore`, `TriangleNoDimOneCondCore`) |
| `TriangleElim*` | 52 | 10,210 | Elimination link for both profiles (resultants, packed-integer certificates; `TriangleElimQuot3/4/5` hold 10 MB of stored quotients) |
| `TriangleMarch*` | 86 | 14,680 | The march certificates: generic checker, golden profile (27 node modules), independent profile (27 node modules) |
| `NoThreeOrMoreZeros` | 1 | 33 | `FiniteInertialLaurentModel.no_three_or_more_zeros` |

`Saari/EqualMassDimOne/Interface/` (6 modules, 4,441 lines): `Field` (prime differential jet
ideal on a subinterval), `Curve` (`exists_dimOneCurveModel`), `Laurent`, `Infinity`
(a finite place with three zeros), `Triangles`, `NoDimOne` (`equal_mass_no_dim_one`).

### `Saari/EqualMassDimTwo/` (112 modules, 45,398 lines; `namespace Saari.EqualMass`)

| Modules | Count | Lines | Content |
|---|---:|---:|---|
| `Surface`, `Bridge`, `Indep`, `Quadric`, `Graphs` | 5 | 1,720 | Surface model; the quadric obstruction (not all complementary potentials are constant); collision-graph census |
| `Trdeg*` | 5 | 1,706 | Transcendence degree of the phase field |
| `Divisor*`, `Transverse*`, `FlowBox*` | 10 | 3,931 | Divisorial places, transverse divisors, formal flow box |
| `Tan*` (`TanAlgebra`, `TanOscillator`, `TanPoly`) and `Tangent*` except `TangentSeries*` | 43 | 18,078 | Tangential divisors: coefficient-level exclusions for each limiting collision graph, critical systems |
| `TangentSeries*` | 47 | 19,507 | Series-level exclusions |
| `Closure`, `Exclusion` | 2 | 456 | `DimTwoClosure.no_dim_two_of_dim_one` |

### Supporting modules

| Module | Lines | Content |
|---|---:|---|
| `Saari/Definitions.lean` | 354 | Newtonian solutions, moment of inertia, relative equilibrium; real and complex formulations and their equivalence |
| `Saari/Conservation.lean` | 1,691 | Scaling and center-of-mass reductions, conservation laws, Lagrange–Jacobi, constant-inertia virial and bounds, `K = I U² ≥ 54` |
| `Saari/DimensionZero.lean` | 417 | Constant mutual distances imply relative equilibrium |
| `Saari/Collinear.lean` | 659 | Collinear rigidity (`saari_collinear_global`) |
| `Saari/AlgebraicPillars.lean` | 1,578 | Planar Gram identities, square configuration, auxiliary obstructions |
| `Saari/MassStrata.lean` | 1,219 | Mass strata and weighted Jensen bound (all-masses material) |
| `Saari/SurfaceAndRankOne.lean` | 429 | Auxiliary dimension-two and rank-one identities |
| `Saari/JetFlow.lean` | 966 | 17-variable polynomial jet flow for general masses |
| `Saari/Spine.lean` | 1,271 | Zariski dimension of the squared-distance closure, dimension-zero bridge, top-level reductions |

## Building

```sh
cd lean
lake exe cache get      # precompiled Mathlib v4.35.0 (needs network; once)
lake build              # everything; see the resource requirements first
```

`lakefile.toml` requires Mathlib as `scope = "leanprover-community"`, `rev = "v4.35.0"`;
`lake-manifest.json` pins the exact commits. Light subset only (minutes, a few GB):
`make lean-light` from the repository root, or `lake build Saari.Spine Saari.EqualMassDimBound
Saari.EqualMassHaar`.

### Resource requirements

Measured on one Linux x86-64 host (56 cores, 125 GB RAM, shared with other jobs), one
`lake build <Module>` per module, `LEAN_NUM_THREADS=4`. Mathlib itself was not built (cache). The times are for the version before the
certificates `TriangleElim*` were rewritten for Doppio (327 modules). The rewrite adds about 1.2 hours of build time
on one core, mostly in `TriangleElimMemP3`, `P4a..c` and `P5a..c` (8 to 9 minutes each).

- **Time.** The per-module build times add up to about 19,500 s (5.4 h): dimension one 12,600 s,
  dimension two 3,500 s, dimension three 3,100 s, the rest under 300 s. Slowest modules:
  `EqualMassDimOne.TTGen` 1,095 s, `TTUnifP0` 970 s, `InfinityZeros` 734 s,
  `EqualMassDimThree.RectCertsQ` 689 s, `RectCertsP` 632 s, `RuppertCerts` 436–535 s,
  `EqualMassDimOne.TriangleMarchGoldenYOkR` 467 s, `TriangleProfile` 440 s.
  A complete rebuild in dependency order (all 327 modules, at most 8 cores, 2-4 threads per
  module) took 1 h 52 min for the last 307 modules, per-module times adding up to 15,900 s
  (4.4 h), 22,900 s of CPU time.
  The published sources were then rebuilt once more after a source clean-up (finite heartbeat
  bounds, linter fixes, no `autoImplicit`): all 327 modules, on two cores, one module at a time
  (the last 31, after the final three linter fixes, on one core with one thread: 20 minutes).
  The CPU time of this rebuild adds up to 26,600 s (7.4 h) over the 327 modules, which is also
  the expected cost on a single core; the peak resident set was 16.8 GiB (`TTUnifP0`).
  The final `lake build Saari` completed with no errors (9,374 jobs), the purity scan passed, and
  the axiom audit passed for all 90 theorems. On a loaded host, modules can stall while Lean
  page-faults Mathlib's compiled files from disk; reading the `.olean` files once sequentially
  (`cat` to `/dev/null`) removes the stall.
- **Memory (peak resident set of one Lean process).** `EqualMassDimOne.TTUnifP0` 18.0 GiB;
  `TTGen` 14.0; `TriangleMarchIndepOkR` 13.5; `TriangleElimMemP4a..c`, `P5a..c`, `K4a`, `K4b`, `K5a`, `K5b`
  15–17.5; `EqualMassDimThree.RuppertCerts` 13.0; `RectCertsQ` 11.4; `RectCertsP` 11.3; the 27
  modules `TriangleMarchIndepYNode00..26` 8.6–8.7 each; `TriangleElimMemP3` and `K3` about 10;
  `TriangleMarchGoldenYOkR` 8.2; `EqualMassDimThree.FastCert` 8.0;
  `TriangleElimGoldenHeavy4`/`5` 17. Every other module stays below 8 GiB, and all of
  `EqualMassDimTwo/` below 4 GiB. A plain `lake build` runs several modules at once: three of
  the certificate modules together can exceed 36 GiB. On a machine with less than 64 GB build
  the heavy modules one at a time (`lake build Saari.EqualMassDimOne.TTUnifP0`, …).
- **Address space.** Lean reserves far more virtual memory than it touches (about 1 GiB of stack
  per thread). Under `ulimit -v 40000000` (40 GB) the modules `EqualMassDimThree.RectFlow`,
  `EqualMassDimOne.TTUnifP0`, `TTGen` and `TriangleMarchIndep` fail with "failed to create
  thread" or "out of memory" at 3–8 GiB resident; they build under `ulimit -v 60000000`.
  `TriangleMarchIndepOkR`, `TriangleMarchIndepNodeDefs` and `TriangleMarchIndepSplitDefs` were
  only built under the 60 GB limit. Without an address-space limit none of this applies.
- **Threads.** With `LEAN_NUM_THREADS=8` and the 40 GB limit, `Saari.EqualMassJetFlow` fails with
  "failed to create thread"; it builds with 4. If the per-user process limit (`ulimit -u`) is
  low, Lean can fail with "failed to create thread: Resource temporarily unavailable";
  rebuilding the module is enough.
- **Disk.** About 3.6 GB of build products for this library, plus Mathlib.

### Warnings

The build produces no Lean warnings: no linter warnings and no deprecation warnings. The only
`warning:` lines in the output of `lake build` are Lake's advisories about Mathlib imports ("…
designed for use with the module system …", 136 lines); these are not Lean diagnostics and do
not come from the sources in this directory.

## `autoImplicit` and heartbeat policy

`lakefile.toml` sets `autoImplicit = false` and `relaxedAutoImplicit = false` for the whole
library. No module overrides them: `grep -rl "autoImplicit true" Saari` is empty.

No elaboration limit is switched off. Every `set_option maxHeartbeats` in the sources has an
explicit finite value (`grep -rn "maxHeartbeats 0" Saari` is empty; there is no other option set
to an unlimited value). There are 183 such options in 106 modules, with values between 80,000
and 204,800,000. The largest (12,800,000 and above, 91 occurrences) belong to the certificate
checks, mostly the march modules of `Saari/EqualMassDimOne/`; they were chosen from the measured
cost of each declaration with a margin. All but six are attached with `in` to the one declaration
they apply to; the six file-level options are in `TTGen`, `TTUnifP0`, `TTUnifQ0` (600,000) and
`RectCertsBase`, `RectCertsP`, `RectCertsQ` (1,600,000 and 12,800,000).

## Purity gate and axiom audit

```sh
python3 scripts/purity_scan.py        # no build needed
python3 scripts/audit_axioms.py       # after `lake build`
make lean-verify                      # from the repository root: build + both checks
```

With the library built, three other proof checkers can check it, also from the repository root:

```sh
make lean-doppio                      # x86-64 Linux, 15 GB of memory
make lean-nanoda                      # 20 GB
make lean-con-leche                   # 49 GB
```

[`proof-checkers.md`](../verification/proof-checkers.md#run-them-yourself) has the requirements, times and results.

- `scripts/purity_scan.py` scans `Saari.lean` and every `.lean` file below `Saari/`, in all
  subdirectories, with comments and string literals removed, for `sorry`, `admit`,
  `native_decide` and `axiom`, and fails if it finds one.
- `Saari/Audit.lean` (not imported by the root) contains `#print axioms` for 90 theorems: the
  equal-mass theorem and its assembly, the main intermediate results of the three exclusions, and
  the flagship theorems of the supporting modules (including the conditional reductions, for
  which the audit only says that the reduction itself is axiom-free). `scripts/audit_axioms.py`
  elaborates it and fails unless every report is a subset of
  `{propext, Classical.choice, Quot.sound}`. `Saari/AuditLight.lean` is the subset that needs
  only the light modules (`--file Saari/AuditLight.lean`); it does not cover the equal-mass
  theorem.

Outside `lake build`, Doppio, `nanoda` and `con-leche` checked the headline theorem and its dependencies. Doppio and
`con-leche` also checked all 90 audited theorems; `nanoda` was not run on those (see [`proof-checkers.md`](../verification/proof-checkers.md)).
What these checks do not cover: the correspondence between the Lean statement and the paper's
theorem is a matter of reading the definitions in `Saari/Definitions.lean` (354 lines).

## Licence

The Lean sources in this directory are released under the Apache License 2.0 (see [`LICENSE`](LICENSE)).
