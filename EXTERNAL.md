# Checks beyond the default Lean build

The [ordinary replay](RECHECK.md) includes a traversal of private proof bodies, an axiom audit and reconstruction in an empty Lean kernel. This supplement checks the dependency traversal against the expressions themselves, exports the proofs, reconciles the names and supplies the export to two other type checkers.

## Repeating the checks

After a successful strict run of [replay.sh](scripts/replay.sh), use the Linux x86-64 distribution of the [pinned toolchain](DEPENDENCIES.md). The extra command needs zstd and a Linux environment with `/dev/stdin`. From the project root run

```bash
bash verification/run.sh
```

For a short check of the tools and the negative controls alone, use `bash verification/run.sh --controls`. For custom dependency directories set CUBOID_ABC and CUBOID_SATO to their absolute paths first. The [script](verification/run.sh) requests the binaries in the active Lean toolchain, uses a new directory under `.lake/build/`, streams compressed data and runs the steps sequentially. It stops at the first failure. The negative controls deliberately run invalid tests inside a subprocess. Inspect the reported reason for each rejection. A failure to run the program or parse an input does not count as rejecting a proof.

## What is checked

1. [Visit.lean](verification/Visit.lean) loads private bodies without environment extensions. It traverses expression nodes with its own work list, starting at each declaration's type and, for definitions, theorems and opaque constants, its value. It records constants and structure projections, traverses binders and lets, rejects free and metavariables, and accounts for constructor, recursor, mutual-inductive and quotient dependencies. It compares each immediate set to Lean's `getUsedConstantsAsSet`. The *direct references* total sums those set sizes, counting a name at most once per declaration, before adding mutual-block and quotient companions. It records names as sequences of strings and numbers so that escaped and numeric components are unambiguous.
2. [LeanExport](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanExport/Basic.lean) exports Tests.Release with the exact 56 [targets](scripts/audit_release.py) after `--`. Version 3.1.0 of the format includes inductives, constructors and related recursors as a unit. It omits expression metadata by default.
3. [inventory.py](verification/inventory.py) parses the JSON lines. It requires each target to be a theorem with a proof expression index, checks the axiom names, rejects duplicate declarations, compares names with the direct traversal and classifies the additional names. It neither elaborates terms nor establishes their correctness.
4. Chris Bailey's [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27) is implemented in Rust. The [configuration](verification/nanoda.json) enables the Nat and String extensions and permits only `propext`, `Classical.choice` and `Quot.sound`. It rejects any unlisted axiom, even if unused, and prints seven selected statement types. Printing is distinct from checking. The [driver](https://github.com/ammkrn/nanoda_lib/blob/4c544ed4099c8227f07d5de77ad1e69fb0740a27/src/main.rs#L21-L52) checks the full export.
5. Mario Carneiro's [Lean4Lean](https://github.com/digama0/lean4lean) implements type checking in Lean. The [bundled driver](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Main.lean#L103-L117) uses `--import` for exported data. It starts in an empty environment. Its [count](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Lean4Lean/Replay.lean#L128-L226) increments once per added declaration. An inductive block counts once, including its constructors and recursors. It adds Quot as one package, omitting separate additions of Quot.mk, Quot.lift and Quot.ind. The [replay loop](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/Lean4Lean/Replay.lean#L258-L281) compares generated constructors and recursors. It normally skips unsafe and partial declarations. Our traversal rejects them and the export inventory also checks safety. The import driver disables the extra quotient-initialization test for Init.Prelude. The [Lean kernel replay](scripts/recheck.lean) separately checks all four quotient primitives and compares the three axioms against Init.

The [release build definition](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/CMakeLists.txt#L1043-L1083) pins the Lean4Lean bundle to `lean4-bundle-4.35` and Nanoda to `4c544ed4099c8227f07d5de77ad1e69fb0740a27`. Use the export reader. The bundled Lean4Lean executable cannot read the 4.36.0 object files directly. Its underlying compiler version differs from that of the project.

| Linux executable | SHA-256 |
|---|---|
| leanexport | `8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d5` |
| nanoda_bin 0.4.17 | `8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8` |
| lean4lean | `baaec030a70c78562ced2c75866ab0d2410e81ce680b835179ed16570ad5ef97` |

## Controls

[controls.py](verification/controls.py) takes an export of `CuboidHeight.Test.arithmetic_count`. The original export passes both programs. Replacing its proof by its proposition in memory leaves syntactically valid input but changes the type. Nanoda fails at definitional equality and Lean4Lean reports a type mismatch at the named theorem. A separate run denies Classical.choice to Nanoda and requires a diagnostic naming that axiom. These tests make no changes to any source, object or full export. There are 3,369 direct names, 3,509 exported names and 3,120 declaration additions for this example.

## Results for the full export

The uncompressed data stream has 2,068,746,859 bytes and 36,611,690 expression records. Its SHA-256 is `fe09f5f6cb03b62caacfca15a8e8a8c55c358008cab19c19e6c6d08e3d4e0d48`. The order of the target list and the exact toolchain matter for this digest.

The [traversal](verification/Visit.lean) counted 158,873 declarations, including 125,466 theorems, with 5,725,202 direct references. The [inventory](evidence/inventory.txt) accounted for every direct name in the export. Exactly 1,758 more names were exported, all recursors. There are no extra theorems or axioms.

| Kind | Exported names | Additions to the Lean4Lean environment |
|---|---:|---:|
| Theorems | 125,466 | 125,466 |
| Definitions | 28,260 | 28,260 |
| Opaque declarations | 3 | 3 |
| Axioms | 3 | 3 |
| Quotient primitives | 4 | 1 |
| Inductive types | 2,208 | 2,208 |
| Constructors | 2,477 | Included with the types |
| Recursors | 2,210 | Included with the types |
| **Total** | **160,631** | **155,941** |

Nanoda's report confirms successful checking of 160,631 declarations. It prints seven types and the three permitted axioms. Each underscore on the right of a printed theorem suppresses the proof term in the display only. Lean4Lean reported 155,941 additions. Both external checks agree with the independently calculated counts.

The compressed export occupies about 302 MiB. The [inventory](evidence/inventory.txt) is included. Use the commands above to reproduce the proof stream and both reports.

## Repetition on the clean checkout

A clean run of the combined command on 30 December 2026 took 34 minutes 18 seconds, with maximum resident set size 8,934,816 KiB as reported by GNU time. A second build from the same proof sources in a different directory produced identical compressed data, name list, controls, traversal and inventory reports and Nanoda output. Lean4Lean confirmed the same addition count. Compare its final count, since the individual timings vary. See the [verification report](FORMAL_VERIFICATION.md) for the full scope.

## Interpretation

The checks add evidence about the proof terms beyond ordinary compilation. They share the Lean-produced export, and Lean4Lean also uses Lean infrastructure. They do not independently reconstruct the mathematical problem, establish the consistency of the foundational axioms or verify the toolchain and hardware. The [independent arithmetic and algorithm specifications](README.md) address a different question, the correspondence of the theorem and program to Sarsam's paper. That correspondence still requires human review.
