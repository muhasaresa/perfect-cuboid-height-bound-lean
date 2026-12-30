# Independent verification passes

The first pass compiles the sources with Lean 4.36.0. The second checks the exact transitive axiom reports. The third computes the dependencies of each individual theorem directly from its proof body. The last pass submits the union of those dependencies to Lean's kernel in a new environment.

## Source and axiom checks

Run the scripts from the project root after the Mathlib cache restore. `scripts/check_pins.py` checks the Lean binary revision and the nine package checkouts against the manifest, including their tracked working trees. Each Sato input copied by the preparation script has a verified digest from the pinned release manifest. Every V and M statement, bridge and final file is checked against the documented hash before applying the documented edits.

[The source check](scripts/verify_sources.py) hashes the prepared Lean files, lean-toolchain, lakefile.toml and lake-manifest.json before building. The outer hash covers sorted individual SHA-256 values, two spaces, the relative path and a line feed. It checks 2,527 files for abc-lean, 1,095 for unmodified Sato or 1,116 for the patched dependency. These counts include unused sources. The separate [port check](scripts/audit_port.py) concerns only the 626 modules under PaperExceptional. No hash comparison substitutes for checking the proof.

[Tests/Release.lean](Tests/Release.lean) prints axioms and emits machine-readable records for 56 declarations. They include the three arithmetic solutions, their applications, the intermediate conditional proof, the Sato classification and geometric open, and all public and independent conclusions. The [checker](scripts/audit_release.py) requires a complete set with no duplicate records or unexpected names. The two modes are

- `--standard-only` requires exactly propext, Classical.choice and Quot.sound for 55 targets. It requires just propext and Quot.sound for the elementary `Candidate.Solution.primitive_scale`.
- `--reference` requires the pinned unmodified Sato dependencies where appropriate. The classifier itself inherits six native decisions, and the surface-chart and public conclusions inherit eleven.

[Negative tests](scripts/test_audit.py) remove a target, remove individual axioms, add an unexpected axiom, repeat an axiom, add an unexpected target and test the trust boundary. Two additional cases check the precise smaller set for the scaling theorem. The [arithmetic tests](scripts/test_mutations.py) require the raw equivalence to fail on three changes to the interface and the independent transcription of (3), (14) and (15) to fail on ten changes to numerical constants. They use symbolic variables, a positive control for each specification and reject timeouts. The [certificate checks](scripts/check_certificates.sh) additionally audit 70 declarations of the Sato port and its clients.

## Interface comparison

[Standalone.lean](Tests/Standalone.lean) imports only `Inputs.Main`. Its theorem `CuboidHeight.Independent.strict` is one of the 56 roots. [Interfaces.lean](Tests/Interfaces.lean) prints the actual V, M and S interfaces, key definitions and endpoint types with full names, universes and implicit parameters. The command `bash scripts/lean.sh Tests/Interfaces.lean` prints the report after a successful build. The automatic check writes `.lake/build/interfaces.log` and compares it with [the same SHA-256](Tests/Interfaces.sha256) in both proof modes. A change in pretty-printing alone can change this digest. The independent arithmetic tests still check the expressions in Lean.

## Independent reading of the arithmetic statements

From the root of a completed build run

```bash
lake env lean -j1 -DautoImplicit=false verification/Specification.lean
lake env python3 verification/specification.py
```

[Specification.lean](verification/Specification.lean) elaborates the intended statements with only Lean and two Mathlib imports. It imports no modules from this project or its geometric dependencies. It reads five local object files as data without registering those declarations in the elaborator. Use only trusted builds. This separate process checks the following correspondences.

* The tower in Tests.Raw uses primitive recursion with base n and successor step x ↦ 2^x. The theorem identifying it with T has the expected type for all j and n. The direct statement of `body_diagonal_lt` is checked against the raw formula with T as tower. The raw client is checked independently against the recursive version.
* In Tests.Formula the two decimal exponents, tuple of sizes, tuple destructuring and maximum are compared to separate definitions. In Tests.Paper the full chain including the logarithm and the two tower arguments is compared to a separate arithmetic statement. The comparison also checks the equivalence of this statement with TheoremOne and the fact that the public theorem and the independent client have the corresponding types.
* The same template for a Boolean function of a natural number is instantiated by the paper's `ByBody.decideAt` and the separate `hasSolution`. Both raw decision theorems must be equivalences at the intended tower cutoff. Existence on the right has positivity and the four equations, with no primitivity or ordering requirement.

The test compares expressions structurally up to bound variable names, binder annotations and elaborator metadata. It substitutes the named constants for the corresponding templates and checks the tuple match function as well. It does no tower arithmetic or proof search. Together the tests compare seven definitions and eight theorem types. The [control script](verification/specification.py) first repeats the positive test and then changes the expected text in memory sixteen times. Each run must fail at the corresponding named comparison. A timeout or unrelated error cannot establish a mismatch.

This is an additional check on the translation of the mathematics into Lean. It does not certify the theorem bodies or replace a human reading of the definitions. The [replay](scripts/recheck.lean) and [external checks](EXTERNAL.md) cover the proof bodies, including the fifteen declarations compared here.

## Actual proof paths

[The route check](scripts/routes.lean) reads the declarations of Tests.Release with private proof bodies and extensions disabled. Starting at CuboidHeight.theoremOne, it follows references from the types and bodies. It requires paths to 19 named inputs including the Jacobian inequality, the effective Mordell solution and Sato's classification. It separately checks that six alternate declarations exist in the environment but are absent from that graph, including the unused geometric presentation. This distinguishes an import from a dependency of the proof. It writes .lake/build/routes.log. This traversal has a single root. The kernel pass below rechecks a larger graph, including the alternative proofs and independent tests.

## Per-theorem dependencies from proof bodies

[body_audit.lean](scripts/body_audit.lean) loads the private declarations without extensions. It indexes the references in the types and bodies of the 56 roots and their dependencies. It includes entire mutual inductive blocks and the quotient primitives. From **each root separately** it traverses the graph, counting every reachable declaration including the root itself once, even on cycles. It takes the axiom names directly from the declaration kinds. It rejects unsafe and partial declarations. Eleven roots are independent tests. The other 45 must be defined outside the test modules and have no references into them.

After check_final.sh, run

```bash
bash scripts/check_bodies.sh .local/abc .local/kernel-sato --standard-only
```

In a reference build use `bash scripts/check_bodies.sh .local/abc .local/sato --reference`. This step is included in both modes of replay.sh. It writes `.lake/build/body-audit.log`. The checker requires the precise axiom list for every theorem and compares all records with the first audit. The `generic_eq` column reports which proofs need the generic point comparison in LinearSystemCharts. Only `geometricOpen_eq_nondegenerate` and its rational specialization need it among the audited roots.

The [direct dependency count](evidence/dependencies.tsv) for `CuboidHeight.theoremOne` is 154,111 in the strict port. Combining it with the original enumeration, decision and arithmetic theorems gives 154,279. The 158,873-declaration graph includes the rational statements, finite similarity classes and independent tests. These counts include the three revised cusp lemmas and the horizontal-coordinate identity. [Module counts and source measurements](METRICS.md) include the commands for attributing declarations to individual libraries.

## Empty-kernel replay

[scripts/recheck.lean](scripts/recheck.lean) imports only Lean tooling. It reads all private object data of the target module with environment extensions disabled, starting from named theorems. It walks the types, bodies, mutual inductive blocks, constructors and quotient primitives directly. It rejects unsafe and partial constants, absent declarations and every axiom outside the three standard ones. Each allowed axiom is compared to the declaration in the pinned Init module.

It then uses Lean's `Kernel.Environment.replay` in an empty environment at trust level zero. This checks declarations in dependency order, including the constructors and recursors generated by the kernel. The quotient package is introduced once through Quot and all four primitives and all requested roots are compared to the originals. The method follows Lean 4.36.0's LeanChecker.lean and Lean/Replay.lean. It avoids relying on cached axiom summaries. It still uses Lean's own kernel and object-file reader. It is not a second implementation of Lean's logic.

The V and M implication can be replayed separately after the curve build.

```bash
export LEAN_PATH="$PWD/.local/abc/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
lean -j1 --run scripts/recheck.lean Inputs.Conditional \
  CuboidHeight.theoremOne_of_genus CuboidHeight.decision_of_genus \
  CuboidHeight.enumeration_of_genus CuboidHeight.heightBound_of_genus
```

For the complete kernel port, after compiling Tests.Release with the strict mode, run `bash scripts/recheck.sh .local/abc .local/kernel-sato`. This uses all 56 audited declarations as roots. The [kernel report](evidence/kernel.txt) records a successful replay of the full closure, including the four revised chart arguments and the additional arithmetic and signed rational tests. The reference version is expected to fail this test, because it uses native decisions.

As a negative control, use the following **only in the reference checkout** after `bash scripts/replay.sh --reference`. Require a nonzero exit and a diagnostic naming a nonstandard native axiom. A timeout or a missing module would be inconclusive.

```bash
export LEAN_PATH="$PWD/.local/sato/.lake/build/lib/lean:$PWD/.local/abc/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
lean -j1 --run scripts/recheck.lean Tests.Release CuboidHeight.Independent.strict
```

In the reference run the traversal found the native axiom of `CuboidCurves.Cusps.cuspMotion_residue_cases`. This check inspects the dependencies of just the independent arithmetic conclusion.

## Exported proof terms

The [additional checks](EXTERNAL.md) compare the direct dependency sets against an independent traversal of expression nodes. They inventory the declarations exported for all 56 theorems, check the three permitted axioms and run Nanoda and Lean4Lean. [The controls](verification/controls.py) require rejection of a damaged proof by both tools. These checks are separate from the two axiom audits and the empty Lean kernel run.
