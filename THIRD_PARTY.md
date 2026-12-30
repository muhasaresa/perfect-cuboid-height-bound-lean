# Sources, changes and notices

The proof depends on the specific releases in the [ledger](DEPENDENCIES.md). A source distribution of this project omits all dependency checkouts, Lean binaries, generated dependency files, caches and proof exports. Downloads for the build go into local directories. Retain this document and the accompanying notices with the source package.

## Which terms apply?

* **Software.** Lawrence Sarsam makes the original Lean sources, software and verification tools available under the [Apache License, Version 2.0](LICENSE), to the extent of his rights. This includes the optional clients and distribution tools. The [notice](NOTICE) identifies third-party contributions.
* **Academic documentation.** The original explanatory text in the Markdown files is available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Credit Lawrence Sarsam, give the title and [source](https://github.com/muhasaresa/perfect-cuboid-height-bound-lean), link the licence and identify changes. Code samples follow the software terms. The licence on the documentation does not extend to upstream work, external publications or the third-party notices.
* **Adaptations.** Copyright and licence notices for incorporated material remain in effect. The code in [kernel_overlay.py](scripts/kernel_overlay.py) includes context from Shuma Sato's Apache-licensed modules alongside this project's changes. The build applies those changes to a separate checkout. These adaptations and the local certificate files are distributed under Apache 2.0. See the module list below.
* **Dependencies.** Material obtained from upstream during a build remains subject to its own terms. No permission to redistribute those checkouts is granted here. The three notices below are exact copies. Their descriptions of bundled files refer to the respective upstream distributions.

## Sources and credits

* [Alpöge–Anonymous–Claude notice](licenses/AAC-NOTICE.txt) from the [readable edition](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/NOTICE). The three published statement files are fetched by digest. The [preparation script](scripts/prepare_inputs.py) removes each placeholder declaration before writing the local Lean file.
* [Anthropic notice](licenses/abc-lean-NOTICE.txt) from [abc-lean](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/NOTICE). The preparation adds Lake targets, statement files, bridges and solutions to a dedicated checkout. See also its [attribution list](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/ATTRIBUTION.md).
* [Shuma Sato's notice](licenses/Sato-NOTICE.txt) from [perfect-cuboid-lean](https://github.com/aomussi/perfect-cuboid-lean/blob/c95c2665b483d808360fc2d68e234a322d40f4af/NOTICE). This includes credit for the Riemann–Roch library of Guanghao Li and contributors. The local proof uses Sato's [port](https://github.com/aomussi/perfect-cuboid-lean/blob/c95c2665b483d808360fc2d68e234a322d40f4af/vendor/riemann-roch/PORT.md). The separate Stacks and Mordell patches mentioned in that notice play no role here.
* Andrew V. Sutherland's [MIT-hosted bridges and solutions](https://math.mit.edu/~drew/abc-lean/bridges/) are fetched from his site. The imports of the three final files are narrowed to three modules. Their proof terms and the bridge files are unchanged. We found no separate licence on that page on 30 December 2026. No right to redistribute these downloads is presumed. Do not include a prepared dependency tree in the source archive.
* The [Lean distribution](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [transitive packages](lake-manifest.json) retain their own notices. The package roots for Mathlib, Batteries, Aesop, Qq, ProofWidgets, import-graph, LeanSearchClient and plausible supply Apache 2.0. Cli supplies the MIT licence (copyright 2021 mhuisi). The [external checks](verification/run.sh) use the binaries provided by the Lean project. These include Mario Carneiro's Lean4Lean and Chris Bailey's Nanoda. The source release supplies only the instructions, checker inputs and local audit code needed to repeat the checks.

## Local modifications to Sato's sources

[Preparation](scripts/prepare_sato.py) checks the original manifest and installs a separate Lake configuration on this project's Mathlib pin. The [proof changes](scripts/kernel_overlay.py) apply to the new copy only. They replace finite computations, adapt callers and shorten four chart proofs. The [mathematical details](KERNEL.md) explain which results are verified. The list below was checked by comparing the prepared strict and reference trees.

| Affected modules in CuboidCurves | Change |
|---|---|
| FiniteGroups, Soundness, ProjectiveCongruence, CongruenceSubgroups | Explicit residue sets, accessible scalar lemma, canonical representatives and cardinalities |
| PlaneOrbitReduction, NegativeUnitOrbits, MirrorOrbitReduction, PlaneMirrorExistence, LauricellaGenerators | Membership, orbit and centre arguments |
| Torsion, LambdaInteriorInvolution, PlaneInteriorInvolution | Verified checks of characteristic and involution data |
| Cusps, CuspCounting, CuspMotionCongruence | Cusp tables, counts and membership |
| LinearSystemCharts, CuspTubeCover, CuspTubeDepth | Smaller proofs for the same four chart statements |

The overlay adds 16 tracked certificate modules and five generated modules. Three generated files, UpperInputs, Characteristic and CuspBase, reuse upstream definitions or lemmas. Numbers and Verified come from the [witness generator](scripts/residue_witnesses.py). These five files are created at build time. The corresponding upstream proofs can be checked on the common Mathlib pin with the reference mode in the [instructions](README.md).

## Notice file verification

From the project root, using LF line endings, run

```bash
sha256sum -c <<'EOF'
8341ea04476811f41a65c59b45a515fd574edd5e6ac8f528ebc336fa2cc82c97  licenses/AAC-NOTICE.txt
c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4  LICENSE
7cbceb21b67fcad7283d245b40d05ef1fc275fbdedb800c3c0db58688d12f805  licenses/Sato-NOTICE.txt
d0a90a115d1ff2fbf81c58ff7aa3baabc1aa0e848763d3128ff7565d0a812926  licenses/abc-lean-NOTICE.txt
EOF
```
