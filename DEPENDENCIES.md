# External proof ledger

References to Sarsam's results use the numbering of [Version 1, the conditional paper](https://hexagonmath.org/2612.01758v1). See the [Version 2 index](CORRESPONDENCE.md) for the revised argument.

[Theorem types](Tests/Interfaces.lean) · [Source hashes](SOURCES.md) · [Checked dependency paths](evidence/routes.txt) · [Individual proof dependencies](evidence/dependencies.tsv) · [Verification commands](scripts/replay.sh)

All inputs compose in one environment. The distinction between a statement and its proof is tested twice. [Statements](Tests/Statements.lean) and [Adapters](Tests/Adapters.lean) require the three solution names to be absent from the statements-only environment. [Inputs](Tests/Inputs.lean) and [Verified](Tests/Verified.lean) then check the types and axioms of the actual solutions. The expected `#check_failure` output in the first stage explains the three unknown-identifier messages.

After replay, run `bash scripts/lean.sh Tests/Interfaces.lean` to print the types and definitions from the imported objects with full names, universes and implicit parameters. The final check saves the same report under `.lake/build/interfaces.log`. The [route check](scripts/routes.lean) walks references from the actual Theorem 1 proof, independently of that larger import environment.

## Versions and provenance

| Input | Revision and licence | Preparation |
|---|---|---|
| Lean 4.36.0 and Lake | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Lake 5.0.0-src+611c117, Apache-2.0 | Linux x86-64 release tar.zst SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`. |
| Mathlib v4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Apache-2.0 | [Manifest](lake-manifest.json) also pins eight transitive packages. The public command `lake exe cache get` retrieved and unpacked 9,117 files on the anonymous checkout. |
| [Alpöge–Anonymous–Claude statements](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14) | `91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14`, Apache-2.0 | All three published files match the archived statements byte for byte. [AAC record](https://math.mit.edu/~drew/alpoge-anon-claude/). |
| [abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) | `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, Apache-2.0 | Its Lean and Mathlib pins are the common ones above. |
| [Sutherland's bridges and solutions](https://math.mit.edu/~drew/abc-lean/bridges/) | SHA-256 per statement, bridge and solution in [prepare_inputs.py](scripts/prepare_inputs.py). No separate bridge licence identified on that page. | Downloaded only for local builds. Remove each statement placeholder. Keep the bridges and proof terms intact. Narrow the aggregate Final import to Theorems.Mordell, Theorems.Vojta and Theorems.Sanity. |
| [Sato v1.0.0](https://github.com/aomussi/perfect-cuboid-lean/tree/c95c2665b483d808360fc2d68e234a322d40f4af) | `c95c2665b483d808360fc2d68e234a322d40f4af`, Apache-2.0. | Lean 4.36.0. Move from upstream Mathlib `6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9` to the common pin. |
| [Guanghao Li's Riemann–Roch](https://github.com/vaca22/riemann-roch-function-fields/tree/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6) | `dbca5beed1da77e2ecd1eec207d0451fa57e8aa6`, Apache-2.0 | Use [Sato's bundled port](https://github.com/aomussi/perfect-cuboid-lean/blob/c95c2665b483d808360fc2d68e234a322d40f4af/vendor/riemann-roch/PORT.md), verified by the same release manifest. |

[prepare_sato.py](scripts/prepare_sato.py) verifies SHA256SUMS against `8a0aac62cb57dad054121859050c17bae3674c16021cd0120419a216ec242b45` and checks each copied file. Only CuboidCurves and the bundled RiemannRoch library are needed. The Stacks and AxiomMath Mordell patches in the wider [verification record](https://github.com/aomussi/perfect-cuboid-lean/blob/c95c2665b483d808360fc2d68e234a322d40f4af/VERIFICATION.md) are unnecessary. The original release can be supplied locally as the last argument to the preparation script. [verify_sources.py](scripts/verify_sources.py) checks the exact prepared trees on reuse.

## V and Proposition 5

`VojtaConjecture.statement : VojtaConjecture.Statement` in Final.VojtaConjecture applies Bridges.VojtaConjecture.of_statements to the solutions from Vojta and Sanity. Its first conjunct is `VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit`. In this formulation Bounded is total degree at most g and a sum of integer coefficient magnitudes at most $2^g$. AlgOfSize indexes the extra variable by none. The exceptional set includes support conditions, failures of chart membership and nonunit tests. Data.IsModulus uses the factorial of fiveExponentials g for each divisor. The lower estimate is conditional on $1\lt\varepsilon$.

[Inputs/Vojta](Inputs/Vojta.lean) specializes the first bounded-degree upper inequality to base and point fields $\mathbb Q$, degree one, $\varepsilon=1/2$, empty S, and explicit modulus. The two numerical functions are in Arithmetic.VojtaInequality.SharpForm. At g = 9 the arguments are fiveExponentials 9 and threeFold 10 2. [Inputs/Surface](Inputs/Surface.lean) derives the desired alternative from this theorem and a geometric Presentation. Its Weil functions, modulus and pointwise estimates are checked. Constructing the presentation is bypassed in the public proof.

The dependency actually used is [Vojta.exists_logJacobiansLE_of_not_hasSmallRelation](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Vojta/Inequality/LogJacobianBound.lean), with the interpolation instance from [New.WittVanishing.Range](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Range.lean). The hypotheses and constants are in [VectorInput](Inputs/JacobianBudget.lean). [Direct](Inputs/Direct.lean) discharges them and proves `Jacobian.surface : SurfaceAlternative`. See [the determinant proof](JACOBIAN_ROUTE.md).

## M and Proposition 9

`EffectiveMordell.statement : EffectiveMordell.Statement` in Final.EffectiveMordell uses Theorems.mordell_effective and Theorems.riemannRoch_genus. The first projection is the plane bound and the second is the smooth-model genus equivalence. `MordellPlaneCurves.statement : MordellPlaneCurves.Statement` in Final.MordellPlaneCurves supplies an alternate maximum bound. It still requires the function-field genus condition.

[Mordell](Inputs/Mordell.lean) proves both conversions to `Inputs.PlaneEstimate`. The first uses EffectiveMordell alone. The second uses MordellPlaneCurves with EffectiveMordell's genus comparison. In degree one the absolute logarithmic height agrees with Mathlib's logHeight₁ on $\mathbb Q$, the discriminant term vanishes and the exponents are $2\cdot10^9$ and $4\cdot10^{16}$. Coefficient bounds apply to every coefficient. The point condition is precisely vanishing at the rational affine pair.

The proof uses `Inputs.verified_plane`. [Genus](Inputs/Genus.lean) constructs the smooth model from the function field over the algebraic closure of $\mathbb Q$ via Lib.Curve.Scheme.OfFunctionField and Bridges.EffectiveMordell.ofAbc. It supplies irreducibility, the generating pair, transcendence of the first coordinate, the equation and the genus bound. [Absolute](Inputs/Absolute.lean) applies M to the affine image, including singular points. [The split case](AFFINE_ROUTE.md) uses a separate resultant argument.

## S and Lemma 2

[Sato v2 §7](https://hexagonmath.org/pdf/2612.00964v2) is used through the following declarations in the release.

| Imported result | Application |
|---|---|
| `CuboidCurves.Lauricella.Room.surfaceCharts` in ArithmeticMain | The actual surface comparison. |
| `CuboidCurves.SquareComparison.SurfaceCharts.hasChartLifts`, `hasMetric_of_chartLifts`, `admitsBallPullback` | [Pullback](Inputs/Pullback.lean) produces the metric hypothesis for every relevant normalization. |
| `CuboidCurves.GaussBonnet.CuboidSections.AdmitsBallPullback.classified` in ProjectiveBallClassification | Equations, nonzero boundary, projective nonconstancy, generation by body ratios and genus at most one imply a classified image. [Image](Inputs/Image.lean) rules out every label. |
| `CuboidCurves.Paper.geometricOpen_eq_nondegenerate` in [PaperExceptional](https://github.com/aomussi/perfect-cuboid-lean/blob/c95c2665b483d808360fc2d68e234a322d40f4af/CuboidCurves/PaperExceptional.lean) | [Independent test](Tests/GeometricOpen.lean) over $\mathbb Q$ using both rational square exclusions. Its lowGenusUnion is the union of the genus-zero and genus-one closed irreducible complex curves of Krull dimension one. |

[Compare](Inputs/Compare.lean) identifies the two genus definitions. [Complex](Inputs/Complex.lean) uses Curve.IsConstantExtension.genus_eq and the strict rational specialization. [Sato](Inputs/Sato.lean) concludes `lemmaTwo : Inputs.GenusInput`. See the [full comparison](SATO_ROUTE.md). [Conditional](Inputs/Conditional.lean) is the earlier implication with precisely this one extra argument.

## Distinct results on finiteness

The [abc-lean authors' account](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/README.md) credits the original proofs to Alpöge and collaborators with Claude, and the simplification to Luke Sernau with Claude. [Sutherland's work](https://math.mit.edu/~drew/abc-lean/bridges/) connects those results to the published statements. The numerical dependencies here are the specific log-Jacobian inequality and effective plane estimate identified above.

[Sato's discussion of the geometric open](https://github.com/aomussi/perfect-cuboid-lean/blob/c95c2665b483d808360fc2d68e234a322d40f4af/README.md#L27-L35) describes an application of [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem C(i), 11 December 2026](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L437-L460). It concerns finiteness on the complement of the geometric exceptional set. The [formalisation scope](https://github.com/openai/math/blob/b114a055eff859a44125453ac48797b1e16702db/lean/docs/383.md) also describes an effective inequality with its own exceptional set. Neither supplies a constant to this proof. No module from openai/math is imported. We use Sato's classification on the normalization and deduce finiteness from the explicit height bound. See the [module inventory](METRICS.md) and [third-party notices](THIRD_PARTY.md).

## Trust and commands

In the strict composition each audited import and endpoint uses only propext, Classical.choice and Quot.sound. The elementary scaling result omits choice. The [certificate changes](KERNEL.md) replace the inherited finite checks. The original reference mode retains the [eleven separate native names](scripts/sato_native.txt) from the [upstream list](https://github.com/aomussi/perfect-cuboid-lean/blob/c95c2665b483d808360fc2d68e234a322d40f4af/native-axioms.json). The classification alone inherits six. The surface charts and final reference statements inherit all eleven. This requires compiler trust solely for those proof computations. [Standard audit](evidence/axioms.txt).

Use `bash scripts/replay.sh --kernel` after the package cache restore. For individual steps follow [the ordered script](scripts/replay.sh). The V and M imports are built by check_inputs.sh, specializations by check_adapters.sh, check_jacobian.sh and check_verified.sh, the plane argument by check_projection.sh and check_curve.sh, the Sato comparison by check_comparison.sh and check_final.sh. The separate check_bodies.sh reads each proof's dependencies and recheck.sh verifies their union in an empty kernel. Use `--reference` for the original Sato version.
