# Version 2 and the Lean proof

[Principal declarations](Inputs/Main.lean) · [Complete specification](FORMAL_VERIFICATION.md) · [Version 1 numbering](PROOF_MAP.md)

The index follows the section and equation numbers of the revised manuscript. Prepend `CuboidHeight.` to local names. Names starting with `Vojta.`, `VojtaConjecture.`, `Theorems.`, `EffectiveMordell.`, `MordellPlaneCurves.` or `CuboidCurves.` are already complete.

File paths start at the project root. For `Theorems/` and `New/` use the prepared `.local/abc/src/` tree, for `Final/` use `.local/abc/`, and for `CuboidCurves/` use `.local/kernel-sato/`. The `HeightKernel/` sources listed here are supplied in the ZIP and also assembled in the latter build. The table includes definitions, intermediate implications and their applications. Read the rows for each result together. The principal proofs discharge the intermediate inputs. The last four rows document separate comparisons.

## Statements and heights

| Reference | Meaning | Lean names | Source files |
|---|---|---|---|
| §1, (1) | Positive natural lengths and primitivity | `IsCuboid`, `Primitive`, `IsCuboid.belowBody` | [`CuboidHeight/Basic.lean`](CuboidHeight/Basic.lean) |
| §1, (2)–(5) | Base-two tower and exact budgets | `T`, `L`, `U`, `planeBound`, `D`, `R`, `L₁`, `W`, `heightBudget`, `J` | [`CuboidHeight/Basic.lean`](CuboidHeight/Basic.lean) |
| Theorem 1, (6) | Full conjunction and raw strict consequence | `TheoremOne`, `theoremOne`, `body_diagonal_lt` | [`CuboidHeight/Target.lean`](CuboidHeight/Target.lean), [`Inputs/Main.lean`](Inputs/Main.lean) |
| Theorem 1, (6) | Height conclusion after supplying the geometric input | `theoremOne_of_genus`, `heightBound` | [`Inputs/Conditional.lean`](Inputs/Conditional.lean), [`Inputs/Main.lean`](Inputs/Main.lean) |
| Corollary 2 | Bound on every primitive length, finiteness with labels and up to similarity | `all_lengths_lt`, `finite_primitive`, `finite_similarity` | [`Inputs/Consequences.lean`](Inputs/Consequences.lean) |
| §2, Lemma 3 | Divisibility, integer scaling and division by the edge gcd | `IsCuboid.diagonal_dvd`, `IsCuboid.scale`, `IsCuboid.normalize` | [`CuboidHeight/Primitive.lean`](CuboidHeight/Primitive.lean) |
| §2, Lemma 3 | Primitive projective height | `IsCuboid.projective_height` | [`CuboidHeight/Heights.lean`](CuboidHeight/Heights.lean) |
| §2, Lemma 3 | Signed rational points, uniqueness and height | `Chart.Equations.primitive`, `Represents.unique`, `Represents.height`, `strict_rational_iff` | [`CuboidHeight/Rational.lean`](CuboidHeight/Rational.lean) |
| §2, Lemma 4, (8) | Denominators and sum of heights | `Primitive.den_lcm`, `Primitive.six_ratios` | [`CuboidHeight/Heights.lean`](CuboidHeight/Heights.lean) |

## The surface and the cut

| Reference | Meaning | Lean names | Source files |
|---|---|---|---|
| §3, Proposition 5, (9) | Cut and surface alternative | `Cut`, `SurfaceAlternative` | [`CuboidHeight/Composition.lean`](CuboidHeight/Composition.lean) |
| §3.1, (10)–(11) | Specialized input, slot count and tower threshold | `Jacobian.VectorInput`, `Jacobian.index_count`, `Jacobian.enough` | [`Inputs/JacobianBudget.lean`](Inputs/JacobianBudget.lean) |
| §3.1 | Arithmetic result used for tangent vectors | `Vojta.exists_logJacobiansLE_of_not_hasSmallRelation` | `New/Vojta/Inequality/LogJacobianBound.lean` |
| §3.1 | Actual proof of the input and the alternative | `Jacobian.vectors`, `Jacobian.surface` | [`Inputs/Direct.lean`](Inputs/Direct.lean) |
| §3.2 | The small-root hypotheses and absence of a small relation | `Jacobian.OnChart.small`, `Jacobian.cut_iff_relation` | [`Inputs/Roots.lean`](Inputs/Roots.lean) |
| §3.2, (12)–(13) | Moving ratios and determinant | `Jacobian.OnChart.square`, `Jacobian.Moving.det` | [`CuboidHeight/Speeds.lean`](CuboidHeight/Speeds.lean) |
| §3.2 | Tangency to the square and quotient equations | `Jacobian.OnChart.moving` | [`Inputs/Motion.lean`](Inputs/Motion.lean) |
| §3.3, Lemma 6, (14) | Four unit completions and the weight inequality | `Jacobian.four_choices`, `Jacobian.select` | [`CuboidHeight/Weights.lean`](CuboidHeight/Weights.lean) |
| §3.3 | Local bound and summation over places | `Jacobian.Moving.local_le`, `Jacobian.Moving.average_le` | [`CuboidHeight/Local.lean`](CuboidHeight/Local.lean), [`Inputs/Average.lean`](Inputs/Average.lean) |
| §4, (15)–(16) | Monic cover, inverse and equations | `Cover.meets_of_equations`, `Cover.Meets.equations`, `Cover.base_lift`, `Cover.extra_lift` | [`CuboidHeight/Cover.lean`](CuboidHeight/Cover.lean) |
| §4 | A strict point off the cut, and positive degree on a nonempty cut | `Chart.proper_cut`, `Cut.degree_pos` | [`CuboidHeight/Proper.lean`](CuboidHeight/Proper.lean) |
| §4, (17) | Plane degree and conversion to the six ratios | `projectionDegree`, `chartBudget`, `projection_degree_le`, `eight_chartBudget` | [`CuboidHeight/ProjectionBudget.lean`](CuboidHeight/ProjectionBudget.lean) |

## Projection and elimination

| Reference | Meaning | Lean names | Source files |
|---|---|---|---|
| §4.1, Lemma 7 | Rational root theorem and degree drop | `Elimination.root_height`, `Elimination.leading_bound`, `Elimination.fibre_cases` | [`CuboidHeight/RootBound.lean`](CuboidHeight/RootBound.lean), [`CuboidHeight/Fibres.lean`](CuboidHeight/Fibres.lean) |
| §4.2, Lemma 8 | Factor through the point and generic coordinates | `Elimination.Regular.factor`, `Elimination.Regular.generic` | [`CuboidHeight/FactorThrough.lean`](CuboidHeight/FactorThrough.lean), [`Inputs/Generic.lean`](Inputs/Generic.lean) |
| §4.2, (19) | Quadratic extension preserving specialization | `Elimination.Good.sign`, `Elimination.Good.lift_cover` | [`CuboidHeight/Specialization.lean`](CuboidHeight/Specialization.lean) |
| §4.2 | Generic strictness and specialization of all coordinates | `Elimination.BasePoint.extend`, `Elimination.Fibre.strict`, `Elimination.Fibre.specializes` | [`Inputs/Generic.lean`](Inputs/Generic.lean) |
| §4.3, Lemma 9 | Extension degree and primitive element | `Elimination.Fibre.rank`, `Elimination.Fibre.generates` | [`Inputs/Generate.lean`](Inputs/Generate.lean) |
| §4.3 | Full coordinate field and specialization of the plane projection | `Elimination.Fibre.projection`, `Elimination.Regular.choose` | [`Inputs/Projection.lean`](Inputs/Projection.lean), [`Inputs/Chosen.lean`](Inputs/Chosen.lean) |
| §5.1 | Action on the spanning family | `Elimination.times_y`, `Elimination.square_actions`, `Elimination.acts_lin` | [`CuboidHeight/Powers.lean`](CuboidHeight/Powers.lean), [`CuboidHeight/Quadratics.lean`](CuboidHeight/Quadratics.lean), [`CuboidHeight/LinearForm.lean`](CuboidHeight/LinearForm.lean) |
| §5.1 | Nonzero determinant annihilating the projected pair | `Elimination.pencil_ne`, `Elimination.pencil_zero` | [`CuboidHeight/Pencil.lean`](CuboidHeight/Pencil.lean) |
| §5.1, (21) | Degree and norm of the eliminant | `Elimination.entry_bound`, `Elimination.determinant_bound`, `Elimination.Regular.eliminate` | [`CuboidHeight/Eliminate.lean`](CuboidHeight/Eliminate.lean) |
| §5, Proposition 10, (20) | Integral factor at both points, positive second degree | `Elimination.Chosen.factor`, `Elimination.Chosen.positive` | [`Inputs/Eliminant.lean`](Inputs/Eliminant.lean), [`Inputs/Absolute.lean`](Inputs/Absolute.lean) |
| §5.2 | Kronecker substitution preserves coefficients and norm | `Elimination.encode_coeff`, `Elimination.encode_norm` | [`CuboidHeight/Kronecker.lean`](CuboidHeight/Kronecker.lean) |
| §5.2 | Integral factor estimate via Mahler measure | `Elimination.univariate_factor_bound`, `Elimination.factor_bound` | [`CuboidHeight/FactorBound.lean`](CuboidHeight/FactorBound.lean) |
| §5.2 | Rational irreducibility and all bounds on the chosen factor | `Elimination.irreducible_overQ`, `Elimination.factor_of_dvd` | [`CuboidHeight/RationalFactor.lean`](CuboidHeight/RationalFactor.lean) |

## Genus and plane heights

| Reference | Meaning | Lean names | Source files |
|---|---|---|---|
| §6, (22) | The degree-19 form and rational point exclusion | `Comparison.exceptional`, `Comparison.strict_rational`, `Comparison.exceptional_generic` | [`Inputs/Complex.lean`](Inputs/Complex.lean) |
| §6, Lemma 11 | Constant extension and transfer to complex curves | `Comparison.genusInput_of_complex` | [`Inputs/Complex.lean`](Inputs/Complex.lean) |
| §6.1, (23) | Places, divisors, sections and genus | `Comparison.places`, `Comparison.degree_divisors`, `Comparison.sections_divisors`, `Comparison.genus_eq` | [`Inputs/Compare.lean`](Inputs/Compare.lean) |
| §6.1 | Function field, nonconstancy and generation by body ratios | `Comparison.field_data`, `Comparison.nonconstant`, `Comparison.generates` | [`Inputs/CurveField.lean`](Inputs/CurveField.lean) |
| §6.1 | Classification on each normalization | `CuboidCurves.GaussBonnet.CuboidSections.AdmitsBallPullback.classified` | `CuboidCurves/ProjectiveBallClassification.lean` |
| §6.1 | Surface charts furnishing the metric | `CuboidCurves.Lauricella.Room.surfaceCharts` | `CuboidCurves/ArithmeticMain.lean` |
| §6.1 | Pullback and exclusion of classified images | `Comparison.pullbacks_of_charts`, `Comparison.image_ne`, `Comparison.genus_of_pullback` | [`Inputs/Pullback.lean`](Inputs/Pullback.lean), [`Inputs/Image.lean`](Inputs/Image.lean) |
| §6, Lemma 11 | Genus input and its proofs | `Inputs.GenusInput`, `complex_genus`, `lemmaTwo` | [`Inputs/Genus.lean`](Inputs/Genus.lean), [`Inputs/Sato.lean`](Inputs/Sato.lean) |
| §7.1 | Mordell and genus theorems in abc-lean | `Theorems.mordell_effective`, `Theorems.riemannRoch_genus` | `Theorems/Mordell.lean`, `Theorems/Sanity.lean` |
| §7.1 | Sutherland's solution of the published statement | `EffectiveMordell.statement` | `Final/EffectiveMordell.lean` |
| §7.1 | Rational specialization with smooth-model comparison | `Inputs.plane_of_effective`, `Inputs.verified_plane` | [`Inputs/Mordell.lean`](Inputs/Mordell.lean), [`Inputs/Verified.lean`](Inputs/Verified.lean) |
| §7.1, (24) | Smooth model of the generic field and plane inequality | `Inputs.model_from_coordinates`, `Elimination.Chosen.absolute` | [`Inputs/Genus.lean`](Inputs/Genus.lean), [`Inputs/Absolute.lean`](Inputs/Absolute.lean) |
| §7.2, Lemma 12 | Descent and vanishing derivative | `Elimination.split_at_point`, `Elimination.Factor.critical` | [`CuboidHeight/Descent.lean`](CuboidHeight/Descent.lean) |
| §7.2 | Resultant is nonzero and has the required root | `Elimination.Factor.discrEq_ne`, `Elimination.Factor.discrEq_zero` | [`CuboidHeight/Critical.lean`](CuboidHeight/Critical.lean) |
| §7.2 | Sylvester determinant estimate and root height | `Elimination.discrEq_bound`, `Elimination.Factor.bound` | [`CuboidHeight/ResultantBound.lean`](CuboidHeight/ResultantBound.lean) |
| §§4–7, (18) | Assembly in both orders, with the explicit genus argument supplied in the final proof | `Elimination.Regular.bound`, `Elimination.cover_of_regular`, `critical_estimate` | [`Inputs/Absolute.lean`](Inputs/Absolute.lean), [`CuboidHeight/Fibres.lean`](CuboidHeight/Fibres.lean), [`Inputs/Conditional.lean`](Inputs/Conditional.lean) |

## Final estimates and algorithm

| Reference | Meaning | Lean names | Source files |
|---|---|---|---|
| §8, Proposition 13 | Chart height transfer, homogeneous cut and signed rational version | `Jacobian.OnChart.ratio_le`, `Chart.Strict.cut_iff`, `propositionNine_rational` | [`CuboidHeight/ChartHeight.lean`](CuboidHeight/ChartHeight.lean), [`CuboidHeight/RationalCut.lean`](CuboidHeight/RationalCut.lean), [`Inputs/Consequences.lean`](Inputs/Consequences.lean) |
| §8 | Integral cut, six ratios and logarithmic bound | `propositionNine`, `log_bound_of_estimates` | [`Inputs/Main.lean`](Inputs/Main.lean), [`CuboidHeight/Composition.lean`](CuboidHeight/Composition.lean) |
| §8 | Growth of the four terms and conversion to an integer bound | `R_le`, `L₁_le`, `W_le`, `J_le`, `of_log_le` | [`CuboidHeight/Tower.lean`](CuboidHeight/Tower.lean) |
| §8 | Strict tower gap | `T_gap`, `tower_comparison`, `tower_lt` | [`CuboidHeight/Tower.lean`](CuboidHeight/Tower.lean) |
| §8 | Projective height of every strict rational point | `projective_bound` | [`Inputs/Consequences.lean`](Inputs/Consequences.lean) |
| §9 | Lists and early-return decision for an inclusive cutoff | `ByBody.enumerate`, `ByBody.first?`, `ByBody.decideAt` | [`CuboidHeight/BodyLoop.lean`](CuboidHeight/BodyLoop.lean) |
| §9, Proposition 14 | Break, positive remainder and probes | `ByBody.before_break`, `ByBody.restore`, `ByBody.probe_sound`, `ByBody.probe_complete` | [`CuboidHeight/BodyLoop.lean`](CuboidHeight/BodyLoop.lean) |
| §9 | Multiplicity one and agreement of the two traversals | `ByBody.count_enumerate`, `ByBody.enumerate_perm` | [`CuboidHeight/BodyCount.lean`](CuboidHeight/BodyCount.lean) |
| §9 | Early exit, comparison and existence up to any cutoff | `ByBody.first_eq_head`, `ByBody.decideAt_eq`, `ByBody.decideAt_iff` | [`CuboidHeight/BodyDecision.lean`](CuboidHeight/BodyDecision.lean) |
| §9 | Independent enumeration using edges | `search`, `mem_search`, `search_unique`, `hasSolution_iff` | [`CuboidHeight/Search.lean`](CuboidHeight/Search.lean) |
| Theorem 1, §9 | Unique representatives and decisions at both cutoffs | `ByBody.enumeration`, `ByBody.decision`, `ByBody.enumeration_J`, `ByBody.decision_J` | [`Inputs/Main.lean`](Inputs/Main.lean) |
| Corollary 2, §9 | Real scale between integral triples, primitive uniqueness | `Candidate.Similar.cross`, `Candidate.Similar.perm` | [`CuboidHeight/Similarity.lean`](CuboidHeight/Similarity.lean) |
| Corollary 2, §9 | Similarity representatives and signed rational existence | `ByBody.similarity_enumeration`, `ByBody.decision_rational` | [`Inputs/Consequences.lean`](Inputs/Consequences.lean) |
| §9 | Scaling and absence of a general height bound if any solution exists | `Candidate.Solution.primitive_scale`, `Candidate.Solution.unbounded` | [`CuboidHeight/Similarity.lean`](CuboidHeight/Similarity.lean) |

## Supporting checks and distinct alternatives

| Reference | Meaning | Lean names | Source files |
|---|---|---|---|
| §10.2 | Certificate proofs for group orders in the default build | `Certificate.two_exact`, `Certificate.four_exact`, `Certificate.preimage_exact` | [`HeightKernel/Exact.lean`](HeightKernel/Exact.lean) |
| §10.3 | Independent arithmetic transcription and tower | `Independent.strict`, `Independent.tower_eq`, `Test.Paper.checked` | [`Tests/Standalone.lean`](Tests/Standalone.lean), [`Tests/Release.lean`](Tests/Release.lean) |
| §10.3 | Alternative arithmetic and occurrence count | `Test.arithmetic_iff`, `Test.arithmetic_count` | [`Tests/Arithmetic.lean`](Tests/Arithmetic.lean) |
| §10.3 | Signed rational and similarity tests | `Test.rational_checked`, `Test.similarity_checked` | [`Tests/Signed.lean`](Tests/Signed.lean) |
| §10.1, separate | Full Vojta solution, checked on import | `VojtaConjecture.statement` | `Final/VojtaConjecture.lean` |
| §10.1, separate | Conditional implication using a geometric presentation | `Inputs.Presentation`, `Inputs.verified_presentation` | [`Inputs/Surface.lean`](Inputs/Surface.lean), [`Inputs/Verified.lean`](Inputs/Verified.lean) |
| §10.1, separate | Maximum-form estimate from another Mordell statement | `MordellPlaneCurves.statement`, `Inputs.verified_plane_max` | `Final/MordellPlaneCurves.lean`, [`Inputs/Verified.lean`](Inputs/Verified.lean) |
| §10.1, separate | Sato's projective open set and rational specialization | `CuboidCurves.Paper.geometricOpen_eq_nondegenerate`, `Comparison.rational_open` | `CuboidCurves/PaperExceptional.lean`, [`Tests/GeometricOpen.lean`](Tests/GeometricOpen.lean) |

## Checking the index

Run in the project root after the [strict build](README.md#quick-start) with the pinned Lean release on the search path.

```bash
python3 readers/correspondence.py
bash scripts/lean.sh readers/Jacobian.lean
```

The [name reader](readers/Names.lean) examines the compiled modules, including private parts. Its [driver](readers/correspondence.py) checks 72 rows and resolves 180 distinct declarations in 74 modules. Only use trusted object files. This tests the names and origins. The [verification report](FORMAL_VERIFICATION.md) explains the separate tests of statements, proof paths and axioms.

The supplementary [Jacobian client](readers/Jacobian.lean) proves `CuboidHeight.Article.logJacobian` in the generality of §3.1, including the place weights and quantifiers in (10)–(11). It uses the small-root definition in abc-lean. Both client files are separate from the frozen mathematical inputs.
