# Reading the proof against the original conditional paper

[Version 2 correspondence](CORRESPONDENCE.md) · [Proof](Inputs/Main.lean) · [Independent statement](Tests/Standalone.lean) · [Verification](FORMAL_VERIFICATION.md)

The section, proposition and equation numbers on this page follow the [original conditional paper](https://hexagonmath.org/2612.01758v1). For the revised numbering use the [Version 2 index](CORRESPONDENCE.md). Theorem 1 depends on the Jacobian and affine arguments in the table and on Sato's classification. The separate resolved-surface presentation is used only in a conditional alternative. Lean names below are in `CuboidHeight` unless qualified.

| Manuscript | Lean | Status |
|---|---|---|
| (1), §1 | IsCuboid, Primitive, IsCuboid.belowBody | Checked, including IsCuboid.normalize, scale and divide. |
| (2), (3), (14), (15) | T, L, planeBound, D, R, L₁, W, heightBudget, J, U, TheoremOne | Proved T_strictMono, le_T, J_le, tower_lt and theoremOne_of_log. |
| Independent (3), (14), (15) | Test.Paper.B_eq, sizes_eq, budget_eq, statement_iff, checked | All four inequalities checked with a separate reference expression. [Thirteen mutation tests](scripts/test_mutations.py) passed. |
| Public conclusion | TheoremOne.heightBound, Test.raw_iff, Test.raw_of_theoremOne | Checked implication and equivalence. body_diagonal_lt, Independent.strict and Test.raw_checked verified. See [standard-only audit](evidence/axioms.txt) and [paths](evidence/routes.txt). |
| Individual dependencies | scripts/body_audit.lean | [All 56 graphs](evidence/dependencies.tsv) checked in both modes. The main proof uses 154,111 declarations in [4,780 modules](METRICS.md), with no test dependencies. |
| Independent replay | scripts/recheck.lean | The [empty kernel](RECHECK.md) accepted [all 158,873 declarations](evidence/kernel.txt), including the [revised chart proofs](KERNEL.md). |
| Exported proof terms | verification/Visit.lean, verification/inventory.py | [Nanoda](EXTERNAL.md) accepted 160,631 exported declarations including exactly 1,758 additional recursors. [Lean4Lean](EXTERNAL.md) accepted 155,941 declaration additions. |
| Clean reproduction | verification/Compare.lean, verification/objects.py | [Two builds](BUILD_COMPARISON.md) reproduced all six audit logs and 2,146 main objects. [Both additional checkers](EXTERNAL.md) passed with identical proof exports. |
| Specification comparison | verification/Specification.lean | [Fifteen matches](evidence/specification.txt) without importing project modules, including the full chain, the direct strict bound and both decision types. Sixteen changes to the expected statements rejected. |
| §1, rational normalization | Chart.Equations.primitive, Represents.height, strict_rational_iff | [Unique after taking absolute values](CuboidHeight/Rational.lean), with the same projective height. |
| §6, Proposition 9, rational form | Chart.Strict.cut_iff, rational_curve_of_cover, propositionNine_rational | [Arbitrary signs](CuboidHeight/RationalCut.lean) and denominators, H unchanged. |
| §§1, 7, corollaries | projective_bound, all_lengths_lt, finite_primitive, finite_similarity, ByBody.similarity_enumeration, ByBody.decision_rational | [All checked](Inputs/Consequences.lean) using [real similarity](CuboidHeight/Similarity.lean). |
| Independent specifications | Test.arithmetic_iff, Test.arithmetic_count, Test.rational_checked, Test.similarity_checked | Pointwise [volume and divisibility](Tests/Arithmetic.lean), [signed rational locus and real scale](Tests/Signed.lean). |
| §2 | Tests/Statements.lean | All three Final proof imports and axiom checks passed in Tests/Verified.lean. S applied in Inputs/Sato.lean. |
| §2, (3) | Inputs.plane_of_effective, Inputs.plane_of_maximum | Exact ℚ estimates proved by Inputs.verified_plane and Inputs.verified_plane_max. |
| §§3–4 | Chart.Equations.conic, Chart.raw_eq, Chart.Equations.positive_relation, Inputs.generator_size, Inputs.phi_size, Inputs.sections_size | Checked field identities, positive parameters and all size-nine witnesses. The direct proof bypasses construction of Inputs.Presentation. |
| §5, Proposition 5 | surfaceL_nine, surfaceB_lt, surfaceE_nine, outside_nine | Numerical estimates checked. |
| §5, alternate proof | Jacobian.select, Moving.det, Moving.local_le, OnChart.moving, OnChart.small, Moving.average_le, enough, surface_of_vectors | Jacobian.vectors, Jacobian.surface and Chart.proper_cut proved with no unproved mathematical premise. |
| §6, Lemmas 6–8 | Cut.degree_pos, Cover.meets_of_equations, Cover.Meets.equations, projection_degree_le | Affine cover and budget checked. See [affine route](AFFINE_ROUTE.md). |
| §6, Lemma 6 | Elimination.Regular.factor, Good.lift_cover, Fibre.projection, Regular.choose | Geometric specialization and bounded primitive element proved on a component through the point. |
| §6, Lemma 7 | Elimination.pencil_ne, pencil_zero, acts_lin, Regular.eliminate, Chosen.equation, Chosen.factor | Integral determinant, coefficient sum, degree and specialization checked. |
| §6, Lemma 8 | Elimination.encode_coeff, encode_norm, univariate_factor_bound, factor_bound, irreducible_overQ, factor_of_dvd | Integral factor height and rational irreducibility proved. |
| §2, Lemma 2 and §6, Proposition 9 | Inputs.GenusInput, model_from_coordinates, Elimination.leading_bound | Vertical and degree-drop cases proved. Smooth-model transfer proved given the stated genus inequality. |
| §2, Lemma 2 | Comparison.places, degree_divisors, sections_divisors, genus_eq, strict_rational, exceptional_generic, genusInput_of_complex | Genus comparison and extension of constants proved. [Sato comparison](SATO_ROUTE.md). complex_genus and lemmaTwo checked via Sato with the three standard axioms. |
| §2, Sato Appendix A.1 | Certificate.key_injective, canonical_scale, canonical_idem | [Strict port](KERNEL.md) proves both scalar invariances with standard axioms. |
| §2, Sato Appendix A.1 | Certificate.two_bound, fibre_bound, four_bound | Finiteness and upper bounds 48, 256, 12288 with standard axioms. |
| §2, Sato Appendix A | Certificate.two_exact, four_exact, preimage_exact, torsion_checked, plane_checked, special_checked | All targeted group orders and involution tests proved with standard axioms. [Cusp replacements](HeightKernel/CuspTables.lean) also passed targeted standard-axiom checks. The [orbit checks](Tests/KernelOrbits.lean) also pass on clean imports. The chart comparison is checked in [KernelCharts](Tests/KernelCharts.lean). |
| §6, Proposition 9 | chart_ratio_le, eight_chartBudget, Cover.curve_of_cover | All six follow from Cover.Estimate. Absolute case proved using lemmaTwo. Conjugate intersections proved by split_at_point, Factor.critical, Factor.discrEq_ne, Factor.discrEq_zero and Factor.bound. |
| §§1,5,7 | IsCuboid.strict, IsCuboid.projective_height, Primitive.den_lcm, Primitive.six_ratios | Proved. |
| §§2,5 | Inputs.surface_of_vojta, exceptional_cut, explicit_modulus, localHeight_eq, propositionFive | Conditional on Inputs.Presentation. Theorem 1 uses [Jacobian.surface](JACOBIAN_ROUTE.md) instead. |
| §§5–7 | surface_of_outside, log_bound_of_estimates, theoremOne_of_estimates | critical_estimate proved. propositionNine, theoremOne and heightBound checked with Sato. |
| §7 exact loops | ByBody.before_break, restore, probe_sound, count_enumerate, enumerate_perm, first_eq_head, decideAt_eq | [Both cutoffs](SEARCH.md) checked, including first-witness termination and no duplicates. |
| §7 | mem_search, search_nodup, search_complete, search_unique, hasSolution_iff | Bounded enumeration proved for every u. |
| Theorem 1 decision | list_of_height_bound, decide_of_height_bound, decision_of_estimates, Test.raw_decision | enumeration, decision, Test.decision_checked and Test.chain_checked verified with Sato and standard axioms only. |
