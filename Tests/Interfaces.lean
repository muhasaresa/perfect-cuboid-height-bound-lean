import Tests.Release

/-! Inspect the imported theorem types and local interfaces in the same
checked environment. This file generates the full local signature report. -/

set_option pp.fullNames true
set_option pp.universes true
set_option format.width 120

-- Solution modules, the two versions of the plane theorem and the direct
-- input to the Jacobian proof. @ displays implicit and instance binders.
#check @VojtaConjecture.statement
#print VojtaConjecture.Statement
#print VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit
#print VojtaConjecture.Arithmetic.TowerBounds.VojtaExplicitWith
#print VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded
#print VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize
#print VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.fiveExponentials
#print VojtaConjecture.Arithmetic.VojtaInequality.SharpForm.threeFold
#print VojtaConjecture.Arithmetic.TowerBounds.Data.exceptional
#print VojtaConjecture.Arithmetic.TowerBounds.Data.IsModulus
#check @Theorems.vojta_explicit
#check @Vojta.exists_logJacobiansLE_of_not_hasSmallRelation
#check @Vojta.inequalityConstant_le_tower
#print CuboidHeight.Jacobian.VectorInput
#check @CuboidHeight.Jacobian.vectors
#print CuboidHeight.SurfaceAlternative
#check @CuboidHeight.Inputs.verified_surface

#check @EffectiveMordell.statement
#print EffectiveMordell.Statement
#print EffectiveMordell.Arithmetic.CurveHeights.Plane
#print EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus
#check @MordellPlaneCurves.statement
#print MordellPlaneCurves.Statement
#check @Theorems.mordell_effective
#check @Theorems.riemannRoch_genus
#print CuboidHeight.Inputs.HasModel
#print CuboidHeight.Inputs.PlaneEstimate
#check @CuboidHeight.Inputs.verified_plane
#check @CuboidHeight.Inputs.verified_plane_max

-- The function-field classification actually used and the published open.
#check @CuboidCurves.GaussBonnet.CuboidSections.AdmitsBallPullback.classified
#check @CuboidCurves.Lauricella.Room.surfaceCharts
#check @CuboidCurves.Paper.geometricOpen_eq_nondegenerate
#print CuboidCurves.Paper.lowGenusUnion
#check @CuboidHeight.Comparison.rational_open
#check @CuboidHeight.Comparison.genus_eq
#print CuboidHeight.Comparison.ComplexInput
#print CuboidHeight.Inputs.GenusInput
#check @CuboidHeight.lemmaTwo

-- Full arithmetic and Boolean statements.
#print CuboidHeight.CurveEstimate
#check @CuboidHeight.propositionNine
#print CuboidHeight.TheoremOne
#check @CuboidHeight.theoremOne
#check @CuboidHeight.body_diagonal_lt
#check @CuboidHeight.enumeration
#check @CuboidHeight.decision
#check @CuboidHeight.ByBody.enumeration
#check @CuboidHeight.ByBody.decision
#check @CuboidHeight.ByBody.enumeration_J
#check @CuboidHeight.ByBody.decision_J
#print CuboidHeight.Test.raw
#print CuboidHeight.Test.Paper.statement
#check @CuboidHeight.Independent.strict
#check @CuboidHeight.Test.raw_checked
#check @CuboidHeight.Test.Paper.checked
#check @CuboidHeight.Test.decision_checked
#check @CuboidHeight.Test.manuscript_checked

-- Arbitrary signs, denominators and positive real similarity.
#print CuboidHeight.Chart.Equations
#print CuboidHeight.Chart.Strict
#print CuboidHeight.Represents
#print CuboidHeight.RationalCurveEstimate
#print CuboidHeight.Candidate.Solution
#print CuboidHeight.Candidate.IsPrimitive
#print CuboidHeight.Candidate.Similar
#print CuboidHeight.solutionClasses
#check @CuboidHeight.Candidate.Solution.primitive_scale
#check @CuboidHeight.Candidate.Solution.unbounded
#check @CuboidHeight.Candidate.Similar.perm
#check @CuboidHeight.Chart.Equations.primitive
#check @CuboidHeight.Represents.height
#check @CuboidHeight.strict_rational_iff
#check @CuboidHeight.Chart.Strict.cut_iff
#check @CuboidHeight.rational_curve_of_cover
#check @CuboidHeight.propositionNine_rational
#check @CuboidHeight.projective_bound
#check @CuboidHeight.all_lengths_lt
#check @CuboidHeight.finite_primitive
#check @CuboidHeight.finite_similarity
#check @CuboidHeight.ByBody.similarity_enumeration
#check @CuboidHeight.ByBody.decision_rational
#check @CuboidHeight.Test.rational_checked
#check @CuboidHeight.Test.similarity_checked

-- A pointwise check independent of the height theorem.
#print CuboidHeight.Test.arithmetic
#check @CuboidHeight.Test.arithmetic_iff
#check @CuboidHeight.Test.arithmetic_count
