import Inputs.Main
import Tests.Conditional
import Tests.GeometricOpen
import Tests.Paper
import Tests.Standalone
import Tests.Signed
import Tests.Arithmetic

namespace CuboidHeight.Test

theorem raw_checked : raw := raw_of_theoremOne theoremOne

theorem Paper.checked : Paper.statement := Paper.statement_iff.mpr theoremOne

example : ∀ a b d p q r c : ℕ,
    0 < a → 0 < b → 0 < d → 0 < p → 0 < q → 0 < r → 0 < c →
    p ^ 2 = b ^ 2 + d ^ 2 → q ^ 2 = a ^ 2 + d ^ 2 →
    r ^ 2 = a ^ 2 + b ^ 2 → c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 →
    Nat.gcd (Nat.gcd a b) d = 1 → c < reference 6 (10 ^ 21 + 1) := raw_checked

theorem decision_checked : hasSolution (reference 6 (10 ^ 21 + 1)) = true ↔
    ∃ a b d p q r c : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < c ∧
      p ^ 2 = b ^ 2 + d ^ 2 ∧ q ^ 2 = a ^ 2 + d ^ 2 ∧
      r ^ 2 = a ^ 2 + b ^ 2 ∧ c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 :=
  raw_decision_of_genus lemmaTwo

theorem manuscript_checked : ByBody.decideAt (reference 6 (10 ^ 21 + 1)) = true ↔
    ∃ a b d p q r c : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < c ∧
      p ^ 2 = b ^ 2 + d ^ 2 ∧ q ^ 2 = a ^ 2 + d ^ 2 ∧
      r ^ 2 = a ^ 2 + b ^ 2 ∧ c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 := by
  rw [ByBody.decideAt_eq, decision_checked]

theorem chain_checked (a b d p q r c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hc : 0 < c)
    (hP : p ^ 2 = b ^ 2 + d ^ 2) (hQ : q ^ 2 = a ^ 2 + d ^ 2)
    (hR : r ^ 2 = a ^ 2 + b ^ 2) (hC : c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2)
    (hg : Nat.gcd (Nat.gcd a b) d = 1) :
    Real.log (c : ℝ) ≤ (J : ℝ) ∧ c ≤ 3 ^ J ∧
    3 ^ J ≤ 3 ^ (reference 5 (10 ^ 21) ^ (10 ^ 18)) ∧
    3 ^ (reference 5 (10 ^ 21) ^ (10 ^ 18)) < reference 6 (10 ^ 21 + 1) :=
  chain_of_genus lemmaTwo a b d p q r c ha hb hd hp hq hr hc hP hQ hR hC hg

#print axioms VojtaConjecture.statement
#print axioms EffectiveMordell.statement
#print axioms MordellPlaneCurves.statement
#print axioms Theorems.vojta_explicit
#print axioms Theorems.mordell_effective
#print axioms Theorems.riemannRoch_genus
#print axioms CuboidHeight.Inputs.verified_plane
#print axioms CuboidHeight.Inputs.verified_plane_max
#print axioms CuboidHeight.Inputs.verified_surface
#print axioms CuboidHeight.theoremOne_of_genus
#print axioms CuboidHeight.heightBound_of_genus
#print axioms CuboidHeight.enumeration_of_genus
#print axioms CuboidHeight.decision_of_genus
#print axioms CuboidCurves.GaussBonnet.CuboidSections.AdmitsBallPullback.classified
#print axioms CuboidHeight.Comparison.genus_of_pullback
#print axioms CuboidHeight.Comparison.genus_of_charts
#print axioms CuboidCurves.Lauricella.Room.surfaceCharts
#print axioms CuboidCurves.Paper.geometricOpen_eq_nondegenerate
#print axioms CuboidHeight.Comparison.rational_open
#print axioms CuboidHeight.complex_genus
#print axioms CuboidHeight.lemmaTwo
#print axioms CuboidHeight.propositionNine
#print axioms CuboidHeight.theoremOne
#print axioms CuboidHeight.heightBound
#print axioms CuboidHeight.body_diagonal_lt
#print axioms CuboidHeight.enumeration
#print axioms CuboidHeight.decision
#print axioms CuboidHeight.ByBody.enumeration
#print axioms CuboidHeight.ByBody.decision
#print axioms CuboidHeight.ByBody.enumeration_J
#print axioms CuboidHeight.ByBody.decision_J
#print axioms CuboidHeight.Test.manuscript_checked
#print axioms CuboidHeight.Independent.strict
#print axioms CuboidHeight.Test.raw_checked
#print axioms CuboidHeight.Test.Paper.checked
#print axioms CuboidHeight.Test.decision_checked
#print axioms CuboidHeight.Test.chain_checked
#print axioms CuboidHeight.Candidate.Solution.primitive_scale
#print axioms CuboidHeight.Candidate.Solution.unbounded
#print axioms CuboidHeight.Candidate.Similar.perm
#print axioms CuboidHeight.Chart.Equations.primitive
#print axioms CuboidHeight.Represents.height
#print axioms CuboidHeight.strict_rational_iff
#print axioms CuboidHeight.Chart.Strict.cut_iff
#print axioms CuboidHeight.rational_curve_of_cover
#print axioms CuboidHeight.propositionNine_rational
#print axioms CuboidHeight.projective_bound
#print axioms CuboidHeight.all_lengths_lt
#print axioms CuboidHeight.finite_primitive
#print axioms CuboidHeight.finite_similarity
#print axioms CuboidHeight.ByBody.similarity_enumeration
#print axioms CuboidHeight.ByBody.decision_rational
#print axioms CuboidHeight.Test.rational_checked
#print axioms CuboidHeight.Test.similarity_checked
#print axioms CuboidHeight.Test.arithmetic_iff
#print axioms CuboidHeight.Test.arithmetic_count

open Lean in
run_cmd do
  for name in [
      ``VojtaConjecture.statement,
      ``EffectiveMordell.statement,
      ``MordellPlaneCurves.statement,
      ``Theorems.vojta_explicit,
      ``Theorems.mordell_effective,
      ``Theorems.riemannRoch_genus,
      ``CuboidHeight.Inputs.verified_plane,
      ``CuboidHeight.Inputs.verified_plane_max,
      ``CuboidHeight.Inputs.verified_surface,
      ``CuboidHeight.theoremOne_of_genus,
      ``CuboidHeight.heightBound_of_genus,
      ``CuboidHeight.enumeration_of_genus,
      ``CuboidHeight.decision_of_genus,
      ``CuboidCurves.GaussBonnet.CuboidSections.AdmitsBallPullback.classified,
      ``CuboidHeight.Comparison.genus_of_pullback,
      ``CuboidHeight.Comparison.genus_of_charts,
      ``CuboidCurves.Lauricella.Room.surfaceCharts,
      ``CuboidCurves.Paper.geometricOpen_eq_nondegenerate,
      ``CuboidHeight.Comparison.rational_open,
      ``CuboidHeight.complex_genus,
      ``CuboidHeight.lemmaTwo,
      ``CuboidHeight.propositionNine,
      ``CuboidHeight.theoremOne,
      ``CuboidHeight.heightBound,
      ``CuboidHeight.body_diagonal_lt,
      ``CuboidHeight.enumeration,
      ``CuboidHeight.decision,
      ``CuboidHeight.ByBody.enumeration,
      ``CuboidHeight.ByBody.decision,
      ``CuboidHeight.ByBody.enumeration_J,
      ``CuboidHeight.ByBody.decision_J,
      ``CuboidHeight.Test.manuscript_checked,
      ``CuboidHeight.Independent.strict,
      ``CuboidHeight.Test.raw_checked,
      ``CuboidHeight.Test.Paper.checked,
      ``CuboidHeight.Test.decision_checked,
      ``CuboidHeight.Test.chain_checked,
      ``CuboidHeight.Candidate.Solution.primitive_scale,
      ``CuboidHeight.Candidate.Solution.unbounded,
      ``CuboidHeight.Candidate.Similar.perm,
      ``CuboidHeight.Chart.Equations.primitive,
      ``CuboidHeight.Represents.height,
      ``CuboidHeight.strict_rational_iff,
      ``CuboidHeight.Chart.Strict.cut_iff,
      ``CuboidHeight.rational_curve_of_cover,
      ``CuboidHeight.propositionNine_rational,
      ``CuboidHeight.projective_bound,
      ``CuboidHeight.all_lengths_lt,
      ``CuboidHeight.finite_primitive,
      ``CuboidHeight.finite_similarity,
      ``CuboidHeight.ByBody.similarity_enumeration,
      ``CuboidHeight.ByBody.decision_rational,
      ``CuboidHeight.Test.rational_checked,
      ``CuboidHeight.Test.similarity_checked,
      ``CuboidHeight.Test.arithmetic_iff,
      ``CuboidHeight.Test.arithmetic_count] do
    for ax in ← collectAxioms name do
      logInfo m!"AUDIT {name.toString} {ax.toString}"

end CuboidHeight.Test
