import Inputs.Main
import CuboidHeight.Rational
import CuboidHeight.RationalCut

/-! The rational and finiteness consequences of Sarsam's bound.
The theorem in Inputs.Main needs no assumption from this module. -/

namespace CuboidHeight

/-- Proposition 9 for every strict rational representative, including
all signs, with the original coordinate and degree bounds. -/
theorem propositionNine_rational : RationalCurveEstimate :=
  rational_curve_of_cover (Elimination.cover_of_regular
    (Elimination.regular_of_critical lemmaTwo critical_estimate))

theorem projective_bound (s : Fin 7 → ℚ) (he : Chart.Equations s) (hs : Chart.Strict s) :
    Height.logHeight s ≤ (J : ℝ) := by
  obtain ⟨x,hx,_⟩ := he.primitive hs
  rw [hx.height]
  exact (theoremOne _ _ _ _ _ _ _ hx.solution hx.primitive).1

theorem all_lengths_lt (a b d p q r c : ℕ) (h : IsCuboid a b d p q r c)
    (hg : Primitive a b d) :
    a < U ∧ b < U ∧ d < U ∧ p < U ∧ q < U ∧ r < U ∧ c < U := by
  have hc := heightBound _ _ _ _ _ _ _ h hg
  obtain ⟨ha,hb,hd,hp,hq,hr⟩ := h.belowBody
  exact ⟨ha.trans hc,hb.trans hc,hd.trans hc,hp.trans hc,hq.trans hc,hr.trans hc,hc⟩

theorem finite_primitive : {x : Candidate | x.IsPrimitive}.Finite :=
  finite_primitive_of_bound heightBound

theorem finite_similarity : solutionClasses.Finite :=
  finite_similarity_of_bound heightBound

theorem ByBody.similarity_enumeration (x : Candidate) (hx : x.Solution) :
    ∃! z : Candidate, z ∈ ByBody.enumerate U ∧ x.Similar z :=
  similarity_of_bound heightBound x hx

theorem ByBody.decision_rational :
    ByBody.decideAt U = true ↔ ∃ s : Fin 7 → ℚ, Chart.Equations s ∧ Chart.Strict s :=
  ByBody.decision.trans strict_rational_iff.symm

end CuboidHeight
