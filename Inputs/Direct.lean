import Inputs.JacobianBudget
import CuboidHeight.Cover
import CuboidHeight.Decision
import New.Vojta.Inequality.LogJacobianBound
import New.WittVanishing.Range

/-! Proposition 5 directly from the log-Jacobian theorem used to prove V.
Here the interpolation instance and all mathematical inputs are imported. -/

noncomputable section
namespace CuboidHeight.Jacobian

open NumberField Real

theorem vectors : VectorInput := by
  intro s hs free
  have hJ : 0 ≤ absLogHeight s + log 2 :=
    add_nonneg (absLogHeight_nonneg s) (log_nonneg (by norm_num))
  obtain ⟨v,ht,hd,hj⟩ :=
    Vojta.exists_logJacobiansLE_of_not_hasSmallRelation ℚ ℚ
      (a := 3) (B := 64) (E := L) (c := params) (x := values s)
      hs.small (by simp) (by decide) index_count enough free hJ (normalized_le hs)
  refine ⟨v, ht, hd, ?_⟩
  simpa only [sub_self, zero_add, degreeDiscrError_rat, mul_one, Nat.cast_ofNat] using hj

/-- The exact numerical alternative (12)–(13) with no auxiliary hypothesis. -/
theorem surface : SurfaceAlternative := surface_of_vectors vectors

theorem main_of_curve (curves : CurveEstimate) : TheoremOne :=
  theoremOne_of_estimates surface curves

theorem main_of_cover (curves : Cover.Estimate) : TheoremOne :=
  main_of_curve (Cover.curve_of_cover curves)

theorem decision_of_cover (curves : Cover.Estimate) :
    hasSolution U = true ↔ ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c :=
  decision_of_estimates surface (Cover.curve_of_cover curves)

end CuboidHeight.Jacobian
