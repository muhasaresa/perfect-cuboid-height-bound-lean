import CuboidHeight
import Statements.EffectiveMordell
import Statements.MordellPlaneCurves

/-! The exact rational specialization of M. The upstream solution is supplied
separately. All declarations in this file take their mathematical inputs explicitly. -/

namespace CuboidHeight.Inputs

open Height MvPolynomial
open EffectiveMordell.Arithmetic

abbrev Qbar := AlgebraicClosure ℚ

def HasModel (f : MvPolynomial (Fin 2) ℚ) : Prop :=
  EffectiveMordell.HasModel (MvPolynomial.map (algebraMap ℚ Qbar) f)

def PlaneEstimate : Prop :=
  ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℚ), f.totalDegree ≤ δ → HasModel f →
    (∀ m, logHeight₁ (f.coeff m) ≤ (H : ℝ)) →
    ∀ t v : ℚ, MvPolynomial.eval ![t,v] f = 0 →
      max (logHeight₁ t) (logHeight₁ v) ≤ (planeBound δ H : ℝ)

theorem absoluteLogHeight_rat (x : ℚ) :
    EffectiveMordell.AbcStatement.absoluteLogHeight x = logHeight₁ x := by
  simp only [EffectiveMordell.AbcStatement.absoluteLogHeight, Module.finrank_self,
    Nat.cast_one, div_one]

theorem planeBudget_cast (δ H : ℕ) :
    (15 * δ * 1 : ℝ) ^ (2 * 10 ^ 9 * 1 : ℕ) *
      (1 + (H : ℝ) + Real.log |(NumberField.discr ℚ : ℝ)|) +
      (15 * δ * 1 : ℝ) ^ (4 * 10 ^ 16 * 1 : ℕ) = (planeBound δ H : ℝ) := by
  simp only [planeBound, Rat.numberField_discr, Int.cast_one, abs_one, Real.log_one, add_zero,
    mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem plane_of_effective (M : EffectiveMordell.Statement) : PlaneEstimate := by
  intro δ H f hδ model coeff t v zero
  have geom : PlaneModel.HasLargeHeight (MvPolynomial.map (algebraMap ℚ Qbar) f) :=
    (M.2 _).mpr model
  have bound := M.1 1 δ ℚ (algebraMap ℚ Qbar) f H (Module.finrank_self ℚ) hδ geom
    (fun m => (absoluteLogHeight_rat _).trans_le (coeff m)) ![t,v] zero
  rw [← planeBudget_cast]
  exact max_le ((absoluteLogHeight_rat t).symm.trans_le (bound 0))
    ((absoluteLogHeight_rat v).symm.trans_le (bound 1))

/-- The alternate, maximum-form estimate uses the same Riemann–Roch condition.
It still needs the comparison from the smooth model. -/
theorem plane_of_maximum (M : MordellPlaneCurves.Statement)
    (genus : SmoothCurve.PlaneGenus) : PlaneEstimate := by
  intro δ H f hδ model coeff t v zero
  have geom := (genus (MvPolynomial.map (algebraMap ℚ Qbar) f)).mpr model
  have bound := M δ ℚ (algebraMap ℚ Qbar) f H hδ geom
    (fun m => (absoluteLogHeight_rat _).trans_le (coeff m)) t v zero
  rw [Module.finrank_self, Nat.cast_one, planeBudget_cast] at bound
  rw [← absoluteLogHeight_rat, ← absoluteLogHeight_rat v]
  exact bound

end CuboidHeight.Inputs
