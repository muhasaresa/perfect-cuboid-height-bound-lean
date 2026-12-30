import Inputs.Motion
import Lib.Height.Absolute
import New.Vojta.Inequality.Determinant

/-! The product formula eliminates the place-dependent contributions
of the seven coordinates and the common scalar in the determinant. -/

noncomputable section
namespace CuboidHeight.Jacobian

open NumberField Real

variable {s : Slot → ℚ}

theorem Moving.average_le {v : Fin 2 → Index → ℚ} {bound : ℝ}
    (hv : Moving s v) (hs : OnChart s)
    (hj : Vojta.LogJacobiansLE ℚ (values s) bound v) :
    absLogHeight s ≤ bound := by
  obtain ⟨γ,fin,hγ,h⟩ := hj
  have loc (w : Place ℚ) :
      log (⨆ i, w.abs (s i)) + log (w.abs (prefactor s)) ≤ γ w + ∑ i, log (w.abs (s i)) :=
    hv.local_le hs w.abs fun I _ pos le => (h I w).le_of_abs_log_le pos le
  have a := placeAverage_mono loc
  rw [placeAverage_add, ← absLogHeight_eq_placeAverage, placeAverage_log_abs, add_zero,
    placeAverage_add, placeAverage_sum] at a
  simp only [placeAverage_log_abs, Finset.sum_const_zero, add_zero] at a
  exact a.trans hγ

theorem OnChart.average_le (hs : OnChart s) {bound : ℝ} {v : Fin 2 → Index → ℚ}
    (tangent : ∀ b, v b ∈ _root_.Size.relationTangentSpace 64 (values s))
    (dual : ∀ b i, v b (params i) = if b = i then 1 else 0)
    (hj : Vojta.LogJacobiansLE ℚ (values s) bound v) :
    absLogHeight s ≤ bound :=
  (hs.moving tangent dual).average_le hs hj

end CuboidHeight.Jacobian
