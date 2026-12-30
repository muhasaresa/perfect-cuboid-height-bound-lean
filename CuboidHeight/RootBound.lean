import CuboidHeight.ProjectionBudget
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.Rat
import Mathlib.Algebra.Polynomial.Reverse

/-! The univariate estimate used for vertical images and for zeros
of the Sylvester determinant, allowing a zero constant coefficient. -/

namespace CuboidHeight.Elimination

open Polynomial Height

theorem root_den_le {p : Polynomial ℤ} (hp : p ≠ 0) {t : ℚ} (hz : aeval t p = 0) :
    t.den ≤ p.leadingCoeff.natAbs := by
  have hd := den_dvd_of_is_root hz
  rw [← t.isFractionRingDen]
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp))
    (Int.natAbs_dvd_natAbs.mpr hd)

theorem root_num_le {p : Polynomial ℤ} (hp : p ≠ 0) {t : ℚ} (hz : aeval t p = 0) :
    t.num.natAbs ≤ p.trailingCoeff.natAbs := by
  by_cases ht : t = 0
  · simp [ht]
  let _ : Invertible t := invertibleOfNonzero ht
  have h := (eval₂_reflect_eq_zero_iff (algebraMap ℤ ℚ) t p.natDegree p le_rfl).mpr hz
  rw [invOf_eq_inv] at h
  have hr : aeval t⁻¹ p.reverse = 0 := h
  have le := root_den_le (mt reverse_eq_zero.mp hp) hr
  rwa [Rat.den_inv_of_ne_zero ht, reverse_leadingCoeff] at le

theorem log_two_power {n w : ℕ} (hn : 0 < n) (hw : n ≤ 2 ^ w) :
    Real.log n ≤ (w : ℝ) := by
  calc
    _ ≤ Real.log ((2 : ℝ) ^ w) :=
      Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hw)
    _ = (w : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem root_height {p : Polynomial ℤ} {w : ℕ} (hp : p ≠ 0)
    (hw : ∀ j, (p.coeff j).natAbs ≤ 2 ^ w) {t : ℚ} (hz : aeval t p = 0) :
    logHeight₁ t ≤ (w : ℝ) := by
  rw [Rat.logHeight₁_eq_log_max]
  exact log_two_power (lt_of_lt_of_le t.den_pos (le_max_right _ _))
    (max_le ((root_num_le hp hz).trans (hw _)) ((root_den_le hp hz).trans (hw _)))

end CuboidHeight.Elimination
