import CuboidHeight.Kronecker
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! An integral-divisor bound via the one-variable Mignotte inequality.
The declared W is left unchanged. This works for every integral divisor,
without any choice of signs for primitive representatives. -/

noncomputable section
namespace CuboidHeight.Elimination

open Polynomial

theorem cast_norm (z : ℤ) : ‖(Int.castRingHom ℂ) z‖ = (z.natAbs : ℝ) := by
  simp

theorem mahler_le (P : Polynomial ℤ) :
    (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (∑ j ∈ P.support, (P.coeff j).natAbs : ℕ) := by
  apply (mahlerMeasure_le_sum_norm_coeff _).trans_eq
  rw [sum_def, support_map_of_injective _ (Int.castRingHom ℂ).injective_int, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_map,cast_norm]

theorem univariate_factor_bound {P p : Polynomial ℤ} {m w : ℕ} (hn : P ≠ 0) (hd : p ∣ P)
    (hg : p.natDegree ≤ m) (hw : ∑ j ∈ P.support, (P.coeff j).natAbs ≤ 2^w) (i : ℕ) :
    (p.coeff i).natAbs ≤ 2 ^ (m+w) := by
  obtain ⟨q,hq⟩ := hd
  have n : q ≠ 0 := by intro e; rw [e,mul_zero] at hq; exact hn hq
  have e := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (p.map (Int.castRingHom ℂ)) _ (one_le_mahlerMeasure_of_ne_zero n)
  rw [← Polynomial.map_mul, ← hq, coeff_map, cast_norm] at e
  have bound : (↑(p.coeff i).natAbs : ℝ) ≤ ↑(2 ^ (m+w) : ℕ) := by
    apply e.trans
    rw [pow_add,Nat.cast_mul]
    refine mul_le_mul (Nat.cast_le.mpr ?_) ((mahler_le _).trans (Nat.cast_le.mpr hw))
      (mahlerMeasure_nonneg _) (by positivity)
    exact (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) (natDegree_map_le.trans hg))
  exact Nat.cast_le.mp bound

theorem factor_coeff {F f : Flat ℤ} {N w : ℕ} (hn : F ≠ 0) (hd : f ∣ F)
    (hs : Size F N (2 ^ w)) (m : Exps) :
    (f.coeff m).natAbs ≤ 2 ^ (N * (N+2) + w) := by
  by_cases hm : m ∈ f.support
  · have hf := (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd hn).trans hs.1
    rw [← encode_coeff hf hm]
    exact univariate_factor_bound (encode_ne hs.1 hn) (map_dvd (encode N) hd)
      (encode_degree hf) ((encode_norm hs.1).trans_le hs.2) _
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    exact Nat.zero_le _

theorem W_factor (l : ℕ) : R l * (R l+2) + L₁ l ≤ W l := by
  have h : R l * (R l+2) ≤ (L₁ l + 3) * R l * (R l+2) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  unfold W
  omega

theorem factor_bound {l : ℕ} {F f : Flat ℤ} (hn : F ≠ 0) (hd : f ∣ F)
    (hs : Size F (R l) (2 ^ L₁ l)) (m : Exps) :
    (f.coeff m).natAbs ≤ 2 ^ W l :=
  (factor_coeff hn hd hs m).trans (Nat.pow_le_pow_right (by decide) (W_factor _))

theorem int_height {a : ℤ} {w : ℕ} (h : a.natAbs ≤ 2 ^ w) :
    Height.logHeight₁ (a : ℚ) ≤ (w : ℝ) := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast]
  exact log_two_power (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))
    (max_le h (Nat.pow_pos (by decide)))

theorem height_of_coeff {f : Flat ℤ} {w : ℕ} (hf : ∀ m, (f.coeff m).natAbs ≤ 2 ^ w)
    (m : Exps) :
    Height.logHeight₁ ((MvPolynomial.map (algebraMap ℤ ℚ) f).coeff m) ≤ (w : ℝ) := by
  rw [MvPolynomial.coeff_map]
  exact int_height (hf m)

end CuboidHeight.Elimination
