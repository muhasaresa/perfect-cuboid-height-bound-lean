import CuboidHeight.Normalized

/-! Controlling the six ratios via the two parameters of the first
chart. These estimates hold without primitivity. -/

noncomputable section
namespace CuboidHeight

open Height Real

theorem hquot (x y : ℚ) : logHeight₁ (x/y) ≤ logHeight₁ x + logHeight₁ y := by
  rw [div_eq_mul_inv]
  simpa only [logHeight₁_inv] using logHeight₁_mul_le x y⁻¹

theorem hsquare_add {z x y : ℚ} (h : z ^ 2 = x ^ 2 + y ^ 2) :
    logHeight₁ z ≤ logHeight₁ x + logHeight₁ y + 1 := by
  have a := logHeight₁_add_le (x ^ 2) (y ^ 2)
  rw [← h, logHeight₁_pow, logHeight₁_pow, logHeight₁_pow, NumberField.totalWeight_eq_finrank,
    Module.finrank_self, Nat.cast_one, Nat.cast_ofNat] at a
  linarith [Real.log_two_lt_d9]

theorem hsquare_sub {z x y : ℚ} (h : z ^ 2 = x ^ 2 - y ^ 2) :
    logHeight₁ z ≤ logHeight₁ x + logHeight₁ y + 1 := by
  have a := logHeight₁_sub_le (x ^ 2) (y ^ 2)
  rw [← h, logHeight₁_pow, logHeight₁_pow, logHeight₁_pow, NumberField.totalWeight_eq_finrank,
    Module.finrank_self, Nat.cast_one, Nat.cast_ofNat] at a
  linarith [Real.log_two_lt_d9]

open Jacobian in
theorem Jacobian.OnChart.ratio_le {s : Slot → ℚ} (h : OnChart s) {B : ℝ}
    (hB : 1 ≤ B) (hp : ∀ i, logHeight₁ ((values s ∘ params) i) ≤ B)
    (i : Fin 6) : logHeight₁ (s i.castSucc / s 6) ≤ 8 * B := by
  rw [h.param_values] at hp
  have ha : logHeight₁ (s 0) ≤ B := hp 0
  have hd : logHeight₁ (s 2) ≤ B + 1 := by
    have e : (2 * s 2) / 2 = s 2 := by ring
    have k := hquot (2 * s 2) 2
    rw [e] at k
    have two : logHeight₁ (2 : ℚ) = log 2 := by simpa using Rat.logHeight₁_natCast 2
    have b : logHeight₁ (2 * s 2) ≤ B := hp 1
    linarith [Real.log_two_lt_d9]
  have hr : logHeight₁ (s 5) = 0 := by rw [h.normal, logHeight₁_one]
  have hb := hsquare_sub (show s 1 ^ 2 = s 5 ^ 2 - s 0 ^ 2 by rw [h.faceR]; ring)
  have hp' := hsquare_add h.faceP
  have hq := hsquare_add h.faceQ
  have hc := hsquare_add (show s 6 ^ 2 = s 5 ^ 2 + s 2 ^ 2 by rw [h.faceR,h.body])
  apply (hquot _ _).trans
  fin_cases i <;> simp only [Fin.castSucc_mk] <;> linarith!

theorem chart_ratio_le {a b d p q r c : ℕ} (h : IsCuboid a b d p q r c) {B : ℝ}
    (hB : 1 ≤ B) (hp : ∀ i, logHeight₁ (xy a d r i) ≤ B)
    (i : Fin 6) : logHeight₁ (ratios a b d p q r c i) ≤ 8 * B := by
  rw [← Jacobian.normalized_params h] at hp
  have k := (Jacobian.onChart_of_cuboid h).ratio_le hB hp i
  have hr : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.hr.ne'
  have he : Jacobian.normalized a b d p q r c i.castSucc /
      Jacobian.normalized a b d p q r c 6 = ratios a b d p q r c i := by
    rw [Jacobian.normalized]
    simp only [Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ (inv_ne_zero hr)]
    fin_cases i <;> simp [coords,ratios,lengths]
  rwa [he] at k

end CuboidHeight
