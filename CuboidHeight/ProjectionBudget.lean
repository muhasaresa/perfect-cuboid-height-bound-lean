import CuboidHeight.ChartHeight

/-! Bookkeeping for the two affine projections in §6. Lower degree in
the elimination leaves room to transfer the two bounds to all six
ratios with precisely the allowance of Proposition 9. -/

namespace CuboidHeight

def projectionDegree (l : ℕ) := 1024 * l ^ 2

def allowance (m w : ℕ) :=
  max w (max (planeBound m w) (2 * m * (w + 6 * m + 10)))

def chartBudget (l : ℕ) := allowance (projectionDegree l) (W l)

theorem projection_degree_le {l : ℕ} (hl : 1000 ≤ l) :
    8 * projectionDegree l ≤ R l := by
  have hp : 720 * (8 * 1024) ≤ l ^ 4 :=
    (by decide : 720 * (8 * 1024) ≤ 1000 ^ 4).trans (Nat.pow_le_pow_left hl _)
  have h : l ^ 6 ≤ 720 * R l := by
    have hd := Nat.pow_sub_le_descFactorial (l + 10) 6
    rw [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 6 = 720 by decide] at hd
    exact (Nat.pow_le_pow_left (by omega : l ≤ l + 10 + 1 - 6) 6).trans hd
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 720)
  calc
    720 * (8 * projectionDegree l) = 720 * (8 * 1024) * l ^ 2 := by
      simp only [projectionDegree, mul_assoc]
    _ ≤ l ^ 4 * l ^ 2 := Nat.mul_le_mul_right _ hp
    _ = l ^ 6 := by rw [← pow_add]
    _ ≤ _ := h

private theorem eight_pow {m n : ℕ} (h : 8 * m ≤ n) (e : ℕ) (he : 1 ≤ e) :
    8 * (15 * m) ^ e ≤ (15 * n) ^ e := by
  have k : 8 ≤ 8 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 8) he
  calc
    _ ≤ 8 ^ e * (15 * m) ^ e := Nat.mul_le_mul_right _ k
    _ = (8 * (15 * m)) ^ e := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

theorem eight_plane {m n : ℕ} (h : 8 * m ≤ n) (w : ℕ) :
    8 * planeBound m w ≤ planeBound n w := by
  rw [planeBound,planeBound,mul_add, ← mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (eight_pow h _ (by decide)))
    (eight_pow h _ (by decide))

theorem eight_allowance {m n : ℕ} (h : 8 * m ≤ n) (hn : 0 < n) (w : ℕ) :
    8 * allowance m w ≤ allowance n w := by
  have mul : 8 * (2 * m * (w + 6 * m + 10)) ≤ 2 * n * (w + 6 * n + 10) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hwn : 8 * w ≤ allowance n w := by
    have step : 8 ≤ (15 * n) ^ (2 * 10 ^ 9) :=
      (by omega : 8 ≤ 15 * n).trans (Nat.le_self_pow (by decide) _)
    have bound : 8 * w ≤ planeBound n w :=
      (Nat.mul_le_mul step (Nat.le_add_left w 1)).trans (Nat.le_add_right _ _)
    exact bound.trans ((le_max_left (planeBound n w) _).trans (le_max_right _ _))
  rw [allowance, mul_max_of_nonneg _ _ (Nat.zero_le _), mul_max_of_nonneg _ _ (Nat.zero_le _)]
  exact max_le hwn ((max_le_max (eight_plane h w) mul).trans (le_max_right _ _))

theorem chartBudget_pos (l : ℕ) : 1 ≤ chartBudget l :=
  (show 1 ≤ W l by unfold W; omega).trans (le_max_left _ _)

theorem eight_chartBudget {l : ℕ} (hl : 1000 ≤ l) :
    8 * chartBudget l ≤ ratioBudget l :=
  eight_allowance (projection_degree_le hl)
    (lt_of_lt_of_le (by unfold projectionDegree; have : 0 < l := (by omega); positivity)
      (projection_degree_le hl)) _

def ParameterEstimate : Prop :=
  ∀ a b d p q r c : ℕ, IsCuboid a b d p q r c →
    ∀ H, Cut L a d r H → ∀ i, Height.logHeight₁ (xy a d r i) ≤ (chartBudget L : ℝ)

theorem curve_of_parameters (params : ParameterEstimate) : CurveEstimate := by
  intro a b d p q r c h H cut i
  have hl : 1000 ≤ L := (by norm_num : 1000 ≤ 10 ^ 21).trans (le_T 5 _)
  apply (chart_ratio_le h (by exact_mod_cast chartBudget_pos L) (params _ _ _ _ _ _ _ h H cut) i).trans
  exact_mod_cast eight_chartBudget hl

end CuboidHeight
