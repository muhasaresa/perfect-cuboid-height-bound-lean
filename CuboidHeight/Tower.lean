import CuboidHeight.Target
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The two comparisons in Sarsam §7. Only the exponents of the estimates
are evaluated. The variables l, n and k stay arbitrary until specialization. -/

namespace CuboidHeight

private theorem add_cost {l x y i j : ℕ} (hl : 2 ≤ l)
    (hx : x ≤ l ^ i) (hy : y ≤ l ^ j) : x + y ≤ l ^ (max i j + 1) := by
  have lp : 0 < l := Nat.lt_of_lt_of_le (by decide) hl
  calc
    x + y ≤ l ^ max i j + l ^ max i j := Nat.add_le_add
      (hx.trans (Nat.pow_le_pow_right lp (le_max_left _ _)))
      (hy.trans (Nat.pow_le_pow_right lp (le_max_right _ _)))
    _ = l ^ max i j * 2 := (Nat.mul_two _).symm
    _ ≤ l ^ max i j * l := Nat.mul_le_mul_left _ hl
    _ = _ := (Nat.pow_succ _ _).symm

private theorem mul_cost {l x y i j : ℕ} (hx : x ≤ l ^ i) (hy : y ≤ l ^ j) :
    x * y ≤ l ^ (i + j) :=
  (Nat.mul_le_mul hx hy).trans_eq (Nat.pow_add _ _ _).symm

private theorem pow_cost {l x i : ℕ} (hx : x ≤ l ^ i) (j : ℕ) :
    x ^ j ≤ l ^ (i * j) :=
  (Nat.pow_le_pow_left hx j).trans_eq (Nat.pow_mul _ _ _).symm

private theorem weaken_cost {l x i j : ℕ} (hl : 0 < l)
    (hx : x ≤ l ^ i) (hij : i ≤ j) : x ≤ l ^ j :=
  hx.trans (Nat.pow_le_pow_right hl hij)

theorem R_le {l : ℕ} (hl : 64 ≤ l) : R l ≤ l ^ 7 := by
  calc
    R l ≤ (l + 10) ^ 6 := Nat.choose_le_pow _ _
    _ ≤ (l * 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    _ = l ^ 6 * 64 := by rw [mul_pow]; rfl
    _ ≤ l ^ 6 * l := Nat.mul_le_mul_left _ hl
    _ = l ^ 7 := (Nat.pow_succ _ _).symm

theorem L₁_le {l : ℕ} (hl : 64 ≤ l) : L₁ l ≤ l ^ 15 := by
  have hp : 0 < l := by omega
  have h2 : 2 ≤ l := by omega
  have small : ∀ n : ℕ, n ≤ 64 → n ≤ l ^ 1 := fun n h => by rw [pow_one]; omega
  have unit : l ≤ l ^ 1 := by rw [pow_one]
  have hd : D l ≤ l ^ 2 := mul_cost (small 16 (by decide)) unit
  have rest : 2 * l + D l ^ 2 + 20 ≤ l ^ 7 :=
    weaken_cost hp (add_cost h2 (add_cost h2 (mul_cost (small 2 (by decide)) unit)
      (pow_cost hd 2)) (small 20 (by decide))) (by decide)
  unfold L₁
  rw [Nat.add_assoc (R l), Nat.add_assoc (R l)]
  exact mul_cost (R_le hl) (add_cost h2 (R_le hl) rest)

theorem W_le {l : ℕ} (hl : 64 ≤ l) : W l ≤ l ^ 32 := by
  have h2 : 2 ≤ l := by omega
  have small : ∀ n : ℕ, n ≤ 64 → n ≤ l ^ 1 := fun n h => by rw [pow_one]; omega
  have hm := mul_cost (mul_cost (add_cost h2 (L₁_le hl) (small 3 (by decide))) (R_le hl))
    (add_cost h2 (R_le hl) (small 2 (by decide)))
  unfold W
  rw [Nat.add_right_comm]
  exact add_cost h2 (add_cost h2 (L₁_le hl) (small 4 (by decide))) hm

theorem heightBudget_le {l : ℕ} (hl : 64 ≤ l) :
    heightBudget l ≤ l ^ (10 ^ 18) := by
  have hp : 0 < l := by omega
  have h2 : 2 ≤ l := by omega
  have small : ∀ n : ℕ, n ≤ 64 → n ≤ l ^ 1 := fun n h => by rw [pow_one]; omega
  have hR := R_le hl
  have hW := W_le hl
  have h15 : 15 * R l ≤ l ^ 8 := mul_cost (small 15 (by decide)) hR
  have hB := add_cost h2
    (mul_cost (pow_cost h15 (2 * 10 ^ 9)) (add_cost h2 (small 1 (by decide)) hW))
    (pow_cost h15 (4 * 10 ^ 16))
  have hres := mul_cost (mul_cost (small 12 (by decide)) hR)
    (add_cost h2 (add_cost h2 hW (mul_cost (small 6 (by decide)) hR)) (small 10 (by decide)))
  unfold heightBudget planeBound
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  · exact weaken_cost hp (mul_cost (small 32 (by decide)) (le_refl (l ^ 2))) (by decide)
  · exact weaken_cost hp (mul_cost (small 6 (by decide)) hW) (by decide)
  · exact weaken_cost hp (mul_cost (small 6 (by decide)) hB) (by decide)
  · exact weaken_cost hp hres (by decide)

/-- Once an additive gap opens, further iterates preserve it. -/
theorem T_gap (j n : ℕ) : n + T (j + 1) n ≤ T (j + 1) (n + 1) := by
  induction j with
  | zero =>
    rw [T_succ, T_succ, T_zero, T_zero, pow_succ, Nat.mul_two]
    exact Nat.add_le_add_right Nat.lt_two_pow_self.le _
  | succ j ih =>
    rw [T_succ (j + 1), T_succ (j + 1)]
    have h : StrictMono (fun m : ℕ => 2 ^ m) :=
      fun _ _ h => Nat.pow_lt_pow_right (by decide) h
    exact (h.add_le_nat n _).trans (h.monotone ih)

theorem tower_comparison {n k : ℕ} (hk : k + 1 ≤ n) :
    3 ^ (T 5 n ^ k) < T 6 (n + 1) := by
  have h4 : T 4 n * (k + 1) ≤ T 4 (n + 1) := by
    rw [T_succ 3, T_succ 3]
    calc
      _ ≤ 2 ^ T 3 n * 2 ^ n := Nat.mul_le_mul_left _ (hk.trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (n + T 3 n) := by rw [Nat.pow_add, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (T_gap 2 n)
  have h5 : 2 * T 5 n ^ k ≤ T 5 (n + 1) := by
    have hl : 2 ≤ T 5 n := by
      rw [T_succ 4]
      exact Nat.le_self_pow (Nat.ne_of_gt (lt_of_lt_of_le (by omega : 0 < n) (le_T 4 n))) 2
    calc
      _ ≤ T 5 n * T 5 n ^ k := Nat.mul_le_mul_right _ hl
      _ = T 5 n ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ _ := by
        rw [T_succ 4, T_succ 4, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) h4
  have hpos : 0 < T 5 n := lt_of_lt_of_le (by omega : 0 < n) (le_T _ _)
  calc
    _ < (2 ^ 2) ^ (T 5 n ^ k) :=
      Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt (Nat.pow_pos hpos))
    _ = 2 ^ (2 * T 5 n ^ k) := (Nat.pow_mul _ _ _).symm
    _ ≤ T 6 (n + 1) := Nat.pow_le_pow_right (by decide) h5

theorem J_le : J ≤ L ^ (10 ^ 18) :=
  heightBudget_le ((show 64 ≤ 10 ^ 21 by decide).trans (le_T 5 _))

theorem L_eq : L = T 5 (10 ^ 21) := rfl
theorem U_eq : U = T 6 (10 ^ 21 + 1) := rfl

theorem tower_lt : 3 ^ (L ^ (10 ^ 18)) < U := by
  rw [L_eq, U_eq]
  exact tower_comparison (n := 10 ^ 21) (k := 10 ^ 18) (by decide)

theorem of_log_le {c j : ℕ} (hc : 0 < c) (h : Real.log c ≤ (j : ℝ)) : c ≤ 3 ^ j := by
  have hp : 0 < (c : ℝ) := Nat.cast_pos.mpr hc
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc
    (c : ℝ) = Real.exp (Real.log c) := (Real.exp_log hp).symm
    _ ≤ Real.exp j := Real.exp_le_exp.mpr h
    _ = Real.exp 1 ^ j := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 3 ^ j := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

private theorem three_mono {x y : ℕ} (h : x ≤ y) : 3 ^ x ≤ 3 ^ y :=
  Nat.pow_le_pow_right (by decide) h

/-- The remaining obligation for (2) is the logarithmic height estimate. -/
theorem theoremOne_of_log
    (estimate : ∀ a b d p q r c : ℕ, IsCuboid a b d p q r c → Primitive a b d →
      Real.log c ≤ (J : ℝ)) : TheoremOne := by
  intro a b d p q r c h hg
  have low := estimate a b d p q r c h hg
  exact ⟨low, of_log_le h.hc low, three_mono J_le, tower_lt⟩

end CuboidHeight
