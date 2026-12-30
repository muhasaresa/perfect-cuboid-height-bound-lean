import CuboidHeight.Tower
import Mathlib.Tactic.Linarith

/-! Numerical part of (5)–(6) and Proposition 5. -/

namespace CuboidHeight

def surfaceL (g : ℕ) := T 5 (10 ^ 16 * (g + 1) ^ 5)
def surfaceB (g : ℕ) := T 3 (4 ^ (2 ^ (2 * 10 ^ 15 * (g + 2) ^ 5)))
def surfaceE (g : ℕ) := max (surfaceL g) (surfaceB g)
def modulusN (l : ℕ) := 2 * l.factorial

theorem T_three_four (u : ℕ) : T 3 (4 ^ (2 ^ u)) = T 5 (u + 1) := by
  have h : (4 : ℕ) ^ (2 ^ u) = 2 ^ (2 ^ (u + 1)) := by
    rw [Nat.pow_succ 2 u, Nat.mul_comm, Nat.pow_mul 2 2]
  rw [h]
  rfl

theorem surfaceL_nine : surfaceL 9 = L := by
  unfold surfaceL
  rw [L_eq]
  exact congrArg (T 5) (by decide)

theorem surfaceB_lt : surfaceB 9 < L := by
  unfold surfaceB
  rw [T_three_four, L_eq]
  exact T_strictMono 5 (by decide)

theorem surfaceE_nine : surfaceE 9 = L := by
  unfold surfaceE
  rw [surfaceL_nine]
  exact max_eq_left surfaceB_lt.le

theorem L_ge : 64 ≤ L := by
  rw [L_eq]
  exact le_trans (by decide : 64 ≤ 10 ^ 21) (le_T _ _)

theorem log_factorial_le (l : ℕ) : Real.log l.factorial ≤ (l : ℝ) ^ 2 := by
  have h : (l.factorial : ℝ) ≤ (l : ℝ) ^ l := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.factorial_le_pow l)
  have hp : 0 < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine (Real.log_le_log hp h).trans ?_
  rw [Real.log_pow, sq]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg l)) (Nat.cast_nonneg l)

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

theorem log_modulus_le (l : ℕ) : Real.log (modulusN l) ≤ 1 + (l : ℝ) ^ 2 := by
  have hp : 0 < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [modulusN, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hp.ne']
  exact add_le_add log_two_le_one (log_factorial_le l)

/-- All local and geometric work for the outside case is captured in (6). -/
theorem outside_estimate {l b : ℕ} (hl : 2 ≤ l) (hb : b ≤ l) {h : ℝ}
    (hv : h ≤ (1 / 2 : ℝ) * h + b + 17 / 2 * Real.log (modulusN l) + 2 * Real.log 2) :
    h ≤ ((32 * l ^ 2 : ℕ) : ℝ) := by
  have h2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hb' : (b : ℝ) ≤ l := Nat.cast_le.mpr hb
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  nlinarith [log_modulus_le l, log_two_le_one, sq_nonneg ((l : ℝ) - 2)]

theorem outside_nine {c : ℕ}
    (hv : Real.log c ≤ (1 / 2 : ℝ) * Real.log c + surfaceB 9 +
      17 / 2 * Real.log (modulusN L) + 2 * Real.log 2) :
    Real.log c ≤ ((32 * L ^ 2 : ℕ) : ℝ) :=
  outside_estimate ((by decide : 2 ≤ 64).trans L_ge) surfaceB_lt.le hv

end CuboidHeight
