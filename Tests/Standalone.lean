import Inputs.Main

/-! Client check of Sarsam's strict bound. No test-module imports. -/

namespace CuboidHeight.Independent

def tower (j n : ℕ) : ℕ := ((fun x : ℕ => 2 ^ x)^[j]) n

theorem tower_eq (j n : ℕ) : tower j n = T j n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tower, Function.iterate_succ_apply', T_succ]
    exact congrArg (fun x : ℕ => 2 ^ x) ih

theorem strict (a b d p q r c : ℕ) :
    0 < a → 0 < b → 0 < d → 0 < p → 0 < q → 0 < r → 0 < c →
    p ^ 2 = b ^ 2 + d ^ 2 → q ^ 2 = a ^ 2 + d ^ 2 →
    r ^ 2 = a ^ 2 + b ^ 2 → c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 →
    Nat.gcd (Nat.gcd a b) d = 1 → c < tower 6 (10 ^ 21 + 1) := by
  rw [tower_eq]
  exact body_diagonal_lt a b d p q r c

#print axioms tower_eq
#print axioms strict

end CuboidHeight.Independent
