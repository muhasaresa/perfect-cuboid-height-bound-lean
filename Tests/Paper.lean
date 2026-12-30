import Tests.Formula
import Tests.Raw

/-! The full Theorem 1 specification in raw arithmetic, including
the logarithmic bound, with the independent parameters of Tests.Formula.
The tower is never expanded. -/

namespace CuboidHeight.Test.Paper

def statement : Prop :=
  let ℓ := reference 5 (10 ^ 21)
  let j := budget ℓ
  ∀ a b d p q r c : ℕ,
    0 < a → 0 < b → 0 < d → 0 < p → 0 < q → 0 < r → 0 < c →
    p ^ 2 = b ^ 2 + d ^ 2 → q ^ 2 = a ^ 2 + d ^ 2 →
    r ^ 2 = a ^ 2 + b ^ 2 → c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 →
    Nat.gcd (Nat.gcd a b) d = 1 →
    Real.log (c : ℝ) ≤ (j : ℝ) ∧ c ≤ 3 ^ j ∧
    3 ^ j ≤ 3 ^ (ℓ ^ (10 ^ 18)) ∧ 3 ^ (ℓ ^ (10 ^ 18)) < reference 6 (10 ^ 21 + 1)

theorem statement_iff : statement ↔ TheoremOne := by
  have l : reference 5 (10 ^ 21) = L := (reference_eq _ _).trans L_eq.symm
  have u : reference 6 (10 ^ 21 + 1) = U := (reference_eq _ _).trans U_eq.symm
  have j : budget L = J := budget_eq L
  unfold statement
  rw [l, u]
  dsimp only
  rw [j]
  constructor
  · intro f a b d p q r c h hg
    exact f a b d p q r c h.ha h.hb h.hd h.hp h.hq h.hr h.hc
      h.faceP h.faceQ h.faceR h.body hg
  · intro f a b d p q r c ha hb hd hp hq hr hc hP hQ hR hC hg
    exact f a b d p q r c ⟨ha, hb, hd, hp, hq, hr, hc, hP, hQ, hR, hC⟩ hg

#print axioms statement_iff

end CuboidHeight.Test.Paper
