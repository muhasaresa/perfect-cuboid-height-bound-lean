import CuboidHeight.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CuboidHeight

/-- All four inequalities of Theorem 1. This defines the statement, not a proof. -/
def TheoremOne : Prop :=
  ∀ a b d p q r c : ℕ, IsCuboid a b d p q r c → Primitive a b d →
    Real.log (c : ℝ) ≤ (J : ℝ) ∧
    c ≤ 3 ^ J ∧ 3 ^ J ≤ 3 ^ (L ^ (10 ^ 18)) ∧ 3 ^ (L ^ (10 ^ 18)) < U

theorem TheoremOne.heightBound (h : TheoremOne) : HeightBound := by
  intro a b d p q r c hc hg
  obtain ⟨_, low, mid, high⟩ := h a b d p q r c hc hg
  exact lt_of_le_of_lt (low.trans mid) high

end CuboidHeight
