import CuboidHeight.Heights
import CuboidHeight.SurfaceEstimate
import Mathlib.RingTheory.MvPolynomial.Basic

/-! The remaining surface and curve obligations, with the quantifiers needed
to deduce Theorem 1. No existence or regularity hypothesis is imposed on a
lift of the rational point to the normalization of an exceptional curve. -/

namespace CuboidHeight

open Height MvPolynomial

def normOne {σ : Type} (f : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ f.support, (f.coeff m).natAbs

def bounded {σ : Type} (e : ℕ) (f : MvPolynomial σ ℤ) : Prop :=
  f.totalDegree ≤ e ∧ normOne f ≤ 2 ^ e

def xy (a d r : ℕ) : Fin 2 → ℚ := ![(a : ℚ) / r, 2 * (d : ℚ) / r]

def Cut (l a d r : ℕ) (H : MvPolynomial (Fin 2) ℤ) : Prop :=
  H ≠ 0 ∧ bounded l H ∧ aeval (xy a d r) H = 0

/-- Proposition 5. -/
def SurfaceAlternative : Prop :=
  ∀ a b d p q r c : ℕ, IsCuboid a b d p q r c → Primitive a b d →
    Real.log c ≤ ((32 * L ^ 2 : ℕ) : ℝ) ∨ ∃ H, Cut L a d r H

/-- What remains of the surface estimate before numerical simplification. -/
def OutsideInequality : Prop :=
  ∀ a b d p q r c : ℕ, IsCuboid a b d p q r c → Primitive a b d →
    (¬ ∃ H, Cut L a d r H) →
    Real.log c ≤ (1 / 2 : ℝ) * Real.log c + surfaceB 9 +
      17 / 2 * Real.log (modulusN L) + 2 * Real.log 2

theorem surface_of_outside (outside : OutsideInequality) : SurfaceAlternative := by
  intro a b d p q r c h hg
  by_cases hx : ∃ H, Cut L a d r H
  · exact Or.inr hx
  · exact Or.inl (outside_nine (outside a b d p q r c h hg hx))

def ratioBudget (l : ℕ) :=
  max (W l) (max (planeBound (R l) (W l)) (2 * R l * (W l + 6 * R l + 10)))

/-- Proposition 9 restricted to the integral representatives needed for §7.
The polynomial and the coordinate are arbitrary. -/
def CurveEstimate : Prop :=
  ∀ a b d p q r c : ℕ, IsCuboid a b d p q r c →
    ∀ H, Cut L a d r H → ∀ i : Fin 6,
      logHeight₁ (ratios a b d p q r c i) ≤ (ratioBudget L : ℝ)

theorem budget_eq (l : ℕ) :
    heightBudget l = max (32 * l ^ 2) (6 * ratioBudget l) := by
  unfold heightBudget ratioBudget
  rw [mul_max_of_nonneg _ _ (Nat.zero_le 6), mul_max_of_nonneg _ _ (Nat.zero_le 6),
      ← Nat.mul_assoc 6 (2 * R l), ← Nat.mul_assoc 6 2]

private theorem sum_six (x : ℝ) : (∑ _i : Fin 6, x) = 6 * x := by
  simp

theorem height_of_ratios {a b d p q r c l : ℕ} (hg : Primitive a b d) (hc : 0 < c)
    (hb : ∀ i : Fin 6, logHeight₁ (ratios a b d p q r c i) ≤ (ratioBudget l : ℝ)) :
    Real.log c ≤ (heightBudget l : ℝ) := by
  apply (hg.six_ratios hc p q r).trans
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i).trans ?_
  rw [budget_eq, Nat.cast_max, Nat.cast_mul 6, Nat.cast_ofNat]
  exact (sum_six _).le.trans (le_max_right _ _)

theorem log_bound_of_estimates (surface : SurfaceAlternative) (curve : CurveEstimate)
    (a b d p q r c : ℕ) (h : IsCuboid a b d p q r c) (hg : Primitive a b d) :
    Real.log c ≤ (J : ℝ) := by
  rcases surface a b d p q r c h hg with low | ⟨H, hH⟩
  · exact low.trans (Nat.cast_le.mpr (le_max_left _ _))
  · exact height_of_ratios hg h.hc (curve a b d p q r c h H hH)

/-- Conditional composition. Neither argument is discharged here. -/
theorem theoremOne_of_estimates (surface : SurfaceAlternative) (curve : CurveEstimate) :
    TheoremOne :=
  theoremOne_of_log (log_bound_of_estimates surface curve)

end CuboidHeight
