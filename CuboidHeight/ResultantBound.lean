import CuboidHeight.Critical
import CuboidHeight.Eliminate

/-! The critical-point term in Proposition 9. We keep both sizes of
the Sylvester matrix symbolic and estimate its entries in ℤ[T]. -/

noncomputable section
namespace CuboidHeight.Elimination

open Polynomial

variable {m w : ℕ} {f : Flat ℤ}

theorem size_coeff (hd : f.totalDegree ≤ m)
    (hw : ∀ a, (f.coeff a).natAbs ≤ 2 ^ w) (j : ℕ) :
    Size (uni ((iter ℤ f).coeff j)) m (2 ^ (m + w)) := by
  have h := size_uni ((degree_iter_coeff f j).trans hd) (w := 2^w)
    (fun i => by rw [coeff_iter]; exact hw _)
  rw [pow_add]
  exact h.mono le_rfl (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)

theorem size_derivative (hd : f.totalDegree ≤ m)
    (hw : ∀ a, (f.coeff a).natAbs ≤ 2 ^ w) (j : ℕ) :
    Size (uni ((derivative (iter ℤ f)).coeff j)) m (2 ^ (m + w + m)) := by
  rw [coeff_derivative]
  by_cases h : j + 1 ≤ m
  · rw [← Nat.cast_succ,map_mul,map_natCast,pow_add]
    exact ((size_coeff hd hw _).mul (Size.nat _)).mono le_rfl
      (Nat.mul_le_mul_left _ (h.trans Nat.lt_two_pow_self.le))
  · have lt := lt_of_le_of_lt ((degree_iter f).trans hd) (lt_of_not_ge h)
    rw [coeff_eq_zero_of_natDegree_lt lt,zero_mul,map_zero]
    exact Size.zero _ _

theorem size_resultant {P Q : Bi ℤ}
    (hp : ∀ j, Size (uni (P.coeff j)) m w)
    (hq : ∀ j, Size (uni (Q.coeff j)) m w) (a b : ℕ) :
    Size (uni (P.resultant Q a b)) ((a+b)*m) ((a+b).factorial * w^(a+b)) := by
  rw [resultant,AlgEquiv.map_det]
  have h : ∀ i j, Size (uni.mapMatrix (sylvester P Q a b) i j) m w := by
    intro i j
    change Size (uni (sylvester P Q a b i j)) m w
    induction j using Fin.addCases with
    | left j =>
      rw [sylvester,Matrix.of_apply,Fin.addCases_left]
      split
      · apply hq
      · rw [map_zero]; exact Size.zero _ _
    | right j =>
      rw [sylvester,Matrix.of_apply,Fin.addCases_right]
      split
      · apply hp
      · rw [map_zero]; exact Size.zero _ _
  simpa only [Fintype.card_fin] using Size.det h

theorem critical_budget {n : ℕ} (hn : n ≤ 2 * m) :
    n.factorial * (2 ^ (m+w+m))^n ≤ 2 ^ (2 * m * (w + 6 * m + 10)) := by
  apply (Nat.mul_le_mul_right _ (factorial_le_two n)).trans
  rw [← pow_mul,← pow_add,mul_comm (m+w+m),← mul_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hn (by omega))

theorem discrEq_bound (hd : f.totalDegree ≤ m) (hw : ∀ a, (f.coeff a).natAbs ≤ 2 ^ w) :
    normOne (uni (discrEq (iter ℤ f))) ≤ 2 ^ (2 * m * (w + 6 * m + 10)) := by
  have h := size_resultant (P := iter ℤ f) (Q := derivative (iter ℤ f))
    (fun j => (size_coeff hd hw j).mono le_rfl
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ m)))
    (size_derivative hd hw) (iter ℤ f).natDegree (derivative (iter ℤ f)).natDegree
  have p := (degree_iter f).trans hd
  have q := natDegree_derivative_le (iter ℤ f)
  exact h.2.trans (critical_budget (by omega))

theorem Factor.bound {K : Type} [Field K] [Algebra ℚ K] [IsGalois ℚ K]
    {l : ℕ} {t v : ℚ} (hf : Factor l t v f) (hd : (iter ℤ f).natDegree ≠ 0)
    (ha : ¬Irreducible (MvPolynomial.map (algebraMap ℚ K) (overQ f))) :
    Height.logHeight₁ t ≤ ((2 * projectionDegree l * (W l + 6 * projectionDegree l + 10) : ℕ) : ℝ) := by
  apply uni_root ((map_ne_zero_iff _ uni.injective).mpr (hf.discrEq_ne hd))
    (discrEq_bound hf.degree hf.coeff)
  rw [ev_uni]
  exact hf.discrEq_zero hd ha

end CuboidHeight.Elimination
