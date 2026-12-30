import CuboidHeight
import Statements.VojtaConjecture

/-! Direct specialization of the first bounded-degree estimate in V. -/

noncomputable section
namespace CuboidHeight.Inputs

open VojtaConjecture.Arithmetic VojtaConjecture.Arithmetic.CompleteVarieties
open VojtaConjecture.Arithmetic.TowerBounds
open VojtaConjecture.Arithmetic.VojtaInequality.SharpForm
open Module

theorem tower_eq (j n : ℕ) : VojtaConjecture.AbcStatement.tower j n = T j n := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun k : ℕ => 2 ^ k) ih

theorem five_eq (g : ℕ) : fiveExponentials g = surfaceL g :=
  tower_eq 5 _

theorem three_eq (g : ℕ) : threeFold (g + 1) 2 = surfaceB g :=
  tower_eq 3 _

variable {Y : Variety ℚ}

def localZero (Y : Variety ℚ) : Y.LocalHeight := fun _ _ _ _ _ _ => 0

theorem zero_height (P : Y.Point ℚ) : (localZero Y).height P = 0 := by
  simp [Variety.LocalHeight.height, localZero]

theorem zero_count (P : Y.Point ℚ) :
    (localZero Y).truncatedCount P ∅ = 0 := by
  have h (w : Place ℚ) : min 0 w.logNorm = 0 := by
    apply min_eq_left
    cases w with
    | inl v => exact le_rfl
    | inr v => exact Real.log_natCast_nonneg _
  simp [Variety.LocalHeight.truncatedCount, localZero, h]

theorem root_rat : logRoot ℚ = 0 := by
  simp [logRoot, Rat.numberField_discr]

theorem error_rat (N : ℕ+) :
    weilTerm (∅ : Finset (Place ℚ)) (1 / 2) N =
      17 / 2 * Real.log (N : ℕ) + 2 * Real.log 2 := by
  unfold weilTerm
  rw [Finset.sum_empty, add_zero, show (8 + 1 / 2 : ℝ) = 17 / 2 by norm_num]

theorem simplify_inequality {l : Y.LocalHeight} {P : Y.Point ℚ} {B : ℕ} {N : ℕ+}
    (h : Inequality l (localZero Y) l ∅ (1 / 2) P
      (logRoot ℚ + (B + weilTerm (∅ : Finset (Place ℚ)) (1 / 2) N))) :
    l.height P ≤ (1 / 2 : ℝ) * l.height P + B +
      17 / 2 * Real.log (N : ℕ) + 2 * Real.log 2 := by
  unfold Inequality at h
  rw [finrank_self, Nat.cast_one, zero_height, zero_count, root_rat, error_rat,
      zero_add, div_one, div_one, add_zero, zero_add] at h
  simpa only [add_assoc] using h

/-- The data supply canonicity. Only the normal crossings and bigness
obligations, the explicit modulus, and the exceptional set test remain. -/
theorem surface_of_vojta (V : vojtaExplicit) {K D : Y.Divisor} {g : ℕ}
    (Δ : Data K D K g) (nc : D.IsNormalCrossings) (big : K.IsBig)
    (l : Y.LocalHeight) (N : ℕ+)
    (hm : Δ.IsModulus (surfaceL g) (1 / 2) l (localZero Y) l N)
    (P : Y.Point ℚ) (hp : P.pt ∉ Δ.exceptional (surfaceE g)) :
    l.height P ≤ (1 / 2 : ℝ) * l.height P + surfaceB g +
      17 / 2 * Real.log (N : ℕ) + 2 * Real.log 2 := by
  have canonical : K.IsCanonical := ⟨_, Δ.form.1⟩
  have v := (V ℚ Y K D K canonical nc big).2 g Δ
  have ineq := (v.2 (1 / 2) (by norm_num) l (localZero Y) l).2
  rw [five_eq] at ineq
  have h := (ineq N hm ∅ ℚ P (surfaceB g) hp).1 1 (by simp)
  have hB : surfaceB g = threeFold (g + 1 * finrank ℚ ℚ) ⌊((1 / 2 : ℝ)⁻¹)⌋₊ := by
    rw [finrank_self, mul_one, show ⌊((1 / 2 : ℝ)⁻¹)⌋₊ = 2 by norm_num, three_eq]
  exact simplify_inequality (h hB)

end CuboidHeight.Inputs
