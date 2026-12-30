import CuboidHeight.DetSize
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! A denominator-cleared characteristic polynomial. It need not be
square-free. Evaluation on a nonzero vector forces vanishing. -/

noncomputable section
namespace CuboidHeight.Elimination

open MvPolynomial Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pencil (a : Uni) (M : Matrix ι ι Uni) : Matrix ι ι (Flat ℤ) :=
  scalar ι (liftT a * X 1) - M.map liftT

theorem eval_pencil {K : Type} [Field K] (a : Uni) (M : Matrix ι ι Uni) (x y : K) :
    aeval ![x,y] (pencil a M).det = (scalar ι (ev x a * y) - M.map (ev x)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  change aeval ![x,y] (pencil a M i j) = _
  by_cases h : i = j <;> simp [pencil,scalar_apply,h,eval_liftT]

theorem pencil_ne {a : Uni} (M : Matrix ι ι Uni) {t : ℚ} (h : ev t a ≠ 0) :
    (pencil a M).det ≠ 0 := by
  intro e
  apply (M.map (ev t)).charpoly_monic.ne_zero
  apply Polynomial.funext
  intro r
  have he := eval_pencil a M t (r / ev t a)
  rw [e,map_zero,mul_div_cancel₀ _ h] at he
  rw [eval_charpoly, Polynomial.eval_zero, he]

theorem pencil_zero {K : Type} [Field K] (a : Uni) (M : Matrix ι ι Uni) (x y : K)
    (b : ι → K) {i : ι} (hi : b i ≠ 0)
    (he : ∀ j, ∑ k, ev x (M j k) * b k = ev x a * y * b j) :
    aeval ![x,y] (pencil a M).det = 0 := by
  rw [eval_pencil]
  refine det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := b) ?_
    (mem_nonZeroDivisors_iff_ne_zero.mpr hi)
  rw [sub_mulVec, sub_eq_zero]
  funext j
  simpa [scalar_apply,mulVec,dotProduct,diagonal_apply] using (he j).symm

theorem pencil_size {a : Uni} {M : Matrix ι ι Uni} {d u v : ℕ}
    (ha : Size a d u) (hm : ∀ i j, Size (M i j) (d+1) v) :
    Size (pencil a M).det (Fintype.card ι * (d+1))
      ((Fintype.card ι).factorial * (u + v) ^ Fintype.card ι) := by
  apply Size.det
  intro i j
  rw [pencil, Matrix.sub_apply,scalar_apply,diagonal_apply, Matrix.map_apply]
  have hv := (hm i j).rename (fun _ => (0 : Fin 2))
  have hu : Size (liftT a * X 1) (d+1) u := by
    simpa only [mul_one] using (ha.rename (fun _ => (0 : Fin 2))).mul (Size.variableX 1)
  split
  · exact (hu.sub hv).mono (max_self _).le le_rfl
  · exact ((Size.zero (d+1) u).sub hv).mono (max_self _).le le_rfl

end CuboidHeight.Elimination
