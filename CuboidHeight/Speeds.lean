import CuboidHeight.Weights
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Differentiating the squared lengths and the ratios. This module is
independent of the source of the two tangent vectors. -/

noncomputable section
namespace CuboidHeight.Jacobian

abbrev Index := Option (Slot × Slot)
def coord (i : Slot) : Index := some (i,5)
def values (s : Slot → ℚ) : Index → ℚ
  | none => 2 * s 2
  | some (i,j) => s i / s j
def params : Fin 2 → Index := ![coord 0,none]
def ratios (i j k : Slot) : Fin 2 → Index := ![some (i,k),some (j,k)]

structure OnChart (s : Slot → ℚ) : Prop extends Chart.Equations s where
  nz : Chart.Strict s
  normal : s 5 = 1

variable {s : Slot → ℚ} {v : Fin 2 → Index → ℚ}

theorem OnChart.coord_value (h : OnChart s) (i : Slot) :
    values s (coord i) = s i := by simp [coord, values, h.normal]

theorem OnChart.param_values (h : OnChart s) :
    values s ∘ params = ![s 0, 2 * s 2] := by
  funext b
  fin_cases b
  · exact h.coord_value 0
  · rfl

theorem OnChart.square (h : OnChart s) (i : Slot) :
    s i ^ 2 = (α i : ℚ) * s 0 ^ 2 + (β i : ℚ) * s 2 ^ 2 + (δ i : ℚ) := by
  have hr := h.faceR
  rw [h.normal] at hr
  fin_cases i <;> simp [α,β,δ,h.normal,h.faceP,h.faceQ,h.body] <;> linarith

/-- The exact linear equations needed from the small-relation tangent space. -/
structure Moving (s : Slot → ℚ) (v : Fin 2 → Index → ℚ) : Prop where
  dual : ∀ b i, v b (params i) = if b = i then 1 else 0
  squares : ∀ b i, 8 * s i * v b (coord i) =
    8 * (α i : ℚ) * s 0 * v b (coord 0) + 4 * (β i : ℚ) * s 2 * v b none
  quotients : ∀ b i j, v b (some (i,j)) * s j + (s i / s j) * v b (coord j) =
    v b (coord i)

theorem Moving.first (h : Moving s v) (hs : OnChart s) (i : Slot) :
    v 0 (coord i) = (α i : ℚ) * s 0 / s i := by
  have a : v 0 (coord 0) = 1 := h.dual 0 0
  have d : v 0 none = 0 := h.dual 0 1
  have eq := h.squares 0 i
  rw [a,d] at eq
  apply (eq_div_iff (hs.nz i)).mpr
  linarith

theorem Moving.second (h : Moving s v) (hs : OnChart s) (i : Slot) :
    v 1 (coord i) = (β i : ℚ) * s 2 / (2 * s i) := by
  have a : v 1 (coord 0) = 0 := h.dual 1 0
  have d : v 1 none = 1 := h.dual 1 1
  have eq := h.squares 1 i
  rw [a,d] at eq
  apply (eq_div_iff (mul_ne_zero (by norm_num) (hs.nz i))).mpr
  linarith

theorem Moving.log_div (h : Moving s v) (hs : OnChart s) (b : Fin 2) (i j : Slot) :
    v b (some (i,j)) / values s (some (i,j)) =
      v b (coord i) / s i - v b (coord j) / s j := by
  have hi := hs.nz i
  have hj := hs.nz j
  rw [values, ← h.quotients b i j]
  field_simp
  ring

theorem Moving.log_first (h : Moving s v) (hs : OnChart s) (i j : Slot) :
    v 0 (some (i,j)) / values s (some (i,j)) =
      s 0 * ((α i : ℚ) / s i ^ 2 - (α j : ℚ) / s j ^ 2) := by
  rw [h.log_div hs, h.first hs, h.first hs]
  have hi := hs.nz i
  have hj := hs.nz j
  field_simp

theorem Moving.log_second (h : Moving s v) (hs : OnChart s) (i j : Slot) :
    v 1 (some (i,j)) / values s (some (i,j)) =
      s 2 / 2 * ((β i : ℚ) / s i ^ 2 - (β j : ℚ) / s j ^ 2) := by
  rw [h.log_div hs, h.second hs, h.second hs]
  have hi := hs.nz i
  have hj := hs.nz j
  field_simp

private theorem det_aux (x d a b e f g h p q r u w z : ℚ)
    (hu : u ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0)
    (I : u = a*x^2 + b*d^2 + p) (J : w = e*x^2 + f*d^2 + q)
    (K : z = g*x^2 + h*d^2 + r) :
    x*(a/u-g/z) * (d/2*(f/w-h/z)) - x*(e/w-g/z) * (d/2*(b/u-h/z)) =
      (a*(f*r-h*q)-b*(e*r-g*q)+p*(e*h-g*f)) * (x*d/2) / (u*w*z) := by
  have D : u*(e*h-g*f) + w*(b*g-a*h) + z*(a*f-e*b) =
      a*(f*r-h*q)-b*(e*r-g*q)+p*(e*h-g*f) := by rw [I,J,K]; ring
  rw [← D]
  field_simp
  ring

def jac (s : Slot → ℚ) (v : Fin 2 → Index → ℚ) (I : Fin 2 → Index) : ℚ :=
  (Matrix.of fun b i => v b (I i) / values s (I i)).det

theorem Moving.det (h : Moving s v) (hs : OnChart s) (i j k : Slot) :
    jac s v (ratios i j k) =
      (minor i j k : ℚ) * (s 0 * s 2 / 2) / (s i * s j * s k) ^ 2 := by
  rw [jac, Matrix.det_fin_two]
  simp only [Matrix.of_apply, ratios, Matrix.cons_val_zero, Matrix.cons_val_one,
    h.log_first hs, h.log_second hs, minor, mul_pow]
  push_cast
  exact det_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (pow_ne_zero 2 (hs.nz i)) (pow_ne_zero 2 (hs.nz j)) (pow_ne_zero 2 (hs.nz k))
    (hs.square i) (hs.square j) (hs.square k)

end CuboidHeight.Jacobian
