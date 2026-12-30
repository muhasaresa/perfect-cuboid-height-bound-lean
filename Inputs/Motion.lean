import CuboidHeight.Local
import Lib.Elimination.Derivation.Tangent

/-! From the relation tangent space in abc-lean to the two derivatives
needed in the calculation of the logarithmic determinant. -/

noncomputable section
namespace CuboidHeight.Jacobian

open MvPolynomial

def squareEq (i : Slot) : MvPolynomial Index ℤ :=
  C 4 * X (coord i) ^ 2 -
    (C (4 * α i) * X (coord 0) ^ 2 + C (β i) * X none ^ 2 + C (4 * δ i))

def quotientEq (i j : Slot) : MvPolynomial Index ℤ :=
  X (some (i,j)) * X (coord j) - X (coord i)

theorem squareEq_size (i : Slot) : _root_.Size.PolySizeLE 64 (squareEq i) := by
  have table : ∀ t, (4 * α t).natAbs ≤ 4 ∧ (β t).natAbs ≤ 1 ∧
      (4 * δ t).natAbs ≤ 4 := by decide +kernel
  obtain ⟨a,b,d⟩ := table i
  have e : Size (squareEq i) 2 13 :=
    ((Size.constant 4).mul ((Size.variableX (coord i)).pow 2)).sub
      (((((Size.constant (4 * α i)).mono le_rfl a).mul ((Size.variableX (coord 0)).pow 2)).add
        (((Size.constant (β i)).mono le_rfl b).mul ((Size.variableX none).pow 2))).add
          ((Size.constant (4 * δ i)).mono le_rfl d))
  exact e.bounded_of_le (by decide) (by decide)

theorem quotientEq_size (i j : Slot) : _root_.Size.PolySizeLE 64 (quotientEq i j) := by
  have e : Size (quotientEq i j) 2 2 :=
    ((Size.variableX (some (i,j))).mul (Size.variableX (coord j))).sub (Size.variableX (coord i))
  exact e.bounded_of_le (by decide) (by decide)

variable {s : Slot → ℚ}

theorem OnChart.square_zero (hs : OnChart s) (i : Slot) :
    aeval (values s) (squareEq i) = 0 := by
  have n : values s none = 2 * s 2 := rfl
  simp only [squareEq, map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, hs.coord_value, n,
    algebraMap_int_eq, Int.coe_castRingHom]
  push_cast
  linear_combination 4 * hs.square i

theorem OnChart.quotient_zero (hs : OnChart s) (i j : Slot) :
    aeval (values s) (quotientEq i j) = 0 := by
  simp only [quotientEq, map_sub, map_mul, aeval_X, hs.coord_value]
  rw [values, div_mul_cancel₀ _ (hs.nz j), sub_self]

theorem OnChart.moving (hs : OnChart s) {v : Fin 2 → Index → ℚ}
    (tangent : ∀ b, v b ∈ _root_.Size.relationTangentSpace 64 (values s))
    (dual : ∀ b i, v b (params i) = if b = i then 1 else 0) :
    Moving s v := by
  refine ⟨dual,?_,?_⟩
  · intro b i
    have h := _root_.Size.mem_relationTangentSpace.mp (tangent b)
      (squareEq i) (squareEq_size i) (hs.square_zero i)
    have n : values s none = 2 * s 2 := rfl
    simp only [squareEq, map_sub, map_add, sq, derivAlong_mul, derivAlong_X, derivAlong_C,
      map_mul, aeval_C, aeval_X, hs.coord_value, n, algebraMap_int_eq, Int.coe_castRingHom] at h
    push_cast at h
    linear_combination h
  · intro b i j
    have h := _root_.Size.mem_relationTangentSpace.mp (tangent b)
      (quotientEq i j) (quotientEq_size i j) (hs.quotient_zero i j)
    simp only [quotientEq, map_sub, derivAlong_mul, derivAlong_X, aeval_X,
      hs.coord_value, sub_eq_zero] at h
    exact h

end CuboidHeight.Jacobian
