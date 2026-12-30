module

public import HeightKernel.UpperInputs

/-! Only the raw level-two list and the fibre over the raw identity at
level four are needed for upper bounds. Both lengths are kernel checked. -/

@[expose] public section

open CuboidCurves

namespace CuboidHeight.Certificate

def liftsOfId : List (ResidueMatrix 4) :=
  let A : ResidueMatrix 2 := identity
  admissible 4 (liftColumn (column A 0)) (liftColumn (column A 1)) (liftColumn (column A 2))

theorem mem_liftsOfId {A : Matrix3 ℤ} (hA : IsUnitary A) (h : integralReduction 2 A = identity) :
    integralReduction 4 A ∈ liftsOfId := by
  unfold liftsOfId
  dsimp only
  rw [← h]
  apply admits_actual_reduction 4 (by decide : Even 4) hA
  all_goals
    simp only [column_reduction, ← reduceColumn_four_two]
    exact mem_liftColumn _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem length_upper2 : upper2.length = 96 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem length_liftsOfId : liftsOfId.length = 512 := by decide +kernel

end CuboidHeight.Certificate
