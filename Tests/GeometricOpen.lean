import Inputs.Complex
import CuboidCurves.PaperExceptional

namespace CuboidHeight.Comparison

open CuboidCurves CuboidCurves.Paper

theorem exact_exceptional {K : Type} [Field K] (p : Mark → K) :
    exceptional p = exceptionalForm p := rfl

theorem rational_open :
    {x : ProjectiveCuboid ℚ | complexifyPoint x ∉ lowGenusUnion} =
      {x : ProjectiveCuboid ℚ | ∀ i, x.rep i ≠ 0} :=
  geometricOpen_eq_nondegenerate Coordinates.rat_no_square_two
    Coordinates.rat_no_square_neg_one

#print axioms exact_exceptional
#print axioms geometricOpen_eq_nondegenerate
#print axioms rational_open

end CuboidHeight.Comparison
