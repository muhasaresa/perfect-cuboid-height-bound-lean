import Inputs.Image
import CuboidCurves.PlaneSurfacePullback

/-! Restrict Sato's surface comparison to the normalization of the
chosen generic curve. This avoids a pointwise choice on a singular fibre. -/

namespace CuboidHeight.Comparison

theorem pullbacks_of_charts {C : CuboidCurves.SquareComparison}
    (h : C.SurfaceCharts) : Pullbacks := by
  intro K _ _ _ _ _ _ _ _ p hp ho
  exact C.admitsBallPullback (C.hasMetric_of_chartLifts (h.hasChartLifts hp ho))

theorem genus_of_charts {C : CuboidCurves.SquareComparison}
    (h : C.SurfaceCharts) : Inputs.GenusInput :=
  genusInput_of_complex (complex_of_pullbacks (pullbacks_of_charts h))

end CuboidHeight.Comparison
