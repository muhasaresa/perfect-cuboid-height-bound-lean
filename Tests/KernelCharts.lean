import CuboidCurves.LinearSystemCharts
import CuboidCurves.CuspTubeCover
import CuboidCurves.CuspTubeDepth

/-! Check the generic point and cusp chart lemmas used by kernel replay. -/

open CuboidCurves.LinearSystem

namespace CuboidHeight.Test

example {A ι : Type} [CommRing A] [IsDomain A] (k : Type) [Field k]
    [Algebra k A] (s : ι → A) {i j : ι} (hi : s i ≠ 0) (hj : s j ≠ 0) :
    generic k s hi = generic k s hj :=
  generic_eq k s hi hj

#print axioms CuboidHeight.Certificate.generic_product
#print axioms CuboidCurves.LinearSystem.generic_eq

#print axioms CuboidHeight.Certificate.tube_horizontal
#print axioms CuboidCurves.Cusps.CuspFootDisc.cuspTubeCover_mapsTo
#print axioms CuboidCurves.Cusps.CuspFootDisc.chart_cuspTubeCover
#print axioms CuboidCurves.Cusps.translatedCuspTubeOverlap_mem_deeper_iff

end CuboidHeight.Test
