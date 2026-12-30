import Inputs.Pullback
import CuboidCurves.ArithmeticMain

/-! The exact geometric consequence of Sato used in Lemma 2.
The originating surface comparison is the one constructed by Sato.
For the transitive axiom audit see Tests/Release.lean. -/

namespace CuboidHeight

theorem complex_genus : Comparison.ComplexInput :=
  Comparison.complex_of_pullbacks (Comparison.pullbacks_of_charts
    CuboidCurves.Lauricella.Room.surfaceCharts)

theorem lemmaTwo : Inputs.GenusInput :=
  Comparison.genusInput_of_complex complex_genus

end CuboidHeight
