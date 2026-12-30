import Inputs.ChartSizes
import Inputs.Mordell
import Inputs.Direct
import Final.VojtaConjecture
import Final.EffectiveMordell
import Final.MordellPlaneCurves

/-! The three solution modules and the direct proof of Proposition 5
in one environment. The plane estimate requires a smooth-model witness
at its use site. -/

namespace CuboidHeight.Inputs

theorem verified_plane : PlaneEstimate :=
  plane_of_effective EffectiveMordell.statement

theorem verified_plane_max : PlaneEstimate :=
  plane_of_maximum MordellPlaneCurves.statement EffectiveMordell.statement.2

theorem verified_presentation (S : Presentation) : SurfaceAlternative :=
  propositionFive VojtaConjecture.statement S

theorem verified_surface : SurfaceAlternative :=
  Jacobian.surface

end CuboidHeight.Inputs
