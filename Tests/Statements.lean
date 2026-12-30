import Statements.VojtaConjecture
import Statements.EffectiveMordell
import Statements.MordellPlaneCurves

/- Type inspection only. No theorem named statement may be imported here. -/
#check VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit
#check EffectiveMordell.Arithmetic.CurveHeights.Plane
#check EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus
#check MordellPlaneCurves.Statement
#check_failure VojtaConjecture.statement
#check_failure EffectiveMordell.statement
#check_failure MordellPlaneCurves.statement
