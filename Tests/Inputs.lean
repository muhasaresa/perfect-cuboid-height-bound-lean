import Final.VojtaConjecture
import Final.EffectiveMordell
import Final.MordellPlaneCurves

/- One environment, solution modules only. -/
example : VojtaConjecture.Statement := VojtaConjecture.statement
example : VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit :=
  VojtaConjecture.statement.1
example : EffectiveMordell.Statement := EffectiveMordell.statement
example : EffectiveMordell.Arithmetic.CurveHeights.Plane := EffectiveMordell.statement.1
example : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus := EffectiveMordell.statement.2
example : MordellPlaneCurves.Statement := MordellPlaneCurves.statement

#print axioms VojtaConjecture.statement
#print axioms EffectiveMordell.statement
#print axioms MordellPlaneCurves.statement
#print axioms Theorems.vojta_explicit
#print axioms Theorems.mordell_effective
#print axioms Theorems.riemannRoch_genus
