import Lean.Util.FoldConsts
import Lean.Environment

/-! Trace the proof behind Theorem 1, separately from the axiom test.
The audit module contains both the original interfaces and the proofs
actually used. Follow constants in types and proof bodies, recording a
shortest path to each named dependency. -/

open Lean

namespace CuboidHeight.Routes

def required : List Name := [
  `CuboidHeight.theoremOne_of_genus,
  `CuboidHeight.J_le,
  `CuboidHeight.tower_lt,
  `CuboidHeight.Primitive.six_ratios,
  `CuboidHeight.Inputs.verified_surface,
  `CuboidHeight.Jacobian.vectors,
  `Vojta.exists_logJacobiansLE_of_not_hasSmallRelation,
  `CuboidHeight.Elimination.Regular.eliminate,
  `CuboidHeight.Elimination.Factor.critical,
  `CuboidHeight.Elimination.Factor.discrEq_ne,
  `CuboidHeight.Elimination.Chosen.absolute,
  `CuboidHeight.Inputs.verified_plane,
  `EffectiveMordell.statement,
  `Theorems.mordell_effective,
  `Theorems.riemannRoch_genus,
  `CuboidHeight.lemmaTwo,
  `CuboidHeight.Comparison.genus_eq,
  `CuboidCurves.GaussBonnet.CuboidSections.AdmitsBallPullback.classified,
  `CuboidCurves.Lauricella.Room.surfaceCharts]

def alternatives : List Name := [
  `CuboidHeight.Inputs.Presentation,
  `CuboidHeight.Inputs.verified_presentation,
  `VojtaConjecture.statement,
  `CuboidHeight.Inputs.verified_plane_max,
  `MordellPlaneCurves.statement,
  `CuboidCurves.Paper.geometricOpen_eq_nondegenerate]

def verify : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Tests.Release }] {} (trustLevel := 0)
    (loadExts := false) (level := .private)
  let root := `CuboidHeight.theoremOne
  let mut parent : Std.HashMap Name Name := {}
  parent := parent.insert root root
  let mut queue := #[root]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    let some ci := env.find? n | throw <| IO.userError s!"missing dependency {n}"
    for dep in ci.getUsedConstantsAsSet do
      unless parent.contains dep do
        queue := queue.push dep
        parent := parent.insert dep n
  IO.println s!"{queue.size} constants reachable from {root} through types and bodies"
  for n in required do
    unless parent.contains n do throw <| IO.userError s!"missing proof path to {n}"
    let mut path := [n]
    let mut current := n
    while current != root do
      current := parent[current]!
      path := current :: path
    IO.println ("PATH " ++ String.intercalate " -> " (path.map Name.toString))
  for n in alternatives do
    unless (env.find? n).isSome do throw <| IO.userError s!"missing control declaration {n}"
    if parent.contains n then throw <| IO.userError s!"unexpected dependency {n}"
    IO.println s!"SEPARATE {n}"
  IO.println s!"Verified {required.length} proof paths and {alternatives.length} separate declarations"

end CuboidHeight.Routes

def main : IO Unit := CuboidHeight.Routes.verify
