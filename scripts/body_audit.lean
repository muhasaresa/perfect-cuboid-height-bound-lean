import Lean.Util.FoldConsts
import Lean.Environment

/-! Compute the axioms and sizes of individual proof dependencies from object
bodies, independently of collectAxioms. Number the declarations once, then
walk the indexed graph separately from each root. Cycles (for example, a
constructor referring to its inductive type) require no topological order. -/

open Lean

namespace CuboidHeight.BodyAudit

structure Graph where
  names : Array Name
  edges : Array (Array Nat)
  axioms : Array Nat
  tests : Array Nat
  charts : Array Nat

def graph (env : Environment) (roots : Array Name) : IO Graph := do
  let mut names := roots
  let mut index : Std.HashMap Name Nat := {}
  for r in roots do
    if index.contains r then throw <| IO.userError s!"duplicate root {r}"
    let some (.thmInfo _) := env.find? r | throw <| IO.userError s!"expected theorem {r}"
    index := index.insert r index.size
  let mut edges := #[]
  let mut axioms := #[]
  let mut tests := #[]
  let mut charts := #[]
  while edges.size < names.size do
    let i := edges.size
    let n := names[i]!
    let some ci := env.find? n | throw <| IO.userError s!"missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe or partial {n}"
    let some m := env.getModuleIdxFor? n | throw <| IO.userError s!"missing module for {n}"
    if (`Tests).isPrefixOf env.header.moduleNames[m.toNat]! then tests := tests.push i
    if let .axiomInfo _ := ci then axioms := axioms.push i
    if n == `CuboidCurves.LinearSystem.generic_eq then charts := charts.push i
    let mut deps := ci.getUsedConstantsAsSet
    if let .inductInfo v := ci then
      for d in v.all do deps := deps.insert d
    if let .quotInfo _ := ci then
      for d in [`Eq, `Quot, `Quot.mk, `Quot.lift, `Quot.ind] do deps := deps.insert d
    let mut next := #[]
    for d in deps do
      if let some j := index[d]? then
        next := next.push j
      else
        let j := names.size
        names := names.push d
        index := index.insert d j
        next := next.push j
    edges := edges.push next
  return ⟨names, edges, axioms, tests, charts⟩

def reachable (g : Graph) (root : Nat) : Array Bool × Nat := Id.run do
  let mut used := Array.replicate g.names.size false
  let mut queue := #[root]
  used := used.set! root true
  let mut k := 0
  while k < queue.size do
    let i := queue[k]!
    k := k+1
    for j in g.edges[i]! do
      if !used[j]! then
        used := used.set! j true
        queue := queue.push j
  return (used, queue.size)

def testRoots : List Name := [
  `CuboidHeight.Comparison.rational_open,
  `CuboidHeight.Test.manuscript_checked,
  `CuboidHeight.Independent.strict,
  `CuboidHeight.Test.raw_checked,
  `CuboidHeight.Test.Paper.checked,
  `CuboidHeight.Test.decision_checked,
  `CuboidHeight.Test.chain_checked,
  `CuboidHeight.Test.rational_checked,
  `CuboidHeight.Test.similarity_checked,
  `CuboidHeight.Test.arithmetic_iff,
  `CuboidHeight.Test.arithmetic_count]

def verify (roots : Array Name) : IO Unit := do
  if roots.isEmpty then throw <| IO.userError "no roots"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Tests.Release }] {} (trustLevel := 0)
    (loadExts := false) (level := .private)
  let g ← graph env roots
  IO.println s!"UNION {g.names.size} declarations for {roots.size} roots"
  (← IO.getStdout).flush
  for i in [:roots.size] do
    let n := roots[i]!
    let (used, size) := reachable g i
    let hasTest := g.tests.any (fun j => used[j]!)
    let hasChart := g.charts.any (fun j => used[j]!)
    if hasTest != (testRoots.contains n) || hasTest != (g.tests.contains i) then
      throw <| IO.userError s!"unexpected test dependency or source module for {n}"
    IO.println s!"ROOT {n} {size} tests={hasTest} generic_eq={hasChart}"
    for j in g.axioms do
      if used[j]! then IO.println s!"AUDIT {n} {g.names[j]!}"
    (← IO.getStdout).flush

end CuboidHeight.BodyAudit

def main (args : List String) : IO Unit :=
  CuboidHeight.BodyAudit.verify (args.map String.toName).toArray
