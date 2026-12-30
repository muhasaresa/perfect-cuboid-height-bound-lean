import Lean.Environment

open Lean

/-! Compare two completed builds made by the same pinned Lean toolchain.
Only use object files from trusted builds. This does not type check proofs. -/

namespace CuboidHeight.BuildCheck

def sameValue (x y : ConstantInfo) : Bool :=
  match x.value? true, y.value? true with
  | some e, some f => Expr.equal e f
  | none, none => true
  | _, _ => false

def sameRules (x y : ConstantInfo) : Bool :=
  match x, y with
  | .recInfo r, .recInfo s =>
    (r.rules.zip s.rules).all fun (p,q) => Expr.equal p.rhs q.rhs
  | _, _ => true

def compareModuleData (mod : String) (a b : ModuleData) : IO Nat := do
  unless a.isModule == b.isModule && a.imports == b.imports &&
    a.constNames == b.constNames && a.extraConstNames == b.extraConstNames &&
    a.constants.size == b.constants.size do
      throw <| IO.userError s!"different module data for {mod}"
  for x in a.constants, y in b.constants do
    unless x == y && Expr.equal x.type y.type && sameValue x y && sameRules x y do
      throw <| IO.userError s!"different declaration {mod}: {x.name}"
  return a.constants.size

def readParts (dir : String) (mod : String) : IO (Array (ModuleData × CompactedRegion)) := do
  let path := System.FilePath.mk dir / mod
  let side : System.FilePath := path.toString ++ ".server"
  let priv : System.FilePath := path.toString ++ ".private"
  if ← side.pathExists then readModuleDataParts #[path, side, priv]
  else readModuleDataParts #[path]

def compareBuilds (args : List String) : IO Unit := do
  let a :: b :: mods := args | throw <| IO.userError "expected two roots and file names"
  if mods.isEmpty then throw <| IO.userError "no modules"
  let mut total := 0
  let mut parts := 0
  let mut privateCount := 0
  for mod in mods do
    let xs ← readParts a mod
    let ys ← readParts b mod
    unless xs.size == ys.size do throw <| IO.userError s!"parts differ: {mod}"
    for x in xs, y in ys, i in [:xs.size] do
      let count ← compareModuleData mod x.1 y.1
      if i == 2 then privateCount := privateCount + count
      total := total + count
      parts := parts + 1
  IO.println s!"Equal: {mods.length} modules, {parts} parts, {total} constant records, {privateCount} private-part records"

end CuboidHeight.BuildCheck

def main (args : List String) : IO Unit :=
  CuboidHeight.BuildCheck.compareBuilds args
