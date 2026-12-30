import Lean.Data.Json
import Lean.Environment
import Lean.Util.FoldConsts

/-! Cross-check the complete syntax of the actual private declarations.
The first traversal uses a worklist of Expr nodes and no axiom metadata.
It checks the edge set of each declaration against the toolchain helper.
Run after the strict build with the target names from audit_release.py. -/

open Lean

namespace CuboidHeight.Validation

def references (ci : ConstantInfo) : IO NameSet := do
  let mut work := #[ci.type]
  let mut deps : NameSet := {}
  match ci with
  | .defnInfo d => work := work.push d.value
  | .thmInfo t => work := work.push t.value
  | .opaqueInfo o => work := work.push o.value
  | .axiomInfo _ | .quotInfo _ => pure ()
  | .inductInfo i => deps := .ofList i.ctors
  | .ctorInfo c => deps := deps.insert c.name
  | .recInfo r => deps := .ofList r.all
  let mut done : Std.HashSet Expr := {}
  while !work.isEmpty do
    let e := work.back!
    work := work.pop
    if done.contains e then continue
    done := done.insert e
    match e with
    | .fvar _ | .mvar _ => throw <| IO.userError s!"open term in {ci.name}"
    | .const name _ => deps := deps.insert name
    | .proj name _ b =>
      deps := deps.insert name
      work := work.push b
    | .mdata _ b => work := work.push b
    | .app u v | .lam _ u v _ | .forallE _ u v _ => work := (work.push u).push v
    | .letE _ t v b _ => work := ((work.push t).push v).push b
    | .sort _ | .lit _ | .bvar _ => pure ()
  return deps

def path : Name → Array Json
  | .anonymous => #[]
  | .str p s => (path p).push (.str s)
  | .num p i => (path p).push (toJson i)

def validate (out : System.FilePath) (roots : Array Name) : IO Unit := do
  if roots.isEmpty then throw <| IO.userError "no targets"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Tests.Release }] {} (trustLevel := 0)
    (loadExts := false) (level := .private)
  let names ← IO.FS.Handle.mk out .write
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut total := 0
  let mut axs : NameSet := {}
  let mut thms := 0
  for r in roots do
    let some (.thmInfo _) := env.find? r | throw <| IO.userError s!"not a theorem {r}"
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    names.putStrLn (Json.arr (path n)).compress
    let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
    if ci.isPartial || ci.isUnsafe then throw <| IO.userError s!"invalid declaration {n}"
    if let .axiomInfo _ := ci then
      unless [`propext,`Classical.choice,`Quot.sound].contains n do
        throw <| IO.userError s!"unexpected axiom {n}"
      axs := axs.insert n
    if let .thmInfo _ := ci then thms := thms + 1
    let deps ← references ci
    let other := ci.getUsedConstantsAsSet
    unless deps.size == other.size && deps.all other.contains do
      throw <| IO.userError s!"different dependencies at {n}"
    for d in deps do
      if !seen.contains d then todo := todo.push d
    match ci with
    | .inductInfo i => todo := todo ++ i.all.toArray
    | .quotInfo _ => todo := todo ++ #[`Eq,`Quot,`Quot.mk,`Quot.ind,`Quot.lift]
    | _ => pure ()
    total := total + deps.size
    if seen.size % 25000 == 0 then
      IO.println s!"Read {seen.size} declarations"
      (← IO.getStdout).flush
  names.flush
  IO.println s!"Agreed on {seen.size} declarations, {thms} theorems, {total} direct references"
  for n in axs do IO.println s!"AXIOM {n}"

end CuboidHeight.Validation

def main (args : List String) : IO Unit := do
  let out :: roots := args | throw <| IO.userError "expected output file and theorem names"
  CuboidHeight.Validation.validate out (roots.map String.toName).toArray
