import Lean.Environment

/-! Resolve the manuscript's Lean names to their actual modules.
Run with Lean 4.36.0, in the root of a completed strict proof build.
Only read trusted object files. This is a name check, not a type checker. -/

open Lean

def kind (c : ConstantInfo) : String :=
  match c with
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .inductInfo _ => "inductive"
  | .opaqueInfo _ => "opaque"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"
  | .axiomInfo _ => "axiom"

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "expected at least one module"
  for mod in args do
    let file := System.FilePath.mk mod
    let server := System.FilePath.mk (mod ++ ".server")
    let priv := System.FilePath.mk (mod ++ ".private")
    let parts ← if ← server.pathExists then readModuleDataParts #[file, server, priv]
      else readModuleDataParts #[file]
    for (d, _) in parts do
      for c in d.constants do
        unless c.isUnsafe || c.isPartial do
          IO.println s!"{mod}\t{kind c}\t{c.name}"
