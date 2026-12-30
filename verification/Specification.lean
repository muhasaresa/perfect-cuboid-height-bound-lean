import Lean.Elab.Command
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! Check statements before importing any cuboid, abc-lean or Sato
module. Read object data without registering the declarations. -/

namespace CuboidHeight.Specification

def tower (j n : ℕ) : ℕ := Nat.rec n (fun _ h => 2 ^ h) j

def identifies (f : ℕ → ℕ → ℕ) : Prop := ∀ j n : ℕ, tower j n = f j n

def strict : Prop := ∀ a b d p q r c : ℕ,
  0 < a → 0 < b → 0 < d → 0 < p → 0 < q → 0 < r → 0 < c →
  p ^ 2 = b ^ 2 + d ^ 2 → q ^ 2 = a ^ 2 + d ^ 2 →
  r ^ 2 = a ^ 2 + b ^ 2 → c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 →
  Nat.gcd (Nat.gcd a b) d = 1 → c < tower 6 (10 ^ 21 + 1)

def decision (f : ℕ → Bool) : Prop :=
  f (tower 6 (10 ^ 21 + 1)) = true ↔
    ∃ a b d p q r c : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < c ∧
      p ^ 2 = b ^ 2 + d ^ 2 ∧ q ^ 2 = a ^ 2 + d ^ 2 ∧
      r ^ 2 = a ^ 2 + b ^ 2 ∧ c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2

def B (δ H : ℕ) := (15 * δ) ^ 2000000000 * (1 + H) + (15 * δ) ^ 40000000000000000

def sizes (x : ℕ) :=
  let D := 16 * x
  let R := Nat.choose (x + 10) 6
  let S := R * (R + 2 * x + D ^ 2 + 20)
  let W := S + (S + 3) * R * (R + 2) + 4
  (D, R, S, W)

def budget (x : ℕ) :=
  let (_, R, _, W) := sizes x
  max (max (max (32 * x ^ 2) (6 * W)) (6 * B R W)) (12 * R * (W + 6 * R + 10))

def chain : Prop :=
  let L := tower 5 (10 ^ 21)
  let J := budget L
  ∀ a b d p q r c : ℕ,
    0 < a → 0 < b → 0 < d → 0 < p → 0 < q → 0 < r → 0 < c →
    p ^ 2 = b ^ 2 + d ^ 2 → q ^ 2 = a ^ 2 + d ^ 2 →
    r ^ 2 = a ^ 2 + b ^ 2 → c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 →
    Nat.gcd (Nat.gcd a b) d = 1 →
    Real.log (c : ℝ) ≤ (J : ℝ) ∧ c ≤ 3 ^ J ∧
    3 ^ J ≤ 3 ^ (L ^ (10 ^ 18)) ∧ 3 ^ (L ^ (10 ^ 18)) < tower 6 (10 ^ 21 + 1)

open Lean Elab Command

def readDefs (file : String) : IO ModuleData := do
  return (← readModuleData (".lake/build/lib/lean/" ++ file ++ ".olean")).1

def getFrom (d : ModuleData) (n : Name) : CommandElabM ConstantInfo := do
  let #[x] := d.constants.filter (·.name == n) | throwError "expected one record for {n}"
  return x

def expected (n : Name) : CommandElabM Expr := do
  let some (.defnInfo x) := (← getEnv).find? n | throwError "bad comparison term {n}"
  let e := x.value.replace fun t =>
    if t.isConstOf ``tower then some (mkConst `CuboidHeight.Test.reference)
    else if t.isConstOf ``B then some (mkConst `CuboidHeight.Test.Paper.B)
    else if t.isConstOf ``sizes then some (mkConst `CuboidHeight.Test.Paper.sizes)
    else if t.isConstOf ``budget then some (mkConst `CuboidHeight.Test.Paper.budget)
    else if t.isConstOf `CuboidHeight.Specification.budget.match_1 then
      some (mkConst `CuboidHeight.Test.Paper.budget.match_1 t.constLevels!)
    else none
  -- The current file can have a save_info annotation on the tuple match.
  return e.replace fun t => if t.isMData then some t.consumeMData else none

def checkDef (d : ModuleData) (n template : Name) : CommandElabM Unit := do
  let .defnInfo v ← getFrom d n | throwError "{n} is not a definition"
  let some t := (← getEnv).find? template | throwError "missing template {template}"
  unless v.levelParams == t.levelParams && Expr.eqv v.type t.type &&
    Expr.eqv v.value (← expected template) do
    throwError "unexpected definition {n}"
  logInfo m!"Matched {n}"

def checkType (d : ModuleData) (n : Name) (ty : Expr) : CommandElabM Unit := do
  let .thmInfo v ← getFrom d n | throwError "{n} is not a theorem"
  unless v.levelParams.isEmpty && Expr.eqv v.type ty do throwError "unexpected theorem type {n}"
  logInfo m!"Matched {n}"

run_cmd do
  for n in [`CuboidHeight.theoremOne, `CuboidHeight.Test.reference, `CuboidHeight.TheoremOne] do
    if (← getEnv).contains n then throwError "unexpected project import {n}"
  let raw ← readDefs "Tests/Raw"
  checkDef raw `CuboidHeight.Test.reference ``tower
  checkDef raw `CuboidHeight.Test.raw ``strict
  let .lam _ _ eqn _ ← expected ``identifies | throwError "bad tower comparison"
  checkType raw `CuboidHeight.Test.reference_eq (eqn.instantiate1 (mkConst `CuboidHeight.T))
  let f ← readDefs "Tests/Formula"
  checkDef f `CuboidHeight.Test.Paper.B ``B
  checkDef f `CuboidHeight.Test.Paper.sizes ``sizes
  checkDef f `CuboidHeight.Test.Paper.budget.match_1 `CuboidHeight.Specification.budget.match_1
  checkDef f `CuboidHeight.Test.Paper.budget ``budget
  let paper ← readDefs "Tests/Paper"
  checkDef paper `CuboidHeight.Test.Paper.statement ``chain
  let full := mkConst `CuboidHeight.TheoremOne
  checkType paper `CuboidHeight.Test.Paper.statement_iff
    (mkApp2 (mkConst ``Iff) (mkConst `CuboidHeight.Test.Paper.statement) full)
  let main ← readDefs "Inputs/Main"
  checkType main `CuboidHeight.theoremOne full
  let publicBound := (← expected ``strict).replace fun t =>
    if t.isConstOf `CuboidHeight.Test.reference then some (mkConst `CuboidHeight.T) else none
  checkType main `CuboidHeight.body_diagonal_lt publicBound
  let proofs ← readDefs "Tests/Release"
  checkType proofs `CuboidHeight.Test.raw_checked (mkConst `CuboidHeight.Test.raw)
  checkType proofs `CuboidHeight.Test.Paper.checked (mkConst `CuboidHeight.Test.Paper.statement)
  let .lam _ _ body _ ← expected ``decision | throwError "bad decision template"
  checkType proofs `CuboidHeight.Test.manuscript_checked
    (body.instantiate1 (mkConst `CuboidHeight.ByBody.decideAt))
  checkType proofs `CuboidHeight.Test.decision_checked
    (body.instantiate1 (mkConst `CuboidHeight.hasSolution))

end CuboidHeight.Specification
