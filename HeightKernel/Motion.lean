module

public import HeightKernel.CuspBase
public import HeightKernel.Involutions

/-! Full residue test for Gaussian cusp motions. The group membership
tests use only the certified key lists. -/

@[expose] public section

open CuboidCurves CuboidCurves.Cusps

namespace CuboidHeight.Certificate

def rotationAt (u : Fin 4) : Gaussian ℤ := (scalarUnits ℤ)[u.val]'(by simp [scalarUnits])

def bounded (u a b t : Fin 4) := cuspResidue (rotationAt u) a.val b.val t.val

def evenNorm (a b : Fin 4) := (a.val*a.val + b.val*b.val) % 2 == 0

def motionTest (u a b t : Fin 4) : Bool :=
  let A := bounded u a b t
  (bigKeys.contains (residueKey A) ==
    decide ((a.val : ℤ) % 2 = 0 ∧ (b.val : ℤ) % 2 = 0 ∧ (t.val : ℤ) % 2 = 0)) &&
  ((tiny.contains (residueKey A) ==
    decide ((rotationAt u = 1 ∨ rotationAt u = -1) ∧
      (a.val : ℤ) = (b.val : ℤ) ∧ (a.val : ℤ) % 2 = 0 ∧ (t.val : ℤ) = 0)) &&
    (!evenNorm a b || cuspKeys.contains (residueKey (projectiveModTwo A))))

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem cases00 : ∀ b t, motionTest 0 0 b t = true := by decide +kernel
private theorem cases01 : ∀ b t, motionTest 0 1 b t = true := by decide +kernel
private theorem cases02 : ∀ b t, motionTest 0 2 b t = true := by decide +kernel
private theorem cases03 : ∀ b t, motionTest 0 3 b t = true := by decide +kernel
private theorem cases10 : ∀ b t, motionTest 1 0 b t = true := by decide +kernel
private theorem cases11 : ∀ b t, motionTest 1 1 b t = true := by decide +kernel
private theorem cases12 : ∀ b t, motionTest 1 2 b t = true := by decide +kernel
private theorem cases13 : ∀ b t, motionTest 1 3 b t = true := by decide +kernel
private theorem cases20 : ∀ b t, motionTest 2 0 b t = true := by decide +kernel
private theorem cases21 : ∀ b t, motionTest 2 1 b t = true := by decide +kernel
private theorem cases22 : ∀ b t, motionTest 2 2 b t = true := by decide +kernel
private theorem cases23 : ∀ b t, motionTest 2 3 b t = true := by decide +kernel
private theorem cases30 : ∀ b t, motionTest 3 0 b t = true := by decide +kernel
private theorem cases31 : ∀ b t, motionTest 3 1 b t = true := by decide +kernel
private theorem cases32 : ∀ b t, motionTest 3 2 b t = true := by decide +kernel
private theorem cases33 : ∀ b t, motionTest 3 3 b t = true := by decide +kernel

theorem motion_verified (u a b t : Fin 4) : motionTest u a b t = true := by
  fin_cases u <;> fin_cases a
  · exact cases00 b t
  · exact cases01 b t
  · exact cases02 b t
  · exact cases03 b t
  · exact cases10 b t
  · exact cases11 b t
  · exact cases12 b t
  · exact cases13 b t
  · exact cases20 b t
  · exact cases21 b t
  · exact cases22 b t
  · exact cases23 b t
  · exact cases30 b t
  · exact cases31 b t
  · exact cases32 b t
  · exact cases33 b t

end CuboidHeight.Certificate
