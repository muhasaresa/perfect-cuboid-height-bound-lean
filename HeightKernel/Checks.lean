module

public import HeightKernel.Characteristic

/-! The witness predicates for the smaller tables. These include the
characteristic and involution tests needed later for Sato's genus proof. -/

@[expose] public section

open CuboidCurves

namespace CuboidHeight.Certificate

def validLift (n : ℕ) (r : ℕ × ℕ) : Bool :=
  let B := lift r.2
  let A := decode n r.1
  decide (∀ j k, hermitian (column B j) (column B k) = if j = k then sgn j else 0) &&
    (canonical (integralReduction n B) == A && residueKey A == r.1)

def commutesWithGenerators (A : ResidueMatrix 2) : Bool :=
  generators.all fun B =>
    let C := canonical (integralReduction 2 B)
    projectiveMul A C == projectiveMul C A

def checkTwo (r : ℕ × ℕ) : Bool :=
  let A := decode 2 r.1
  validLift 2 r && (projectiveMul z2 A == projectiveMul A z2 &&
    decide (commutesWithGenerators A = true → A = scalarOne 2 ∨ A = z2))

def planeTest (A : ResidueMatrix 4) : Bool :=
  (scalarUnits (ZMod 4)).all fun u =>
    let M := scale u A
    decide ((coefficients M).2.2 = 1 →
      (multiply M M = identity → modTwo M = identity ∧ ∃ i : Fin 3, atEntry M i i ≠ -1) ∧
      (projectiveModTwo M = scalarOne 2 → multiply M M = identity))

def checkFour (r : ℕ × ℕ) : Bool :=
  let A := decode 4 r.1
  validLift 4 r &&
    ((projectiveModTwo A == scalarOne 2 || projectiveModTwo A == z2) &&
    (!forbiddenCharacteristic A &&
    (planeTest A && tiny.contains (residueKey (projectiveMul A A)))))

end CuboidHeight.Certificate
