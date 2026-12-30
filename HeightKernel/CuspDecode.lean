module

public import HeightKernel.CuspTables

/-! Recover all four parameters in the cusp basis from a projective
level-four residue. The first diagonal entry removes the scalar rotation. -/

@[expose] public section

open CuboidCurves CuboidCurves.Cusps

namespace CuboidHeight.Certificate

abbrev Parameters := Fin 4 × Fin 4 × Fin 4 × Fin 4

def residue (p : Parameters) := bounded p.1 p.2.1 p.2.2.1 p.2.2.2

def recover (A : ResidueMatrix 4) : Parameters :=
  let C := multiply (multiply (integralReduction 4 basisInverse) A) (integralReduction 4 basis)
  let s := star (atEntry C 0 0)
  let u := s * atEntry C 1 1
  let i : Fin 4 := if u = 1 then 0 else if u = ⟨0, 1⟩ then 1 else if u = -1 then 2 else 3
  let z := star (atEntry C 1 1) * atEntry C 1 2
  let w := s * atEntry C 0 2
  (i, z.re, z.im, w.im)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false

private theorem read0 : ∀ a b t, evenNorm a b = true →
    recover (bounded 0 a b t) = (0,a,b,t) := by decide +kernel

private theorem read1 : ∀ a b t, evenNorm a b = true →
    recover (bounded 1 a b t) = (1,a,b,t) := by decide +kernel

private theorem read2 : ∀ a b t, evenNorm a b = true →
    recover (bounded 2 a b t) = (2,a,b,t) := by decide +kernel

private theorem read3 : ∀ a b t, evenNorm a b = true →
    recover (bounded 3 a b t) = (3,a,b,t) := by decide +kernel

theorem recover_residue (p : Parameters) (h : evenNorm p.2.1 p.2.2.1 = true) :
    recover (residue p) = p := by
  rcases p with ⟨u,a,b,t⟩
  fin_cases u
  · exact read0 a b t h
  · exact read1 a b t h
  · exact read2 a b t h
  · exact read3 a b t h

end CuboidHeight.Certificate
