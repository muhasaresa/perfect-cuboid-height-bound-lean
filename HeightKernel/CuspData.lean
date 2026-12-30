module

public import HeightKernel.Decode

/-! Eight candidate level-two cusp residues. The last four components
are the rotation index, real and imaginary translation, and center. -/

@[expose] public section

namespace CuboidHeight.Certificate

def cuspWitnesses : List (ℕ × Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(1364283728, 0, 1, 1, 0), (1364480336, 1, 0, 0, 1),
   (4295032833, 0, 0, 0, 0), (4295229441, 1, 1, 1, 1),
   (5726360913, 1, 0, 0, 0), (5726557521, 0, 1, 1, 1),
   (21491679493, 1, 1, 1, 0), (21491876101, 0, 0, 0, 1)]

def cuspKeys := cuspWitnesses.map Prod.fst

end CuboidHeight.Certificate
