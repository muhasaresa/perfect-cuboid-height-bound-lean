module

public import CuboidCurves.Gaussian
public import HeightKernel.Numbers

/-! Compact untrusted witnesses. The proof checks the key and the lift
independently, so no correctness assumption on this decoder is needed. -/

@[expose] public section

open CuboidCurves

namespace CuboidHeight.Certificate

def lift (k : ℕ) : Matrix3 ℤ :=
  ofEntries fun i j =>
    let t := k >>> (16 * (8 - (3*i.val + j.val)))
    ⟨((t / 256 % 256 : ℕ) : ℤ) - 128, ((t % 256 : ℕ) : ℤ) - 128⟩

def decode (n k : ℕ) : Matrix3 (ZMod n) :=
  ofEntries fun i j =>
    let t := k >>> (4 * (8 - (3*i.val + j.val)))
    ⟨(t / 4 % 4 : ℕ), (t % 4 : ℕ)⟩

def smallKeys := small.map Prod.fst

def bigKeys := big.map Prod.fst

end CuboidHeight.Certificate
