import CuboidHeight

namespace CuboidHeight.Test

/-- Independent primitive recursion. -/
def reference (j n : ℕ) : ℕ := Nat.rec n (fun _ u => 2 ^ u) j

theorem reference_eq (j n : ℕ) : reference j n = T j n := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun k : ℕ => 2 ^ k) ih

def raw : Prop := ∀ a b d p q r c : ℕ,
  0 < a → 0 < b → 0 < d → 0 < p → 0 < q → 0 < r → 0 < c →
  p ^ 2 = b ^ 2 + d ^ 2 → q ^ 2 = a ^ 2 + d ^ 2 →
  r ^ 2 = a ^ 2 + b ^ 2 → c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 →
  Nat.gcd (Nat.gcd a b) d = 1 → c < reference 6 (10 ^ 21 + 1)

/-- Specification check only. The bound itself remains an explicit premise. -/
theorem raw_iff : raw ↔ HeightBound := by
  constructor
  · intro f a b d p q r c h hg
    exact (f a b d p q r c h.ha h.hb h.hd h.hp h.hq h.hr h.hc h.faceP h.faceQ
      h.faceR h.body hg).trans_eq (reference_eq _ _)
  · intro f a b d p q r c ha hb hd hp hq hr hc hP hQ hR hC hg
    rw [reference_eq]
    exact f a b d p q r c ⟨ha, hb, hd, hp, hq, hr, hc, hP, hQ, hR, hC⟩ hg

example : T 0 9 = 9 := rfl
example : T 2 2 = 16 := by decide
example : T 3 1 = 16 := by decide
example : ¬ Primitive 6 8 10 := by unfold Primitive; decide
example : Primitive 6 10 15 := by unfold Primitive; decide
example : ¬ IsCuboid 0 3 4 5 4 3 5 := fun h => (Nat.lt_irrefl 0) h.ha
-- Euler brick with the correct three faces and a false body.
example : ¬ IsCuboid 44 117 240 267 244 125 271 :=
  fun h => (by decide : 271 ^ 2 ≠ (44 : ℕ) ^ 2 + 117 ^ 2 + 240 ^ 2) h.body
example : ¬ IsCuboid 44 117 240 244 267 125 271 :=
  fun h => (by decide : 244 ^ 2 ≠ (117 : ℕ) ^ 2 + 240 ^ 2) h.faceP

#print axioms raw_iff
#print axioms CuboidHeight.T_strictMono
#print axioms CuboidHeight.le_T
#print axioms CuboidHeight.IsCuboid.belowBody

end CuboidHeight.Test

theorem CuboidHeight.Test.raw_of_theoremOne (h : CuboidHeight.TheoremOne) :
    CuboidHeight.Test.raw := CuboidHeight.Test.raw_iff.mpr h.heightBound

#print axioms CuboidHeight.TheoremOne.heightBound
#print axioms CuboidHeight.Test.raw_of_theoremOne
