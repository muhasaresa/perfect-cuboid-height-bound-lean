import CuboidHeight.Basic

/-! Independent transcription of Sarsam (3), (14) and (15).
Use literal decimal exponents and a left-associated maximum here. All the
comparisons are made before substituting a tower for the variable ℓ. -/

namespace CuboidHeight.Test.Paper

def B (δ H : ℕ) : ℕ :=
  (15 * δ) ^ 2000000000 * (1 + H) + (15 * δ) ^ 40000000000000000

def sizes (ℓ : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let d := 16 * ℓ
  let r := Nat.choose (ℓ + 10) 6
  let s := r * (r + 2 * ℓ + d ^ 2 + 20)
  let w := s + (s + 3) * r * (r + 2) + 4
  (d, r, s, w)

def budget (ℓ : ℕ) : ℕ :=
  let (_, r, _, w) := sizes ℓ
  max (max (max (32 * ℓ ^ 2) (6 * w)) (6 * B r w)) (12 * r * (w + 6 * r + 10))

theorem B_eq (δ H : ℕ) : B δ H = planeBound δ H := by
  have e : (2000000000 : ℕ) = 2 * 10 ^ 9 := by decide
  have f : (40000000000000000 : ℕ) = 4 * 10 ^ 16 := by decide
  exact congrArg₂ (fun i j : ℕ => (15 * δ) ^ i * (1 + H) + (15 * δ) ^ j) e f

theorem sizes_eq (ℓ : ℕ) : sizes ℓ = (D ℓ, R ℓ, L₁ ℓ, W ℓ) := by
  unfold sizes W L₁ R D
  with_reducible rfl

theorem budget_eq (ℓ : ℕ) : budget ℓ = heightBudget ℓ := by
  rw [budget, sizes_eq]
  simp only [B_eq, max_assoc]
  unfold heightBudget
  with_reducible rfl

#print axioms B_eq
#print axioms sizes_eq
#print axioms budget_eq

end CuboidHeight.Test.Paper
