import Inputs.Conditional
import Tests.Raw
import Tests.Search

namespace CuboidHeight.Test

open Inputs

theorem raw_of_genus (low : GenusInput) : raw :=
  raw_of_theoremOne (theoremOne_of_genus low)

theorem raw_decision_of_genus (low : GenusInput) :
    hasSolution (reference 6 (10 ^ 21 + 1)) = true ↔
      ∃ a b d p q r c : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < c ∧
        p ^ 2 = b ^ 2 + d ^ 2 ∧ q ^ 2 = a ^ 2 + d ^ 2 ∧
        r ^ 2 = a ^ 2 + b ^ 2 ∧ c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 := by
  rw [reference_eq]
  exact raw_decision (theoremOne_of_genus low)

theorem chain_of_genus (low : GenusInput) (a b d p q r c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hc : 0 < c)
    (hP : p ^ 2 = b ^ 2 + d ^ 2) (hQ : q ^ 2 = a ^ 2 + d ^ 2)
    (hR : r ^ 2 = a ^ 2 + b ^ 2) (hC : c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2)
    (hg : Nat.gcd (Nat.gcd a b) d = 1) :
    Real.log (c : ℝ) ≤ (J : ℝ) ∧ c ≤ 3 ^ J ∧
    3 ^ J ≤ 3 ^ (reference 5 (10 ^ 21) ^ (10 ^ 18)) ∧
    3 ^ (reference 5 (10 ^ 21) ^ (10 ^ 18)) < reference 6 (10 ^ 21 + 1) := by
  have l : L = reference 5 (10 ^ 21) := L_eq.trans (reference_eq _ _).symm
  have u : U = reference 6 (10 ^ 21 + 1) := U_eq.trans (reference_eq _ _).symm
  have H := theoremOne_of_genus low a b d p q r c
    ⟨ha,hb,hd,hp,hq,hr,hc,hP,hQ,hR,hC⟩ hg
  rw [l,u] at H
  exact H

#print axioms critical_estimate
#print axioms propositionNine_of_genus
#print axioms theoremOne_of_genus
#print axioms heightBound_of_genus
#print axioms enumeration_of_genus
#print axioms decision_of_genus
#print axioms raw_of_genus
#print axioms raw_decision_of_genus
#print axioms chain_of_genus

end CuboidHeight.Test
