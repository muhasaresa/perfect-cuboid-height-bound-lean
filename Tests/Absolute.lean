import Inputs.Absolute

open CuboidHeight CuboidHeight.Elimination

#print axioms Chosen.positive
#print axioms Chosen.absolute
#print axioms Regular.bound
#print axioms regular_of_critical
#print axioms main_of_critical
#print axioms decision_of_critical

example : Inputs.GenusInput → CriticalEstimate → TheoremOne := main_of_critical

example : Inputs.GenusInput → CriticalEstimate →
    (hasSolution U = true ↔ ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c) := decision_of_critical
