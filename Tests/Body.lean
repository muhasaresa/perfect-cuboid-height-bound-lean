import CuboidHeight.BodyDecision

open CuboidHeight
open CuboidHeight.ByBody

#print axioms before_break
#print axioms z_exact
#print axioms restore
#print axioms probe_complete
#print axioms probe_sound
#print axioms keep_of_valid
#print axioms count_enumerate
#print axioms mem_enumerate
#print axioms enumerate_nodup
#print axioms enumerate_perm
#print axioms first_eq_head
#print axioms decideAt_eq
#print axioms decideAt_iff
#print axioms enumerate_of_cover
#print axioms decideAt_of_cover

-- A negative integer remainder is truncated. The loop breaks before probe.
example : z 5 4 4 = 0 ∧ keep 5 4 4 = false := by decide +kernel
-- Equality is retained. The three required face squares still fail.
example : z 3 1 2 = 4 ∧ keep 3 1 2 = true ∧ probe 3 1 2 = none := by decide +kernel
-- The scaled triple (2,4,4) fails the gcd test.
example : z 6 2 4 = 16 ∧ keep 6 2 4 = true ∧ probe 6 2 4 = none := by decide +kernel
-- A nonsquare remainder fails the test on d.
example : z 4 1 1 = 14 ∧ probe 4 1 1 = none := by decide +kernel
-- The arithmetic subroutine alone accepts a zero edge. The loops start at
-- one, so this also exercises a successful probe without a positive cuboid.
example : probe 5 0 3 = some ⟨0,3,4,5,4,3,5⟩ := by decide +kernel
example (u : ℕ) : (⟨0,3,4,5,4,3,5⟩ : Candidate) ∉ ByBody.enumerate u := by
  intro h
  exact (Nat.lt_irrefl 0) ((mem_enumerate _ u).mp h).2.2.2.2.ha

example : ByBody.enumerate 0 = [] := by decide +kernel
example : first? 1 = none := by decide +kernel
example : decideAt 3 = false := by decide +kernel

-- Small execution checks. No decision at either of the theorem's cutoffs.
#eval ([0,1,2,3,5,10,20,32] : List ℕ).map fun u =>
  (u, (ByBody.enumerate u).length, first? u, decideAt u == hasSolution u)
