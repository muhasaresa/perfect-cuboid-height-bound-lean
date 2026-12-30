import CuboidHeight

open CuboidHeight

#print axioms IsCuboid.diagonal_dvd
#print axioms IsCuboid.scale
#print axioms IsCuboid.divide
#print axioms IsCuboid.normalize
#print axioms Primitive.dvd_of_edges
#print axioms IsCuboid.strict
#print axioms Primitive.gcd_coords
#print axioms IsCuboid.max_coords
#print axioms IsCuboid.projective_height
#print axioms den_dvd_body
#print axioms body_dvd_mul_of_den_dvd
#print axioms Primitive.den_lcm
#print axioms log_den_le
#print axioms Primitive.six_ratios
#print axioms surface_of_outside
#print axioms budget_eq
#print axioms height_of_ratios
#print axioms log_bound_of_estimates
#print axioms theoremOne_of_estimates

-- No edge need be individually coprime to the trial denominator.
example : (Finset.univ.lcm fun i => (ratios 6 10 15 30 30 30 30 i).den) = 30 :=
  Primitive.den_lcm (by unfold Primitive; decide) (by decide) _ _ _

example : (ratios 6 10 15 30 30 30 30 0).den = 5 := by decide +kernel
example : (ratios 6 10 15 30 30 30 30 1).den = 3 := by decide +kernel
example : (ratios 6 10 15 30 30 30 30 2).den = 2 := by decide +kernel
