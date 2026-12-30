import Inputs.Conditional
import Inputs.Complex

open CuboidHeight CuboidHeight.Comparison

#print axioms Curve.Divisor.deg_add_one_sub_genus_le_ell
#print axioms Curve.Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg
#print axioms Curve.exists_isConstantExtension
#print axioms Curve.IsConstantExtension.genus_eq
#print axioms CuboidCurves.Coordinates.rat_no_square_two
#print axioms CuboidCurves.Coordinates.rat_no_square_neg_one
#print axioms CuboidCurves.Coordinates.no_nondegenerate_rat_point_on_classified_locus
#print axioms places
#print axioms degree_places
#print axioms degree_divisors
#print axioms sections_divisors
#print axioms ell_divisors
#print axioms defect_le
#print axioms large_defect
#print axioms genus_le
#print axioms genus_eq
#print axioms index_surjective
#print axioms equations
#print axioms exceptional_eval
#print axioms strict_rational
#print axioms exceptional_generic
#print axioms genusInput_of_complex

theorem CuboidHeight.Test.chain_of_complex (low : ComplexInput) : TheoremOne :=
  theoremOne_of_genus (genusInput_of_complex low)

#print axioms CuboidHeight.Test.chain_of_complex
