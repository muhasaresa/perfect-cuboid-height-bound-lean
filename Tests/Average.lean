import Inputs.Direct

open CuboidHeight.Jacobian

#print axioms OnChart.base_params
#print axioms OnChart.small_square
#print axioms OnChart.small
#print axioms cut_iff_relation
#print axioms squareEq_size
#print axioms quotientEq_size
#print axioms OnChart.square_zero
#print axioms OnChart.quotient_zero
#print axioms OnChart.moving
#print axioms Moving.average_le
#print axioms OnChart.average_le
#print axioms Size.mem_relationTangentSpace
#print axioms Vojta.LEUpToSimplePole.le_of_abs_log_le
#print axioms NumberField.placeAverage_log_abs
#print axioms NumberField.absLogHeight_eq_placeAverage
#print axioms Vojta.inequalityConstant_le_tower
#print axioms tower_eq
#print axioms enough
#print axioms index_count
#print axioms abs_height
#print axioms normalized_le
#print axioms surface_of_vectors
#print axioms Vojta.exists_logJacobiansLE_of_not_hasSmallRelation
#print axioms vectors
#print axioms surface
#print axioms main_of_curve
#print axioms main_of_cover
#print axioms decision_of_cover

open MvPolynomial CuboidHeight

example (a b d p q r c : ℕ) (h : IsCuboid a b d p q r c) (hg : Primitive a b d) :
    Real.log c ≤ ((32 * L ^ 2 : ℕ) : ℝ) ∨
      ∃ H : MvPolynomial (Fin 2) ℤ, H ≠ 0 ∧ H.totalDegree ≤ L ∧
        (∑ m ∈ H.support, (H.coeff m).natAbs) ≤ 2 ^ L ∧
        aeval ![(a:ℚ) / r, 2 * (d:ℚ) / r] H = 0 := by
  rcases surface _ _ _ _ _ _ _ h hg with he | ⟨H,hn,⟨hd,hs⟩,hz⟩
  · exact .inl he
  · exact .inr ⟨H,hn,hd,hs,hz⟩
