import Inputs.Direct

/-! Independent client of the proof ZIP, for the full range in Section 3.1.
The conditions on polynomials use the definitions in abc-lean. -/

namespace CuboidHeight.Article
open NumberField Real MvPolynomial

theorem weight (w : Place ℚ) : w.localDegree = 1 := by
  cases w with
  | infinite v => exact IsTotallyReal.mult_eq v
  | finite v =>
    let p := v.asIdeal.under ℤ
    let q : p.primesOver (𝓞 ℚ) := ⟨v.asIdeal, inferInstance, inferInstance⟩
    let f := fun z : p.primesOver (𝓞 ℚ) => z.val.ramificationIdx ℤ * z.val.inertiaDeg ℤ
    have h : f q ≤ ∑ z, f z := Finset.single_le_sum (f := f)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    have hsum : (∑ z, f z) = 1 := (p.sum_ramification_inertia_eq_finrank (𝓞 ℚ)).trans
      ((RingOfIntegers.rank ℚ).trans (Module.finrank_self ℚ))
    have hle : v.asIdeal.inertiaDeg ℤ ≤ 1 :=
      (Nat.le_mul_of_pos_left _ (v.asIdeal.ramificationIdx_pos ℤ)).trans (h.trans_eq hsum)
    have he := v.asIdeal.ramificationIdx_eq_one (𝓞 ℚ)
    have hi := le_antisymm hle (v.asIdeal.inertiaDeg_pos ℤ)
    exact (congrArg₂ (· * ·) he hi).trans (one_mul 1)

theorem average_rat (γ : Place ℚ → ℝ) : placeAverage γ = ∑ᶠ w, γ w := by
  simp only [placeAverage, weight, Nat.cast_one, one_mul, Module.finrank_self, div_one]

/-- A single error function bounds every ordered pair of slots, for all rational
tuples satisfying the size and independence hypotheses in the article. -/
theorem logJacobian {ι : Type} [Fintype ι] (z : ι → ℚ) (p : Fin 2 → ι)
    (A : ℝ) (_nz : ∀ l, z l ≠ 0) (hc : Fintype.card ι ≤ 67) (ha : 0 ≤ A)
    (ht : ∀ i, Height.logHeight₁ (z (p i)) ≤ A)
    (hs : ∀ l, z l ∈ _root_.Size.smallPolyRoots 64 (Set.range (z ∘ p)))
    (hf : ¬ _root_.Size.HasRelationOfSize L (z ∘ p)) :
    ∃ v : Fin 2 → ι → ℚ,
      (∀ b (P : MvPolynomial ι ℤ), _root_.Size.PolySizeLE 64 P → aeval z P = 0 →
        derivAlong z (v b) P = 0) ∧
      (∀ b i, v b (p i) = if b = i then 1 else 0) ∧
      ∃ γ : Place ℚ → ℝ, Function.HasFiniteSupport γ ∧
      (∑ᶠ w, γ w) ≤ (A + (L : ℝ)) / 64 ∧
      ∀ (w : Place ℚ) (l : Fin 2 → ι) (μ : ℝ), 0 ≤ μ →
        (∀ j, |log (w.abs (z (l j)))| ≤ μ) →
        w.abs (Matrix.of fun b j => v b (l j) / z (l j)).det ≤ exp (γ w + μ) := by
  have heights : ∀ i, absLogHeight₁ (z (p i)) ≤ A := by
    simpa [absLogHeight₁_eq_logHeight₁_div_finrank] using ht
  obtain ⟨v, tangent, dual, γ, finite, average, localBound⟩ :=
    Vojta.exists_logJacobiansLE_of_not_hasSmallRelation ℚ ℚ
      (a := 3) (B := 64) (E := L) (c := p) (x := z)
      hs (by simp) (by decide) hc Jacobian.enough
      (fun h => hf (_root_.Size.hasSmallRelation_empty_iff.mp h)) ha heights
  refine ⟨v, fun b => _root_.Size.mem_relationTangentSpace.mp (tangent b), dual,
    γ, finite, ?_, fun w l _ hμ hj => (localBound l w).le_of_abs_log_le hμ hj⟩
  simpa only [sub_self, zero_add, degreeDiscrError_rat, mul_one, Nat.cast_ofNat,
    average_rat] using average

#print axioms weight
#print axioms average_rat
#print axioms logJacobian

end CuboidHeight.Article
