import CuboidHeight.Bivariate
import CuboidHeight.Cover

/-! Either distinguished coordinate may be taken as T. If the leading
coefficient in U vanishes, T is already a small rational root. This
also treats the case when the whole specialization in U is zero. -/

noncomputable section
namespace CuboidHeight

open MvPolynomial

theorem Size.rename {σ τ : Type} {P : MvPolynomial σ ℤ} {d w : ℕ} (h : Size P d w)
    (f : σ → τ) : Size (rename f P) d w := by
  refine ⟨(totalDegree_rename_le f P).trans h.1, le_trans ?_ h.2⟩
  conv_lhs => rw [P.as_sum, map_sum]
  exact (normOne_sum _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [rename_monomial, normOne_monomial])

theorem le_W {l : ℕ} (hl : 1000 ≤ l) : l ≤ W l := by
  have hr := projection_degree_le hl
  have le : l ≤ R l := by
    refine le_trans ?_ hr
    have k : l ≤ l ^ 2 := Nat.le_self_pow (by decide) _
    unfold projectionDegree
    omega
  have h₁ : R l ≤ L₁ l := by
    unfold L₁
    exact Nat.le_mul_of_pos_right _ (by omega)
  unfold W
  omega

namespace Elimination

abbrev Order := Equiv.Perm (Fin 2)

/-- A cut with positive degree in the second variable that does not drop
degree over the rational point. The order of the two variables is fixed. -/
structure Regular (l : ℕ) (t u : ℚ) (H : Flat ℤ) : Prop where
  ne : H ≠ 0
  size : Size H l (2 ^ l)
  zero : aeval ![t,u] H = 0
  degree : 0 < (iter ℤ H).natDegree
  good : Polynomial.aeval t (iter ℤ H).leadingCoeff ≠ 0

theorem leading_bound {H : Flat ℤ} {l : ℕ} (hn : H ≠ 0) (hw : normOne H ≤ 2 ^ l)
    {t : ℚ} (hz : Polynomial.aeval t (iter ℤ H).leadingCoeff = 0) :
    Height.logHeight₁ t ≤ (l : ℝ) := by
  have hi : iter ℤ H ≠ 0 := (map_ne_zero_iff _ (iter ℤ).injective).mpr hn
  apply root_height (Polynomial.leadingCoeff_ne_zero.mpr hi) _ hz
  intro j
  rw [Polynomial.leadingCoeff, coeff_iter]
  exact (coeff_le_normOne _ _).trans hw

theorem fibre_cases {H : Flat ℤ} {l : ℕ} {t u : ℚ} (hn : H ≠ 0)
    (hs : Size H l (2 ^ l)) (hz : aeval ![t,u] H = 0) :
    Height.logHeight₁ t ≤ (l : ℝ) ∨ Regular l t u H := by
  by_cases h : Polynomial.aeval t (iter ℤ H).leadingCoeff = 0
  · exact .inl (leading_bound hn hs.2 h)
  refine .inr ⟨hn,hs,hz,?_,h⟩
  apply Nat.pos_of_ne_zero
  intro he
  rw [← eval_iter, Polynomial.eq_C_of_natDegree_eq_zero he, Polynomial.eval₂_C] at hz
  apply h
  rw [Polynomial.leadingCoeff,he]
  exact hz

def RegularEstimate : Prop :=
  ∀ (σ : Order) (t u : ℚ) (w : Fin 4 → ℚ),
    Cover.Meets (![t,u] ∘ σ) w → Chart.Strict (Cover.lift (![t,u] ∘ σ) w) →
    ∀ H, Regular L t u H → Height.logHeight₁ t ≤ (chartBudget L : ℝ)

theorem cover_of_regular (reg : RegularEstimate) : Cover.Estimate := by
  intro z w hm hs H hn hb hz i
  let σ : Order := Equiv.swap i 0
  let u := z (σ.symm 1)
  have he : ![z i,u] ∘ σ = z := by
    have hv : ![z i,u] = z ∘ σ.symm := by
      funext j
      fin_cases j
      · simp [σ]
      · rfl
    rw [hv, Function.comp_assoc]
    simp
  have HA : Size H L (2 ^ L) := hb
  have hf : rename σ H ≠ 0 := (map_ne_zero_iff _ (rename_injective σ σ.injective)).mpr hn
  have hv : aeval ![z i,u] (rename σ H) = 0 := by rw [aeval_rename, he, hz]
  rcases fibre_cases hf (HA.rename σ) hv with h | h
  · have hl : 1000 ≤ L := (by norm_num : 1000 ≤ 10 ^ 21).trans (le_T 5 _)
    have k : L ≤ chartBudget L := (le_W hl).trans (le_max_left _ _)
    exact h.trans (Nat.cast_le.mpr k)
  · exact reg σ (z i) u w (by rwa [he]) (by rwa [he]) _ h

theorem curve_of_regular (reg : RegularEstimate) : CurveEstimate :=
  Cover.curve_of_cover (cover_of_regular reg)

end Elimination
end CuboidHeight
