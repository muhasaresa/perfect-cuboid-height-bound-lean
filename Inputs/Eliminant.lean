import Inputs.Chosen
import CuboidHeight.Eliminate

/-! The bounded eliminant and the factor vanishing at the generic image.
Specialization applies to that same factor at the given rational point. -/

noncomputable section
namespace CuboidHeight.Elimination

open MvPolynomial

variable {K : Type} [Field K] [Algebra Inputs.Qbar K] [CharZero K]
  {l : ℕ} {σ : Order} {t u : ℚ} {v : Fin 4 → ℚ} {H : Flat ℤ}

theorem Chosen.equation (p : Chosen K l σ t u v H) (hr : Regular l t u H) (hl : 1000 ≤ l) :
    ∃ F : Flat ℤ, F ≠ 0 ∧ Size F (projectionDegree l) (2 ^ L₁ l) ∧
      aeval ![p.x,lin p.c p.y p.w] F = 0 ∧ aeval ![t,lin p.c u v] F = 0 := by
  obtain ⟨F,hn,hs,hz⟩ := hr.eliminate hl p.zero p.eqns p.le
  exact ⟨F,hn,hs,hz,p.specialize F hz⟩

theorem Chosen.factor (p : Chosen K l σ t u v H) (hr : Regular l t u H) (hl : 1000 ≤ l) :
    ∃ F f : Flat ℤ, F ≠ 0 ∧ Size F (projectionDegree l) (2 ^ L₁ l) ∧
      Irreducible f ∧ f ∣ F ∧ f.totalDegree ≤ projectionDegree l ∧
      aeval ![p.x,lin p.c p.y p.w] f = 0 ∧ aeval ![t,lin p.c u v] f = 0 := by
  obtain ⟨F,hn,hs,hz,_⟩ := p.equation hr hl
  obtain ⟨f,hi,hd,he⟩ := factor_zero (aeval ![p.x,lin p.c p.y p.w]) hn hz
  exact ⟨F,f,hn,hs,hi,hd,(totalDegree_le_of_dvd_of_isDomain hd hn).trans hs.1,
    he,p.specialize f he⟩

end CuboidHeight.Elimination
