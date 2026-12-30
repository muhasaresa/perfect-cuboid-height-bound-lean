import Inputs.Verified
import Inputs.Eliminant
import CuboidHeight.RationalFactor

/-! The absolute component of the projected plane curve and the two
remaining inputs for the height bound. Mordell applies to the affine
image itself, independently of singularities at that image. -/

noncomputable section
namespace CuboidHeight.Elimination

open Inputs MvPolynomial

variable {K : Type} [Field K] [Algebra Qbar K] [CharZero K]
  {l : ℕ} {σ : Order} {t u : ℚ} {v : Fin 4 → ℚ} {H : Flat ℤ}

theorem Chosen.positive (p : Chosen K l σ t u v H) {f : Flat ℤ} (hi : Irreducible f)
    (hz : aeval ![p.x, lin p.c p.y p.w] f = 0) : (iter ℤ f).natDegree ≠ 0 := by
  have h : Transcendental ℤ p.x :=
    p.free.restrictScalars (algebraMap ℤ Qbar).injective_int
  have n := (map_ne_zero_iff _ (iter ℤ).injective).mpr hi.ne_zero
  rw [← eval_iter] at hz
  exact (Polynomial.natDegree_pos_of_eval₂_root n _ hz
    (fun _ e => (map_eq_zero_iff _ (transcendental_iff_injective.mp h)).mp e)).ne'

theorem Chosen.absolute (p : Chosen K l σ t u v H) (low : GenusInput)
    {f : Flat ℤ} (hf : Factor l t (lin p.c u v) f)
    (hg : aeval ![p.x, lin p.c p.y p.w] f = 0)
    (ha : Irreducible (MvPolynomial.map toBar (overQ f))) :
    Height.logHeight₁ t ≤ (planeBound (projectionDegree l) (W l) : ℝ) := by
  have model := p.model _ ha ((eval_overQ _ _).trans hg) low
  have bound := verified_plane (projectionDegree l) (W l) (overQ f)
    ((MvPolynomial.totalDegree_map_le _ _).trans hf.degree) model
    (height_of_coeff hf.coeff) t (lin p.c u v) ((eval_overQ_rat _ _).trans hf.zero)
  exact (le_max_left _ _).trans bound

def CriticalEstimate : Prop :=
  ∀ (l : ℕ) (t v : ℚ) (f : Flat ℤ), Factor l t v f → (iter ℤ f).natDegree ≠ 0 →
    ¬Irreducible (MvPolynomial.map toBar (overQ f)) →
    Height.logHeight₁ t ≤ ((2 * projectionDegree l * (W l + 6 * projectionDegree l + 10) : ℕ) : ℝ)

theorem Regular.bound (hr : Regular l t u H) (hl : 1000 ≤ l)
    (hm : Cover.Meets (![t,u] ∘ σ) v)
    (hs : Chart.Strict (Cover.lift (![t,u] ∘ σ) v))
    (low : GenusInput) (crit : CriticalEstimate) :
    Height.logHeight₁ t ≤ (chartBudget l : ℝ) := by
  obtain ⟨K,_,_,_,⟨p⟩⟩ := hr.choose hm hs
  obtain ⟨F,f,hn,hsz,hi,hd,_,hg,hq⟩ := p.factor hr hl
  have hf := factor_of_dvd hl hn hsz hi hd hq
  by_cases ha : Irreducible (MvPolynomial.map toBar (overQ f))
  · exact (p.absolute low hf hg ha).trans
      (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (crit _ _ _ _ hf (p.positive hi hg) ha).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))

theorem regular_of_critical (low : GenusInput) (crit : CriticalEstimate) :
    RegularEstimate := by
  intro σ t u v hm hs H hr
  have hl : 1000 ≤ L := (by norm_num : 1000 ≤ 10 ^ 21).trans (le_T 5 _)
  exact hr.bound hl hm hs low crit

theorem main_of_critical (low : GenusInput) (crit : CriticalEstimate) : TheoremOne :=
  theoremOne_of_estimates verified_surface (curve_of_regular (regular_of_critical low crit))

theorem decision_of_critical (low : GenusInput) (crit : CriticalEstimate) :
    hasSolution U = true ↔ ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c :=
  decide_of_height_bound (main_of_critical low crit).heightBound

end CuboidHeight.Elimination
