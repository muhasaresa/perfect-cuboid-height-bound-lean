import CuboidHeight.Fibres

/-! Sarsam §6, Proposition 9 on the whole strict rational locus.
There is no choice of signs, integral representative or component.
At a strict point r is a unit, so the homogeneous and affine equations
of the cut have identical vanishing loci. -/

noncomputable section
namespace CuboidHeight

open Chart MvPolynomial Height

def RationalCurveEstimate : Prop :=
  ∀ s : Fin 7 → ℚ, Equations s → Strict s →
    ∀ H : Bivar, H ≠ 0 → bounded L H → aeval (base s) H = 0 →
    ∀ i : Fin 6, logHeight₁ (s i.castSucc / s 6) ≤ (ratioBudget L : ℝ)

theorem Chart.Strict.cut_iff {s : Fin 7 → ℚ} (hs : Strict s) (H : Bivar) :
    s 5 ^ H.totalDegree * aeval (base s) H = 0 ↔ aeval (base s) H = 0 :=
  mul_eq_zero.trans (or_iff_right (pow_ne_zero _ (hs 5)))

theorem rational_curve_of_cover (he : Cover.Estimate) : RationalCurveEstimate := by
  intro s eq hs H hn hb hz i
  let t := (s 5)⁻¹ • s
  have ht : Jacobian.OnChart t :=
    ⟨Jacobian.scale_eqns eq _, fun j => mul_ne_zero (inv_ne_zero (hs 5)) (hs j),
      inv_mul_cancel₀ (hs 5)⟩
  have hbase : base t = base s := by
    unfold base
    rw [ht.normal, div_one, div_one]
    simp [t,div_eq_mul_inv,mul_comm,mul_assoc]
  have hm := Cover.meets_of_equations ht.toEquations ht.normal
  have ha : Strict (Cover.lift (base t) (Cover.extra t)) := by
    rw [Cover.lift_surj ht.normal]
    exact ht.nz
  have hp := he _ _ hm ha H hn hb (by rwa [hbase])
  have params : Jacobian.values t ∘ Jacobian.params = base t := by
    rw [ht.param_values, base, ht.normal, div_one, div_one]
  have key := ht.ratio_le (B := (chartBudget L : ℝ)) (by exact_mod_cast chartBudget_pos L)
    (by rw [params]; exact hp) i
  have same : t i.castSucc / t 6 = s i.castSucc / s 6 :=
    mul_div_mul_left _ _ (inv_ne_zero (hs 5))
  rw [same] at key
  apply key.trans
  have hl : 1000 ≤ L := (by norm_num : 1000 ≤ 10 ^ 21).trans (le_T 5 _)
  exact_mod_cast eight_chartBudget hl

end CuboidHeight
