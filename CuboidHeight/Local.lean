import CuboidHeight.Speeds

/-! The local inequality. The absolute value may be archimedean or
nonarchimedean. The determinant argument uses only multiplicativity. -/

noncomputable section
namespace CuboidHeight.Jacobian

open Real

def prefactor (s : Slot → ℚ) := s 0 * s 2 / 2

variable {s : Slot → ℚ} {v : Fin 2 → Index → ℚ}

theorem OnChart.prefactor_ne (hs : OnChart s) : prefactor s ≠ 0 :=
  div_ne_zero (mul_ne_zero (hs.nz 0) (hs.nz 2)) (by norm_num)

theorem Moving.abs_det (hv : Moving s v) (hs : OnChart s) (w : AbsoluteValue ℚ ℝ)
    {i j k : Slot} (hk : minor i j k = 1 ∨ minor i j k = -1) :
    w (jac s v (ratios i j k)) =
      w (prefactor s) / (w (s i) * w (s j) * w (s k)) ^ 2 := by
  have hu : w (minor i j k : ℚ) = 1 := by
    rcases hk with h | h <;> simp [h]
  rw [hv.det hs, map_div₀, map_mul, hu, one_mul, map_pow, map_mul, map_mul]
  rfl

theorem Moving.local_le (hv : Moving s v) (hs : OnChart s) (w : AbsoluteValue ℚ ℝ)
    {γ : ℝ} (upper : ∀ (I : Fin 2 → Index) (μ : ℝ), 0 ≤ μ →
      (∀ t, |log (w (values s (I t)))| ≤ μ) → w (jac s v I) ≤ exp (γ + μ)) :
    log (⨆ i, w (s i)) + log (w (prefactor s)) ≤ γ + ∑ i, log (w (s i)) := by
  let l := fun i => log (w (s i))
  obtain ⟨i,j,k,unit,hij,hjk,hsel⟩ := select l
  have hlog (a b : Slot) : log (w (values s (some (a,b)))) = l a - l b := by
    rw [values, map_div₀, Real.log_div (w.ne_zero (hs.nz a)) (w.ne_zero (hs.nz b))]
  have hratio : ∀ t, |log (w (values s (ratios i j k t)))| ≤ l k - l i := by
    intro t
    fin_cases t
    · change |log (w (values s (some (i,k))))| ≤ _
      rw [hlog, abs_le]
      constructor <;> linarith
    · change |log (w (values s (some (j,k))))| ≤ _
      rw [hlog, abs_le]
      constructor <;> linarith
  have h := upper (ratios i j k) (l k - l i) (sub_nonneg.mpr (hij.trans hjk)) hratio
  rw [hv.abs_det hs w unit] at h
  have hp := w.pos hs.prefactor_ne
  have hi := w.pos (hs.nz i)
  have hj := w.pos (hs.nz j)
  have hk := w.pos (hs.nz k)
  rw [← log_le_iff_le_exp (by positivity), Real.log_div hp.ne' (by positivity), log_pow,
      log_mul (by positivity) hk.ne', log_mul hi.ne' hj.ne', Nat.cast_ofNat] at h
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => w (s i)) Finset.univ_nonempty
  have he : (⨆ i, w (s i)) = w (s m) :=
    le_antisymm (ciSup_le fun i => hm i (Finset.mem_univ _)) (Finite.le_ciSup (fun i => w (s i)) m)
  rw [he]
  change l m + log (w (prefactor s)) ≤ γ + ∑ i, l i
  change log (w (prefactor s)) - 2 * (l i + l j + l k) ≤ γ + (l k - l i) at h
  linarith [hsel m]

end CuboidHeight.Jacobian
