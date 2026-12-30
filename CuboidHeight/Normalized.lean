import CuboidHeight.Local
import CuboidHeight.ChartPositive

/-! Passing between integral cuboids and the affine chart r = 1.
The two distinguished parameters cost at most log 2 extra. -/

noncomputable section
namespace CuboidHeight.Jacobian

open Height Real

variable {s : Slot → ℚ} {a b d p q r c : ℕ}

def normalized (a b d p q r c : ℕ) : Slot → ℚ :=
  (r : ℚ)⁻¹ • (Int.cast ∘ coords a b d p q r c : Slot → ℚ)

theorem scale_eqns {K : Type} [Field K] {t : Slot → K} (h : Chart.Equations t) (z : K) :
    Chart.Equations (z • t) := by
  constructor <;>
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, h.faceP, h.faceQ, h.faceR, h.body, mul_add]

theorem onChart_of_cuboid (h : IsCuboid a b d p q r c) : OnChart (normalized a b d p q r c) := by
  have hr : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.hr.ne'
  exact ⟨scale_eqns (Chart.equations_rat h) _,
    fun i => mul_ne_zero (inv_ne_zero hr) (h.strict i), by simp [normalized, coords, hr]⟩

theorem normalized_params (h : IsCuboid a b d p q r c) :
    values (normalized a b d p q r c) ∘ params = xy a d r := by
  rw [(onChart_of_cuboid h).param_values]
  simp [normalized, xy, coords, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem normalized_height (h : IsCuboid a b d p q r c) (hg : Primitive a b d) :
    logHeight (normalized a b d p q r c) = log c := by
  have hr : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.hr.ne'
  rw [normalized, logHeight_smul_eq_logHeight _ (inv_ne_zero hr), h.projective_height hg]

theorem pair_le (s : Slot → ℚ) (i j : Slot) :
    logHeight₁ (s i / s j) ≤ logHeight s := by
  have h : ![s i,s j] = s ∘ ![i,j] := by funext t; fin_cases t <;> rfl
  rw [logHeight₁_div_eq_logHeight, h]
  exact logHeight_comp_le _ _

theorem OnChart.param_le (hs : OnChart s) (i : Fin 2) :
    logHeight₁ (values s (params i)) ≤ logHeight s + log 2 := by
  have e (j : Slot) : logHeight₁ (s j) ≤ logHeight s := by
    simpa [hs.normal] using pair_le s j 5
  change logHeight₁ ((values s ∘ params) i) ≤ _
  rw [hs.param_values]
  fin_cases i
  · exact (e 0).trans (le_add_of_nonneg_right (log_nonneg (by norm_num)))
  · change logHeight₁ (2 * s 2) ≤ _
    rw [add_comm]
    apply (logHeight₁_mul_le _ _).trans
    exact add_le_add (by simpa using (Rat.logHeight₁_natCast 2).le) (e 2)

/-- Simplify the output of the Jacobian inequality before specializing
the symbolic variable l to the tower. -/
theorem jacobian_bound {l : ℕ} {x : ℝ} (hl : 1 ≤ l)
    (h : x ≤ (x + log 2 + l) / 64) : x ≤ ((32 * l ^ 2 : ℕ) : ℝ) := by
  have le : (1 : ℝ) ≤ l := by exact_mod_cast hl
  push_cast
  nlinarith [Real.log_two_lt_d9]

end CuboidHeight.Jacobian
