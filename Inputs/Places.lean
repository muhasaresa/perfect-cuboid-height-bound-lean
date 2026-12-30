import Inputs.Exceptional

/-! The factor of two in §5, simultaneously for every place over every
number field, in the conventions of VojtaConjecture.Statement. -/

noncomputable section
namespace CuboidHeight.Inputs

open VojtaConjecture.Arithmetic.CompleteVarieties
open VojtaConjecture.Arithmetic.TowerBounds
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem norm_one (w : Place F) : w.norm 1 = 1 := by
  cases w <;> simp [Place.norm]

theorem norm_mul (w : Place F) (x y : F) : w.norm (x * y) = w.norm x * w.norm y := by
  cases w <;> simp [Place.norm, mul_pow]

theorem norm_pos (w : Place F) {x : F} (hx : x ≠ 0) : 0 < w.norm x := by
  cases w with
  | inl v => exact pow_pos (InfinitePlace.pos_iff.mpr hx) _
  | inr v => exact FinitePlace.pos_iff.mpr hx

theorem norm_nat_pos (w : Place F) (n : ℕ+) : 0 < w.norm ((n : ℕ) : F) :=
  norm_pos w (Nat.cast_ne_zero.mpr n.property.ne')

theorem one_le_bound (w : Place F) (n : ℕ+) : 1 ≤ w.bound n := by
  rcases le_total 1 (w.norm ((n : ℕ) : F)) with h | h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right ((one_le_inv₀ (norm_nat_pos w n)).mpr h)

theorem infinite_bound (v : InfinitePlace F) (n : ℕ+) :
    Place.bound (.inl v) n = Place.norm (.inl v) ((n : ℕ) : F) := by
  have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.property
  have h : 1 ≤ Place.norm (.inl v) ((n : ℕ) : F) := by
    rw [Place.norm, InfinitePlace.map_natCast]
    exact one_le_pow₀ hn
  exact max_eq_left ((inv_le_one_of_one_le₀ h).trans h)

theorem finite_bound (v : FinitePlace F) (n : ℕ+) :
    Place.bound (.inr v) n = (Place.norm (.inr v) ((n : ℕ) : F))⁻¹ := by
  have h : Place.norm (.inr v) ((n : ℕ) : F) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (map_zero_le v 1) (map_one v) v.add_le
  exact max_eq_right (h.trans ((one_le_inv₀ (norm_nat_pos _ n)).mpr h))

theorem bound_mul (w : Place F) (m n : ℕ+) :
    w.bound (m * n) = w.bound m * w.bound n := by
  have he : w.norm ((((m * n : ℕ+) : ℕ)) : F) =
      w.norm ((m : ℕ) : F) * w.norm ((n : ℕ) : F) := by
    change w.norm (((m : ℕ) * (n : ℕ) : ℕ) : F) = _
    rw [Nat.cast_mul, norm_mul]
  cases w with
  | inl v => rw [infinite_bound, infinite_bound, infinite_bound, he]
  | inr v => rw [finite_bound, finite_bound, finite_bound, he, mul_inv]

theorem bound_of_twice (w : Place F) (M : ℕ+) (z : F) (h : w.norm (2*z) ≤ w.bound M) :
    w.norm z ≤ w.bound (2*M) := by
  have hp := norm_nat_pos w 2
  change 0 < w.norm (2 : F) at hp
  rw [bound_mul]
  calc
    _ = (w.norm (2 : F))⁻¹ * w.norm (2*z) := by
      rw [norm_mul, inv_mul_cancel_left₀ hp.ne']
    _ ≤ (w.norm (2 : F))⁻¹ * w.bound M := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (one_le_bound w M))

/-- Coordinates in the row with denominator h, expressed as z_j * k,
where z_j = s_j/c and k = c/h. -/
def RowControl {s : ℕ} (z : Fin 7 → F) (k : F) (t : Fin s → F) : Prop :=
  (∃ j, z j * k = 1) ∧ ∀ j, z j * k = 1 ∨
    (∃ i, z j * k = t i) ∨ ∃ i, 2 * (z j * k) = t i

def localLog (w : Place F) (z : Fin 7 → F) : ℝ := Real.log (⨆ j, w.norm (z j))

theorem local_modulus {s : ℕ} (w : Place F) (M : ℕ+) {z : Fin 7 → F} {k : F} {t : Fin s → F}
    (row : RowControl z k t) (h : ∀ i, w.norm (t i) ≤ w.bound M) :
    |localLog w z + Real.log (w.norm k)| ≤ Real.log (w.bound (2*M)) := by
  obtain ⟨⟨i,hi⟩,control⟩ := row
  have hkn : k ≠ 0 := by intro hk; simp [hk] at hi
  have hz : z i ≠ 0 := by intro hz; simp [hz] at hi
  have hkp := norm_pos w hkn
  let m := ⨆ j, w.norm (z j)
  have him : w.norm (z i) ≤ m := Finite.le_ciSup (fun j => w.norm (z j)) i
  have hm : 0 < m := (norm_pos w hz).trans_le him
  have low : 1 ≤ m * w.norm k := by
    have hiw := mul_le_mul_of_nonneg_right him hkp.le
    rwa [← norm_mul, hi, norm_one] at hiw
  have high : m * w.norm k ≤ w.bound (2*M) := by
    obtain ⟨j,hj⟩ := Finite.exists_max fun j => w.norm (z j)
    refine (mul_le_mul_of_nonneg_right (ciSup_le hj) hkp.le).trans ?_
    rw [← norm_mul]
    rcases control j with h1 | ⟨l,hl⟩ | ⟨l,hl⟩
    · rw [h1, norm_one]; exact one_le_bound _ _
    · rw [hl, bound_mul]
      exact (h l).trans (le_mul_of_one_le_left (zero_le_one.trans (one_le_bound w M))
        (one_le_bound w 2))
    · exact bound_of_twice w M _ (hl.symm ▸ h l)
  change |Real.log m + Real.log (w.norm k)| ≤ _
  rw [← Real.log_mul hm.ne' hkp.ne', abs_of_nonneg (Real.log_nonneg low)]
  exact Real.log_le_log (mul_pos hm hkp) high

end CuboidHeight.Inputs
