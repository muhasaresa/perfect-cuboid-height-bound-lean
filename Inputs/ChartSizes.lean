import Inputs.Surface
import CuboidHeight.ChartData

/-! Size-nine witnesses for all of the functions used in §4, stated
against the AAC predicate without a change of polynomial coordinates. -/

noncomputable section
namespace CuboidHeight.Inputs

open VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm
open CuboidHeight.Chart MvPolynomial

variable {K : Type} [Field K] {s : Fin 7 → K} {w : Fin 3 → K}

private theorem relation_size {v : K} {d t : ℕ} (f : Poly) (nz : f ≠ 0)
    (size : Size f d t) (hd : d ≤ 9) (ht : t ≤ 512)
    (h : aeval (vals s v) f = 0) : AlgOfSize 9 (base s) v :=
  ⟨f, nz, size.bounded_of_le hd ht, h⟩

theorem base_zero_size (s : Fin 7 → K) : AlgOfSize 9 (base s) (base s 0) := by
  apply relation_size _ x_ne (size_z.sub size_x) (by decide) (by decide)
  simp [x,z,vals]

theorem base_one_size (s : Fin 7 → K) : AlgOfSize 9 (base s) (base s 1) := by
  apply relation_size _ y_ne (size_z.sub size_y) (by decide) (by decide)
  simp [y,z,vals]

theorem one_size (s : Fin 7 → K) : AlgOfSize 9 (base s) 1 := by
  apply relation_size _ Chart.one_ne (size_z.sub Size.one) (by decide) (by decide)
  simp [z,vals]

theorem ratio_size (h : Equations s) (hs : Strict s) (j k : Fin 7) :
    AlgOfSize 9 (base s) (s j / s k) :=
  relation_size _ (ratio_ne j k) (size_ratio j k) (by decide) (by decide)
    (h.ratio_zero (hs 5) j k (hs k))

theorem phi_size (h : Equations s) (hs : Strict s) : AlgOfSize 9 (base s) (phi s) :=
  relation_size _ form_ne size_form (by decide) (by decide) (h.form_zero hs)

theorem parameter_size [CharZero K] (h : Equations s) (hs : Strict s) (i : Fin 3) (v : K)
    (hw : Relation s i v) : AlgOfSize 9 (base s) v := by
  have hzero := h.row_zero (hs 5) i v hw
  fin_cases i
  · exact relation_size _ rowR_ne size_R (by decide) (by decide) hzero
  · exact relation_size _ rowQ_ne size_Q (by decide) (by decide) hzero
  · exact relation_size _ rowP_ne size_P (by decide) (by decide) hzero

theorem generator_size [CharZero K] (h : Equations s) (hs : Strict s)
    (hw : ∀ i, Relation s i (w i)) (i : Fin 3) (j : Fin 7) :
    AlgOfSize 9 (base s) (generators s w i j) := by
  have rat := ratio_size h hs
  have par (k : Fin 3) := parameter_size h hs k _ (hw k)
  fin_cases i <;> fin_cases j
  · exact rat 0 5
  · exact base_one_size s
  · exact rat 1 5
  · exact rat 3 5
  · exact rat 4 5
  · exact rat 6 5
  · exact par 0
  · exact rat 0 4
  · exact rat 1 4
  · exact rat 2 4
  · exact rat 3 4
  · exact rat 5 4
  · exact rat 6 4
  · exact par 1
  · exact rat 0 3
  · exact rat 1 3
  · exact rat 2 3
  · exact rat 4 3
  · exact rat 5 3
  · exact rat 6 3
  · exact par 2

theorem kappa_size (h : Equations s) (hs : Strict s) (i : Fin 3) :
    AlgOfSize 9 (base s) (kappa s i) := ratio_size h hs 6 (den i)

theorem sections_size (h : Equations s) (hs : Strict s) (i : Fin 3) :
    AlgOfSize 9 (base s) (sections s i) := by
  fin_cases i
  · exact one_size s
  · exact ratio_size h hs 0 6
  · exact ratio_size h hs 2 6

end CuboidHeight.Inputs
