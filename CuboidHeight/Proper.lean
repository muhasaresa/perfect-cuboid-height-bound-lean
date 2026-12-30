import CuboidHeight.Normalized
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-! The cut cannot contain the strict surface. Over an algebraically
closed field the chart r = 1 maps onto the entire parameter plane.
Removing the coordinate hyperplanes omits just an explicit divisor. -/

noncomputable section
namespace CuboidHeight

open MvPolynomial

theorem Cut.degree_pos {l a d r : ℕ} {H : MvPolynomial (Fin 2) ℤ}
    (cut : Cut l a d r H) : 1 ≤ H.totalDegree := by
  apply Nat.succ_le_of_lt
  by_contra! h
  have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have z := cut.2.2
  rw [eq, aeval_C] at z
  have hz : H.coeff 0 = 0 := by simpa using z
  exact cut.1 (eq.trans (by rw [hz,map_zero]))

namespace Chart

abbrev Bivar := MvPolynomial (Fin 2) ℤ

def branch : Bivar :=
  let x := X (0 : Fin 2)
  let y := X (1 : Fin 2)
  x * y * (4-4*x^2) * (4-4*x^2+y^2) * (4*x^2+y^2) * (4+y^2)

theorem branch_ne : branch ≠ 0 := by
  intro h
  have e := congrArg (aeval ![(2:ℚ),8]) h
  norm_num [branch] at e

variable {K : Type} [Field K] [CharZero K]

theorem lift_plane [IsAlgClosed K] (z : Fin 2 → K) :
    ∃ s : Fin 7 → K, Equations s ∧ s 5 = 1 ∧ base s = z := by
  let a := z 0
  let d := z 1 / 2
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (1-a^2) (by decide : 0 < 2)
  obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq (b^2+d^2) (by decide : 0 < 2)
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq (a^2+d^2) (by decide : 0 < 2)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (1+d^2) (by decide : 0 < 2)
  refine ⟨![a,b,d,p,q,1,c], ⟨hp,hq,?_,?_⟩, rfl, ?_⟩
  · change (1:K)^2 = a^2 + b^2
    rw [hb]; ring
  · change c^2 = a^2 + b^2 + d^2
    rw [hb,hc]; ring
  · funext i
    fin_cases i <;> simp [a,d,base]
    field_simp

omit [CharZero K] in
theorem Equations.branch_eval {s : Fin 7 → K} (h : Equations s) (hr : s 5 = 1) :
    aeval (base s) branch = s 0 * (2 * s 2) * (4 * s 1 ^ 2) * (4 * s 3 ^ 2) *
      (4 * s 4 ^ 2) * (4 * s 6 ^ 2) := by
  have he : (1 : K) = s 0 ^ 2 + s 1 ^ 2 := by simpa [hr] using h.faceR
  have hb : 4 - 4 * s 0 ^ 2 = 4 * s 1 ^ 2 := by linear_combination 4 * he
  have hc : 4 + (2 * s 2)^2 = 4 * s 6 ^ 2 := by
    rw [h.body]
    linear_combination 4 * he
  simp only [branch, map_mul, map_add, map_sub, map_pow, map_ofNat, aeval_X,
    base, hr, div_one, Matrix.cons_val_zero, Matrix.cons_val_one, hb, hc, h.faceP,h.faceQ]
  ring

theorem lift_strict [IsAlgClosed K] {z : Fin 2 → K} (hz : aeval z branch ≠ 0) :
    ∃ s : Fin 7 → K, Equations s ∧ Strict s ∧ s 5 = 1 ∧ base s = z := by
  obtain ⟨s,h,hr,rfl⟩ := lift_plane z
  refine ⟨s,h,?_,hr,rfl⟩
  rw [h.branch_eval hr] at hz
  intro i e
  fin_cases i <;> simp_all

theorem some_eval_ne (K : Type) [Field K] [CharZero K] {H : Bivar} (hn : H ≠ 0) :
    ∃ z : Fin 2 → K, aeval z H ≠ 0 := by
  by_contra! h
  have e : MvPolynomial.map (algebraMap ℤ K) H = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [eval_map, map_zero, ← aeval_def, h]
  have inj : Function.Injective (algebraMap ℤ K) := by
    simpa using (Int.cast_injective (α := K))
  apply hn
  exact MvPolynomial.map_injective (algebraMap ℤ K) inj (e.trans (map_zero _).symm)

/-- Even on the strict locus, no nonzero integer equation holds identically. -/
theorem proper_cut (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    {H : Bivar} (hn : H ≠ 0) :
    ∃ s : Fin 7 → K, Equations s ∧ Strict s ∧ s 5 = 1 ∧ aeval (base s) H ≠ 0 := by
  obtain ⟨z,hz⟩ := some_eval_ne K (mul_ne_zero hn branch_ne)
  rw [map_mul, mul_ne_zero_iff] at hz
  obtain ⟨s,h,hs,hr,rfl⟩ := lift_strict hz.2
  exact ⟨s,h,hs,hr,hz.1⟩

end Chart
end CuboidHeight
