import CuboidHeight.RootBound
import Mathlib.Algebra.Polynomial.Bivariate

/-! Use the outer variable for the second coordinate. Indexing and
coefficient bounds are transportable in both directions. -/

noncomputable section
namespace CuboidHeight.Elimination

open Polynomial

abbrev Bi (A : Type) [CommRing A] := Polynomial (Polynomial A)
abbrev Flat (A : Type) [CommRing A] := MvPolynomial (Fin 2) A

variable {A : Type} [CommRing A]

abbrev pack (A : Type) [CommRing A] := Bivariate.equivMvPolynomial A
abbrev iter (A : Type) [CommRing A] := (pack A).symm

def powers (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem powers_zero (i j : ℕ) : powers i j 0 = i := by simp [powers]
@[simp] theorem powers_one (i j : ℕ) : powers i j 1 = j := by simp [powers]

@[simp] theorem powers_eta (m : Fin 2 →₀ ℕ) : powers (m 0) (m 1) = m := by
  ext k
  fin_cases k <;> simp

@[simp] theorem powers_eq {i j m n : ℕ} : powers i j = powers m n ↔ i = m ∧ j = n := by
  refine ⟨fun e => ⟨?_,?_⟩, by rintro ⟨rfl,rfl⟩; rfl⟩
  · simpa using congrArg (fun d => d 0) e
  · simpa using congrArg (fun d => d 1) e

theorem pack_monomial (i j : ℕ) (a : A) :
    pack A (monomial j (monomial i a)) = MvPolynomial.monomial (powers i j) a := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul,map_pow,pack,Bivariate.equivMvPolynomial_C_C,
    Bivariate.equivMvPolynomial_C_X,Bivariate.equivMvPolynomial_X]
  rw [powers, MvPolynomial.monomial_add_single, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add, mul_one]

theorem coeff_pack (P : Bi A) (i j : ℕ) :
    (pack A P).coeff (powers i j) = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq]
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq]
    | monomial m a =>
      rw [pack_monomial,MvPolynomial.coeff_monomial,coeff_monomial]
      by_cases h : n = j
      · subst n
        simp [coeff_monomial, Finsupp.single_apply, eq_comm]
      · simp [h,Ne.symm h]

theorem coeff_iter (F : Flat A) (i j : ℕ) :
    ((iter A F).coeff j).coeff i = F.coeff (powers i j) := by
  rw [← coeff_pack, show pack A (iter A F) = F from AlgEquiv.apply_symm_apply _ _]

theorem degree_pair (F : Flat A) {i j : ℕ} (h : F.coeff (powers i j) ≠ 0) :
    i + j ≤ F.totalDegree := by
  have le := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  simpa [Finsupp.sum_fintype,Fin.sum_univ_two] using le

theorem degree_iter_coeff_add {F : Flat A} {j : ℕ} (h : (iter A F).coeff j ≠ 0) :
    ((iter A F).coeff j).natDegree + j ≤ F.totalDegree := by
  apply degree_pair F
  rw [← coeff_iter]
  exact leadingCoeff_ne_zero.mpr h

theorem degree_iter (F : Flat A) : (iter A F).natDegree ≤ F.totalDegree := by
  by_cases h : iter A F = 0
  · rw [h,natDegree_zero]; exact Nat.zero_le _
  exact (Nat.le_add_left _ _).trans (degree_iter_coeff_add (leadingCoeff_ne_zero.mpr h))

theorem degree_iter_coeff (F : Flat A) (j : ℕ) :
    ((iter A F).coeff j).natDegree ≤ F.totalDegree := by
  by_cases h : (iter A F).coeff j = 0
  · rw [h,natDegree_zero]; exact Nat.zero_le _
  exact (Nat.le_add_right _ _).trans (degree_iter_coeff_add h)

theorem eval_pack {K : Type} [CommRing K] [Algebra A K] (t v : K) (P : Bi A) :
    MvPolynomial.aeval ![t,v] (pack A P) = P.eval₂ (aeval t).toRingHom v := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,eval₂_add,hp,hq]
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
      simp [pack,eval₂_pow]

theorem eval_iter {K : Type} [CommRing K] [Algebra A K] (t v : K) (F : Flat A) :
    (iter A F).eval₂ (aeval t).toRingHom v = MvPolynomial.aeval ![t,v] F := by
  rw [← eval_pack, show pack A (iter A F) = F from AlgEquiv.apply_symm_apply _ _]

end CuboidHeight.Elimination
