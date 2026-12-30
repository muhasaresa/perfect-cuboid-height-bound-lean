import CuboidHeight.Composition

/-! Degree and absolute coefficient sum for integral multivariate polynomials. -/

namespace CuboidHeight
open MvPolynomial

variable {σ : Type}

theorem normOne_eq_sum (f : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : f.support ⊆ s) :
    normOne f = ∑ i ∈ s, (f.coeff i).natAbs :=
  Finset.sum_subset hs fun _ _ hi => by rw [notMem_support_iff.mp hi]; rfl

theorem coeff_le_normOne (f : MvPolynomial σ ℤ) (i : σ →₀ ℕ) :
    (f.coeff i).natAbs ≤ normOne f := by
  by_cases hi : i ∈ f.support
  · exact Finset.single_le_sum (f := fun j => (f.coeff j).natAbs)
      (fun _ _ => Nat.zero_le _) hi
  · rw [notMem_support_iff.mp hi]; exact Nat.zero_le _

@[simp] theorem normOne_zero : normOne (0 : MvPolynomial σ ℤ) = 0 := by simp [normOne]

@[simp] theorem normOne_monomial (m : σ →₀ ℕ) (x : ℤ) :
    normOne (monomial m x) = x.natAbs := by
  classical
  by_cases h : x = 0
  · simp [h]
  · simp [normOne, support_monomial, h, coeff_monomial]

@[simp] theorem normOne_C (x : ℤ) : normOne (C x : MvPolynomial σ ℤ) = x.natAbs :=
  normOne_monomial 0 x

@[simp] theorem normOne_X (i : σ) : normOne (X i : MvPolynomial σ ℤ) = 1 :=
  normOne_monomial (Finsupp.single i 1) 1

@[simp] theorem normOne_one : normOne (1 : MvPolynomial σ ℤ) = 1 := by
  simpa using (normOne_C (σ := σ) 1)

theorem normOne_add (f g : MvPolynomial σ ℤ) :
    normOne (f+g) ≤ normOne f + normOne g := by
  classical
  rw [normOne_eq_sum _ support_add, normOne_eq_sum f Finset.subset_union_left,
    normOne_eq_sum g Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _

theorem normOne_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    normOne (∑ i ∈ s, f i) ≤ ∑ i ∈ s, normOne (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (normOne_add _ _).trans (Nat.add_le_add_left ih _)

theorem normOne_mul (f g : MvPolynomial σ ℤ) :
    normOne (f*g) ≤ normOne f * normOne g := by
  conv_lhs => rw [f.as_sum, g.as_sum, Finset.sum_mul_sum]
  unfold normOne at *
  rw [Finset.sum_mul_sum]
  refine (normOne_sum _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (normOne_sum _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial, normOne_monomial, Int.natAbs_mul]

theorem normOne_pow (f : MvPolynomial σ ℤ) (n : ℕ) :
    normOne (f^n) ≤ normOne f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (normOne_mul _ _).trans (Nat.mul_le_mul_right _ ih)

/-- Separate bounds let us track the actual cost before rounding up to 2^g. -/
def Size (f : MvPolynomial σ ℤ) (d w : ℕ) : Prop := f.totalDegree ≤ d ∧ normOne f ≤ w

namespace Size

variable {f g : MvPolynomial σ ℤ} {d w e v : ℕ}

theorem constant (a : ℤ) : Size (C a : MvPolynomial σ ℤ) 0 a.natAbs := by
  exact ⟨(totalDegree_C _).le, (normOne_C _).le⟩
theorem variableX (i : σ) : Size (X i : MvPolynomial σ ℤ) 1 1 := by simp [Size]
theorem one : Size (1 : MvPolynomial σ ℤ) 0 1 := by simp [Size]

theorem add (hf : Size f d w) (hg : Size g e v) : Size (f+g) (max d e) (w+v) :=
  ⟨(totalDegree_add _ _).trans (max_le_max hf.1 hg.1),
   (normOne_add _ _).trans (Nat.add_le_add hf.2 hg.2)⟩

theorem mul (hf : Size f d w) (hg : Size g e v) : Size (f*g) (d+e) (w*v) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hf.1 hg.1),
   (normOne_mul _ _).trans (Nat.mul_le_mul hf.2 hg.2)⟩

theorem pow (hf : Size f d w) (n : ℕ) : Size (f^n) (n*d) (w^n) :=
  ⟨(totalDegree_pow _ _).trans (Nat.mul_le_mul_left n hf.1),
   (normOne_pow _ _).trans (Nat.pow_le_pow_left hf.2 n)⟩

theorem neg (hf : Size f d w) : Size (-f) d w := by
  simpa using (constant (-1)).mul hf

theorem sub (hf : Size f d w) (hg : Size g e v) : Size (f-g) (max d e) (w+v) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem bounded_of_le (hf : Size f d w) (hd : d ≤ e) (hw : w ≤ 2 ^ e) : bounded e f :=
  ⟨hf.1.trans hd, hf.2.trans hw⟩

theorem mono (hf : Size f d w) (hd : d ≤ e) (hw : w ≤ v) : Size f e v :=
  ⟨hf.1.trans hd, hf.2.trans hw⟩

end Size
end CuboidHeight
