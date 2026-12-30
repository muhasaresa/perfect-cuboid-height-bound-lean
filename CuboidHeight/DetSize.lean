import CuboidHeight.Fibres

/-! Integral polynomial sizes under finite sums, products, determinants
and the embedding of a univariate coefficient into a bivariate ring. -/

noncomputable section
namespace CuboidHeight
open MvPolynomial

namespace Size
variable {ι σ : Type} {d w : ℕ}

theorem zero (d w : ℕ) : Size (0 : MvPolynomial σ ℤ) d w := by simp [Size]

theorem nat (n : ℕ) : Size (n : MvPolynomial σ ℤ) 0 n := by
  simpa using constant (σ := σ) (n : ℤ)

theorem sum (s : Finset ι) {f : ι → MvPolynomial σ ℤ}
    (hf : ∀ i ∈ s, Size (f i) d w) : Size (∑ i ∈ s, f i) d (s.card * w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Size]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm _ w]
    exact ((hf i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).mono (max_self _).le le_rfl

theorem prod (s : Finset ι) {f : ι → MvPolynomial σ ℤ}
    (hf : ∀ i ∈ s, Size (f i) d w) : Size (∏ i ∈ s, f i) (s.card * d) (w ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Size]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm _ d,pow_succ']
    exact (hf i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ ℤ)}
    (h : ∀ i j, Size (M i j) d w) :
    Size M.det (Fintype.card ι * d) ((Fintype.card ι).factorial * w ^ Fintype.card ι) := by
  rw [Matrix.det_apply,← Fintype.card_perm,← Finset.card_univ]
  apply sum
  intro e _
  have he := prod Finset.univ (fun i _ => h (e i) i)
  rw [Finset.card_univ] at he
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs
  · simpa [hs] using he
  · simpa [hs,Units.smul_def] using he.neg

end Size

namespace Elimination

abbrev Uni := MvPolynomial Unit ℤ
abbrev uni := (uniqueAlgEquiv ℤ Unit).symm
abbrev ev {K : Type} [CommRing K] (x : K) := aeval (R := ℤ) (fun _ : Unit => x)
abbrev liftT := rename (R := ℤ) (fun _ : Unit => (0 : Fin 2))

theorem ev_uni {K : Type} [CommRing K] (x : K) (p : Polynomial ℤ) :
    ev x (uni p) = Polynomial.aeval x p :=
  eval₂_const_uniqueAlgEquiv_symm

theorem eval_liftT {K : Type} [CommRing K] (t v : K) (f : Uni) :
    aeval ![t,v] (liftT f) = ev t f := by rw [liftT,aeval_rename]; rfl

theorem uni_monomial (n : ℕ) (i : ℤ) :
    uni (Polynomial.C i * Polynomial.X ^ n) = C i * (X () : Uni) ^ n := by
  apply (uniqueAlgEquiv ℤ Unit).injective
  rw [show uniqueAlgEquiv ℤ Unit (uni _) = _ from AlgEquiv.apply_symm_apply _ _]
  simp only [uniqueAlgEquiv_apply,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]

theorem size_uni {d w : ℕ} {p : Polynomial ℤ} (hd : p.natDegree ≤ d)
    (hw : ∀ i, (p.coeff i).natAbs ≤ w) : Size (uni p) d ((d + 1) * w) := by
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd),map_sum]
  refine (Size.sum _ (d := d) (w := w) ?_).mono le_rfl (by simp)
  intro i hi
  rw [uni_monomial]
  exact ((Size.constant _).mul ((Size.variableX ()).pow i)).mono
    (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (by simpa using hw i)

theorem uni_root {f : Uni} {w : ℕ} {t : ℚ} (hn : f ≠ 0) (hw : normOne f ≤ 2 ^ w)
    (hz : ev t f = 0) : Height.logHeight₁ t ≤ (w : ℝ) := by
  let P := uniqueAlgEquiv ℤ Unit f
  have he : uni P = f := AlgEquiv.symm_apply_apply _ _
  have hp : P ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv ℤ Unit).injective).mpr hn
  apply root_height hp
  · intro j
    unfold P
    rw [coeff_uniqueAlgEquiv]
    exact (coeff_le_normOne f _).trans hw
  · rwa [← ev_uni,he]

end Elimination
end CuboidHeight
