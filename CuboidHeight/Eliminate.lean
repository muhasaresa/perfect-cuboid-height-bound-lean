import CuboidHeight.LinearForm

/-! A nonzero integral polynomial on the projected plane, with the
manuscript's coefficient allowance L₁ and the reduced degree allowance. -/

noncomputable section
namespace CuboidHeight.Elimination

def entryCost (l : ℕ) := 2*l + D l ^ 2 + 20

theorem entry_bound (l : ℕ) :
    sectionCost l ^ 2 + linCost l ≤ 2 ^ entryCost l := by
  have a : 1 + 11520 * l ^ 4 ≤ 2 ^ 14 * (l+1) ^ 4 := by
    have h : l ^ 4 ≤ (l+1) ^ 4 := Nat.pow_le_pow_left (by omega) _
    have hp : 0 < (l+1) ^ 4 := by positivity
    omega
  calc
    _ = (1 + 11520 * l ^ 4) * ((l+1) ^ 2 * 2 ^ (2*l)) := by
      unfold linCost quadCost squareCost rowCost sectionCost D
      rw [mul_comm 2 l,pow_mul]
      ring
    _ ≤ (2 ^ 14 * (l+1) ^ 4) * ((l+1) ^ 2 * 2 ^ (2*l)) := Nat.mul_le_mul_right _ a
    _ = 2 ^ 14 * (l+1) ^ 6 * 2 ^ (2*l) := by ring
    _ ≤ 2 ^ 14 * (2 ^ l) ^ 6 * 2 ^ (2*l) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self 6))
    _ ≤ 2 ^ entryCost l := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold entryCost D
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) l]

theorem factorial_le_two (n : ℕ) : n.factorial ≤ 2 ^ (n*n) := by
  rw [pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)

theorem determinant_bound {l n : ℕ} (hn : n ≤ R l) :
    n.factorial * (sectionCost l ^ 2 + linCost l)^n ≤ 2 ^ L₁ l := by
  calc
    _ ≤ 2^(n*n) * (2 ^ entryCost l)^n :=
      Nat.mul_le_mul (factorial_le_two _) (Nat.pow_le_pow_left (entry_bound l) n)
    _ = 2 ^ (n * (n + entryCost l)) := by
      rw [← pow_mul,← pow_add,mul_comm (entryCost l),← mul_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      unfold L₁ entryCost
      exact Nat.mul_le_mul hn (by omega)

theorem order_le {l n : ℕ} (hl : 1000 ≤ l) (hn : n ≤ D l) : n ≤ R l := by
  apply hn.trans
  apply le_trans _ (projection_degree_le hl)
  have h : l ≤ l^2 := Nat.le_self_pow (by decide) _
  unfold projectionDegree D
  omega

theorem degree_bound {l n : ℕ} (hl : 1 ≤ l) (hn : n ≤ D l) :
    n * (2*l+2) ≤ projectionDegree l := by
  unfold projectionDegree D at *
  nlinarith [Nat.mul_le_mul_right (2*l+2) hn]

/-- A version of Lemma 7 for the affine cover with either variable first. -/
theorem Regular.eliminate {l : ℕ} {t u : ℚ} {H : Flat ℤ} (hr : Regular l t u H)
    (hl : 1000 ≤ l) {K : Type} [Field K] {x y : K} {σ : Order} {w : Fin 4 → K}
    (hz : MvPolynomial.aeval ![x,y] H = 0) (hm : Cover.Meets (![x,y] ∘ σ) w)
    {c : Coeff} (hc : ∀ i, c i ≤ D l) :
    ∃ F : Flat ℤ, F ≠ 0 ∧ Size F (projectionDegree l) (2 ^ L₁ l) ∧
      MvPolynomial.aeval ![x,lin c y w] F = 0 := by
  have hd : 0 < degreeU H := hr.degree
  have size : Size (lc H ^ 2) (2*l+1) (sectionCost l ^ 2) :=
    ((lc_size hr.size).pow 2).mono (by omega) le_rfl
  have ht : ev t (lc H ^ 2) ≠ 0 := by
    rw [map_pow,lc,ev_uni]
    exact pow_ne_zero _ hr.good
  have act := acts_lin hr.size hd hz hm hc
  have nz := (family_one hd y w).trans_ne one_ne_zero
  obtain ⟨F,ne,sz,zero⟩ := Acts.equation size ht act nz
  have hn : Fintype.card (BasisIndex (degreeU H)) ≤ D l := by
    rw [card_basis]
    exact Nat.mul_le_mul_left _ ((degree_iter H).trans hr.size.1)
  exact ⟨F,ne,sz.mono (degree_bound (by omega) hn)
    (determinant_bound (order_le hl hn)),zero⟩

end CuboidHeight.Elimination
