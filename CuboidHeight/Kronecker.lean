import CuboidHeight.Bivariate

/-! The Kronecker substitution V = T^(N+1). Coefficients on a support
of degree at most N are transported individually, without collisions. -/

noncomputable section
namespace CuboidHeight.Elimination

open Polynomial

abbrev Exps := Fin 2 →₀ ℕ

def code (N : ℕ) (m : Exps) := m 0 + (N+1) * m 1

def encode (N : ℕ) : Flat ℤ →ₐ[ℤ] Polynomial ℤ :=
  MvPolynomial.aeval ![X,X^(N+1)]

theorem encode_monomial (N : ℕ) (m : Exps) (z : ℤ) :
    encode N (MvPolynomial.monomial m z) = monomial (code N m) z := by
  conv_lhs => rw [← powers_eta m,← pack_monomial,encode,eval_pack]
  rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial]
  simp [eval₂_pow,code,pow_add,pow_mul,mul_assoc]

variable {F : Flat ℤ} {N : ℕ}

theorem support_le (hF : F.totalDegree ≤ N) {m : Exps} (hm : m ∈ F.support) :
    m 0 + m 1 ≤ N := by
  apply le_trans _ hF
  exact degree_pair F (by rw [powers_eta]; exact MvPolynomial.mem_support_iff.mp hm)

theorem code_inj (hF : F.totalDegree ≤ N) : Set.InjOn (code N) (F.support : Set Exps) := by
  intro m hm n hn he
  have em := support_le hF hm
  have en := support_le hF hn
  unfold code at he
  have h := congrArg (· % (N+1)) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : m 0 < N+1),
    Nat.mod_eq_of_lt (by omega : n 0 < N+1)] at h
  rw [h] at he
  have e := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos N) (Nat.add_left_cancel he)
  rw [← powers_eta m,← powers_eta n,h,e]

theorem code_le (hF : F.totalDegree ≤ N) {m : Exps} (hm : m ∈ F.support) :
    code N m ≤ N * (N+2) := by
  have le := support_le hF hm
  unfold code
  nlinarith [Nat.mul_le_mul_left (N+1) (show m 1 ≤ N by omega)]

theorem encode_coeff_sum (F : Flat ℤ) (N n : ℕ) :
    (encode N F).coeff n = ∑ m ∈ F.support, if code N m = n then F.coeff m else 0 := by
  conv_lhs => rw [F.as_sum,map_sum,finsetSum_coeff]
  simp only [encode_monomial,coeff_monomial,Finsupp.single_apply]

theorem encode_coeff (hF : F.totalDegree ≤ N) {m : Exps} (hm : m ∈ F.support) :
    (encode N F).coeff (code N m) = F.coeff m := by
  rw [encode_coeff_sum,Finset.sum_eq_single_of_mem m hm]
  · exact ite_eq_left rfl
  · intro a ha he
    exact ite_eq_right fun h => he (code_inj hF ha hm h)

theorem encode_support (hF : F.totalDegree ≤ N) :
    (encode N F).support = F.support.image (code N) := by
  ext n
  rw [Polynomial.mem_support_iff,Finset.mem_image]
  constructor
  · contrapose!
    intro h
    rw [encode_coeff_sum]
    exact Finset.sum_eq_zero fun m hm => ite_eq_right (h m hm)
  · rintro ⟨m,hm,rfl⟩
    rw [encode_coeff hF hm]
    exact MvPolynomial.mem_support_iff.mp hm

theorem encode_ne (hF : F.totalDegree ≤ N) (hn : F ≠ 0) : encode N F ≠ 0 := by
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hn
  intro h
  apply MvPolynomial.mem_support_iff.mp hm
  rw [← encode_coeff hF hm,h,coeff_zero]

theorem encode_degree (hF : F.totalDegree ≤ N) :
    (encode N F).natDegree ≤ N * (N+2) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra h
  have he := Polynomial.mem_support_iff.mpr h
  rw [encode_support hF,Finset.mem_image] at he
  obtain ⟨m,hm,rfl⟩ := he
  exact hn.not_ge (code_le hF hm)

theorem encode_norm (hF : F.totalDegree ≤ N) :
    ∑ n ∈ (encode N F).support, ((encode N F).coeff n).natAbs = normOne F := by
  rw [encode_support hF, Finset.sum_image (code_inj hF)]
  exact Finset.sum_congr rfl fun m hm => by rw [encode_coeff hF hm]

end CuboidHeight.Elimination
