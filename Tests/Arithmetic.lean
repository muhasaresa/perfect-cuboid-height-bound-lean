import CuboidHeight.BodyDecision

/-! Two pointwise specification checks. They do not use the height bound,
the decision equivalence or the existence of a perfect cuboid. -/

namespace CuboidHeight.Test

/-- A box with nonzero volume and nonnegative integral diagonals.
Primitivity is expressed by divisibility of all seven lengths. -/
def arithmetic (a b d p q r c : ℕ) : Prop :=
  a * b * d ≠ 0 ∧
  a*a + b*b = r*r ∧ a*a + d*d = q*q ∧ b*b + d*d = p*p ∧ r*r + d*d = c*c ∧
  ∀ m : ℕ, m ∣ a → m ∣ b → m ∣ d → m ∣ p → m ∣ q → m ∣ r → m ∣ c → m = 1

theorem arithmetic_iff (a b d p q r c : ℕ) :
    arithmetic a b d p q r c ↔ IsCuboid a b d p q r c ∧ Primitive a b d := by
  unfold arithmetic
  simp only [← pow_two]
  constructor
  · rintro ⟨hv,hr,hq,hp,hc,primitive⟩
    obtain ⟨⟨ha,hb⟩,hd⟩ := (by simpa only [mul_ne_zero_iff] using hv :
      (a ≠ 0 ∧ b ≠ 0) ∧ d ≠ 0)
    have positive {t u v : ℕ} (ht : t ≠ 0) (he : t ^ 2 + u ^ 2 = v ^ 2) : 0 < v := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h,zero_pow (by decide : 2 ≠ 0)] at he
      exact (Nat.pow_pos (Nat.pos_of_ne_zero ht) : 0 < t ^ 2).not_ge (by omega)
    have hR := positive ha hr
    have h : IsCuboid a b d p q r c :=
      ⟨Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hb,Nat.pos_of_ne_zero hd,
       positive hb hp,positive ha hq,hR,positive hR.ne' hc,hp.symm,hq.symm,hr.symm,
       by rw [← hc,hr]⟩
    refine ⟨h,?_⟩
    let g := Nat.gcd (Nat.gcd a b) d
    have hab : g ∣ Nat.gcd a b := Nat.gcd_dvd_left _ _
    have h₁ := hab.trans (Nat.gcd_dvd_left a b)
    have h₂ := hab.trans (Nat.gcd_dvd_right a b)
    have h₃ : g ∣ d := Nat.gcd_dvd_right _ _
    obtain ⟨hp',hq',hr',hc'⟩ := h.diagonal_dvd h₁ h₂ h₃
    exact primitive _ h₁ h₂ h₃ hp' hq' hr' hc'
  · rintro ⟨h,hg⟩
    refine ⟨mul_ne_zero (mul_ne_zero h.ha.ne' h.hb.ne') h.hd.ne',
      h.faceR.symm,h.faceQ.symm,h.faceP.symm,by rw [h.faceR,h.body],?_⟩
    intro m ha hb hd _ _ _ _
    exact Nat.eq_one_of_dvd_one ((show Nat.gcd (Nat.gcd a b) d = 1 from hg) ▸
      Nat.dvd_gcd (Nat.dvd_gcd ha hb) hd)

/-- Check occurrence, multiplicity and the inclusive cutoff directly. -/
theorem arithmetic_count (x : Candidate) (u : ℕ) :
    ((ByBody.enumerate u).count x = 1 ↔
      arithmetic x.a x.b x.d x.p x.q x.r x.c ∧ x.a ≤ x.b ∧ x.b ≤ x.d ∧ x.c ≤ u) ∧
    (ByBody.enumerate u).count x ≤ 1 := by
  rw [ByBody.count_enumerate, arithmetic_iff]
  split <;> simp only [Candidate.Valid] at * <;> tauto

end CuboidHeight.Test
