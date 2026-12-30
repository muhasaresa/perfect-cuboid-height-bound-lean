import CuboidHeight.Basic

/-! Sarsam §1. Normalising an arbitrary positive integral solution. -/

namespace CuboidHeight

variable {a b d p q r c t : ℕ}

theorem IsCuboid.diagonal_dvd (h : IsCuboid a b d p q r c)
    (ha : t ∣ a) (hb : t ∣ b) (hd : t ∣ d) : t ∣ p ∧ t ∣ q ∧ t ∣ r ∧ t ∣ c := by
  have sq : ∀ n : ℕ, t ^ 2 ∣ n ^ 2 ↔ t ∣ n := fun _ => Nat.pow_dvd_pow_iff (by decide)
  have ha' := (sq a).mpr ha
  have hb' := (sq b).mpr hb
  have hd' := (sq d).mpr hd
  refine ⟨(sq p).mp ?_, (sq q).mp ?_, (sq r).mp ?_, (sq c).mp ?_⟩
  · rw [h.faceP]; exact Nat.dvd_add hb' hd'
  · rw [h.faceQ]; exact Nat.dvd_add ha' hd'
  · rw [h.faceR]; exact Nat.dvd_add ha' hb'
  · rw [h.body]; exact Nat.dvd_add (Nat.dvd_add ha' hb') hd'

theorem IsCuboid.scale (h : IsCuboid a b d p q r c) (ht : 0 < t) :
    IsCuboid (t*a) (t*b) (t*d) (t*p) (t*q) (t*r) (t*c) := by
  refine ⟨Nat.mul_pos ht h.ha, Nat.mul_pos ht h.hb, Nat.mul_pos ht h.hd,
    Nat.mul_pos ht h.hp, Nat.mul_pos ht h.hq, Nat.mul_pos ht h.hr,
    Nat.mul_pos ht h.hc, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mul_pow, h.faceP, h.faceQ, h.faceR, h.body, Nat.mul_add]

theorem IsCuboid.divide (h : IsCuboid a b d p q r c) (ht : 0 < t)
    (ha : t ∣ a) (hb : t ∣ b) (hd : t ∣ d) :
    IsCuboid (a/t) (b/t) (d/t) (p/t) (q/t) (r/t) (c/t) := by
  obtain ⟨hp, hq, hr, hc⟩ := h.diagonal_dvd ha hb hd
  have pos : ∀ {n : ℕ}, 0 < n → t ∣ n → 0 < n/t :=
    fun hn hh => Nat.div_pos (Nat.le_of_dvd hn hh) ht
  have sq : ∀ {n : ℕ}, t ∣ n → t ^ 2 * (n/t) ^ 2 = n ^ 2 := by
    intro n hn
    rw [← mul_pow, Nat.mul_div_cancel' hn]
  refine ⟨pos h.ha ha, pos h.hb hb, pos h.hd hd, pos h.hp hp, pos h.hq hq,
    pos h.hr hr, pos h.hc hc, ?_, ?_, ?_, ?_⟩ <;>
    apply Nat.mul_left_cancel (Nat.pow_pos ht : 0 < t ^ 2) <;>
    simp only [Nat.mul_add, sq ha, sq hb, sq hd, sq hp, sq hq, sq hr, sq hc,
      h.faceP, h.faceQ, h.faceR, h.body]

theorem IsCuboid.normalize (h : IsCuboid a b d p q r c) :
    let g := Nat.gcd (Nat.gcd a b) d
    0 < g ∧ g * (c/g) = c ∧
      IsCuboid (a/g) (b/g) (d/g) (p/g) (q/g) (r/g) (c/g) ∧
      Primitive (a/g) (b/g) (d/g) := by
  intro g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ h.ha)
  have hab : g ∣ Nat.gcd a b := Nat.gcd_dvd_left _ _
  have ha := hab.trans (Nat.gcd_dvd_left a b)
  have hb := hab.trans (Nat.gcd_dvd_right a b)
  have hd : g ∣ d := Nat.gcd_dvd_right _ _
  refine ⟨hg, Nat.mul_div_cancel' (h.diagonal_dvd ha hb hd).2.2.2,
    h.divide hg ha hb hd, ?_⟩
  unfold Primitive
  apply Nat.mul_left_cancel hg
  rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, Nat.mul_div_cancel' ha,
    Nat.mul_div_cancel' hb, Nat.mul_div_cancel' hd, Nat.mul_one]

/-- A common multiplier making all three edge ratios integral must clear c. -/
theorem Primitive.dvd_of_edges (h : Primitive a b d) (ha : c ∣ t * a)
    (hb : c ∣ t * b) (hd : c ∣ t * d) : c ∣ t := by
  have hg := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hd
  unfold Primitive at h
  rwa [Nat.gcd_mul_left, Nat.gcd_mul_left, h, Nat.mul_one] at hg

end CuboidHeight
