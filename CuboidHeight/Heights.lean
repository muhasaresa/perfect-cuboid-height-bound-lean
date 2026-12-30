import CuboidHeight.Primitive
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.FinCases

/-! The projective and affine heights in §§1, 5, 7.
Use Mathlib's logarithmic heights throughout. -/

namespace CuboidHeight

open Height

variable {a b d p q r c : ℕ}

/-- In order, the three edges and their opposite faces. -/
def lengths (a b d p q r : ℕ) : Fin 6 → ℕ := ![a,b,d,p,q,r]

def coords (a b d p q r c : ℕ) : Fin 7 → ℤ := ![a,b,d,p,q,r,c]

def ratios (a b d p q r c : ℕ) (i : Fin 6) : ℚ :=
  (lengths a b d p q r i : ℚ) / c

theorem IsCuboid.strict (h : IsCuboid a b d p q r c) (i : Fin 7) :
    ((coords a b d p q r c i : ℤ) : ℚ) ≠ 0 := by
  have pos : 0 < coords a b d p q r c i := by
    fin_cases i <;> simp [coords, h.ha, h.hb, h.hd, h.hp, h.hq, h.hr, h.hc]
  exact Int.cast_ne_zero.mpr pos.ne'

theorem Primitive.gcd_coords (hg : Primitive a b d) (p q r c : ℕ) :
    Finset.univ.gcd (coords a b d p q r c) = 1 := by
  let m := Finset.univ.gcd (coords a b d p q r c)
  have hdvd (i : Fin 7) : m ∣ coords a b d p q r c i :=
    Finset.gcd_dvd (Finset.mem_univ i)
  have ha : m.natAbs ∣ a := Int.natAbs_dvd_natAbs.mpr (hdvd 0)
  have hb : m.natAbs ∣ b := Int.natAbs_dvd_natAbs.mpr (hdvd 1)
  have hd : m.natAbs ∣ d := Int.natAbs_dvd_natAbs.mpr (hdvd 2)
  have h := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hd
  unfold Primitive at hg
  rw [hg] at h
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_one (show m ∣ (1 : ℤ) from Int.natAbs_dvd_natAbs.mp h)

theorem IsCuboid.max_coords (h : IsCuboid a b d p q r c) :
    (⨆ i, |coords a b d p q r c i|) = (c : ℤ) := by
  obtain ⟨ha,hb,hd,hp,hq,hr⟩ := h.belowBody
  refine le_antisymm (ciSup_le fun i => ?_) (Finite.le_ciSup_of_le 6 ?_)
  · fin_cases i <;> simp [coords, ha.le, hb.le, hd.le, hp.le, hq.le, hr.le]
  · simp [coords]

theorem IsCuboid.projective_height (h : IsCuboid a b d p q r c) (hg : Primitive a b d) :
    logHeight (Int.cast ∘ coords a b d p q r c : Fin 7 → ℚ) = Real.log c := by
  rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one (hg.gcd_coords p q r c), h.max_coords,
    Int.cast_natCast]

theorem den_dvd_body (a c : ℕ) : ((a : ℚ) / c).den ∣ c := by
  have h := Rat.den_dvd a c
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at h
  exact Int.natCast_dvd_natCast.mp h

theorem body_dvd_mul_of_den_dvd {m : ℕ} (hc : 0 < c) (hd : ((a : ℚ) / c).den ∣ m) :
    c ∣ m * a := by
  apply (Rat.den_div_natCast_eq_one_iff _ _ hc.ne').mp
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_assoc, mul_comm (↑((_ : ℚ) / _).den : ℚ),
    mul_assoc, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]

theorem Primitive.den_lcm (hg : Primitive a b d) (hc : 0 < c) (p q r : ℕ) :
    (Finset.univ.lcm fun i => (ratios a b d p q r c i).den) = c := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun _ _ => den_dvd_body _ _
  · let m := Finset.univ.lcm fun i => (ratios a b d p q r c i).den
    have clear (i : Fin 6) : c ∣ m * lengths a b d p q r i :=
      body_dvd_mul_of_den_dvd hc (Finset.dvd_lcm (Finset.mem_univ i))
    exact hg.dvd_of_edges (clear 0) (clear 1) (clear 2)

theorem log_den_le (u : ℚ) : Real.log u.den ≤ logHeight₁ u := by
  rw [Rat.logHeight₁_eq_log_max]
  exact Real.log_le_log (Nat.cast_pos.mpr u.den_pos) (Nat.cast_le.mpr (le_max_right _ _))

theorem Primitive.six_ratios (hg : Primitive a b d) (hc : 0 < c) (p q r : ℕ) :
    Real.log c ≤ ∑ i, logHeight₁ (ratios a b d p q r c i) := by
  let f := fun i => (ratios a b d p q r c i).den
  have hp : ∀ i, 0 < f i := fun i => Rat.den_pos _
  have hprod : c ∣ ∏ i, f i := by
    have h : Finset.univ.lcm f ∣ ∏ i, f i :=
      Finset.lcm_dvd fun i hi => Finset.dvd_prod_of_mem f hi
    exact (hg.den_lcm hc p q r) ▸ h
  have le := Nat.le_of_dvd (Finset.prod_pos fun i _ => hp i) hprod
  refine (Real.log_le_log (Nat.cast_pos.mpr hc) (Nat.cast_le.mpr le)).trans ?_
  rw [Nat.cast_prod, Real.log_prod (fun i _ => (Nat.cast_pos.mpr (hp i)).ne')]
  exact Finset.sum_le_sum fun i _ => log_den_le _

end CuboidHeight
