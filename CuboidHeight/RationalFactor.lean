import CuboidHeight.FactorBound
import CuboidHeight.FactorThrough
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal

/-! The selected integral factor remains irreducible over ℚ. It
vanishes at the point, so its prime ideal misses the nonzero constants. -/

noncomputable section
namespace CuboidHeight.Elimination
open MvPolynomial

abbrev overQ := MvPolynomial.map (σ := Fin 2) (algebraMap ℤ ℚ)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem irreducible_overQ {f : Flat ℤ} (hi : Irreducible f)
    {q : Fin 2 → ℚ} (hz : aeval q f = 0) : Irreducible (overQ f) := by
  let M := (nonZeroDivisors ℤ).map (C (σ := Fin 2))
  have disj : Disjoint (M : Set (Flat ℤ)) ↑(Ideal.span {f}) := by
    apply Set.disjoint_left.mpr
    intro a ha hd
    obtain ⟨n,hn,rfl⟩ := Submonoid.mem_map.mp ha
    have le := map_dvd (aeval q) (Ideal.mem_span_singleton.mp hd)
    rw [hz,zero_dvd_iff,aeval_C] at le
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hn) (by simpa using le)
  have hp := IsLocalization.isPrime_of_isPrime_disjoint M (Flat ℚ) (Ideal.span {f})
    ((Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime) disj
  rw [Ideal.map_span,Set.image_singleton,MvPolynomial.algebraMap_def] at hp
  have ne : overQ f ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int)).mpr hi.ne_zero
  exact ((Ideal.span_singleton_prime ne).mp hp).irreducible

theorem eval_overQ {K : Type} [Field K] [CharZero K] (z : Fin 2 → K) (f : Flat ℤ) :
    aeval z (overQ f) = aeval z f :=
  aeval_map_algebraMap ℚ z f

theorem eval_overQ_rat (z : Fin 2 → ℚ) (f : Flat ℤ) :
    eval z (overQ f) = aeval z f :=
  eval_map (algebraMap ℤ ℚ) z f

structure Factor (l : ℕ) (t v : ℚ) (f : Flat ℤ) : Prop where
  irred : Irreducible (overQ f)
  degree : f.totalDegree ≤ projectionDegree l
  coeff : ∀ m, (f.coeff m).natAbs ≤ 2 ^ W l
  zero : aeval ![t,v] f = 0

theorem factor_of_dvd {l : ℕ} {t v : ℚ} {f F : Flat ℤ} (hl : 1000 ≤ l)
    (hn : F ≠ 0) (hs : Size F (projectionDegree l) (2 ^ L₁ l))
    (hi : Irreducible f) (hd : f ∣ F) (hz : aeval ![t,v] f = 0) :
    Factor l t v f := by
  have le : projectionDegree l ≤ R l := by have := projection_degree_le hl; omega
  exact ⟨irreducible_overQ hi hz,(totalDegree_le_of_dvd_of_isDomain hd hn).trans hs.1,
    factor_bound hn hd (hs.mono le le_rfl),hz⟩

end CuboidHeight.Elimination
