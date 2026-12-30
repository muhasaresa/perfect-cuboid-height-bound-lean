import CuboidHeight.Descent
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable

/-! A nonzero integral equation for the first coordinate of a rational
point on a geometrically reducible factor. Use the Bézout identity before
specialization to allow the degree to drop at the image point. -/

noncomputable section
namespace CuboidHeight.Elimination

open Polynomial

def discrEq {A : Type} [CommRing A] (P : Polynomial A) := P.resultant (derivative P)

theorem discrEq_map {A B : Type} [CommRing A] [CommRing B] {φ : A →+* B}
    (hi : Function.Injective φ) (P : Polynomial A) :
    discrEq (P.map φ) = φ (discrEq P) := by
  unfold discrEq
  rw [derivative_map,natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,
    resultant_map_map]

theorem discrEq_ne {A : Type} [CommRing A] [IsDomain A] [IsGCDMonoid A] [CharZero A]
    {P : Polynomial A} (hi : Irreducible P) (hd : P.natDegree ≠ 0) : discrEq P ≠ 0 := by
  have hp := hi.isPrimitive hd
  have h := (hp.irreducible_iff_irreducible_map_fraction_map (K := FractionRing A)).mp hi
  have n : discrEq (P.map (algebraMap A (FractionRing A))) ≠ 0 :=
    resultant_ne_zero _ _ h.separable
  rw [discrEq_map (IsFractionRing.injective A (FractionRing A))] at n
  exact fun e => n (e ▸ map_zero _)

theorem discrEq_zero {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (v : B) {P : Polynomial A} (hd : P.natDegree ≠ 0)
    (hz : P.eval₂ φ v = 0) (hc : (derivative P).eval₂ φ v = 0) :
    φ (discrEq P) = 0 := by
  obtain ⟨p,q,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P)
    le_rfl le_rfl (.inl hd)
  have w := congrArg (eval₂ φ v) e
  rw [eval₂_add,eval₂_mul,eval₂_mul,hz,hc,zero_mul,zero_mul,add_zero,eval₂_C] at w
  exact w.symm

variable {l : ℕ} {t v : ℚ} {f : Flat ℤ}

theorem Factor.discrEq_ne (hf : Factor l t v f) (hd : (iter ℤ f).natDegree ≠ 0) :
    discrEq (iter ℤ f) ≠ 0 := by
  have hi := (MulEquiv.irreducible_iff (iter ℚ)).mpr hf.irred
  rw [overQ,iter_map] at hi
  have inj : Function.Injective (mapRingHom (algebraMap ℤ ℚ)) :=
    Polynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
  have hn := Elimination.discrEq_ne hi (by rwa [natDegree_map_eq_of_injective inj])
  rw [discrEq_map inj] at hn
  exact fun e => hn (e ▸ map_zero _)

theorem Factor.discrEq_zero {K : Type} [Field K] [Algebra ℚ K] [IsGalois ℚ K]
    (hf : Factor l t v f) (hd : (iter ℤ f).natDegree ≠ 0)
    (ha : ¬Irreducible (MvPolynomial.map (algebraMap ℚ K) (overQ f))) :
    aeval t (discrEq (iter ℤ f)) = 0 :=
  Elimination.discrEq_zero (aeval t).toRingHom v hd ((eval_iter _ _ _).trans hf.zero)
    (hf.critical ha)

end CuboidHeight.Elimination
