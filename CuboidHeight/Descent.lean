import CuboidHeight.RationalFactor
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! Descent at a rational point. If an irreducible equation over k
splits over a Galois extension, two factors vanish at each k-point.
The argument also works for infinite Galois extensions. -/

noncomputable section
namespace CuboidHeight.Elimination

open MvPolynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem normalized_factor {f : Flat K} {z : Fin 2 → K} (hn : f ≠ 0) (hz : eval z f = 0) :
    ∃ g : Flat K, Irreducible g ∧ g ∣ f ∧ eval z g = 0 ∧ ∃ m, g.coeff m = 1 := by
  obtain ⟨g,hi,hd,he⟩ := factor_zero (eval z) hn hz
  obtain ⟨m,hm⟩ := support_nonempty.mpr hi.ne_zero
  have h := mem_support_iff.mp hm
  have hu : IsUnit (C (σ := Fin 2) (g.coeff m)⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero h)).map _
  refine ⟨C (g.coeff m)⁻¹ * g, (irreducible_isUnit_mul hu).mpr hi, ?_, ?_, m, ?_⟩
  · apply dvd_trans _ hd
    refine ⟨C (g.coeff m),?_⟩
    rw [mul_right_comm,← map_mul,inv_mul_cancel₀ h,map_one,one_mul]
  · rw [map_mul,he,mul_zero]
  · rw [coeff_C_mul, inv_mul_cancel₀ h]

theorem normalized_unique {g h : Flat K} (hg : Irreducible g) (hh : Irreducible h)
    (hd : g ∣ h) {m} (eg : g.coeff m = 1) (eh : h.coeff m = 1) : g = h := by
  obtain ⟨u,hu⟩ := hg.associated_of_dvd hh hd
  obtain ⟨a,_,he⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [he,mul_comm] at hu
  rw [← hu,coeff_C_mul,eg,mul_one] at eh
  simpa [eh] using hu

def conjugate (s : K ≃ₐ[k] K) : Flat K ≃ₐ[k] Flat K :=
  MvPolynomial.mapAlgEquiv (Fin 2) s

theorem conjugate_map (s : K ≃ₐ[k] K) (f : Flat k) :
    conjugate s (MvPolynomial.map (algebraMap k K) f) =
      MvPolynomial.map (algebraMap k K) f := by
  have e : (s : K →+* K).comp (algebraMap k K) = algebraMap k K :=
    RingHom.ext fun a => s.commutes a
  rw [conjugate,mapAlgEquiv_apply,map_map,e]

theorem conjugate_zero (s : K ≃ₐ[k] K) (z : Fin 2 → k) {g : Flat K}
    (h : eval (algebraMap k K ∘ z) g = 0) :
    eval (algebraMap k K ∘ z) (conjugate s g) = 0 := by
  have e : (s : K →+* K) ∘ (algebraMap k K ∘ z) = algebraMap k K ∘ z :=
    funext fun i => s.commutes (z i)
  have a := map_eval (s : K →+* K) (algebraMap k K ∘ z) g
  rw [h,map_zero,e] at a
  exact a.symm

theorem descend_fixed [IsGalois k K] {g : Flat K}
    (h : ∀ s : K ≃ₐ[k] K, conjugate s g = g) :
    ∃ g₀ : Flat k, MvPolynomial.map (algebraMap k K) g₀ = g := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro a ha
  obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp ha
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro s
  have e := congrArg (fun p : Flat K => p.coeff m) (h s)
  simp only [conjugate,mapAlgEquiv_apply,coeff_map] at e
  exact e

theorem conjugate_fixed {f : Flat k} {g h : Flat K} {z : Fin 2 → k}
    (ef : MvPolynomial.map (algebraMap k K) f = g * h)
    (hi : Irreducible g) (he : eval (algebraMap k K ∘ z) g = 0)
    (hu : eval (algebraMap k K ∘ z) h ≠ 0) {m} (hn : g.coeff m = 1)
    (s : K ≃ₐ[k] K) : conjugate s g = g := by
  have hh := (MulEquiv.irreducible_iff (conjugate s)).mpr hi
  have hd : conjugate s g ∣ g * h := by
    have w := congrArg (conjugate s) ef
    rw [conjugate_map,ef,map_mul] at w
    exact ⟨_,w⟩
  refine normalized_unique hh hi ?_ ?_ hn
  · refine (hh.prime.dvd_or_dvd hd).resolve_right fun H => hu ?_
    have := map_dvd (eval (algebraMap k K ∘ z)) H
    rw [conjugate_zero s z he,zero_dvd_iff] at this
    exact this
  · rw [conjugate,mapAlgEquiv_apply,coeff_map,hn,map_one]

theorem split_at_point [IsGalois k K] {f : Flat k} {z : Fin 2 → k}
    (hi : Irreducible f) (hz : eval z f = 0)
    (ha : ¬Irreducible (MvPolynomial.map (algebraMap k K) f)) :
    ∃ g h : Flat K, MvPolynomial.map (algebraMap k K) f = g * h ∧
      eval (algebraMap k K ∘ z) g = 0 ∧ eval (algebraMap k K ∘ z) h = 0 := by
  have inj := MvPolynomial.map_injective (σ := Fin 2) _ (algebraMap k K).injective
  have n := (map_ne_zero_iff _ inj).mpr hi.ne_zero
  have e := map_eval (algebraMap k K) z f
  rw [hz,map_zero] at e
  obtain ⟨g,hg,⟨h,ef⟩,eg,m,hn⟩ := normalized_factor n e.symm
  refine ⟨g,h,ef,eg,?_⟩
  by_contra hu
  have fixg := conjugate_fixed ef hg eg hu hn
  have fixh : ∀ s : K ≃ₐ[k] K, conjugate s h = h := by
    intro s
    have w := congrArg (conjugate s) ef
    rw [conjugate_map,ef,map_mul,fixg] at w
    exact mul_left_cancel₀ hg.ne_zero w.symm
  obtain ⟨a,ea⟩ := descend_fixed fixg
  obtain ⟨b,eb⟩ := descend_fixed fixh
  have d : f = a * b := inj (by rw [map_mul,ea,eb,ef])
  rcases hi.isUnit_or_isUnit d with ha' | hb'
  · exact hg.not_isUnit (ea ▸ ha'.map (MvPolynomial.map (algebraMap k K)))
  · have u : IsUnit h := eb ▸ hb'.map (MvPolynomial.map (algebraMap k K))
    exact ha (ef.symm ▸ (irreducible_mul_isUnit u).mpr hg)

def outerD {A : Type} [CommRing A] (f : Flat A) : Flat A :=
  pack A (Polynomial.derivative (iter A f))

theorem iter_outerD {A : Type} [CommRing A] (f : Flat A) :
    iter A (outerD f) = Polynomial.derivative (iter A f) :=
  (pack A).symm_apply_apply _

theorem outerD_mul {A : Type} [CommRing A] (f g : Flat A) :
    outerD (f * g) = outerD f * g + f * outerD g := by
  apply (iter A).injective
  rw [iter_outerD,map_mul,Polynomial.derivative_mul,map_add,map_mul,map_mul,
    iter_outerD,iter_outerD]

theorem outerD_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (f : Flat A) :
    outerD (MvPolynomial.map φ f) = MvPolynomial.map φ (outerD f) := by
  apply (iter B).injective
  rw [iter_outerD,iter_map,Polynomial.derivative_map,iter_map,iter_outerD]

theorem critical_of_split [IsGalois k K] {f : Flat k} {z : Fin 2 → k}
    (hi : Irreducible f) (hz : eval z f = 0)
    (ha : ¬Irreducible (MvPolynomial.map (algebraMap k K) f)) :
    eval z (outerD f) = 0 := by
  obtain ⟨g,h,ef,eg,eh⟩ := split_at_point hi hz ha
  apply (algebraMap k K).injective
  rw [map_eval,← outerD_map,ef,outerD_mul,map_add,map_mul,map_mul,eg,eh,mul_zero,zero_mul,
    add_zero,map_zero]

theorem Factor.critical [Algebra ℚ K] [IsGalois ℚ K] {l : ℕ} {t v : ℚ}
    {f : Flat ℤ} (hf : Factor l t v f)
    (ha : ¬Irreducible (MvPolynomial.map (algebraMap ℚ K) (overQ f))) :
    (Polynomial.derivative (iter ℤ f)).eval₂ (Polynomial.aeval t).toRingHom v = 0 := by
  have e := critical_of_split hf.irred ((eval_overQ_rat _ _).trans hf.zero) ha
  rw [overQ,outerD_map,eval_map] at e
  rw [← eval_pack]
  exact e

end CuboidHeight.Elimination
