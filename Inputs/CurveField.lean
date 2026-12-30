import Inputs.Complex
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import CuboidCurves.AffineCurveFunctionField
import CuboidCurves.SectionImage
import CuboidCurves.CurveSignGroup

/-! Install Sato's function-field data without changing the field
or the seven generators. The first normalization has r = 1, the
second uses ratios with denominator c. -/

noncomputable section
namespace CuboidHeight.Comparison

open Set IntermediateField
open CuboidCurves (CuboidVector)
open CuboidCurves.Slot (edge face body)
open CuboidCurves.GaussBonnet CuboidCurves.GaussBonnet.CuboidSections
open scoped Polynomial RatFunc

variable {K : Type} [Field K] [Algebra ℂ K] {p : Mark → K}

theorem field_data [Curve.IsFunctionField ℂ K] : Nonempty (CurveFieldStructure K) := by
  obtain ⟨t,ht⟩ := Curve.IsFunctionField.exists_isSeparating (k := ℂ) (K := K)
  let e := RatFunc.algEquivOfTranscendental t ht.transcendental
  let j := (algebraMap ℂ⟮t⟯ K).comp e.toAlgHom.toRingHom
  let _ : Algebra ℂ⟮X⟯ K := j.toAlgebra
  let _ : Algebra ℂ[X] K := (j.comp (algebraMap ℂ[X] ℂ⟮X⟯)).toAlgebra
  have : IsScalarTower ℂ[X] ℂ⟮X⟯ K := .of_algebraMap_eq' rfl
  have : IsScalarTower ℂ ℂ[X] K := .of_algebraMap_eq fun a => by
    change algebraMap ℂ K a = j (algebraMap ℂ[X] ℂ⟮X⟯ (algebraMap ℂ ℂ[X] a))
    rw [← IsScalarTower.algebraMap_apply]
    exact ((IsScalarTower.toAlgHom ℂ ℂ⟮t⟯ K).comp e.toAlgHom).commutes a |>.symm
  have fin : (algebraMap ℂ⟮t⟯ K).Finite := ht.finite
  have : FunctionField ℂ K := fin.comp
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  exact ⟨CurveFieldStructure.mk⟩

omit [Algebra ℂ K] in
theorem body_ne (h : exceptional p ≠ 0) : p body ≠ 0 := left_ne_zero_of_mul h

omit [Algebra ℂ K] in
theorem outside (h : exceptional p ≠ 0) : boundaryQuartic p ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  have he : ∀ j, p (edge j) ≠ 0 := fun j =>
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) j (Finset.mem_univ _))))
  fin_cases i
  · exact he 0
  · exact he 1
  · exact he 2
  · exact body_ne h

theorem generates (hr : p (face 2) = 1) (hc : p body ≠ 0) (hgen : adjoin ℂ (range p) = ⊤) :
    Generates p := by
  let F := adjoin ℂ (range (fun i => p i / p body))
  have mem : ∀ i, p i / p body ∈ F :=
    fun i => subset_adjoin _ _ (mem_range_self i)
  apply top_unique
  rw [← hgen]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  have h := F.div_mem (mem i) (mem (face 2))
  rw [div_div_div_cancel_right₀ hc,hr,div_one] at h
  exact h

theorem nonconstant [Curve.IsFunctionField ℂ K] (gen : Generates p) :
    ProjectivelyNonconstant p := by
  rintro ⟨d,c,hd,e⟩
  have h : adjoin ℂ (range (fun i => p i / p body)) ≤ ⊥ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.mem_bot.mpr ⟨c i / c body,by
      simp only [map_div₀,e,mul_div_mul_left _ _ hd]⟩
  rw [show adjoin ℂ _ = ⊤ from gen] at h
  obtain ⟨t,ht⟩ := Curve.IsFunctionField.exists_isSeparating (k := ℂ) (K := K)
  obtain ⟨a,ea⟩ := IntermediateField.mem_bot.mp (h (IntermediateField.mem_top (F := ℂ) (x := t)))
  exact ht.transcendental (ea ▸ isAlgebraic_algebraMap a)

end CuboidHeight.Comparison
