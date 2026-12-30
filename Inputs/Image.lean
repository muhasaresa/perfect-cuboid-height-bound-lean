import Inputs.CurveField
import CuboidCurves.ProjectiveBallClassification

/-! The degree-19 form excludes the image of every low-genus curve
supplied by the classification theorem, using cofinally many places.
We need no assertion on the fibres of a normalization at the rational point. -/

noncomputable section
namespace CuboidHeight.Comparison

open Set Filter
open CuboidCurves (CuboidVector ProjectiveCuboid Coordinates CurveLabel)
open CuboidCurves.Slot (edge face body)
open CuboidCurves.GaussBonnet CuboidCurves.GaussBonnet.CuboidSections
open scoped Polynomial RatFunc CuboidCurves.ProjectiveCuboid

theorem unclassified {p : Mark → ℂ} (hn : exceptional p ≠ 0) :
    ¬(CuboidVector.toCoordinates p).ClassifiedLocus := by
  have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hn)
  simp only [Finset.mem_univ,forall_const,mul_ne_zero_iff,sub_ne_zero,ne_eq,
    add_eq_zero_iff_eq_neg] at h
  rintro (a | ⟨i,a | a⟩ | ⟨i,j,hij,a⟩ | ⟨i,a⟩)
  · exact body_ne hn a
  · exact (h i).1.1.1 a
  · exact (h i).1.1.2 a
  · obtain ⟨l,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := Coordinates.exists_eq_cyclic i j hij
    · exact (h l).1.2 a
    · exact (h l).1.2 a.symm
  · exact (h i).2 a

section
variable {K : Type} [Field K] [Algebra ℂ K] [Algebra ℂ[X] K] [Algebra ℂ⟮X⟯ K]
  [IsScalarTower ℂ ℂ[X] K] [IsScalarTower ℂ[X] ℂ⟮X⟯ K] [FunctionField ℂ K]
  [Algebra.IsSeparable ℂ⟮X⟯ K] {p : Mark → K}

theorem image_ne [Curve.IsFunctionField ℂ K] (he : Equations p)
    (hn : exceptional p ≠ 0) (l : CurveLabel) :
    imageCurve p he ≠ ProjectiveCuboid.curveLocus l := by
  intro h
  let _ : Infinite (FunctionField.Place ℂ K) :=
    Infinite.of_injective places.symm places.symm.injective
  obtain ⟨v,hv,hx⟩ := ((regularPlaces_large p (outside hn)).and
    (eventually_residueValue_ne_zero hn)).exists
  have e := (specialize_polynomial v p hv.1 (exceptional (MvPolynomial.X (R := ℂ)))).2
  rw [exceptional_eval,exceptional_eval] at e
  rw [e] at hx
  have hm : projectiveValue p he ⟨v,hv⟩ ∈ imageCurve p he :=
    subset_closure (mem_range_self _)
  rw [h] at hm
  have eq := (CuboidVector.equations_iff_coordinates _).mp (evaluated_equations p he v hv)
  exact unclassified hx
    ((Coordinates.classified_iff_exists_curve eq Complex.I_sq Coordinates.complexSqrtTwo_sq).mpr
      ⟨l,(ProjectiveCuboid.mk_mem_curveLocus_iff _ _ _).mp hm⟩)

theorem genus_of_pullback [Curve.IsFunctionField ℂ K] (he : Equations p)
    (hn : exceptional p ≠ 0) (hg : Generates p) (hp : AdmitsBallPullback p) :
    2 ≤ FunctionField.genus ℂ K := by
  by_contra! low
  obtain ⟨_,_,l,e,_⟩ := hp.classified he (outside hn) (nonconstant hg) hg (by omega)
  exact image_ne he hn _ e

end

def Pullbacks : Prop :=
  ∀ {K : Type} [Field K] [Algebra ℂ K] [Algebra ℂ[X] K] [Algebra ℂ⟮X⟯ K]
    [IsScalarTower ℂ ℂ[X] K] [IsScalarTower ℂ[X] ℂ⟮X⟯ K] [FunctionField ℂ K]
    [Algebra.IsSeparable ℂ⟮X⟯ K] {p : Mark → K},
      ProjectivelyNonconstant p → boundaryQuartic p ≠ 0 → AdmitsBallPullback p

theorem complex_of_pullbacks (H : Pullbacks) : ComplexInput := by
  intro K _ _ _ p he hr hgen hn
  obtain ⟨D⟩ := field_data (K := K)
  let _ := D.poly
  let _ := D.rat
  let _ := D.polyTower
  let _ := D.ratTower
  let _ := D.finite
  let _ := D.separable
  have g := generates hr (body_ne hn) hgen
  exact genus_of_pullback ((equations_iff _).mpr he) hn g (H (nonconstant g) (outside hn))

end CuboidHeight.Comparison
