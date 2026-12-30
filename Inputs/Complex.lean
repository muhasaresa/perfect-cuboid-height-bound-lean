import Inputs.Genus
import Inputs.Compare
import CuboidCurves.ProjectiveSurface

/-! Constant extension and the exact exceptional form on the original
cuboid surface. This comparison uses coordinate fields themselves.
No descent of a complex irreducible component is assumed. -/

noncomputable section
namespace CuboidHeight.Comparison

open Inputs IntermediateField Set MvPolynomial
open CuboidCurves (CuboidVector Coordinates)
open CuboidCurves.Slot (edge face body)

abbrev Mark := CuboidCurves.Slot

def index : Mark → Fin 7
  | .inl j => ![0,1,2] j
  | .inr (.inl j) => ![3,4,5] j
  | .inr (.inr _) => 6

theorem index_surjective : Function.Surjective index := by
  intro i
  fin_cases i
  · exact ⟨edge 0,rfl⟩
  · exact ⟨edge 1,rfl⟩
  · exact ⟨edge 2,rfl⟩
  · exact ⟨face 0,rfl⟩
  · exact ⟨face 1,rfl⟩
  · exact ⟨face 2,rfl⟩
  · exact ⟨body,rfl⟩

theorem equations {K : Type} [Field K] {s : Fin 7 → K} (h : Chart.Equations s) :
    CuboidVector.Equations (s ∘ index) :=
  (CuboidVector.equations_iff_coordinates _).mpr
    ⟨h.faceP.symm, h.faceQ.symm, h.faceR.symm, h.body.symm⟩

/-- Sato's degree-19 exceptional polynomial, also over coefficient rings. -/
def exceptional {A : Type} [CommRing A] (p : Mark → A) : A :=
  p body * ∏ j : Fin 3, p (edge j) * p (face j) *
    (p (edge (j+1)) ^ 2 - p (edge (j+2)) ^ 2) * (p (edge j) ^ 2 + p body ^ 2)

theorem exceptional_map {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (p : Mark → A) : exceptional (φ ∘ p) = φ (exceptional p) := by
  simp only [exceptional,Function.comp_apply,map_mul,map_prod,map_sub,map_pow,map_add]

theorem exceptional_eval {A K : Type} [CommRing A] [CommRing K] [Algebra A K]
    (p : Mark → K) : aeval p (exceptional (X (R := A))) = exceptional p := by
  simp only [exceptional,map_mul,map_prod,map_sub,map_pow,map_add,aeval_X]

theorem strict_rational {q : Fin 7 → ℚ} (h : Chart.Equations q) (hs : Chart.Strict q) :
    exceptional (q ∘ index) ≠ 0 := by
  let p := q ∘ index
  have n : (CuboidVector.toCoordinates p).Nondegenerate :=
    ⟨fun j => ⟨hs _,hs _⟩,hs _⟩
  have avoid := Coordinates.no_nondegenerate_rat_point_on_classified_locus _
    ((CuboidVector.equations_iff_coordinates p).mp (equations h)) n
  change exceptional p ≠ 0
  refine mul_ne_zero n.2 (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (n.1 j).1 (n.1 j).2) ?_) ?_
  · exact sub_ne_zero.mpr fun e =>
      avoid (.inr (.inr (.inl ⟨j+1,j+2,by omega,e⟩)))
  · exact fun e => avoid (.inr (.inr (.inr ⟨j,add_eq_zero_iff_eq_neg.mp e⟩)))

theorem exceptional_generic {K : Type} [Field K] [Algebra Qbar K]
    {s : Fin 7 → K} {q : Fin 7 → ℚ} (hq : Chart.Equations q) (hs : Chart.Strict q)
    (spec : SpecializesOver Qbar s (algebraMap ℚ Qbar ∘ q)) :
    exceptional (s ∘ index) ≠ 0 := by
  intro e
  have h := (spec.comp index) (exceptional (X (R := Qbar))) ((exceptional_eval _).trans e)
  rw [exceptional_eval,Function.comp_assoc,exceptional_map] at h
  exact strict_rational hq hs ((map_eq_zero_iff _ (algebraMap ℚ Qbar).injective).mp h)

def ComplexInput : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℂ E] [Curve.IsFunctionField ℂ E] (p : Mark → E),
    CuboidVector.Equations p → p (face 2) = 1 → adjoin ℂ (range p) = ⊤ →
    exceptional p ≠ 0 → 2 ≤ FunctionField.genus ℂ E

theorem genusInput_of_complex (low : ComplexInput) : GenusInput := by
  intro K _ _ _ s q hs hr hg hq _ hstrict spec
  let _ : Algebra Qbar ℂ := (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := ℂ)).toRingHom.toAlgebra
  obtain ⟨E,_,_,_,_,base⟩ := Curve.exists_isConstantExtension Qbar K ℂ
  obtain ⟨_,_,_⟩ := base.exists_isScalarTower
  let j := IsScalarTower.toAlgHom Qbar K E
  let p := s ∘ index
  have gen : adjoin Qbar (range p) = ⊤ := by
    rw [show range p = range s from index_surjective.range_comp s, hg]
  have h : Chart.Equations (j ∘ s) := by
    constructor <;> simp only [Function.comp_apply,← map_pow,← map_add,hs.faceP,hs.faceQ,hs.faceR,hs.body]
  rw [← base.genus_eq,← genus_eq]
  refine low E (j ∘ p) (equations h) ?_ ?_ ?_
  · change j (s 5) = 1
    rw [hr,map_one]
  · rw [adjoin_range_comp_of_adjoin_eq_top j gen]
    exact base.adjoin_eq_top
  · rw [show j ∘ p = j.toRingHom ∘ p from rfl, exceptional_map]
    exact (map_ne_zero_iff _ j.injective).mpr (exceptional_generic hq hstrict spec)

end CuboidHeight.Comparison
