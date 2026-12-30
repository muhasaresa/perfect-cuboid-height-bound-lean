import Lib.Curve.Extension.BaseChange
import Lib.Curve.Divisor.RiemannRoch
import RiemannRoch.CoordinateFree.RiemannRoch

/-! Comparison of the two independently developed genus notions.
A place in abc-lean is a normalized valuation. The coordinate-free
Riemann–Roch library uses its valuation ring with a discrete value group.
All divisor spaces agree under this equivalence. -/

noncomputable section
namespace CuboidHeight.Comparison

open MonoidWithZeroHom
open WithZero

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def toCurve (v : FunctionField.Place k K) : Curve.Place k K :=
  ⟨v.valuation, v.normalization.surjective.comp
    (ValueGroup₀.restrict₀_surjective (.ofClass v.toValuationSubring.valuation)),
    fun _ => Valuation.IsTrivialOn.eq_one _⟩

def ofCurve (P : Curve.Place k K) : FunctionField.Place k K where
  toValuationSubring := P.ring
  ne_top := P.ring_ne_top
  triv_on_k := P.algebraMap_mem_ring
  isDiscrete := by
    have h := Valuation.isEquiv_valuation_valuationSubring P.1
    exact ⟨h.orderMonoidIso₀.symm.trans
      (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt P.1)⟩

def places : FunctionField.Place k K ≃ Curve.Place k K where
  toFun := toCurve
  invFun := ofCurve
  left_inv v := FunctionField.Place.ext v.valuationSubring_valuation
  right_inv P := Curve.Place.eq_of_ring_le (ofCurve P).valuationSubring_valuation.le

theorem degree_ofCurve (P : Curve.Place k K) : (ofCurve P).degree = P.deg := by
  let e : (ofCurve P).residueField ≃ₐ[k] P.ResidueField :=
    { RingEquiv.refl _ with
      commutes' := by
        intro a
        rw [IsScalarTower.algebraMap_apply k (ofCurve P).toValuationSubring,
          IsScalarTower.algebraMap_apply k P.ring P.ResidueField]
        rfl }
  exact e.toLinearEquiv.finrank_eq

theorem degree_places (v : FunctionField.Place k K) : (places v).deg = v.degree := by
  rw [← degree_ofCurve]
  change (places.symm (places v)).degree = v.degree
  rw [Equiv.symm_apply_apply]

def divisors : FunctionField.Divisor k K ≃+ Curve.Divisor k K := Finsupp.domCongr places

theorem degree_divisors (D : FunctionField.Divisor k K) :
    Curve.Divisor.deg (divisors D) = FunctionField.Divisor.deg k K D := by
  classical
  induction D using Finsupp.induction with
  | zero => simp [FunctionField.Divisor.deg]
  | single_add v n D _ _ ih =>
    rw [map_add, map_add, FunctionField.Divisor.deg_add, ih]
    congr 1
    simp [divisors, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      FunctionField.Divisor.deg,Curve.Divisor.deg,Finsupp.weight_apply,degree_places]

theorem sections_divisors (D : FunctionField.Divisor k K) :
    Curve.Divisor.sections (divisors D) = FunctionField.RRspace k K D := by
  ext f
  change (∀ P : Curve.Place k K, P.1 f ≤ exp (divisors D P)) ↔
    (∀ v : FunctionField.Place k K, v.valuation f ≤ exp (D v))
  rw [← places.forall_congr_right]
  simp only [divisors,Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]
  rfl

theorem ell_divisors (D : FunctionField.Divisor k K) :
    Curve.Divisor.ell (divisors D) = FunctionField.ell k K D := by
  unfold Curve.Divisor.ell FunctionField.ell
  rw [sections_divisors]

variable [Curve.IsFunctionField k K] [IsAlgClosed k]

theorem defect_le (D : FunctionField.Divisor k K) :
    FunctionField.defect k K D ≤ Curve.genus k K := by
  have h := Curve.Divisor.deg_add_one_sub_genus_le_ell (divisors D)
  rw [degree_divisors,ell_divisors] at h
  unfold FunctionField.defect
  omega

theorem genus_le : FunctionField.genus k K ≤ Curve.genus k K := by
  apply Int.toNat_le.mpr
  apply csSup_le
  · exact ⟨_,0,rfl⟩
  · rintro _ ⟨D,rfl⟩
    exact defect_le D

theorem large_defect : ∃ D : FunctionField.Divisor k K,
    FunctionField.defect k K D = Curve.genus k K := by
  obtain ⟨P⟩ : Nonempty (Curve.Place k K) := inferInstance
  let A : Curve.Divisor k K := Finsupp.single P (2 * Curve.genus k K)
  have hd : 2 * (Curve.genus k K : ℤ) - 1 ≤ A.deg := by
    simp only [A,Curve.Divisor.deg_single,Curve.Place.deg_eq_one,Nat.cast_one,mul_one]
    omega
  obtain ⟨D,hD⟩ := divisors.surjective A
  rw [← hD] at hd
  have h := Curve.Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg hd
  rw [degree_divisors,ell_divisors] at h
  unfold FunctionField.defect
  exact ⟨D,by omega⟩

/-- Intrinsic Riemann–Roch genus agrees with the dimension of the
regular differentials, over an algebraically closed constant field. -/
theorem genus_eq : FunctionField.genus k K = Curve.genus k K := by
  refine le_antisymm genus_le ?_
  have h : (Curve.genus k K : ℤ) ≤
      sSup {d : ℤ | ∃ D : FunctionField.Divisor k K, FunctionField.defect k K D = d} := by
    refine le_csSup ⟨Curve.genus k K,?_⟩ large_defect
    rintro _ ⟨D,rfl⟩
    exact defect_le D
  exact (Int.toNat_natCast _).symm.le.trans (Int.toNat_le_toNat h)

end CuboidHeight.Comparison
