module

public import HeightKernel.Counts
public import CuboidCurves.ProjectiveCongruence

/-! Count classes by two different raw representatives per class. This
avoids deduplicating matrices or constructing the full image at level four. -/

@[expose] public section

open CuboidCurves CuboidCurves.ComplexBall

namespace CuboidHeight.Certificate

private theorem pairs {T : Type} {n : ℕ} (f : T → ResidueMatrix n)
    (hf : Function.Injective f) (l : List (ResidueMatrix n))
    (h : ∀ x, ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ canonical a = f x ∧ canonical b = f x) :
    Finite T ∧ Nat.card T * 2 ≤ l.length := by
  classical
  choose a ha b hb hne using h
  let p (x : T × Bool) := if x.2 then a x.1 else b x.1
  have hp (x : T × Bool) : p x ∈ l ∧ canonical (p x) = f x.1 := by
    unfold p
    split
    · exact ⟨ha _, (hne _).2.1⟩
    · exact ⟨hb _, (hne _).2.2⟩
  let q (x : T × Bool) : ↥l.toFinset := ⟨p x, List.mem_toFinset.mpr (hp x).1⟩
  have hi : Function.Injective q := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    have he' : p (x, i) = p (y, j) := congrArg Subtype.val he
    have : x = y := hf (((hp (x, i)).2.symm.trans (congrArg canonical he')).trans (hp (y, j)).2)
    subst y
    cases i <;> cases j
    · rfl
    · exact ((hne x).1 he'.symm).elim
    · exact ((hne x).1 he').elim
    · rfl
  have hp' := Nat.card_le_card_of_injective q hi
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := ↥l.toFinset), Fintype.card_coe] at hp'
  exact ⟨Finite.of_injective (fun x => q (x, false))
    (fun _ _ he => congrArg Prod.fst (hi he)), hp'.trans l.toFinset_card_le⟩

private def rot (n : ℕ) := gaussianMap (Int.castRingHom (ZMod n))

private theorem rot_mem {u : Gaussian ℤ} (n : ℕ) (h : u ∈ scalarUnits ℤ) :
    rot n u ∈ scalarUnits (ZMod n) := by
  rw [← gaussianMap_scalarUnits (Int.castRingHom (ZMod n))]
  exact List.mem_map.mpr ⟨u, h, rfl⟩

private theorem cancel (n : ℕ) (g : integralUnitary) {u v : Gaussian (ZMod n)}
    (h : scale u (rawResidue n g) = scale v (rawResidue n g)) : u = v := by
  have eq := congrArg (fun A => matrix A * ((reduceIntegral n g)⁻¹).val) h
  simp only [matrix_scale, matrix_rawResidue, Matrix.smul_mul, Units.mul_inv] at eq
  have h00 := congrArg (fun M => M 0 0) eq
  simpa using h00

private theorem scaled_mem (n : ℕ) (g : integralUnitary) {u : Gaussian ℤ} (hu : u ∈ scalarUnits ℤ) :
    ∃ B : Matrix3 ℤ, IsUnitary B ∧
      integralReduction n B = scale (rot n u) (rawResidue n g) ∧
      integralReduction 2 B = scale (rot 2 u) (rawResidue 2 g) := by
  let A := integralMatrixEquiv.symm g
  refine ⟨scale u A.val, unitary_scalar _ A.property hu, ?_, ?_⟩ <;>
    rw [rawResidue_eq_reduction, integralReduction, changeRing_scale] <;> rfl

theorem two_bound : Finite (CongruenceImage 2) ∧ Nat.card (CongruenceImage 2) ≤ 48 := by
  suffices h : Finite (CongruenceImage 2) ∧ Nat.card (CongruenceImage 2) * 2 ≤ upper2.length by
    rw [length_upper2] at h
    exact ⟨h.1, by omega⟩
  apply pairs representativeTwo representativeTwo_injective
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (projectiveKernel 2) x
  have mem (u : Gaussian ℤ) (hu : u ∈ scalarUnits ℤ) :
      scale (rot 2 u) (rawResidue 2 g) ∈ upper2 := by
    obtain ⟨B, hB, e, _⟩ := scaled_mem 2 g hu
    exact e ▸ mem_upper2 hB
  have h₁ : (1 : Gaussian ℤ) ∈ scalarUnits ℤ := by decide
  have h₂ : (⟨0, 1⟩ : Gaussian ℤ) ∈ scalarUnits ℤ := by decide
  exact ⟨_, mem _ h₁, _, mem _ h₂,
    fun h => (show rot 2 1 ≠ rot 2 ⟨0, 1⟩ by decide +kernel) (cancel _ _ h),
    canonical_two_scale g (rot_mem _ h₁), canonical_two_scale g (rot_mem _ h₂)⟩

private theorem choose_lifts : ∀ u ∈ scalarUnits (ZMod 2),
    ∃ v ∈ scalarUnits ℤ, ∃ w ∈ scalarUnits ℤ,
    rot 4 v ≠ rot 4 w ∧ rot 2 v * u = 1 ∧ rot 2 w * u = 1 := by decide +kernel

theorem fibre_bound : Finite congruenceToTwo.ker ∧ Nat.card congruenceToTwo.ker ≤ 256 := by
  suffices h : Finite congruenceToTwo.ker ∧ Nat.card congruenceToTwo.ker * 2 ≤ liftsOfId.length by
    rw [length_liftsOfId] at h
    exact ⟨h.1, by omega⟩
  apply pairs (fun x : congruenceToTwo.ker => representativeFour x.val)
    (fun _ _ e => Subtype.ext (representativeFour_injective e))
  rintro ⟨x, hx⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (projectiveKernel 4) x
  have hg : QuotientGroup.mk' (projectiveKernel 2) g =
      QuotientGroup.mk' (projectiveKernel 2) 1 := by
    rw [map_one]
    exact hx
  obtain ⟨u, hu, he⟩ := (congruence_eq_iff_scale 2 g 1).mp hg
  rw [rawResidue_one] at he
  obtain ⟨v, hv, w, hw, hvw, ev, ew⟩ := choose_lifts u hu
  have mem (a : Gaussian ℤ) (ha : a ∈ scalarUnits ℤ) (ea : rot 2 a * u = 1) :
      scale (rot 4 a) (rawResidue 4 g) ∈ liftsOfId := by
    obtain ⟨B, hB, e, e'⟩ := scaled_mem 4 g ha
    rw [← e]
    apply mem_liftsOfId hB
    rw [e', he]
    apply matrix_injective
    simp only [matrix_scale, smul_smul, ea, one_smul]
  exact ⟨_, mem _ hv ev, _, mem _ hw ew, fun h => hvw (cancel _ _ h),
    canonical_four_scale g (rot_mem _ hv), canonical_four_scale g (rot_mem _ hw)⟩

theorem four_equation : Nat.card (CongruenceImage 4) =
    Nat.card (CongruenceImage 2) * Nat.card congruenceToTwo.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup congruenceToTwo.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
      congruenceToTwo congruenceToTwo_surjective).toEquiv]

theorem four_bound : Finite (CongruenceImage 4) ∧ Nat.card (CongruenceImage 4) ≤ 12288 := by
  let e := (QuotientGroup.quotientKerEquivOfSurjective
    congruenceToTwo congruenceToTwo_surjective).toEquiv
  let := two_bound.1
  let := fibre_bound.1
  let := Finite.of_equiv _ e.symm
  refine ⟨Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup
    (s := congruenceToTwo.ker)).symm, ?_⟩
  rw [four_equation]
  exact Nat.mul_le_mul two_bound.2 fibre_bound.2

end CuboidHeight.Certificate
