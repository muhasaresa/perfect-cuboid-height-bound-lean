module

public import HeightKernel.Coverage
public import HeightKernel.Verified

/-! Exhaustion of the two smaller images and exactness of the level-four
cardinality, without constructing the set of all level-four classes. -/

@[expose] public section

open CuboidCurves CuboidCurves.ComplexBall

namespace CuboidHeight.Certificate

theorem small_spec (k : ℕ) (hk : k ∈ smallKeys) :
    residueKey (decode 2 k) = k ∧ (∃ x, representativeTwo x = decode 2 k) ∧
    projectiveMul z2 (decode 2 k) = projectiveMul (decode 2 k) z2 ∧
    (commutesWithGenerators (decode 2 k) = true → decode 2 k = scalarOne 2 ∨ decode 2 k = z2) := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
  have h := List.all_eq_true.mp small_ok r hr
  simp only [checkTwo, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hk, g, hg⟩ := lift_spec h.1
  exact ⟨hk, ⟨QuotientGroup.mk' (projectiveKernel 2) g, hg⟩, h.2⟩

theorem two_exact : Nat.card (CongruenceImage 2) = 48 ∧
    ∀ A, A ∈ g2 ↔ ∃ x, representativeTwo x = A := by
  let := two_bound.1
  exact cover representativeTwo representativeTwo_injective small_order.1 small_order.2
    (fun k hk => ⟨(small_spec k hk).1, (small_spec k hk).2.1⟩) two_bound.2

theorem center_subset {A : ResidueMatrix 2} (h : A ∈ center2) : A ∈ g2 := by
  have keys : ∀ x ∈ center2, residueKey x ∈ smallKeys := by decide +kernel
  exact (table_key (by decide : 2 ≤ 4) (fun k hk => (small_spec k hk).1) A).mpr (keys A h)

theorem central_test (x : CongruenceImage 2) :
    representativeTwo x ∈ center2 ↔ x ∈ Subgroup.center (CongruenceImage 2) := by
  have data (y : CongruenceImage 2) :
      projectiveMul z2 (representativeTwo y) = projectiveMul (representativeTwo y) z2 ∧
      (commutesWithGenerators (representativeTwo y) = true →
        representativeTwo y = scalarOne 2 ∨ representativeTwo y = z2) := by
    have hm : representativeTwo y ∈ table 2 smallKeys := (two_exact.2 _).mpr ⟨y, rfl⟩
    obtain ⟨k, hk, e⟩ := mem_table.mp hm
    rw [← e]
    exact (small_spec k hk).2.2
  rw [Subgroup.mem_center_iff]
  simp only [center2, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (hx | hx) y
    · have h : x = 1 := representativeTwo_injective (hx.trans representativeTwo_one.symm)
      rw [h, mul_one, one_mul]
    · apply representativeTwo_injective
      rw [representativeTwo_mul, representativeTwo_mul, hx]
      exact (data y).1.symm
  · intro hx
    apply (data x).2
    apply List.all_eq_true.mpr
    intro B hB
    let y := QuotientGroup.mk' (projectiveKernel 2) (integralMatrixEquiv ⟨B, generators_unitary B hB⟩)
    have he : representativeTwo y = canonical (integralReduction 2 B) := by
      unfold y
      rw [representativeTwo_mk, rawResidue_eq_reduction, Equiv.symm_apply_apply]
    apply beq_iff_eq.mpr
    rw [← he, ← representativeTwo_mul, ← representativeTwo_mul, hx y]

private theorem center_bound : Nat.card (Subgroup.center (CongruenceImage 2)) ≤ 2 := by
  let s : Finset (ResidueMatrix 2) := {scalarOne 2, z2}
  have mem (x : Subgroup.center (CongruenceImage 2)) : representativeTwo x.val ∈ s := by
    simpa only [s, Finset.mem_insert, Finset.mem_singleton, center2, List.mem_cons,
      List.not_mem_nil, or_false] using (central_test x.val).mpr x.property
  let f (x : Subgroup.center (CongruenceImage 2)) : ↥s := ⟨_, mem x⟩
  have hi : Function.Injective f := fun _ _ h =>
    Subtype.ext (representativeTwo_injective (congrArg Subtype.val h))
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe] at hc
  exact hc.trans Finset.card_le_two

abbrev centralPreimage := (Subgroup.center _).comap congruenceToTwo

theorem index_bound : 24 ≤ centralPreimage.index := by
  rw [centralPreimage, Subgroup.index_comap_of_surjective _ congruenceToTwo_surjective]
  have h := Nat.mul_le_mul_right (Subgroup.center (CongruenceImage 2)).index center_bound
  rw [Subgroup.card_mul_index, two_exact.1] at h
  omega

theorem preimage_bound : Nat.card centralPreimage ≤ 512 := by
  have h := Nat.mul_le_mul_left (Nat.card centralPreimage) index_bound
  rw [Subgroup.card_mul_index] at h
  have h' := h.trans four_bound.2
  omega

theorem big_spec (k : ℕ) (hk : k ∈ bigKeys) :
    residueKey (decode 4 k) = k ∧
    (∃ x : centralPreimage, representativeFour x.val = decode 4 k) ∧
    projectiveModTwo (decode 4 k) ∈ center2 ∧
    forbiddenCharacteristic (decode 4 k) = false ∧
    planeTest (decode 4 k) = true ∧
    residueKey (projectiveMul (decode 4 k) (decode 4 k)) ∈ tiny := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
  have h := List.all_eq_true.mp big_ok r hr
  simp only [checkFour, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.contains_iff_mem] at h
  obtain ⟨hk, g, hg⟩ := lift_spec h.1
  have hm : projectiveModTwo (decode 4 r.1) ∈ center2 := by
    simpa only [center2, List.mem_cons, List.not_mem_nil, or_false] using h.2.1
  let x := QuotientGroup.mk' (projectiveKernel 4) g
  have hx : representativeFour x = decode 4 r.1 := hg
  have hc : x ∈ centralPreimage := by
    rw [centralPreimage, Subgroup.mem_comap, ← central_test, representativeTwo_congruenceToTwo, hx]
    exact hm
  exact ⟨hk, ⟨⟨x, hc⟩, hx⟩, hm, h.2.2⟩

theorem preimage_exact : Nat.card centralPreimage = 512 ∧
    ∀ A, A ∈ k4 ↔ ∃ x : centralPreimage, representativeFour x.val = A := by
  let := four_bound.1
  exact cover (fun x : centralPreimage => representativeFour x.val)
    (fun _ _ h => Subtype.ext (representativeFour_injective h)) big_order.1 big_order.2
    (fun k hk => ⟨(big_spec k hk).1, (big_spec k hk).2.1⟩) preimage_bound

theorem four_exact : Nat.card (CongruenceImage 4) = 12288 := by
  apply le_antisymm four_bound.2
  have h := Nat.mul_le_mul_left (Nat.card centralPreimage) index_bound
  rw [Subgroup.card_mul_index, preimage_exact.1] at h
  exact h

theorem ker_exact : Nat.card congruenceToTwo.ker = 256 := by
  have h := four_equation
  rw [four_exact, two_exact.1] at h
  omega

end CuboidHeight.Certificate
