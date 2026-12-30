module

public import HeightKernel.CuspImage

/-! Recover the translation, central and rotation tables by substituting
the parity rules into their bounded list computations. -/

@[expose] public section

open CuboidCurves CuboidCurves.Cusps

namespace CuboidHeight.Certificate

private theorem range_cases (v : Gaussian ℤ) (hv : v ∈ scalarUnits ℤ)
    (a : ℕ) (ha : a ∈ List.range 4) (b : ℕ) (hb : b ∈ List.range 4)
    (t : ℕ) (ht : t ∈ List.range 4) :
    k4.contains (cuspResidue v a b t) = inK v a b t ∧
    f4.contains (cuspResidue v a b t) = inF v a b t := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact motion_pair ⟨i, by simpa [scalarUnits] using hi⟩ ⟨a, List.mem_range.mp ha⟩
    ⟨b, List.mem_range.mp hb⟩ ⟨t, List.mem_range.mp ht⟩

private theorem any_eq {p q : ℕ → Bool} (h : ∀ x ∈ List.range 4, p x = q x) :
    (List.range 4).any p = (List.range 4).any q := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact exists_congr fun x => and_congr_right fun hx => by rw [h x hx]

private def tables (p : Gaussian ℤ → ℕ → ℕ → ℕ → Bool) :=
  let translations := (List.range 4).flatMap fun a =>
    (List.range 4).filterMap fun b =>
      if (a+b)%2 == 0 && (List.range 4).any (p 1 a b) then some (a,b) else none
  let centers := (List.range 4).filter (p 1 0 0)
  let rotations := (scalarUnits ℤ).filter fun u =>
    (List.range 4).any fun a => (List.range 4).any fun b =>
      (a+b)%2 == 0 && (List.range 4).any (p u a b)
  (translations, centers, rotations)

private theorem table_model (s : ResidueSet 4) (p : Gaussian ℤ → ℕ → ℕ → ℕ → Bool)
    (h : ∀ u ∈ scalarUnits ℤ, ∀ a ∈ List.range 4, ∀ b ∈ List.range 4, ∀ t ∈ List.range 4,
      s.contains (cuspResidue u a b t) = p u a b t) :
    (translationTable s, centralTable s, rotationTable s) = tables p := by
  have one : (1 : Gaussian ℤ) ∈ scalarUnits ℤ := by decide
  have zero : 0 ∈ List.range 4 := by decide
  unfold tables translationTable centralTable rotationTable
  simp only [Prod.mk.injEq]
  constructor
  · apply List.flatMap_congr
    intro a ha
    apply List.filterMap_congr
    intro b hb
    unfold translationAllowed
    rw [any_eq (p := fun t => s.contains (cuspResidue 1 a b t))
      (q := p 1 a b) (h 1 one a ha b hb)]
  · constructor
    · exact List.filter_congr (h 1 one 0 zero 0 zero)
    · apply List.filter_congr
      intro u hu
      unfold rotationAllowed
      apply any_eq
      intro a ha
      apply any_eq
      intro b hb
      exact congrArg (fun r => ((a + b) % 2 == 0) && r)
        (any_eq (p := fun t => s.contains (cuspResidue u a b t))
          (q := p u a b) (h u hu a ha b hb))

private theorem kTables :
    (translationTable k4, centralTable k4, rotationTable k4) =
      ([(0,0), (0,2), (2,0), (2,2)], [0, 2], scalarUnits ℤ) := by
  refine (table_model k4 inK fun u hu a ha b hb t ht =>
    (range_cases u hu a ha b hb t ht).1).trans ?_
  decide +kernel

private theorem fTables :
    (translationTable f4, centralTable f4, rotationTable f4) =
      ([(0,0), (2,2)], [0], [1, -1]) := by
  refine (table_model f4 inF fun u hu a ha b hb t ht =>
    (range_cases u hu a ha b hb t ht).2).trans ?_
  decide +kernel

theorem full_cusp_tables :
    cuspImage.size = 8 ∧ cuspImage.contains z2 = true ∧
    translationTable k4 = [(0,0), (0,2), (2,0), (2,2)] ∧
    translationTable f4 = [(0,0), (2,2)] ∧
    centralTable k4 = [0, 2] ∧ centralTable f4 = [0] ∧
    (rotationTable k4).length = 4 ∧ rotationTable f4 = [1, -1] := by
  have hz : cuspImage.contains z2 = true := List.all_eq_true.mp cusp_contains_center z2 z2_mem_center
  have hk := kTables
  have hf := fTables
  simp only [Prod.mk.injEq] at hk hf
  exact ⟨cusp_size, hz, hk.1, hf.1, hk.2.1, hf.2.1, by rw [hk.2.2]; rfl, hf.2.2⟩

theorem translation_cases :
    (∀ a b : Fin 4, (∃ t : Fin 4, k4.contains (cuspResidue 1 a.val b.val t.val) = true) ↔
      a.val % 2 = 0 ∧ b.val % 2 = 0) ∧
    (∀ a b : Fin 4, (∃ t : Fin 4, f4.contains (cuspResidue 1 a.val b.val t.val) = true) ↔
      a.val % 2 = 0 ∧ a = b) ∧
    (∀ t : Fin 4, k4.contains (cuspResidue 1 0 0 t.val) = true ↔ t.val % 2 = 0) ∧
    (∀ t : Fin 4, f4.contains (cuspResidue 1 0 0 t.val) = true ↔ t.val = 0) := by
  have hk (a b t : Fin 4) : k4.contains (cuspResidue 1 a.val b.val t.val) =
      inK 1 a.val b.val t.val := (motion_pair 0 a b t).1
  have hf (a b t : Fin 4) : f4.contains (cuspResidue 1 a.val b.val t.val) =
      inF 1 a.val b.val t.val := (motion_pair 0 a b t).2
  have hk' (t : Fin 4) : k4.contains (cuspResidue 1 0 0 t.val) =
      inK 1 0 0 t.val := hk 0 0 t
  have hf' (t : Fin 4) : f4.contains (cuspResidue 1 0 0 t.val) =
      inF 1 0 0 t.val := hf 0 0 t
  simp only [hk, hf, hk', hf']
  decide +kernel

theorem membership_cases (u a b t : Fin 4) :
    (k4.contains (bounded u a b t) = true ↔
      (a.val : ℤ) % 2 = 0 ∧ (b.val : ℤ) % 2 = 0 ∧ (t.val : ℤ) % 2 = 0) ∧
    (f4.contains (bounded u a b t) = true ↔
      (rotationAt u = 1 ∨ rotationAt u = -1) ∧
      (a.val : ℤ) = (b.val : ℤ) ∧ (a.val : ℤ) % 2 = 0 ∧ (t.val : ℤ) = 0) := by
  rw [(motion_pair u a b t).1, (motion_pair u a b t).2, inK, inF]
  simp only [decide_eq_true_eq, iff_self, and_self]

end CuboidHeight.Certificate
