module

public import HeightKernel.Motion

/-! The level-two image of all bounded cusp motions. The finite witnesses
give the reverse inclusion, while the motion computation gives inclusion
for every choice of the four parameters satisfying the norm condition. -/

@[expose] public section

open CuboidCurves CuboidCurves.Cusps

namespace CuboidHeight.Certificate

theorem cusp_order : cuspKeys.length = 8 ∧ cuspKeys.IsChain (· < ·) ∧
    ∀ k ∈ cuspKeys, residueKey (decode 2 k) = k := by decide +kernel

theorem cusp_key (A : ResidueMatrix 2) : A ∈ cuspImage ↔ residueKey A ∈ cuspKeys :=
  table_key (by decide : 2 ≤ 4) cusp_order.2.2 A

theorem cusp_size : cuspImage.size = 8 :=
  (size_table 2 cusp_order.2.1 cusp_order.2.2).trans cusp_order.1

theorem cusp_contains_center : (center2.all fun r => cuspImage.contains r) = true := by
  simp only [List.all_eq_true, Std.HashSet.contains_iff_mem, cusp_key]
  decide +kernel

def coversCusp (r : ResidueMatrix 2) : Bool :=
  (List.finRange 4).any fun u =>
    (List.finRange 4).any fun a => (List.finRange 4).any fun b =>
      evenNorm a b && (List.finRange 4).any fun t => projectiveModTwo (bounded u a b t) == r

private theorem cusp_witnesses : ∀ p ∈ cuspWitnesses,
    evenNorm p.2.2.1 p.2.2.2.1 = true ∧
    projectiveModTwo (bounded p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) = decode 2 p.1 := by
  decide +kernel

theorem cusp_covered : cuspImage.toList.all coversCusp = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨k, hk, rfl⟩ := (mem_table (n := 2) (keys := cuspKeys)).mp (Std.HashSet.mem_toList.mp hr)
  obtain ⟨⟨k,u,a,b,t⟩, hp, rfl⟩ := List.mem_map.mp hk
  obtain ⟨h, e⟩ := cusp_witnesses _ hp
  exact List.any_eq_true.mpr ⟨u, List.mem_finRange _,
    List.any_eq_true.mpr ⟨a, List.mem_finRange _,
    List.any_eq_true.mpr ⟨b, List.mem_finRange _, (Bool.and_eq_true _ _).mpr ⟨h,
    List.any_eq_true.mpr ⟨t, List.mem_finRange _, beq_iff_eq.mpr e⟩⟩⟩⟩⟩

def inK (_ : Gaussian ℤ) (a b t : ℕ) : Bool :=
  decide ((a : ℤ) % 2 = 0 ∧ (b : ℤ) % 2 = 0 ∧ (t : ℤ) % 2 = 0)

def inF (u : Gaussian ℤ) (a b t : ℕ) : Bool :=
  decide ((u = 1 ∨ u = -1) ∧ (a : ℤ) = (b : ℤ) ∧ (a : ℤ) % 2 = 0 ∧ (t : ℤ) = 0)

theorem motion_pair (u a b t : Fin 4) :
    k4.contains (bounded u a b t) = inK (rotationAt u) a.val b.val t.val ∧
    f4.contains (bounded u a b t) = inF (rotationAt u) a.val b.val t.val := by
  have h := motion_verified u a b t
  simp only [motionTest, Bool.and_eq_true, beq_iff_eq] at h
  constructor
  · rw [Bool.eq_iff_iff, Std.HashSet.contains_iff_mem, mem_k4_key, ← List.contains_iff_mem, h.1]
    rfl
  · rw [Bool.eq_iff_iff, Std.HashSet.contains_iff_mem, mem_f4_key, ← List.contains_iff_mem, h.2.1]
    rfl

theorem cusp_contains (u a b t : Fin 4) (he : evenNorm a b = true) :
    cuspImage.contains (projectiveModTwo (bounded u a b t)) = true := by
  have h := motion_verified u a b t
  simp only [motionTest, Bool.and_eq_true] at h
  rw [Std.HashSet.contains_iff_mem, cusp_key]
  simpa only [he, Bool.not_true, Bool.false_or, List.contains_iff_mem] using h.2.2

end CuboidHeight.Certificate
