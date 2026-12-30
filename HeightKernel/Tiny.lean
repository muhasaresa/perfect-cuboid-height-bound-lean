module

public import HeightKernel.Coverage

/-! The eight square-subgroup candidates. Every one is a product of
two explicit squares and all products stay in the table. -/

@[expose] public section

open CuboidCurves

namespace CuboidHeight.Certificate

theorem mem_f4_key (A : ResidueMatrix 4) : A ∈ f4 ↔ residueKey A ∈ tiny :=
  table_key (by decide : 4 ≤ 4) tiny_order.2.2 A

theorem size_f4 : f4.size = 8 :=
  (size_table 4 tiny_order.2.1 tiny_order.2.2).trans tiny_order.1

theorem one_f4 : scalarOne 4 ∈ f4 := by
  rw [mem_f4_key]
  decide +kernel

def squared (i : ℕ) : ResidueMatrix 4 := projectiveMul (decode 4 i) (decode 4 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem products_checked : products.map Prod.fst = tiny ∧
    ∀ p ∈ products, p.2.1 ∈ bigKeys ∧ p.2.2 ∈ bigKeys ∧
      projectiveMul (squared p.2.1) (squared p.2.2) = decode 4 p.1 := by
  decide +kernel

theorem lifts_f4 (A : ResidueMatrix 4) (ha : A ∈ f4) :
    ∃ B ∈ k4, ∃ C ∈ k4, projectiveMul (projectiveMul B B) (projectiveMul C C) = A := by
  obtain ⟨k, hk, rfl⟩ := (mem_table (n := 4) (keys := tiny)).mp ha
  rw [← products_checked.1] at hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  obtain ⟨hi, hj, h⟩ := products_checked.2 p hp
  exact ⟨_, (mem_table (n := 4) (keys := bigKeys)).mpr ⟨_, hi, rfl⟩,
    _, (mem_table (n := 4) (keys := bigKeys)).mpr ⟨_, hj, rfl⟩, h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem closed_checked : ∀ i ∈ tiny, ∀ j ∈ tiny,
    residueKey (projectiveMul (decode 4 i) (decode 4 j)) ∈ tiny := by
  decide +kernel

theorem mul_f4 {A B : ResidueMatrix 4} (ha : A ∈ f4) (hb : B ∈ f4) : projectiveMul A B ∈ f4 := by
  obtain ⟨i, hi, rfl⟩ := (mem_table (n := 4) (keys := tiny)).mp ha
  obtain ⟨j, hj, rfl⟩ := (mem_table (n := 4) (keys := tiny)).mp hb
  exact (mem_f4_key _).mpr (closed_checked i hi j hj)

end CuboidHeight.Certificate
