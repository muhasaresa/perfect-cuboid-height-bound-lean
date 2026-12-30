module

public import HeightKernel.Exact
public import HeightKernel.Tiny

/-! Transport the characteristic and involution checks through table
membership. The two negative controls are checked separately. -/

@[expose] public section

open CuboidCurves

namespace CuboidHeight.Certificate

theorem mem_k4_key (A : ResidueMatrix 4) : A ∈ k4 ↔ residueKey A ∈ bigKeys :=
  table_key (by decide : 4 ≤ 4) (fun k h => (big_spec k h).1) A

theorem k4_checks {A : ResidueMatrix 4} (h : A ∈ k4) :
    (projectiveModTwo A = scalarOne 2 ∨ projectiveModTwo A = z2) ∧
    forbiddenCharacteristic A = false ∧ planeTest A = true := by
  obtain ⟨k, hk, rfl⟩ := (mem_table (n := 4) (keys := bigKeys)).mp h
  obtain ⟨hm, hf, hp, _⟩ := (big_spec k hk).2.2
  exact ⟨by simpa only [center2, List.mem_cons, List.not_mem_nil, or_false] using hm, hf, hp⟩

theorem plane_checked : k4.toList.all planeTest = true :=
  List.all_eq_true.mpr fun _ h => (k4_checks (Std.HashSet.mem_toList.mp h)).2.2

theorem torsion_checked :
    (center2.all (fun A => A == scalarOne 2 || A == z2)) = true ∧
    (k4.toList.all fun A =>
      (projectiveModTwo A == scalarOne 2 || projectiveModTwo A == z2) &&
      !forbiddenCharacteristic A) = true ∧
    forbiddenCharacteristic (integralReduction 4 firstControl) = true ∧
    forbiddenCharacteristic (integralReduction 4 secondControl) = true ∧
    k4.contains (canonical (integralReduction 4 firstControl)) = false ∧
    k4.contains (canonical (integralReduction 4 secondControl)) = false := by
  refine ⟨by decide +kernel, List.all_eq_true.mpr fun A hA => ?_, ?_⟩
  · obtain ⟨ha, hb, _⟩ := k4_checks (Std.HashSet.mem_toList.mp hA)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
    exact ⟨ha, hb⟩
  · simp only [← Bool.not_eq_true, Std.HashSet.contains_iff_mem, mem_k4_key]
    set_option maxRecDepth 8192 in decide +kernel

def specialTest (A : ResidueMatrix 4) : Bool :=
  (scalarUnits (ZMod 4)).all fun u =>
    let M := scale u A
    decide ((coefficients M).2.2 = 1 →
      multiply M M = identity ∧ modTwo M = identity ∧ ∀ i : Fin 3, atEntry M i i = 1)

theorem special_checked : f4.toList.all specialTest = true := by
  have hall : ∀ k ∈ tiny, specialTest (decode 4 k) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro A h
  obtain ⟨k, hk, rfl⟩ := (mem_table (n := 4) (keys := tiny)).mp (Std.HashSet.mem_toList.mp h)
  exact hall k hk

end CuboidHeight.Certificate
