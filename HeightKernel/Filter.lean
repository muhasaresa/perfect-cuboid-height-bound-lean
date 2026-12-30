module

public import HeightKernel.Exact

/-! Convert hash-set filtering to computations on the 48 distinct
level-two representatives, independently of any hash iteration order. -/

@[expose] public section

open CuboidCurves

namespace CuboidHeight.Certificate

private theorem small_perm : g2.toList.Perm (smallKeys.map (decode 2)) := by
  have nd : g2.toList.Nodup := by
    simpa only [List.nodup_iff_pairwise_ne, beq_eq_false_iff_ne] using g2.distinct_toList
  have d : (smallKeys.map (decode 2)).Nodup := by
    apply List.Nodup.map_on
    · intro i hi j hj e
      exact ((small_spec i hi).1.symm.trans (congrArg residueKey e)).trans (small_spec j hj).1
    · exact small_order.2.pairwise.imp (fun h => ne_of_lt h)
  apply (List.perm_ext_iff_of_nodup nd d).mpr
  intro a
  rw [Std.HashSet.mem_toList, List.mem_map]
  exact mem_table (keys := smallKeys)

def filtered (p : ResidueMatrix 2 → Bool) := (smallKeys.map (decode 2)).filter p

theorem filter_size (p : ResidueMatrix 2 → Bool) :
    (g2.filter p).size = (filtered p).length := by
  rw [← Std.HashSet.length_toList]
  exact (Std.HashSet.toList_filter.trans (small_perm.filter p)).length_eq

theorem filter_all (p q : ResidueMatrix 2 → Bool) (h : (filtered p).all q = true) :
    (g2.filter p).toList.all q = true :=
  List.all_eq_true.mpr fun a ha => List.all_eq_true.mp h a
    ((Std.HashSet.toList_filter.trans (small_perm.filter p)).mem_iff.mp ha)

end CuboidHeight.Certificate
