module

public import HeightKernel.CuspDecode
public import CuboidCurves.CongruenceSubgroups

/-! Count the level-four stabilizer and its intersection with F. The
relative index formula gives the order of their join directly. -/

@[expose] public section

open CuboidCurves CuboidCurves.Cusps CuboidCurves.ComplexBall

namespace CuboidHeight.Certificate

def motions : List Parameters :=
  (List.finRange 4).flatMap fun u => (List.finRange 4).flatMap fun a =>
    (List.finRange 4).flatMap fun b =>
      if evenNorm a b then (List.finRange 4).map (fun t => (u,a,b,t)) else []

def serial (p : Parameters) := 64*p.1.val + 16*p.2.1.val + 4*p.2.2.1.val + p.2.2.2.val

def comesFromF (p : Parameters) : Bool :=
  inF (rotationAt p.1) p.2.1.val p.2.2.1.val p.2.2.2.val

set_option maxRecDepth 8192 in
private theorem parameter_counts :
    motions.length = 128 ∧ (motions.map serial).IsChain (· < ·) ∧
    (motions.filter comesFromF).length = 4 := by decide +kernel

theorem motion_list : motions.map residue =
    (List.finRange 4).flatMap fun u => (List.finRange 4).flatMap fun a =>
      (List.finRange 4).flatMap fun b =>
        if evenNorm a b then (List.finRange 4).map (bounded u a b) else [] := by
  simp only [motions, List.map_flatMap]
  apply List.flatMap_congr
  intro u _
  apply List.flatMap_congr
  intro a _
  apply List.flatMap_congr
  intro b _
  split
  · simp only [List.map_map, Function.comp_def, residue]
  · rfl

theorem motions_nodup : (motions.map residue).Nodup := by
  have he (p : Parameters) (hp : p ∈ motions) : evenNorm p.2.1 p.2.2.1 = true := by
    obtain ⟨u, _, h⟩ := List.mem_flatMap.mp hp
    obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
    by_cases hb : evenNorm a b = true
    · rw [ite_eq_left hb] at h
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
      exact hb
    · rw [ite_eq_right hb] at h
      cases h
  apply List.Nodup.map_on
  · intro p hp q hq h
    exact ((recover_residue p (he p hp)).symm.trans (congrArg recover h)).trans
      (recover_residue q (he q hq))
  · exact List.Nodup.of_map serial (parameter_counts.2.1.pairwise.imp (fun h => ne_of_lt h))

private theorem count_image (H : Subgroup (CongruenceImage 4)) (l : List (ResidueMatrix 4))
    (hd : l.Nodup) (h : ∀ A, A ∈ l ↔ ∃ x ∈ H, representativeFour x = A) :
    Nat.card H = l.length := by
  let f (x : H) := representativeFour x.val
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (representativeFour_injective e)
  have hm (A) : A ∈ Std.HashSet.ofList l ↔ ∃ x, f x = A := by
    rw [Std.HashSet.mem_ofList, List.contains_iff_mem, h]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨x,hx⟩, e⟩, fun ⟨x, e⟩ => ⟨x, x.property, e⟩⟩
  rw [card_of_representative_table (Std.HashSet.ofList l) f hi hm, Std.HashSet.size_ofList]
  simpa only [beq_eq_false_iff_ne, List.nodup_iff_pairwise_ne] using hd

private theorem count_intersection (H : Subgroup (CongruenceImage 4))
    (h : ∀ A, A ∈ motions.map residue ↔ ∃ x ∈ H, representativeFour x = A) :
    Nat.card ↥(FFour ⊓ H) = 4 := by
  let p (A : ResidueMatrix 4) := f4.contains A
  have hp : p ∘ residue = comesFromF := by
    funext q
    exact (motion_pair q.1 q.2.1 q.2.2.1 q.2.2.2).2
  have hf : ((motions.map residue).filter p).length = 4 := by
    rw [List.filter_map, hp, List.length_map, parameter_counts.2.2]
  refine (count_image _ _ (motions_nodup.filter p) ?_).trans hf
  intro A
  rw [List.mem_filter, h]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hF⟩
    exact ⟨x, ⟨(representativeFour_mem_FFour_iff x).mp
      (Std.HashSet.contains_iff_mem.mp hF), hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.2, rfl⟩, Std.HashSet.contains_iff_mem.mpr
      ((representativeFour_mem_FFour_iff x).mpr hx.1)⟩

theorem count_cusp_join (normal : FFour.Normal) (H : Subgroup (CongruenceImage 4))
    (h : ∀ A, A ∈ motions.map residue ↔ ∃ x ∈ H, representativeFour x = A) :
    Nat.card ↥(FFour ⊔ H) = 256 := by
  have hc : Nat.card H = 128 := by
    rw [count_image H _ motions_nodup h, List.length_map, parameter_counts.1]
  have hf : Nat.card FFour = 8 := by
    rw [FFour, Subgroup.card_map_of_injective KFour.subtype_injective, squareKFour_card]
  have hidx := FFour.relIndex_mul_card H
  rw [count_intersection H h, hc] at hidx
  have he : FFour.relIndex H = 32 := by omega
  rw [← FFour.relIndex_mul_card (FFour ⊔ H), Subgroup.relIndex_sup_left,
    inf_eq_left.mpr le_sup_left, hf, he]

end CuboidHeight.Certificate
