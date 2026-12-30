import Inputs.Absolute
import CuboidHeight.ResultantBound

/-! Sarsam's Theorem 1 and decision specification with the precise
low-genus exclusion as the sole remaining mathematical input. -/

namespace CuboidHeight

open Inputs Elimination

theorem critical_estimate : CriticalEstimate := by
  intro l t v f hf hd ha
  exact hf.bound hd ha

theorem propositionNine_of_genus (low : GenusInput) : CurveEstimate :=
  curve_of_regular (regular_of_critical low critical_estimate)

theorem theoremOne_of_genus (low : GenusInput) : TheoremOne :=
  theoremOne_of_estimates verified_surface (propositionNine_of_genus low)

theorem heightBound_of_genus (low : GenusInput) : HeightBound :=
  (theoremOne_of_genus low).heightBound

theorem enumeration_of_genus (low : GenusInput)
    {a b d p q r c : ℕ} (h : IsCuboid a b d p q r c) (hg : Primitive a b d) :
    ∃! z : Candidate, z ∈ search U ∧ [a,b,d].Perm z.edges ∧ z.c = c :=
  list_of_height_bound (heightBound_of_genus low) h hg

theorem decision_of_genus (low : GenusInput) :
    hasSolution U = true ↔ ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c :=
  decide_of_height_bound (heightBound_of_genus low)

end CuboidHeight
