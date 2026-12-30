import CuboidHeight.Composition
import CuboidHeight.Search

namespace CuboidHeight

/-- No body cutoff or ordering hypothesis remains on the input cuboid. -/
theorem list_of_height_bound (bound : HeightBound)
    {a b d p q r c : ℕ} (h : IsCuboid a b d p q r c) (hg : Primitive a b d) :
    ∃! z : Candidate, z ∈ search U ∧ [a,b,d].Perm z.edges ∧ z.c = c := by
  obtain ⟨x,hx,he,hc⟩ := search_complete h hg (bound _ _ _ _ _ _ _ h hg).le
  refine ⟨x, ⟨hx, he, hc⟩, ?_⟩
  rintro y ⟨hy,hperm,_⟩
  exact search_unique hy hx (hperm.symm.trans he)

theorem decision_of_estimates (surface : SurfaceAlternative) (curve : CurveEstimate) :
    hasSolution U = true ↔ ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c :=
  decide_of_height_bound (theoremOne_of_estimates surface curve).heightBound

end CuboidHeight
