import Inputs.Boundary

/-! Proposition 5 given the presentation of §§3–4 and the first Vojta inequality.
This file does not postulate the existence of that presentation. -/

noncomputable section
namespace CuboidHeight.Inputs

open VojtaConjecture.Arithmetic.CompleteVarieties
open VojtaConjecture.Arithmetic.TowerBounds

/-- Remaining geometric obligations. z collects the seven ratios with body
denominator. Its rational evaluation is prescribed at every positive cuboid. -/
structure Presentation where
  Y : Variety ℚ
  dim : Y.dim = 2
  K : Y.Divisor
  big : K.IsBig
  Δ : Data K (boundary Y) K 9
  sigma : Δ.σ 0 = 1
  empty : ∀ i, Δ.h i = 1
  same : Δ.a = Δ.κ
  z : Fin 7 → Y.K
  rows : ControlsRows Δ.atlas K z Δ.κ
  lift : ∀ a b d p q r c : ℕ, IsCuboid a b d p q r c →
    ∃ P : Y.Point ℚ, P.pt ∉ K.support ∧ (∀ i, P.pt ∈ (Δ.atlas.U i).1) ∧
      HEq (P.value ∘ Δ.atlas.τ) (xy a d r) ∧
      P.value ∘ z = (c : ℚ)⁻¹ • (Int.cast ∘ coords a b d p q r c : Fin 7 → ℚ)

theorem Presentation.weil (S : Presentation) :
    S.K.IsWeilFunction (localHeight S.K S.z) ∧
      (boundary S.Y).IsWeilFunction (localZero S.Y) :=
  ⟨weil_of_modulus (A := S.Δ.atlas) (f := S.Δ.κ) (fun i => (S.Δ.equations i).1.1)
      (fun M => ⟨2 * M, height_modulus S.rows M⟩),
   weil_of_modulus (A := S.Δ.atlas) (f := S.Δ.h) (fun i => (S.Δ.equations i).2.1.1)
      (fun M => ⟨M, boundary_modulus S.empty M M⟩)⟩

theorem outside_of_presentation (V : vojtaExplicit) (S : Presentation) :
    OutsideInequality := by
  intro a b d p q r c h hg noCut
  obtain ⟨P,hk,charts,hxy,hz⟩ := S.lift a b d p q r c h
  have hx : P.pt ∉ S.Δ.exceptional (surfaceE 9) := by
    rw [surfaceE_nine]
    intro ex
    exact noCut (exceptional_cut S.Δ P S.dim hk (off_boundary _) charts S.sigma hxy ex)
  have est := surface_of_vojta V S.Δ (boundary_nc _) S.big _ _
    (explicit_modulus S.Δ S.rows S.empty S.same (surfaceL 9)) P hx
  rw [localHeight_eq h hg hk hz, twiceFactorial_eq, surfaceL_nine] at est
  exact est

theorem propositionFive (V : VojtaConjecture.Statement) (S : Presentation) :
    SurfaceAlternative :=
  surface_of_outside (outside_of_presentation V.1 S)

end CuboidHeight.Inputs
