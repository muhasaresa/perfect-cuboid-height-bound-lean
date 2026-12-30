import CuboidHeight.Speeds
import Lib.Elimination.Size

/-! Small-root witnesses with nonzero leading coefficient, including
the diagonal ratios. No independence assumption on the parameters. -/

noncomputable section
namespace CuboidHeight.Jacobian

open Chart MvPolynomial

variable {s : Slot → ℚ}

theorem OnChart.base_params (hs : OnChart s) :
    base s = values s ∘ params := by
  rw [hs.param_values]
  simp [base, hs.normal]

theorem OnChart.small_square (hs : OnChart s) (i : Slot) :
    4 * s i ^ 2 ∈ _root_.Size.smallPolyValues 4 (Set.range (values s ∘ params)) := by
  rw [← hs.base_params]
  have sub : Set.range (vals s (base s 0)) ⊆ Set.range (base s) := by
    rintro _ ⟨o,rfl⟩
    cases o with
    | none => exact ⟨0, rfl⟩
    | some j => exact ⟨j, rfl⟩
  apply _root_.Size.smallPolyValues_mono le_rfl sub
  apply _root_.Size.mem_smallPolyValues_range.mpr
  refine ⟨u i,(size_u i).bounded_of_le (by decide) (by decide),?_⟩
  rw [hs.u_eval (hs.nz 5), hs.normal, div_one]

theorem OnChart.small (hs : OnChart s) (l : Index) :
    values s l ∈ _root_.Size.smallPolyRoots 64 (Set.range (values s ∘ params)) := by
  match l with
  | none => exact _root_.Size.mem_smallPolyRoots_self (by decide) ⟨1, rfl⟩
  | some (i,j) =>
    apply _root_.Size.mem_smallPolyRoots_of_mul_pow_mem 2 (hs.small_square j)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hs.nz j))) _ (by decide)
    have he : 4 * s j ^ 2 * values s (some (i,j)) ^ 2 = 4 * s i ^ 2 := by
      have h := hs.nz j
      rw [values]
      field_simp
    rw [he]
    exact hs.small_square i

theorem cut_iff_relation (l a d r : ℕ) :
    (∃ H, Cut l a d r H) ↔ _root_.Size.HasSmallRelation l ∅ (xy a d r) :=
  _root_.Size.hasSmallRelation_empty_iff.symm

end CuboidHeight.Jacobian
