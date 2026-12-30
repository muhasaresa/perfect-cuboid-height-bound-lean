import Inputs.Roots
import Inputs.Average
import CuboidHeight.Normalized
import New.Vojta.Derivations.Constant

/-! The numerical parameters in the direct argument. The last theorem
accepts precisely the normalized vector inequality still needed. -/

noncomputable section
namespace CuboidHeight.Jacobian

open NumberField Real

theorem tower_eq (j x : ℕ) : Growth.tower j x = T j x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Growth.tower, T, ih]

theorem enough : Vojta.inequalityConstant 3 64 ≤ L := by
  apply (Vojta.inequalityConstant_le_tower 3 64).trans
  rw [tower_eq]
  exact (T_strictMono 5).monotone (by norm_num : 64 + 3 + (100 * (3 + 1)) ^ 4 ≤ 10 ^ 21)

theorem index_count : Fintype.card Index ≤ 64 + 3 := by
  simp [Index, Slot, Fintype.card_option, Fintype.card_prod]

theorem abs_height (s : Slot → ℚ) : absLogHeight s = Height.logHeight s := by
  simp [absLogHeight_eq_logHeight_div_finrank]

theorem normalized_le {s : Slot → ℚ} (hs : OnChart s) (i : Fin 2) :
    absLogHeight₁ (values s (params i)) ≤ absLogHeight s + log 2 := by
  simpa [absLogHeight₁_eq_logHeight₁_div_finrank,abs_height] using hs.param_le i

def VectorInput : Prop :=
  ∀ s : Slot → ℚ, OnChart s → (¬ _root_.Size.HasSmallRelation L ∅ (values s ∘ params)) →
    ∃ v : Fin 2 → Index → ℚ, (∀ b, v b ∈ _root_.Size.relationTangentSpace 64 (values s)) ∧
      (∀ b i, v b (params i) = if b = i then 1 else 0) ∧
      Vojta.LogJacobiansLE ℚ (values s) ((absLogHeight s + log 2 + L) / 64) v

theorem surface_of_vectors (vectors : VectorInput) : SurfaceAlternative := by
  intro a b d p q r c h hg
  by_cases cut : ∃ H, Cut L a d r H
  · exact .inr cut
  left
  rw [cut_iff_relation, ← normalized_params h] at cut
  have hs := onChart_of_cuboid h
  obtain ⟨v,ht,hd,hj⟩ := vectors _ hs cut
  have bound := hs.average_le ht hd hj
  rw [abs_height,normalized_height h hg] at bound
  exact jacobian_bound ((by norm_num : 1 ≤ 10 ^ 21).trans (le_T 5 _)) bound

end CuboidHeight.Jacobian
