import CuboidHeight.ChartData

/-! A local selection inequality for the seven squared lengths. The linear
forms are expressed in the basis ((a/r)^2, (d/r)^2, 1). -/

namespace CuboidHeight.Jacobian

abbrev Slot := Fin 7

def α : Slot → ℤ := ![1,-1,0,-1,1,0,0]
def β : Slot → ℤ := ![0,0,1,1,1,0,1]
def δ : Slot → ℤ := ![0,1,0,1,0,1,1]

def minor (i j k : Slot) : ℤ :=
  α i * (β j * δ k - β k * δ j) -
  β i * (α j * δ k - α k * δ j) +
  δ i * (α j * β k - α k * β j)

def choices (i j : Slot) :=
  Finset.univ.filter fun k => minor i j k = 1 ∨ minor i j k = -1

theorem four_choices : ∀ i j : Slot, i ≠ j →
    (choices i j).card = 4 ∧ i ∉ choices i j ∧ j ∉ choices i j := by
  decide +kernel

open Finset

/-- The first two indices minimize the log weights. The third is the cheapest
unimodular completion. The spare term l k − l i pays the log-Jacobian error. -/
theorem select (l : Slot → ℝ) :
    ∃ i j k : Slot, (minor i j k = 1 ∨ minor i j k = -1) ∧ l i ≤ l j ∧ l j ≤ l k ∧
      ∀ m, l m + (l k - l i) + 2 * (l i + l j + l k) ≤ ∑ t, l t := by
  obtain ⟨i, hi, minI⟩ := exists_min_image univ l univ_nonempty
  let rest := univ.erase i
  have nrest : rest.card = 6 := by simp [rest, Slot]
  obtain ⟨j,hj,minJ⟩ := exists_min_image rest l (card_pos.mp (by omega))
  have hji := (mem_erase.mp hj).1
  obtain ⟨nc,ni,_⟩ := four_choices i j hji.symm
  have sub : choices i j ⊆ rest := by
    intro x hx
    exact mem_erase.mpr ⟨fun he => ni (he ▸ hx), mem_univ _⟩
  obtain ⟨k,hk,minK⟩ := exists_min_image (choices i j) l (card_pos.mp (by omega))
  have hjk := minJ k (sub hk)
  refine ⟨i,j,k,(mem_filter.mp hk).2,minI j (mem_univ _),hjk,?_⟩
  obtain ⟨m,hm,maxM⟩ := exists_max_image rest l ⟨j,hj⟩
  have upper (a : Slot) : l a ≤ l m := by
    by_cases ha : a = i
    · exact ha.symm ▸ minI m (mem_univ _)
    · exact maxM a (mem_erase.mpr ⟨ha, mem_univ _⟩)
  have size : (rest.erase m).card = 5 := by rw [card_erase_of_mem hm, nrest]
  have atLeast : 3 ≤ ((choices i j).erase m).card := by
    by_cases h : m ∈ choices i j
    · rw [card_erase_of_mem h, nc]
    · rw [erase_eq_of_notMem h, nc]; decide
  have lower : 3 * (l k - l j) ≤ ∑ a ∈ rest.erase m, (l a - l j) := by
    calc
      _ ≤ (((choices i j).erase m).card : ℝ) * (l k - l j) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast atLeast) (sub_nonneg.mpr hjk)
      _ = ∑ _a ∈ (choices i j).erase m, (l k - l j) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ (choices i j).erase m, (l a - l j) :=
        sum_le_sum fun a ha => sub_le_sub (minK a (mem_erase.mp ha).2) le_rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset_erase m sub)
        fun a ha _ => sub_nonneg.mpr (minJ a (mem_erase.mp ha).2)
  rw [sum_sub_distrib, sum_const, size, nsmul_eq_mul, Nat.cast_ofNat] at lower
  have split : (∑ t, l t) = (∑ t ∈ rest.erase m, l t) + l m + l i := by
    rw [sum_erase_add rest l hm, show rest = univ.erase i from rfl, sum_erase_add _ _ hi]
  intro a
  rw [split]
  linarith [upper a]

end CuboidHeight.Jacobian
