import Inputs.Generate

/-! The field of the projected pair is the whole field of the seven
coordinates. The projected rational values are obtained by specialization. -/

noncomputable section
namespace CuboidHeight.Elimination

open IntermediateField Set

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem lin_map {A B : Type} [Field A] [Field B] (φ : A →+* B)
    (c : Coeff) (y : A) (w : Fin 4 → A) :
    φ (lin c y w) = lin c (φ y) (φ ∘ w) := by
  have he (i : Option (Fin 4)) : φ (entries y w i) = entries (φ y) (φ ∘ w) i := by
    cases i <;> rfl
  simp only [lin,map_sum,map_mul,map_natCast,he]

theorem lin_mem {S : Subalgebra k (K × k)} {y : K} {u : k}
    {w : Fin 4 → K} {v : Fin 4 → k} (hy : (y,u) ∈ S) (hw : ∀ i, (w i,v i) ∈ S)
    (c : Coeff) : (lin c y w,lin c u v) ∈ S := by
  have he (i : Option (Fin 4)) : (entries y w i,entries u v i) ∈ S := by
    cases i with
    | none => exact hy
    | some j => exact hw j
  have h := S.sum_mem (t := Finset.univ)
    (f := fun i => (c i : K × k) * (entries y w i,entries u v i))
    (fun i _ => S.mul_mem (S.natCast_mem _) (he i))
  convert h using 1
  ext <;> simp [lin,Fin.sum_univ_four]

variable {l : ℕ} {σ : Order} {t u : k} {v : Fin 4 → k} {H : Flat ℤ}

namespace Fibre

theorem specializes_lin (p : Fibre k K l σ t u v H) (c : Coeff) :
    SpecializesOver k ![p.x,lin c p.y p.w] ![t,lin c u v] := by
  have hm (i : Fin 2) : (![p.x,lin c p.y p.w] i, ![t,lin c u v] i) ∈ p.S := by
    fin_cases i
    · exact p.hx
    · exact lin_mem p.hy p.extra c
  exact fun P e => p.graph _ (eval_mem hm P) e

theorem full [CharZero K] (p : Fibre k K l σ t u v H) :
    adjoin k (range p.point) = adjoin k (insert p.x (range (entries p.y p.w))) := by
  rw [range_entries,singleton_union]
  apply le_antisymm
  · let E := adjoin k (insert p.x (insert p.y (range p.w)))
    have hxy (j : Fin 2) : ![p.x,p.y] j ∈ E := by
      fin_cases j
      · exact subset_adjoin k _ (mem_insert _ _)
      · exact subset_adjoin k _ (mem_insert_of_mem _ (mem_insert _ _))
    have hw (i) : p.w i ∈ E :=
      subset_adjoin k _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self i)))
    have half {x : K} (h : x ∈ E) : x / 2 ∈ E := E.div_mem h (by norm_num)
    refine adjoin_le_iff.mpr (forall_mem_range.mpr fun i => ?_)
    fin_cases i
    · exact hxy (σ 0)
    · exact half (hw 0)
    · exact half (hxy (σ 1))
    · exact half (hw 1)
    · exact half (hw 2)
    · exact E.one_mem
    · exact half (hw 3)
  · let E := adjoin k (range p.point)
    have mem (i) : p.point i ∈ E := subset_adjoin k _ (mem_range_self i)
    have two : (2 : K) ∈ E := by norm_num
    have hbase (j : Fin 2) : Chart.base p.point j ∈ E := by
      fin_cases j
      · exact E.div_mem (mem 0) (mem 5)
      · exact E.div_mem (E.mul_mem two (mem 2)) (mem 5)
    have hxy (j : Fin 2) : ![p.x,p.y] j ∈ E := by
      simpa only [point,Cover.base_lift,Function.comp_apply,Equiv.apply_symm_apply]
        using hbase (σ.symm j)
    have hw (i : Fin 4) : p.w i ∈ E := by
      have aux : Cover.extra p.point i ∈ E := by
        fin_cases i
        · exact E.mul_mem two (mem 1)
        · exact E.mul_mem two (mem 3)
        · exact E.mul_mem two (mem 4)
        · exact E.mul_mem two (mem 6)
      simpa only [point,Cover.extra_lift] using aux
    refine adjoin_le_iff.mpr (insert_subset (hxy 0) (insert_subset (hxy 1) ?_))
    exact forall_mem_range.mpr hw

theorem projection [CharZero k] [CharZero K] (p : Fibre k K l σ t u v H) :
    ∃ c : Coeff, (∀ i, c i ≤ D l) ∧
      k⟮p.x,lin c p.y p.w⟯ = adjoin k (range p.point) ∧
      SpecializesOver k ![p.x,lin c p.y p.w] ![t,lin c u v] := by
  obtain ⟨c,hc,he⟩ := p.generates
  exact ⟨c,hc,he.trans p.full.symm,p.specializes_lin c⟩

end Fibre
end CuboidHeight.Elimination
