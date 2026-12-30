import Inputs.Generic
import CuboidHeight.LinearForm
import Lib.Field.Adjoin

/-! A bounded primitive element over the chosen parameter. It suffices
to separate the embeddings of a single component through the point. -/

noncomputable section
namespace CuboidHeight.Elimination

open Module IntermediateField Set Polynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem rank_square (k : Type) [Field k] [Algebra k K] {z : K}
    (h : ∃ b : k, algebraMap k K b = z ^ 2) :
    IsIntegral k z ∧ finrank k k⟮z⟯ ≤ 2 := by
  obtain ⟨b,hb⟩ := h
  have he : aeval z (X ^ 2 - C b) = 0 := by simp [hb]
  have hn := X_pow_sub_C_ne_zero (by decide : 0 < 2) b
  have hi : IsIntegral k z := IsAlgebraic.isIntegral ⟨_,hn,he⟩
  rw [adjoin.finrank hi]
  exact ⟨hi,(natDegree_le_of_dvd (minpoly.dvd k z he) hn).trans_eq (natDegree_X_pow_sub_C _)⟩

theorem rank_four (k : Type) [Field k] [Algebra k K] (w : Fin 4 → K)
    (h : ∀ i, ∃ b : k, algebraMap k K b = w i ^ 2) :
    FiniteDimensional k (adjoin k (range w)) ∧ finrank k (adjoin k (range w)) ≤ 16 := by
  have he := fun i => rank_square k (h i)
  refine ⟨finiteDimensional_adjoin (forall_mem_range.mpr fun i => (he i).1),?_⟩
  rw [← iUnion_singleton_eq_range, adjoin_iUnion]
  have le := finrank_iSup_le_pow (F := fun i => k⟮w i⟯) fun i => (he i).2
  simpa using le

theorem range_entries {K : Type} (y : K) (w : Fin 4 → K) :
    range (entries y w) = {y} ∪ range w := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | none => exact .inl rfl
    | some j => exact .inr ⟨j,rfl⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some i,rfl⟩

private theorem tower_rank (E : IntermediateField k K) (F : IntermediateField E K) :
    finrank k (F.restrictScalars k) = finrank k E * finrank E F :=
  (finrank_mul_finrank k E F).symm

theorem rank_extension (k : Type) [Field k] [Algebra k K] {y : K} (w : Fin 4 → K)
    (hy : IsIntegral k y) {l : ℕ} (hle : (minpoly k y).natDegree ≤ l)
    (hs : ∀ i, w i ^ 2 ∈ k⟮y⟯) :
    FiniteDimensional k (adjoin k (range (entries y w))) ∧
      finrank k (adjoin k (range (entries y w))) ≤ D l := by
  have hfinite : FiniteDimensional k k⟮y⟯ := finiteDimensional_adjoin (by simpa)
  obtain ⟨hf,hd⟩ := rank_four k⟮y⟯ w fun i => ⟨⟨_,hs i⟩,rfl⟩
  rw [range_entries, ← adjoin_adjoin_left]
  let F := adjoin k⟮y⟯ (range w)
  refine ⟨FiniteDimensional.trans k k⟮y⟯ F,?_⟩
  rw [tower_rank, adjoin.finrank hy, D, mul_comm 16]
  exact Nat.mul_le_mul hle hd

theorem int_eval_mem {ι : Type} (E : IntermediateField k K) {z : ι → K}
    (hz : ∀ i, z i ∈ E) (P : MvPolynomial ι ℤ) : MvPolynomial.aeval z P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact E.intCast_mem a
  | add P Q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X P i hp => rw [map_mul,MvPolynomial.aeval_X]; exact E.mul_mem hp (hz i)

variable {l : ℕ} {σ : Order} {t u : k} {v : Fin 4 → k} {H : Flat ℤ}

theorem Fibre.rank (p : Fibre k K l σ t u v H) :
    FiniteDimensional k⟮p.x⟯ (adjoin k⟮p.x⟯ (range (entries p.y p.w))) ∧
      finrank k⟮p.x⟯ (adjoin k⟮p.x⟯ (range (entries p.y p.w))) ≤ D l := by
  apply rank_extension _ _ p.integral p.degree
  intro i
  rw [p.eqns i]
  apply int_eval_mem
  intro j
  simp only [Function.comp_apply]
  generalize σ j = r
  fin_cases r
  · exact IntermediateField.algebraMap_mem _ (⟨_,mem_adjoin_simple_self k p.x⟩ : k⟮p.x⟯)
  · exact mem_adjoin_simple_self _ _

theorem Fibre.generates [CharZero k] (p : Fibre k K l σ t u v H) :
    ∃ c : Coeff, (∀ i, c i ≤ D l) ∧
      k⟮p.x,lin c p.y p.w⟯ = adjoin k (insert p.x (range (entries p.y p.w))) := by
  obtain ⟨hf,hd⟩ := p.rank
  obtain ⟨c,le,gen⟩ := exists_primitive_element_coeff_le_finrank
    (x := entries p.y p.w) (k := k⟮p.x⟯) rfl
  refine ⟨c,fun i => (le i).trans hd,?_⟩
  rw [← adjoin_simple_adjoin_simple, lin, gen, adjoin_adjoin_left, singleton_union]

end CuboidHeight.Elimination
