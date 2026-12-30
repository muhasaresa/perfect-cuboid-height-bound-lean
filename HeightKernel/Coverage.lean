module

public import HeightKernel.Upper
public import HeightKernel.Checks

/-! Distinct valid keys attain a cardinality upper bound only if their
decoded representatives exhaust the image. This proof never computes
the buckets of a hash set. -/

@[expose] public section

open CuboidCurves CuboidCurves.ComplexBall

namespace CuboidHeight.Certificate

def table (n : ℕ) (keys : List ℕ) : ResidueSet n := Std.HashSet.ofList (keys.map (decode n))

theorem mem_table {n : ℕ} {keys : List ℕ} {A : ResidueMatrix n} :
    A ∈ table n keys ↔ ∃ k ∈ keys, decode n k = A := by
  rw [table, Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_map]

theorem table_key {n : ℕ} [NeZero n] (hn : n ≤ 4) {keys : List ℕ}
    (hk : ∀ k ∈ keys, residueKey (decode n k) = k) (A : ResidueMatrix n) :
    A ∈ table n keys ↔ residueKey A ∈ keys := by
  rw [mem_table]
  constructor
  · rintro ⟨k, h, rfl⟩
    rwa [hk _ h]
  · intro h
    exact ⟨_, h, key_injective hn (hk _ h)⟩

private theorem distinct (n : ℕ) {keys : List ℕ}
    (hs : keys.IsChain (· < ·)) (hk : ∀ k ∈ keys, residueKey (decode n k) = k) :
    (keys.map (decode n)).Nodup := by
  apply List.Nodup.map_on
  · intro i hi j hj e
    exact ((hk i hi).symm.trans (congrArg residueKey e)).trans (hk j hj)
  · exact hs.pairwise.imp (fun h => ne_of_lt h)

theorem size_table (n : ℕ) {keys : List ℕ}
    (hs : keys.IsChain (· < ·)) (hk : ∀ k ∈ keys, residueKey (decode n k) = k) :
    (table n keys).size = keys.length := by
  rw [table, Std.HashSet.size_ofList, List.length_map]
  simpa only [List.nodup_iff_pairwise_ne, beq_eq_false_iff_ne] using distinct n hs hk

theorem cover {T : Type} [Finite T] {n : ℕ} (f : T → ResidueMatrix n)
    (hf : Function.Injective f) {keys : List ℕ} {m : ℕ}
    (hl : keys.length = m) (hs : keys.IsChain (· < ·))
    (h : ∀ k ∈ keys, residueKey (decode n k) = k ∧ ∃ x, f x = decode n k)
    (hb : Nat.card T ≤ m) :
    Nat.card T = m ∧ ∀ A, A ∈ table n keys ↔ ∃ x, f x = A := by
  classical
  let _ := Fintype.ofFinite T
  let s := (keys.map (decode n)).toFinset
  let t := Finset.univ.image f
  have hst : s ⊆ t := by
    intro A hA
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
    obtain ⟨x, hx⟩ := (h k hk).2
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩
  have cs : s.card = m := by
    unfold s
    rw [List.toFinset_card_of_nodup
      (distinct n hs fun k hk => (h k hk).1), List.length_map, hl]
  have ct : t.card = Nat.card T := by
    unfold t
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ,
      Nat.card_eq_fintype_card]
  have eq : s = t := Finset.eq_of_subset_of_card_le hst (by rw [ct, cs]; exact hb)
  refine ⟨ct.symm.trans ((congrArg Finset.card eq.symm).trans cs), fun A => ?_⟩
  rw [mem_table, ← List.mem_map, ← List.mem_toFinset, show (keys.map (decode n)).toFinset = t from eq]
  simp [t]

theorem lift_spec {n : ℕ} {r : ℕ × ℕ} (h : validLift n r = true) :
    residueKey (decode n r.1) = r.1 ∧
    ∃ g : integralUnitary, canonical (rawResidue n g) = decode n r.1 := by
  simp only [validLift, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hB := (unitary_iff_columns (lift r.2)).mpr h.1
  refine ⟨h.2.2, integralMatrixEquiv ⟨_, hB⟩, ?_⟩
  rw [rawResidue_eq_reduction, Equiv.symm_apply_apply]
  exact h.2.1

set_option maxRecDepth 8192 in
theorem small_order : smallKeys.length = 48 ∧ smallKeys.IsChain (· < ·) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem big_order : bigKeys.length = 512 ∧ bigKeys.IsChain (· < ·) := by decide +kernel

theorem tiny_order : tiny.length = 8 ∧ tiny.IsChain (· < ·) ∧
    ∀ k ∈ tiny, residueKey (decode 4 k) = k := by decide +kernel

end CuboidHeight.Certificate
