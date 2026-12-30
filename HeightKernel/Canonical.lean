module

public import CuboidCurves.Soundness

/-! A proof of scalar invariance for every matrix, independent of the image
enumeration. The base-16 encoding is unambiguous over either residue ring. -/

@[expose] public section

open CuboidCurves

namespace CuboidHeight.Certificate

variable {n : ℕ}

private def put (k : ℕ) (z : Gaussian (ZMod n)) := 16 * k + 4 * z.re.val + z.im.val

private theorem put_injective [NeZero n] (hn : n ≤ 4) {k l : ℕ}
    {a b : Gaussian (ZMod n)} (h : put k a = put l b) : k = l ∧ a = b := by
  have ar := ZMod.val_lt a.re
  have ai := ZMod.val_lt a.im
  have br := ZMod.val_lt b.re
  have bi := ZMod.val_lt b.im
  unfold put at h
  exact ⟨by omega, QuadraticAlgebra.ext (ZMod.val_injective n (by omega))
    (ZMod.val_injective n (by omega))⟩

private theorem expand {α : Type} (v : Vector α 3) : #v[v[0], v[1], v[2]] = v := by
  apply Vector.ext
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

private def row (k : ℕ) (v : Vector (Gaussian (ZMod n)) 3) :=
  put (put (put k v[0]) v[1]) v[2]

private theorem row_injective [NeZero n] (hn : n ≤ 4) {k l : ℕ}
    {a b : Vector (Gaussian (ZMod n)) 3} (h : row k a = row l b) :
    k = l ∧ a = b := by
  obtain ⟨h, h₂⟩ := put_injective hn h
  obtain ⟨h, h₁⟩ := put_injective hn h
  obtain ⟨h, h₀⟩ := put_injective hn h
  exact ⟨h, (expand a).symm.trans (by rw [h₀, h₁, h₂, expand])⟩

private theorem key_eq (A : ResidueMatrix n) :
    residueKey A = row (row (row 0 A[0]) A[1]) A[2] := by
  conv_lhs => rw [← expand A, ← expand A[0], ← expand A[1], ← expand A[2]]
  rfl

theorem key_injective [NeZero n] (hn : n ≤ 4) :
    Function.Injective (residueKey (n := n)) := by
  intro a b h
  rw [key_eq, key_eq] at h
  obtain ⟨h, h₂⟩ := row_injective hn h
  obtain ⟨h, h₁⟩ := row_injective hn h
  obtain ⟨_, h₀⟩ := row_injective hn h
  exact (expand a).symm.trans (by rw [h₀, h₁, h₂, expand])

private def keep (A best : ResidueMatrix n) (u : Gaussian (ZMod n)) :=
  if residueKey (scale u A) < residueKey best then scale u A else best

private theorem minimal (A : ResidueMatrix n) (xs : List (Gaussian (ZMod n)))
    (best : ResidueMatrix n) :
    residueKey (xs.foldl (keep A) best) ≤ residueKey best ∧
    ∀ u ∈ xs, residueKey (xs.foldl (keep A) best) ≤ residueKey (scale u A) := by
  induction xs generalizing best with
  | nil => simp
  | cons u xs ih =>
    rw [List.foldl_cons]
    obtain ⟨h, h'⟩ := ih (keep A best u)
    have hk : residueKey (keep A best u) ≤ residueKey best ∧
        residueKey (keep A best u) ≤ residueKey (scale u A) := by
      unfold keep
      split <;> omega
    refine ⟨h.trans hk.1, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.trans hk.2
    · exact h' _ hv

theorem canonical_le (A : ResidueMatrix n) {u : Gaussian (ZMod n)}
    (hu : u ∈ scalarUnits (ZMod n)) :
    residueKey (canonical A) ≤ residueKey (scale u A) :=
  (minimal A (scalarUnits (ZMod n)) A).2 _ hu

private theorem four_units : ∀ v ∈ scalarUnits ℤ, ∀ u ∈ scalarUnits ℤ,
    v * u ∈ scalarUnits ℤ ∧ ∃ w ∈ scalarUnits ℤ, w * u = v := by
  decide +kernel

private theorem permutes {u v : Gaussian (ZMod n)}
    (hv : v ∈ scalarUnits (ZMod n)) (hu : u ∈ scalarUnits (ZMod n)) :
    v * u ∈ scalarUnits (ZMod n) ∧ ∃ w ∈ scalarUnits (ZMod n), w * u = v := by
  let f := Int.castRingHom (ZMod n)
  rw [← gaussianMap_scalarUnits f] at hv hu ⊢
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
  obtain ⟨h, c, hc, he⟩ := four_units a ha b hb
  exact ⟨List.mem_map.mpr ⟨a*b, h, map_mul _ _ _⟩, gaussianMap f c,
    List.mem_map.mpr ⟨c, hc, rfl⟩, by rw [← map_mul, he]⟩

private theorem comp (A : ResidueMatrix n) (u v : Gaussian (ZMod n)) :
    scale v (scale u A) = scale (v * u) A := by
  apply matrix_injective
  simp only [matrix_scale, smul_smul]

theorem canonical_scale [NeZero n] (hn : n ≤ 4) (A : ResidueMatrix n)
    {u : Gaussian (ZMod n)} (hu : u ∈ scalarUnits (ZMod n)) :
    canonical (scale u A) = canonical A := by
  apply key_injective hn
  apply le_antisymm
  · obtain ⟨v, hv, eq⟩ := canonical_scalar A
    obtain ⟨w, hw, h⟩ := (permutes hv hu).2
    rw [eq, ← h, ← comp]
    exact canonical_le _ hw
  · obtain ⟨v, hv, eq⟩ := canonical_scalar (scale u A)
    rw [eq, comp]
    exact canonical_le _ (permutes hv hu).1

theorem canonical_idem [NeZero n] (hn : n ≤ 4) (A : ResidueMatrix n) :
    canonical (canonical A) = canonical A := by
  obtain ⟨u, hu, e⟩ := canonical_scalar A
  conv_lhs => rw [e]
  exact canonical_scale hn _ hu

end CuboidHeight.Certificate
