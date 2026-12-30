import CuboidHeight.BodyDecision

/-! Finiteness for labelled primitive solutions and for similarity
classes. The definition permits any positive *real* scale factor. -/

namespace CuboidHeight

namespace Candidate

def Solution (x : Candidate) : Prop := IsCuboid x.a x.b x.d x.p x.q x.r x.c

def IsPrimitive (x : Candidate) : Prop := x.Solution ∧ Primitive x.a x.b x.d

def Similar (x y : Candidate) : Prop :=
  ∃ k : ℝ, 0 < k ∧ (x.edges.map (fun i : ℕ => k * (i : ℝ))).Perm (y.edges.map (Nat.cast : ℕ → ℝ))

variable {x y z : Candidate}

theorem similar_of_perm (h : x.edges.Perm y.edges) : x.Similar y :=
  ⟨1, one_pos, by simpa using h.map (Nat.cast : ℕ → ℝ)⟩

theorem Similar.symm (h : x.Similar y) : y.Similar x := by
  obtain ⟨k,hk,he⟩ := h
  refine ⟨k⁻¹, inv_pos.mpr hk, ?_⟩
  simpa [List.map_map, Function.comp_def, inv_mul_cancel_left₀ hk.ne'] using
    he.symm.map (fun t => k⁻¹ * t)

theorem Similar.trans (h : x.Similar y) (g : y.Similar z) : x.Similar z := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨l,hl,hf⟩ := g
  refine ⟨l*k, mul_pos hl hk, List.Perm.trans ?_ hf⟩
  simpa [List.map_map, Function.comp_def, mul_assoc] using he.map (fun t => l * t)

def similarity : Setoid Candidate where
  r := Similar
  iseqv := ⟨fun x => similar_of_perm (.refl x.edges), Similar.symm, Similar.trans⟩

/-- Matching one positive edge already makes the real ratio rational. -/
theorem Similar.cross (h : x.Similar y) (hx : 0 < x.a) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (x.edges.map (m * ·)).Perm (y.edges.map (n * ·)) := by
  obtain ⟨k,hk,he⟩ := h
  have mem : k * x.a ∈ x.edges.map (fun i : ℕ => k * (i : ℝ)) :=
    List.mem_map.mpr ⟨x.a,by simp [edges],rfl⟩
  obtain ⟨m,_,hm⟩ := List.mem_map.mp (he.mem_iff.mp mem)
  have mp : 0 < m := by exact_mod_cast (hm.symm ▸ mul_pos hk (Nat.cast_pos.mpr hx) : (0 : ℝ) < m)
  refine ⟨m,x.a,mp,hx,?_⟩
  have left (i : ℕ) : ⌊(x.a : ℝ) * (k * i)⌋₊ = m * i := by
    rw [← mul_assoc, mul_comm (x.a : ℝ), ← hm, ← Nat.cast_mul, Nat.floor_natCast]
  have right (i : ℕ) : ⌊(x.a : ℝ) * i⌋₊ = x.a * i := by
    rw [← Nat.cast_mul, Nat.floor_natCast]
  simpa only [List.map_map, Function.comp_def, left, right] using
    he.map (fun t => ⌊(x.a : ℝ) * t⌋₊)

private theorem scale_dvd {m n : ℕ} (h : Primitive x.a x.b x.d)
    (he : (x.edges.map (m * ·)).Perm (y.edges.map (n * ·))) : n ∣ m := by
  have dvd (i : ℕ) (hi : i ∈ x.edges) : n ∣ m * i := by
    obtain ⟨j,_,hj⟩ := List.mem_map.mp (he.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩))
    exact ⟨j,hj.symm⟩
  exact h.dvd_of_edges (dvd _ (by simp [edges])) (dvd _ (by simp [edges]))
    (dvd _ (by simp [edges]))

theorem Similar.perm (h : x.Similar y) (hx : x.IsPrimitive) (hy : y.IsPrimitive) :
    x.edges.Perm y.edges := by
  obtain ⟨m,n,hm,_,he⟩ := h.cross hx.1.ha
  have eq := Nat.dvd_antisymm (scale_dvd hy.2 he.symm) (scale_dvd hx.2 he)
  subst n
  simpa [List.map_map, Function.comp_def, Nat.mul_div_cancel_left _ hm] using
    he.map (fun t => t / m)

def multiple (k : ℕ) (x : Candidate) : Candidate :=
  ⟨k*x.a, k*x.b, k*x.d, k*x.p, k*x.q, k*x.r, k*x.c⟩

theorem Solution.multiple {k : ℕ} (hx : x.Solution) (hk : 0 < k) :
    (Candidate.multiple k x).Solution := IsCuboid.scale hx hk

theorem similar_multiple {k : ℕ} (x : Candidate) (hk : 0 < k) :
    x.Similar (multiple k x) := by
  refine ⟨k, Nat.cast_pos.mpr hk, ?_⟩
  simp [edges,multiple]

theorem Solution.primitive_scale (hx : x.Solution) :
    ∃ (k : ℕ) (z : Candidate), 0 < k ∧ z.IsPrimitive ∧ x = Candidate.multiple k z := by
  obtain ⟨hk,hc,hz,hp⟩ := IsCuboid.normalize hx
  let k := Nat.gcd (Nat.gcd x.a x.b) x.d
  have hab : k ∣ Nat.gcd x.a x.b := Nat.gcd_dvd_left _ _
  have ha := hab.trans (Nat.gcd_dvd_left x.a x.b)
  have hb := hab.trans (Nat.gcd_dvd_right x.a x.b)
  have hd : k ∣ x.d := Nat.gcd_dvd_right _ _
  obtain ⟨h₁,h₂,h₃,_⟩ := IsCuboid.diagonal_dvd hx ha hb hd
  refine ⟨k,⟨x.a/k,x.b/k,x.d/k,x.p/k,x.q/k,x.r/k,x.c/k⟩,hk,⟨hz,hp⟩,?_⟩
  change k * (x.c/k) = x.c at hc
  simp only [Candidate.multiple, Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb,
    Nat.mul_div_cancel' hd, Nat.mul_div_cancel' h₁, Nat.mul_div_cancel' h₂,
    Nat.mul_div_cancel' h₃, hc]

theorem Solution.unbounded (hx : x.Solution) (b : ℕ) :
    ∃ y : Candidate, y.Solution ∧ x.Similar y ∧ b < y.c := by
  refine ⟨_,hx.multiple (Nat.succ_pos b),similar_multiple x (Nat.succ_pos b),?_⟩
  exact lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_mul_of_pos_right _ (IsCuboid.hc hx))

end Candidate

open Candidate

theorem finite_primitive_of_bound (bound : HeightBound) :
    {x : Candidate | x.IsPrimitive}.Finite := by
  let f := fun v : Fin U × Fin U × Fin U => reconstruct v.1 v.2.1 v.2.2
  apply (Set.finite_range f).subset
  intro x hx
  obtain ⟨h,hg⟩ := hx
  have hu := bound _ _ _ _ _ _ _ h hg
  obtain ⟨ha,hb,hd,_⟩ := IsCuboid.belowBody h
  exact ⟨(⟨x.a, ha.trans hu⟩, ⟨x.b, hb.trans hu⟩, ⟨x.d, hd.trans hu⟩), IsCuboid.reconstruct_eq h⟩

theorem similarity_of_bound (bound : HeightBound) (x : Candidate) (hx : x.Solution) :
    ∃! z : Candidate, z ∈ ByBody.enumerate U ∧ x.Similar z := by
  obtain ⟨k,y,hk,⟨hy,hp⟩,rfl⟩ := hx.primitive_scale
  obtain ⟨z,hz,he,_⟩ := search_complete hy hp (bound _ _ _ _ _ _ _ hy hp).le
  have sim : (multiple k y).Similar z := (similar_multiple y hk).symm.trans
    (similar_of_perm (x := y) he)
  refine ⟨z,⟨(ByBody.enumerate_perm U).mem_iff.mpr hz,sim⟩,?_⟩
  rintro w ⟨hw,hs⟩
  have hw' := (ByBody.enumerate_perm U).mem_iff.mp hw
  have prim {t : Candidate} (ht : t ∈ search U) : t.IsPrimitive :=
    ⟨(mem_search.mp ht).2.2.2.2, (mem_search.mp ht).2.2.2.1⟩
  exact search_unique hw' hz ((hs.symm.trans sim).perm (prim hw') (prim hz))

/-- The quotient only contributes classes represented by solutions. -/
def solutionClasses : Set (Quotient similarity) :=
  Quotient.mk similarity '' {x : Candidate | x.Solution}

theorem finite_similarity_of_bound (bound : HeightBound) : solutionClasses.Finite := by
  apply ((List.finite_toSet (ByBody.enumerate U)).image (Quotient.mk similarity)).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,⟨hy,he⟩,_⟩ := similarity_of_bound bound x hx
  exact ⟨y,hy,Quotient.sound he.symm⟩

end CuboidHeight
