import CuboidHeight.BodyLoop

/-! Count each possible output by its unique indices (G,a,b). -/

namespace CuboidHeight.ByBody

private noncomputable def hits (P : Prop) : ℕ := by
  classical
  exact if P then 1 else 0

private theorem hits_congr {P Q : Prop} (h : P ↔ Q) : hits P = hits Q :=
  congrArg hits (propext h)

private theorem hits_no {P : Prop} (h : ¬P) : hits P = 0 := by
  simp only [hits, ite_eq_right h]

private theorem hits_add {P Q R : Prop} (h : P ∨ Q ↔ R) (hd : ¬(P ∧ Q)) :
    hits P + hits Q = hits R := by
  rw [← hits_congr h]
  by_cases hp : P
  · have hq : ¬Q := fun hq => hd ⟨hp,hq⟩
    simp [hits, hp, hq]
  · rw [hits_no hp, Nat.zero_add, hits_congr (or_iff_right hp)]

/-- At most one index j can contribute to the count of x. This statement
allows a loop to terminate early whenever p becomes false. -/
private theorem count_loop (x : Candidate) (i n j : ℕ) (P : Prop)
    (p : ℕ → Bool) (step : ℕ → (Unit → List Candidate) → List Candidate)
    (done : Unit → List Candidate)
    (mon : ∀ {a b}, a ≤ b → p b → p a)
    (hs : ∀ t, i ≤ t → t < i + n → p t → ∀ rest,
      (step t rest).count x = hits (j = t ∧ P) + (rest ()).count x) :
    (loop p step done i n).count x =
      hits (i ≤ j ∧ j < i + n ∧ p j ∧ P) + (done ()).count x := by
  induction n generalizing i with
  | zero =>
    rw [loop, hits_no (fun h => (Nat.not_lt_of_ge h.1) h.2.1), Nat.zero_add]
  | succ n ih =>
    rw [loop]
    by_cases hi : p i
    · rw [ite_eq_left hi, hs i le_rfl (by omega) hi]
      have tail := ih (i + 1) (fun t ht hu => hs t (by omega) (by omega))
      rw [tail, ← Nat.add_assoc]
      apply congrArg (· + (done ()).count x)
      apply hits_add
      · constructor
        · rintro (⟨e,h⟩|⟨a,b,c,h⟩)
          · subst j
            exact ⟨le_rfl, by omega, hi, h⟩
          · exact ⟨by omega, by omega, c, h⟩
        · rintro ⟨a,b,c,h⟩
          rcases a.eq_or_lt with e | lt
          · exact Or.inl ⟨e.symm,h⟩
          · exact Or.inr ⟨lt,by omega,c,h⟩
      · rintro ⟨⟨e,_⟩,a,_⟩
        omega
    · rw [ite_eq_right hi, hits_no (fun h => hi (mon h.1 h.2.2.1)), Nat.zero_add]

private theorem count_visit (x : Candidate) (g a b : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hk : keep g a b) (next : Unit → List Candidate) :
    (visit collect g a b next).count x =
      hits (x.b = b ∧ x.a = a ∧ x.c = g ∧ x.Valid g) + (next ()).count x := by
  have spec : probe g a b = some x ↔ x.b = b ∧ x.a = a ∧ x.c = g ∧ x.Valid g := by
    constructor
    · intro h
      obtain ⟨hv,hc,he,hb⟩ := probe_sound ha hab hk h
      exact ⟨hb,he,hc,hv⟩
    · rintro ⟨rfl,rfl,rfl,hv⟩
      exact probe_complete hv.2.2.2.2 hv.2.2.2.1
  rw [← hits_congr spec, visit]
  cases probe g a b with
  | none => simp [hits]
  | some v =>
    by_cases h : v = x
    · subst v
      simp [hits, collect, Nat.add_comm]
    · simp [hits, collect, h]

private theorem count_edge (x : Candidate) (g a : ℕ) (ha : 0 < a) (hag : a < g)
    (next : Unit → List Candidate) :
    (atEdge collect g a next).count x =
      hits (x.a = a ∧ x.c = g ∧ x.Valid g) + (next ()).count x := by
  rw [atEdge, count_loop x a (g - a) x.b (x.a = a ∧ x.c = g ∧ x.Valid g)
    (keep g a) (visit collect g a) next (fun h => before_break h) (fun b hab _ => count_visit x g a b ha hab)]
  apply congrArg (· + (next ()).count x)
  apply hits_congr
  refine ⟨fun h => h.2.2.2, ?_⟩
  rintro ⟨he,hc,hv⟩
  have h := hv.2.2.2.2
  have hb := h.belowBody.2.1
  exact ⟨he ▸ hv.1,by omega,hc ▸ he ▸ keep_of_valid hv,he,hc,hv⟩

private theorem count_body (x : Candidate) (u g : ℕ) (hg : 0 < g) (hgu : g ≤ u)
    (next : Unit → List Candidate) :
    (atBody collect g next).count x =
      hits (x.c = g ∧ x.Valid u) + (next ()).count x := by
  rw [atBody, count_loop x 1 (g - 1) x.a (x.c = g ∧ x.Valid g)
    (fun _ => true) (atEdge collect g) next (fun _ h => h) (fun a ha ha' _ => count_edge x g a ha (by omega))]
  apply congrArg (· + (next ()).count x)
  apply hits_congr
  constructor
  · rintro ⟨_,_,_,hc,hab,hbd,_,hp,h⟩
    exact ⟨hc,hab,hbd,hc.le.trans hgu,hp,h⟩
  · rintro ⟨hc,hab,hbd,_,hp,h⟩
    have hlt := h.belowBody.1
    exact ⟨h.ha,by omega,rfl,hc,hab,hbd,hc.le,hp,h⟩

/-- Exactly one occurrence for each ordered primitive solution at or
below u, including the cases u = 0 and u = 1. -/
theorem count_enumerate (x : Candidate) (u : ℕ) :
    (enumerate u).count x = if x.Valid u then 1 else 0 := by
  rw [enumerate, run, count_loop x 1 u x.c (x.Valid u)
    (fun _ => true) (atBody collect) (fun _ => []) (fun _ h => h) (fun g hg hg' _ => count_body x u g hg (by omega))]
  rw [List.count_nil, Nat.add_zero]
  have h : (1 ≤ x.c ∧ x.c < 1 + u ∧ true = true ∧ x.Valid u) ↔ x.Valid u := by
    refine ⟨fun h => h.2.2.2, fun hx => ⟨hx.2.2.2.2.hc,?_,rfl,hx⟩⟩
    have hu := hx.2.2.1
    omega
  rw [hits_congr h]
  by_cases hx : x.Valid u <;> simp [hits, hx]

theorem mem_enumerate (x : Candidate) (u : ℕ) : x ∈ enumerate u ↔ x.Valid u := by
  rw [← List.count_pos_iff, count_enumerate]
  split <;> simp_all

theorem enumerate_nodup (u : ℕ) : (enumerate u).Nodup := by
  refine List.nodup_iff_count_le_one.mpr fun x => ?_
  rw [count_enumerate]
  split <;> decide

theorem enumerate_perm (u : ℕ) : (enumerate u).Perm (search u) :=
  (List.perm_ext_iff_of_nodup (enumerate_nodup u) (search_nodup u)).mpr fun x =>
    (mem_enumerate x u).trans mem_search.symm

end CuboidHeight.ByBody
