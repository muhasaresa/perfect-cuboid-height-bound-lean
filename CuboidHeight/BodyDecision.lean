import CuboidHeight.BodyCount
import CuboidHeight.Decision

/-! The first-hit version has the same result as taking the head of the
listing. The caller can therefore stop without constructing the tail. -/

namespace CuboidHeight.ByBody

private theorem head_loop (p : ℕ → Bool)
    (f : ℕ → (Unit → List Candidate) → List Candidate)
    (g : ℕ → (Unit → Option Candidate) → Option Candidate)
    (h : ∀ i k, (f i k).head? = g i (fun _ => (k ()).head?))
    (k : Unit → List Candidate) (i n : ℕ) :
    (loop p f k i n).head? = loop p g (fun _ => (k ()).head?) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [loop, loop]
    split
    · rw [h]
      exact congrArg (g i) (funext fun _ => ih (i + 1))
    · rfl

private theorem head_visit (g a b : ℕ) (k : Unit → List Candidate) :
    (visit collect g a b k).head? = visit stop g a b (fun _ => (k ()).head?) := by
  unfold visit
  cases probe g a b <;> rfl

private theorem head_edge (g a : ℕ) (k : Unit → List Candidate) :
    (atEdge collect g a k).head? = atEdge stop g a (fun _ => (k ()).head?) :=
  head_loop _ _ _ (head_visit g a) k a (g - a)

private theorem head_body (g : ℕ) (k : Unit → List Candidate) :
    (atBody collect g k).head? = atBody stop g (fun _ => (k ()).head?) :=
  head_loop _ _ _ (head_edge g) k 1 (g - 1)

theorem first_eq_head (u : ℕ) : first? u = (enumerate u).head? :=
  (head_loop _ _ _ head_body (fun _ => []) 1 u).symm

/-- At every finite cutoff the early-return Boolean and the independent
edge enumeration agree. -/
theorem decideAt_eq (u : ℕ) : decideAt u = hasSolution u := by
  apply Bool.eq_iff_iff.mpr
  rw [decideAt, first_eq_head, List.isSome_head?, hasSolution, List.any_eq_true]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨x,(enumerate_perm u).mem_iff.mp hx,rfl⟩
  · rintro ⟨x,hx,_⟩ h
    have hm := (enumerate_perm u).mem_iff.mpr hx
    rw [h] at hm
    exact List.not_mem_nil hm

theorem decideAt_iff (u : ℕ) :
    decideAt u = true ↔ ∃ a b d p q r c : ℕ,
      IsCuboid a b d p q r c ∧ Primitive a b d ∧ c ≤ u := by
  rw [decideAt_eq, hasSolution_iff]

/-- The inclusive variant also handles the manuscript's cutoff 3^J. -/
theorem enumerate_of_cover {u : ℕ}
    (cover : ∀ a b d p q r c, IsCuboid a b d p q r c → Primitive a b d → c ≤ u)
    {a b d p q r c : ℕ}
    (h : IsCuboid a b d p q r c) (hg : Primitive a b d) :
    ∃! x : Candidate, x ∈ enumerate u ∧ [a,b,d].Perm x.edges ∧ x.c = c := by
  obtain ⟨x,hx,he,hc⟩ := search_complete h hg (cover _ _ _ _ _ _ _ h hg)
  refine ⟨x,⟨(enumerate_perm u).mem_iff.mpr hx,he,hc⟩,?_⟩
  rintro y ⟨hy,hp,_⟩
  exact search_unique ((enumerate_perm u).mem_iff.mp hy) hx (hp.symm.trans he)

theorem decideAt_of_cover {u : ℕ}
    (cover : ∀ a b d p q r c, IsCuboid a b d p q r c → Primitive a b d → c ≤ u) :
    decideAt u = true ↔ ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c := by
  rw [decideAt_iff]
  constructor
  · rintro ⟨a,b,d,p,q,r,c,h,_⟩
    exact ⟨a,b,d,p,q,r,c,h⟩
  · rintro ⟨a,b,d,p,q,r,c,h⟩
    obtain ⟨_,_,hv,hg⟩ := h.normalize
    exact ⟨_,_,_,_,_,_,_,hv,hg,cover _ _ _ _ _ _ _ hv hg⟩

end CuboidHeight.ByBody
