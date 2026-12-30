import Inputs.Consequences

/-! The rational locus and the real meaning of similarity, avoiding
the project predicates in the input of each check. -/

namespace CuboidHeight.Test

def flatTuple : Fin 7 → ℚ := ![-3/2,2,0,-2,3/2,5/2,-5/2]

example : Chart.Equations flatTuple := by
  constructor <;> norm_num [flatTuple]

example : ¬ Chart.Strict flatTuple := fun h => h 2 (by simp [flatTuple])

example : ¬ ∃ x : Candidate, Represents flatTuple x := by
  rintro ⟨x,hx⟩
  obtain ⟨k,_,e⟩ := hx.scale
  have hn : x.vector 2 ≠ 0 := hx.solution.strict _
  exact hn (by simp [e,flatTuple])

-- The Euler brick has integral faces but its body diagonal is not integral.
example : 267^2 = 117^2 + 240^2 ∧ 244^2 = 44^2 + 240^2 ∧
    125^2 = 44^2 + 117^2 ∧ ¬ ∃ c : ℕ, c^2 = 44^2 + 117^2 + 240^2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨c,h⟩
  rcases le_or_gt c 270 with h' | h'
  · have := Nat.pow_le_pow_left h' 2
    omega
  · have := Nat.pow_le_pow_left (show 271 ≤ c from h') 2
    omega

-- Test only the relation on edges. Neither example is a solution.
example : Candidate.Similar ⟨4,6,8,0,0,0,0⟩ ⟨9,6,12,0,0,0,0⟩ := by
  refine ⟨3/2, by norm_num, ?_⟩
  norm_num [Candidate.edges]
  exact .swap _ _ _

theorem rational_checked :
    ByBody.decideAt U = true ↔
      ∃ a b d p q r c : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ d ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ c ≠ 0 ∧
        p ^ 2 = b ^ 2 + d ^ 2 ∧ q ^ 2 = a ^ 2 + d ^ 2 ∧ r ^ 2 = a ^ 2 + b ^ 2 ∧
        c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 := by
  rw [ByBody.decision_rational]
  constructor
  · rintro ⟨s,h,hs⟩
    exact ⟨s 0,s 1,s 2,s 3,s 4,s 5,s 6,hs 0,hs 1,hs 2,hs 3,hs 4,hs 5,hs 6,
      h.faceP,h.faceQ,h.faceR,h.body⟩
  · rintro ⟨a,b,d,p,q,r,c,ha,hb,hd,hp,hq,hr,hc,P,Q,R,C⟩
    refine ⟨![a,b,d,p,q,r,c],⟨P,Q,R,C⟩,?_⟩
    intro i
    fin_cases i <;> simp [ha,hb,hd,hp,hq,hr,hc]

theorem similarity_checked (a b d p q r c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hc : 0 < c)
    (P : p ^ 2 = b ^ 2 + d ^ 2) (Q : q ^ 2 = a ^ 2 + d ^ 2)
    (R : r ^ 2 = a ^ 2 + b ^ 2) (C : c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2) :
    ∃! z : Candidate, z ∈ ByBody.enumerate U ∧
      ∃ k : ℝ, 0 < k ∧ [k * a,k * b,k * d].Perm [(z.a : ℝ),z.b,z.d] :=
  ByBody.similarity_enumeration ⟨a,b,d,p,q,r,c⟩ ⟨ha,hb,hd,hp,hq,hr,hc,P,Q,R,C⟩

end CuboidHeight.Test
