import CuboidHeight

open CuboidHeight

#print axioms IsCuboid.reconstruct_eq
#print axioms mem_search
#print axioms search_nodup
#print axioms search_unique
#print axioms IsCuboid.swapAB
#print axioms IsCuboid.swapBD
#print axioms Primitive.swapAB
#print axioms Primitive.swapBD
#print axioms search_complete
#print axioms hasSolution_iff
#print axioms decide_of_height_bound
#print axioms list_of_height_bound
#print axioms decision_of_estimates

-- The first three square roots in this Euler brick are exact. The body is not.
example : reconstruct 44 117 240 = ⟨44,117,240,267,244,125,270⟩ := by decide +kernel
example : ¬ (reconstruct 44 117 240).Valid 300 := by decide +kernel
example : ¬ (reconstruct 0 3 4).Valid 5 := by decide +kernel
example : ¬ (reconstruct 2 2 2).Valid 10 := by decide +kernel
example : search 0 = [] := by decide +kernel
example : hasSolution 1 = false := by decide +kernel

-- Execution tests only. These computations do not appear in any proof.
#eval ([0,1,2,5,10,20,32] : List ℕ).map fun u => (u, hasSolution u)
#eval search 8

/-- The independent existence test omits primitivity and all bounds. -/
theorem CuboidHeight.Test.raw_decision (h : TheoremOne) :
    hasSolution (T 6 (10 ^ 21 + 1)) = true ↔
      ∃ a b d p q r c : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < c ∧
        p ^ 2 = b ^ 2 + d ^ 2 ∧ q ^ 2 = a ^ 2 + d ^ 2 ∧
        r ^ 2 = a ^ 2 + b ^ 2 ∧ c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 := by
  rw [← U_eq, decide_of_height_bound h.heightBound]
  constructor
  · rintro ⟨a,b,d,p,q,r,c,hc⟩
    exact ⟨a,b,d,p,q,r,c,hc.ha,hc.hb,hc.hd,hc.hp,hc.hq,hc.hr,hc.hc,
      hc.faceP,hc.faceQ,hc.faceR,hc.body⟩
  · rintro ⟨a,b,d,p,q,r,c,ha,hb,hd,hp,hq,hr,hc,P,Q,R,C⟩
    exact ⟨a,b,d,p,q,r,c,ha,hb,hd,hp,hq,hr,hc,P,Q,R,C⟩

#print axioms CuboidHeight.Test.raw_decision
