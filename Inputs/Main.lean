import Inputs.Conditional
import Inputs.Sato
import CuboidHeight.BodyDecision

/-! Lawrence Sarsam, An Explicit Conditional Height Bound and Decision
Procedure for the Perfect Cuboid Problem, Theorem 1. See the accompanying
dependency ledger and audit for the trust assumptions of the imported proofs. -/

namespace CuboidHeight

theorem propositionNine : CurveEstimate := propositionNine_of_genus lemmaTwo

/-- The complete logarithmic and exponential height chain of Theorem 1. -/
theorem theoremOne : TheoremOne := theoremOne_of_genus lemmaTwo

theorem heightBound : HeightBound := theoremOne.heightBound

/-- The strict conclusion, stated solely in arithmetic and the reference tower T. -/
theorem body_diagonal_lt (a b d p q r c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hc : 0 < c)
    (hP : p ^ 2 = b ^ 2 + d ^ 2) (hQ : q ^ 2 = a ^ 2 + d ^ 2)
    (hR : r ^ 2 = a ^ 2 + b ^ 2) (hC : c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2)
    (hg : Nat.gcd (Nat.gcd a b) d = 1) : c < T 6 (10 ^ 21 + 1) :=
  (heightBound a b d p q r c ⟨ha,hb,hd,hp,hq,hr,hc,hP,hQ,hR,hC⟩ hg).trans_eq U_eq

theorem enumeration {a b d p q r c : ℕ} (h : IsCuboid a b d p q r c) (hg : Primitive a b d) :
    ∃! z : Candidate, z ∈ search U ∧ [a,b,d].Perm z.edges ∧ z.c = c :=
  list_of_height_bound heightBound h hg

/-- The Boolean procedure is executable at finite cutoffs. The particular
bound below is kept symbolic throughout the proof. -/
theorem decision : hasSolution U = true ↔ ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c :=
  decide_of_height_bound heightBound

/-! The exact G, a, b loops of §7, for either of the two cutoffs given there. -/

namespace ByBody

theorem enumeration {a b d p q r c : ℕ} (h : IsCuboid a b d p q r c) (hg : Primitive a b d) :
    ∃! x : Candidate, x ∈ enumerate U ∧ [a,b,d].Perm x.edges ∧ x.c = c :=
  enumerate_of_cover (fun _ _ _ _ _ _ _ hx hp => (heightBound _ _ _ _ _ _ _ hx hp).le) h hg

theorem decision : decideAt U = true ↔ ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c := by
  rw [decideAt_eq, CuboidHeight.decision]

theorem enumeration_J {a b d p q r c : ℕ} (h : IsCuboid a b d p q r c) (hg : Primitive a b d) :
    ∃! x : Candidate, x ∈ enumerate (3 ^ J) ∧ [a,b,d].Perm x.edges ∧ x.c = c :=
  enumerate_of_cover (fun _ _ _ _ _ _ _ hx hp => (theoremOne _ _ _ _ _ _ _ hx hp).2.1) h hg

theorem decision_J : decideAt (3 ^ J) = true ↔ ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c :=
  decideAt_of_cover (fun _ _ _ _ _ _ _ h hg => (theoremOne _ _ _ _ _ _ _ h hg).2.1)

end ByBody

end CuboidHeight
