import CuboidHeight.Search

/-! The loops in Sarsam §7, in the order G, a, b. The inner loop stops
as soon as z < b². The continuations allow a first-witness query to
return without computing the rest of the list. -/

namespace CuboidHeight.ByBody

def z (g a b : ℕ) : ℕ := g ^ 2 - a ^ 2 - b ^ 2

def keep (g a b : ℕ) : Bool := decide (b ^ 2 ≤ z g a b)

/-- Called only when the inner loop has passed the break test. -/
def probe (g a b : ℕ) : Option Candidate :=
  let d := (z g a b).sqrt
  if d ^ 2 = z g a b ∧ Nat.gcd (Nat.gcd a b) d = 1 then
    let P := b ^ 2 + d ^ 2
    let Q := a ^ 2 + d ^ 2
    let R := a ^ 2 + b ^ 2
    let p := P.sqrt
    let q := Q.sqrt
    let r := R.sqrt
    if p ^ 2 = P ∧ q ^ 2 = Q ∧ r ^ 2 = R then some ⟨a,b,d,p,q,r,g⟩ else none
  else none

variable {α : Type}

/-- Run at most n steps starting at i. Failure of p ends this loop.
A step may emit, continue, or return without invoking its continuation. -/
def loop (p : ℕ → Bool) (step : ℕ → (Unit → α) → α) (done : Unit → α) : ℕ → ℕ → α
  | _, 0 => done ()
  | i, n + 1 =>
    if p i then step i (fun _ => loop p step done (i + 1) n) else done ()

def visit (emit : Candidate → (Unit → α) → α) (g a b : ℕ) (next : Unit → α) : α :=
  match probe g a b with
  | none => next ()
  | some x => emit x next

def atEdge (emit : Candidate → (Unit → α) → α) (g a : ℕ) (next : Unit → α) : α :=
  loop (keep g a) (visit emit g a) next a (g - a)

def atBody (emit : Candidate → (Unit → α) → α) (g : ℕ) (next : Unit → α) : α :=
  loop (fun _ => true) (atEdge emit g) next 1 (g - 1)

def run (emit : Candidate → (Unit → α) → α) (empty : α) (u : ℕ) : α :=
  loop (fun _ => true) (atBody emit) (fun _ => empty) 1 u

def collect (x : Candidate) (rest : Unit → List Candidate) : List Candidate := x :: rest ()
def stop (x : Candidate) (_ : Unit → Option Candidate) : Option Candidate := some x

def enumerate (u : ℕ) : List Candidate := run collect [] u
def first? (u : ℕ) : Option Candidate := run stop none u
def decideAt (u : ℕ) : Bool := (first? u).isSome

variable {a b d p q r g i j u : ℕ} {x : Candidate}

/-- If a later index could pass, the current index passes too. -/
theorem before_break (hij : i ≤ j) (hj : keep g a j) : keep g a i := by
  have hsq := Nat.pow_le_pow_left hij 2
  have h : j ^ 2 ≤ z g a j := of_decide_eq_true hj
  apply decide_eq_true
  unfold z at h ⊢
  omega

theorem z_exact (h : IsCuboid a b d p q r g) : z g a b = d ^ 2 := by
  have eq := h.body
  unfold z
  omega

/-- In the retained part of the loop, natural subtraction agrees with
ordinary subtraction, since the remainder is positive. -/
theorem restore (hb : 0 < b) (hk : keep g a b) :
    g ^ 2 = a ^ 2 + b ^ 2 + z g a b := by
  have hsq : 0 < b ^ 2 := Nat.pow_pos hb
  have h : b ^ 2 ≤ z g a b := of_decide_eq_true hk
  unfold z at h ⊢
  omega

theorem probe_complete (h : IsCuboid a b d p q r g) (hg : Primitive a b d) :
    probe g a b = some ⟨a,b,d,p,q,r,g⟩ := by
  unfold Primitive at hg
  simp only [probe, z_exact h, Nat.sqrt_eq', hg, ← h.faceP, ← h.faceQ, ← h.faceR,
    and_self, ite_true]

private theorem root_pos {k t : ℕ} (h : k ^ 2 = t) (ht : 0 < t) : 0 < k := by
  exact Nat.pos_of_ne_zero fun e => by rw [e] at h; simp at h; omega

theorem probe_sound (ha : 0 < a) (hab : a ≤ b) (hk : keep g a b)
    (hx : probe g a b = some x) : x.Valid g ∧ x.c = g ∧ x.a = a ∧ x.b = b := by
  have hb := ha.trans_le hab
  have hb2 : 0 < b ^ 2 := Nat.pow_pos hb
  have ha2 : 0 < a ^ 2 := Nat.pow_pos ha
  have hrest := restore hb hk
  have hk' := of_decide_eq_true hk
  simp only [probe] at hx
  split at hx
  · rename_i h
    obtain ⟨hd,hg⟩ := h
    split at hx
    · rename_i eq
      obtain ⟨hP,hQ,hR⟩ := eq
      cases hx
      have hbd : b ≤ (z g a b).sqrt :=
        (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hd.symm ▸ hk' : b ^ 2 ≤ _)
      have hbody := hrest.trans (congrArg (a ^ 2 + b ^ 2 + ·) hd.symm)
      exact ⟨⟨hab,hbd,le_rfl,hg,ha,hb,hb.trans_le hbd,root_pos hP (by omega),
        root_pos hQ (by omega),root_pos hR (by omega),root_pos hbody (by omega),
        hP,hQ,hR,hbody⟩,rfl,rfl,rfl⟩
    · contradiction
  · contradiction

theorem keep_of_valid (hx : x.Valid u) : keep x.c x.a x.b := by
  rw [keep, decide_eq_true_eq, z_exact hx.2.2.2.2]
  exact Nat.pow_le_pow_left hx.2.1 _

end CuboidHeight.ByBody
