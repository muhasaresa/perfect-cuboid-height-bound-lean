import Mathlib.Data.Nat.Choose.Bounds

/-! Sarsam, §1 and the integer constants of (3), (14), (15). -/

namespace CuboidHeight

/-- Positive integral lengths in the order of equation (1). -/
structure IsCuboid (a b d p q r c : ℕ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hd : 0 < d
  hp : 0 < p
  hq : 0 < q
  hr : 0 < r
  hc : 0 < c
  faceP : p ^ 2 = b ^ 2 + d ^ 2
  faceQ : q ^ 2 = a ^ 2 + d ^ 2
  faceR : r ^ 2 = a ^ 2 + b ^ 2
  body : c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2

def Primitive (a b d : ℕ) : Prop := Nat.gcd (Nat.gcd a b) d = 1

/-- The iteration count is the first argument. -/
def T : ℕ → ℕ → ℕ
  | 0, n => n
  | j + 1, n => 2 ^ T j n

theorem T_zero (n : ℕ) : T 0 n = n := rfl
theorem T_succ (j n : ℕ) : T (j + 1) n = 2 ^ T j n := rfl

theorem T_strictMono (j : ℕ) : StrictMono (T j) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih => exact fun _ _ h => Nat.pow_lt_pow_right (by decide : 1 < 2) (ih h)

theorem le_T (j n : ℕ) : n ≤ T j n := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans Nat.lt_two_pow_self.le

-- All intermediate estimates can be proved with a variable in place of L.
def planeBound (δ H : ℕ) : ℕ :=
  (15 * δ) ^ (2 * 10 ^ 9) * (1 + H) + (15 * δ) ^ (4 * 10 ^ 16)

def D (l : ℕ) := 16 * l
def R (l : ℕ) := Nat.choose (l + 10) 6
def L₁ (l : ℕ) := R l * (R l + 2 * l + D l ^ 2 + 20)
def W (l : ℕ) := L₁ l + (L₁ l + 3) * R l * (R l + 2) + 4

def heightBudget (l : ℕ) : ℕ :=
  max (32 * l ^ 2) (max (6 * W l)
    (max (6 * planeBound (R l) (W l)) (12 * R l * (W l + 6 * R l + 10))))

def L := T 5 (10 ^ 21)
def J := heightBudget L
def U := T 6 (10 ^ 21 + 1)

/-- The strict bound is a proof obligation. -/
def HeightBound : Prop :=
  ∀ a b d p q r c : ℕ, IsCuboid a b d p q r c → Primitive a b d → c < U

/-- The body diagonal strictly exceeds every other length. -/
theorem IsCuboid.belowBody {a b d p q r c : ℕ} (h : IsCuboid a b d p q r c) :
    a < c ∧ b < c ∧ d < c ∧ p < c ∧ q < c ∧ r < c := by
  have ha : 0 < a ^ 2 := Nat.pow_pos h.ha
  have hb : 0 < b ^ 2 := Nat.pow_pos h.hb
  have hd : 0 < d ^ 2 := Nat.pow_pos h.hd
  have hp := h.faceP
  have hq := h.faceQ
  have hr := h.faceR
  have hc := h.body
  have smaller : ∀ x : ℕ, x ^ 2 < c ^ 2 → x < c :=
    fun _ hx => lt_of_not_ge fun hge => hx.not_ge (Nat.pow_le_pow_left hge 2)
  exact ⟨smaller a (by omega), smaller b (by omega), smaller d (by omega),
    smaller p (by omega), smaller q (by omega), smaller r (by omega)⟩

end CuboidHeight
