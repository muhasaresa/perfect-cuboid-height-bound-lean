import CuboidHeight.ChartData

/-! The positive locus belongs to all three conic charts. -/

noncomputable section
namespace CuboidHeight.Chart

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Positive (s : Fin 7 → K) : Prop := ∀ i, 0 < s i

def conicT (s : Fin 7 → K) (i : Fin 3) := B s i / (Cc s i + A s i)
def parameters (s : Fin 7 → K) (i : Fin 3) := parameter i (conicT s i)

variable {s : Fin 7 → K}

theorem Positive.prod (h : Positive s) (p : Fin 7 × Fin 7) : 0 < prodAt s p :=
  mul_pos (h _) (h _)

theorem Positive.conicT_pos (h : Positive s) (i : Fin 3) : 0 < conicT s i :=
  div_pos (h.prod _) (add_pos (h.prod _) (h.prod _))

/-- The conic point represented by a positive triple is in the t chart. -/
theorem conic_coordinates {a b c : K} (h : a^2 + b^2 = c^2) (hpos : 0 < c+a) :
    let t := b/(c+a)
    (c+a)*(1-t^2) = 2*a ∧ (c+a)*(2*t) = 2*b ∧ (c+a)*(1+t^2) = 2*c := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination -h
  · field_simp
  · field_simp
    linear_combination h

theorem parameter_spec (i : Fin 3) {t : K} (ht : 0 < t) :
    let w := parameter i t
    w ≠ 0 ∧ bot w i ≠ 0 ∧ num w i = t * bot w i := by
  have h2 : 0 < t + 2 := by positivity
  have h5 : 0 < t + 5 := by positivity
  fin_cases i <;> simp [parameter,bot,num]
  · refine ⟨⟨by linarith, h5.ne'⟩, ?_, ?_⟩ <;> field_simp <;> first | ring1 | linarith
  · refine ⟨⟨ht.ne', h2.ne'⟩, ?_, ?_⟩ <;> field_simp <;> first | ring1 | linarith
  · exact ht.ne'

theorem Equations.positive_relation (h : Equations s) (hp : Positive s) (i : Fin 3) :
    Relation s i (parameters s i) := by
  have hc₁ := (conic_coordinates (h.conic i) (add_pos (hp.prod _) (hp.prod _))).1
  have he : B s i * (1 - conicT s i ^ 2) = 2 * A s i * conicT s i := by
    change (Cc s i + A s i) * (1 - conicT s i ^ 2) = 2 * A s i at hc₁
    rw [← hc₁]
    unfold conicT
    have h0 : 0 < Cc s i + A s i := add_pos (hp.prod _) (hp.prod _)
    field_simp
  unfold Relation
  have hn : num (parameters s i) i = conicT s i * bot (parameters s i) i :=
    (parameter_spec i (hp.conicT_pos i)).2.2
  rw [hn]
  linear_combination (bot (parameters s i) i)^2 * he

theorem Positive.parameters_ne (hp : Positive s) (i : Fin 3) : parameters s i ≠ 0 :=
  (parameter_spec i (hp.conicT_pos i)).1

theorem Positive.generators_ne (hp : Positive s) (i : Fin 3) (j : Fin 7) :
    generators s (parameters s) i j ≠ 0 := by
  have hn (l) := (hp l).ne'
  fin_cases i <;> fin_cases j <;> simp [generators, hn, hp.parameters_ne]

theorem equations_rat {a b d p q r c : ℕ} (h : IsCuboid a b d p q r c) :
    Equations (Int.cast ∘ coords a b d p q r c : Fin 7 → ℚ) := by
  constructor <;> simp [coords] <;> norm_cast
  · exact h.faceP
  · exact h.faceQ
  · exact h.faceR
  · exact h.body

theorem positive_rat {a b d p q r c : ℕ} (h : IsCuboid a b d p q r c) :
    Positive (Int.cast ∘ coords a b d p q r c : Fin 7 → ℚ) := by
  intro i
  fin_cases i <;> simp [coords,h.ha,h.hb,h.hd,h.hp,h.hq,h.hr,h.hc]

theorem base_rat (a b d p q r c : ℕ) :
    base (Int.cast ∘ coords a b d p q r c : Fin 7 → ℚ) = xy a d r := by
  simp [base,coords,xy]

end CuboidHeight.Chart
