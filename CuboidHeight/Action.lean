import CuboidHeight.Pencil

/-! Row-by-row multiplication on a spanning family. Entries are
polynomials in the first parameter, with an explicit size per entry.
The family need not be linearly independent. -/

noncomputable section
namespace CuboidHeight.Elimination

variable {K ι : Type} [Field K] [Fintype ι]

def Row (x : K) (b : ι → K) (d w : ℕ) (z : K) : Prop :=
  ∃ f : ι → Uni, (∀ i, Size (f i) d w) ∧ ∑ i, ev x (f i) * b i = z

def Acts (x : K) (b : ι → K) (d w : ℕ) (z : K) : Prop :=
  ∀ i, Row x b d w (z * b i)

variable {x y z : K} {b : ι → K} {d w e v : ℕ}

namespace Row

theorem mono (h : Row x b d w y) (hd : d ≤ e) (hw : w ≤ v) :
    Row x b e v y := by
  obtain ⟨f,hf,eq⟩ := h
  exact ⟨f,fun i => (hf i).mono hd hw,eq⟩

theorem atom (i : ι) {p : Uni} (hp : Size p d w) :
    Row x b d w (ev x p * b i) := by
  classical
  refine ⟨fun j => if i = j then p else 0,fun j => ?_,?_⟩
  · dsimp only
    split
    · exact hp
    · exact Size.zero _ _
  · simp [apply_ite,ite_mul]

theorem add (h : Row x b d w y) (g : Row x b d v z) :
    Row x b d (w+v) (y+z) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := g
  refine ⟨fun i => f i + g i, fun i => ((hf i).add (hg i)).mono (max_self _).le le_rfl,?_⟩
  simp only [map_add,add_mul,Finset.sum_add_distrib]

theorem neg (h : Row x b d w y) : Row x b d w (-y) := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨fun i => -f i,fun i => (hf i).neg,by simp⟩

theorem scale (h : Row x b d w y) {p : Uni} (hp : Size p e v) :
    Row x b (e+d) (v*w) (ev x p * y) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨fun i => p * f i, fun i => hp.mul (hf i),?_⟩
  simp only [map_mul,Finset.mul_sum,mul_assoc]

theorem sum {κ : Type} [Fintype κ] {f : κ → K} (h : ∀ i, Row x b d w (f i)) :
    Row x b d (Fintype.card κ * w) (∑ i, f i) := by
  unfold Row at h
  choose A ha eq using h
  refine ⟨fun i => ∑ j, A j i, fun i => ?_,?_⟩
  · simpa only [Finset.card_univ] using Size.sum Finset.univ (fun j _ => ha j i)
  · simp only [map_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => eq i

end Row

namespace Acts

theorem mono (h : Acts x b d w y) (hd : d ≤ e) (hw : w ≤ v) :
    Acts x b e v y := fun i => (h i).mono hd hw

theorem scalar {p : Uni} (hp : Size p d w) : Acts x b d w (ev x p) :=
  fun i => Row.atom i hp

theorem add (h : Acts x b d w y) (g : Acts x b d v z) :
    Acts x b d (w+v) (y+z) := by
  intro i
  rw [add_mul]
  exact (h i).add (g i)

theorem neg (h : Acts x b d w y) : Acts x b d w (-y) := by
  intro i
  rw [neg_mul]
  exact (h i).neg

theorem sub (h : Acts x b d w y) (g : Acts x b d v z) :
    Acts x b d (w+v) (y-z) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem scale (h : Acts x b d w y) {p : Uni} (hp : Size p e v) :
    Acts x b (e+d) (v*w) (ev x p * y) := by
  intro i
  rw [mul_assoc]
  exact (h i).scale hp

theorem scale_nat (h : Acts x b d w y) (n : ℕ) :
    Acts x b d (n*w) (n * y) := by
  simpa only [map_natCast,zero_add] using h.scale (Size.nat n)

theorem mul (h : Acts x b d w y) (g : Acts x b e v z) :
    Acts x b (e+d) (Fintype.card ι * (v*w)) (y*z) := by
  intro i
  obtain ⟨f,hf,he⟩ := g i
  rw [mul_assoc,← he,Finset.mul_sum]
  apply Row.sum
  intro j
  rw [mul_left_comm]
  exact (h j).scale (hf j)

theorem sum {κ : Type} [Fintype κ] {f : κ → K} (h : ∀ i, Acts x b d w (f i)) :
    Acts x b d (Fintype.card κ * w) (∑ i, f i) := by
  intro j
  rw [Finset.sum_mul]
  exact Row.sum fun i => h i j

theorem equation [DecidableEq ι] {a : Uni} {t : ℚ}
    (ha : Size a d v) (ht : ev t a ≠ 0) (h : Acts x b (d+1) w (ev x a * y))
    {i : ι} (hi : b i ≠ 0) :
    ∃ F : Flat ℤ, F ≠ 0 ∧ Size F (Fintype.card ι * (d+1))
        ((Fintype.card ι).factorial * (v+w)^Fintype.card ι) ∧
      MvPolynomial.aeval ![x,y] F = 0 := by
  unfold Acts Row at h
  choose A ha' he using h
  let M := Matrix.of A
  exact ⟨(pencil a M).det,pencil_ne M ht,pencil_size ha ha',pencil_zero a M x y b hi he⟩

end Acts
end CuboidHeight.Elimination
