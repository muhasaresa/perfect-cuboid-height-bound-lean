import CuboidHeight.Powers

/-! Multiplication by the four quadratic right-hand sides of the cover.
Both parameter orders have the same bounds. -/

noncomputable section
namespace CuboidHeight.Elimination

def squareCost (l : ℕ) := D l * (rowCost l * rowCost l)
def quadCost (l : ℕ) := 9 * squareCost l

variable {K : Type} [Field K] {l : ℕ} {H : Flat ℤ} {x y : K}

theorem section_le_row (hl : 1 ≤ l) : sectionCost l ≤ rowCost l :=
  Nat.le_mul_of_pos_left _ hl

theorem row_le_square (hl : 1 ≤ l) : rowCost l * rowCost l ≤ squareCost l :=
  Nat.le_mul_of_pos_left _ (by unfold D; omega)

theorem act_square {z : K} {b : BasisIndex (degreeU H) → K}
    (he : degreeU H ≤ l) (h : Acts x b (l+1) (rowCost l) z) :
    Acts x b (2*l+2) (squareCost l) (z^2) := by
  rw [sq]
  exact (h.mul h).mono (by omega)
    (Nat.mul_le_mul_right _ (by rw [card_basis]; exact Nat.mul_le_mul_left _ he))

theorem square_actions (h : Size H l (2^l)) (hd : 0 < degreeU H)
    (hz : MvPolynomial.aeval ![x,y] H = 0) (w : Fin 4 → K) :
    let b := family (degreeU H) y w
    let a := ev x (lc H)
    Acts x b (2*l+2) (squareCost l) (a^2) ∧
    ∀ i, Acts x b (2*l+2) (squareCost l) ((a * ![x,y] i)^2) := by
  intro b a
  have he : degreeU H ≤ l := (degree_iter H).trans h.1
  have hw := section_le_row (hd.trans_le he)
  constructor
  · exact act_square he ((Acts.scalar (lc_size h)).mono (by omega) hw)
  intro i
  apply act_square he
  fin_cases i
  · have hX := (lc_size h).mul (Size.variableX ())
    have heval : ev x (lc H * MvPolynomial.X ()) = a * x := by
      rw [map_mul,ev,MvPolynomial.aeval_X]
    change Acts x b (l+1) (rowCost l) (a*x)
    rw [← heval]
    exact (Acts.scalar hX).mono le_rfl (by rwa [mul_one])
  · exact (times_y h hd hz w).mono (by omega) le_rfl

theorem rad_action {ι : Type} [Fintype ι] {b : ι → K} {d W : ℕ}
    (a : K) (z : Fin 2 → K) (hc : Acts x b d W (a^2))
    (hs : ∀ j, Acts x b d W ((a * z j)^2)) (i : Fin 4) :
    Acts x b d (9*W) (a^2 * MvPolynomial.aeval z (Cover.rad i)) := by
  have c := hc.scale_nat 4
  have p := (hs 0).scale_nat 4
  have q := hs 1
  norm_num only [Nat.cast_ofNat] at c p
  fin_cases i <;> simp [Cover.rad]
  · rw [show a^2 * (4 - 4 * z 0 ^ 2) = 4 * a^2 - 4 * (a*z 0)^2 by ring]
    exact (c.sub p).mono le_rfl (by omega)
  · rw [show a^2 * (4 - 4 * z 0 ^ 2 + z 1 ^ 2) =
        4 * a^2 - 4 * (a*z 0)^2 + (a*z 1)^2 by ring]
    exact ((c.sub p).add q).mono le_rfl (by omega)
  · rw [show a^2 * (4 * z 0 ^ 2 + z 1 ^ 2) = 4 * (a*z 0)^2 + (a*z 1)^2 by ring]
    exact (p.add q).mono le_rfl (by omega)
  · rw [show a^2 * (4 + z 1 ^ 2) = 4 * a^2 + (a*z 1)^2 by ring]
    exact (c.add q).mono le_rfl (by omega)

end CuboidHeight.Elimination
