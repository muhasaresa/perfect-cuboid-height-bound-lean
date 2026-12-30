import CuboidHeight.Action

/-! Use d powers in the second variable and the 16 square-free
monomials in the four additional coordinates. One leading coefficient
clears denominators for multiplication by the second coordinate. -/

noncomputable section
namespace CuboidHeight.Elimination

open Polynomial

abbrev BasisIndex (d : ℕ) := Fin d × Finset (Fin 4)

theorem card_basis (d : ℕ) : Fintype.card (BasisIndex d) = 16 * d := by
  simp [BasisIndex,Fintype.card_finset,mul_comm]

def sectionCost (l : ℕ) := (l+1) * 2^l
def rowCost (l : ℕ) := l * sectionCost l
def degreeU (H : Flat ℤ) := (iter ℤ H).natDegree
def lc (H : Flat ℤ) := uni (iter ℤ H).leadingCoeff

variable {K : Type} [Field K] {l : ℕ} {H : Flat ℤ} {x y : K}

def products (w : Fin 4 → K) (s : Finset (Fin 4)) := ∏ i ∈ s, w i
def family (d : ℕ) (y : K) (w : Fin 4 → K) (i : BasisIndex d) :=
  y ^ i.1.val * products w i.2

theorem family_one {d : ℕ} (hd : 0 < d) (y : K) (w : Fin 4 → K) :
    family d y w (⟨0,hd⟩,∅) = 1 := by simp [family,products]

theorem section_size (h : Size H l (2 ^ l)) (j : ℕ) :
    Size (uni ((iter ℤ H).coeff j)) l (sectionCost l) := by
  apply size_uni ((degree_iter_coeff H j).trans h.1)
  intro i
  rw [coeff_iter]
  exact (coeff_le_normOne H _).trans h.2

theorem lc_size (h : Size H l (2 ^ l)) : Size (lc H) l (sectionCost l) :=
  section_size h _

theorem top_power (hz : MvPolynomial.aeval ![x,y] H = 0) :
    ev x (lc H) * y ^ degreeU H =
      -∑ i : Fin (degreeU H), ev x (uni ((iter ℤ H).coeff i.val)) * y ^ i.val := by
  rw [← eval_iter,eval₂_eq_sum_range,Finset.sum_range_succ,add_comm] at hz
  rw [← Fin.sum_univ_eq_sum_range] at hz
  simp only [lc,degreeU,ev_uni]
  exact eq_neg_of_add_eq_zero_left hz

theorem times_y (h : Size H l (2^l)) (hd : 0 < degreeU H)
    (hz : MvPolynomial.aeval ![x,y] H = 0) (w : Fin 4 → K) :
    Acts x (family (degreeU H) y w) l (rowCost l) (ev x (lc H) * y) := by
  have le : degreeU H ≤ l := (degree_iter H).trans h.1
  rintro ⟨i,s⟩
  by_cases he : i.val + 1 < degreeU H
  · have eq : ev x (lc H) * y * family (degreeU H) y w (i,s) =
        ev x (lc H) * family (degreeU H) y w (⟨i.val+1,he⟩,s) := by
      simp only [family,pow_succ]
      ring
    rw [eq]
    exact (Row.atom _ (lc_size h)).mono le_rfl (Nat.le_mul_of_pos_left _ (hd.trans_le le))
  · have last : i.val + 1 = degreeU H := by omega
    have eq : ev x (lc H) * y * family (degreeU H) y w (i,s) =
        -(∑ j : Fin (degreeU H), ev x (uni ((iter ℤ H).coeff j.val)) *
          family (degreeU H) y w (j,s)) := by
      calc
        _ = ev x (lc H) * y ^ degreeU H * products w s := by
          simp only [family]
          conv_rhs => rw [← last,pow_succ]
          ring
        _ = _ := by
          rw [top_power hz,neg_mul,Finset.sum_mul]
          simp only [family,mul_assoc]
    rw [eq]
    have a := Row.sum (x := x) (b := family (degreeU H) y w)
      (fun j : Fin (degreeU H) => Row.atom (j,s) (section_size h j.val))
    exact a.neg.mono le_rfl (Nat.mul_le_mul_right _ (by simpa using le))

end CuboidHeight.Elimination
