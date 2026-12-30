import CuboidHeight.Quadratics

/-! Closing the 16 square-free products under the four extra coordinates
and forming the chosen integral linear combination. -/

noncomputable section
namespace CuboidHeight.Elimination

variable {K : Type} [Field K] {l : ℕ} {H : Flat ℤ} {x y : K}
  {σ : Order} {w : Fin 4 → K}

abbrev Coeff := Option (Fin 4) → ℕ
def entries (y : K) (w : Fin 4 → K) (i : Option (Fin 4)) : K := i.elim y w
def lin (c : Coeff) (y : K) (w : Fin 4 → K) := ∑ i, (c i : K) * entries y w i
def linCost (l : ℕ) := 5 * (D l * quadCost l)

theorem act_extra {d n W : ℕ} {a : K} (j : Fin 4)
    (hc : Acts x (family d y w) n W a)
    (hr : Acts x (family d y w) n W (a * w j ^ 2)) :
    Acts x (family d y w) n W (a * w j) := by
  rintro ⟨i,s⟩
  by_cases hs : j ∈ s
  · have e : a * w j * family d y w (i,s) =
        (a * w j ^ 2) * family d y w (i,s.erase j) := by
      simp only [family,products]
      conv_lhs => rw [← Finset.mul_prod_erase s w hs]
      ring
    rw [e]
    exact hr _
  · have e : a * w j * family d y w (i,s) = a * family d y w (i,insert j s) := by
      simp only [family,products,Finset.prod_insert hs]
      ring
    rw [e]
    exact hc _

theorem acts_entries (h : Size H l (2^l)) (hd : 0 < degreeU H)
    (hz : MvPolynomial.aeval ![x,y] H = 0) (hm : Cover.Meets (![x,y] ∘ σ) w)
    (i : Option (Fin 4)) :
    Acts x (family (degreeU H) y w) (2*l+2) (quadCost l)
      (ev x (lc H) ^ 2 * entries y w i) := by
  have hl : 1 ≤ l := hd.trans_le ((degree_iter H).trans h.1)
  have hq : squareCost l ≤ quadCost l := Nat.le_mul_of_pos_left _ (by decide)
  cases i with
  | none =>
    change Acts _ _ _ _ (ev x (lc H) ^ 2 * y)
    rw [sq,mul_assoc]
    exact ((times_y h hd hz w).scale (lc_size h)).mono (by omega)
      ((Nat.mul_le_mul_right _ (section_le_row hl)).trans ((row_le_square hl).trans hq))
  | some j =>
    obtain ⟨one,two⟩ := square_actions h hd hz w
    apply act_extra j (one.mono le_rfl hq)
    rw [hm j]
    exact rad_action _ _ one (fun r => two (σ r)) j

theorem acts_lin (h : Size H l (2^l)) (hd : 0 < degreeU H)
    (hz : MvPolynomial.aeval ![x,y] H = 0) (hm : Cover.Meets (![x,y] ∘ σ) w)
    {c : Coeff} (hc : ∀ i, c i ≤ D l) :
    Acts x (family (degreeU H) y w) (2*l+2) (linCost l)
      (ev x (lc H ^ 2) * lin c y w) := by
  rw [lin,map_pow,Finset.mul_sum]
  have card : Fintype.card (Option (Fin 4)) = 5 := by simp
  unfold linCost
  rw [← card]
  apply Acts.sum
  intro i
  rw [mul_left_comm]
  exact ((acts_entries h hd hz hm i).scale_nat (c i)).mono le_rfl (Nat.mul_le_mul_right _ (hc i))

end CuboidHeight.Elimination
