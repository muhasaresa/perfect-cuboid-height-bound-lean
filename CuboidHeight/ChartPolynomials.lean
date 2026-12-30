import CuboidHeight.PolySize

/-! Integral equations in §4. Option (Fin 2) is the index type used by
the published AlgOfSize predicate. The extra variable is none. -/

noncomputable section
namespace CuboidHeight.Chart

open MvPolynomial

abbrev Poly := MvPolynomial (Option (Fin 2)) ℤ
def x : Poly := X (some 0)
def y : Poly := X (some 1)
def z : Poly := X none

/-- Four times the square of each coordinate relative to r. -/
def u : Fin 7 → Poly :=
  ![4*x^2, 4-4*x^2, y^2, 4-4*x^2+y^2, 4*x^2+y^2, 4, 4+y^2]

def ratio (j k : Fin 7) := u k * z^2 - u j
def form := u 1 * u 3 * u 4 * z^2 - 64
def rowR := y^2*(4+y^2)*z^2*(3*z+1)^2 - x^2*(1-x^2)*(5*z+1)^2*(z+1)^2
def rowQ := (1-x^2)*(4+y^2)*(1-2*z-3*z^2)^2 - 16*x^2*y^2*z^2*(z-1)^2
def rowP := x^2*(4+y^2)*(1-z^2)^2 - 4*(1-x^2)*y^2*z^2

theorem size_x : Size x 1 1 := Size.variableX _
theorem size_y : Size y 1 1 := Size.variableX _
theorem size_z : Size z 1 1 := Size.variableX _
theorem lit (n : ℕ) : Size (n : Poly) 0 n := by
  simpa using (Size.constant (σ := Option (Fin 2)) (n : ℤ))

theorem size_u (j : Fin 7) : Size (u j) 2 9 := by
  have a := (lit 4).mul (size_x.pow 2)
  have b := (lit 4).sub a
  have d := size_y.pow 2
  fin_cases j
  · exact a.mono (by decide) (by decide)
  · exact b.mono (by decide) (by decide)
  · exact d.mono (by decide) (by decide)
  · exact b.add d
  · exact (a.add d).mono (by decide) (by decide)
  · exact (lit 4).mono (by decide) (by decide)
  · exact ((lit 4).add d).mono (by decide) (by decide)

theorem size_ratio (j k : Fin 7) : Size (ratio j k) 4 18 :=
  ((size_u k).mul (size_z.pow 2)).sub (size_u j)

theorem size_form : Size form 8 424 := by
  have b : Size (u 1) 2 8 := (lit 4).sub ((lit 4).mul (size_x.pow 2))
  have q : Size (u 4) 2 5 := ((lit 4).mul (size_x.pow 2)).add (size_y.pow 2)
  exact (((b.mul (size_u 3)).mul q).mul (size_z.pow 2)).sub (lit 64)

theorem size_R : Size rowR 8 368 := by
  have h1 : Size (1 : Poly) 0 1 := Size.one
  have a := size_x.pow 2
  have d := size_y.pow 2
  have left := ((d.mul ((lit 4).add d)).mul (size_z.pow 2)).mul
    ((((lit 3).mul size_z).add h1).pow 2)
  have right := ((a.mul (h1.sub a)).mul ((((lit 5).mul size_z).add h1).pow 2)).mul
    ((size_z.add h1).pow 2)
  exact left.sub right

theorem size_Q : Size rowQ 8 424 := by
  have h1 : Size (1 : Poly) 0 1 := Size.one
  have a := size_x.pow 2
  have d := size_y.pow 2
  have m := (h1.sub ((lit 2).mul size_z)).sub ((lit 3).mul (size_z.pow 2))
  have left := ((h1.sub a).mul ((lit 4).add d)).mul (m.pow 2)
  have right := ((((lit 16).mul a).mul d).mul (size_z.pow 2)).mul ((size_z.sub h1).pow 2)
  exact left.sub right

theorem size_P : Size rowP 8 28 := by
  have h1 : Size (1 : Poly) 0 1 := Size.one
  have a := size_x.pow 2
  have d := size_y.pow 2
  have left := (a.mul ((lit 4).add d)).mul ((h1.sub (size_z.pow 2)).pow 2)
  have right := (((lit 4).mul (h1.sub a)).mul d).mul (size_z.pow 2)
  exact left.sub right

/-- Nonzeroness is certified by a single integral evaluation off the surface. -/
def sample : Option (Fin 2) → ℤ := fun i => i.elim 0 ![2,3]

private theorem ne_of_sample (p : Poly) (h : eval sample p ≠ 0) : p ≠ 0 := by
  intro he
  exact h (he ▸ map_zero (eval sample))

theorem ratio_ne (j k : Fin 7) : ratio j k ≠ 0 := by
  apply ne_of_sample
  have hz : eval sample z = 0 := by simp [z, sample]
  rw [ratio, map_sub, map_mul, map_pow, hz, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_sub, neg_ne_zero]
  fin_cases j <;> norm_num [u,x,y,sample]

theorem form_ne : form ≠ 0 := by
  apply ne_of_sample
  norm_num [form,z,sample]

theorem rowR_ne : rowR ≠ 0 := by
  apply ne_of_sample
  norm_num [rowR,x,y,z,sample]

theorem rowQ_ne : rowQ ≠ 0 := by
  apply ne_of_sample
  norm_num [rowQ,x,y,z,sample]

theorem rowP_ne : rowP ≠ 0 := by
  apply ne_of_sample
  norm_num [rowP,x,y,z,sample]

theorem x_ne : z - x ≠ 0 := by
  apply ne_of_sample
  norm_num [x,z,sample]

theorem y_ne : z - y ≠ 0 := by
  apply ne_of_sample
  norm_num [y,z,sample]

theorem one_ne : z - 1 ≠ 0 := by
  apply ne_of_sample
  norm_num [z,sample]

end CuboidHeight.Chart
