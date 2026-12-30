import CuboidHeight.Proper
import CuboidHeight.ProjectionBudget

/-! An affine presentation of the strict locus with four monic quadratic
equations over the cut. The extra coordinates are twice b,p,q,c on r=1. -/

noncomputable section
namespace CuboidHeight.Cover

open MvPolynomial Chart

def rad : Fin 4 → Bivar :=
  let x := X (0 : Fin 2)
  let y := X (1 : Fin 2)
  ![4-4*x^2, 4-4*x^2+y^2, 4*x^2+y^2, 4+y^2]

theorem rad_size (i : Fin 4) : Size (rad i) 2 9 := by
  have f : Size (4 : Bivar) 0 4 := by simpa using Size.constant (σ := Fin 2) 4
  have a := f.mul ((Size.variableX 0).pow 2)
  have b := f.sub a
  have d : Size (X 1 ^ 2 : Bivar) 2 1 := (Size.variableX 1).pow 2
  fin_cases i
  · exact b.mono (by decide) (by decide)
  · exact b.add d
  · exact (a.add d).mono (by decide) (by decide)
  · exact (f.add d).mono (by decide) (by decide)

variable {K : Type} [Field K]

def Meets (z : Fin 2 → K) (w : Fin 4 → K) : Prop :=
  ∀ i, w i ^ 2 = aeval z (rad i)

def extra (s : Fin 7 → K) : Fin 4 → K := ![2*s 1, 2*s 3, 2*s 4, 2*s 6]

def lift (z : Fin 2 → K) (w : Fin 4 → K) : Fin 7 → K :=
  ![z 0,w 0/2,z 1/2,w 1/2,w 2/2,1,w 3/2]

theorem meets_of_equations {s : Fin 7 → K} (h : Equations s) (hr : s 5 = 1) :
    Meets (base s) (extra s) := by
  have he : (1 : K) = s 0 ^ 2 + s 1 ^ 2 := by simpa [hr] using h.faceR
  intro i
  fin_cases i <;> simp [extra,rad,base,hr,mul_pow,h.faceP,h.faceQ,h.body]
  · linear_combination -4 * he
  · linear_combination -4 * he
  · ring
  · linear_combination -4 * he

variable [CharZero K]

theorem Meets.equations {z : Fin 2 → K} {w : Fin 4 → K} (h : Meets z w) :
    Equations (lift z w) := by
  have hb := h 0
  have hp := h 1
  have hq := h 2
  have hc := h 3
  simp [rad] at hb hp hq hc
  constructor <;> simp [lift,div_pow,hb,hp,hq,hc] <;> ring

theorem base_lift (z : Fin 2 → K) (w : Fin 4 → K) : base (lift z w) = z := by
  funext i
  fin_cases i <;> simp [lift, base]
  field_simp

theorem extra_lift (z : Fin 2 → K) (w : Fin 4 → K) : extra (lift z w) = w := by
  funext i
  fin_cases i <;> simp [lift, extra] <;> field_simp

theorem lift_surj {s : Fin 7 → K} (hr : s 5 = 1) :
    lift (base s) (extra s) = s := by
  funext i
  fin_cases i <;> simp [lift,base,extra,hr]

/-- All projection requirements are at an affine point. Over the base
the only additional equations used will be the four monic squares. -/
def Estimate : Prop :=
  ∀ (z : Fin 2 → ℚ) (w : Fin 4 → ℚ), Meets z w → Strict (lift z w) →
    ∀ H : Bivar, H ≠ 0 → bounded L H → aeval z H = 0 →
      ∀ i, Height.logHeight₁ (z i) ≤ (chartBudget L : ℝ)

theorem parameters_of_cover (he : Estimate) : ParameterEstimate := by
  intro a b d p q r c h H cut
  let s := Jacobian.normalized a b d p q r c
  have hs := Jacobian.onChart_of_cuboid h
  have hbase : base s = xy a d r := by
    unfold base
    rw [show s 5 = 1 from hs.normal]
    simp [s,Jacobian.normalized,coords,xy,div_eq_mul_inv,
      mul_comm,mul_left_comm,mul_assoc]
  have hm : Meets (xy a d r) (extra s) := hbase ▸ meets_of_equations hs.toEquations hs.normal
  have hstrict : Strict (lift (xy a d r) (extra s)) := by
    rw [← hbase, lift_surj hs.normal]
    exact hs.nz
  exact he _ _ hm hstrict H cut.1 cut.2.1 cut.2.2

theorem curve_of_cover (he : Estimate) : CurveEstimate :=
  curve_of_parameters (parameters_of_cover he)

end CuboidHeight.Cover
