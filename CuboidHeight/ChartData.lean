import CuboidHeight.ChartPolynomials
import Mathlib.Tactic.LinearCombination

/-! Coordinates and rational functions on the open cuboid surface. Indices
0 through 6 always mean a,b,d,p,q,r,c. Rows 0 through 2 always mean r,q,p. -/

noncomputable section
namespace CuboidHeight.Chart

open MvPolynomial

variable {K : Type} [Field K]

structure Equations (s : Fin 7 → K) : Prop where
  faceP : s 3 ^ 2 = s 1 ^ 2 + s 2 ^ 2
  faceQ : s 4 ^ 2 = s 0 ^ 2 + s 2 ^ 2
  faceR : s 5 ^ 2 = s 0 ^ 2 + s 1 ^ 2
  body : s 6 ^ 2 = s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2

def Strict (s : Fin 7 → K) : Prop := ∀ i, s i ≠ 0

def base (s : Fin 7 → K) : Fin 2 → K := ![s 0 / s 5, 2 * s 2 / s 5]
def den : Fin 3 → Fin 7 := ![5,4,3]
def pairA : Fin 3 → Fin 7 × Fin 7 := ![(0,1),(0,2),(1,2)]
def pairB : Fin 3 → Fin 7 × Fin 7 := ![(2,6),(1,6),(0,6)]
def pairC : Fin 3 → Fin 7 × Fin 7 := ![(3,4),(3,5),(4,5)]
def prodAt (s : Fin 7 → K) (pair : Fin 7 × Fin 7) := s pair.1 * s pair.2
def A (s : Fin 7 → K) (i : Fin 3) := prodAt s (pairA i)
def B (s : Fin 7 → K) (i : Fin 3) := prodAt s (pairB i)
def Cc (s : Fin 7 → K) (i : Fin 3) := prodAt s (pairC i)

def num {R : Type} [CommRing R] (w : R) : Fin 3 → R := ![-5*w-1,-2*w,w]
def bot {R : Type} [CommRing R] (w : R) : Fin 3 → R := ![w+1,w-1,1]
def parameter (i : Fin 3) (t : K) : K := ![-(t+1)/(t+5),t/(t+2),t] i

def Relation (s : Fin 7 → K) (i : Fin 3) (w : K) : Prop :=
  B s i * (bot w i ^ 2 - num w i ^ 2) = 2 * A s i * num w i * bot w i

def generators (s : Fin 7 → K) (w : Fin 3 → K) : Fin 3 → Fin 7 → K :=
  ![![s 0/s 5, 2*s 2/s 5, s 1/s 5, s 3/s 5, s 4/s 5, s 6/s 5, w 0],
    ![s 0/s 4, s 1/s 4, s 2/s 4, s 3/s 4, s 5/s 4, s 6/s 4, w 1],
    ![s 0/s 3, s 1/s 3, s 2/s 3, s 4/s 3, s 5/s 3, s 6/s 3, w 2]]

def kappa (s : Fin 7 → K) (i : Fin 3) := s 6 / s (den i)
def sections (s : Fin 7 → K) : Fin 3 → K := ![1,s 0/s 6,s 2/s 6]
def phi (s : Fin 7 → K) := ((s 1/s 5)*(s 3/s 5)*(s 4/s 5))⁻¹
def vals (s : Fin 7 → K) (w : K) (o : Option (Fin 2)) := o.elim w (base s)

variable {s : Fin 7 → K}

theorem Equations.conic (h : Equations s) (i : Fin 3) :
    A s i ^ 2 + B s i ^ 2 = Cc s i ^ 2 := by
  fin_cases i <;>
    simp [A,B,Cc,prodAt,pairA,pairB,pairC,mul_pow,h.faceP,h.faceQ,h.faceR,h.body] <;>
    ring

theorem Equations.u_eval (h : Equations s) (hr : s 5 ≠ 0) (w : K) (i : Fin 7) :
    aeval (vals s w) (u i) = 4 * (s i / s 5) ^ 2 := by
  fin_cases i <;> simp [u,x,y,vals,base] <;> field_simp <;>
    ring_nf <;> simp only [h.faceP,h.faceQ,h.faceR,h.body] <;> ring

theorem Equations.ratio_zero (h : Equations s) (hr : s 5 ≠ 0)
    (j k : Fin 7) (hk : s k ≠ 0) :
    aeval (vals s (s j / s k)) (ratio j k) = 0 := by
  rw [ratio, map_sub, map_mul, map_pow, h.u_eval hr, h.u_eval hr]
  simp only [z, aeval_X, vals, Option.elim_none]
  field_simp
  ring

theorem Equations.form_zero (h : Equations s) (hs : Strict s) :
    aeval (vals s (phi s)) form = 0 := by
  unfold form
  rw [map_sub, map_mul, map_mul, map_mul, h.u_eval (hs 5), h.u_eval (hs 5), h.u_eval (hs 5)]
  simp only [map_pow, map_ofNat, z, aeval_X, vals, Option.elim_none, phi]
  have h1 := hs 1
  have h3 := hs 3
  have h4 := hs 4
  have h5 := hs 5
  field_simp
  ring

def rowPoly : Fin 3 → Poly := ![rowR,rowQ,rowP]
def content : Fin 3 → ℤ := ![64,4,4]

/-- The unscaled equation in the coefficient check of Lemma 4. -/
def raw (i : Fin 3) : Poly :=
  u (pairB i).1 * u (pairB i).2 * (bot z i ^ 2 - num z i ^ 2)^2 -
    4 * (u (pairA i).1 * u (pairA i).2) * num z i ^ 2 * bot z i ^ 2

theorem raw_eq (i : Fin 3) : raw i = (content i : Poly) * rowPoly i := by
  fin_cases i <;> norm_num [raw,content,rowPoly,rowR,rowQ,rowP,u,pairA,pairB,num,bot] <;>
    ring

theorem Equations.row_zero [CharZero K] (h : Equations s) (hr : s 5 ≠ 0) (i : Fin 3) (w : K)
    (hrel : Relation s i w) : aeval (vals s w) (rowPoly i) = 0 := by
  have hn : (content i : K) ≠ 0 := by fin_cases i <;> norm_num [content]
  suffices ev : aeval (vals s w) (raw i) = 0 by
    rw [raw_eq, map_mul, map_intCast] at ev
    exact (mul_eq_zero.mp ev).resolve_left hn
  have n : aeval (vals s w) (num z i) = num w i := by
    fin_cases i <;> simp [num,z,vals]
  have m : aeval (vals s w) (bot z i) = bot w i := by
    fin_cases i <;> simp [bot,z,vals]
  unfold raw
  rw [map_sub, map_mul, map_mul, map_pow, map_sub, map_pow, map_pow,
    map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, m, n, map_ofNat]
  simp only [h.u_eval hr]
  have he := congrArg (fun t => t ^ 2) hrel
  simp only [B, A, prodAt] at he
  field_simp
  linear_combination 16 * he

end CuboidHeight.Chart
