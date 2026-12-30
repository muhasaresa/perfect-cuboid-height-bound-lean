import CuboidHeight.Normalized
import CuboidHeight.Similarity

/-! Sarsam §1. Strict rational points, including arbitrary signs, have
one positive primitive representative after taking absolute values.
The common multiplier is rational and positive. Edge order is preserved. -/

noncomputable section
namespace CuboidHeight

open Height

def Candidate.vector (x : Candidate) : Fin 7 → ℚ :=
  Int.cast ∘ coords x.a x.b x.d x.p x.q x.r x.c

structure Represents (s : Fin 7 → ℚ) (x : Candidate) : Prop where
  solution : IsCuboid x.a x.b x.d x.p x.q x.r x.c
  primitive : Primitive x.a x.b x.d
  scale : ∃ k : ℚ, 0 < k ∧ x.vector = k • (fun i => |s i|)

namespace Chart

variable {s : Fin 7 → ℚ}

theorem Equations.abs (h : Equations s) : Equations (fun i => |s i|) := by
  constructor <;> simp only [sq_abs, h.faceP, h.faceQ, h.faceR, h.body]

private theorem clear_one {t : ℕ} (q : ℚ) (hd : q.den ∣ t) :
    ((t / q.den * q.num.natAbs : ℕ) : ℚ) = t * |q| := by
  rw [Nat.cast_mul, ← Int.cast_natCast q.num.natAbs, Int.natCast_natAbs, Int.cast_abs,
    ← Rat.den_mul_eq_num, abs_mul, Nat.abs_cast, ← mul_assoc, ← Nat.cast_mul,
    Nat.div_mul_cancel hd]

theorem Equations.clear {s : Fin 7 → ℚ} (h : Equations s) (hs : Strict s) :
    ∃ (t : ℕ) (x : Candidate), 0 < t ∧ IsCuboid x.a x.b x.d x.p x.q x.r x.c ∧
      x.vector = (t : ℚ) • (fun i => |s i|) := by
  let t := ∏ i, (s i).den
  let n := fun i => t / (s i).den * (s i).num.natAbs
  have ht : 0 < t := Finset.prod_pos fun i _ => (s i).den_pos
  have eq (i) : (n i : ℚ) = t * |s i| :=
    clear_one _ (Finset.dvd_prod_of_mem (fun j => (s j).den) (Finset.mem_univ i))
  have pos (i) : 0 < n i := by
    rw [← Nat.cast_pos (α := ℚ), eq]
    exact mul_pos (Nat.cast_pos.mpr ht) (abs_pos.mpr (hs i))
  have he : Equations (fun i => (n i : ℚ)) := by
    rw [show (fun i => (n i : ℚ)) = (t : ℚ) • (fun i => |s i|) from funext eq]
    exact Jacobian.scale_eqns h.abs _
  refine ⟨t,⟨n 0, n 1, n 2, n 3, n 4, n 5, n 6⟩,ht,?_,?_⟩
  · exact ⟨pos 0, pos 1, pos 2, pos 3, pos 4, pos 5, pos 6, by exact_mod_cast he.faceP,
      by exact_mod_cast he.faceQ, by exact_mod_cast he.faceR, by exact_mod_cast he.body⟩
  · funext i
    fin_cases i <;> simp [Candidate.vector,coords,eq]

end Chart

variable {s : Fin 7 → ℚ} {x y : Candidate}

/-- The primitive representative has the projective height of the input,
even when the coordinate signs differ. Squaring removes the signs. -/
theorem Represents.height (h : Represents s x) : logHeight s = Real.log x.c := by
  obtain ⟨k,hk,he⟩ := h.scale
  have sq : s ^ 2 = (fun i => |s i|) ^ 2 := by
    funext i
    simp only [Pi.pow_apply, sq_abs]
  have e := congrArg logHeight sq
  rw [logHeight_pow, logHeight_pow, Nat.cast_ofNat] at e
  have hz : logHeight x.vector = Real.log x.c := h.solution.projective_height h.primitive
  rw [he, logHeight_smul_eq_logHeight _ hk.ne'] at hz
  linarith

theorem Candidate.vector_injective : Function.Injective Candidate.vector := by
  rintro ⟨a,b,d,p,q,r,c⟩ ⟨a',b',d',p',q',r',c'⟩ he
  rw [Candidate.mk.injEq]
  have eq := fun i => congrFun he i
  exact ⟨by simpa [vector,coords] using eq 0, by simpa [vector,coords] using eq 1,
    by simpa [vector,coords] using eq 2, by simpa [vector,coords] using eq 3,
    by simpa [vector,coords] using eq 4, by simpa [vector,coords] using eq 5,
    by simpa [vector,coords] using eq 6⟩

theorem Represents.unique (hx : Represents s x) (hy : Represents s y) : x = y := by
  have ec : x.c = y.c := Nat.cast_injective (R := ℝ) (Real.log_injOn_pos
    (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hx.solution.hc))
    (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hy.solution.hc))
    (hx.height.symm.trans hy.height))
  obtain ⟨k,_,hk⟩ := hx.scale
  obtain ⟨l,_,hl⟩ := hy.scale
  have nx : x.vector 6 ≠ 0 := hx.solution.strict 6
  rw [hk, Pi.smul_apply, smul_eq_mul] at nx
  have body : x.vector 6 = y.vector 6 := by simp [Candidate.vector, coords, ec]
  rw [hk, hl, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at body
  have same : k = l := mul_right_cancel₀ (right_ne_zero_of_mul nx) body
  exact Candidate.vector_injective (by rw [hk, hl, same])

theorem Chart.Equations.primitive (h : Chart.Equations s) (hs : Chart.Strict s) :
    ∃! x : Candidate, Represents s x := by
  obtain ⟨t,x,ht,hx,hv⟩ := h.clear hs
  obtain ⟨g,y,hg,⟨hy,hp⟩,e⟩ := Candidate.Solution.primitive_scale (x := x) hx
  have back : (g : ℚ) • y.vector = x.vector := by
    rw [e]
    funext i
    fin_cases i <;> simp [Candidate.vector, Candidate.multiple, coords]
  have rep : Represents s y := by
    have pos : (0 : ℚ) < g := Nat.cast_pos.mpr hg
    refine ⟨hy,hp,(g : ℚ)⁻¹ * t,by positivity,?_⟩
    rw [mul_smul, ← hv, ← back, inv_smul_smul₀ pos.ne']
  exact ⟨y,rep,fun z hz => hz.unique rep⟩

theorem strict_rational_iff :
    (∃ s : Fin 7 → ℚ, Chart.Equations s ∧ Chart.Strict s) ↔
      ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c := by
  constructor
  · rintro ⟨s,he,hs⟩
    obtain ⟨x,hx,_⟩ := he.primitive hs
    exact ⟨_,_,_,_,_,_,_,hx.solution⟩
  · rintro ⟨a,b,d,p,q,r,c,h⟩
    exact ⟨_,Chart.equations_rat h,h.strict⟩

end CuboidHeight
