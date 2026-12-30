import CuboidHeight.FactorThrough
import CuboidHeight.Specialization
import Lib.Curve.PlaneModel.Basic

/-! A generic point of a geometric component through the prescribed
affine point. No rationality of a point on a normalization is used. -/

noncomputable section
namespace CuboidHeight.Elimination

open MvPolynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem degree_second (G : Flat k) : G.degreeOf 1 = (iter k G).natDegree := by
  conv_lhs => rw [← (pack k).apply_symm_apply G]
  exact Polynomial.Bivariate.degreeOf_one_equivMvPolynomial _

theorem irreducible_graph {G : Flat k} (hi : Irreducible G)
    (hd : (iter k G).natDegree ≠ 0) {t u : k} (hz : aeval ![t,u] G = 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : IsAlgClosed F)
      (x y : F) (S : Subalgebra k (F × k)), Curve.IsIrreducibleEquation G x y ∧
        Good S ∧ (x,t) ∈ S ∧ (y,u) ∈ S := by
  obtain ⟨E,_,_,a,b,h⟩ :=
    Curve.exists_isPlaneModel_of_irreducible hi (by rwa [degree_second])
  let F := AlgebraicClosure E
  let e := algebraMap E F
  have hx : Transcendental k (e a) := (transcendental_algebraMap_iff e.injective).2 h.transcendental
  have he : aeval ![e a,e b] G = 0 := by
    rw [← map_pair, aeval_algebraMap_apply, h.aeval_eq_zero, map_zero]
  have eqn : Curve.IsIrreducibleEquation G (e a) (e b) := ⟨hi,hx,he⟩
  obtain ⟨S,hg,hm⟩ := graph_of_zero ![e a,e b] ![t,u] (eqn.specializesOver_of_aeval_eq_zero hz)
  exact ⟨F,inferInstance,inferInstance,inferInstance,e a,e b,S,eqn,hg,hm 0,hm 1⟩

/-- Data on the plane curve before adjoining the four square roots. -/
structure BasePoint (k K : Type) [Field k] [Field K] [Algebra k K]
    (l : ℕ) (t u : k) (H : Flat ℤ) where
  x : K
  y : K
  S : Subalgebra k (K × k)
  graph : Good S
  hx : (x,t) ∈ S
  hy : (y,u) ∈ S
  free : Transcendental k x
  cut : aeval ![x,y] H = 0
  integral : IsIntegral k⟮x⟯ y
  degree : (minpoly k⟮x⟯ y).natDegree ≤ l

theorem Regular.generic {l : ℕ} {t u : ℚ} {H : Flat ℤ} (hr : Regular l t u H)
    (k : Type) [Field k] [CharZero k] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : IsAlgClosed F),
      Nonempty (BasePoint k F l (algebraMap ℚ k t) (algebraMap ℚ k u) H) := by
  obtain ⟨G,hi,hd,hz,hn⟩ := hr.factor k
  obtain ⟨F,_,_,_,x,y,S,eqn,hg,hx,hy⟩ := irreducible_graph hi hn hz
  refine ⟨F, inferInstance, inferInstance, inferInstance,
    ⟨x,y,S,hg,hx,hy,eqn.transcendental,?_,eqn.isIntegral,?_⟩⟩
  · rw [← aeval_map_algebraMap k]
    exact (eqn.aeval_eq_zero_iff_dvd _).mpr hd
  · rw [eqn.natDegree_minpoly]
    have he : MvPolynomial.map (algebraMap ℤ k) H ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ k).injective_int)).mpr hr.ne
    exact (degreeOf_le_totalDegree G 1).trans ((totalDegree_le_of_dvd_of_isDomain hd he).trans
      ((totalDegree_map_le _ _).trans hr.size.1))

structure Fibre (k K : Type) [Field k] [Field K] [Algebra k K] (l : ℕ)
    (σ : Order) (t u : k) (v : Fin 4 → k) (H : Flat ℤ)
    extends BasePoint k K l t u H where
  w : Fin 4 → K
  extra : ∀ i, (w i,v i) ∈ S
  eqns : Cover.Meets (![x,y] ∘ σ) w

variable {l : ℕ} {t u : k} {H : Flat ℤ} {σ : Order} {v : Fin 4 → k}

theorem BasePoint.extend [IsAlgClosed K] (p : BasePoint k K l t u H)
    (hm : Cover.Meets (![t,u] ∘ σ) v) : Nonempty (Fibre k K l σ t u v H) := by
  have hm' (i : Fin 2) : (![p.x,p.y] i, ![t,u] i) ∈ p.S := by
    fin_cases i
    · exact p.hx
    · exact p.hy
  obtain ⟨w,S,ge,hg,eqn,ex⟩ := p.graph.lift_cover
    (z := ![p.x,p.y] ∘ σ) (fun i => hm' (σ i)) hm
  exact ⟨⟨{p with S := S, graph := hg, hx := ge p.hx, hy := ge p.hy},w,ex,eqn⟩⟩

def Fibre.point (p : Fibre k K l σ t u v H) :=
  Cover.lift (![p.x,p.y] ∘ σ) p.w

theorem Fibre.coords [CharZero k] (p : Fibre k K l σ t u v H) (i : Fin 7) :
    (p.point i,Cover.lift (![t,u] ∘ σ) v i) ∈ p.S := by
  apply lift_mem _ p.extra
  intro j
  simp only [Function.comp_apply]
  generalize σ j = r
  fin_cases r
  · exact p.hx
  · exact p.hy

theorem Fibre.strict [CharZero k] (p : Fibre k K l σ t u v H)
    (hs : Chart.Strict (Cover.lift (![t,u] ∘ σ) v)) :
    Chart.Strict p.point := p.graph.strict p.coords hs

theorem Fibre.specializes [CharZero k] (p : Fibre k K l σ t u v H) :
    SpecializesOver k p.point (Cover.lift (![t,u] ∘ σ) v) :=
  fun P e => p.graph _ (eval_mem p.coords P) e

end CuboidHeight.Elimination
