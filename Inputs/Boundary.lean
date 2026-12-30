import Inputs.Projective

/-! Empty boundary, Weil functions, and modulus in the actual V interface. -/

noncomputable section
namespace CuboidHeight.Inputs

open VojtaConjecture.Arithmetic.CompleteVarieties
open VojtaConjecture.Arithmetic.TowerBounds
open AlgebraicGeometry

variable {Y : Variety ℚ}

def boundary (Y : Variety ℚ) : Y.Divisor where
  eqn := fun _ => 1
  locally := fun _ => ⟨⊤, trivial, fun y _ => by rw [div_one]; exact unit_one (Y := Y) y⟩

theorem off_boundary (x : Y.X) : x ∉ (boundary Y).support :=
  fun h => h (unit_one (Y := Y) x)

theorem nc_one (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    HasNormalCrossings (1 : R) := by
  refine ⟨R, inferInstance, inferInstance, inferInstance, Algebra.id R,
    inferInstance, inferInstance, ?_, 0, Fin.elim0, ?_, ?_⟩
  · simp
  · exact ⟨fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  · simp

theorem boundary_nc (Y : Variety ℚ) : (boundary Y).IsNormalCrossings := by
  let _ : IsLocallyNoetherian Y.X := LocallyOfFiniteType.isLocallyNoetherian Y.toBase
  intro x _
  exact ⟨1, map_one _, nc_one _⟩

variable {q s : ℕ} {A : Y.Atlas q s} {K : Y.Divisor} {f : Fin (q+1) → Y.K}
  {l : Y.LocalHeight}

theorem weil_of_modulus (eqs : ∀ i, K.IsEquationOn (A.U i) (f i))
    (h : ∀ M, ∃ N, HasModulus A K f l M N) : K.IsWeilFunction l := by
  intro x
  obtain ⟨i,hi⟩ := A.covers x
  refine ⟨A.U i, f i, s, A.t i, hi, eqs i, A.coordinates i, ?_⟩
  intro M
  obtain ⟨N,hN⟩ := h M
  exact ⟨N, fun F _ _ _ P w => hN F P w i⟩

theorem boundary_modulus (h : ∀ i, f i = 1) (M N : ℕ+) :
    HasModulus A (boundary Y) f (localZero Y) M N := by
  intro F _ _ _ P w i _ _ _
  have hp : P.value 1 = 1 := by
    have he := point_value P 1
    rwa [map_one, map_one] at he
  rw [h i, hp, norm_one, Real.log_one, add_zero]
  change |(0 : ℝ)| ≤ _
  rw [abs_zero]
  exact Real.log_nonneg (one_le_bound w N)

/-- Exactly the chart information needed to control all extension-field points. -/
def ControlsRows (A : Y.Atlas q s) (K : Y.Divisor) (z : Fin 7 → Y.K)
    (f : Fin (q+1) → Y.K) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra ℚ F] (P : Y.Point F)
    (i : Fin (q+1)), P.pt ∈ (A.U i).1 → P.pt ∉ K.support →
      RowControl (P.value ∘ z) (P.value (f i)) (P.value ∘ A.t i)

theorem height_modulus {z : Fin 7 → Y.K}
    (rows : ControlsRows A K z f) (M : ℕ+) :
    HasModulus A K f (localHeight K z) M (2 * M) := by
  intro F _ _ _ P w i hi hk small
  simp only [localHeight, ite_eq_right hk]
  exact local_modulus w M (rows F P i hi hk) small

def twiceFactorial (e : ℕ) : ℕ+ := 2 * factorial e

theorem twiceFactorial_eq (e : ℕ) : (twiceFactorial e : ℕ) = modulusN e := rfl

theorem explicit_modulus {g : ℕ} {z : Fin 7 → Y.K} (Δ : Data K (boundary Y) K g)
    (rows : ControlsRows Δ.atlas K z Δ.κ) (hd : ∀ i, Δ.h i = 1) (ha : Δ.a = Δ.κ)
    (e : ℕ) :
    Δ.IsModulus e (1 / 2) (localHeight K z) (localZero Y) (localHeight K z)
      (twiceFactorial e) := by
  refine ⟨height_modulus rows _, boundary_modulus hd _ _, ?_, ?_⟩
  · rw [ha]; exact height_modulus rows _
  · intro h; norm_num at h

end CuboidHeight.Inputs
