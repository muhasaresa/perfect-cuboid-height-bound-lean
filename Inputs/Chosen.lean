import Inputs.Genus

/-! Combined statement for a fixed rational point. The bounded
elimination polynomial can use any field and linear form returned here. -/

noncomputable section
namespace CuboidHeight.Elimination

open Inputs MvPolynomial IntermediateField Set

abbrev toBar := algebraMap ℚ Qbar

variable {σ : Order} {t u : ℚ} {v : Fin 4 → ℚ}

theorem meets_bar (hm : Cover.Meets (![t,u] ∘ σ) v) :
    Cover.Meets (![toBar t,toBar u] ∘ σ) (toBar ∘ v) := by
  intro i
  rw [← map_pair, Function.comp_assoc, aeval_algebraMap_apply, ← hm i, map_pow]
  rfl

theorem lift_bar (σ : Order) (t u : ℚ) (v : Fin 4 → ℚ) :
    Cover.lift (![toBar t,toBar u] ∘ σ) (toBar ∘ v) =
      toBar ∘ Cover.lift (![t,u] ∘ σ) v := by
  rw [← map_pair]
  funext i
  fin_cases i <;> simp [Cover.lift]

/-- Generic point, separating form and rational image. The genus
assumption enters only the last implication. -/
structure Chosen (K : Type) [Field K] [Algebra Qbar K] [CharZero K] (l : ℕ) (σ : Order)
    (t u : ℚ) (v : Fin 4 → ℚ) (H : Flat ℤ) where
  x : K
  y : K
  w : Fin 4 → K
  c : Coeff
  le : ∀ i, c i ≤ D l
  free : Transcendental Qbar x
  zero : aeval ![x,y] H = 0
  eqns : Cover.Meets (![x,y] ∘ σ) w
  specialize : ∀ f : Flat ℤ, aeval ![x,lin c y w] f = 0 → aeval ![t,lin c u v] f = 0
  model : ∀ f : Flat ℚ, Irreducible (MvPolynomial.map toBar f) →
    aeval ![x,lin c y w] f = 0 → GenusInput → HasModel f

variable {l : ℕ} {H : Flat ℤ}

theorem Regular.choose (hr : Regular l t u H) (hm : Cover.Meets (![t,u] ∘ σ) v)
    (hs : Chart.Strict (Cover.lift (![t,u] ∘ σ) v)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra Qbar K) (_ : CharZero K),
      Nonempty (Chosen K l σ t u v H) := by
  obtain ⟨K,_,_,_,⟨b⟩⟩ := hr.generic Qbar
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Qbar K).injective
  obtain ⟨p⟩ := b.extend (meets_bar hm)
  obtain ⟨c,hc,hgen,hspec⟩ := p.projection
  refine ⟨K,inferInstance,inferInstance,inferInstance,
    ⟨p.x,p.y,p.w,c,hc,p.free,p.cut,p.eqns,?_,?_⟩⟩
  · intro f e
    have h := hspec (MvPolynomial.map (algebraMap ℤ Qbar) f)
    rw [aeval_map_algebraMap,aeval_map_algebraMap] at h
    have eq := h e
    rw [← lin_map, ← map_pair, aeval_algebraMap_apply] at eq
    exact (map_eq_zero_iff _ toBar.injective).mp eq
  · intro f hi he low
    have e : aeval ![p.x,lin c p.y p.w] (MvPolynomial.map toBar f) = 0 := by
      rw [aeval_map_algebraMap,he]
    have spec := p.specializes
    rw [lift_bar] at spec
    exact model_from_coordinates low ⟨hi,p.free,e⟩ hgen p.eqns.equations rfl
      hm.equations rfl hs spec

end CuboidHeight.Elimination
