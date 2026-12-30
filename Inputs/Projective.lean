import Inputs.Places

/-! Match V's sum of local logarithms to Mathlib's projective height. -/

noncomputable section
namespace CuboidHeight.Inputs

open VojtaConjecture.Arithmetic.CompleteVarieties
open NumberField Function Height

variable {F : Type} [Field F] [NumberField F]

theorem finprod_places (f : Place F → ℝ)
    (hf : HasFiniteMulSupport fun v : FinitePlace F => f (.inr v)) :
    (∏ᶠ w, f w) = (∏ v : InfinitePlace F, f (.inl v)) * ∏ᶠ v : FinitePlace F, f (.inr v) := by
  let l : InfinitePlace F → Place F := Sum.inl
  let r : FinitePlace F → Place F := Sum.inr
  have hdis : Disjoint (Set.range l) (Set.range r) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    cases h
  have hfin : (Set.range r ∩ mulSupport f).Finite := by
    have him := Set.Finite.image r hf
    apply him.subset
    rintro _ ⟨⟨v,rfl⟩,hv⟩
    exact ⟨v,hv,rfl⟩
  have h := finprod_mem_union' (f := f) hdis ((Set.finite_range l).inter_of_left _) hfin
  unfold l r at h
  rwa [Set.range_inl_union_range_inr, finprod_mem_univ,
    finprod_mem_range Sum.inl_injective, finprod_mem_range Sum.inr_injective,
    finprod_eq_prod_of_fintype (fun v : InfinitePlace F => f (.inl v))] at h

theorem infinite_sup (v : InfinitePlace F) (z : Fin 7 → F) (hz : ∀ i, z i ≠ 0) :
    (⨆ i, Place.norm (.inl v) (z i)) = (⨆ i, v (z i)) ^ v.mult := by
  obtain ⟨i,hi⟩ := Finite.exists_max fun i => v (z i)
  have he : (⨆ j, v (z j)) = v (z i) :=
    le_antisymm (ciSup_le hi) (Finite.le_ciSup (fun j => v (z j)) i)
  rw [he]
  change (⨆ j, v (z j) ^ v.mult) = _
  refine le_antisymm (ciSup_le fun j => ?_)
    (Finite.le_ciSup (fun j => v (z j) ^ v.mult) i)
  exact pow_le_pow_left₀ (InfinitePlace.pos_iff.mpr (hz j)).le (hi j) _

theorem log_sum_eq_height (z : Fin 7 → F) (hz : ∀ i, z i ≠ 0) :
    (∑ᶠ w : Place F, localLog w z) = logHeight z := by
  have hn : z ≠ 0 := fun e => hz 0 (congrFun e 0)
  let f : Place F → ℝ := fun w => ⨆ i, w.norm (z i)
  have hp (w : Place F) : 0 < f w :=
    (norm_pos w (hz 0)).trans_le (Finite.le_ciSup (fun i => w.norm (z i)) 0)
  have hfin : HasFiniteMulSupport fun v : FinitePlace F => f (.inr v) :=
    HasFiniteMulSupport.iSup (f := fun i (v : FinitePlace F) => v (z i))
      (fun i => FinitePlace.hasFiniteMulSupport (hz i))
  change (∑ᶠ w, Real.log (f w)) = _
  rw [← Real.log_finprod hp, finprod_places f hfin, logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq hn]
  have he (v : InfinitePlace F) : f (.inl v) = (⨆ i, v (z i)) ^ v.mult := infinite_sup v z hz
  simp only [he]
  rfl

variable {Y : Variety ℚ}

/-- Only points off the divisor support are used in a modulus. -/
def localHeight (K : Y.Divisor) (z : Fin 7 → Y.K) : Y.LocalHeight := by
  classical
  exact fun _ _ _ _ P w => if P.pt ∈ K.support then 0 else localLog w (P.value ∘ z)

theorem localHeight_eq {a b d p q r c : ℕ} (h : IsCuboid a b d p q r c)
    (hg : Primitive a b d) {K : Y.Divisor} {z : Fin 7 → Y.K} {P : Y.Point ℚ}
    (hk : P.pt ∉ K.support)
    (hz : P.value ∘ z = (c : ℚ)⁻¹ • (Int.cast ∘ coords a b d p q r c : Fin 7 → ℚ)) :
    (localHeight K z).height P = Real.log c := by
  have hc : (c : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr h.hc.ne')
  have nonzero : ∀ i, (P.value ∘ z) i ≠ 0 := by
    rw [hz]
    exact fun i => mul_ne_zero hc (h.strict i)
  simp only [Variety.LocalHeight.height, Module.finrank_self, Nat.cast_one, div_one,
    localHeight, ite_eq_right hk]
  rw [log_sum_eq_height _ nonzero, hz, logHeight_smul_eq_logHeight _ hc, h.projective_height hg]

end CuboidHeight.Inputs
