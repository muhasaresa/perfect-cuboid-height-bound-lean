import Inputs.Vojta

/-! From a nonunit in the AAC exceptional set to (13), including
the evaluation step in the actual stalk of the point. -/

noncomputable section
namespace CuboidHeight.Inputs

open VojtaConjecture.Arithmetic VojtaConjecture.Arithmetic.CompleteVarieties
open VojtaConjecture.Arithmetic.TowerBounds
open VojtaConjecture.Arithmetic.VojtaInequality.SchemeSetting
open VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

variable {Y : Variety ℚ} {F : Type} [Field F] [Algebra ℚ F]

theorem point_value (P : Y.Point F) (z : Y.X.presheaf.stalk P.pt) :
    P.value (algebraMap _ Y.K z) = P.eval z :=
  (IsFractionRing.injective _ _).extend_apply _ _ _

theorem unit_of_value (P : Y.Point F) {z : Y.X.presheaf.stalk P.pt}
    (h : P.eval z ≠ 0) : Variety.IsUnitAt P.pt (algebraMap _ Y.K z) := by
  let _ := P.isLocalHom
  have hu : IsUnit z := (isUnit_map_iff P.eval z).mp (isUnit_iff_ne_zero.mpr h)
  obtain ⟨u,rfl⟩ := hu
  let ι := algebraMap (Y.X.presheaf.stalk P.pt) Y.K
  refine ⟨(u.isUnit.map ι).ne_zero, ⟨_,rfl⟩, ⟨↑(u⁻¹),?_⟩⟩
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, Units.inv_mul, map_one]

theorem map_aeval_int {A B σ : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (x : σ → A) (H : MvPolynomial σ ℤ) :
    φ (aeval x H) = aeval (φ ∘ x) H := by
  rw [aeval_eq_eval₂Hom, map_eval₂Hom, aeval_eq_eval₂Hom]
  exact eval₂Hom_congr (RingHom.ext_int _ _) rfl rfl

/-- All variables are regular at P. Lift them to the stalk *before* evaluating H.
The point's total value function need not be a ring homomorphism on the field. -/
theorem nonunit_zero {σ : Type} (P : Y.Point F) (t : σ → Y.K)
    (reg : ∀ i, IsRegularAt P.pt (t i)) (H : MvPolynomial σ ℤ)
    (h : ¬ Variety.IsUnitAt P.pt (aeval t H)) :
    aeval (P.value ∘ t) H = 0 := by
  choose x hx using reg
  let ι := algebraMap (Y.X.presheaf.stalk P.pt) Y.K
  have ht : ι ∘ x = t := funext hx
  have he : P.value ∘ t = P.eval ∘ x := by
    rw [← ht]
    exact funext fun i => point_value P (x i)
  rw [he, ← map_aeval_int]
  by_contra hn
  have hu := unit_of_value P hn
  rw [map_aeval_int, ht] at hu
  exact h hu

theorem unit_one (x : Y.X) : Variety.IsUnitAt (V := Y) x 1 := by
  refine ⟨one_ne_zero, ⟨1,map_one _⟩, ?_⟩
  rw [inv_one]
  exact ⟨1,map_one _⟩

private theorem cut_of_exceptional {n e a d r : ℕ} (hd : n = 2)
    {x : Fin n → ℚ} (hx : HEq x (xy a d r)) (ex : Exceptional e x) :
    ∃ H, Cut e a d r H := by
  subst n
  rw [eq_of_heq hx] at ex
  exact ex

theorem exceptional_cut {K D : Y.Divisor} {g e a d r : ℕ}
    (Δ : Data K D K g) (P : Y.Point ℚ)
    (hdim : Y.dim = 2) (hk : P.pt ∉ K.support) (hd : P.pt ∉ D.support)
    (charts : ∀ i, P.pt ∈ (Δ.atlas.U i).1) (hs : Δ.σ 0 = 1)
    (hxy : HEq (P.value ∘ Δ.atlas.τ) (xy a d r))
    (hex : P.pt ∈ Δ.exceptional e) : ∃ H, Cut e a d r H := by
  rcases hex with ((h | h) | h) | ((⟨i,h⟩ | h) | ⟨H,hn,hb,hnu⟩)
  · exact (hk h).elim
  · exact (hd h).elim
  · exact (hk h).elim
  · exact (h (charts i)).elim
  · exact (h (hs.symm ▸ unit_one (Y := Y) P.pt)).elim
  · have reg (i : Fin Y.dim) : IsRegularAt P.pt (Δ.atlas.τ i) := by
      apply (Δ.atlas.coordinates 0 (Δ.atlas.τ i)).mpr _ P.pt (charts 0)
      let _ : Algebra ℚ Y.K := Y.algebra
      exact Algebra.subset_adjoin (Set.mem_range_self (Δ.atlas.base i))
    exact cut_of_exceptional hdim hxy ⟨H,hn,hb,nonunit_zero P _ reg H hnu⟩

end CuboidHeight.Inputs
