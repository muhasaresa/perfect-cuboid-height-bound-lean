import CuboidHeight.Fibres

/-! Factor through a prescribed point and transport the leading
coefficient when the constant field is enlarged. -/

noncomputable section
namespace CuboidHeight.Elimination

theorem factor_zero {A B : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing B] [IsDomain B] {F : Type} [FunLike F A B] [RingHomClass F A B]
    (φ : F) {a : A} (ha : a ≠ 0) (hz : φ a = 0) :
    ∃ p : A, Irreducible p ∧ p ∣ a ∧ φ p = 0 := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ha rfl).elim
  | h₂ a h => exact ((h.map φ).ne_zero hz).elim
  | h₃ a p hn hp ih =>
    rw [map_mul,mul_eq_zero] at hz
    rcases hz with h | h
    · exact ⟨p,hp.irreducible,dvd_mul_right _ _,h⟩
    · obtain ⟨p',hi,hd,hz⟩ := ih hn h
      exact ⟨p',hi,hd.trans (dvd_mul_left _ _),hz⟩

open Polynomial

theorem iter_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (P : Flat A) :
    iter B (MvPolynomial.map φ P) = (iter A P).map (mapRingHom φ) := by
  ext j i
  rw [coeff_iter, MvPolynomial.coeff_map, coeff_map]
  change _ = (((iter A P).coeff j).map φ).coeff i
  rw [coeff_map, coeff_iter]

theorem iter_map_leading {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (hinj : Function.Injective φ) (P : Flat A) :
    (iter B (MvPolynomial.map φ P)).leadingCoeff = (iter A P).leadingCoeff.map φ := by
  have hi : Function.Injective (mapRingHom φ) := map_injective φ hinj
  rw [iter_map, leadingCoeff_map_of_injective hi]
  rfl

theorem degree_pos_of_good {k : Type} [Field k] {t u : k} {H : Flat k}
    (hz : MvPolynomial.aeval ![t,u] H = 0) (good : aeval t (iter k H).leadingCoeff ≠ 0) :
    (iter k H).natDegree ≠ 0 := by
  intro h
  rw [← eval_iter, eq_C_of_natDegree_eq_zero h, eval₂_C] at hz
  apply good
  rw [leadingCoeff,h]
  exact hz

theorem regular_factor {k : Type} [Field k] {t u : k} {H : Flat k}
    (hn : H ≠ 0) (hz : MvPolynomial.aeval ![t,u] H = 0)
    (good : aeval t (iter k H).leadingCoeff ≠ 0) :
    ∃ f : Flat k, Irreducible f ∧ f ∣ H ∧ MvPolynomial.aeval ![t,u] f = 0 ∧
      (iter k f).natDegree ≠ 0 := by
  obtain ⟨f,hi,hd,he⟩ := factor_zero (MvPolynomial.aeval ![t,u]) hn hz
  refine ⟨f,hi,hd,he,degree_pos_of_good he ?_⟩
  obtain ⟨g,hg⟩ := hd
  rw [hg,map_mul,leadingCoeff_mul,map_mul] at good
  exact left_ne_zero_of_mul good

theorem map_pair {A B : Type} (φ : A → B) (x y : A) :
    φ ∘ ![x,y] = ![φ x, φ y] := by
  funext i
  fin_cases i <;> rfl

theorem Regular.factor {l : ℕ} {t u : ℚ} {H : Flat ℤ} (h : Regular l t u H)
    (k : Type) [Field k] [CharZero k] :
    ∃ f : Flat k, Irreducible f ∧ f ∣ MvPolynomial.map (algebraMap ℤ k) H ∧
      MvPolynomial.aeval ![algebraMap ℚ k t,algebraMap ℚ k u] f = 0 ∧
      (iter k f).natDegree ≠ 0 := by
  have inj : Function.Injective (algebraMap ℤ k) := (algebraMap ℤ k).injective_int
  refine regular_factor ((map_ne_zero_iff _
    (MvPolynomial.map_injective _ inj)).mpr h.ne) ?_ ?_
  · rw [MvPolynomial.aeval_map_algebraMap, ← map_pair,
        MvPolynomial.aeval_algebraMap_apply,h.zero,map_zero]
  · rw [iter_map_leading _ inj,aeval_map_algebraMap,aeval_algebraMap_apply]
    exact (map_ne_zero_iff _ (algebraMap ℚ k).injective).mpr h.good

end CuboidHeight.Elimination
