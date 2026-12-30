import CuboidHeight.Cover

/-! A simultaneous specialization of the affine coordinates. The graph
is a subalgebra of a product, with injective first projection. When a
square root is adjoined, at least one choice of sign preserves this
property. This does not require a smooth point of the base curve. -/

noncomputable section
namespace CuboidHeight.Elimination

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Every relation holding in the first factor still holds in the second. -/
def Good (S : Subalgebra k (K × k)) : Prop :=
  ∀ p ∈ S, p.1 = 0 → p.2 = 0

def ExtendsBy (S : Subalgebra k (K × k)) (y : K) (u : k) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a.1 + b.1 * y = 0 → a.2 + b.2 * u = 0

variable {S : Subalgebra k (K × k)}

theorem Good.sign (h : Good S) {y : K} {u : k} (sq : (y ^ 2, u ^ 2) ∈ S) :
    ExtendsBy S y u ∨ ExtendsBy S (-y) u := by
  by_contra! hn
  unfold ExtendsBy at hn
  push Not at hn
  obtain ⟨⟨a,ha,b,hb,e,f⟩,c,hc,d,hd,g,i⟩ := hn
  have first : a.2*c.2 + b.2*d.2*u^2 = 0 := by
    apply h _ (S.add_mem (S.mul_mem ha hc) (S.mul_mem (S.mul_mem hb hd) sq))
    change a.1*c.1 + b.1*d.1*y^2 = 0
    linear_combination c.1 * e - b.1 * y * g
  have second : a.2*d.2 + b.2*c.2 = 0 := by
    apply h _ (S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc))
    change a.1*d.1 + b.1*c.1 = 0
    linear_combination d.1 * e + b.1 * g
  apply mul_ne_zero f i
  linear_combination first + u * second

/-- A subalgebra with two module generators over the initial graph. -/
def quadratic (S : Subalgebra k (K × k)) (Y : K × k) (sq : Y ^ 2 ∈ S) :
    Subalgebra k (K × k) where
  carrier := {x | ∃ a ∈ S, ∃ b ∈ S, x = a + b * Y}
  algebraMap_mem' t := ⟨_, S.algebraMap_mem t, 0, S.zero_mem, by simp⟩
  zero_mem' := ⟨0,S.zero_mem,0,S.zero_mem,by simp⟩
  one_mem' := ⟨1,S.one_mem,0,S.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨_, S.add_mem ha hc, _, S.add_mem hb hd, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨_, S.add_mem (S.mul_mem ha hc) (S.mul_mem (S.mul_mem hb hd) sq),
      _, S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), by ring⟩

theorem ExtendsBy.extend {y : K} {u : k} (h : ExtendsBy S y u)
    (sq : (y ^ 2, u ^ 2) ∈ S) :
    ∃ S' : Subalgebra k (K × k), S ≤ S' ∧ Good S' ∧ (y,u) ∈ S' := by
  have sq' : (y,u) ^ 2 ∈ S := by
    rw [pow_two]; rw [pow_two,pow_two] at sq
    exact sq
  refine ⟨quadratic S (y,u) sq', ?_, ?_, 0,S.zero_mem,1,S.one_mem,by simp⟩
  · intro a ha
    exact ⟨a,ha,0,S.zero_mem,by simp⟩
  · rintro _ ⟨a,ha,b,hb,rfl⟩ e
    exact h a ha b hb e

theorem Good.extend_square [IsAlgClosed K] (h : Good S) {x : K} {u : k}
    (sq : (x,u ^ 2) ∈ S) :
    ∃ (y : K) (S' : Subalgebra k (K × k)), y ^ 2 = x ∧ S ≤ S' ∧ Good S' ∧ (y,u) ∈ S' := by
  obtain ⟨y,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  rcases h.sign sq with hp | hn
  · obtain ⟨S',ge,hg,hm⟩ := hp.extend sq
    exact ⟨y,S',rfl,ge,hg,hm⟩
  · obtain ⟨S',ge,hg,hm⟩ := hn.extend (by simpa only [neg_sq] using sq)
    exact ⟨-y,S',neg_sq _,ge,hg,hm⟩

theorem Good.extend_family [IsAlgClosed K] {ι : Type} [Fintype ι] (h : Good S)
    {x : ι → K} {u : ι → k} (sq : ∀ i, (x i,u i ^ 2) ∈ S) :
    ∃ (y : ι → K) (S' : Subalgebra k (K × k)), S ≤ S' ∧ Good S' ∧
      ∀ i, y i ^ 2 = x i ∧ (y i,u i) ∈ S' := by
  classical
  have step (I : Finset ι) :
      ∃ (y : ι → K) (S' : Subalgebra k (K × k)), S ≤ S' ∧ Good S' ∧
        ∀ i ∈ I, y i ^ 2 = x i ∧ (y i,u i) ∈ S' := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0,S,le_rfl,h,by simp⟩
    | @insert i I hi ih =>
      obtain ⟨y,S',ge,hg,hy⟩ := ih
      obtain ⟨z,S'',hz,ge',hg',hm⟩ := hg.extend_square (ge (sq i))
      refine ⟨Function.update y i z,S'',ge.trans ge',hg',?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [Function.update_self]
        exact ⟨hz,hm⟩
      · rw [Function.update_of_ne (show j ≠ i from fun eq => hi (eq ▸ hj))]
        exact ⟨(hy j hj).1,ge' (hy j hj).2⟩
  simpa using step Finset.univ

open MvPolynomial

theorem eval_mem {ι : Type} {z : ι → K} {v : ι → k} (h : ∀ i, (z i,v i) ∈ S)
    (P : MvPolynomial ι k) : (aeval z P,aeval v P) ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C,aeval_C]; exact S.algebraMap_mem a
  | add P Q hp hq => rw [map_add,map_add]; exact S.add_mem hp hq
  | mul_X P i hp => rw [map_mul,map_mul,aeval_X,aeval_X]; exact S.mul_mem hp (h i)

theorem eval_int_mem {ι : Type} {z : ι → K} {v : ι → k} (h : ∀ i, (z i,v i) ∈ S)
    (P : MvPolynomial ι ℤ) : (aeval z P,aeval v P) ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C,aeval_C]; exact S.intCast_mem a
  | add P Q hp hq => rw [map_add,map_add]; exact S.add_mem hp hq
  | mul_X P i hp => rw [map_mul,map_mul,aeval_X,aeval_X]; exact S.mul_mem hp (h i)

/-- Simultaneously choose the four signs above the prescribed point. -/
theorem Good.lift_cover [IsAlgClosed K] (h : Good S) {z : Fin 2 → K}
    {v : Fin 2 → k} {u : Fin 4 → k} (hmem : ∀ i, (z i,v i) ∈ S)
    (hm : Cover.Meets v u) :
    ∃ (y : Fin 4 → K) (S' : Subalgebra k (K × k)), S ≤ S' ∧ Good S' ∧
      Cover.Meets z y ∧ ∀ i, (y i,u i) ∈ S' := by
  have he (i : Fin 4) : (aeval z (Cover.rad i),u i ^ 2) ∈ S := by
    rw [hm i]
    exact eval_int_mem hmem _
  obtain ⟨y,S',ge,hg,hy⟩ := h.extend_family he
  exact ⟨y,S',ge,hg,fun i => (hy i).1,fun i => (hy i).2⟩

theorem graph_of_zero {ι : Type} (z : ι → K) (u : ι → k)
    (h : ∀ P : MvPolynomial ι k, aeval z P = 0 → aeval u P = 0) :
    ∃ S : Subalgebra k (K × k), Good S ∧ ∀ i, (z i,u i) ∈ S := by
  refine ⟨((aeval z).prod (aeval u)).range, ?_, ?_⟩
  · rintro _ ⟨P,rfl⟩
    exact h P
  · intro i
    exact ⟨X i, by simp⟩

theorem lift_mem [CharZero k] {z : Fin 2 → K} {v : Fin 2 → k}
    {w : Fin 4 → K} {u : Fin 4 → k} (hz : ∀ i, (z i,v i) ∈ S)
    (hw : ∀ i, (w i,u i) ∈ S) (i : Fin 7) :
    (Cover.lift z w i,Cover.lift v u i) ∈ S := by
  have half {a : K} {b : k} (ha : (a,b) ∈ S) : (a/2,b/2) ∈ S := by
    have ht : (algebraMap k K (2 : k)⁻¹,(2 : k)⁻¹) ∈ S := S.algebraMap_mem _
    rw [div_eq_mul_inv,div_eq_mul_inv]
    rw [map_inv₀,map_ofNat] at ht
    exact S.mul_mem ha ht
  fin_cases i
  · exact hz 0
  · exact half (hw 0)
  · exact half (hz 1)
  · exact half (hw 1)
  · exact half (hw 2)
  · exact S.one_mem
  · exact half (hw 3)

theorem Good.strict {ι : Type} {z : ι → K} {v : ι → k}
    (h : Good S) (hm : ∀ i, (z i,v i) ∈ S) (hn : ∀ i, v i ≠ 0) :
    ∀ i, z i ≠ 0 := fun i he => hn i (h _ (hm i) he)

end CuboidHeight.Elimination
