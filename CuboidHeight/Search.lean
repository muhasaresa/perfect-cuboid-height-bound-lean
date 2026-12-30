import CuboidHeight.Primitive
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Sqrt

/-! An executable version of §7. Enumerate edges below the bound, reconstruct
all four diagonals and test the exact equations. The body cutoff is inclusive.
All loops use finite lists, with no natural subtraction or early exits. -/

namespace CuboidHeight

structure Candidate where
  a : ℕ
  b : ℕ
  d : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  c : ℕ
  deriving DecidableEq, Repr

def reconstruct (a b d : ℕ) : Candidate :=
  ⟨a, b, d, (b^2 + d^2).sqrt, (a^2 + d^2).sqrt,
    (a^2 + b^2).sqrt, (a^2 + b^2 + d^2).sqrt⟩

def Candidate.edges (x : Candidate) := [x.a, x.b, x.d]

def Candidate.Valid (x : Candidate) (u : ℕ) : Prop :=
  x.a ≤ x.b ∧ x.b ≤ x.d ∧ x.c ≤ u ∧ Primitive x.a x.b x.d ∧
    IsCuboid x.a x.b x.d x.p x.q x.r x.c

instance (a b d p q r c : ℕ) : Decidable (IsCuboid a b d p q r c) :=
  decidable_of_iff
    (0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < c ∧
      p ^ 2 = b ^ 2 + d ^ 2 ∧ q ^ 2 = a ^ 2 + d ^ 2 ∧
      r ^ 2 = a ^ 2 + b ^ 2 ∧ c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2)
    ⟨fun ⟨ha,hb,hd,hp,hq,hr,hc,P,Q,R,C⟩ => ⟨ha,hb,hd,hp,hq,hr,hc,P,Q,R,C⟩,
     fun h => ⟨h.ha,h.hb,h.hd,h.hp,h.hq,h.hr,h.hc,h.faceP,h.faceQ,h.faceR,h.body⟩⟩

instance (x : Candidate) (u : ℕ) : Decidable (x.Valid u) := by
  unfold Candidate.Valid Primitive
  infer_instance

def candidates (u : ℕ) : List Candidate :=
  (List.range u).flatMap fun a =>
    (List.range u).flatMap fun b =>
      (List.range u).map fun d => reconstruct a b d

def search (u : ℕ) : List Candidate :=
  ((candidates u).filter fun x => decide (x.Valid u)).dedup

def hasSolution (u : ℕ) : Bool := (search u).any fun _ => true

variable {a b d p q r c u : ℕ} {x y : Candidate}

theorem IsCuboid.reconstruct_eq (h : IsCuboid a b d p q r c) :
    reconstruct a b d = ⟨a,b,d,p,q,r,c⟩ := by
  unfold reconstruct
  rw [← h.body, ← h.faceP, ← h.faceQ, ← h.faceR]
  simp only [Nat.sqrt_eq']

theorem mem_search : x ∈ search u ↔ x.Valid u := by
  rw [search, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
  obtain ⟨_, _, hu, _, h⟩ := hv
  obtain ⟨ha,hb,hd,_⟩ := h.belowBody
  unfold candidates
  refine List.mem_flatMap.mpr ⟨x.a, List.mem_range.mpr (ha.trans_le hu), ?_⟩
  refine List.mem_flatMap.mpr ⟨x.b, List.mem_range.mpr (hb.trans_le hu), ?_⟩
  exact List.mem_map.mpr ⟨x.d, List.mem_range.mpr (hd.trans_le hu), h.reconstruct_eq⟩

theorem search_nodup (u : ℕ) : (search u).Nodup := List.nodup_dedup _

theorem search_unique (hx : x ∈ search u) (hy : y ∈ search u)
    (he : x.edges.Perm y.edges) : x = y := by
  have sorted : ∀ z ∈ search u, z.edges.Pairwise (· ≤ ·) := by
    intro z hz
    obtain ⟨hab,hbd,_⟩ := mem_search.mp hz
    simp [Candidate.edges, hab, hbd, hab.trans hbd]
  have hh := List.Perm.eq_of_pairwise' (sorted x hx) (sorted y hy) he
  simp only [Candidate.edges, List.cons.injEq] at hh
  have ex : reconstruct x.a x.b x.d = x := (mem_search.mp hx).2.2.2.2.reconstruct_eq
  have ey : reconstruct y.a y.b y.d = y := (mem_search.mp hy).2.2.2.2.reconstruct_eq
  rw [← ex, hh.1, hh.2.1, hh.2.2.1, ey]

theorem IsCuboid.swapAB (h : IsCuboid a b d p q r c) : IsCuboid b a d q p r c :=
  ⟨h.hb, h.ha, h.hd, h.hq, h.hp, h.hr, h.hc, h.faceQ, h.faceP,
    h.faceR.trans (Nat.add_comm _ _), h.body.trans (by rw [Nat.add_comm (a ^ 2)])⟩

theorem IsCuboid.swapBD (h : IsCuboid a b d p q r c) : IsCuboid a d b p r q c :=
  ⟨h.ha, h.hd, h.hb, h.hp, h.hr, h.hq, h.hc,
    h.faceP.trans (Nat.add_comm _ _), h.faceR, h.faceQ,
    h.body.trans (Nat.add_right_comm _ _ _)⟩

theorem Primitive.swapAB (h : Primitive a b d) : Primitive b a d := by
  unfold Primitive at *
  rwa [Nat.gcd_comm b a]

theorem Primitive.swapBD (h : Primitive a b d) : Primitive a d b := by
  unfold Primitive at *
  rwa [Nat.gcd_assoc, Nat.gcd_comm d b, ← Nat.gcd_assoc]

private theorem ordered (h : IsCuboid a b d p q r c) (hg : Primitive a b d)
    (hu : c ≤ u) (hab : a ≤ b) (hbd : b ≤ d) :
    (⟨a,b,d,p,q,r,c⟩ : Candidate) ∈ search u :=
  mem_search.mpr ⟨hab, hbd, hu, hg, h⟩

private theorem order_two (h : IsCuboid a b d p q r c) (hg : Primitive a b d)
    (hu : c ≤ u) (hab : a ≤ b) :
    ∃ z ∈ search u, [a,b,d].Perm z.edges ∧ z.c = c := by
  rcases le_total b d with hbd | hdb
  · exact ⟨_, ordered h hg hu hab hbd, List.Perm.refl _, rfl⟩
  have perm : [a,b,d].Perm [a,d,b] := List.Perm.cons _ (List.Perm.swap _ _ _)
  rcases le_total a d with had | hda
  · exact ⟨_, ordered h.swapBD hg.swapBD hu had hdb, perm, rfl⟩
  · exact ⟨_, ordered h.swapBD.swapAB hg.swapBD.swapAB hu hda hab,
      perm.trans (List.Perm.swap _ _ _), rfl⟩

theorem search_complete (h : IsCuboid a b d p q r c) (hg : Primitive a b d)
    (hu : c ≤ u) : ∃ z ∈ search u, [a,b,d].Perm z.edges ∧ z.c = c := by
  rcases le_total a b with hab | hba
  · exact order_two h hg hu hab
  · obtain ⟨z,hz,he,hc⟩ := order_two h.swapAB hg.swapAB hu hba
    exact ⟨z,hz,(List.Perm.swap b a [d]).trans he,hc⟩

theorem hasSolution_iff (u : ℕ) :
    hasSolution u = true ↔ ∃ a b d p q r c : ℕ,
      IsCuboid a b d p q r c ∧ Primitive a b d ∧ c ≤ u := by
  rw [hasSolution, List.any_eq_true]
  constructor
  · rintro ⟨z,hz,_⟩
    obtain ⟨_,_,hc,hg,h⟩ := mem_search.mp hz
    exact ⟨_,_,_,_,_,_,_,h,hg,hc⟩
  · rintro ⟨a,b,d,p,q,r,c,h,hg,hu⟩
    obtain ⟨z,hz,_⟩ := search_complete h hg hu
    exact ⟨z,hz,rfl⟩

/-- Both directions refer to arbitrary positive integral solutions on the right. -/
theorem decide_of_height_bound (bound : HeightBound) :
    hasSolution U = true ↔ ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c := by
  rw [hasSolution_iff]
  constructor
  · rintro ⟨a,b,d,p,q,r,c,h,_⟩
    exact ⟨_,_,_,_,_,_,_,h⟩
  · rintro ⟨a,b,d,p,q,r,c,h⟩
    obtain ⟨_,_,h',hg⟩ := h.normalize
    exact ⟨_,_,_,_,_,_,_,h',hg,(bound _ _ _ _ _ _ _ h' hg).le⟩

end CuboidHeight
