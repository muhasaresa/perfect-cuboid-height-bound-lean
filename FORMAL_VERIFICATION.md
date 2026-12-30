# Formal verification report

**A Formally Verified Explicit Height Bound and Decision Procedure for the Perfect Cuboid Problem**

Lawrence Sarsam · [Public software](https://github.com/muhasaresa/perfect-cuboid-height-bound-lean) · Version 1.0.0

The height bound and the correctness of the terminating decision procedure are unconditional mathematical results in the stated foundations. The theorem leaves open whether a perfect cuboid exists. All runs below were computer-assisted, with AI assistance in the mathematical work, implementation and verification. They do not establish independent human peer review.

## 1. Identification

This report concerns the proof sources identified by the following two SHA-256 digests. They are the same inputs used for the reference runs in section 6. Files are listed by name and digest in the linked manifests.

| Scope | Files | Manifest SHA-256 |
|---|---:|---|
| [Proofs, scripts, tests and pins](manifests/primary.sha256) | 161 | `c5e9fe273bc64fcdac019e08a00a56301caa7af0c2cccbbfecb24bf496b362b9` |
| [Supplementary verification](manifests/supplementary.sha256) | 10 | `5b440f69e2a08b3c0a9196aa09833f253973466301359e6c5cd4d81230d40130` |

For the Git commit and the archive checksum use the [v1.0.0 release](https://github.com/muhasaresa/perfect-cuboid-height-bound-lean/releases/tag/v1.0.0). The [distribution procedure](DISTRIBUTION.md) compares the published files with the Git blobs and recreates the ZIP. Paths below start at the project root. The [source record](SOURCES.md) identifies the earlier conditional result on [Zenodo](https://doi.org/10.5281/zenodo.25050637) and [Hexagon](https://hexagonmath.org/2612.01758v1). The V1 numbers used in the proof notes differ from the [Version 2 index](CORRESPONDENCE.md).

## 2. Complete mathematical specification

Write $P(a,b,d,p,q,r,c)$ for the condition that all seven natural numbers are positive and

$$
p^2=b^2+d^2,\quad q^2=a^2+d^2,\quad r^2=a^2+b^2,\quad
c^2=a^2+b^2+d^2 .
$$

The edges are $a,b,d$, with opposite face diagonals $p,q,r$ respectively. Define

$$
\begin{aligned}
T_0(n)&=n,\quad T_{j+1}(n)=2^{T_j(n)},\\
L&=T_5(10^{21}),\qquad U=T_6(10^{21}+1),\\
\mathcal{B}_s(H)&=(15s)^{2\cdot10^9}(1+H)+(15s)^{4\cdot10^{16}},\\
D&=16L,\quad R=\binom{L+10}6,\quad
L_1=R(R+2L+D^2+20),\\
W&=L_1+(L_1+3)R(R+2)+4,\\
J&=\max\lbrace 32L^2, 6W, 6\mathcal{B}_R(W), 12R(W+6R+10)\rbrace.
\end{aligned}
$$

**Height.** For every seven-tuple in $\mathbb{N}^7$, $P$ and $\gcd(\gcd(a,b),d)=1$ imply

$$
\log c\le J,\qquad c\le 3^J\le 3^{L^{10^{18}}}\lt U.
$$

The logarithm is real and natural. Every power in the second chain is a natural power. The $+1$ is inside the top argument. The last inequality is strict. The paper denotes the body diagonal by $c$ and uses $G$ as the loop variable for its possible values. There is no premise on the order, prime divisors, location on the surface, smoothness or height of a point.

**Search.** For each natural $u$, `ByBody.enumerate u` lists a candidate exactly once if $P$ holds, $\gcd(a,b,d)=1$, $a\le b\le d$ and $c\le u$, and zero times otherwise. `ByBody.first? u` is its optional head. `ByBody.decideAt u` returns true precisely when this option has a value. For each $u\in\lbrace 3^J,U\rbrace$ the resulting statement is

$$
\mathrm{decideAt}(u)=\mathrm{true}
\quad\Longleftrightarrow\quad
\exists a,b,d,p,q,r,c\in\mathbb{N},\quad P(a,b,d,p,q,r,c).
$$

There is **no** gcd or ordering test on the right. Every positive integral solution is a positive integral multiple of a primitive one. Its class under permutation and positive real scaling has just one representative on the list at $U$. The three loops use an inclusive cutoff, hence the proof uses only $c\le U$ here. A second algorithm loops over triples of edges. Its Boolean agrees at every cutoff.

**Finiteness and scaling.** Every length of a primitive solution is strictly less than $U$. The sets of labelled primitive solutions and of real similarity classes represented by integral solutions are finite. Clearing denominators turns any positive rational solution into an integral solution. Taking absolute values of a rational solution with all entries nonzero also gives a positive one. For every such signed tuple the projective logarithmic height is bounded by $J$. If a positive integral solution exists, its multiples have arbitrarily large body diagonal. The theorem supplies no uniform bound on those multiples.

### Lean declarations

All unqualified names are in `CuboidHeight`. See `CuboidHeight/Basic.lean`, `CuboidHeight/Target.lean`, `Inputs/Main.lean` and `Inputs/Consequences.lean`. The following are statements of proved declarations, with proof bodies omitted from this display.

```lean
theorem theoremOne : TheoremOne

theorem body_diagonal_lt (a b d p q r c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hc : 0 < c)
    (hP : p ^ 2 = b ^ 2 + d ^ 2) (hQ : q ^ 2 = a ^ 2 + d ^ 2)
    (hR : r ^ 2 = a ^ 2 + b ^ 2) (hC : c ^ 2 = a ^ 2 + b ^ 2 + d ^ 2)
    (hg : Nat.gcd (Nat.gcd a b) d = 1) : c < T 6 (10 ^ 21 + 1)

namespace ByBody
theorem enumeration {a b d p q r c : ℕ} (h : IsCuboid a b d p q r c)
    (hg : Primitive a b d) :
    ∃! x : Candidate, x ∈ enumerate U ∧ [a,b,d].Perm x.edges ∧ x.c = c
theorem decision :
    decideAt U = true ↔ ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c
theorem enumeration_J {a b d p q r c : ℕ} (h : IsCuboid a b d p q r c)
    (hg : Primitive a b d) :
    ∃! x : Candidate, x ∈ enumerate (3 ^ J) ∧ [a,b,d].Perm x.edges ∧ x.c = c
theorem decision_J :
    decideAt (3 ^ J) = true ↔ ∃ a b d p q r c : ℕ, IsCuboid a b d p q r c
end ByBody
```

`TheoremOne` unfolds to

```lean
∀ a b d p q r c : ℕ, IsCuboid a b d p q r c → Primitive a b d →
  Real.log (c : ℝ) ≤ (J : ℝ) ∧
  c ≤ 3 ^ J ∧ 3 ^ J ≤ 3 ^ (L ^ (10 ^ 18)) ∧ 3 ^ (L ^ (10 ^ 18)) < U
```

The enumeration statements only refer explicitly to edges and $c$. Positivity forces the face diagonals, and `ByBody.count_enumerate` checks all seven entries with multiplicity. `all_lengths_lt`, `finite_primitive`, `finite_similarity`, `ByBody.similarity_enumeration`, `projective_bound`, `ByBody.decision_rational` and `Candidate.Solution.unbounded` give the additional conclusions.

## 3. Proof and dependency boundary

| Input | Version or identifier | Role in the checked path |
|---|---|---|
| [Lean 4.36.0](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Lake | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` | Kernel and Linux release. Archive SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`. |
| [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | Common pin with eight additional packages in `lake-manifest.json`. |
| [Alpöge–Anonymous–Claude statements, readable edition by Andrew V. Sutherland](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14) | `91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14` | Three published statement files verified against the archive. Preparation removes the placeholders. |
| [Luke Sernau with Claude, abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) | `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` | Simplification of proofs of Alpöge and collaborators with Claude. Provides the logarithmic Jacobian inequality, effective Mordell theorem and genus comparison. |
| [Andrew V. Sutherland, bridges and final solutions](https://math.mit.edu/~drew/abc-lean/bridges/) | Each file pinned by SHA-256 in `scripts/prepare_inputs.py` | The bridge and final solution for `EffectiveMordell` are used. Its bridge SHA-256 is `72ec60de690cc645325e025fbab02e98617646bdcb0add109e2df4e2b9886c26` and the unedited solution SHA-256 is `ee042d09701eb42d924b9fab52394aa640a8fff63218820b2a5213bbbba18d57`. The proof terms are preserved when the imports are narrowed. |
| [Shuma Sato, Perfect cuboid curves in Lean, v1.0.0](https://github.com/aomussi/perfect-cuboid-lean/tree/c95c2665b483d808360fc2d68e234a322d40f4af) | `c95c2665b483d808360fc2d68e234a322d40f4af` | Required modules ported from Mathlib `6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9`. The strict build replaces inherited compiler-dependent proofs. |
| [Guanghao Li and contributors, Riemann–Roch](https://github.com/vaca22/riemann-roch-function-fields/tree/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6) | `dbca5beed1da77e2ecd1eec207d0451fa57e8aa6` | Uses the version bundled and adapted by Sato. The separate Stacks and Mordell ports in his wider release are unnecessary for this path. |

These projects are used for their specific results. The [OpenAI mathematics release](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/383.md) is relevant to the history of qualitative finiteness. It contributes no module to this dependency graph. The bound is obtained from the dependencies below.

**Surface.** `Jacobian.vectors` uses `Vojta.exists_logJacobiansLE_of_not_hasSmallRelation` with an interpolation theorem in `New.WittVanishing.Range`. Applied to all ordered ratios and $2d/r$, a determinant argument gives `Jacobian.surface`. This gives Version 1, Proposition 5, with the original constants. The final proof bypasses the separate implication from `Inputs.Presentation`, a type of geometric data for which no value is needed or asserted here. The external proof of the full Vojta statement was also checked on import. Neither that statement nor this alternate presentation is a premise of Theorem 1.

**Plane and exceptional cases.** `Inputs.verified_plane` uses `EffectiveMordell.statement`, with `Theorems.mordell_effective` and `Theorems.riemannRoch_genus`. The affine point may be singular. A leading-coefficient test deals with exceptional fibres. The generic point is chosen with a specialization to the given tuple and extended through the quadratic equations. A bounded linear combination generates the field, and an integral determinant gives an equation. An absolutely irreducible image uses the plane estimate. A rationally irreducible image which splits geometrically uses a nonzero resultant. `propositionNine` bounds all six ratios. The separate estimate `Inputs.verified_plane_max` from `MordellPlaneCurves.statement` is unused.

**Genus.** `lemmaTwo` is proved. It applies `CuboidCurves.Lauricella.Room.surfaceCharts` and `CuboidCurves.GaussBonnet.CuboidSections.AdmitsBallPullback.classified` on the complex function field with the appropriate pullback. The argument compares conventions for genus and proves invariance under the needed constant extension. It does not place a rational point on a normalization. The theorem `CuboidCurves.Paper.geometricOpen_eq_nondegenerate` is checked separately. The final term of `theoremOne` is `theoremOne_of_genus lemmaTwo`, so the genus input in the conditional implication has been supplied.

**Arithmetic.** The least common multiple of the six reduced denominators of the ratios to $c$ is $c$ by primitivity. Hence the sum of their logarithmic heights controls $\log c$. The budgets and the tower gap are proved symbolically, including strictness. The stopping test in the innermost loop excludes precisely a tail of impossible ordered candidates. On the retained interval the remainder is positive and natural subtraction is exact. Square roots are accepted only after squaring back. The witness search and enumeration agree via `ByBody.first_eq_head`.

Further details are in the [dependency ledger](DEPENDENCIES.md) and the notes on the [Jacobian estimate](JACOBIAN_ROUTE.md), [elimination](AFFINE_ROUTE.md), [classification](SATO_ROUTE.md) and [search](SEARCH.md). The verification found all 19 required paths in the main proof and excluded each of six named alternatives. This checks actual dependence through proof bodies.

## 4. Specification review

- The original seven-variable transcription and the Lean definitions have the same positivity, face assignments, body identity and nested gcd. Their equality is also tested through a nonzero edge product, a body equation via $r$ and a divisibility condition on all seven entries. A common divisor of the edges divides all four diagonals by their square identities. Thus using all seven entries in this second test is equivalent.
- `Tests/Standalone.lean` defines its tower by function iteration. `Tests/Raw.lean` uses primitive recursion. `Tests/Formula.lean` re-enters the exponents as decimal integers. `Tests/Paper.lean` compares the entire chain in both directions. The separate test `verification/Specification.lean` imports no cuboid, Sato or abc-lean modules. It reads object records as data, comparing seven definitions and eight theorem types with freshly elaborated expressions up to binder names, binder annotations and metadata. It includes the direction of the Boolean equivalences.
- Thirteen source perturbations and sixteen changes to the independently expected expressions were rejected. These controls exercise different checks and are not disjoint claims about 29 distinct mathematical errors. Positive controls, the independent signatures and the small tests on degenerate tuples, scaling, an Euler brick and both loop forms also passed.
- A separate [Python reader](readers/export.py) also compared the pinned LeanExport stream in section 5 with explicit expression trees. It checked the values of 34 definitions, the types of two inductives and their constructors, and 13 theorem types. This includes the inequality chain and numerical constants, agreement of the tower with iteration, the positions of all seven lengths, the decision equivalences at both cutoffs, primitive enumeration and real similarity. The comparison includes implicit arithmetic instances. All 51 checks passed and all 26 changes to expected expressions were rejected. This checks the transcription of selected expressions. The kernel and the additional checkers address their proofs.
- A theorem universally quantified over cuboids might have an empty domain. The review checks that the domain is exactly the one intended. Neither these tests nor the proof establish that any such tuple exists. The decision theorem is an equivalence for the actual predicates and bounded code, independent of how many examples exist.

## 5. What was checked

| Proof graph | Declarations | Distinct source modules |
|---|---:|---:|
| `CuboidHeight.theoremOne` | 154,111 | 4,780 |
| `CuboidHeight.ByBody.decision` | 154,268 | 4,784 |
| Union of 56 audited roots | 158,873 | 4,987 |

Each root counts itself. The traversal records the origin module of each declaration reachable through types and bodies, including generated declarations and needed companions. It counts a declaration only once in each graph. The three rows overlap. Neither individual graph here reaches any test. The union includes tests and alternate results. The category breakdown, with the external libraries separate, is in `METRICS.md`.

### Axioms and proof bodies

1. In the strict build, `#print axioms`, structured reports and a separate traversal of private proof bodies agree on the axiom lists for 56 theorems. The 55 targets including Theorem 1, the strict arithmetic corollary and the decisions at both cutoffs depend on precisely `propext`, `Classical.choice` and `Quot.sound`. The scaling theorem omits choice. The result is 167 theorem–axiom pairs. There is no mathematical conjecture, placeholder, `sorryAx`, native decision axiom, unsafe declaration or partial definition in the traversed graph. The audit rejects unexpected entries. Eight deliberately corrupted reports were rejected.
2. The comparison build with Sato's original decision proofs has additional dependencies. Six native axioms occur for the classifier and eleven for Theorem 1. The strict build checks replacement proofs on the common Mathlib pin, including scalar invariance, finite group sizes, involutions, cusp, orbit and chart calculations. Certificate generators supply proposed data and proof text. Lean checks the ensuing propositions. Seventy targeted certificate checks passed. The unmodified reference mode is excluded from the reported three-axiom result.
3. The empty-kernel replay in `scripts/recheck.lean` reads declarations with private bodies and with extensions disabled. It compares each permitted axiom to its version in Init and accounts for quotient primitives. It rebuilds the closure in a fresh Lean kernel environment at trust level zero. All 158,873 declarations passed. This reuses Lean's kernel and object reader and does not depend on precomputed axiom summaries.
4. A separate traversal of expression nodes compared 5,725,202 direct references with Lean's library traversal. The export contained all 158,873 names plus 1,758 additional recursors. Each of the 56 roots had a proof. The uncompressed LeanExport 3.1.0 stream has 2,068,746,859 bytes, SHA-256 `fe09f5f6cb03b62caacfca15a8e8a8c55c358008cab19c19e6c6d08e3d4e0d48`.
5. [Chris Bailey's Nanoda](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27), version 0.4.17 in Rust, accepted all 160,631 exported declarations with the same three permitted axioms. [Mario Carneiro's Lean4Lean](https://github.com/digama0/lean4lean), [bundled revision](https://github.com/Kha/lean4lean/tree/456abe5015fc8f54ea595561fc39523d7733c93f), accepted 155,941 additions. The difference is exactly 2,477 constructors, 2,210 recursors and three extra quotient primitives grouped with their parent declarations. Both checkers accepted a small valid export and rejected a deliberately mistyped proof. Nanoda also rejected the example with choice disallowed. See `EXTERNAL.md` for the binary digests, bundle versions and options.

**Limits.** The two additional checkers share Lean's export. As noted in [its documentation](https://github.com/Kha/lean4lean/blob/456abe5015fc8f54ea595561fc39523d7733c93f/README.md), Lean4Lean is derived from the reference kernel and can share implementation errors. The bundled Lean4Lean was used through its export reader, which omits an additional quotient initialization test. The empty-kernel pass separately checks the quotient package. There is no proof here of consistency of the foundations, correctness of the hardware or full verification of the toolchain, readers or operating system. Checking a function's specification in Lean does not certify a separately written program or a particular compiled machine execution. Human judgment is required to connect the formal statements to the intended question. All proof checking reported here was computer-assisted and does not attest to review by an independent mathematician.

### Source measurements

| Checked-in Lean group | Files | Physical lines | Nonblank |
|---|---:|---:|---:|
| Local mathematical library, including its root file | 46 | 4,024 | 3,356 |
| Integration and comparison proofs | 30 | 2,000 | 1,656 |
| Supporting certificate proofs | 16 | 1,176 | 955 |
| Independent specifications, tests and clients | 37 | 1,324 | 1,169 |
| Audit tools in `scripts` and `verification` | 6 | 531 | 467 |
| **Total** | **135** | **9,055** | **7,603** |

These are file counts by role for the two frozen input sets. The first three rows have 7,200 lines together. Headers, comments, imports and blank lines count in physical totals. Generated dependency modules, upstream sources, Python, Bash, logs and documentation are excluded. In particular these counts do not measure authorship of external results or the number of new theorems. [Source metrics](METRICS.md) gives the counting commands. The public edition also includes two separate Lean clients under `readers/` (92 lines, 81 nonblank). This gives 137 Lean files, 9,147 lines and 7,684 nonblank lines including those two readers.

## 6. Reproduction

Follow [the complete commands](REPRODUCE.md) on Linux x86-64 with the pinned Lean bundle. For one run allow about 35 GiB of disk, 16 GiB of memory and access to swap. The principal command after package preparation is `bash scripts/replay.sh --kernel`. The supplementary proof check is `bash verification/run.sh`. Only the strict build has the axiom properties reported here.

After checking the SHA-256 of `cuboid-height-lean.zip` against the release and the paper, use a fresh directory. These are the manuscript's commands. The optional client and specification tests follow the strict replay. The last command runs the supplementary checkers.

```bash
set -euo pipefail
python3 -m zipfile -e cuboid-height-lean.zip local-proof
cd local-proof/lean_height_bound
python3 -B tools/distribution.py --fresh
export LEAN_NUM_THREADS=2
python3 -B tools/fetch_pins.py
lake exe cache get
bash scripts/replay.sh --kernel
bash scripts/lean.sh Tests/Standalone.lean
lake env python3 verification/specification.py
bash verification/run.sh
```

See [Reproduction](REPRODUCE.md#inspect-the-export) to compare the export directly with the separate transcription of 51 declarations.

### Reference runs on the frozen inputs

Three builds ran in separate directories on Linux x86-64 on 30 December 2026. The first two used an existing cache of the nine pinned packages, including Mathlib. The third used an anonymous clone of the first public commit, `9c6cd614b606`, and a fresh Lean installation. Fetching the packages and restoring 9,117 files from the public cache took 2 min 45 s in that run. All three builds used the same 171 frozen inputs. The subsequent edits concerned the documentation, its checks, the citation and the distribution manifest.

Times start after package preparation. They include fetching the arithmetic and geometric inputs, compiling the required external and local modules afresh, and running the indicated checks. The two columns for peak memory give the maximum resident set sizes reported by GNU time, including mapped files. Some temporary Lake setup data were compressed after compilation to conserve space.

| Source | Strict build and kernel | Peak KiB | Export and both checkers | Peak KiB |
|---|---:|---:|---:|---:|
| Initial clean checkout | 1 h 32 min 51 s | 8,830,344 | 34 min 18 s | 8,934,816 |
| Extracted proof sources outside Git | 1 h 23 min 06 s | 9,621,708 | 35 min 27 s | 9,680,096 |
| Anonymous public clone | 1 h 27 min 33 s | 9,623,808 | 35 min 27 s | 9,670,668 |

The six audit logs and the independent specification output agreed byte for byte across the three builds. The [object comparison](BUILD_COMPARISON.md) matched 1,434 arithmetic, 626 classification and 86 local modules and all 93,468 constant records, including 17,543 in private parts. Only diagnostic paths and associated offsets differed in auxiliary data for 33 modules. The 33,531-row module inventory reproduced the expected digest. The supplementary runs agreed on the controls, traversal, inventory, name list, Nanoda output, compressed export and the Lean4Lean addition count.

### Reading the evidence

| Check | Record or procedure |
|---|---|
| Statements and actual proof paths | [Interface](Tests/Interfaces.lean), [19 paths and six separate results](evidence/routes.txt) |
| Axiom audit and per-root counts | [167 pairs](evidence/axioms.txt), [dependency table](evidence/dependencies.tsv) |
| Port and certificate proofs | [Changes](KERNEL.md), [70 declarations](evidence/certificates.txt) |
| Strict replay and expression checks | [Kernel](evidence/kernel.txt), [specification](evidence/specification.txt) |
| Exported proofs | [Inventory](evidence/inventory.txt), [independent tools](EXTERNAL.md) |

The reports are supporting evidence. Repeat the checks against the exact source before relying on them. The archive excludes dependency checkouts, generated objects and large export files. Reproduction requires access to the upstream sources described in [Third-party material](THIRD_PARTY.md).
