# A Formally Verified Explicit Height Bound and Decision Procedure for the Perfect Cuboid Problem

**Lawrence Sarsam** · Independent Researcher, United Kingdom · [ORCID 0009-0002-7019-8844](https://orcid.org/0009-0002-7019-8844)

[Proof](Inputs/Main.lean) · [Quick start](#quick-start) · [Verification report](FORMAL_VERIFICATION.md) · [Manuscript index](CORRESPONDENCE.md) · [Releases](https://github.com/muhasaresa/perfect-cuboid-height-bound-lean/releases) · [Cite](PUBLICATIONS.md)

Does a rectangular box exist whose three edges, three face diagonals and body diagonal all have positive integer lengths? **The existence question remains open.** This Lean 4 project proves an unconditional explicit height bound for primitive perfect cuboids. It also proves that a finite search lists exactly one representative of each similarity class and that a terminating Boolean procedure decides existence.

## Height bound

Let the edges be $a,b,d$, the opposite face diagonals $p,q,r$ and the body diagonal $c$. All seven lengths are positive integers satisfying

$$
p^2=b^2+d^2,\qquad q^2=a^2+d^2,\qquad r^2=a^2+b^2,\qquad c^2=a^2+b^2+d^2.
$$

Primitivity means $\gcd(a,b,d)=1$. Define

$$
T_0(n)=n,\qquad T_{j+1}(n)=2^{T_j(n)}.
$$

**Theorem.** Every primitive perfect cuboid satisfies

$$
\boxed{c\lt T_6(10^{21}+1)}.
$$

Let $L=T_5(10^{21})$. For the integer $J$ given in the [complete specification](FORMAL_VERIFICATION.md#2-complete-mathematical-specification), the proof gives the stronger chain

$$
\log c\le J,\qquad c\le 3^J\le 3^{L^{10^{18}}}\lt T_6(10^{21}+1).
$$

Every integral solution scales down to a primitive one. Ordering its edges then gives a unique representative up to permutation and positive real scaling. Thus the similarity classes are finite. Without primitivity, any one integral solution would have multiples of arbitrarily large height.

The verified [algorithm](SEARCH.md) can use either $3^J$ or $U=T_6(10^{21}+1)$ as an inclusive cutoff. Its result is true exactly when **any** positive integral solution exists. The program is total. Evaluating the exhaustive search at either cutoff is computationally infeasible. **Neither cutoff was evaluated.** The verification supplies neither an example nor a proof of nonexistence.

This is software **v1.0.0** for **Version 2 of the mathematical manuscript**. It proves the unconditional counterpart of the author's [original conditional result](https://hexagonmath.org/2612.01758v1) ([Zenodo](https://doi.org/10.5281/zenodo.25050637)). The [paper and software record](PUBLICATIONS.md) distinguishes the versions. The numerical bound is unchanged.

## Where to read the proof

All local names below are in `CuboidHeight`. The main proof applies a [logarithmic Jacobian inequality](JACOBIAN_ROUTE.md) to obtain an auxiliary equation, then uses [elimination](AFFINE_ROUTE.md), a proved effective Mordell estimate and [Sato's classification](SATO_ROUTE.md) to bound the ratios. Primitivity recovers the height of the body diagonal.

| Lean declaration | Meaning |
|---|---|
| [`IsCuboid`, `Primitive`, `T`, `J`, `U`](CuboidHeight/Basic.lean) | Positivity, four equations, gcd, tower and cutoffs |
| [`TheoremOne`](CuboidHeight/Target.lean), [`theoremOne`](Inputs/Main.lean) | Exact statement and proof of the entire chain |
| [`body_diagonal_lt`](Inputs/Main.lean) | Direct seven-variable inequality |
| [`lemmaTwo`](Inputs/Sato.lean), [`propositionNine`](Inputs/Main.lean) | Geometric classification input and the six ratio bounds |
| [`finite_primitive`, `finite_similarity`, `all_lengths_lt`](Inputs/Consequences.lean) | Finiteness and the bound on all seven lengths |
| [`ByBody.enumeration`, `ByBody.enumeration_J`](Inputs/Main.lean) | Unique primitive representative up to edge order |
| [`ByBody.similarity_enumeration`](Inputs/Consequences.lean) | Exactly one representative in each real similarity class |
| [`ByBody.decision`, `ByBody.decision_J`](Inputs/Main.lean) | Soundness and completeness at both cutoffs |
| [`Independent.strict`](Tests/Standalone.lean) | Separate client with a tower defined by iteration |

<details>
<summary>Exact principal declarations in Lean</summary>

The following signatures omit the proof terms. See [Inputs/Main.lean](Inputs/Main.lean) for the proofs.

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

</details>

## Quick start

Use a fresh directory on Linux x86-64. Install the [official Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0), with its `bin` directory first on the search path, plus Bash, Git, Python 3.9 or later, GNU coreutils, findutils, diff, grep, sed, awk, tar, curl and zstd. Downloads use public HTTPS. See [Reproduction](REPRODUCE.md) for archive verification, expected output, resource use and troubleshooting.

```bash
set -euo pipefail
git -c core.autocrlf=false clone --branch v1.0.0 --depth 1 https://github.com/muhasaresa/perfect-cuboid-height-bound-lean.git
cd perfect-cuboid-height-bound-lean
git rev-parse HEAD
python3 -B tools/distribution.py --fresh --git
export LEAN_NUM_THREADS=2
lean --version
python3 -B tools/fetch_pins.py
lake exe cache get
bash scripts/replay.sh --kernel
bash scripts/lean.sh Tests/Standalone.lean
```

Alternatively download [`cuboid-height-lean.zip`](https://github.com/muhasaresa/perfect-cuboid-height-bound-lean/releases/download/v1.0.0/cuboid-height-lean.zip) and follow the [ZIP instructions](REPRODUCE.md#source-zip). Both routes provide the same project. Compare the printed Git commit or ZIP digest with the [release record](https://github.com/muhasaresa/perfect-cuboid-height-bound-lean/releases/tag/v1.0.0).

A plain `lake build` builds only the local mathematical library. The full command above also prepares and builds the external proofs, runs the clients, checks the certificates and dependencies and reconstructs the proof closure in an empty Lean kernel. The tests deliberately look up three missing solution names in the statements-only environment before importing the proofs. Expect `Kernel replay passed for 56 theorems` at the end of the strict replay.

Allow about **35 GiB of free storage** and **16 GiB of memory with swap available**. With the nine pinned packages present, three clean Linux builds of these inputs took about 83–93 minutes each with two Lean threads. The optional export and two additional checkers took about 34–35 minutes combined in those runs. These measurements exclude the Lean download and initial package preparation. Times vary by host.

### Check a client and the statements

After the strict build, import the composed proof with `import Inputs.Main`. Use `Inputs.Consequences` for the finiteness results. This example requests the transitive axioms for the principal proofs.

```bash
bash scripts/lean.sh --stdin <<'LEAN'
import Inputs.Consequences
#print axioms CuboidHeight.theoremOne
#print axioms CuboidHeight.body_diagonal_lt
#print axioms CuboidHeight.ByBody.decision
#print axioms CuboidHeight.ByBody.decision_J
#print axioms CuboidHeight.finite_similarity
LEAN
lake env python3 verification/specification.py
python3 readers/correspondence.py
bash scripts/lean.sh readers/Jacobian.lean
```

The [specification check](RECHECK.md#independent-reading-of-the-arithmetic-statements) compares 15 expressions with a separate transcription and tests 16 deliberate changes. The [manuscript index](CORRESPONDENCE.md) maps 180 declarations to 74 source modules.

### Supplementary proof checking

```bash
bash verification/run.sh
```

This exports the proof terms and runs Nanoda and Lean4Lean in sequence. See [External checks](EXTERNAL.md) for controls and versions and [Reproduction](REPRODUCE.md#inspect-the-export) for an independent Python reading of 51 expressions. For separate compilations, [compare the objects](BUILD_COMPARISON.md), including the private proof bodies.

## What the checks establish

The strict height and decision proofs use exactly `propext`, `Classical.choice` and `Quot.sound`. All 56 audited roots use at most those axioms. The [axiom audit](evidence/axioms.txt) and [proof-body traversal](evidence/dependencies.tsv) exclude `sorryAx`, additional mathematical hypotheses and axioms from native computations. The traversal also rejects unsafe or partial definitions. The [empty-kernel replay](evidence/kernel.txt) accepted 158,873 declarations. The two [additional checkers](EXTERNAL.md) accepted the same exported proofs, with different counting conventions.

The default build replaces inherited native decisions with [checked proofs and certificates](KERNEL.md). The optional comparison build `--reference` retains extra native dependencies. Its results are outside the three-axiom claim.

Lean's kernel, object reader, the pinned tools and the underlying system remain part of the practical trust boundary. Both extra checkers use the same export. Lean4Lean derives from the reference kernel. Formal checking still requires a reader to judge whether the definitions express the intended mathematics. See the [formal verification report](FORMAL_VERIFICATION.md) for counts, limitations and proof paths. The [GitHub workflow](.github/workflows/integrity.yml) checks distribution integrity and recorded evidence only. The proof build is local.

## Repository guide

| Location | Contents |
|---|---|
| [CuboidHeight](CuboidHeight) | Definitions, local estimates, normalization, similarities and algorithms |
| [Inputs](Inputs) | External theorem applications, comparison proofs and final results |
| [HeightKernel](HeightKernel) | Certificate proofs for the strict port |
| [Tests](Tests) | Clients, alternative specifications, interfaces and audits |
| [scripts](scripts) | Preparation, proof builds and kernel checks |
| [verification](verification), [readers](readers) | Further checkers, object comparisons and independent clients |
| [manifests](manifests), [tools](tools) | Pinned file lists, reproducible packaging and integrity checks |
| [evidence](evidence), [metrics](METRICS.md) | Selected audit output and reproducible counts |

## Attribution, licensing and citation

The arithmetic proofs draw on work of Alpöge and collaborators with Claude, Luke Sernau with Claude, and Andrew V. Sutherland's bridges. The geometric proof uses Shuma Sato's work and his port of Guanghao Li and contributors' Riemann–Roch library. See [Dependencies](DEPENDENCIES.md) for exact revisions, the roles of the results, and the distinction from earlier qualitative finiteness work. The tools fetch pinned sources, including the separately hosted bridge files, at build time.

Lawrence Sarsam chose the problem, directed the research and specified the target and verification requirements. OpenAI models, including Astra 6.2, performed much of the original detailed work. For this revision an OpenAI Codex assistant developed the revised arguments, wrote the Lean proofs and scripts, adapted dependencies, ran the checks and prepared the documentation. The author is responsible for the claims and attribution. These checks and AI-assisted review do not constitute independent human peer review.

Original software is available under [Apache 2.0](LICENSE) to the extent of the author's rights. Original academic documentation is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Upstream terms remain in force. See [NOTICE](NOTICE) and [Third-party material](THIRD_PARTY.md). To cite the software use [CITATION.cff](CITATION.cff) or the [bibliographic entry](PUBLICATIONS.md).
