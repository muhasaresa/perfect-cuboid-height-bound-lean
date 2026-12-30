# Listing and deciding in §7

References to Sarsam's results use the numbering of [Version 1, the conditional paper](https://hexagonmath.org/2612.01758v1). See the [Version 2 index](CORRESPONDENCE.md) for the revised argument.

All loops below take an ordinary natural **inclusive** upper bound on the body diagonal. They are total Lean functions. Use small inputs for execution. Neither cutoff in the public theorems is practical to evaluate.

## The body-diagonal algorithm

[BodyLoop](CuboidHeight/BodyLoop.lean) implements Sarsam's pseudocode in namespace `CuboidHeight.ByBody`. For cutoff u, the index G runs from 1 to u, a from 1 through G−1 and b from a through G−1. Each call to `loop` decreases the number of remaining iterations. Each step is passed the rest of the traversal as a function of `Unit`.

* The inner loop stops when b² exceeds z = G² − a² − b². If a later index passes, every earlier one passes by `before_break`. In the retained range z ≥ b² > 0, so `restore` proves G² = a² + b² + z despite truncated natural subtraction.
* The integer square root d is required to satisfy d² = z. The gcd and all three reconstructed face squares are tested exactly. `probe_sound` proves positivity, the equations, ordering and primitivity. `z_exact`, `keep_of_valid` and `probe_complete` recover every ordered solution. The face opposite a is p.
* `enumerate` emits a list. `first?` returns the first witness without invoking the remaining traversal. `decideAt` tests whether it returned a witness. [BodyDecision](CuboidHeight/BodyDecision.lean) proves `first_eq_head` by commuting the head operation through all three loops.

[BodyCount](CuboidHeight/BodyCount.lean) counts occurrences of an arbitrary proposed output x. The tuple fixes its three indices x.c, x.a and x.b. At each level the one possible index either contributes once or lies outside the retained interval. The resulting `count_enumerate` gives one occurrence exactly when x is a positive primitive cuboid with ordered edges and x.c ≤ u, and zero otherwise. No deduplication is needed.

## Independent enumeration and normalization

[Search](CuboidHeight/Search.lean) directly enumerates all triples of edges below u, reconstructs the four diagonals, filters on the defining equations and deduplicates. Every edge is strictly smaller than its body diagonal. Adjacent swaps preserve the equations and gcd, permuting the opposite face diagonals with their edges. Uniqueness uses equality of sorted permuted lists and the forced nonnegative square roots.

For every u, `ByBody.enumerate_perm` proves the two lists are permutations and `ByBody.decideAt_eq` equates the Booleans. [Primitive](CuboidHeight/Primitive.lean) proves that the common edge gcd divides every diagonal. Dividing all seven lengths gives a positive primitive solution, so the final Boolean specification quantifies over **all** positive solutions.

[Inputs/Main](Inputs/Main.lean) specializes both searches at U = T(6,10²¹ + 1) using c < U. It also proves `ByBody.enumeration_J` and `ByBody.decision_J` at 3^J using c ≤ 3^J. [Tests/Release](Tests/Release.lean) checks the decision claims at the independent reference tower in raw arithmetic.

## Small executions

From the built project run

```bash
lake env lean Tests/Search.lean
lake env lean Tests/Body.lean
```

The tests include truncated subtraction, equality at the break threshold, nonsquare and nonprimitive remainders, a zero-edge case that reaches the successful arithmetic branch but can never be listed, and agreement of the two procedures on small inputs. The executable examples are separate from the universal proofs.

## Similarity and rational points

[Similarity](CuboidHeight/Similarity.lean) uses a positive **real** multiplier and a permutation of the three edges. The face diagonals and body diagonal of a positive solution are determined by its edges. If a multiplier takes one integral edge triple to another, matching the first edge with its image already writes the multiplier as a ratio of positive integers. Clearing that ratio gives permuted lists of integer multiples. If both original triples have gcd one, each multiplier divides the other. The two original lists of edges are therefore permutations.

Every solution is a positive integer multiple of a primitive one, with the same multiplier on all seven coordinates. `ByBody.similarity_enumeration` says that even an unordered, nonprimitive solution is similar to exactly one output of the paper's list. `finite_similarity` proves finiteness of the set of equivalence classes represented by solutions. `finite_primitive` separately proves that the labelled primitive solutions form a subset of the image of three finite intervals. `Candidate.Solution.unbounded` shows why a bound on arbitrary integral solutions would be a different assertion. If any one exists, its integral multiples have unbounded body diagonal.

[Rational](CuboidHeight/Rational.lean) clears denominators of a strict rational tuple after taking absolute values. It proves uniqueness of the positive primitive representative in the given order. Pointwise squaring removes the signs and doubles the logarithmic height. The product formula gives invariance under the common scaling, so the input height is exactly the logarithm of the representative's body diagonal.

[Arithmetic](Tests/Arithmetic.lean) checks the occurrence count independently with a nonzero product of edges, reversed equations including the body equation through r, and the common divisors of **all seven** lengths. [Signed](Tests/Signed.lean) states the decision theorem over arbitrary signed nonzero rationals and the real similarity assertion over integer solutions. It also checks a degenerate rational box and all three faces of an Euler brick whose body square lies strictly between consecutive squares.
