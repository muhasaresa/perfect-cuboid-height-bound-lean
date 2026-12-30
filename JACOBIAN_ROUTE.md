# Proposition 5 from the log-Jacobian inequality

References to Sarsam's results use the numbering of [Version 1, the conditional paper](https://hexagonmath.org/2612.01758v1). See the [Version 2 index](CORRESPONDENCE.md) for the revised argument.

[Jacobian.surface](Inputs/Direct.lean) proves the alternative in (12)–(13) with the original constants. For every positive primitive integral cuboid either $\log c\le 32L^2$ or there is a nonzero integral polynomial $H$ of total degree at most $L$ and coefficient 1-norm at most $2^L$ with $H(a/r,2d/r)=0$. [The independent test](Tests/Average.lean) spells out these quantifiers and the norm.

## The change to the argument

Version 1 applies the first bounded-degree inequality of V on a resolution. The proof in Version 2 uses an earlier inequality **inside the verified proof of V**. It works on the rational tuple itself. This removes the need to present the resolution, its canonical divisor, or its charts to the final V interface. It also makes the reason for using all pairwise ratios explicit.

[Inputs/Surface](Inputs/Surface.lean) separately checks the original implication from a geometric `Presentation`. It includes the exceptional-set and modulus calculations. There is no constructed value of that structure. The [dependency trace](evidence/routes.txt) checks that neither the structure nor this conditional argument is used by Theorem 1.

## Choosing the parameters

Normalize the seven lengths by r and call the resulting coordinates $t_i$. Let $x=a/r$ and $y=2d/r$. The 50 entries in the application to V are the 49 ratios $t_i/t_j$ together with y. They include x. The quadrics give

$$
t_i^2=\alpha_i x^2+\beta_i(y/2)^2+\delta_i.
$$

| $i$ | $\alpha_i$ | $\beta_i$ | $\delta_i$ |
|---|---:|---:|---:|
| a | 1 | 0 | 0 |
| b | −1 | 0 | 1 |
| d | 0 | 1 | 0 |
| p | −1 | 1 | 1 |
| q | 1 | 1 | 0 |
| r | 0 | 0 | 1 |
| c | 0 | 1 | 1 |

All seven coordinates are nonzero. The ratio relations of Lemma 4 have nonzero leading coefficient at this point. [Roots](Inputs/Roots.lean) checks the small-root hypotheses and identifies the absence of H with the required absence of a small relation. [Normalized](CuboidHeight/Normalized.lean) bounds both parameter heights by $h+\log 2$, where $h=\log c$ by primitivity.

[Direct](Inputs/Direct.lean) applies `Vojta.exists_logJacobiansLE_of_not_hasSmallRelation` with parameters $3,64,L$, base and point fields $\mathbb Q$ and the interpolation theorem from New.WittVanishing.Range. The root-discriminant terms cancel and the degree-discriminant error is one. [JacobianBudget](Inputs/JacobianBudget.lean) proves the constant comparison using $64+3+(100\cdot4)^4\le10^{21}$. This supplies two tangent vectors dual to x and y, and a log-Jacobian estimate with average at most $(h+\log 2+L)/64$.

## A determinant at each place

[Motion](Inputs/Motion.lean) differentiates the square and division relations, of degree two and coefficient sums at most 13 and 2 respectively. [Speeds](CuboidHeight/Speeds.lean) computes the logarithmic determinant for the two ratios with common denominator $t_k$.

$$
\det\bigl(v_b(f_j)/f_j\bigr)=
\det(\text{rows }i,j,k)\cdot\frac{x(y/2)/2}{(t_i t_j t_k)^2},
\qquad (f_1,f_2)=(t_i/t_k,t_j/t_k).
$$

Here is a way to verify the count in [four_choices](CuboidHeight/Weights.lean) by hand. Change the three arguments of the linear forms from $(x^2,(y/2)^2,1)$ to $(a^2,b^2,d^2)/r^2$. The row $(u,v,w)$ becomes $(u+w,w,v)$, a change of determinant $-1$. The seven new rows are all the nonzero binary vectors of length three. For any two distinct rows exactly four rows lie outside their span modulo two. Each such completion has odd determinant. A binary three-by-three matrix has absolute determinant at most two. Indeed, if all three products of one sign in the determinant expansion are nonzero, all nine entries must be one and the determinant vanishes. Thus the four odd determinants are all units.

At a place write $l_i=\log|t_i|$. Take the two smallest weights at distinct indices i,j. Of the four possible k for which the row determinant is $\pm1$, choose one with least weight. A maximum m can be chosen off i, leaving five indices after removing i and m. Each of those has weight at least $l_j$ and at least three have weight at least $l_k$. This proves [the selection inequality](CuboidHeight/Weights.lean), including ties.

$$
\max l+(l_k-l_i)+2(l_i+l_j+l_k)\le\sum_i l_i.
$$

Both absolute logarithms of the ratios are at most $l_k-l_i$. Applying the log-Jacobian estimate at this value and substituting the determinant gives [the local inequality](CuboidHeight/Local.lean)

$$
\max l+\log|x(y/2)/2|\le\gamma+\sum_i l_i.
$$

[Averaging](Inputs/Average.lean) cancels the seven scalar terms and the common prefactor by the product formula. Thus $h\le(h+\log 2+L)/64$, which implies the claimed $32L^2$ bound for $L\ge1$. In the other case [proper_cut](CuboidHeight/Proper.lean) proves that H cuts out a proper subset of the strict locus. [The affine argument](AFFINE_ROUTE.md) treats every point on such a cut.
