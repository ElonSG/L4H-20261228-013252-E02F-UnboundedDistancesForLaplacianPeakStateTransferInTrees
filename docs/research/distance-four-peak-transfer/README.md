# A 1200-vertex lower bound at distance four

If two vertices of a finite simple unweighted tree are at distance exactly four
and admit Laplacian peak state transfer, then the tree has at least 1200
vertices. This leaves the unbounded-distance question open.

## Source and premise

The frozen Lean proposition is at commit
`d7e5c4bd77d6606fabcc75bee12081816f73cef3`. Its SHA-256 agrees with the site
record and its bytes agree with the site's Lean statement. The record lists
no proof or disproof. Pull request #1 admitted the proposition. Issue #2
and its two replies contain partial moment, arithmetic and family
obstructions, including the linear-numerator and quadratic-numerator
arguments credited below.
[Target](https://github.com/lean4human/L4H-20261228-013252-E02F-UnboundedDistancesForLaplacianPeakStateTransferInTrees/blob/d7e5c4bd77d6606fabcc75bee12081816f73cef3/lean/targets/proposition/Target.lean)
· [Issue #2](https://github.com/lean4human/L4H-20261228-013252-E02F-UnboundedDistancesForLaplacianPeakStateTransferInTrees/issues/2)

Osborne and Houck, arXiv 2611.21567v1, ask the same distance question in
Section 5, page 22. Proposition 3.12 gives a tree and vertices at distance
three. Theorem 3.7 concerns trees of diameter at most four. Proposition 4.4
and Remark 4.5 bound the number of vertices in terms of distance.
Coutinho, Guo and Schmeits give the exact Laplacian peak criterion in
Corollary 5.5 of arXiv 2505.11986v4. Their Open Problem 7.1 asks about
infinitely many non-star trees and does not require unbounded transfer distance.
Shimizu's v0.2.1, dated October 20, predates arXiv 2611.21567v1, posted
November 16. Its Corollary 1.2 and Theorem 1.3 give odd-order and two-adic
restrictions. The arXiv searches on the phrases in `arxiv-search*.xml`
also found arXiv 2610.07673v1, dated October 6. Its join, Cartesian product
and complement results do not supply the fixed tree construction under review.
[Osborne–Houck](https://arxiv.org/pdf/2611.21567v1#page=22)
· [Coutinho–Guo–Schmeits](https://arxiv.org/pdf/2505.11986v4#page=11)
· [Shimizu](https://zenodo.org/records/23221816/files/arithmetic_peak_v0.2.1.pdf)
· [Graph operations](https://arxiv.org/pdf/2610.07673v1)

For vertices at distance d, take their unique path P and write q(w) for
the full tree degree of a vertex w. Write the reduced resolvent with the
`(zI-L)⁻¹` convention as

    (-1)^d A(z) / (z ∏(z-θ_j)).

Here θ₁<...<θᵣ are the positive mutual support values and α₁,...,αᵣ₋d
are the roots of A with multiplicity. Shimizu's equation (1), page 5,
gives n=∏θ_j, degree A=r−d, positive α_i and |A(0)|=1. His Lemma 4.2
shows that the number of even θ_j is odd when n is even. The sign of the
residue at θ_j must be (−1)^(θ_j/g) at a Laplacian peak, with g the gcd.
For these uses see [Shimizu, Sections 2 and 4](https://zenodo.org/records/23221816/files/arithmetic_peak_v0.2.1.pdf#page=3).

## The extra path identities

Let S_k=Σ_(w in P) q(w)^k. Put B=S₁−d. A contribution to the
z^(-d-1) term is the unique path with d ordinary steps. Reaching
the same endpoints requires an ordinary walk with the same parity as d.
The next coefficient has one diagonal step and equals (−1)^d S₁.
At the next coefficient, two diagonal steps distributed along the
unique path give (−1)^d (S₁²+S₂)/2. The other walks have d+2 ordinary
steps, so they add one two-step detour and no diagonal steps.

The detour either traverses one path edge back and forth, counted once
for that edge, or crosses an edge leaving P and returns. The path
contributes d choices. The number of edges leaving P is S₁−2d.
Thus the coefficient at z^(-d-3), after removing (−1)^d, is
(S₁²+S₂)/2+B. In the normalized reduced rational function, the first
two coefficients similarly give the first two elementary symmetric
polynomials of the θ and α. Comparing the coefficients gives

    Σθ_j − Σα_i = S₁,
    Σθ_j² − Σα_i² = S₂ + 2(S₁−d).

At z^(-d-4), there are either three diagonal steps along the unique
path or a detour and one diagonal step. For a detour on an edge xy,
the sum of degrees of possible diagonal locations is S₁+q(x)+q(y).
The sum of the endpoint contributions over all edges meeting P is
S₂+Σ_(x outside P adjacent to P) q(x). An outside vertex adjacent to
P has exactly one neighbor in P, as the graph is a tree. The normalized
coefficient is therefore

    (S₁³+3 S₁ S₂+2 S₃)/6 + B S₁ + S₂ + Σ_(x outside P adjacent to P) q(x).

Comparison with the reduced rational function gives

    Σθ_j³ − Σα_i³ = S₃ + 3 S₂ + 3 Σ_(x outside P adjacent to P) q(x).

The Lean declarations `relative_square_sum` and `relative_cube_sum`
check the polynomial comparisons starting with these coefficient
identities. The graph walk counts and the specialization of the cited
resolvent theory are the written inputs.

## Excluding small order at distance four

If d=4, odd order is ruled out by Shimizu's Corollary 1.2, so the
number of even θ_j is odd. The support has at least four positive
values. If r=4, A=1 and the residue signs are −,+,−,+. For even g
all four θ_j are even and for odd g exactly two are even. Both
contradict Lemma 4.2. This is the minimal-support argument from the
opening of issue #2.

If r=6 and θ₁=1, the monic A has degree two and positive roots whose
product is 1. Coprimality precludes a root at 1. The roots are hence
strictly on opposite sides of 1, so A(1)<0. The derivative of the
reduced denominator at 1 is negative, giving a positive residue,
but g=1 and the peak criterion requires a negative residue. This
rechecks the second reply's quadratic-numerator argument.
Consequently when r=6 the positive pole product is at least 2·3·4·5·6·7=5040.
For r≥7 distinctness already gives at least 7!=5040.
[Second reply](https://github.com/lean4human/L4H-20261228-013252-E02F-UnboundedDistancesForLaplacianPeakStateTransferInTrees/issues/2#issuecomment-8150047200)

If r=5, A=z−1 by positivity and its constant term. The pole 1
is absent by coprimality. The residue signs are +,−,+,−,+.
For even g, the product is at least 2⁵·5!=3840. For odd g the
θ_j must be even, odd, even, odd, even. Below 1200 the only such
strictly increasing lists are (2,3,4,5,6) and (2,3,4,5,8).
Their first two relative power sums force

| Pole product | Required S₁ | Required S₂ | S₁² | 5 S₂ |
| ---: | ---: | ---: | ---: | ---: |
| 720 | 19 | 59 | 361 | 295 |
| 960 | 21 | 83 | 441 | 415 |

Both violate S₁²≤5S₂ for the five path vertices. The Lean declaration
`order_ge_1200_of_five_poles` verifies this deduction from the sign
parities and the two power-sum identities. The first surviving
pole list under these checks has product 1200 and is (2,3,4,5,10).
Degrees (2,5,5,5,6) meet its first two equations, and the third
requires the external neighbor-degree sum to equal 93. This is a
surviving degree constraint, with realization by a tree unknown here.

## Independent calculations

Run `sh verify-path-walks.sh` for two direct integer matrix
multiplications. The Osborne–Houck example has path degrees
(17,27,21,1) and Laplacian entries (0,0,0,−1,−66,−2971,−113976)
through order six. Its off-path neighbor-degree total is 976.
The second control has 11 vertices, path degrees (2,4,3,2,2),
external neighbor-degree total 6, and moments
(0,0,0,0,1,13,112,805). These match the displayed walk formulas.

Run `sh balanced-depth-three.sh 9300` for the search of the
Osborne–Houck depth-three family T(l,N,b). It checks all 360311
positive triples with 1+l(1+N+bN)≤9300. The P3.12 root-to-leaf
resolvent has constant numerator and the three positive poles are
the roots of the cubic checked in the script. The script finds every
possible least integral root by testing x³<n and 3x<Σθ_j, then solves
the remaining quadratic with an exact square check. There are 36
triples with integral support, only one with the peak sign pattern.
That is the published (17,26,20) triple at order 9300, with support
(15,20,31) and gcd one. This search is restricted to root-to-leaf
pairs in that balanced depth-three family.

Run `sh moments-distance-four.sh` to list 55 pole tuples in the
linear-numerator odd-gcd parity pattern with product below 5040.
This supplementary scan classifies degree sums only and does not
construct a graph. The initial exploratory calculation accidentally
subtracted a square instead of the fifth cube in its third-moment
comparison. The final script uses all five cubes, and its surviving
1200 case agrees with the direct computation above.

`PeakPathMoments.lean` strictly compiles and kernel-replays using Lean
4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Its reported axioms are `propext`, `Classical.choice` and
`Quot.sound`. See the compile and replay logs and the SHA-256 list.

The Codex literature agent and coordinating Codex agent used GPT-6. The bounds use the results of Shimizu and of the public contributors credited above. Original additions are available under CC BY 4.0.
