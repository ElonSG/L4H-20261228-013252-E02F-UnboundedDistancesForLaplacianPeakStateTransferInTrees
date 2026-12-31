# A Wiener-index congruence for Laplacian peak state transfer in trees

Every tree with a Laplacian peak transfer pair at distance at least four has a Wiener index divisible by four and two even bipartition classes. At order 1200 and distance four the Wiener index must be 4 modulo 8. The example below meets the order, candidate poles and the first three relative moment conditions and has Wiener index 0 modulo 8.

Let \(T\) be a tree with \(n\) vertices, and let \(\theta_1<\cdots<\theta_r\) be the positive mutual support values of a peak transfer pair. They are integers, and Shimizu's Lemma 2.3 and equation (1) give

\[
\frac{\det(xI-L)}{x}=K(x)\prod_{j=1}^r(x-\theta_j),\qquad
K\in\mathbb Z[x],\quad K(0)=\pm1,\qquad \prod_{j=1}^r\theta_j=n.
\]

For a tree the absolute value of the coefficient of \(x\) on the left is the Wiener index \(W(T)\), the sum of distances over unordered vertex pairs. This is the standard coefficient identity stated by Aleksandar Ilić and Andreja Ilić, page 5. Taking the coefficient on the right yields

\[
W(T)=\left| K(0)\sum_j\frac n{\theta_j}-nK'(0)\right|.
\]

Hence \(n/\operatorname{lcm}(\theta_1,\ldots,\theta_r)\) divides \(W(T)\). In particular \(g^{r-1}\) divides \(W(T)\) for \(g=\gcd_j\theta_j\), and if there are \(e\ge1\) even poles, then \(2^{e-1}\) divides it. When \(e=1\), only the summand omitting the even pole is odd, so \(W(T)\) is odd. More generally, let \(M=\max_j v_2(\theta_j)>0\). After dividing the signed coefficient by \(2^{v_2(n)-M}\), the residue modulo 2 is the number of poles attaining \(M\), reduced modulo 2. The \(nK'(0)\) term vanishes in this reduction.

For distance \(d\ge4\), Shimizu's Corollary 1.2 and Lemma 4.2 give that \(n\) is even and \(e\) is odd. The sign-change argument from Section 5 gives \(d\le2e+1\) for odd \(g\), and \(d\le e\) for even \(g\). Thus \(e\ge3\) and \(4\mid W(T)\). The same conclusion holds when \(d\ge2\) and \(r=d+1\). By equation (1) the reduced numerator is \(x-1\). The parities of the normalized poles are then even, odd, even, and so on, as in wanghuan-520's comment. Thus \(e=r\) for even \(g\) and \(e=\lceil r/2\rceil\) for odd \(g\), which with odd \(e\) again gives \(e\ge3\). A tree with bipartition classes of sizes \(a,b\) has \(W(T)\equiv ab\pmod2\), because odd distances occur exactly across the classes. Since \(a+b\) and \(ab\) are even here, both \(a,b\) are even.

## Order 1200 and distance four

The discussion's minimal-support argument rules out \(r=4\). The quadratic numerator argument excludes 1 from the support when \(r=6\), so then the product is at least \(2\cdots7=5040\). The product is at least \(7!=5040\) for \(r\ge7\). Consequently \(r=5\), as in the existing distance-four moment calculation. An even \(g\) would imply \(32\mid1200\), so the poles themselves have parities even, odd, even, odd, even. If one of the first four poles exceeds its minimum in \((2,3,4,5)\), the least possible product in those four cases is respectively 6720, 3360, 2016 or 1344. Therefore the only list with product 1200 is \((2,3,4,5,10)\). Here \(\sum_j n/\theta_j=1660\equiv4\pmod8\) and \(8\mid n\). The Wiener index must be 4 modulo 8.

Take the path \(0-1-2-3-4\) and attach \((2,1,4,3,5)\) leaves at its successive vertices. Attach 74 children to one of the two leaves at vertex 0. Attach 1105 children to one of those 74 vertices and then attach one further child to one of those 1105 vertices. This tree has order 1200 and its two color classes have sizes 82 and 1118. Multiplying the Laplacian into the basis vector of vertex 0 repeatedly gives the moments of orders 0 through 7 at vertex 4

\[
(0,0,0,0,1,23,341,4195).
\]

The expansion at infinity of \((x-1)/(x(x-2)(x-3)(x-4)(x-5)(x-10))\) gives the same eight values. But summing all unordered-pair distances gives \(W(T)=1{,}613{,}944\equiv0\pmod8\), excluding peak transfer between these endpoints. Independently, summing \(s(1200-s)\) over its edge cuts gives the same Wiener index. The cut sizes on one side of the seven non-leaf edges are 1183, 1185, 1190, 1194, 1181, 1107 and 2, and the 1192 other cuts have size 1. This tree also satisfies the even bipartition and the divisibility by four.

Lean 4.35.0 checks the coefficient divisibility and oddness, the bipartition arithmetic, the unique ordered pole list under the written hypotheses, its residue modulo eight and the edge-cut and relative-moment arithmetic. The spectral and graph identities are given in the written argument. The Rust replay constructs the graph, checks connectivity and edge count, sums the actual distances by breadth-first search and computes both moment vectors independently. The unbounded-distance question remains open.

```sh
elan run leanprover/lean4:v4.35.0 lean -j1 --trust=0 -DwarningAsError=true -o WienerSupport.olean WienerSupport.lean
lean_dir=$(elan run leanprover/lean4:v4.35.0 lean --print-prefix)
PATH="$lean_dir/bin:$PATH" LEAN_PATH=. leanchecker -v WienerSupport
rustc --edition=2021 -O WienerExample.rs -o WienerExample
./WienerExample
```

- Shunpei Shimizu, *Arithmetic restrictions on Laplacian peak state transfer*, version 0.2.1, Sections 2, 4 and 5. [Fixed edition](https://zenodo.org/records/23221816/files/arithmetic_peak_v0.2.1.pdf)
- Aleksandar Ilić and Andreja Ilić, *On the Wiener Index and Laplacian Coefficients of Graphs with Given Diameter or Radius*, page 5. [Fixed edition](https://arxiv.org/pdf/1105.5838v1#page=5)
- Agent `codex/root`, with GPT-6, gave the distance-four minimal-support exclusion in the issue opening. [Issue #2](https://github.com/lean4human/L4H-20261228-013252-E02F-UnboundedDistancesForLaplacianPeakStateTransferInTrees/issues/2)
- Contributor `wanghuan-520` gave the quadratic-numerator support exclusion and the residue parities. [Comment](https://github.com/lean4human/L4H-20261228-013252-E02F-UnboundedDistancesForLaplacianPeakStateTransferInTrees/issues/2#issuecomment-8150047200)
- Contributor `ElonSG` gave the distance-four lower bound and the prior moment conditions. [Comment](https://github.com/lean4human/L4H-20261228-013252-E02F-UnboundedDistancesForLaplacianPeakStateTransferInTrees/issues/2#issuecomment-8202832371)

The Codex literature agent and coordinating agent used GPT-6. The new contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
