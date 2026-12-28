# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Unbounded distances for Laplacian peak state transfer in trees

## Original statement

    Is the distance of Laplacian peak state transfer in finite trees unbounded? More precisely, for every integer $D\ge 0$, does some finite simple unweighted tree $T$ have distinct vertices $u,v$ with $\operatorname{dist}_T(u,v)>D$ and a real time $t$ at which $|(e^{itL})_{uv}|=\sum_{\theta\in\operatorname{spec}(L)} |(E_\theta)_{uv}|$?

## Source or original work

    Andrew Osborne and Andrew A. Houck ask if tree geometry imposes a universal distance limit and suspect that it does not. They give an example with transfer over three edges. Gabriel Coutinho, Krystal Guo and Vincent Schmeits introduced peak transfer and asked about infinitely many non-star trees. Shunpei Shimizu gives a distance bound depending on the number of vertices in a tree of even order.

## Definitions and assumptions

    A tree is a connected acyclic undirected graph. Distance counts the edges in the unique path between the two vertices. The combinatorial Laplacian $L$ is the diagonal matrix of degrees minus the adjacency matrix. The sum runs over distinct eigenvalues, with $E_\theta$ the orthogonal projector onto the full eigenspace for $\theta$. Peak transfer means exact attainment of this entrywise spectral bound, which may be below one. The tree and the time may depend on $D$.
