# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Homotopy type of the three-vertex deletion cut complex of bipartite ladders

## Original statement

    Determine the homotopy type of the geometric realization of the cut complex $\Delta_{2n-3}(G)$ for every bipartite ladder in the range below. Show that
    $$
    \bigl|\Delta_{2n-3}(G)\bigr| \simeq S^1 \sqcup S^1,
    $$
    where $S^1$ is the unit circle, $\sqcup$ denotes topological disjoint union, and $\simeq$ denotes homotopy equivalence.

## Source or original work

    Anshu Agarwal, Biplab Basak, Utkarsh Dubey, and Debolina Ghosh (2026), The k-cut complexes of circular and Möbius ladders, arXiv version one. Question Nine dot Two in Section Nine, subsection Two, the three-vertex deletion case for bipartite ladders.

## Definitions and assumptions

    Let $n\ge 5$ be an integer. Use the circular ladder $G=CL_n$ for even $n$ and the Möbius ladder $G=M_{2n}$ for odd $n$. The vertex set is $V=\{0,\ldots,n-1\}\times\{0,1\}$. Join $(i,0)$ to $(i,1)$ in every column. For $0\le i<n-1$ and $r\in\{0,1\}$, join $(i,r)$ to $(i+1,r)$. At the seam, join $(n-1,r)$ to $(0,r)$ in the circular ladder and to $(0,1-r)$ in the Möbius ladder. The facets of $\Delta_{2n-3}(G)$ are the complements $V\setminus S$ of sets $S$ of size $2n-3$ for which the induced subgraph $G[S]$ is disconnected.
