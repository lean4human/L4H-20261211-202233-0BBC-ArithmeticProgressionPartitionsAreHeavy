# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Heaviness of arithmetic progression partitions in single-partition PNim

## Original statement

    In 1-PNim under normal play, a position is the Young diagram of a single partition. A move deletes a nonempty subset of rows or a nonempty subset of columns and closes up the gaps. The empty diagram is terminal. The Sprague–Grundy value $G_P$ of a position is the least nonnegative integer missing from the values of all positions reachable in one move. The empty diagram has value zero. A partition is heavy if its Sprague–Grundy value equals the maximum number of moves in a play starting from it. For a nonempty partition with largest part $c$ and $r$ parts, this maximum is $c+r-1$.
    
    For every choice of positive integers $i$, $s$, and $k$, let $\lambda_{i,s,k}$ be the partition with the $k$ parts $i+js$ in the order $j=k-1,\ldots,0$. The conjecture asserts that every $\lambda_{i,s,k}$ is heavy, or equivalently that
    $$
    G_P(\lambda_{i,s,k})=i+(k-1)s+k-1.
    $$

## Source or original work

    Eric Gottlieb, Matjaž Krnc, and Peter Muršič, Nim on Integer Partitions and Hyperrectangles, arXiv preprint, version one, 2025. Section Six, Conjecture Three, page fourteen.

## Definitions and assumptions

    The smallest part $i$, the common difference $s$, and the number of parts $k$ are all positive integers. When $k=1$, the partition has the single part $i$.
