# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strict outdegree growth and the unique Jaconian vertex

## Original statement

    For each positive integer $i$, let $b_i$ be the outdegree of $v_i$ in the infinite Jaco digraph $J_\infty(1)$. Prove that for every integer $n\ge 2$, if $b_{n-1}<b_n<b_{n+1}$, then the Jaconian set of $J_n(1)$ is exactly $\{v_{b_n}\}$.

## Source or original work

    Johan Kok, Paul Fisher, Bettina Wilkens, Mokhwetha Mabula, and Vivian Mukungunugwa. Characteristics of Finite Jaco Graphs. arXiv:1404.0484v1, 2 April 2014. DOI 10.48550/arXiv.1404.0484. Conjectured Lemma Two point Two on printed page four, posed separately in the open-problem list on printed page eleven.

## Definitions and assumptions

    The vertices of $J_\infty(1)$ are $v_1,v_2,\ldots$. For positive integers $i<j$, the arc $v_i\to v_j$ exists exactly when $j\le 2i-d^-(v_i)$, where $d^-(v_i)$ is the indegree in the infinite digraph. These are all the arcs. The digraph $J_n(1)$ is induced on $v_1,\ldots,v_n$. Its Jaconian set consists of all vertices whose total degree in $J_n(1)$ attains the maximum. The total degree is the sum of the indegree and outdegree in that finite digraph.
