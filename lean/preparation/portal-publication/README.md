# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cao–Wei–Zhang’s Question on a Quadratic Gain for Path-Unique de Bruijn Subgraphs

## Original statement

    The directed de Bruijn graph $B_{q,d}$ has as vertices the length-$d$ words over $\{1,\ldots,q\}$. It has an edge from $(x_1,\ldots,x_d)$ to $(y_1,\ldots,y_d)$ when $x_{i+1}=y_i$ for every $1\le i<d$. A subgraph is path-unique if, for each positive integer $k$ and each ordered pair of vertices, it contains at most one directed walk of length $k$ between those vertices. Walks may repeat vertices. Write $\gamma(q,d)$ for the maximum number of edges in such a subgraph. The normalized limit
    $$
    M(d)=\lim_{q\to\infty}\frac{\gamma(q,d)}{q^{d+1}}
    $$
    exists for each fixed $d$. The paper gives the lower bound $M(d)\ge (d-1)/(d+1)$.
    
    Can this lower bound be increased by $\Omega(d^{-2})$? Equivalently, do there exist a real constant $c>0$ and an integer $D\ge 3$ such that for every integer $d\ge D$,
    $$
    M(d)\ge \frac{d-1}{d+1}+\frac{c}{d^2}\,?
    $$

## Source or original work

    Jiacheng Cao, Xin Wei, and Xiande Zhang, On the bounds of maximum path-unique subgraph of de Bruijn graph, arXiv:2611.32249v1 (24 November 2026). Section V, p. 9, paragraph immediately above Table I. See also Section IV-A, p. 7, the remark after the proof of Lemma IV.1.

## Definitions and assumptions

    The alphabet size $q$ and dimension $d$ are positive integers. The limit over integer $q$ is taken with $d$ fixed. The constant $c$ is independent of $d$.
