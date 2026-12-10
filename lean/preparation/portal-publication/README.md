# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Anholcer et al.’s Conjecture 4 on the Alon–Tarsi bound for all hypergraph polynomials

## Original statement

    Let $H=(V,E)$ be any finite hypergraph with $V\ne\varnothing$. Edges may repeat and each edge has at least two vertices. For every field $K$ and every choice of nonzero incident coefficients $a_{e,v}\in K$, the associated hypergraph polynomial $p$ satisfies
    
    $$\operatorname{AT}(p)\le 2\lceil\operatorname{ed}(H)\rceil+1.$$

## Source or original work

    Marcin Anholcer et al., “Alon–Tarsi for hypergraphs,” arXiv:2501.00157v2, Electronic Journal of Combinatorics 33(3), P3.74. Section 1, Conjecture 4, printed and PDF p. 4.

## Definitions and assumptions

    Write $V=[n]=\{1,\ldots,n\}$ with $n\ge 1$. In the finite edge family, each index $e\in E$ denotes one edge occurrence with vertex set $V_e\subseteq V$. For each $e\in E$, require $|V_e|\ge 2$. Occurrences with equal vertex sets have distinct indices. For each $e\in E$ and $v\in V_e$, choose $a_{e,v}\in K\setminus\{0\}$. Set
    
    $$p=\prod_{e\in E}\left(\sum_{v\in V_e}a_{e,v}x_v\right)\in K[x_1,\ldots,x_n].$$
    
    For each nonempty $X\subseteq V$, let $E(X)=\{e\in E:V_e\subseteq X\}$. The count $|E(X)|$ includes every occurrence contained in $X$. Define
    
    $$\operatorname{ed}(H)=\max_{\varnothing\ne X\subseteq V}\frac{|E(X)|}{|X|}.$$
    
    Writing $p=\sum_{\alpha}c_\alpha x^\alpha$, define
    
    $$S(p)=\left\{\alpha\in\mathbb{Z}_{\ge 0}^n:\ c_\alpha\ne 0,\ \sum_{i=1}^n\alpha_i=\deg p\right\},\qquad \operatorname{AT}(p)=1+\min_{\alpha\in S(p)}\max_{1\le i\le n}\alpha_i.$$
