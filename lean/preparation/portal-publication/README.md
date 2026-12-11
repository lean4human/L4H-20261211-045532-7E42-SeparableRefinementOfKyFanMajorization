# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Alhejji and Knill’s question on the separable refinement of Ky Fan’s majorization relation

## Original statement

    For every pair of finite-dimensional complex inner product spaces and every quadruple of positive semidefinite operators satisfying the assumptions below, does the majorization relation
    $$
    \lambda(A_0\otimes B_0+A_1\otimes B_1)
    \preceq
    \lambda(A_0^\downarrow\otimes B_0^\downarrow+A_1^\downarrow\otimes B_1^\downarrow)
    $$
    hold?
    
    The authors report that the special case $\operatorname{rank}(B_0)=\operatorname{rank}(B_1)=1$ has an affirmative answer by a characterization of separable states due to Nielsen and Kempe. They ask whether the relation holds for arbitrary ranks.

## Source or original work

    Mohammad A. Alhejji and Emanuel Knill, Towards a resolution of the spin alignment problem, Communications in Mathematical Physics, volume 405, article 119 (2024). Section Six, concluding remarks, item three, Equation Six dot One, PDF pages 30 and 31 of the arXiv version dated March 5, 2024. The spectral convention and majorization definition appear on PDF pages 5, 7 and 8.

## Definitions and assumptions

    Let $m,n$ be arbitrary finite dimensions. Let $A_0,A_1$ be positive semidefinite operators on $\mathbb C^m$ and let $B_0,B_1$ be positive semidefinite operators on $\mathbb C^n$. All four are self-adjoint with nonnegative eigenvalues, with arbitrary traces and ranks.
    
    For a self-adjoint operator $S$ on a $d$-dimensional space, write
    $$
    \lambda(S)=(\lambda_1(S),\ldots,\lambda_d(S)),\qquad
    \lambda_1(S)\ge\cdots\ge\lambda_d(S)
    $$
    for its eigenvalues counted with multiplicity. Use a fixed ordered orthonormal basis in each factor and let $S^\downarrow$ be the diagonal operator in that basis with entries $\lambda_i(S)$. In particular, the two diagonal operators in each factor use the same basis. The symbol $\otimes$ denotes the tensor product of operators.
    
    For real vectors $x,y$ of the same length $d$, write $x^\downarrow,y^\downarrow$ for their nonincreasing rearrangements. The relation $x\preceq y$ means
    $$
    \sum_{i=1}^{k} x_i^\downarrow\le\sum_{i=1}^{k} y_i^\downarrow
    \quad(1\le k<d),\qquad
    \sum_{i=1}^{d}x_i^\downarrow=\sum_{i=1}^{d}y_i^\downarrow .
    $$
    In the proposed relation the spectral vectors have length $mn$.
