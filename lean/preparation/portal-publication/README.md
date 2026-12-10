# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kurkov’s convolution-row recursion conjecture in OEIS A340991

## Original statement

    Let $K$ be a commutative semiring and let $a=(a_j)_{j\ge 1}$ be any sequence in $K$. Let $A(z)=\sum_{j\ge 1}a_jz^j$ be its formal power series with zero constant coefficient. Define the convolution entries and their row polynomial by
    $$
    T_a(n,r)=[z^n]A(z)^r,\qquad P_{a,n}(x)=\sum_{r=0}^n T_a(n,r)x^r
    \qquad(n\ge 0,\ 0\le r\le n).
    $$
    
    For $k\ge 1$, define polynomials $R_a(n,k)\in K[x]$ by
    $$
    \begin{aligned}
    R_a(1,k)&=a_k,\\
    R_a(n,k)&=R_a(n-1,k+1)+xR_a(n-1,1)a_k\qquad(n\ge 2).
    \end{aligned}
    $$
    Show that for every $K$ and $a$ as above, and every $n\ge 1$,
    $$
    P_{a,n}(x)=xR_a(n,1).
    $$
    Taking $K=\mathbb{N}$ and $a_j$ to be the $j$th prime gives the convolution triangle in OEIS A340991.

## Source or original work

    Mikhail Kurkov, FORMULA contribution to OEIS A340991, revision 24, 5 April 2025. [OEIS A340991](https://oeis.org/A340991#:~:text=Conjecture%3A%20row%20polynomials%20are%20x%2AR%28n%2C1%29%20for%20n%20%3E%200)

## Definitions and assumptions

    Use $A(z)^0=1$ and regard each $a_k$ in the recurrence as a constant polynomial. The Lean definitions assign zero to $R_a(0,k)$ and $R_a(n,0)$ and ignore the input at index zero. The identity concerns positive rows.
