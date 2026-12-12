# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pairwise coprime integers in each Fibonacci fixed-point basin

## Original statement

    Let $(F_j)_{j\ge 0}$ be the Fibonacci sequence with $F_0=0$, $F_1=1$, and $F_{j+2}=F_{j+1}+F_j$. For each positive integer $n$, define its Fibonacci order of appearance by
    
    $$
    z(n)=\min\{j\in\mathbb Z_{>0}\mid n\mid F_j\}.
    $$
    
    Write $z^k$ for the $k$-fold iterate of $z$, with $z^0(n)=n$. For a fixed point $x$ of $z$, so that $z(x)=x$, define its orbit basin by
    
    $$
    \Omega_x=\{n\in\mathbb Z_{>0}\mid \exists k\in\mathbb Z_{\ge 0},\ z^k(n)=x\}.
    $$
    
    For every fixed point $x>5$, does there exist an infinite subset $S\subseteq\Omega_x$ such that $\gcd(m,n)=1$ for all distinct $m,n\in S$?

## Source or original work

    Molly Fitzgibbons, Mohammad Javaheri, Steven J. Miller, and Amanda Verga. “Dynamics of the Fibonacci Order of Appearance Map.” The Fibonacci Quarterly 64(4) (2026), 677–688. Published online 31 December 2025. DOI 10.1080/00150517.2025.2515497. §3, “Infinitely Many Orbits End in Each Fixed Point,” final standalone paragraph after the displayed example for Ω₁₂ and immediately before §4.

## Definitions and assumptions

    Starting values are positive integers. Each $x$ satisfies $x>5$ and $z(x)=x$. The hitting time $k$ may depend on the starting value and may be zero.
