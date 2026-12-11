# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does infinite entropy imply sensitivity for finite monoid cellular automata?

## Original statement

    For every integer dimension $D\ge 2$, every finite monoid $A$, and every cellular automaton $F$ over $A$ on the full shift, does $H(F)=+\infty$ imply that $F$ is sensitive to initial conditions?
    
    Sensitivity means that a single separation scale works for every initial configuration and every input neighborhood. With the distance $d$ below, the condition is
    $$
    \exists \varepsilon>0\ \forall x\in X\ \forall\eta>0\ \exists y\in X\ \exists k\in\mathbb N:
    \quad d(x,y)<\eta \ \land\ d(F^k(x),F^k(y))\ge\varepsilon.
    $$

## Source or original work

    Castronuovo, Dennunzio, Kari and Margara, Topological Entropy of Group Cellular Automata is Effectively Computable, 2026. Table Two, monoid row, infinite entropy column, printed page thirty-one.

## Definitions and assumptions

    The configuration space is the full shift $X=A^{\mathbb Z^D}$ with the product of the discrete topologies. Its multiplication is pointwise and its identity is the constant configuration $\mathbf 1$ at the monoid unit. The map $F:X\to X$ is continuous and commutes with every translation $\sigma^u(x)_z=x_{z+u}$ for $u,z\in\mathbb Z^D$. It has a finite neighborhood $W\subseteq\mathbb Z^D$ and a local rule $f:A^W\to A$ with $F(x)_z=f((x_{z+w})_{w\in W})$. It preserves the monoid operation, so $F(xy)=F(x)F(y)$ for all $x,y\in X$, and preserves the identity, so $F(\mathbf 1)=\mathbf 1$.
    
    For distinct configurations, set $d(x,y)=2^{-\min\{\|z\|_\infty:x_z\ne y_z\}}$ and put $d(x,x)=0$. For $n\ge 1$ and $\varepsilon>0$, let $s_F(n,\varepsilon)$ be the largest cardinality of a subset of $X$ for which every pair of distinct elements $x,y$ satisfies $\max_{0\le j<n} d(F^j(x),F^j(y))\ge\varepsilon$. The topological entropy of $F$ on the full shift is
    $$
    H(F)=\lim_{\varepsilon\to 0^+}\limsup_{n\to\infty}
    \frac{1}{n}\log s_F(n,\varepsilon).
    $$
