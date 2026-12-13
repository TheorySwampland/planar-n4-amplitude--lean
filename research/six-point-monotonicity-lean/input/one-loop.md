# One-loop result

The normalization throughout is the authoritative [problem statement](https://github.com/ACACIA0047/planar-n4-amplitude/blob/main/research/six-point-complete-monotonicity/input/38-six-point-complete-monotonicity.md), with coupling $a=g_{\mathrm{YM}}^2N_c/(8\pi^2)$. This note gives a complete elementary proof at $L=1$, including all derivative orders. It is a baseline result already reported in [Henn–Raman, §4](https://github.com/ACACIA0047/planar-n4-amplitude/blob/main/research/six-point-complete-monotonicity/input/arxiv-2407.05755v3/source/main_v6.tex); the formulas below include the coupling conversion explicitly.

## Formula

The remainder starts at two loops and $\gamma_K=4a+O(a^2)$, so

\[
 -\mathcal E^{(1)}(u,v,w)=\frac12\bigl[f(u)+f(v)+f(w)\bigr],\qquad
 f(x)=\operatorname{Li}_2(1-x)+\frac12\log^2x.
\]

For $0<x<1$, the dilogarithm inversion identity also gives $f(x)=-\operatorname{Li}_2(1-1/x)$.

## Proof

Put $t=1-x$. For $0\le t<1$,

\[
 \operatorname{Li}_2(t)=\sum_{n\ge1}\frac{t^n}{n^2},\qquad
 \frac12\log^2(1-t)=\sum_{n\ge1}\frac{H_{n-1}}n t^n,
\]

where $H_0=0$ and $H_n=\sum_{r=1}^n1/r$. Consequently,

\[
 f(x)=\sum_{n\ge1}\frac{H_n}{n}(1-x)^n.
\]

This power series and all its derivatives converge locally uniformly for $0<x<1$. For every integer $m\ge0$,

\[
 (-1)^m f^{(m)}(x)=
 \sum_{n\ge\max(1,m)}\frac{H_n}{n}\frac{n!}{(n-m)!}(1-x)^{n-m}>0.
\]

Every point of $P$ has $0<u,v,w<1$. Thus $-\mathcal E^{(1)}$ is positive and smooth on $P$, all its pure signed derivatives are positive, and every derivative with at least two nonzero components is zero. This proves the entire stated inequality and smoothness conclusion at $L=1$.

## Alternative integral

For $x>0$,

\[
 -f'(x)=\frac1x\frac{\log x}{x-1}
 =\frac1x\int_0^\infty\frac{ds}{(x+s)(1+s)}.
\]

Every factor on the right has alternating derivatives, with differentiation justified on compact subsets of $x>0$. Together with $f(1)=0$, this is a second proof for $0<x<1$.

The function $f$ is negative for $x>1$. Its complete monotonicity on $(0,1)$ therefore does not furnish a positive global Laplace representation. The bounded-domain distinction is already present at one loop.

## Status

This is an analytic derivation, not numerical evidence. It proves one loop only; no statement about all-loop completion follows from it.
