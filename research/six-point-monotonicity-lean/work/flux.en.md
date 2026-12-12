# A rectangular proof of the corner flux

[中文](flux.md) · [Proof map](proof.en.md) · [Manuscript, equations (3) and (8)](../input/direct/two-loop.md)

Both corner terms can be evaluated on rectangles. The argument uses interior differentiation, the divergence theorem on a closed rectangle and dominated limits of one-sided traces. Throughout, $0<u,v,w<1$, which includes the full region $P$ of the problem.

## Proposition

On $0<a,b<1$ put

$$
\begin{gathered}
x=1-a,\qquad y=1-b,\qquad D=wx+vy,\qquad
N=xy+vay+wbx=D+(1-v-w)xy,\\
L(s)=-\frac{\log s}{1-s},\qquad
F=\frac{L(uab)}{N},\qquad Q=\frac{abL(uab)}{N^2},\\
V=u(v-w)\partial_u-v(1-v)\partial_v+w(1-w)\partial_w.
\end{gathered}
$$

Subscripts denote independent parameter derivatives. Both integrals below are over the open unit square.

$$
\begin{aligned}
\iint (V+v-w)F\,da\,db &= L(u)\log(v/w),\\
\iint \left[-(1+u\partial_u)(F_v+F_w)+(1-v-w)F_{vw}\right]da\,db
&=\frac{L(u)}{vw}.
\end{aligned}
$$

## Proof

**Regularization.** Write $\ell=L(u)$ and use the two vector fields

$$
A=(vaF,-wbF)-\frac{\ell}{D}(v,-w),\qquad
B=(xQ,yQ)-\frac{\ell}{D^2}(x,y).
$$

The terms subtracted from both fields have zero divergence on the open square. For the second term this follows from $wx+vy=D$. Differentiation gives $\operatorname{div} A=(V+v-w)F$. For $B$, use

$$xN_a+yN_b=-N-(1-v-w)xy$$

to identify its divergence with the second integrand. The parameter derivative bounds for $F$ imply integrability of both divergences. We need no separate integrability of the summands of either divergence.

**A bound up to each moving edge.** Since $N,D\ge wx$ and $N,D\ge vy$,

$$
\left|\frac1N-\frac1D\right|\le\frac{xy}{ND}\le\frac1{vw}.
$$

For $ab\le t\le a$ we have

$$
(1-uab)\,[tL(uab)-\ell]
=-t\log a-t\log b-[1-t+u(t-ab)]\ell.
$$

Here $0\le1-t+u(t-ab)\le1-ab\le x+y$. The inequalities $-a\log a\le x$ and $-b\log b\le y$ give $-t\log a\le x$ and $-t\log b\le-\log b\le y(1+|\log b|)$. It follows that

$$
|tL(uab)-\ell|
\le (x+y)\frac{1+|\log b|+|\ell|}{1-u}.
$$

Using $(x+y)/N\le w^{-1}+v^{-1}$, we get $|R_t|\le C_{u,v,w}(1+|\log b|)$ for $R_t=tL(uab)/N-\ell/D$. Now $A_1=vR_a$, and

$$
B_1=\frac{x}{N}R_{ab}+\frac{x\ell}{D}\left(\frac1N-\frac1D\right).
$$

Both have an integrable majorant independent of $a$. Interchange $(a,v)$ and $(b,w)$ and account for the sign in $A_2$ to get the corresponding estimates on the horizontal edges.

**Limit of the rectangles.** Apply the divergence theorem on $[\varepsilon,1-\varepsilon]^2$. Use dominated convergence for the combined divergence. On each edge extend the integrand to $(0,1)$ by zero, then use the trace bound. At $a=0$ the limits use $a\log a\to0$. The traces at the upper endpoints are

$$
A_1(1,b)=\frac{L(ub)-\ell}{1-b},\qquad
A_2(a,1)=-\frac{L(ua)-\ell}{1-a},\qquad
B_1(1,b)=B_2(a,1)=0.
$$

The integrals of the first two traces cancel. The outward fluxes at the lower endpoints give

$$
\begin{aligned}
\int_0^1\frac{v\ell}{w+v(1-b)}\,db
-\int_0^1\frac{w\ell}{v+w(1-a)}\,da
&=\ell\left(\log\frac{v+w}{w}-\log\frac{v+w}{v}\right),\\
\int_0^1\frac{\ell}{[w+v(1-b)]^2}\,db
+\int_0^1\frac{\ell}{[v+w(1-a)]^2}\,da
&=\frac{\ell}{w(v+w)}+\frac{\ell}{v(v+w)}.
\end{aligned}
$$

These are the desired values. There is no division by $v-w$. In particular, when $v=w$ the two contributions are $0$ and $L(u)/v^2$.

## Formal scope

[Density](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Density.lean) checks the pointwise identities. [FluxBound](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/FluxBound.lean) and [FluxTrace](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/FluxTrace.lean) handle the bounds and one-sided limits. [Rectangle](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Rectangle.lean) supplies the general open-square theorem. [Flux](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Flux.lean) evaluates both fluxes in the parameter range above given the derivative witnesses and integrability. [Average](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Average.lean) and [Identification](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Identification.lean) supply these hypotheses and discharge the two identities on $P$.
