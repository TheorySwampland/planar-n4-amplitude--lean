# A real-variable proof for arbitrary derivative orders

[中文](derivative.md) · [Manuscript](../input/direct/two-loop.md) · [Formal correspondence](proof.en.md) · [Corner flux](flux.en.md)

The proof uses a divided difference at the endpoint. The final application is on $P$. The kernel estimates require only $0<u<1$ and $v,w>0$.

## Endpoint lemma

Let $f$ be smooth on $(0,1)$ and left-continuous at 1. Assume
$$
(-1)^n f^{(n+1)}(x)\ge0\qquad (0<x<1,\ n\ge0).
$$
Then every signed derivative $(-1)^n(Df)^{(n)}(x)$ of
$$
Df(x)=\frac{f(x)-f(1)}{x-1}
$$
is nonnegative.

Differentiate $(x-1)Df(x)=f(x)-f(1)$ successively and telescope the resulting terms. This gives
$$
f(1)-\sum_{r=0}^{n}\frac{(1-x)^r}{r!} f^{(r)}(x)
=\frac{(1-x)^{n+1}}{n!}(Df)^{(n)}(x).
$$
In the expression on the left replace the evaluation point 1 by $y\in(x,1)$, keeping the center $x$ fixed. Taylor's theorem gives a nonnegative remainder after multiplication by $(-1)^n$. Pass to $y\uparrow1$. No higher derivative at the endpoint is needed. See [ScalarSlope](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/ScalarSlope.lean).

## One-variable contribution

Put $L=D\log$ and $g_n(x)=\operatorname{Li}_n(1-x^{-1})$. We have $g_1=\log$, $g_n(1)=0$, and
$$
g_{n+1}'(x)=x^{-1}Dg_n(x).
$$
Since $1/x$ has alternating derivatives, the endpoint lemma and the product rule imply by induction that every $Dg_n$ is completely monotone. In (6), the contribution to $-4E_u$ independent of the hexagon is
$$
\frac1u\left[
 L(u)\left(\frac{\log^2 u}{6}+\frac{\log^2(v/w)}2+\frac{\pi^2}3\right)
 +2Dg_3(u)\right].
$$
The function $-\log u$ is completely monotone on $(0,1)$ and so is its square. This argument also covers $1-1/u<-1$. See [Scalar](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Scalar.lean).

## Positive kernel and local domination

Write $S_i(s)=(-1)^i L^{(i)}(s)$. Differentiating $(1-s)L(s)=-\log s$ yields
$$
(1-s)S_{i+1}(s)+(i+1)S_i(s)=\frac{i!}{s^{i+1}}.
$$
Nonnegativity follows from the logarithmic case of the endpoint lemma. An interior zero of $S_i$ would be a local minimum and force $S_{i+1}=-S_i'=0$, contradicting the recurrence. Thus all $S_i$ are strictly positive. We also obtain
$$
(ab)^{i+1} S_{i+1}(uab)
\le \frac{i!}{u^{i+1}(1-uab)}.
$$

With $x=1-a$, $y=1-b$, set $N=xy+vay+wbx$. Take $r=0,1$ for the original kernel in (2) and the auxiliary kernel in (7), respectively. Applying $(-\partial_u)^i(-\partial_v)^j(-\partial_w)^k$ to $(xy)^r L(uab)/N^{r+1}$ gives

$$
S_i(uab)(ab)^i
\frac{(r+j+k)!\,(xy)^r(ay)^j(bx)^k}{N^{r+j+k+1}}.
$$

All factors are strictly positive on the open square. On a local box $d\le u\le1-d$, $v,w\ge d>0$, we have $xy/N\le1$, $ay/N\le1/v$, $bx/N\le1/w$, and $N\ge d\sqrt{xy}$. Expand $\log(uab)$ for $i=0$ and use the bound above for $i\ge1$. For fixed orders this gives the integrable majorant

$$
C\frac{1+|\log a|+|\log b|}{\sqrt{(1-a)(1-b)}},
$$

where $C$ may depend on $d$ and the orders. The sum of the three neighboring kernels of the next order bounds the Fréchet derivative norm. Differentiation can therefore pass under the integral at every order. See [KernelSlope](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/KernelSlope.lean), [KernelPositive](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/KernelPositive.lean) and [Kernel](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Kernel.lean).

## Classification

* If only $u$ occurs, (6) gives $[1+(1-v-w)/u]\Phi$ in addition to the one-variable term. The summand $\Phi$ already gives strictness in every order.
* If both $u$ and $v$ occur while $w$ stays fixed, (7) uses $w$ as the first slot of the kernel. The factor $1-w$ is a positive constant. All the signed derivatives of the first term $-\Phi_u$ are strictly positive.
* If all three occur, differentiate the two-variable expression before eliminating its logarithm. The second flux yields $-4E_{uvw}=\Phi_{uv}+\Phi_{uw}+\Phi_{vw}$. All three terms allow further derivatives in every coordinate.

Cyclic rotations supply all representatives. Smoothness on the open set permits permutations of every finite word of derivatives. After extracting one occurrence of each active coordinate, every remaining order is an arbitrary nonnegative integer. Order zero follows separately from (1). See [Support](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Support.lean) and [Classify](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Classify.lean).
