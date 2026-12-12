# 实解析性补稿 · Real analytic regularity

**未核验。** [Lean 草稿](Analytic.lean) 独立放在 `draft/`，没有参加编译、公理检查或 Comparator。已核验的二圈主证明使用 [Root.lean](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Root.lean) 的 `coefficient_smooth` 提供原题要求的 $C^\infty$。本页仅针对[直接证明定理 1](../input/direct/two-loop.md) 中更强的实解析性表述。

**Unchecked appendix.** The [Lean draft](Analytic.lean) has not been compiled or audited. Neither solution depends on it. The original problem requires $C^\infty$ regularity, supplied by `coefficient_smooth`. This appendix concerns the stronger real analyticity assertion in the manuscript.

## 局部构造

对任意 $x<1$，归纳构造 $\operatorname{Li}_n$ 在 $x$ 的全纯函数芽。$n=1$ 时，取 $-\log(1-z)$，因 $1-x>0$ 可选标准解析对数支。设 $F$ 是与实积分定义局部一致的第 $n$ 阶全纯函数。

* 如果 $x\ne0$，缩小圆盘使之不含 0，取 $H(z)=F(z)/z$。
* 如果 $x=0$，有 $F(0)=0$。由实轴限制的导数和 `polylog_hasDerivAt_zero` 得 $F'(0)=1$。取 $H(z)=\operatorname{dslope}(F,0)(z)$，从而 $H(0)=1$。这也说明把 Lean 积分中单点的商值直接当作导数会出错。

在一个足够小的圆盘上，$H$ 存在全纯原函数 $G$。将其常数选为 $G(x)=\operatorname{Li}_{n+1}(x)$。在圆盘的实直径上，$G$ 的限制和题面的实函数在每一点有同一导数并在中心相等。于是二者在该直径上恒等。权零函数 $z/(1-z)$ 在所需区域也解析。

正域上 $uvw>0$ 且 $C>1$，故 $\rho$、$m_x$ 和 $\operatorname{arcosh} C$ 都在开邻域上解析。两根及倒数为负，成对根的乘积为正，另外的自变量 $1-x$ 和 $1-1/x$ 均小于 1。把以上结论代入式 (1) 即可。该推理不涉及跨越判别式零点的延拓。

## Local argument

Fix $x<1$. Begin with the holomorphic germ $-\log(1-z)$ near $x$, which exists since $1-x>0$. Suppose $F$ is a holomorphic germ agreeing on the real axis with the specified weight-$n$ primitive. At $x\ne0$, shrink the disk away from zero and put $H(z)=F(z)/z$. At the base point $x=0$ use $F(0)=0$ and $F'(0)=1$. The derivative follows by restriction to the real axis and `polylog_hasDerivAt_zero`. The holomorphic divided difference $H=\operatorname{dslope}(F,0)$ then has $H(0)=1$.

Take a holomorphic primitive $G$ of $H$ on a smaller disk with $G(x)=\operatorname{Li}_{n+1}(x)$. Along its real diameter, the restriction of $G$ and the given integral have the same derivative and agree at the center. Hence they coincide locally. Weight zero is rational and regular on this real interval. On the original domain, all square roots have strictly positive radicands, $C>1$, every real logarithm in (1) has positive argument, and every polylogarithm argument is less than one. Real analyticity would follow by composition.

## 续接

待编译检查的接口为 [Mathlib 圆盘原函数](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Complex/HasPrimitives.lean#L292)、`HasDerivAt.comp_ofReal`、`HasDerivAt.ofReal_comp`、`AnalyticAt.dslope` 与 `ContDiffAt.analyticAt`。直接用 [Tau Ceti 的复多对数](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Polylogarithm/Holomorphy.lean#L117-L132) 仍需证明与本题从零积分的实函数相等。本草稿没有引入该包。
