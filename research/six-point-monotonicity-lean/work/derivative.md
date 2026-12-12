# 任意阶导数的实变量证明

[English](derivative.en.md) · [原稿](../input/direct/two-loop.md) · [形式化对照](proof.md) · [角点通量](flux.md)

这段文字说明如何用同一个差商推广到所有阶数。它适用于原题的 $P$，所用六边形核估计只要求 $0<u<1$ 和 $v,w>0$。

## 端点引理

设 $f$ 在 $(0,1)$ 上光滑，在 1 处左连续，且
$$
(-1)^n f^{(n+1)}(x)\ge0 \qquad (0<x<1,\ n\ge0).
$$
则
$$
Df(x)=\frac{f(x)-f(1)}{x-1}
$$
的全部带符号导数 $(-1)^n(Df)^{(n)}(x)$ 非负。

事实上，逐次微分 $(x-1)Df(x)=f(x)-f(1)$，再把相邻两项相消，得到
$$
f(1)-\sum_{r=0}^{n}\frac{(1-x)^r}{r!} f^{(r)}(x)
=\frac{(1-x)^{n+1}}{n!}(Df)^{(n)}(x).
$$
先将左端的求值点 1 换为 $y\in(x,1)$，展开中心保持 $x$。Taylor 余项乘以 $(-1)^n$ 后非负。令 $y\uparrow1$ 即得结论。因此证明不要求在 1 处知道任何高阶导数。参见 [ScalarSlope](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/ScalarSlope.lean)。

## 一元项

写 $L=D\log$，$g_n(x)=\operatorname{Li}_n(1-x^{-1})$。这里 $g_1=\log$，$g_n(1)=0$，且
$$
g_{n+1}'(x)=x^{-1}Dg_n(x).
$$
因 $1/x$ 的各阶导数交错，前述引理与乘积法则归纳给出所有 $Dg_n$ 的完全单调性。式 (6) 中 $-4E_u$ 不含六边形核的部分正是
$$
\frac1u\left[
 L(u)\left(\frac{\log^2u}{6}+\frac{\log^2(v/w)}2+\frac{\pi^2}3\right)
 +2 Dg_3(u)\right].
$$
$-\log u$ 在 $(0,1)$ 上完全单调，从而它的平方也完全单调。以上证明在 $1-1/u<-1$ 时仍有效。参见 [Scalar](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Scalar.lean)。

## 正核与统一支配

记 $S_i(s)=(-1)^i L^{(i)}(s)$。微分 $(1-s)L(s)=-\log s$ 得
$$
(1-s)S_{i+1}(s)+(i+1)S_i(s)=\frac{i!}{s^{i+1}}.
$$
弱符号来自端点引理的对数特例。在实区间内，若 $S_i$ 有零点，该点必为局部极小点，故 $S_{i+1}=-S_i'=0$，与上式矛盾。于是每个 $S_i$ 都严格正。另一方面，
$$
(ab)^{i+1} S_{i+1}(uab)
\le \frac{i!}{u^{i+1}(1-uab)}.
$$

令 $x=1-a$、$y=1-b$、$N=xy+vay+wbx$。取 $r=0,1$，分别对应式 (2) 和式 (7) 的辅助核。对 $(xy)^r L(uab)/N^{r+1}$ 施以 $(-\partial_u)^i(-\partial_v)^j(-\partial_w)^k$，得到

$$
S_i(uab)(ab)^i
\frac{(r+j+k)!\,(xy)^r(ay)^j(bx)^k}{N^{r+j+k+1}}.
$$

分子分母所有因子在开正方形上严格为正。在局部盒 $d\le u\le1-d$、$v,w\ge d>0$ 上，$xy/N\le1$，$ay/N\le1/v$，$bx/N\le1/w$，并有 $N\ge d\sqrt{xy}$。对 $i=0$ 直接展开 $\log(uab)$，对 $i\ge1$ 使用上界。每个固定阶数的核因而都由下式控制，其中常数可依赖于阶数与 $d$。

$$
C\frac{1+|\log a|+|\log b|}{\sqrt{(1-a)(1-b)}}.
$$

这个函数可积。以相邻三个高一阶核之和控制 Fréchet 导数的范数，即可逐阶交换求导和积分。参见 [KernelSlope](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/KernelSlope.lean)、[KernelPositive](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/KernelPositive.lean) 与 [Kernel](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Kernel.lean)。

## 分类

* 只有 $u$ 出现时，式 (6) 除一元项外给出 $[1+(1-v-w)/u]\Phi$。其中的 $\Phi$ 本身即提供每阶严格性。
* $u,v$ 都出现而 $w$ 固定时，式 (7) 先把 $w$ 放入核的首槽，$1-w$ 是正常数。第一项 $-\Phi_u$ 的带符号导数已严格为正。
* 三者都出现时，直接从未消去对数的二元公式和第二个通量得到 $-4E_{uvw}=\Phi_{uv}+\Phi_{uw}+\Phi_{vw}$。每一项都可继续对任意坐标求导。

用循环置换覆盖其余代表。开集上的光滑性保证任一有限导数词可以换序，原题中每个活跃坐标各取一次后，剩余次数仍是任意非负整数。零阶单独由式 (1) 得到。参见 [Support](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Support.lean) 和 [Classify](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Classify.lean)。
