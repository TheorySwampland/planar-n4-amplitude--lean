# 角点通量的矩形证明

[English](flux.en.md) · [引理对照](proof.md) · [原稿式 (3)、(8)](../input/direct/two-loop.md)

下面的推导可替换原稿中两处斜切极限。它只用开正方形内部的微分、闭矩形上的散度公式和受控的单边极限。参数范围 $0<u,v,w<1$ 包含原题的整个 $P$。

## 命题

在 $0<a,b<1$ 令

$$
\begin{gathered}
x=1-a,\qquad y=1-b,\qquad D=wx+vy,\qquad
N=xy+vay+wbx=D+(1-v-w)xy,\\
L(s)=-\frac{\log s}{1-s},\qquad
F=\frac{L(uab)}{N},\qquad Q=\frac{abL(uab)}{N^2},\\
V=u(v-w)\partial_u-v(1-v)\partial_v+w(1-w)\partial_w.
\end{gathered}
$$

各偏导均指独立参数。以 $\iint$ 表示对开单位正方形的积分，则

$$
\begin{aligned}
\iint (V+v-w)F\,da\,db &= L(u)\log(v/w),\\
\iint \left[-(1+u\partial_u)(F_v+F_w)+(1-v-w)F_{vw}\right]da\,db
&=\frac{L(u)}{vw}.
\end{aligned}
$$

## 证明

**先消去不可分开积分的项。** 记 $\ell=L(u)$，构造两组场

$$
A=(vaF,-wbF)-\frac{\ell}{D}(v,-w),\qquad
B=(xQ,yQ)-\frac{\ell}{D^2}(x,y).
$$

被减去的场在开正方形上的散度均为零。对第二组，这来自 $wx+vy=D$。直接求导得到 $\operatorname{div}A=(V+v-w)F$。对 $B$，使用

$$xN_a+yN_b=-N-(1-v-w)xy$$

即得第二式的被积函数。两条散度都可由原核的参数导数组合得到，因而可积。这一步没有分别对散度的两个加项作绝对可积假设。

**控制整条移动边。** 由 $N,D\ge wx$ 和 $N,D\ge vy$，

$$
\left|\frac1N-\frac1D\right|\le\frac{xy}{ND}\le\frac1{vw}.
$$

对 $ab\le t\le a$，有恒等式

$$
(1-uab)\,[tL(uab)-\ell]
=-t\log a-t\log b-[1-t+u(t-ab)]\ell.
$$

其中 $0\le1-t+u(t-ab)\le1-ab\le x+y$。又 $-a\log a\le x$，$-b\log b\le y$，故 $-t\log b\le-\log b\le y(1+|\log b|)$。合并后

$$
|tL(uab)-\ell|
\le (x+y)\frac{1+|\log b|+|\ell|}{1-u}.
$$

利用 $(x+y)/N\le w^{-1}+v^{-1}$，可知 $R_t=tL(uab)/N-\ell/D$ 的绝对值由 $C_{u,v,w}(1+|\log b|)$ 控制。现在 $A_1=vR_a$，而

$$
B_1=\frac{x}{N}R_{ab}+\frac{x\ell}{D}\left(\frac1N-\frac1D\right).
$$

因此两者均有与 $a$ 无关的可积上界。交换 $(a,v)$ 与 $(b,w)$ 并计入 $A_2$ 的负号，得到水平边的对应控制。

**取矩形极限。** 在 $[\varepsilon,1-\varepsilon]^2$ 上应用散度定理。体积分对合并后的散度使用支配收敛。四条边以指标函数补到固定的 $(0,1)$ 后应用上面的控制。因 $a\log a\to0$，在 $a=0$ 处有开边极限。上端迹为

$$
A_1(1,b)=\frac{L(ub)-\ell}{1-b},\qquad
A_2(a,1)=-\frac{L(ua)-\ell}{1-a},\qquad
B_1(1,b)=B_2(a,1)=0.
$$

第一对的积分相消。下端外向通量给出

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

化简即为所求。整个过程没有除以 $v-w$。特别地，$v=w$ 时两次通量分别为 $0$ 和 $L(u)/v^2$。

## 核验边界

[Density](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Density.lean) 证明点态散度等式，[FluxBound](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/FluxBound.lean) 和 [FluxTrace](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/FluxTrace.lean) 证明移动边界的控制与极限。[Rectangle](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Rectangle.lean) 给出一般的开正方形极限。[Flux](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Flux.lean) 在上述参数范围计算通量，前提是给定可积散度及其逐点导数见证。[Average](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Average.lean) 与 [Identification](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Identification.lean) 在 $P$ 上给出这些见证并消去全部辅助前提。
