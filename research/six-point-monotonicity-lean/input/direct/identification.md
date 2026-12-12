# 原稿与实根式的函数恒等式

沿用 [直接证明](two-loop.md) 的记号和式号。本篇解决一个额外问题。即使把所有待核实的多圈函数等式暂时拿掉，也能精确写出本机原稿 `work/two-loop.md` 所用的 $\Omega^{(2)}$ 和三项循环分解，并使之在 $P$ 上逐点等于 Comparator 的 $E$。下文式 (10) 的 $\Omega$ 还有 [Wilson 圈实积分验证](wilson.md)，独立处理其物理参数表示中的常数。

## 定理 4

令 $Q=(0,1)^3$，$S=\{u,v,w>0\mid u+v+w<1\}$。以 $z=1-x$ 为参数，下文 $H_\emptyset=1$，$H_{0b}(z)=\int_0^z H_b(t)\,dt/t$，$H_{1b}(z)=\int_0^z H_b(t)\,dt/(1-t)$，所有非空词以 1 结尾。数字压缩记号 $n$ 表示 $n-1$ 个 0 接 1，特别是 $H_{2,2}=H_{0101}$。定义

$$
A(x)=-6\zeta_4+H_4(1-1/x)+H_{2,2}(1-1/x).
\tag{9}
$$

以下给出原稿双五边形的一种显式重建，

$$
\boxed{\Omega(u,v,w)=A(u)+A(v)+6\zeta_4+f(u)f(v)+\int_w^1\Phi(t\mid u,v)\,dt.}
\tag{10}
$$

定义 $r$ 和 $\widetilde r$，取 $0<x<1$，$\ell=\log x$，

$$
\begin{aligned}
r(x)={}&-\operatorname{Li}_4(x)-\operatorname{Li}_4(1-x)
+\operatorname{Li}_4(1-1/x)-\ell\operatorname{Li}_3(1-1/x)
-\tfrac16\ell^3\log(1-x)\\
&+\tfrac14\operatorname{Li}_2^2(1-1/x)+\tfrac1{12}\ell^4
+\zeta_2[\operatorname{Li}_2(1-x)+\ell^2]+\zeta_3\ell,\\
\widetilde r(x)={}&-\tfrac12r(x)+\tfrac{\zeta_2}2 f(x)+\tfrac16\zeta_4 .
\end{aligned} \tag{11}
$$

则

$$
\boxed{E_\star(u,v,w)=\tfrac14\sum_{\rm cyc}\Omega(u,v,w)+\sum_x\widetilde r(x)
=E(u,v,w)\qquad ((u,v,w)\in P).} \tag{12}
$$

左式给出实解析延拓，跨过 $\Delta=0$ 到 $Q$ 和坐标 1 处。该延拓保留全部非零阶严格符号，且在 $S$ 严格为正。二圈对数系数 $E_\star-Y^2/8$ 在相同区域也有相同的严格符号结论。反过来，原稿的方程和边界数据唯一决定 (10)，故 (12) 无未定的一元项或常数。这里不对 Comparator 在 $P$ 外按 Lean 全函数约定计算的字面根式作任何断言。

## 1　混合导数和唯一性

由直接证明 (2)、(5)，各首槽的 $\Phi$ 在 $P$ 相同，且各自实解析于正卦限。以任一 $P$ 内点到目标正点的线段使用一元实解析恒等原理，故在整个正卦限相同。以下省略竖线。定义

$$
D_w(u,v,w)=\frac{w}{uv}[\Phi+u\Phi_u+v\Phi_v-(1-w)\Phi_w].
$$

在 $P$ 比较 (7) 的 $w$ 导数和 (8)，得到 $\partial_wD_w=-\Phi_{uv}$。同样由实解析性，这个等式在整个正卦限成立。

**面值**　有 $D_w(u,v,1)=f'(u)f'(v)$。为完整起见，复现本机 `work/two-loop-log.md` 的换元。将 (2) 的首槽取为 1，改用 $X=a/(1-a),\,Y'=b/(1-b)$，$D=1+uX+vY'$，$R=1+X+Y'$，则

$$
uvD_w(u,v,1)=\int_{(0,\infty)^2}
\frac{\log[(1+X)(1+Y')/(XY')]}{RD^2}\,dX\,dY'.
$$

反向从 $L(u)L(v)$ 出发，对两仿射分母 $A_0=1-(1-u)a$、$B_0=1-(1-v)b$ 用
$1/(A_0 B_0)=\int_0^1[\lambda A_0+(1-\lambda)B_0]^{-2}\,d\lambda$。令 $p_1=\lambda a,p_2=(1-\lambda)b$，内层对 $\lambda\in(p_1,1-p_2)$ 积分 $1/[\lambda(1-\lambda)]$，得到 $\log[(1-p_1)(1-p_2)/(p_1p_2)]$。在 $p_1,p_2>0,\ p_1+p_2<1$ 用 $(p_1,p_2)=(X/R,Y'/R)$，雅可比为 $R^{-3}$，分母变成 $(D/R)^2$，正好是上式。全为非负积分。因 $f'=-L/x$，面值成立。

从而

$$
\Omega_w=-\Phi,\qquad
\Omega_{uv}=f'(u)f'(v)+\int_w^1\Phi_{uv}(u,v,t)\,dt=D_w.
\tag{13}
$$

这正给出 [1010.3679v2 (4.150)](https://arxiv.org/pdf/1010.3679v2#page=29) 的齐次方程
$(uv\partial_{uv}+uw\partial_{uw}+vw\partial_{vw}-w\partial_w(1-w)\partial_w)\Omega=0$，最后一项按算子复合解释。反之，若 $Q$ 内的 $C^2$ 函数连续延伸到上述两条一元边界线，且满足 $\Omega_w=-\Phi$ 和此方程，则 $\Omega_{uv}=D_w$。两解的差与 $w$ 无关且 $\partial_{uv}$ 为零，只可能是 $g(u)+h(v)$。由 $\Omega(x,1,1)=\Omega(1,x,1)=A(x)$ 消去差。故原稿所用数据决定唯一函数。

## 2　两条边界线

在 (9) 中代入 $t=-z/(1-z)$，则 $dt/t=dz/z+dz/(1-z)$，$dt/(1-t)=-dz/(1-z)$。递归代入，或先对 (9) 求导可得

$$
A(1-z)=-6\zeta_4-H_{0001}-H_{0011}-H_{1001}-H_{1011},
\quad
\frac{d}{dz}A(1-z)=-\frac{H_{001}+H_{011}}{z(1-z)} .
\tag{14}
$$

没有自变量的 $H$ 均取 $z$。再取 (2) 的 $v=w=1$，以 $q=ab$ 积分，得

$$
\Phi(x,1,1)=\int_0^1\frac{(-\log q)(-\log q-\log x)}{(1-q)(1-xq)}\,dq .
$$

用 $(1-x)/[(1-q)(1-xq)]=1/(1-q)-x/(1-xq)$ 并展开两项，得到

$$
\begin{aligned}
(1-x)\Phi(x,1,1)
&=2\zeta_3-2\operatorname{Li}_3(x)-\log x[\zeta_2-\operatorname{Li}_2(x)]\\
&=2\zeta_2H_1(z)-H_{101}(z).
\end{aligned} \tag{15}
$$

第二式的两边在 $x=1$ 都为零，对 $x$ 求导都是 $[\operatorname{Li}_2(1-x)-2\zeta_2]/x$。这里用 $\operatorname{Li}_2(x)+\operatorname{Li}_2(1-x)=\zeta_2-\log x\log(1-x)$，由微分及 $x\to1$ 得。代入 (10) 即有
$\Omega(1,1,x)=-6\zeta_4-H_{0101}(z)+2\zeta_2 H_{01}(z)$。这和 (9) 分别再现 [1806.01361v2 (4.45)](https://arxiv.org/pdf/1806.01361v2#page=31) 与 [(4.59)](https://arxiv.org/pdf/1806.01361v2#page=34)。

## 3　梯度比较

由 (11)，$\widetilde r(1)=2\zeta_4/3$ 取连续值，且

$$
-2xz\widetilde r'(x)
=\operatorname{Li}_3(z)-\operatorname{Li}_3(1-1/x)-\tfrac12\ell\operatorname{Li}_2(z)-\tfrac1{12}\ell^3 .
\tag{16}
$$

逐项微分 (11) 后，左边减右边等于 $z$ 乘下式，

$$
\zeta_3+\zeta_2\ell-\tfrac12\ell^2\log z+\tfrac16\ell^3
-\operatorname{Li}_3(x)-\operatorname{Li}_3(z)-\operatorname{Li}_3(1-1/x).
$$

利用前述两个二对数反射式可验其导数为零，$x\to1$ 极限为零。这也证明 (11) 的组合在 1 处有实解析延拓。由 $A_3=H_{001}+H_{011}+H_{101}+H_{111}$、$H_1H_{01}=H_{101}+2H_{011}$、$H_1^3=6H_{111}$，得到

$$
xz\frac{d}{dz}\widetilde r(1-z)=H_{001}+H_{011}+\tfrac34H_{101}+\tfrac34H_{111}.
$$

这些小权恒等式从定义求导并在零点比较即可。于是在 $(x,1,1)$ 合并 (14)–(16)，有

$$
xz\frac{d}{dz}E_\star(1-z,1,1)
=\tfrac12(H_{001}+H_{011})+(\tfrac12+\tfrac z4)H_{101}
+\tfrac34 H_{111}+\tfrac{\zeta_2}2 xH_1 .
\tag{17}
$$

把 (6) 的右侧除以 $4u$ 称为 $G_u$，暂只理解为已知实解析函数。可去商按极限取值。由 (15)，$-xzG_u(x,1,1)$ 等于
$[H_1^3/6+2\zeta_2H_1+2A_3-z^2\Phi(x,1,1)]/4$，恰为 (17) 右端。故边界线上 $E_{\star,u}=G_u$。

另一方面，由 (13) 及循环和，

$$
4E_{\star,uv}=D_w-\Phi_u-\Phi_v=4\partial_v G_u .
$$

最后一步在 $P$ 是 (7)，由解析性在 $Q$ 也成立。对 $w$ 的比较同理。故 $E_{\star,u}-G_u$ 与 $v,w$ 无关，已由边界线消去。轮换后得 $E_\star$ 在 $P$ 与 $E$ 梯度完全相同。$P$ 向下封闭，任意两点可经坐标逐项最小值相连，故差为单一常数。

## 4　固定常数，无须指定复支

在 $u=v=w=x$ 线上 $m=-\tfrac12\log x$，$C=(1-3x)/(2x^{3/2})$。从 $x=0$ 到 1，$C$ 从正无穷降到 $-1$，在 $x=1/4$ 过 1。把 (1) 中的 $t^2$ 换成

$$
b(C)=
\begin{cases}
\operatorname{arcosh}^2 C,&C\ge1,\\
-\arccos^2 C,&-1<C<1 .
\end{cases}
$$

此函数在 $C=1$ 附近是 $\sum_{n\ge0} y^n/(2n)!$ 在 $y=0$ 的解析逆，故实解析。$M$ 的积分在 $C>-1$ 中同样解析，因为 $1+2Ce^s+e^{2s}=2e^s(C+\cosh s)>0$，局部可在固定有限积分区间一致展开。由一元恒等原理，(1) 这样续出的对角函数与 $E_\star(x,x,x)$ 的差在 $0<x<1$ 上仍是同一常数。

当 $x\uparrow1$，$m\downarrow0$。对 $s>0$，

$$
0<B_s(s,C)=1+\frac{\sinh s}{C+\cosh s}
\le1+\coth(s/2).
$$

所以 $M=O(m^3)$。其余单变量项趋零，$b(C)\to-\pi^2$，多项式的极限为 $-\pi^4/36=-5\zeta_4/2$。而 (10)–(12) 在 $(1,1,1)$ 给 $3(-6\zeta_4)/4+3(2\zeta_4/3)=-5\zeta_4/2$。差为零，定理中的 (12) 得证。此步骤没有将负判别式代入 Lean 的 `Real.sqrt`。

## 5　原稿和对数加强的范围

对 $Q$，(7)–(8) 的解析延拓和正核已给出 $E_\star$ 所有至少两种坐标出现时的严格符号。置 $h=E_\star-Y^2/8$，用 (13) 得

$$
4h_{uv}=-\Phi_u-\Phi_v+\int_w^1\Phi_{uv}(u,v,t)\,dt.
\tag{18}
$$

因此 $h$ 的这些符号也严格成立。纯导数从 (17) 和

$$
xz\frac{d}{dz}h(1-z,1,1)
=\tfrac12H_{001}+\tfrac14(1+z)H_{101}+\tfrac{\zeta_2}2 xH_1
$$

读出。后一式直接减去 $f(1-z)^2/8$ 的导数即可。除去 $xz$，两式每一阶的 Taylor 系数都严格为正，单独的 $\zeta_2H_1/(2z)$ 已保证严格。对 $F=E_\star,h$，由双混合导数符号，$(-1)^n\partial_u^nF$（$n\ge1$）在 $v,w$ 递增时不增，故在 $Q$ 不小于 $(u,1,1)$ 的对应值。置换得全部纯导数。

对零阶，由 $F_{uv},F_{uw},F_{vw}\ge0$，逐个降低坐标时，当前增量不小于从 $(1,1,1)$ 只降低该坐标的增量。于是
$F\ge\sum_x F(x,1,1)-2F(1,1,1)$。从边界线正级数保留前两阶，线性系数均为 $(1+\zeta_2)/2$，二次系数分别为 $15/32+\zeta_2/8$、$11/32+\zeta_2/8$。$S$ 上 $\sum(1-x)>2$，$\sum(1-x)^2>4/3$。这恢复原稿的两个严格下界，

$$
E_\star>\tfrac{13}8+\tfrac76\zeta_2-\tfrac52\zeta_4,\qquad
h>\tfrac{35}{24}+\tfrac76\zeta_2-\tfrac52\zeta_4>0 .
$$

这里用 $\zeta_2>3/2$、$\zeta_4<11/10$ 即足够。延拓函数在角点负，故不能把整个开立方体上的断言扩展到零阶。$h$ 的强结论只在二圈使用，不能从中归纳全圈振幅。
