# 从 Comparator 实根式直接证明二圈完全单调性

**定理 1（题面和严格加强）**　令 $E$ 为 [Comparator `TwoLoop.coefficient`](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Definition.lean)。在

$$
P=\{u,v,w>0\mid 1-u-v-w>2\sqrt{uvw}\}
$$

上 $E$ 实解析，且

$$
E>\frac{\pi^4}{72},\qquad
(-1)^{i+j+k}\partial_u^i\partial_v^j\partial_w^k E>0
\quad(i+j+k>0).
$$

这包含 [`two_loop_complete_monotonicity`](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Challenge.lean) 的光滑性和全部量词。按 [Atlas 的耦合与归一化](../../problem.md)，以 GSVV 给出的二圈 BDS 余项为物理输入，$E$ 正是 $\mathcal E^{(2)}$。这里给出数学证明，未作 Lean 实施。与原稿双五边形公式的函数级对应另见 [恒等式](identification.md)。证明定理 1 本身只需本篇。

**方法**　先对 GSVV 的 $L_4$ 做一次分部积分。由此直接看出值的符号。对根比取固定值，只沿一条曲线比较导数和端值，就能证明所需的六边形恒等式。再用同一条一阶方程消去混合导数里不定号的 $\log(v/w)$。整个证明留在 $P$ 和辅助正参数积分内，不用双五边形的微分方程、符号唯一性、超出 $P$ 的根式分支或数值拟合。

## 1　重写题面

记 $p=uvw$，$d=1-u-v-w$，$\delta=\sqrt{d^2-4p}$，$C=d/(2\sqrt p)=\cosh t$，$t>0$。下文 $\sum_x$ 遍历有重数的三个坐标，$(x,y,z)$ 为 $(u,v,w)$ 的循环置换。置

$$
m_x=\log(x/\sqrt p),\qquad x_+=-e^{m_x-t},\quad x_-=-e^{m_x+t}.
$$

这里 $x_\pm$ 已乘上坐标 $x$，分别对应 `x * xp` 和 `x * xm`。$\delta=2\sqrt p\sinh t$。两根及倒数均为负，所有实多对数都在 $(-\infty,1)$。用 [共同定义](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/Definition.lean) 的递归积分，从 $\operatorname{Li}_1(s)=-\log(1-s)$ 起逐阶得到实解析性和 $\operatorname{Li}_n'(s)=\operatorname{Li}_{n-1}(s)/s$（$n\ge2,\ s<1,\ s\ne0$）。零点的可去商由 $\operatorname{Li}_{n-1}(s)=s+O(s^2)$ 的收敛幂级数给出，单点赋值不影响积分。连续延拓给出 $\operatorname{Li}_n'(0)=1$（$n\ge1$）。求导并在 $x=1$ 定常数得

$$
f(x)=\operatorname{Li}_2(1-x)+\tfrac12\log^2x
=-\operatorname{Li}_2(1-1/x),\qquad f'(x)=\frac{\log x}{x(1-x)}\quad(x>0,\ x\ne1).
$$

函数等式对 $x=1$ 也成立，导数的连续延拓值为 $f'(1)=-1$。两处导数值都按极限理解，不能在零分母处直接套用 Lean 的除法。于是 $Y=\sum_x f(x)$，余项内的负平方与 $Y^2/8$ 完全抵消。以下写 $\zeta_2=\pi^2/6$。

记 $h_n(b)=\ell_n(-e^b)$，其中 $\ell_n$ 就是 `ell`。有 $h_n'=h_{n-1}$（$n\ge2$），$h_1(b)=b/2-\log(1+e^b)$，$h_n(-b)=(-1)^{n+1}h_n(b)$。对 $r_\pm=e^{\mp t}/\sqrt p$，$p r^2=dr-1$ 给出

$$
\prod_x(1+xr)=(1-u)(1-v)(1-w)r^2.
$$

故 $J=\sum_x[h_1(m_x-t)-h_1(m_x+t)]=-3t+\log(r_-^2/r_+^2)=t$。这个恒等式只在所选分支使用。

固定 $C>1$，定义

$$
B(m,C)=\log(1+2Ce^m+e^{2m}),\qquad
M(m,C)=\frac16\int_0^m s^3 B_s(s,C)\,ds.
$$

写 $S_n=h_n(m-t)+h_n(m+t)$。题面的 `lFour` 展开成
$m^4/24+S_4-mS_3+m^2 S_2/2-m^3 S_1/6$。其 $m$ 导数等于 $m^3(1-S_1')/6=m^3 B_m/6$，在 $m=0$ 值为零。因此它等于 $M$。又

$$
B(m_x,C)=\log\frac{(1-y)(1-z)}{yz},\qquad B_C(s,C)=\frac{1}{C+\cosh s}.
$$

于是得到精确值式

$$
E=\sum_x\left[M(m_x,C)-\tfrac12\operatorname{Li}_4(1-1/x)+\tfrac{\zeta_2}2 f(x)\right]
+\frac{t^4}{24}+\frac{\pi^2t^2}{12}+\frac{\pi^4}{72}. \tag{1}
$$

$B_s>0$。即使 $m<0$，积分方向和 $s^3$ 也同时为负，故 $M\ge0$。负实参的 $\operatorname{Li}_n$ 从递归积分可知严格为负。这就证明了零阶和光滑性。

## 2　六边形核与角点通量

写 $L(s)=-\log s/(1-s)$，$L(1)=1$。用下列积分定义暂时区分首坐标的函数

$$
\begin{aligned}
N&=(1-a)(1-b)+v a(1-b)+w b(1-a),\\
F&=\frac{L(uab)}{N},\qquad
\Phi(u\mid v,w)=\int_0^1\int_0^1 F\,da\,db .
\end{aligned} \tag{2}
$$

这是本机原稿的六边形核，将原稿 $K$ 的参数指定为 $u$，再作 $X=a/(1-a),\,Y'=b/(1-b)$ 即得。也可把 (2) 当作纯数学定义。它在整个正卦限有限且实解析，全部独立混合导数严格交错。事实上

$$
L(s)=\int_0^1\frac{dc}{1-c+cs},\qquad N\ge\min(1,v,w)(1-ab).
$$

在任意正紧盒上 $F\le K(1+|\log a|+|\log b|)/(1-ab)$，右端可积，例如 $1-ab\ge\sqrt{(1-a)(1-b)}$。对三重积分的两个仿射分母求任意固定阶导数，新出现的每个比值都由相应坐标的倒数控制，且严格为正。支配收敛给出逐阶求导。以小于各中心坐标一半的相对增量展开两个几何级数，也给出局部绝对收敛的幂级数。

考虑向量场

$$
V=u(v-w)\partial_u-v(1-v)\partial_v+w(1-w)\partial_w .
$$

**引理 2**　在正卦限上有

$$
(V+v-w)\Phi(u\mid v,w)=L(u)\log(v/w). \tag{3}
$$

直接微分得
$(V+v-w)F=\partial_a(vaF)-\partial_b(wbF)$。在 $a+b\le2-\epsilon$ 的正方形部分积分。对下边和左边，可先截去 $a,b<\eta$ 再令 $\eta\downarrow0$，相应通量为 $O(\eta(1+|\log\eta|))$。在 $a=1$ 和 $b=1$ 的外向通量依次是 $L(ub)/(1-b)$ 和 $-L(ua)/(1-a)$，均积至 $1-\epsilon$，精确抵消。余下斜边令 $a=1-\epsilon r,\ b=1-\epsilon(1-r)$，其通量趋于

$$
\lim_{\epsilon\downarrow0}\int_0^1\epsilon(va-wb)F\,dr
=L(u)\int_0^1 \frac{v-w}{v(1-r)+wr}\,dr=L(u)\log(v/w).
$$

这里 $N/\epsilon$ 一致趋于严格正的线性函数，左端的体积分由前述可积界控制。$v=w$ 时两端都是零。漏掉这个角点会改变后面的混合导数。

## 3　固定根比的识别

置 $I(m,C)=\int_0^m s^2/(C+\cosh s)\,ds$，$I_\infty(C)=I(+\infty,C)$。先记录

$$
\sinh t\, I_\infty(\cosh t)=\frac{t^3+\pi^2t}{3}. \tag{4}
$$

令 $g(s)=1/(1+e^s)$，则 $\sinh t/(\cosh t+\cosh s)=g(s-t)-g(s+t)$。平移两项的积分变量，用 $g(-s)=1-g(s)$，得到 $t^3/3+4t\int_0^\infty s g(s)\,ds$。最后的积分为 $\sum_{n\ge1}(-1)^{n-1}/n^2=\pi^2/12$，逐项积分的绝对值和有限。

**引理 3**　在 $P$ 上有

$$
2\sqrt p\,\Phi(u\mid v,w)
=I_\infty(C)-I(m_u,C)-I(m_v,C)-I(m_w,C). \tag{5}
$$

特别地，在 $P$ 上可把任一坐标放入 (2) 的首槽，以下简记为 $\Phi$。这是 [Dixon–Drummond–Henn 1104.2787v1](https://arxiv.org/pdf/1104.2787v1#page=9) 式 (26) 所需的实积分恒等式，下面直接证明。

沿 $V$ 有

$$
V\log\sqrt p=v-w,\quad VC=0,\quad
Vm_u=0,\quad Vm_v=-(1-w),\quad Vm_w=1-v .
$$

又 $C+\cosh m_x=(1-y)(1-z)/(2\sqrt p)$。故 (5) 右端的 $V$ 导数为

$$
2\sqrt p\,\frac{m_v^2-m_w^2}{1-u}
=2\sqrt p\,L(u)\log(v/w),
$$

恰是 (3) 给出的左端导数。要排除一切积分常数，取过初始点的正向轨线，参数为 $\lambda\ge0$，

$$
\frac{v}{1-v}=\frac{v_0}{1-v_0}e^{-\lambda},\qquad
\frac{w}{1-w}=\frac{w_0}{1-w_0}e^\lambda,\qquad
u=u_0\frac{(1-v)(1-w)}{(1-v_0)(1-w_0)} .
$$

其速度为 $V$，且 $C$ 保持大于 1，故全程在 $P$。当 $\lambda\to\infty$，$u,v,1-w$ 均与 $e^{-\lambda}$ 同阶，$w\to1$。此时 $m_w\to+\infty$，$m_u+m_v=-\log w\to0$，后二者有界，故由 $I$ 的奇性，(5) 右端趋于零。

左端也趋于零。具体地，$w\ge1/2$ 时 $N\ge(1-a)/2$，且 $v<1$ 给出 $N\ge v(1-b)$。取几何平均并用 $L(uab)\le K(1+|\log u|+|\log a|+|\log b|)$，得
$\Phi=O(v^{-1/2}(1+|\log u|))$。乘 $\sqrt p$ 后趋于零。这证明了 (5)，只用一条轨线，无需求解三个独立方向的方程。

## 4　梯度与符号

对 $M$ 分部积分后微分，有

$$
d M=\frac{m^3}{6}\,d B(m,C)-\tfrac12 I(m,C)\,dC .
$$

由 (4)，(1) 末尾多项式的微分是 $I_\infty\,dC/2$。用 (5) 合并全部 $dC$ 项，得到 $\sqrt p\,\Phi\,dC$。再用
$\partial_u C=-(1+u-v-w)/(4u\sqrt p)$ 与
$m_v^3+m_w^3=-\log u\,(\log^2u+3\log^2(v/w))/4$，有

$$
\boxed{
4uE_u=
\frac{\log u\,[\log^2u/6+\tfrac12\log^2(v/w)+2\zeta_2]
+2\operatorname{Li}_3(1-1/u)}{1-u}
-(1+u-v-w)\Phi .} \tag{6}
$$

**纯导数**　固定 $v,w$。$-4E_u$ 中的六边形部分是 $[1+(1-v-w)/u]\Phi$，在 $P$ 中对 $u$ 的每阶导数都严格交错。其余部分也有正确符号。令 $z=1-u$，$A_n(z)=-\operatorname{Li}_n(-z/(1-z))$，则 $A_1=-\log(1-z)$，$A_n'=A_{n-1}/[z(1-z)]$（$n\ge2$），$A_n(0)=0$。从 $A_1$ 的级数逐项积分归纳，所有 $A_n$ 在 $0<z<1$ 有非负系数幂级数且无常数项。因此

$$
\frac{A_1[A_1^2/6+\tfrac12\log^2(v/w)+2\zeta_2]+2A_3}{z(1-z)}
$$

也有非负系数幂级数。对 $z$ 求导即对 $u$ 作带符号的求导。置换即得所有纯导数。

**混合导数**　对 (6) 再取 $v\partial_v$ 得

$$
4uvE_{uv}=-L(u)\log(v/w)+v\Phi-v(1+u-v-w)\Phi_v .
$$

用 (3) 消去对数项，整理得

$$
\boxed{
4E_{uv}=-\Phi_u-\Phi_v+
\frac{w}{uv}\big[\Phi+u\Phi_u+v\Phi_v-(1-w)\Phi_w\big].} \tag{7}
$$

现在以 $w$ 为 (2) 首槽，写 $N=(1-a)(1-b)+u a(1-b)+v b(1-a)$。则

$$
\Phi+u\Phi_u+v\Phi_v=\int_{(0,1)^2}
\frac{(1-a)(1-b)L(wab)}{N^2}\,da\,db .
$$

固定 $0<w<1$ 时，(7) 每个合并后的项均对 $(u,v)$ 完全单调，乘积由 Leibniz 法则处理。$-\Phi_u$ 一项已给出严格性。这覆盖恰好两个非零指标。

**三元项**　回到首槽为 $u$ 的 (2)。在同一个截角正方形上令 $Q=abL(uab)/N^2$。由
$(1-a)N_a+(1-b)N_b=-N-(1-v-w)(1-a)(1-b)$，展开得

$$
\partial_a[(1-a)Q]+\partial_b[(1-b)Q]
=-(1+u\partial_u)(F_v+F_w)+(1-v-w)F_{vw}.
$$

合并后的散度由第 2 节的界可积，四条直边的通量都为零。斜边给出
$\displaystyle L(u)\int_0^1 [v(1-r)+wr]^{-2}\,dr=L(u)/(vw)$。故对 (6) 取 $\partial_v\partial_w$ 得

$$
\begin{aligned}
4uE_{uvw}
&=\frac{L(u)}{vw}+\Phi_v+\Phi_w-(1+u-v-w)\Phi_{vw}\\
&=-u(\Phi_{uv}+\Phi_{uw}+\Phi_{vw}).
\end{aligned} \tag{8}
$$

六边形核的严格符号给出所有三元项。对 $i,j,k$ 无阶数上界。$P$ 为开集，上述等式在每个点的整个邻域成立，故通常偏导就是 `mixedPartial` 先 $w$ 再 $v$ 再 $u$ 所取的导数。再用 $(-1)^{2+i+j+k}=(-1)^{i+j+k}$ 即得定理 1。

## 证明范围

(1) 和 (6) 的根式部分直接取自 [Goncharov–Spradlin–Vergu–Volovich 1006.5703v2，式 (2)–(6)](https://arxiv.org/pdf/1006.5703v2#page=1) 的 Comparator 版本。(2) 的原型和 (5) 的多对数形式见 [1104.2787v1，式 (7)–(8)、(23)–(27)、(34)–(38)](https://arxiv.org/pdf/1104.2787v1#page=6)。原稿已有 (7) 所用正核及 (8) 的振幅三重导数公式。这里从给定根式推出这些公式，证明了参数恒等式及常数，无需接受原稿中任何待核实的双五边形结论。关于论文版本、物理输入和原稿分工见 [来源核对](source.md)。
