# 从 Wilson 圈参数积分独立固定双五边形

[函数识别](identification.md) 用原稿的微分与边界数据重建了 $\Omega$。本篇再证明它等于一个含一圈种子、没有未定项的二重实积分。这使 (12) 的右侧可以直接从 Wilson 圈参数表示复查，包括与 $w$ 无关的二元函数、两条一元函数和权四常数。这里的一圈种子是二圈积分的被积函数。

## 1　物理约定和精确被积函数

采用 [He–Li–Tang–Yang，2012.13094v3，式 (4.3)–(4.6)](https://arxiv.org/pdf/2012.13094v3#page=19) 和 [二圈专式 (4.10)](https://arxiv.org/pdf/2012.13094v3#page=22) 给出的 Wilson 圈积分降阶。一般式 (4.2) 的乘积上限若按字面代入 $L=2$ 会把 $\langle\ell_2 71\rangle,\langle\ell_2 45\rangle$ 与端点分母重复计入。本篇使用 (4.10) 的单桥分母，它直接列出了二圈被积函数和降阶测度。沿用本机 `work/physical-ladder.md` 的六点化约定，以下明确写出二圈时所需的参数代换。

* 旧 $Z_2$ 取在 $Z_1,Z_3$ 的张成空间，旧 $(1,3,4,5,6,7)$ 依次成为新 $(1,2,3,4,5,6)$。代入 (4.3) 的四个比，得到 $(v,u,w,0)$，这里采用 [1806.01361v2，式 (2.8)、(2.23)–(2.24)](https://arxiv.org/pdf/1806.01361v2#page=11) 的六点约定。最终积分关于前两项对称，以下按 $(u,v,w,0)$ 写。
* 共同的桥分母和 $61,34$ 两条外线相同，端点同时取宇称共轭保持偶双五边形。旧 $\langle1457\rangle$ 化为 $\langle1346\rangle=-\langle6134\rangle$，与 [六点式 (2.9)](https://arxiv.org/pdf/1806.01361v2#page=8) 的插入因子差一负号。可显式核对宇称变换的尺度。记 $c_i=\langle i-1,i,i+1,i+2\rangle$（指标模 6）。由 (2.11) 的行列式，取宇称变换后相邻对 $(i,i+1)$ 给原直线乘 $c_i$，两相邻对组成的四括号取补对偶，保留两个尺度。故 (2.9) 的外因子 $\langle1256\rangle\langle2345\rangle\langle6134\rangle$ 取得 $\prod_i c_i$，八个外分母取得 $c_6 c_3\prod_i c_i$，原外因子除以 $c_6 c_3$ 只剩 $\langle6134\rangle$。两端非相邻对变为 (4.10) 的交线。实参数按递增方向取，$d\log(1+y)\,d\log((1+x)/x)$ 给 $-dx\,dy/[x(1+x)(1+y)]$。两负号合并，采用正测度。以下还会从完整积分得到 $\Omega_w=-\Phi$ 和 $\Omega(1,1,1)=-6\zeta_4$，分别独立核对导数和常数的约定。
* 在 (4.5) 取初值第四项 $\rho$，合并两个半步，令 $A_0=(y+\rho)/[x(1+y)],\ B_0=y$，再令 $\alpha=1/(1+A_0),\ \beta=1/(1+B_0)$。第一步的实测度是 $dA_0\,dB_0/(A_0+B_0+A_0B_0+\rho)$。第二步后，令 $r=\alpha\beta,\ d_u=u+(1-u)\alpha,\ d_v=v+(1-v)\beta$，测度为 $d\alpha\,d\beta/[r(1-(1-\rho)r)]$，四个种子参数为
    $$
    U=\frac u{d_u},\qquad V=\frac v{d_v},\qquad W=\frac{wr}{d_ud_v},\qquad Q=1-(1-\rho)r .
    $$

记 $d(x)=\operatorname{Li}_2(1-x)$，$d(0)=\zeta_2$。下文取 $\rho=0$，定义

$$
\begin{aligned}
S_0&=\log U\log V+d(U)+d(V)+d(Q)-d(UQ)-d(VQ),\\
S&=S_0+d(W)-\zeta_2,\qquad
\mathcal W(u,v,w)=\int_{(0,1)^2}\frac{S}{r(1-r)}\,d\alpha\,d\beta .
\end{aligned} \tag{19}
$$

**命题 5**　对 $0<u,v,w\le1$，(19) 严格等于 [式 (10)](identification.md)。以下是这两个显式实函数的独立积分证明。物理解释仍使用已刊的 Wilson 圈降阶，本篇不重新证明从 Minkowski 环动量积分到该参数化的场论步骤。即使单独把 (19) 当定义，命题及它代入 (12) 的等式都成立。

**收敛**　在正紧盒上 $U,V$ 上下有正界，$\log U=O(\alpha)$，$\log V=O(\beta)$。当 $r\downarrow0$，$S_0=O(r)$，由 $d(U)-d(UQ)$ 的中值估计和另一个变量相同的估计可见。$d(W)-\zeta_2=O(r(1+|\log r|))$。在 $r\uparrow1$ 时种子有界。$1/(1-r)$ 在此二维角点可积。这些界对 $0\le\rho\le1$ 一致，因 $1-(1-\rho)r\ge1-r$，可在实参数积分内取软极限。$w$ 到零的连续极限也成立。固定正参数时，对外参求有限阶导数仍有同型界，因为 $d'(x)=\log x/(1-x)$，在零点附近所有正阶 $(x\partial_x)^j d(x)$ 为 $O(x(1+|\log x|))$，在 1 处解析。对 $u,v$ 的导数这些界可一致取至 $w=0$。

## 2　消去二元歧义

微分 (19)，再令 $a=\alpha/d_u,\ b=\beta/d_v$。有
$N=(1-a)(1-b)+u a(1-b)+v b(1-a)=uv(1-r)/(d_ud_v)$，
$da\,db=uv\,d\alpha\,d\beta/(d_ud_v)^2$。故

$$
-\mathcal W_w
=\int_{(0,1)^2}\frac{L(W)}{(1-r)d_ud_v}\,d\alpha\,d\beta
=\Phi(w\mid u,v).
\tag{20}
$$

在 $w=0$，$S=S_0$ 中只有 $\log U\log V$ 同时依赖 $u,v$。从 $u\partial_u\log U=\alpha/d_u$ 和上面同一换元得到

$$
uv\,\mathcal W_{uv}(u,v,0)
=\int\frac{d\alpha\,d\beta}{(1-r)d_ud_v}
=\int\frac{da\,db}{N}
=\lim_{w\downarrow0}uv D_w(u,v,w).
$$

末步由 $wL(wab)\to0$ 和 $-yL'(y)\to1$（$y=wab\to0$）。$0<y<1$ 时 $0<-yL'(y)\le1$，其余项由 [直接证明](two-loop.md) 第 2 节的可积界控制。应用 $\partial_wD_w=-\Phi_{uv}$ 与 (20) 即得 $\mathcal W_{uv}=D_w$。因此 $\mathcal W-\Omega$ 与 $w$ 无关且混合 $uv$ 导数为零。尚需检查 $\mathcal W(u,1,1)$，其中常数也要确定。

## 3　纯边界线

置 $z=1-u,\ \mathcal A(u)=\mathcal W(u,1,1),\ s=z/u$，$T=s\partial_s=-uz\partial_u$。固定 $r$，取 $\alpha\in[r,1]$，$\beta=r/\alpha$，测度为 $dr/[r(1-r)]$ 乘 $d\alpha/\alpha$。此时

$$
S=d(U)-d(U(1-r))+d(W)-\zeta_2,\quad
U=\frac1{1+s\alpha},\qquad W=\frac{(1+s)r}{1+s\alpha}.
$$

所以 $TS=\alpha\partial_\alpha S+zW d'(W)$，$\alpha$ 导数在 $r$ 固定时取。由 (20) 得

$$
T\mathcal A=J_0(u)-z\Phi(u,1,1),\qquad
J_0=\int_0^1\frac{S(1,r)-S(r,r)}{r(1-r)}\,dr,
$$

此处 $S$ 的第二个自变量是 $r$。写 $t=1-r,\ R=1-zt$，分子为

$$
d(u)-d(ut)+d(r)-d(u/R)+d(ut/R)-d(r/R).
$$

**计算 $J_0'$**　对分子求 $u$ 导数，合并同对数项，得

$$
J_0'=\int_0^1\frac{dt}{t(1-t)}
\left[
\frac{\log R}{z}
-\frac{t\log(ut)}{1-ut}
+\frac{t\log t}{R}
+\frac{1-t}{uR}\log\frac{1-t}{R}
\right].
$$

在 $u$ 的任一内部紧区间上，除完 $t(1-t)$ 后为 $O(1+|\log t|+|\log(1-t)|)$。最后一项用 $x=ut/R$，$dx/x=dt/(tR)$，贡献 $-\zeta_2/u$。前三项的积分拆为

$$
\begin{aligned}
&\frac1z\int_0^1\frac{\log R}t\,dt=-\frac{\operatorname{Li}_2(z)}z,\\
&\frac1z\int_0^1\frac{\log R-\log u}{1-t}\,dt=\frac{f(u)}z,\\
&\log u\int_0^1\frac{1/z-1/(1-ut)}{1-t}\,dt=-\frac{\log u\log z}{z},\\
&\int_0^1\frac{\log t}{1-t}\left(\frac1R-\frac1{1-ut}\right)dt
=\frac{\operatorname{Li}_2(z)-\zeta_2}{u}-\frac{\operatorname{Li}_2(u)-\zeta_2}{z}.
\end{aligned}
$$

这里第二行用 $R=u+z(1-t)$，末行把 $1/[(1-t)(1-ct)]$ 作部分分式。由二对数反射式，

$$
J_0'=\frac{f(u)}z+\frac{\operatorname{Li}_2(z)-2\zeta_2}{u}.
$$

第二项正好是 [式 (15)](identification.md) 的 $u$ 导数。因此 $(T\mathcal A)'=f(u)/z$。由光滑性 $T\mathcal A(1)=0$，从 $u=1$ 积回，利用 $f(1-z)=H_{01}(z)+H_{11}(z)$，得到
$T\mathcal A=-H_{001}(z)-H_{011}(z)=TA$，即 [式 (14)](identification.md)。一元歧义只剩常数。

## 4　角点

当 $u=v=w=1$，种子简化成 $-2\operatorname{Li}_2(r)-\log r\log(1-r)$。令 $\zeta(a,b)=\sum_{n>m>0}n^{-a}m^{-b}$。按 $r$ 积分，

$$
\begin{aligned}
\int_0^1\frac{(-\log r)\operatorname{Li}_2(r)}{r(1-r)}\,dr
&=\sum_{n\ge m>0}\frac1{n^2m^2}=\tfrac12(\zeta_2^2+\zeta_4),\\
\int_0^1\frac{\log^2r\,[-\log(1-r)]}{r(1-r)}\,dr
&=2\zeta_4+2\zeta(3,1).
\end{aligned}
$$

级数非负，换序合法。$\zeta(3,1)=\zeta_4/4$ 可由两个展开立即得到。乘开双和，$\zeta_2^2=2\zeta(2,2)+\zeta_4$。把 $H_{01}(1)^2$ 的两个有序积分按四点先后顺序交错，6 种中 2 种给 $0101$，4 种给 $0011$，故 $\zeta_2^2=2\zeta(2,2)+4\zeta(3,1)$。这里 $H_{0101}(1),H_{0011}(1)$ 的级数直接由 $1/(1-t)$ 的几何展开得到。由 $\zeta_2^2=5\zeta_4/2$，

$$
\mathcal W(1,1,1)=-(\zeta_2^2+\zeta_4)-(2\zeta_4+2\zeta(3,1))=-6\zeta_4.
$$

所以 $\mathcal A=A$，对称性和第 2 节消去全部差异，命题 5 得证。全程未把 $w=0$ 的 Mellin–Barnes 数值核对提升为前提。
