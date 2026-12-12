# 二圈证明对照

[English](proof.en.md) · [直接证明](../input/direct/two-loop.md) · [原题](../input/TwoLoop.lean) · [解答](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Solution.lean)

## 结论

以下用 $E$ 代表 `TwoLoop.coefficient`。在原题的开区域

$$
P=\{(u,v,w)\mid u,v,w>0,\ u+v+w<1,\ (1-u-v-w)^2>4uvw\}
$$

上，`coefficient_smooth` 给出 $C^\infty$，`coefficient_gt` 给出 $E>\pi^4/72$。`strict_mixed` 给出

$$
(-1)^{i+j+k}\partial_u^i\partial_v^j\partial_w^k E>0
\qquad(i,j,k\in\mathbb N,\ i+j+k>0).
$$

`two_loop_complete_monotonicity` 采用原题的非严格符号、$2+i+j+k$ 次幂和含零阶的完整量词。偏导先取 $w$，再取 $v$，最后取 $u$。坐标相等时仍逐槽计入。没有额外的参数表示、公理、积分常数或归一化因子。

[一圈](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/OneLoop/Solution.lean)单独证明 $-Y/2$ 的结论。接手时已有的 `Polylog.lean` 和 `Sign.lean` 只含共用工具。一圈的混合导数在至少两个指标非零时等于零。二圈的证明不调用一圈主定理。任意 $L$ 的全圈命题仍超出本单元。

## 公式索引

记 $\rho=\sqrt{uvw}$，$C=(1-u-v-w)/(2\rho)$，$t=\operatorname{arcosh}C$，$m_x=\log(x/\rho)$。对应 Lean 名称为 `rho`、`chi`、`Real.arcosh`、`mu`。下列文件在 [TwoLoop](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/) 下，行号指直接证明稿 `8ccffb30`。私有引理用源码名定位。

| 原稿 | 文件与引理 | 实际覆盖 |
| --- | --- | --- |
| §1，23–34 行 | [Region](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Region.lean) 的 `Reg.chi_gt`、`reg_of_chi_gt`、`Reg.cosh_mu`、`isOpen_positiveRegion` | 原域与 $C>1$ 的双向变换，三条独立坐标的开邻域 |
| §1，29–36 行 | [ScalarBase](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/ScalarBase.lean) 的 `polylog_hasDerivAt_zero`、`yTerm_hasDerivAt_one`、`polylog_two_add_div_sub_one`、`yTerm_eq_neg_polylog` | 实分支的 Landen 恒等式与两个可去点。$x=1$ 的导数为 $-1$，多对数在 0 的导数为 1 |
| §1，37–45 行 | [RootBranch](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/RootBranch.lean) 的 `Reg.root_pair`、`Reg.j_eq` | 题面的两根代入后为 $-e^{m_x\mp t}$，固定实支上 $J=t$ |
| (1)，47–67 行 | [Mass](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Mass.lean) 的 `mass_zero`、`mass_integral`、`mass_nonneg`，[Root](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Root.lean) 的 `coefficient_eq`、`coefficient_smooth`，[RootSign](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/RootSign.lean) 的 `coefficient_gt` | 有向积分允许负的 $m$。两个平方完全抵消，保留 $\pi^4/72$ |
| (2)，71–88 行 | [Bound](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Bound.lean) 的 `major_integrable`、`phi_bound`，[KernelBound](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/KernelBound.lean) 的 `jetTerm_integrable`、`extra_zero`，[Kernel](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Kernel.lean) 的 `Kernel.value_deriv`、`jet_hasDerivAt` | 核按第一坐标 $0<u<1$、$v,w>0$ 建立逐阶支配和 Fréchet 导数。覆盖 $P$ 及其置换 |
| (3)，90–109 行 | [Density](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Density.lean) 的 `densityA_divergence`，[Average](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Average.lean) 的 `integral_densityA`，[Flux](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Flux.lean) 的 `fluxA`，[Identification](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Identification.lean) 的 `transport` | 在 $P$ 上得到 $(V+v-w)\Phi=L(u)\log(v/w)$ |
| (4)，113–119 行 | [MomentFermi](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/MomentFermi.lean) 的 `Fermi.first_moment`，[Moment](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Moment.lean) 的 `moment_tendsto`、`fullMoment_eq` | 先平移有限区间，再取极限。Fermi 一阶矩为 $\pi^2/12$ |
| (5)，121–155 行 | [FlowPath](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/FlowPath.lean) 的 `Trajectory.exists_of_pos`、`chi_eq`、`mu_eq`、`limMuV`、`limMuW`，[Flow](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Flow.lean) 的 `phi_identification_of_flow`，[Identification](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Identification.lean) 的 `phi_identification`、`phi_rotate`、`jet_rotate` | 轨线上两侧之差为常数。极限 $u,v\to0,\ w\to1$ 定出常数。`phi_identification` 唯一的实质前提为点在 $P$ 内 |
| (6)，159–175 行 | `mass_hasDerivAt`，[GradientCoordinate](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/GradientCoordinate.lean) 的 `Reg.chi_deriv`、`Reg.mu_cube`，[Gradient](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Gradient.lean) 的 `gradient_moment`、`gradient_of_identification`，[Partial](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Partial.lean) 的 `coefficient_gradient` | 在邻域上求导，随后才代入已证的 (5)。最终梯度没有表示等式假设 |
| 纯导数，177–183 行 | [ScalarSlope](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/ScalarSlope.lean) 的 `signed_dslope_endpoint`，[Scalar](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Scalar.lean) 的 `signed_scalarTerm`，[Support](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Support.lean) 的 `pure_sign` | 一元项由 Taylor 余项和端点连续性处理 |
| (7)，185–206 行 | `step_vu_raw`、`step_vu`、`pair_sign` | 先利用 (3) 消去对数，再把 $w$ 换入首槽。对 $u,v$ 求任意阶偏导，保持 $w$ 固定 |
| (8)，208–227 行 | `densityB_divergence`、`integral_densityB`、`fluxB`、`cross_flux`、`step_wvu`、`triple_sign` | 对含对数的未消元表达式再求 $w$ 导数。第二个角通量抵消对数贡献 |
| 定理 1 | [Order](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Order.lean) 的 `steps_axisWord`，[Commute](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Commute.lean) 的 `steps_perm`，[Classify](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Classify.lean) 的 `strict_mixed_of_three`，[Solution](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Solution.lean) 的 `strict_mixed`、`two_loop_complete_monotonicity` | 三个指标各分零和正两类。对任意阶，按坐标重数换序后提取所需的一个、两个或三个偏导 |

## 三个实现细节

**角点。** [可直接用于稿件的矩形证明](flux.md)给出完整估计与迹积分。 [FluxField](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/FluxField.lean) 令 $x=1-a$、$y=1-b$、$D=wx+vy$。从两次散度的向量场分别减去
$$
L(u)\frac{(v,-w)}{D},\qquad L(u)\frac{(x,y)}{D^2}.
$$
这两个场在开正方形上的散度为零。[FluxBound](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/FluxBound.lean) 和 [FluxTrace](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/FluxTrace.lean) 给出减法后各边的可积支配与极限。[Rectangle](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Rectangle.lean) 在 $[\varepsilon,1-\varepsilon]^2$ 用矩形散度定理，只对合并后的体积分取极限。第一组上边和右边的极限相消，第二组两边均为零。两条下端边合计分别为 $L(u)\log(v/w)$ 和 $L(u)/(vw)$。当 $v=w$ 时也无需取商的极限。

**严格性。** [任意阶导数证明](derivative.md)列出两种核的全部带符号偏导和支配界。 [KernelSlope](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/KernelSlope.lean) 记 $S_n(s)=(-1)^n L^{(n)}(s)$，$L(s)=\operatorname{dslope}(\log,1)(s)$。在 $0<s<1$ 上有
$$
(1-s)S_{n+1}(s)+(n+1)S_n(s)=n!/s^{n+1}.
$$
已有 `signed_log_slope` 给出弱符号。如果 $S_n$ 在区间内部为零，局部极小值条件会令 $S_{n+1}=0$，与递推矛盾。[KernelPositive](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/KernelPositive.lean) 由此证明 `jet_pos` 和 `extra_pos`。`jet` 已吸收每次偏导的负号，`extra` 对应 $(1-a)(1-b)L(uab)/N^2$。

**一元项。** 取 $g_n(x)=\operatorname{Li}_n(1-x^{-1})$，则 $g_1=\log$，$g_{n+1}'(x)=x^{-1}\operatorname{dslope}(g_n,1)(x)$。在 $x<y<1$ 上用 Taylor 定理再令 $y\uparrow1$，只需 $g_n$ 在 1 处连续。这避开了在 $|1-1/x|\ge1$ 求幂级数。最后 [Alternating](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Alternating.lean) 的逐阶乘法法则保留允许继续求导的坐标集，因而不会误用 $1-w$ 的高阶符号。

## 使用边界

输入是固定的 GSVV 根式及其 BDS-like 归一化。场论对该系数的物理识别、[原稿的双五边形对应](../input/direct/identification.md)、[Wilson 圈降阶](../input/direct/wilson.md)、判别式非正区的解析延拓和三圈以上结论均不进入上述 Lean 结论。引用时请把原题的光滑性与辅助核在更大区域上的解析性分开。具体版本、许可和核验入口见 [工程说明](../output/README.md)。
