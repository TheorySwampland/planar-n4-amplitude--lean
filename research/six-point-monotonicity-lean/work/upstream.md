# 上游检索与复用

## 范围

2026-12-12 UTC。题面固定在 [Comparator `72201c4`](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity)。对照本机评审 `review/six-point-update.md`、`review/upstream.md` 与 `screen/{field,upstream}.md`，复查本机题录索引、公开仓 HEAD、原文件及锁定依赖。沿用原单元的 `Polylog.lean` 和 `Sign.lean`，二者的接手前 SHA-256 见 [输入记录](verification/input.sha256)。

* [OpenAI 的数学库](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean) 固定在 `231fff3d`，Lean 4.34.1。查阅 `CONTENTS.md`、`formalization.yaml` 和模块索引。未命中题面要求的六点二圈系数及所有混合导数符号。
* [Anthropic 的公开项目表](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/README.md) 固定在 `6bb031d7`，六项使用各自工具链。目录和陈述未命中本题。高圈符号数据无法固定归一化后的函数值。
* [Google DeepMind formal-papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) 固定在 `6fbdced1`。复核本机的[公开目录](https://google-deepmind.github.io/formal-papers/data/catalog/opensource.json)快照，共 24,807 条记录，SHA-256 为 `9f8288bb507473d32736367b105bdf1bc7916148b3a0947ced42a9aaeee74cec`。查找 `1006.5703`、`1104.2787`、`1111.1704`、`1611.08325`、`2407.05755`、`2512.18499` 及六点振幅、六边形积分、完全单调性、多对数等词。另比对 [AlphaProof Nexus](https://github.com/google-deepmind/alphaproof-nexus-results/tree/0647711a71183c1ea492ad60860776617ce1ea88)。没有定位到整题证明，PaperLib 有可复用的局部证明。

检索阴性只说明这些入口没有找到直接覆盖。改名、未索引工作及等价的其它陈述可能遗漏。没有据此主张数学首创。低圈文献、分支及符号的争议见[稿件的题面与来源](../input/direct/source.md)。

## 实际移植

四份原始 Lean 源的 SHA-256 已用固定提交的原文件复核。下面三个本地模块含按题面改写的证明。原始依赖均为 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，Apache-2.0。最终工程单独依赖 Mathlib 锁链，不要求安装下列三个大库。

| 本地证明 | 上游声明与前提 | 适配范围 |
| --- | --- | --- |
| [ScalarBase](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/ScalarBase.lean) 的 `polylog_two_add_div_sub_one` | [Lean-DLMF `Real.dilog_add_dilog_div_sub_one`](https://github.com/bjbraams/lean-DLMF/blob/6f0bc49410a9759d879c784235b5f5af2c80f52a/DLMF/Polylog/Dilog.lean#L125-L158)，$x<1$ | 保留 Landen 恒等式的求导定常数法。使用题面实积分和本地 `polylog_hasDerivAt`，在零点单独约去相等的导数。[来源与许可](../output/vendor/dlmf/ORIGIN) |
| [MomentFermi](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/MomentFermi.lean) 的 `Fermi.first_moment` | [PaperLib `Real.integral_pow_div_exp_add_one`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/SpecialFunctions/FermiDiracMoments.lean#L288-L310)，$r\ge1,c>0$ | 取 $r=c=1$，保留两项 Bose 积分的差。用 Mathlib 的 `hasSum_zeta_two`，从非零 Bochner 积分值推出可积性，不引入一般 Bernoulli 公式和额外特函依赖。[来源与许可](../output/vendor/moment/ORIGIN) |
| [Commute](../output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Commute.lean) 的 `steps_perm`、`step_comm` | [PaperLib `ContDiffAt.iterDirectionalDeriv_perm`](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/Calculus/HigherPartialDeriv.lean#L171-L205) 要求与词长相应的光滑性。[Tau Ceti `fderiv_fderiv_apply_comm`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Calculus/SecondDerivative.lean#L370-L379) 在实数上用 $C^2$ | 沿用排列归纳和相邻换序，专门处理正域上的三个负坐标方向。由全域内的 $C^\infty$ 提供每一步所需的有限阶正则性。Tau Ceti 的版本取自 PaperLib 原锁。[来源与许可](../output/vendor/commute/ORIGIN) |

审计对象是最终实际编译的本地声明及其传递依赖。未对三个上游仓库的整棵依赖树作独立认证。外部库中无关的占位内容没有进入本工程。

## 直接引用

* [Mathlib 参数积分](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Calculus/ParametricIntegral.lean) 的 `hasFDerivAt_integral_of_dominated_of_fderiv_le` 用在三维参数上。`Kernel.value_deriv` 逐项提供可测性、基点可积性、导数的可积支配及邻域上的可微性。
* [矩形散度定理](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean#L483-L494) 与 [支配收敛](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean) 处理截断矩形和四条边的极限。`integral_divergence_box` 的体积分前提只涉及散度之和。
* [实反双曲余弦](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Arcosh.lean)、[sigmoid](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/SpecialFunctions/Sigmoid.lean)、[Taylor 余项](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Calculus/Taylor.lean)、[二阶导数对称性](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Calculus/FDeriv/Symmetric.lean)及 [Basel 和](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/ZetaValues.lean#L448)均由锁定 Mathlib 提供。版本和许可原件见 [依赖清单](../output/vendor/dependency/manifest.json)。

## 其它候选

| 候选 | 限制 |
| --- | --- |
| [PaperLib RealPolylog](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/SpecialFunctions/RealPolylog.lean#L271-L285)、[Meta ATLAS](https://github.com/facebookresearch/atlas-lean/blob/21202fb81c1586be10ebe395b84d929ed3101cd8/MathlibExt/Analysis/SpecialFunctions/Dilog.lean#L196) | 相应导数要求 $\lvert z\rvert<1$。题面负实参可以小于 $-1$。Meta 的模块只读声明，没有移植代码。 |
| [LeanPolyLog](https://github.com/yuanzhu-lab/PolylogLean/blob/712896e2d996ae79aa35d9db179ece7b15caf50e/LeanPolyLog/Defs.lean#L26-L34) | Lean 4.35.0-rc3。定义使用级数，收敛范围不足以给出负实射线上的题面原函数。 |
| [Tau Ceti Holomorphy](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/SpecialFunctions/Polylogarithm/Holomorphy.lean#L117-L132) | 含复割平面解析性，实轴导数结论还须与从零积分的实函数对齐。该版本与本工程使用相同 Lean，但 Mathlib 为 `9a422c5b`。 |
| [Tau Ceti Stieltjes](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/Analysis/CompletelyMonotone/Stieltjes/CompletelyMonotone.lean#L212) 和 [PaperLib 的完全单调性模块](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CompletelyMonotone) | 一元 Stieltjes 变换、谐均核等现成结论没有同时给出这里三个参数的导数、辅助核与角通量。 |
| [OpenAI FlowMixedPartials](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Flow/FlowMixedPartials.lean#L41) | 要求函数在整个乘积空间上光滑，且所述对象为一对导数。本题只在 $P$ 上有相应正则性，需要处理任意有限词。 |
