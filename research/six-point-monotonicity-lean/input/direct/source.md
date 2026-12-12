# 题面与来源

检索时间为 2026-12-12 UTC。以下式号均按所链接 arXiv 版本。论文中的物理识别、已刊的符号论证、未刊原稿及本端数学证明分别列出。没有发现可直接引用的全圈解决，检索阴性不能排除未索引或未公开的工作。

## 本机快照

下表的仓名相对 `/Users/Reiko/Project/Research`。本端只改动此尝试目录。

| 文件 | 定位与作用 |
| --- | --- |
| [Atlas #38](../../problem.md) | `research-atlas-cache` 的题面提交 `24f1092a125a9e933aeaad91a675bada59158d70`。列出的 $P$、$a$、$Y$、实欧氏支、树级 1 和无额外有限因子均保留。 |
| [Comparator 题面](https://github.com/ACACIA0047/research-atlas-comparator/blob/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/problem/0038-six-point-complete-monotonicity/statement.md) | `research-atlas-comparator` 提交 `72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b`。该目录的 `source/entry.md`、`status.toml`、`review.toml` 均已对照。全圈 `Blocked`，二圈 `Proposed proof`，题面审核指纹 `7759824bfe8d603a`。审核的是题面。`TwoLoop/Challenge.lean` 仍以 `sorry` 占位。 |
| [本机原稿](https://github.com/ACACIA0047/planar-n4-amplitude/blob/affdcbf66813ae772b4474650983a6cde3fa4d64/research/six-point-complete-monotonicity/work/two-loop.md) | `Topic/planar-n4-amplitude` 的 `research/six-point-complete-monotonicity`，所读仓头 `f0025b4e1f427ea012444cb6f6b25a3431650585`。`work/two-loop.md` 最后改动 `affdcbf66813ae772b4474650983a6cde3fa4d64`。另用 `work/two-loop-log.md` 的面消去、`work/physical-ladder.md` 的单级参数化及该单元 `STATUS.md` 的高圈边界。均按未刊候选结果处理。 |
| 复核意见 | `research-discussion/zoo/lean/review/partial-field.md` 中 #38。所读文件 SHA-256 为 `b28494bb97a1571afa743bba1423cbec08b0ea2efd9b634c4fc1c2cbd37e73b0`。该评估指出根式和积分需函数级对接，并提出用双混合导数、光滑延拓和一元下界来核验。 |

## 题面核对

在 Comparator 的 `lean/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity` 下，以下为本机文件的 SHA-256 和 [直接证明](two-loop.md) 中的对应项。

| 声明 | 核对 |
| --- | --- |
| `Definition.lean`，`14fc244db79cf3b7ec6a84e93c22eaea4cfcdfcd2ef5f67a639e5bace6f44fad` | `positiveRegion` 中 $d>0$ 和 $d^2>4p$ 当且仅当 $d>2\sqrt p$。`polylog` 在负轴取从零定常数的实递归积分，正参只用到 $1-x<1$。`normalizationY` 按三个坐标计重。`IsCompletelyMonotoneAtLoop` 要求 `ContDiffOn ℝ ∞` 和三层独立坐标导数，含零阶。 |
| `TwoLoop/Definition.lean`，`604d68e5bcfdad7081ddc02d4385b8d31676e7487b8ed8dcaae85ddc29521bf1` | `ell` 对应 $h_n$，`lFour` 的 $\log(x_+x_-)=2m$ 使 $1/384,1/2,1/8,1/48$ 化成 $1/24,1,1/2,1/6$。`j` 为 $t$，`dilogSum` 为 $-Y$。`remainder` 含 $\pi^4/72$，`coefficient` 再加 $\pi^2Y/12+Y^2/8$，恰得 (1)。 |
| `TwoLoop/Challenge.lean`，`3641081f66e143c757f3bab18196a4b8516668eb2a9f4d152204bce04bf96997` | 定理 `two_loop_complete_monotonicity` 的精确目标是 `IsCompletelyMonotoneAtLoop 2 coefficient`。证明中 (1)、(6)、(7)、(8) 分别解决零、一、二、三种坐标出现的情形，导数阶数任意。 |

## 论文输入与证据等级

* [Dixon–von Hippel–McLeod–Trnka，1611.08325v2，式 (2.9)](https://arxiv.org/pdf/1611.08325v2#page=8) 和 [式 (6.7)–(6.8)](https://arxiv.org/pdf/1611.08325v2#page=34) 给出区域及有限比值约定。[Dixon–Drummond–Henn，1111.1704v2，式 (6.2)–(6.6)](https://arxiv.org/pdf/1111.1704v2#page=25) 给出 BDS 及尖点约定。按 Atlas，$a=g_{\rm YM}^2N_c/(8\pi^2)$，$\gamma_K=4a-4\zeta_2a^2+\cdots$，余项从二圈开始。指数中系数为 $-Y/2$ 和 $R_6^{(2)}+\zeta_2Y/2$，展开指数必须再加 $Y^2/8$。无额外归一化。
* [Goncharov–Spradlin–Vergu–Volovich，1006.5703v2，式 (2)–(6)](https://arxiv.org/pdf/1006.5703v2#page=1) 提供二圈余项。该已刊结果作为从 Comparator 解释回物理振幅的输入。直接证明对 Comparator 自身不需要从场论重建它。[Caron-Huot–He，1112.1060v2，式 (4.12)–(4.14)](https://arxiv.org/pdf/1112.1060v2#page=16) 早已有二圈余项的六边形微分形式，式 (4.14) 有 $1/4$ 的换算。此处不主张首创这种微分形式。
* [Dixon–Drummond–Henn，1104.2787v1，式 (7)–(8)](https://arxiv.org/pdf/1104.2787v1#page=6) 给出标量六边形，式 (26)–(27) 给出其三阶多对数形式。[式 (34)–(38) 后](https://arxiv.org/pdf/1104.2787v1#page=10) 说明另两方向作数值核对。直接证明的引理 2–3 在实参数域内补全恒等式，连同无穷远定常数一步。这里用 $\Phi=\widetilde\Phi_6/\sqrt\Delta$，归一化的 $\widetilde\Phi_6$ 单独不具有所需的标量性质。
* [Drummond–Henn–Trnka，1010.3679v2，式 (4.148)–(4.153)](https://arxiv.org/pdf/1010.3679v2#page=29) 含齐次方程 (4.150)，其 $w=0$ 识别在 (4.152) 后提到数值核对。[Dixon–Drummond–Henn，1111.1704v2，式 (4.1)–(4.2)](https://arxiv.org/pdf/1111.1704v2#page=18) 给出 $\Omega_w^{(2)}=-\Phi$ 和负号积分。该节对额外常数的数值核对不作证明依据。[式 (4.22)–(4.24)](https://arxiv.org/pdf/1111.1704v2#page=20) 给出三个循环项及单变量 $r$。
* [Caron-Huot–Dixon–von Hippel–McLeod–Papathanasiou，1806.01361v2，式 (4.45)](https://arxiv.org/pdf/1806.01361v2#page=31)、[式 (4.59)](https://arxiv.org/pdf/1806.01361v2#page=34) 给出两条边界线。[He–Li–Tang–Yang，2012.13094v3，式 (4.3)–(4.6)、(4.10)](https://arxiv.org/pdf/2012.13094v3#page=20) 给出 Wilson 圈递推。式 (4.2) 一般乘积的印法与二圈专式有出入，采用 (4.10)，详见 [实积分验证](wilson.md)。
* [Henn–Raman，2407.05755v3，§4，式 (26)–(32)](https://arxiv.org/html/2407.05755v3#S4)（[JHEP 04 (2025) 150](https://doi.org/10.1007/JHEP04%282025%29150)）报告一、二圈解析证明。其 $g^2=a/2$，故二圈式 (31) 对应 $4E$。式 (32) 写加号，若 $H_6$ 如文中所述非负，则导出 $\Omega_w^{(2)}\ge0$，与上述原始负号不合。即使改为减号，也要另证各阶不含 $w$ 的导数，原稿和本端均独立处理了这一步。文献的一圈结果只作背景。
* [Raman，2603.28454v1，§3.6，式 (131) 附近](https://arxiv.org/html/2603.28454v1#S3.SS6) 仍将更高圈列为证据。它和上条的式 (26) 都印为 $\Delta<0$，但所述对角区间 $0<x<1/4$ 有 $\Delta=(1-x)^2(1-4x)>0$。Comparator 按 Atlas 使用后者的正判别式条件。延拓后的单纯形结果同时覆盖另一印法的区域。
* [Ditsch–Henn–Raman，2512.18499v3](https://arxiv.org/abs/2512.18499v3) 比本机 `input` 中的 v2 更新。该工作的标量积分约束与逼近方法没有给出本题的全圈归一化振幅定理。

本机带校验和的论文源说明分别在原单元 `work/two-loop/source/README.md` 及 `work/physical-ladder/source/README.md`。本端核查的是可公读的论文与本机题面，未对外发布本机推导。
