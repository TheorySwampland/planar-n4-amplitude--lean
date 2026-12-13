# 六点 MHV 振幅的有限圈完全单调性

## 任务与结果

[Atlas #38](input/atlas.md) 固定 BDS-like 归一化、实欧氏分支和正判别式区域。这里单独处理 Comparator `72201c4` 的两个固定圈数陈述。公共命名空间为 `ResearchAtlas.Atlas0038SixPointCompleteMonotonicity`。

| 范围 | 入口 | 结论 |
| --- | --- | --- |
| 一圈基线 | [原声明](input/OneLoop.lean) · [解答](output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/OneLoop/Solution.lean) | `OneLoop.one_loop_complete_monotonicity`，系数为 $-Y/2$。任意两个不同坐标同时求导时为零 |
| 二圈原题 | [原声明](input/TwoLoop.lean) · [解答](output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Solution.lean) | `TwoLoop.two_loop_complete_monotonicity`，完整类型为 `IsCompletelyMonotoneAtLoop 2 TwoLoop.coefficient`。另证 $E>\pi^4/72$ 和全部非零阶严格符号 |
| 全圈 | [题面范围](input/atlas.md) | 本工程没有证明任意 $L$，也没有以高圈渐近式替代有限阶条件 |

**二圈原题通过默认 Comparator**。[判定摘要](work/verification/two.summary.json)与[完整报告](work/verification/two.report.json.gz)对应证明 `6454472` 和题面 `72201c4`。本机 `sandboxed=false`，使用 Lean 默认内核。一圈与严格加强另有独立的[一圈记录](work/verification/scalar.log)、[主定理和加强记录](work/verification/target.log)及 [47 项传递公理审计](work/verification/audit.log)，均只用三项标准公理。它们未另跑 Comparator。

[进度与核验状态](work/STATE.md) 逐阶段区分单模块编译、独立回放、公理审计和 Comparator。接手前的 211 行实多对数及符号工具、两条声明、三份定义、[原一圈稿](input/one-loop.md)和[旧二圈稿](input/two-loop.md)原样保留。原定名和出处见[原输入说明](input/README.md)。

## 证明入口

二圈从 [GSVV 系数原定义](output/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity/TwoLoop/Definition.lean) 出发。采用 [直接证明修订稿](input/direct/two-loop.md) 的路线，借助角点通量和固定根比的轨线确定六边形恒等式及其常数。无需假设和另一种表示相等。

* [中文公式对照](work/proof.md) · [English proof map](work/proof.en.md) · [修订说明](input/direct/README.md)
* [角点矩形证明](work/flux.md) · [A rectangular proof of the corner flux](work/flux.en.md) · [源码校准](work/calibration.md)
* [任意阶导数的实变量证明](work/derivative.md) · [A real-variable proof for arbitrary orders](work/derivative.en.md)
* [上游复用与适用条件](work/upstream.md) · [第三方依赖和许可](output/vendor/dependency/manifest.json)
* [独立工程](output/README.md) · [核验说明](work/verification/README.md) · [Lean 类型与公理检查](work/verification/Audit.lean)

## 续接

写入限本单元。工程用 elan、Lean 4.37.0-rc1 与锁定 Mathlib。共享机器复用 Lake overrides。当前按协调端指令暂停大批次和整套回放，必要的短编译或验收统一用 `nice -n 12` 和 `LEAN_NUM_THREADS=1`，详见[核验说明](work/verification/README.md)。数值佐证与尚未编译的实验留在 `draft/`。每批只提交本单元成果，保留私有同步机制，不推送。

[解析性补稿](draft/analytic.md)是尚未核验的独立加强。它与草稿目录中的前端探针均不参与两条主定理。

## 旧路径

`input/` 保留读取时的原样，不随路径迁移改写；其中 research-discussion 的 `zoo/lean/` 已撤销，现为 research-task 的 `task/research-swarm/lean/`。记录中的全机锁（`ising.lock`、`analysis.lock`、`proof.lock`）是 2026-12-12 的临时安排，已撤销，编译与核验不再加全机锁。
