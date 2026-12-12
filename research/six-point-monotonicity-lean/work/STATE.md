# 六点振幅形式化进度

## 口径

本单元接续点为 `88c6271`，原始研究仓头为 `f0025b4`。接续前的 `Polylog.lean` 与 `Sign.lean` 共 211 行，已经给出实分支微分、光滑性及一元符号工具。当时尚无一圈或二圈主定理。新增行数只计接续后保留的 Lean 证明源码，包括必要适配，不计题面、输入和核验脚本。

## 2026-12-12 UTC

* 02:41 开始。核对 Comparator `72201c4` 的原定义、两条原声明和 [直接证明](../input/direct/two-loop.md) 的后续修订。依赖为 Lean 4.37.0-rc1 与 Mathlib `31ce06ea`。按 [单线程入口](check) 复用共享缓存并串行编译模块。账户由多项研究共用，进度按本单元源码和核验结果统计。
* 02:51 第一批净增 713 行。`Basic`、`Region`、`Bound`、`ScalarBase`、`MomentFermi`、`Moment` 已分别生成 olean。证明了正判别式域上的坐标等式、六边形可积界与沿轨线所需的上界、二对数 Landen 恒等式、式 (4) 及无穷端点收敛。核验了 `fullMoment_eq` 等的传递公理，仅有 `propext`、`Classical.choice`、`Quot.sound`。此时尚未核验主定理。其余在写模块不计入本批。当前无外部阻塞。
