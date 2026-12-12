# 六点 MHV 振幅的有限圈完全单调性

## 任务

按 [Atlas #38](input/atlas.md) 与 [版本和来源](input/README.md)，用 Lean 证明 [OneLoop](input/OneLoop.lean) 和 [TwoLoop](input/TwoLoop.lean) 两条固定圈数命题。保留原来的正判别式区域、耦合常数、实分支、光滑性与包括零阶在内的全部混合偏导。全圈命题超出本单元的目标。

[一圈原稿](input/one-loop.md) 与 [二圈原稿](input/two-loop.md) 提供数学路线。接续时先读 [进度](work/STATE.md)，再进入 [Lean 工程](output/)。

## 资源和权限

* 读取本仓、本地 Comparator 和 Lean 缓存。写入限于本单元，可联网检索论文、证明库及依赖。本地按成果提交，不推送。
* 使用 elan，Lean 4.37.0-rc1 与相应的锁定 Mathlib。共享机器上令 `LEAN_NUM_THREADS=1`，复用缓存进行增量编译。
* 查重后复用适用的库引理。给出主要定理的完整 Lean 类型、输入对照与实际公理依赖。数值证据、未证明的文献恒等式及 CAS 输出均不能充当原题证明。

## 接续

`output/` 存放可构建的独立工程，`input/` 存放目标与原稿，`work/` 记录证明状态。尚未通过编译的方案及探索程序放在 `draft/`，不纳入交付工程。保持工程与本单元外的其他研究任务隔离。
