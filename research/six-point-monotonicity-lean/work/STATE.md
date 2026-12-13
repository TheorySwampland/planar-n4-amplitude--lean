# 六点振幅形式化进度

**二圈原题已验收**。证明 `6454472`，原声明 `72201c4`，默认 Comparator [判定](verification/two.summary.json)为 `accepted`。一圈和严格加强的[独立检查范围](verification/README.md)另列。全圈未证。

## 口径

本单元接续点为 `88c6271`，原始研究仓头为 `f0025b4`。接续前的 `Polylog.lean` 与 `Sign.lean` 共 211 行，已经给出实分支微分、光滑性及一元符号工具。当时尚无一圈或二圈主定理。新增行数只计接续后保留的 Lean 证明源码，包括必要适配，不计题面、输入和核验脚本。

## 2026-12-12 UTC

* 02:41 开始。核对 Comparator `72201c4` 的原定义、两条原声明和 [直接证明](../input/direct/two-loop.md) 的后续修订。依赖为 Lean 4.37.0-rc1 与 Mathlib `31ce06ea`。按 [单线程入口](check) 复用共享缓存并串行编译模块。账户由多项研究共用，进度按本单元源码和核验结果统计。
* 02:51 第一批净增 713 行。`Basic`、`Region`、`Bound`、`ScalarBase`、`MomentFermi`、`Moment` 已分别生成 olean。证明了正判别式域上的坐标等式、六边形可积界与沿轨线所需的上界、二对数 Landen 恒等式、式 (4) 及无穷端点收敛。核验了 `fullMoment_eq` 等的传递公理，仅有 `propext`、`Classical.choice`、`Quot.sound`。此时尚未核验主定理。其余在写模块不计入本批。当前无外部阻塞。
* 03:01 接续后累计净增 2,801 行已提交模块，其中一圈独用 106 行。一圈原声明在 `b11853a` 首次编译通过。二圈在 `e78bbcf` 已从原定义得到式 (1)、光滑性与严格零阶下界。另已逐模块编译开正方形散度定理、残差场与可积边界界、两条点态散度、核的逐阶可积性及严格正值、轨线端点与偏导换序。轨线识别目前还需输入式 (3)，主定理仍待连接。共享机器内存压力较大，继续串行核验。
* 03:07 `a407688` 接通 (3)–(8)。`phi_identification` 与 `coefficient_gradient` 在 `Reg u v w` 上无表示前提，`step_vu` 和 `step_wvu` 分别给出两元和三元非负核的公式。四条声明均已独立导入并核验标准三公理。
* 03:09 `6454472` 首次完成一圈与二圈完整目标的模块编译和主定理公理审计。二圈主依赖新增 4,455 行，一圈另有 106 行，累计 4,561 行。另证 `strict_mixed` 和 `coefficient_gt`。校验时逐字节对照 `72201c4` 的三份定义及两条声明，均相同。此时尚未运行 Comparator。
* 03:11 已通过 47 项公理核验，启动独立恢复测试。每次只提交一个实际构建或核验命令，逐次持有并释放共享的 `proof.lock`。隔离副本复用核对过版本的九个 Lake 包，不复制旧的本地 olean。Lake 提示新文件可采用 Lean 的模块系统。
* 03:30 [双语稿件对照](proof.md)、[上游核对](upstream.md)和核验脚本已就位。首个完整版本的导入闭包按 [size.py](verification/size.py) 统计。三份原定义 133 行、继承工具 211 行在净增量之外。二圈独用 4,320 行，共享新增 135 行，一圈独用 106 行。三个含适配证明的混合文件共 328 行，已计入而不重复相加。与此前 13,000–31,000 行的估计相比，局部减去零散度场、复用矩形散度与参数积分、以 Taylor 余项处理一元符号，以及局部移植都缩短了实现。工程规模可由源码复核，不能据共享账号的额度总变化推算单题消耗。
* 03:51 按新的 Ising 优先指令，撤回唯一尚未取得旧锁、没有编译子进程的 `Root` 排队请求。已自然完成的独立重建为 37/48 个模块，含一圈原声明。没有终止已启动的 Lean 进程。大批次和完整重放暂停。前述 48 个模块的直接增量编译、[本地导入审计](verification/audit.log)均已完成。
* 03:52 只为二圈原题在 `research-task/.state/lock/lean.lock` 上以 `nice -n 12`、单线程提交一次默认 Comparator。核对隔离副本与 `6454472` 源码相同后，原样复制锁定版 `TwoLoop/Challenge.lean`，只在比较端使用。主证明工程不含占位文件。未另排一圈 Comparator、整套重放或模块格式迁移。
* 03:56 [角点通量的矩形证明](flux.md)与[英文稿](flux.en.md)已写成，所用结论均可回查主工程。定理 1 另有实解析性部分，[独立补稿](../draft/analytic.md)及 Lean 草稿未编译，不计入主证明、工程行数或核验结果。原声明要求的光滑性已经证明。
* 04:02 已完成[任意阶导数的中文稿](derivative.md)与[英文稿](derivative.en.md)。三个双语文档中 23 组陈列公式去掉空白与末尾标点后逐式相同。[模块表](verification/module.tsv)记录每份源码摘要及重建状态。
* 04:08:08 二圈原题的唯一一次默认 Comparator 以退出码 0 完成。[完整报告](verification/two.report.json.gz)的原始 JSON 摘要为 `28c68faf4f7539fa01344843c47cb1600c0eb637aa8190f4db2b0fe728258d07`。双方构建、导出、陈述、公理和 Lean 默认内核均通过。macOS 本机 `sandboxed=false`，未用外部二次内核。[先期记录](verification/build.log.json.gz)中的 37 项与此次解答构建中的 11 项合计覆盖全部 48 个模块。没有再启动整套回放。
* 04:13 [离线核对](verification/evidence.py)通过。单列 03:05 的[一圈检查](verification/scalar.log)、03:08 的[一圈、二圈目标及严格加强](verification/target.log)和 03:10 的[扩展审计](verification/audit.log)。三份记录的传递公理均为 `propext`、`Classical.choice`、`Quot.sound`。只有二圈原题有 Comparator 判定。
