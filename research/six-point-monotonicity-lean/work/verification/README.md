# 核验入口

## 原始输入

[输入摘要](input.sha256)的路径相对 `output/`。题面来自 [research-atlas-comparator 的固定提交](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity)。[一圈配置](one.json)和[二圈配置](two.json)分别列出完整目标名、独立的比较模块和允许的三项公理。`definition_names` 为空。工程使用自带的公开 Mathlib 依赖锁，省去 Comparator 仓中本题未引用的私有 `constructive_qft_comparator` 包。

## 构建证据

[模块表](module.tsv)列出交付工程 48 个 Lean 模块的物理行数、最终源文件 SHA-256、新增文件最近一次增量编译成功的 UTC 时间，以及调整排队策略前是否在新目录中重新生成了本地编译物。两个字段各自独立。时间列的 `-` 对应原有的三份定义和两份共用工具。最后一列记录当时已完成的 37 份，余下 11 份的后续验收以 Comparator 的构建结果为准。表中不含题面占位文件和草稿。

[审计原始输出](audit.log)来自直接导入两份已编译解答后的 [Audit.lean](Audit.lean)。其中有两条完整名称和类型、两条严格加强的类型、式 (5)–(8) 的 Lean 陈述和 47 项传递公理检查。脚本中的 `example` 另以展开的全部二圈量词进行类型匹配。公理列表逐行比对为 `propext`、`Classical.choice` 和 `Quot.sound`。

## 独立恢复

从单元根目录运行。下例适用于能使用 bubblewrap 的非特权 Linux 账户。先安装 elan 和 uv，使用全新的回放目录。首次运行通过清单获取依赖并下载 Mathlib 缓存。

```sh
uv run --no-project python work/verification/replay.py draft/.lake/fresh
```

共享机目前暂停大批次和整套回放。本次只对二圈原声明运行一次默认内核的 Comparator。复核时可先检查 [原始输出](audit.log) 和 [本单元进度](../STATE.md)。在隔离项目中，三个定义仍是原来的文件，比较方的 `TwoLoop/Challenge.lean` 是 `input/TwoLoop.lean` 的原样副本。下面记录本次单项验收的命令，`UNIT` 是单元根目录。

```sh
/usr/bin/lockf -k /Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock \
    /usr/bin/nice -n 12 /usr/bin/env LEAN_NUM_THREADS=1 \
    lake comparator --config "$UNIT/work/verification/two.json" --json --inadvisably-no-sandbox
```

macOS 上未使用 Linux 的 bubblewrap。`--no-sandbox` 对应 `lake comparator --inadvisably-no-sandbox`，用于本单元受信任的本机源码。比较结果的环境前提包括工具链、共享依赖及其缓存可信。新目录不含旧的本地研究模块编译物。未要求外部二次内核或 `--paranoid`。

另机完整回放时，为减少重复解析依赖的时间，可追加 `--chains`。这时每次只向 Lake 指定一个目标，且该目标在本地尚未构建的依赖必须按导入形成一条链，不能同时包含两个互相独立的待建模块。默认模式按单个模块排队，两种方式最后都执行一次默认构建。

## 完整回放的执行顺序

1. [回放脚本](replay.py)校验固定输入、工具链、清单以及继承的两份工具文件，列出所有本地模块的导入关系。这里只作源码检查，证明的最终依据是内核核验。
2. 在新目录的 `project/` 复制 Lean 源码、工具链和 Lake 配置。按依赖顺序、每次单模块构建，最后执行 `lake build`。共享机器的 `LEAN_NUM_THREADS` 固定为 1。
3. [Audit.lean](Audit.lean) 只导入两份解答，明确给出两条目标类型和展开后的二圈量词，并对主要引理及实际复用的上游定理执行 `#print axioms`。
4. 分别将 `input/OneLoop.lean` 与 `input/TwoLoop.lean` 原样放入隔离副本相应的 `Challenge.lean`。对两个配置逐一运行工具链自带的 `lake comparator`。解答没有导入这些模块。脚本没有使用外部提供的导出文件。
5. 回放目录的 `record/` 保存每个构建日志、类型与公理输出和 Comparator 的 JSON 报告。检查 `judgement`、比较陈述、允许公理、定理名及内核报告。若需续接，对同一目录加 `--resume --stage <build|audit|one|two>`，仍沿用相应的锁和沙箱参数。

单模块探索使用 `work/check TwoLoop/<模块名>`，它通过 Lake 选出的搜索路径增量生成本地 olean。共享机器上实际命令前缀为 `/usr/bin/lockf -k /Users/Reiko/Project/Research/research-discussion/zoo/resource/ising.lock /usr/bin/nice -n 12 /usr/bin/env LEAN_NUM_THREADS=1`。在回放脚本中，传入 `--lock <锁文件>` 会自动附加同一优先级和线程设置，切勿在脚本外重复加锁。依赖缓存可在初次准备时用 `--overrides <绝对路径覆盖清单>` 指定。
