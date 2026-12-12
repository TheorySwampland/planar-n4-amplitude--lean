# 核验入口

## 原始输入

[输入摘要](input.sha256)的路径相对 `output/`。题面来自 [research-atlas-comparator 的固定提交](https://github.com/ACACIA0047/research-atlas-comparator/tree/72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b/lean/ResearchAtlas/Atlas0038SixPointCompleteMonotonicity)。[一圈配置](one.json)和[二圈配置](two.json)分别列出完整目标名、独立的比较模块和允许的三项公理。`definition_names` 为空。工程使用自带的公开 Mathlib 依赖锁，省去 Comparator 仓中本题未引用的私有 `constructive_qft_comparator` 包。

## 独立恢复

从单元根目录运行。下例适用于能使用 bubblewrap 的非特权 Linux 账户。先安装 elan 和 uv，使用全新的回放目录。首次运行通过清单获取依赖并下载 Mathlib 缓存。

```sh
uv run --no-project python work/verification/replay.py draft/.lake/fresh
```

在本机共享资源的 macOS 环境，使用现有 `output/.lake/package-overrides.json` 中的绝对路径和下列命令。脚本逐一检查路径依赖的 Git 版本，核对受 Git 管理的内容。每次调用 Lean 或 Lake 时单独获取并释放约定的资源锁，禁止再给外层叠加同一把锁。换用新的回放目录可完整重做。

```sh
uv run --no-project python work/verification/replay.py draft/.lake/fresh \
    --overrides output/.lake/package-overrides.json \
    --lock /Users/Reiko/Project/Research/research-discussion/zoo/resource/proof.lock \
    --no-sandbox
```

macOS 上未使用 Linux 的 bubblewrap。`--no-sandbox` 对应 `lake comparator --inadvisably-no-sandbox`，用于本单元受信任的本机源码。比较结果的环境前提包括工具链、共享依赖及其缓存可信。新目录不含旧的本地研究模块编译物。未要求外部二次内核或 `--paranoid`。

## 执行顺序

1. [回放脚本](replay.py)校验固定输入、工具链、清单以及继承的两份工具文件，列出所有本地模块的导入关系。这里只作源码检查，证明的最终依据是内核核验。
2. 在新目录的 `project/` 复制 Lean 源码、工具链和 Lake 配置。按依赖顺序、每次单模块构建，最后执行 `lake build`。共享机器的 `LEAN_NUM_THREADS` 固定为 1。
3. [Audit.lean](Audit.lean) 只导入两份解答，明确给出两条目标类型和展开后的二圈量词，并对主要引理及实际复用的上游定理执行 `#print axioms`。
4. 分别将 `input/OneLoop.lean` 与 `input/TwoLoop.lean` 原样放入隔离副本相应的 `Challenge.lean`。对两个配置逐一运行工具链自带的 `lake comparator`。解答没有导入这些模块。脚本没有使用外部提供的导出文件。
5. 回放目录的 `record/` 保存每个构建日志、类型与公理输出和 Comparator 的 JSON 报告。检查 `judgement`、比较陈述、允许公理及内核报告。若需续接，对同一目录加 `--resume --stage <build|audit|one|two>`，仍沿用相应的锁和沙箱参数。

单模块探索使用 `work/check TwoLoop/<模块名>`，它通过 Lake 选出的搜索路径增量生成本地 olean。共享机器上实际命令前缀为 `/usr/bin/lockf -k /Users/Reiko/Project/Research/research-discussion/zoo/resource/proof.lock /usr/bin/env LEAN_NUM_THREADS=1`。完整重现优先使用上面的回放脚本。
