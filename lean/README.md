# 第一批论文的 Lean 4 证明 · Lean 4 proofs for Papers I–VI

[12 月 31 日修订稿 · Revisions](../papers/revisions/2026-12-31/README.md) · [77 项结论与源码行 · Source lines](../papers/revisions/2026-12-31/PROOFS.md) · [完整索引 · Full index](first_batch/FirstBatch/Index.md) · [六篇总入口 · All papers](first_batch/FirstBatch.lean) · [构建与复验 · Verification](first_batch/README.md#verify)

六篇论文都有逐节说明和对应源码。按论文查阅时，入口文件列出主要声明，源码目录按证明主题拆分。按定理号查阅时，索引给出原文页码、Lean 定理名和定义所在文件。

Each paper has a section guide, an entry module and a source directory. The index maps numbered results to manuscript pages, Lean declarations and source files.

| 论文 · Paper | 编号结论 · Results | 入口 · Entry | 源码 · Sources | 逐节说明 · Guide |
|---|---:|---|---|---|
| I　只读一次分支程序的指数下界 | 14 | [I.lean](first_batch/FirstBatch/I.lean) | [I/](first_batch/FirstBatch/I/) | [证明对照](first_batch/FirstBatch/I.md) · [普通位址](first_batch/FirstBatch/IFlat.md) |
| II　部分正则接口的有理幂空间谱 | 5 | [II.lean](first_batch/FirstBatch/II.lean) | [II/](first_batch/FirstBatch/II/) | [网络与通信](first_batch/FirstBatch/II.md) |
| III　二元传导链与超立方体支配数 | 7 | [III.lean](first_batch/FirstBatch/III.lean) | [III/](first_batch/FirstBatch/III/) | [运输与覆盖码](first_batch/FirstBatch/III.md) |
| IV　Ulam–Kac 加法过程的对数不变原理 | 17 | [IV.lean](first_batch/FirstBatch/IV.lean) | [IV/](first_batch/FirstBatch/IV/) | [过程极限](first_batch/FirstBatch/IV.md) · [修订对照](first_batch/FirstBatch/IV/Revised.md) |
| V　观测成本未知且与结果相关时的均值估计 | 12 | [V.lean](first_batch/FirstBatch/V.lean) | [V/](first_batch/FirstBatch/V/) | [风险与区间](first_batch/FirstBatch/V.md) · [几何重试](first_batch/FirstBatch/VGeo.md) |
| VI　非确定性对数空间中的重读预算层次 | 22 | [VI.lean](first_batch/FirstBatch/VI.lean) | [VI/](first_batch/FirstBatch/VI/) | [层次与附录](first_batch/FirstBatch/VI.md) · [确定性版本](first_batch/FirstBatch/VIDet.md) |

## 版本、反例与校勘 · Versions and corrections

**2026-12-31**　六篇修订稿沿用现有 Lean 声明，保留 77 项结论的编号和起始页。[I](../papers/revisions/2026-12-31/paper-I.pdf) 调整了数值舍入，[IV](../papers/revisions/2026-12-31/paper-IV.pdf) 修正了附录 A.3–A.5 的可积性条件、估计常数和矩阶范围，[V](../papers/revisions/2026-12-31/paper-V.pdf) 澄清了固定等待的权重与重试条件。

**早期版本**　第四篇 [12 月 24 日原稿](../papers/pdf/ulam-kac.pdf)的式 (2.9) 有[计数为 4、右侧为 3 的反例](first_batch/FirstBatch/IV/Erratum.lean)。[12 月 29 日稿](../papers/pdf/ulam-kac-2026-12-29.pdf)改用[外侧窗口](first_batch/FirstBatch/IV/RevisedCut.lean)，并在 §2.5 更正了[整窗泊松点数的期望](first_batch/FirstBatch/IV/WindowScale.lean)。详见[第四篇两版对照](first_batch/FirstBatch/IV/Revised.md)、[第五篇固定等待权重反例](first_batch/FirstBatch/V/FixedPatience.lean)与[早期版本校勘](first_batch/README.md#corrections)。

The December 31 revisions retain the numbering and starting pages of all 77 results. Papers I, IV and V incorporate the corrections on rounding, Appendix A and waiting rules, respectively. The [comparison of Paper IV](first_batch/FirstBatch/IV/Revised.md) covers December 24 and 29. The [correction notes](first_batch/README.md#corrections) document those earlier texts and the previous versions of I and V.

## 复验 · Verification

从仓库根目录进入 `lean/first_batch/`，按[复验说明](first_batch/README.md#verify)构建全部六篇或指定一篇。六篇共用一个 Lake 工程，直接引用 [Phase 6](../phase6/source/lean/) 和 [Phase 7B](../research/phase7b/lean/) 的存档。Lean 检查形式化陈述及其证明，原文与陈述是否一致仍需逐节审阅。

Run the [verification steps](first_batch/README.md#verify) from `lean/first_batch/` in a complete checkout. The shared Lake project uses the archived Phase 6 and Phase 7B sources. Reviewers should compare the formal statements with the manuscripts alongside the kernel checks.
