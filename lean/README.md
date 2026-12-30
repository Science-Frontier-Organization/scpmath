# 第一批论文的 Lean 4 证明 · Lean 4 proofs for Papers I–VI

[论文与全文 · Papers and PDFs](../papers/README.md#first) · [77 项编号结论 · Statement index](first_batch/FirstBatch/Index.md) · [六篇总入口 · All papers](first_batch/FirstBatch.lean) · [构建与复验 · Verification](first_batch/README.md#verify)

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

第四篇以 [2026-12-29 修订稿](../papers/pdf/ulam-kac-2026-12-29.pdf)为准。[12 月 24 日原稿](../papers/pdf/ulam-kac.pdf)的式 (2.9) 有[计数为 4、右侧为 3 的反例](first_batch/FirstBatch/IV/Erratum.lean)。修订稿改用[外侧窗口](first_batch/FirstBatch/IV/RevisedCut.lean)，并在 §2.5 更正了[整窗泊松点数的期望](first_batch/FirstBatch/IV/WindowScale.lean)。

两版附录 A.3–A.5 仍需区分原文措辞和证明实际使用的条件，详见[两版对照](first_batch/FirstBatch/IV/Revised.md)。第一篇的数值舍入、第五篇的[固定等待权重反例](first_batch/FirstBatch/V/FixedPatience.lean)和重试条件见[逐项校勘](first_batch/README.md#corrections)。

Paper IV follows the December 29 revision. The [version comparison](first_batch/FirstBatch/IV/Revised.md) separates the two changes in the main text from the qualifications that apply to both versions of Appendix A. The [correction notes](first_batch/README.md#corrections) also cover Papers I and V.

## 复验 · Verification

从仓库根目录进入 `lean/first_batch/`，按[复验说明](first_batch/README.md#verify)构建全部六篇或指定一篇。六篇共用一个 Lake 工程，直接引用 [Phase 6](../phase6/source/lean/) 和 [Phase 7B](../research/phase7b/lean/) 的存档。Lean 检查形式化陈述及其证明，原文与陈述是否一致仍需逐节审阅。

Run the [verification steps](first_batch/README.md#verify) from `lean/first_batch/` in a complete checkout. The shared Lake project uses the archived Phase 6 and Phase 7B sources. Reviewers should compare the formal statements with the manuscripts alongside the kernel checks.
