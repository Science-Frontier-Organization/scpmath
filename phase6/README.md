# SCPmath · Phase 6

**计算时需要重读什么，又需要同时记住什么？**<br>
**What must a computation read again, and what must it remember at once?**

[仓库首页 · SCPmath](../README.md) · [研究者声明 · Researcher’s statement](../RESEARCHER_STATEMENT.md) · [38 个审查单元 · Index](INDEX.md) · [如何复核 · Review](REVIEW.md) · [贡献与更正 · Edition notes](EDITION.md)

第六阶段收录 38 组供独立核查的研究材料。中英文有差异时，以中文为准。各单元并列提供中文与英文命题、适用条件、反驳要点和复算入口。正文和技术附件保留各自的原始书写语言。<br>
Phase 6 brings together 38 groups of research materials for independent review. The Chinese text prevails in case of discrepancy. Each unit provides a bilingual claim, scope, challenges and reproduction links. Proofs and technical appendices retain their working languages.

**没有解决一般 P 与 NL 问题。** 人工智能系统在人类研究者指导下完成了绝大多数技术性数学工作。研究者不能独立核验所有推导。材料未经独立人类同行评审，不主张学术优先权。<br>
**P versus NL remains unresolved here.** AI systems performed most of the technical mathematics under human direction. The researcher cannot verify every derivation independently. No independent human peer review or priority determination is claimed.

## 一个区分 · A distinction that matters

假设机器面前有一张很大的表。它可以逐项检查几千个空格，每次检查后立刻忘掉上一个答案。即使能证明机器非看这些空格不可，下一步还得解释为什么它必须同时保留很多答案，或为什么同一批内部状态不能反复使用。

A machine can inspect thousands of blank cells and forget each answer before the next inspection. Even if we prove it must inspect those cells, we still need to explain why it must retain many answers at once or why the same internal states cannot be reused.

| 从哪里读 · Reading path | 要核查的区别 · What to compare |
|---|---|
| [A · 生成表 / Generation](units/A.md) → [B · 图求值 / DAG evaluation](units/B.md) → [J · 一条真实见证 / One honest witness](units/J.md) | 每个相容前缀、所有成功路径、至少一条成功路径。<br>Every compatible prefix, every successful walk, or one successful walk. |
| [C · 只读一次 / Read-once](units/C.md) → [CR · 出现图 / Occurrence graphs](units/CR.md) → [RU · 区间计费 / Interval charges](units/RU.md) | 程序状态数、一次读取记录的树宽、证明方法的上限。<br>Program size, treewidth of a reading record and the reach of a proof method. |
| [L · 投影 / Projection](units/L.md) → [M · RELGEN](units/M.md) → [N · Odd](units/N.md) → [Q · L 与单调 P / L and monotone P](units/Q.md) | 程序必须花多少次负查询，是否存在小程序，困难分布如何抽样。<br>Negative probes, existence of small programs and sampling the hard distribution. |
| [R · 冲突 / Conflicts](units/R.md) → [一般障碍 / General barriers](BARRIERS.md) | 阻止错误路径所需的测试数与同时存储的位数。<br>Tests needed to block wrong paths versus bits held simultaneously. |

## 其他主题 · Further topics

- [D · 随机历史加法 / Random addition chains](units/D.md) 与 [E · 压缩树 / Compacted trees](units/E.md) 分别研究对数尺度极限和解压规模。两篇的抽样分布不同。<br>
  D proposes a limit law on a logarithmic scale. E studies decompression under a different probability law.
- [F · 匹配的单调压缩 / Monotone preprocessing for matching](units/F.md) 问每个输出位只能作有限计算时，能省下几个输出位。<br>
  F asks how few output coordinates suffice when each coordinate has a bounded monotone circuit.
- [FR · 有效循环 / Productive loops](units/FR.md)、[UF · 特殊空间界 / Special space bounds](units/UF.md) 和 [TW · 双向机器的秩 / Two-way rank](units/TW.md) 分别处理成功运行的重数、特殊空间函数和输入切分矩阵的秩。<br>
  FR, UF and TW concern multiplicity of accepting runs, special space functions and matrix rank. Their hypotheses differ.

## 核验与复现 · Verification and reproduction

[证据等级 · Grades](EVIDENCE.md) · [证明依赖 · Dependencies](PROOF_DEPENDENCIES.md) · [Lean 中文边界](FORMAL.md) · [English formal scope](FORMAL_SCOPE_EN.md) · [实验与种子 · Experiments](CHECKS.md)

以下命令从仓库根目录运行，使用 CPython 3.12.16 标准库。最后一条另需 Lean 4.19.0 和 Std。<br>
Run these commands from the repository root with CPython 3.12.16 and its standard library. The last command also needs Lean 4.19.0 and Std.

```sh
python -I -B -X utf8 phase6/check.py --quick --strict
python -I -B -X utf8 phase6/check.py --unit TW
python -I -B -X utf8 phase6/check.py --strict --lean lean
```

[中文先例记录](source/LITERATURE.md) · [English literature comparisons](LITERATURE_AUDIT.md) · [反例与无效外推](source/COUNTEREXAMPLES.md) · [Where the P versus NL argument stops](P_VS_NL_BARRIERS.md) · [前代公开版本 · Earlier public revision](https://github.com/Science-Frontier-Organization/scpmath/tree/0a6c1c63e32bfe34e455c78b06892dc4aecf39506a094905ae31c9f3d21d1807)

[全库复算 · All phases](../REVIEW.md) · [许可和引用 · Licensing and citation](../README.md#licensing)
