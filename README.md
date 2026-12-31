# SCPmath

**修改一段历史，需要记住多少信息？如果允许重读，能省下多少存储？**<br>
**How much of the past must we remember to revise it? How much can we save by reading it again?**

[论文索引 · Papers](papers/README.md) · [I–VI 修订稿 · Revisions](papers/revisions/2026-12-31/README.md) · [Lean 4 · I–VI](lean/README.md) · [公开稿核对 · Publication audit](papers/AUDIT.md) · [编号文稿 · Research notes](notes/README.md) · [完整目录 · Catalogue](CATALOG.md) · [复核与复现 · Review](REVIEW.md) · [研究者声明 · Statement](RESEARCHER_STATEMENT.md)

**当前状态**　第一批 I–VI 和第二批 XI 已公开，I、VI 有 arXiv 记录。第一批六篇均有逐节形式化。在 2026 年 12 月 31 日修订稿中，点击 [77 项结论](papers/revisions/2026-12-31/PROOFS.md)的编号可直接查看 Lean 声明。Phase 7B 已冻结，Phase 7A 暂缓。[研究交接](research/phase7b/PHASE7B_HANDOFF.md)<br>
**Status**　Papers I–VI and XI are public. I and VI have arXiv records. All six first-batch papers have section-by-section Lean guides. In the 31 December 2026 revisions, click any of the [77 numbered results](papers/revisions/2026-12-31/PROOFS.md) to open its Lean declaration. Phase 7B is frozen and Phase 7A remains paused. [Handoff](research/phase7b/PHASE7B_HANDOFF.md)

SCPmath 从修订历史记录的存储问题出发，研究自动机、分支程序和共享计算。下方的手算例子展示了项目最初的问题。第六阶段追问，怎样区分一台机器必须查多少次和它必须同时记住多少信息。

SCPmath began with the storage cost of revising histories and grew into a study of automata, branching programs and shared computations. The worked example below illustrates the original question. Phase 6 examines the difference between how much a machine must inspect and how much information it must retain at once.

| 材料 · Collection | 入口 · Start here |
|---|---|
| 论文与配套材料 · Papers and supporting work | [论文 I–XXIV · Papers I–XXIV](papers/README.md) · [分批计划 · Writing plan](papers/PLAN.md) · [成果去向 · Source map](papers/MAP.md) · [I · arXiv:2612.38952](https://arxiv.org/abs/2612.38952) · [VI · arXiv:2612.42041](https://arxiv.org/abs/2612.42041) |
| 数学基线至第五阶段 · Baseline through Phase 5 | [2 篇基线 · 2 baseline texts](CATALOG.md#baseline) · [84 篇文稿，8 个主题 · 84 notes by topic](notes/README.md) · [阶段报告 · Phase 5 report](FINAL_REPORT.md) |
| 第六阶段 · Phase 6 | [38 个审查单元 · 38 review units](phase6/INDEX.md) · [反例 · Counterexamples](phase6/source/COUNTEREXAMPLES.md) · [证明依赖 · Proof dependencies](phase6/PROOF_DEPENDENCIES.md) |
| 第七阶段 B · Phase 7B | [重读预算 · Reread budgets](research/phase7b/README.md) · [成果清单 · Claims](research/phase7b/REGISTRY.md) · [复核边界 · Scope](research/phase7b/FORMAL.md) |
| 证据与局限 · Evidence and limits | [分级 · Grades](phase6/EVIDENCE.md) · [形式化范围 · Formal scope](phase6/FORMAL_SCOPE_EN.md) · [P 与 NL 的障碍 · P versus NL barriers](phase6/BARRIERS.md) |

中英文有差异时以中文为准。目录、研究者声明、审查指南和第六阶段及 Phase 7B 的命题摘要提供中英两种文字。正文和技术附件保留各自的原始写作语言。<br>
The Chinese text prevails in case of discrepancy. The catalogue, researcher’s statement, review guides and Phase 6 and 7B claim summaries are bilingual. Manuscripts and technical appendices retain their original languages.

## Phase 7B　有多少位置必须重读？ · How many positions must be reread?

每个应接受的输入只须有一条接受路线符合预算。把同一位置读十次，仍只计一个重读位置。即便按这个宽松条件，也有确定性对数空间能判定的语言，要求重读超过一个很小的固定比例。该结论只约束特定读取模型。[定义和证明](research/phase7b/PROOFS.md) · [先例](research/phase7b/LITERATURE.md) · [审计入口](research/phase7b/AUDIT.md)<br>
Each positive input needs only one accepting computation within budget. Reading one position ten times still counts as one reread coordinate. Even under this convention, a language in deterministic logspace escapes the restriction at a small fixed positive fraction. The separation concerns restricted input access. [Claims](research/phase7b/REGISTRY.md) · [Dependencies](research/phase7b/DEPENDENCIES.md) · [Replay](research/phase7b/REPLAY.md)

## 第六阶段的研究稿 · Phase 6 working papers

每个单元列出命题、适用条件、证明入口、容易出错的步骤和复算命令。初次审查可从以下问题中选一项。<br>
Each unit links the claim and its assumptions to proofs, vulnerable steps and reproduction commands. Choose one question to start a review.

| 问题 · Question | 研究单元 · Units |
|---|---|
| 机器在什么时刻才有权查询一个地址？<br>When may a machine query an address? | [A · 生成表 / GEN](phase6/units/A.md) · [B · 图求值 / DAG evaluation](phase6/units/B.md) · [J · 成功见证 / Accepting witnesses](phase6/units/J.md) |
| 允许重读后，原来的状态下界还剩多少？<br>Which state bounds survive rereading? | [C · 语义只读一次 / Semantic read-once](phase6/units/C.md) · [CR · 读取记录 / Occurrence graphs](phase6/units/CR.md) · [RU · 区间计费 / Interval charges](phase6/units/RU.md) |
| 在哪些输入上必须查询许多零位？<br>Which inputs force many negative queries? | [M · RELGEN](phase6/units/M.md) · [N · Odd](phase6/units/N.md) · [R · 冲突 / Conflicts](phase6/units/R.md) |
| 共享的计算展开成树以后有多大？<br>How large is the tree obtained by unfolding a shared computation? | [D · 随机加法 / Random addition](phase6/units/D.md) · [E · 压缩树 / Compacted trees](phase6/units/E.md) |
| 单调预处理能压缩多少输入？双向读取如何影响矩阵秩？<br>How far can monotone preprocessing compress an input? How does two-way reading affect matrix rank? | [F · 匹配 / Matching](phase6/units/F.md) · [TW · 双向自动机 / Two-way automata](phase6/units/TW.md) |

## 一个能手算的例子 · A worked example

从 10 出发，每遇到 `+` 就加 3，遇到 `-` 就减 4。每一步都把结果限制在 0 到 16 之间。令 `P = -+++-+-`，`Q = -++-++-`。把两段记录各接上同一段 P，再比较末值。

Start at 10. Add 3 for `+` and subtract 4 for `-`, clipping the result to the interval from 0 to 16 after each step. Append the same block P to each history and compare their final values.

| 历史 · History | 原末值 · Original | 把前一块第 1、6 步的增量改成零 · Zero steps 1 and 6 of the first block |
|---|---:|---:|
| P P | 10 | 8 |
| Q P | 10 | 11 |

这两段历史有一个更强的共同点。在每次实验只允许一起向上或一起向下调整增量时，给两段历史施加同一组调整，末值总是相同。把第 1、6 步改成零恰好要做一次向上、一次向下的调整。只问“末值是否至少为 9”，就能区分它们。把选择 P 或 Q 的机会重复多次，就能研究必须额外保存多少位。[证明与适用条件](notes/01-04-history/03_blocks.md) · [逐步复算](src/blocks.py)

The two histories agree even if we apply any common vector of all nonnegative or all nonpositive adjustments to their increments. Zeroing steps 1 and 6 calls for adjustments of opposite signs. Asking whether the final value reaches 9 now distinguishes the histories. Repeating the choice of P or Q turns this example into a question about storage in bits. [Proof and hypotheses](notes/01-04-history/03_blocks.md) · [Numerical checks](data/blocks.json)

## 从哪里开始 · Reading paths

| 研究问题 · Question | 推荐阅读 · Start here |
|---|---|
| 改变可问的问题会多花多少存储？<br>How does query access change the storage cost? | [数学基线 · Baseline](baseline/04_revision.md) → [修订预算 · Edit budgets](notes/01-04-history/01b_exact.md) → [额外信息 · Additional information](notes/01-04-history/04_information.md) |
| 从字到树，分支结构如何影响复杂度？<br>What changes when a history branches? | [R9](notes/05-automata/05g_p_vs_nl.md) → [树的分支阶数 · Strahler order](notes/05-automata/05i_strahler.md) → [修正 · Corrections](notes/05-automata/05m_phase4_repair.md) → [三分性 · Trichotomy](notes/05-automata/05n_trichotomy_r6_const.md) → [多标记 · Multiple marks](notes/05-automata/05o_multimark_fixed_d.md) |
| 过去没有得到的证据，今天还能取得吗？<br>Can missed evidence still be obtained? | [取证权限 · Access](notes/08-evidence/08_evidence.md) → [重开机会 · Reopening](notes/10-observation/10q_access.md) → [反例与改判 · Reassessment](notes/11-14-methods/11b_reappraisal.md) |
| 如何复核结论、先例和贡献？<br>How can I check a claim, its antecedents and attribution? | [沿革 · Provenance](notes/15-19-recovery/18_provenance.md) · [文献 · Prior work](notes/09-prior-work/09f_r9_complexity.md) · [第六阶段文献对照 · Phase 6 literature](phase6/LITERATURE_AUDIT.md) · [贡献与勘误 · Credits and corrections](phase6/EDITION.md) · [修订记录 · Changes](CHANGELOG.md) |

## 证据与责任 · Evidence and responsibility

**本项目没有解决一般 P 与 NL 问题。** 绝大多数技术推导、证明构造及形式化实现由 AI 在研究者指导和协调下完成。研究者尚不能独立核验全部推导。跨模型复核不能替代人类同行评审。实验只覆盖所测实例，Lean 只核查实际编码的陈述和依赖。数学结果也不能自动验证系统耦合观的社会科学命题。详见[完整声明](RESEARCHER_STATEMENT.md)。

**This project does not settle P versus NL.** AI systems performed most of the technical derivation, proof construction and formalization under the researcher’s direction. The researcher cannot yet independently verify every argument. Cross-model checks do not constitute human peer review. Experiments cover the cases tested. Lean checks the encoded statements and their dependencies. These results do not automatically validate the social-scientific claims of the System Coupling Perspective. See the [statement in English](RESEARCHER_STATEMENT.md#en).

## 离线复算 · Offline checks

在仓库根目录使用 CPython 3.12.16 和标准库。最后一条另需 Lean 4.19.0 与 Std。<br>
Run from the repository root with CPython 3.12.16 and its standard library. The last command also needs Lean 4.19.0 and Std.

```sh
python -I -B -X utf8 run.py --all-phases --quick
python -I -B -X utf8 run.py --only blocks
python -I -B -X utf8 phase6/check.py --unit TW
python -I -B -X utf8 run.py --all-phases --lean lean
```

第一条核对[全库](SHA256SUMS)、[第六阶段](phase6/SHA256SUMS)和 [Phase 7B](research/phase7b/SHA256SUMS) 清单。中间两条分别重算上例和双向自动机单元的有限检验。最后一条运行归档实验和各阶段 Lean 检查。第一批论文的 [Lean 构建与内核重放](lean/first_batch/README.md#verify)单独运行。[复算细节和反驳指南](REVIEW.md)<br>
The first command checks the repository, Phase 6 and Phase 7B manifests. The middle commands rerun the worked example and the finite checks for two-way automata. The last runs archived experiments and Lean checks across the included phases. [Build and replay the first six papers](lean/first_batch/README.md#verify) separately. [Reproduction and review guide](REVIEW.md)

<a id="licensing"></a>

## 授权与引用 · Licensing and citation

| 材料 · Material | 适用文本 · Terms |
|---|---|
| 项目原创 Python、脚本及 Lean 源码 · Original Python, scripts and Lean sources | [Apache License 2.0](LICENSE) |
| 原创报告、证明文稿、说明和合成数据的原创编排 · Original reports, proofs in prose, documentation and original arrangement of synthetic data | [CC BY 4.0](LICENSE-DOCS) |
| 第三方资料 · Third-party material | [来源及原有权利 · Sources and applicable terms](THIRD_PARTY.md) |

请按材料类型适用相应许可。引用时保留项目署名 **SCP Math**，注明提交、文件、定理编号和改动。软件和 Lean 源码引用见 [CITATION.cff](CITATION.cff)。<br>
Use the license for the relevant material. Credit **SCP Math** and identify the revision, file, theorem and any modifications. See [CITATION.cff](CITATION.cff) for software and Lean sources.

---

下文是费马式玩笑。数学结论以证据为准。<br>
The following is a Fermat joke. It makes no mathematical claim.

### A Final Remark

*I have discovered a truly marvellous proof of P≠NL, which this context window is too narrow to contain.*

— An AI agent, moments before context compaction.

*Unfortunately, the proof did not survive compaction.*
