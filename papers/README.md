# 论文与研究材料 · Papers and supporting work

[主页 · Home](../README.md) · [完整目录 · Catalogue](../CATALOG.md) · [复核指南 · Review](../REVIEW.md) · [研究者声明 · Researcher’s statement](../RESEARCHER_STATEMENT.md)

**2026-12-29 核对 · 24 个编号，7 篇已公开，17 项待写或复核。** 第一批 I–VI 全部有公开全文，第二批 XI 已公开第 4.0 版。其中 I 和 VI 有 arXiv 记录。备选课题另计。<br>
**Checked 29 December 2026 · 7 public papers, 17 more entries in the 24-paper plan.** All six first-batch papers and XI v4.0 are available. I and VI are on arXiv. Reserves are counted separately.

<a id="fulltext"></a>

[I–VI 修订稿 · Revised manuscripts](revisions/2026-12-31/README.md) · [公开版存档 · Archived PDFs](pdf/) · [增量与简评 · Assessments](ASSESSMENTS.md) · [逐篇核对与版本 · Audit and versions](AUDIT.md)

[分批计划与学科 · Plan by batch and field](PLAN.md) · [成果去向 · Source map](MAP.md) · [备选与归档 · Reserves](RESERVE.md) · [树上随机查询 · Research plan](TREE_QUERY_PLAN.md)

## 写作计划 · Writing plan

| 批次 · Batch | 编号 · Papers | 当前任务 · Current work |
|---|---|---|
| [第一批 · First](#first) | I–VI | 6 篇已公开，按版本收集复核意见 · Six public texts, ready for review by version |
| [第二批 · Second](#second) | VII–XII | XI 已公开。起草 VII–IX，先复核 X、XII · XI is public. Draft VII–IX and review X and XII |
| [第三批 · Third](#third) | XIII–XVIII | 组合关联定理，核对依赖 · Combine related results and check dependencies |
| [第四批 · Fourth](#fourth) | XIX–XXIV | 复核独立贡献，必要时并稿 · Check for distinct contributions and merge overlaps |

点击论文编号查看主张、材料和复核要点。若只知道文稿编号或阶段代码，可从[对照表](MAP.md)反查。编号保留，合稿后注明去向。[本轮完成条件](PLAN.md#finish)<br>
Select a paper number for its scope and first checks, or look up a note or phase ID in the [map](MAP.md). Retain IDs and record the destination of any merger. [Completion criteria](PLAN.md#finish)

<a id="first"></a>

## 第一批 I–VI · Six public manuscripts

**2026-12-31 小修**　[六篇修订稿与 LaTeX 源文件](revisions/2026-12-31/README.md) · [77 项编号结论与 Lean 源码行](revisions/2026-12-31/PROOFS.md)。下表保留此前公开的版本。<br>
**31 December 2026**　[Revised PDFs and LaTeX sources](revisions/2026-12-31/README.md) · [77 numbered results with Lean source lines](revisions/2026-12-31/PROOFS.md). The table below preserves the earlier public versions.

**修订稿 PDF · Revised PDFs**　[I](revisions/2026-12-31/paper-I.pdf) · [II](revisions/2026-12-31/paper-II.pdf) · [III](revisions/2026-12-31/paper-III.pdf) · [IV](revisions/2026-12-31/paper-IV.pdf) · [V](revisions/2026-12-31/paper-V.pdf) · [VI](revisions/2026-12-31/paper-VI.pdf)

[逐篇 Lean 4 源码 · Lean by paper](../lean/README.md) · [77 项编号结论 · Statement index](../lean/first_batch/FirstBatch/Index.md) · [复验 · Verification](../lean/first_batch/README.md#verify) · [校勘与反例 · Corrections and counterexamples](../lean/first_batch/README.md#corrections)

**作者公开稿**指已在[作者博客](https://fishelket.com/publications/)公开全文的手稿。另有预印本平台记录时，表中优先标为**预印本**。这两种标记只说明公开渠道，不代表同行评审或录用。<br>
An **author-posted manuscript** is available in full on the [author’s blog](https://fishelket.com/publications/). When a preprint server also hosts the paper, we list it as a **preprint**. Neither label indicates peer review or acceptance.

| 论文 · Paper | 课题 · Topic | 状态与全文 · Status and full text | 原始材料 · Sources | 复核 · Checks |
|---|---|---|---|---|
| [I](PLAN.md#p1) | 布尔语义只读一次非确定性分支程序的指数下界<br>An Explicit Exponential Lower Bound for Boolean Semantic Read-Once Nondeterministic Branching Programs | 预印本 · Preprint<br>[arXiv:2612.38952v1](https://arxiv.org/abs/2612.38952v1) · [博客 · Blog](https://fishelket.com/an-explicit-exponential-lower-bound-for-boolean-semantic-read-once-nondeterministic-branching-programs/) · [全文 · PDF](pdf/2612.38952v1.pdf) | [6-C](../phase6/units/C.md) · [移位构造 · Shift construction](../phase6/source/BOOLEAN_EXPLICIT.md) | [组合证明 · Counting](../phase6/source/BOOLEAN_ONCE_PAPER.md) · [Ports](../phase6/source/lean/Ports.lean) · [Lean](../lean/first_batch/FirstBatch/I.lean) |
| [II](PLAN.md#p2) | 部分正则接口的有理幂空间谱<br>Rational Powers in Partial Regular Relations | 作者公开稿 · Revised manuscript<br>[博客 · Blog](https://fishelket.com/work/rational-powers-in-partial-regular-relations/) · [全文 · PDF](pdf/rational-powers-in-partial-regular-relations.pdf) | [07](../notes/06-07-interfaces/07_spectrum.md) | [程序 · Code](../src/spectrum.py) · [数据 · Data](../data/spectrum.json) · [Lean](../lean/first_batch/FirstBatch/II.lean) |
| [III](PLAN.md#p3) | 二元传导链与超立方体支配数<br>Binary Mediation Chains and Hypercube Domination | 作者公开稿 · Working paper<br>[博客 · Blog](https://fishelket.com/work/binary-mediation-chains-and-hypercube-domination/) · [全文 · PDF](pdf/binary-mediation-chains-and-hypercube-domination.pdf) | [19](../notes/15-19-recovery/19_path.md) · [19b](../notes/15-19-recovery/19b_adjacent.md) · [19c](../notes/15-19-recovery/19c_missing.md) | [程序 · Code](../src/missingpath.py) · [数据 · Data](../data/missingpath.json) · [Lean](../lean/first_batch/FirstBatch/III.lean) |
| [IV](PLAN.md#p4) | Ulam–Kac 加法过程的对数不变原理<br>A Logarithmic Invariance Principle for the Ulam–Kac Adder | 作者公开稿 · Author-posted manuscript<br>[博客 · Blog](https://fishelket.com/work/a-logarithmic-invariance-principle-for-the-ulam-kac-adder/) · [修订稿 · Revised PDF (2026-12-29)](pdf/ulam-kac-2026-12-29.pdf) · [原稿 · Original (2026-12-24)](pdf/ulam-kac.pdf) | [6-D](../phase6/units/D.md) · [过程极限 · Process limit](../phase6/source/CHAINS.md) | [证明复核 · Review](../phase6/source/CHAIN_REVIEW.md) · [耦合 · Coupling](../phase6/source/scripts/audit_coupling.py) · [Lean](../lean/first_batch/FirstBatch/IV.lean) · [修订对照 · Changes](../lean/first_batch/FirstBatch/IV/Revised.md) |
| [V](PLAN.md#p5) | 观测成本未知且与结果相关时的极小极大均值估计<br>Minimax Mean Estimation under Unknown and Informative Observation Costs | 作者公开稿 · Author-posted manuscript<br>[博客 · Blog](https://fishelket.com/work/minimax-mean-estimation-under-unknown-and-informative-observation-costs/) · [全文 · PDF](pdf/minimax-mean-estimation.pdf) | [10k](../notes/10-observation/10k_tails.md) · [10l](../notes/10-observation/10l_retries.md) | [程序 · Code](../src/retry.py) · [数据 · Data](../data/retry.json) · [Lean](../lean/first_batch/FirstBatch/V.lean) |
| [VI](PLAN.md#p6) | 非确定性对数空间中重读预算的严格常数因子层次<br>Strict Constant-Factor Hierarchies for Reread Budgets in Nondeterministic Logspace | 预印本 · Preprint<br>[arXiv:2612.42041v1](https://arxiv.org/abs/2612.42041v1) · [博客 · Blog](https://fishelket.com/work/strict-constant-factor-hierarchies-for-reread-budgets-in-nondeterministic-logspace/) · [全文 · PDF](pdf/2612.42041v1.pdf) | [7B](../research/phase7b/README.md) · [比例层次 · Rates](../research/phase7b/RATES.md) | [成果清单 · Register](../research/phase7b/REGISTRY.md) · [形式化范围 · Formal scope](../research/phase7b/FORMAL.md) · [Lean](../lean/first_batch/FirstBatch/VI.lean) |

<a id="second"></a>

## 第二批 VII–XII · One public manuscript and five planned papers

| 论文 · Paper | 题目 · Title | 状态与安排 · Status and plan | 建议主类 · Suggested arXiv |
|---|---|---|---|
| [VII](PLAN.md#p7) | 均匀随机压缩树的展开规模、寄存器阶与高度<br>Decompression Size, Register Order, and Height of Uniform Random Compacted Trees | 优先起草 · Draft next | math.CO |
| [VIII](PLAN.md#p8) | 非确定性语义增量 GEN 的最优状态规模<br>Tight State Bounds for Nondeterministic Semantic-Incremental Generation | 优先起草 · Draft next | cs.CC |
| [IX](PLAN.md#p9) | 有限多环境决策中期望时间的迭代对数层次<br>An Iterated-Logarithm Hierarchy for Expected Decision Time in Finite Multi-Environment MDPs | 优先起草 · Draft next | cs.LO |
| [X](PLAN.md#p10) | 树上标记查询的常数与线性空间门槛<br>Constant versus Linear Space Thresholds for Marked Tree Queries | 先复核 · Review first | cs.FL |
| [XI](PLAN.md#p11) | 几何混合中零点质量的检测与估计<br>Detection and Estimation of a Zero Atom in Geometric Mixtures under Adaptive Budgets | 作者公开稿 · Working paper v4.0<br>[博客 · Blog](https://fishelket.com/work/detection-and-estimation-of-a-zero-atom-in-geometric-mixtures-under-adaptive-budgets/) · [全文 · PDF](pdf/paper-xi-v4-0.pdf) · [核对 · Audit](AUDIT.md#p11) | math.ST |
| [XII](PLAN.md#p12) | 固定字母表下双向无歧义自动机的 Hankel 秩<br>Hankel Rank of Two-Way Unambiguous Automata over Fixed Alphabets | 先复核 · Review first | cs.FL |

<a id="third"></a>

## 第三批 XIII–XVIII · Thematic papers

| 论文 · Paper | 暂定题目 · Working title | 安排 · Plan | 建议主类 · Suggested arXiv |
|---|---|---|---|
| [XIII](PLAN.md#p13) | 限幅累加器的修订空间与宽度分界<br>Space Thresholds for Revisions of Clipped Accumulators | 计划中 · Planned | cs.DM |
| [XIV](PLAN.md#p14) | 单点与区间承诺查询的通信成本<br>One-Way Communication for Promised Point and Interval Queries | 计划中 · Planned | cs.CC |
| [XV](PLAN.md#p15) | 布尔 DAG 求值中的真实地址见证<br>Actual-Address Witnesses for Boolean DAG Evaluation | 计划中 · Planned | cs.CC |
| [XVI](PLAN.md#p16) | 无外部时钟的控制器与多重截止保证<br>Controller Memory under Multiple Deadlines without an External Clock | 计划中 · Planned | cs.LO |
| [XVII](PLAN.md#p17) | 区分完美匹配与奇割的单调坐标数<br>Monotone Coordinates for Separating Perfect Matchings from Odd Cuts | 计划中 · Planned | cs.CC |
| [XVIII](PLAN.md#p18) | 事后选题与再次取样的双预算界<br>Two-Stage Sampling under Adaptive Query Selection | 计划中 · Planned | math.ST |

<a id="fourth"></a>

## 第四批 XIX–XXIV · Consolidation

| 论文 · Paper | 暂定题目 · Working title | 安排 · Plan | 建议主类 · Suggested arXiv |
|---|---|---|---|
| [XIX](PLAN.md#p19) | 同步词自动机何时需要线性摘要<br>Linear-Space Criteria for One-Way Summaries of Regular Word Relations | 计划中 · Planned | cs.FL |
| [XX](PLAN.md#p20) | 偏序干预的相容性与最小反驳证书<br>Compatibility and Minimal Refutations under Partially Ordered Interventions | 计划中 · Planned | math.ST |
| [XXI](PLAN.md#p21) | 生成关系与 Odd 的负查询下界<br>Negative-Probe Lower Bounds for Relational Generation and Odd | 计划中 · Planned | cs.CC |
| [XXII](PLAN.md#p22) | 重开反馈链能节省多少存储<br>Storage Savings from Reopening Feedback Chains | 计划中 · Planned | cs.IT |
| [XXIII](PLAN.md#p23) | 受限分支阶下的同形树见证与验证<br>Common-Shape Tree Witnesses under Strahler Bounds | 计划中 · Planned | cs.FL |
| [XXIV](PLAN.md#p24) | 含环程序的通信秩与有效环流<br>Communication Rank and Productive Cycles in Branching Programs | 计划中 · Planned | cs.CC |

## 其他材料 · Beyond the numbered list

- [备选与归档规则 · Reserves and archival decisions](RESERVE.md)　每组列出独立成篇的条件和合并去向。<br>Each group has a publication criterion and a fallback.
- [树上单点查询的随机通信分类 · Randomized one-way communication on trees](TREE_QUERY_PLAN.md)　研究计划，分类表尚待证明。<br>A research plan with a conjectured classification.
