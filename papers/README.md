# 论文与研究材料 · Papers and supporting work

[主页 · Home](../README.md) · [完整目录 · Catalogue](../CATALOG.md) · [复核指南 · Review](../REVIEW.md) · [研究者声明 · Researcher’s statement](../RESEARCHER_STATEMENT.md)

**2026-12-29 核对 · 24 个编号，7 篇已公开，17 项待写或复核。** 第一批 I–VI 全部有公开全文，第二批 XI 已公开第 4.0 版。其中 I 和 VI 有 arXiv 记录。备选课题另计。<br>
**Checked 29 December 2026 · 7 public papers, 17 more entries in the 24-paper plan.** All six first-batch papers and XI v4.0 are available. I and VI are on arXiv. Reserves are counted separately.

[逐篇核对与版本 · Audit and versions](AUDIT.md) · [分批计划与学科 · Plan by batch and field](PLAN.md) · [成果去向 · Source map](MAP.md) · [备选与归档 · Reserves](RESERVE.md) · [树上随机查询 · Research plan](TREE_QUERY_PLAN.md)

<a id="fulltext"></a>

## 论文原文与简评 · Full texts and brief assessments

本库收录的七篇 [PDF 原文](pdf/) 与作者公开版逐字节一致。引用请按各篇署名和版本，详见[版本核对表](AUDIT.md#versions)。<br>
The seven [PDFs](pdf/) match the author-posted copies byte for byte. Cite the [authors and version](AUDIT.md#versions) of each paper.

**增量评级**按公开稿相对仓库原始文稿的数学增量分三档。重大拓展引入新定理或扩大适用范围，定量强化给出更精确的界，证明细化补全已有论证。评级仅供项目内部比较，同行评议和证明验证另计。<br>
**Advance** compares each manuscript with its source notes. The three levels distinguish new results or wider scope, sharper bounds and proof detail. These internal assessments are separate from peer review and verification.

| 全文 · PDF | 增量评级 · Advance | 成果简评 · Assessment | 证明与复核 · Evidence |
|---|---|---|---|
| **[I · PDF](pdf/2612.38952v1.pdf)**<br>语义只读一次 | [定量强化](AUDIT.md#p1)<br>Sharper bounds | 给出可重读小比例数据位时，指数下界仍成立的显式长度条件。<br>An explicit length threshold preserves the exponential bound when a small fraction of data bits may be reread. | 组合核心经 Lean 验证，重读推论为纸证<br>Core in Lean, reread corollary on paper |
| **[II · PDF](pdf/rational-powers-in-partial-regular-relations.pdf)**<br>有理幂通信成本 | [重大拓展](AUDIT.md#p2)<br>Major | 最小割给出每个长度的精确位数，还能确定随机通信成本的首项。<br>A minimum cut determines the exact bit count and the leading randomized cost. | 纸证，有限枚举<br>Proof and enumeration |
| **[III · PDF](pdf/binary-mediation-chains-and-hypercube-domination.pdf)**<br>二元传导链 | [重大拓展](AUDIT.md#p3)<br>Major | 同一族分布让多种代价同时达到最坏值，追加样本的风险可精确归约为伯努利估计。<br>One family attains the bounds for several costs. Extra sampling reduces to Bernoulli estimation. | 纸证，小维算例<br>Proof and small cases |
| **[IV · PDF](pdf/ulam-kac.pdf)**<br>Ulam–Kac 加法过程 | [证明细化](AUDIT.md#p4)<br>Proof detail | 同时控制所有前缀，把对数增长的过程极限用于首次越界时间。<br>Coupling all prefixes transfers the log-growth limit to first passage. | 纸证，耦合算例<br>Proof and coupling checks |
| **[V · PDF](pdf/minimax-mean-estimation.pdf)**<br>观测成本与均值 | [定量强化](AUDIT.md#p5)<br>Sharper bounds | 用双向界把未知等待成本下的置信区间推广到无个体上限的几何重试。<br>Two-sided bounds extend confidence intervals to uncapped geometric retries. | 纸证，有限预算算例<br>Proof and budget checks |
| **[VI · PDF](pdf/2612.42041v1.pdf)**<br>重读预算层次 | [重大拓展](AUDIT.md#p6)<br>Major | 对满足缩放条件、增长快于对数的次线性预算，即使只差一个常数因子也能严格分层。<br>Admissible superlogarithmic sublinear scales admit strict constant-factor hierarchies. | 线性核心经 Lean 验证，一般推广为纸证<br>Linear core in Lean, extensions on paper |
| **[XI · PDF](pdf/paper-xi-v4-0.pdf)**<br>零点质量 · v4.0 | [重大拓展](AUDIT.md#p11)<br>Major | 无上限估计可用任意已知包络。对一族快速衰减包络，还刻画了所需的重试深度。<br>Uncapped estimation covers arbitrary known envelopes. A rapid-decay family yields a retry-depth threshold. | 纸证，有限深度算例<br>Proof and finite-depth checks |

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

**作者公开稿**指已在[作者博客](https://fishelket.com/publications/)公开全文的手稿。另有预印本平台记录时，表中优先标为**预印本**。这两种标记只说明公开渠道，不代表同行评审或录用。<br>
An **author-posted manuscript** is available in full on the [author’s blog](https://fishelket.com/publications/). When a preprint server also hosts the paper, we list it as a **preprint**. Neither label indicates peer review or acceptance.

| 论文 · Paper | 课题 · Topic | 状态与全文 · Status and full text | 原始材料 · Sources | 复核 · Checks |
|---|---|---|---|---|
| [I](PLAN.md#p1) | 布尔语义只读一次非确定性分支程序的指数下界<br>An Explicit Exponential Lower Bound for Boolean Semantic Read-Once Nondeterministic Branching Programs | 预印本 · Preprint<br>[arXiv:2612.38952v1](https://arxiv.org/abs/2612.38952v1) · [博客 · Blog](https://fishelket.com/an-explicit-exponential-lower-bound-for-boolean-semantic-read-once-nondeterministic-branching-programs/) · [全文 · PDF](pdf/2612.38952v1.pdf) | [6-C](../phase6/units/C.md) · [移位构造 · Shift construction](../phase6/source/BOOLEAN_EXPLICIT.md) | [组合证明 · Counting](../phase6/source/BOOLEAN_ONCE_PAPER.md) · [Lean](../phase6/source/lean/Ports.lean) |
| [II](PLAN.md#p2) | 部分正则接口的有理幂空间谱<br>Rational Powers in Partial Regular Relations | 作者公开稿 · Revised manuscript<br>[博客 · Blog](https://fishelket.com/work/rational-powers-in-partial-regular-relations/) · [全文 · PDF](pdf/rational-powers-in-partial-regular-relations.pdf) | [07](../notes/06-07-interfaces/07_spectrum.md) | [程序 · Code](../src/spectrum.py) · [数据 · Data](../data/spectrum.json) |
| [III](PLAN.md#p3) | 二元传导链与超立方体支配数<br>Binary Mediation Chains and Hypercube Domination | 作者公开稿 · Working paper<br>[博客 · Blog](https://fishelket.com/work/binary-mediation-chains-and-hypercube-domination/) · [全文 · PDF](pdf/binary-mediation-chains-and-hypercube-domination.pdf) | [19](../notes/15-19-recovery/19_path.md) · [19b](../notes/15-19-recovery/19b_adjacent.md) · [19c](../notes/15-19-recovery/19c_missing.md) | [程序 · Code](../src/missingpath.py) · [数据 · Data](../data/missingpath.json) |
| [IV](PLAN.md#p4) | Ulam–Kac 加法过程的对数不变原理<br>A Logarithmic Invariance Principle for the Ulam–Kac Adder | 作者公开稿 · Author-posted manuscript<br>[博客 · Blog](https://fishelket.com/work/a-logarithmic-invariance-principle-for-the-ulam-kac-adder/) · [全文 · PDF](pdf/ulam-kac.pdf) | [6-D](../phase6/units/D.md) · [过程极限 · Process limit](../phase6/source/CHAINS.md) | [证明复核 · Review](../phase6/source/CHAIN_REVIEW.md) · [耦合 · Coupling](../phase6/source/scripts/audit_coupling.py) |
| [V](PLAN.md#p5) | 观测成本未知且与结果相关时的极小极大均值估计<br>Minimax Mean Estimation under Unknown and Informative Observation Costs | 作者公开稿 · Author-posted manuscript<br>[博客 · Blog](https://fishelket.com/work/minimax-mean-estimation-under-unknown-and-informative-observation-costs/) · [全文 · PDF](pdf/minimax-mean-estimation.pdf) | [10k](../notes/10-observation/10k_tails.md) · [10l](../notes/10-observation/10l_retries.md) | [程序 · Code](../src/retry.py) · [数据 · Data](../data/retry.json) |
| [VI](PLAN.md#p6) | 非确定性对数空间中重读预算的严格常数因子层次<br>Strict Constant-Factor Hierarchies for Reread Budgets in Nondeterministic Logspace | 预印本 · Preprint<br>[arXiv:2612.42041v1](https://arxiv.org/abs/2612.42041v1) · [博客 · Blog](https://fishelket.com/work/strict-constant-factor-hierarchies-for-reread-budgets-in-nondeterministic-logspace/) · [全文 · PDF](pdf/2612.42041v1.pdf) | [7B](../research/phase7b/README.md) · [比例层次 · Rates](../research/phase7b/RATES.md) | [成果清单 · Register](../research/phase7b/REGISTRY.md) · [形式化范围 · Formal scope](../research/phase7b/FORMAL.md) |

### 复核提示 · Notes for reviewers

- [I 与 VI](AUDIT.md#p6)　VI 的定理 5.2 可独立于下界检查。定理 6.5 使用 I 的非一致下界，详见[依赖关系](../research/phase7b/DEPENDENCIES.md)及 VI 第 8 节。<br>
  VI, Theorem 5.2 is independent of the lower bound. Theorem 6.5 uses the nonuniform bound from I. See the [dependencies](../research/phase7b/DEPENDENCIES.md) and VI §8.
- [V 与 XI](AUDIT.md#p11)　V 估计结果均值，XI 检测和估计零点质量。个体上限下的几何重试均值问题单列为 [F14](RESERVE.md#r11)。<br>
  V estimates an outcome mean. XI tests for and estimates a zero atom. [F14](RESERVE.md#r11) covers mean estimation with capped geometric retries.
- 引用时请注明版本。博客未标版本的稿件可用[核对表中的日期和文件校验值](AUDIT.md#versions)定位。<br>
  Cite the version reviewed. For unversioned texts, the [date and file digest](AUDIT.md#versions) identify the copy.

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
