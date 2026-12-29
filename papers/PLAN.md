# 分批论文计划 · Paper plan

[论文索引 · Papers](README.md) · [分批计划 · Plan](PLAN.md) · [成果去向 · Map](MAP.md) · [备选与归档 · Reserves](RESERVE.md) · [研究计划 · Research](TREE_QUERY_PLAN.md)

[第一批 I–VI](#batch1) · [第二批 VII–XII](#batch2) · [第三批 XIII–XVIII](#batch3) · [第四批 XIX–XXIV](#batch4) · [收尾规则 · Completion](#finish)

**按问题组织写作。** 每篇列出核心材料、论文要回答的问题和最先需要核查的条件。标题和学科代码在公开前均为建议。已公开论文的正式版本见[索引](README.md)，公开稿的范围以原文为准。复核状态沿用原材料，计划中的结论均需独立核查。<br>
**Organize each paper around a question.** The briefs identify sources, scope and the first review task. Working titles and subject codes are provisional. Public texts govern their own scope. A writing plan does not change evidence grades.

代码按[学科分类](https://arxiv.org/category_taxonomy)列出，首项为建议主类，后项为可选交叉方向。[I](https://arxiv.org/abs/2612.38952v1) 与 [VI](https://arxiv.org/abs/2612.42041v1) 采用实际登记的主类。<br>
The first arXiv code is the suggested primary category, followed by any proposed cross-list. I and VI use their registered primary subjects.

## 按研究领域查找 · Browse by subject

| 领域 · Subject | 论文 · Papers |
|---|---|
| 分支程序、求值与单调复杂度 · Branching programs, evaluation and monotone complexity | [I](PLAN.md#p1) · [VI](PLAN.md#p6) · [VIII](PLAN.md#p8) · [XV](PLAN.md#p15) · [XVII](PLAN.md#p17) · [XXI](PLAN.md#p21) · [XXIV](PLAN.md#p24) |
| 自动机、形式语言与通信 · Automata, formal languages and communication | [II](PLAN.md#p2) · [X](PLAN.md#p10) · [XII](PLAN.md#p12) · [XIV](PLAN.md#p14) · [XIX](PLAN.md#p19) · [XXIII](PLAN.md#p23) |
| 历史修订与重开 · Revision and reopening | [XIII](PLAN.md#p13) · [XXII](PLAN.md#p22) |
| 概率极限与随机组合结构 · Probability and random combinatorial structures | [IV](PLAN.md#p4) · [VII](PLAN.md#p7) |
| 多环境决策与有限记忆 · Decisions under multiple environments and limited memory | [IX](PLAN.md#p9) · [XVI](PLAN.md#p16) |
| 识别、估计与抽样 · Identification, estimation and sampling | [III](PLAN.md#p3) · [V](PLAN.md#p5) · [XI](PLAN.md#p11) · [XVIII](PLAN.md#p18) · [XX](PLAN.md#p20) |

<a id="batch1"></a>

## 第一批 I–VI　六篇已公开 · All six papers are public

[逐篇核对](AUDIT.md)记录原始材料、定稿增量和证明范围。公开版本及链接见[索引](README.md#first)。<br>
See the [audit](AUDIT.md) for sources, extensions and proof status, and the [index](README.md#first) for the texts.

<a id="p1"></a>

### I　布尔语义只读一次非确定性分支程序的指数下界
*An Explicit Exponential Lower Bound for Boolean Semantic Read-Once Nondeterministic Branching Programs* · cs.CC

核心 · Main　[6-C](../phase6/units/C.md)　/　记录 · Record　[7B-A2](../research/phase7b/DEPENDENCIES.md)

- **主线**　[定理 3 与推论 17](AUDIT.md#p1) 分别约束数据位只读一次和小比例重读时的正例覆盖率。<br>**Scope**　Positive coverage with read-once data and a small linear allowance of reread positions.
- **首查**　逐条核对相容接受路径、辅助位重读和 Lean 的有限陈述。<br>**First check**　Check accepting paths, auxiliary rereads and the exact Lean statements.

<a id="p2"></a>

### II　部分正则接口的有理幂空间谱
*Rational Powers in Partial Regular Relations* · cs.CC · cs.FL

核心 · Main　[07](../notes/06-07-interfaces/07_spectrum.md)

- **主线**　[定理 1](AUDIT.md#p2) 把每个长度的问题精确归约到等价的索引问题，给出确定性位数、逐问随机成本的首项和冲突图的精确参数。<br>**Scope**　Exact equivalence to indexing at each length determines the deterministic bit count, the randomized leading term and the graph parameters.
- **首查**　分别核对只回答合法查询、获知整张合法域、还要识别非法输入三种要求。稀疏查询分类留给 XIV。<br>**First check**　Distinguish promised queries, a disclosed domain and explicit rejection. XIV covers sparse queries.

<a id="p3"></a>

### III　二元传导链与超立方体支配数
*Binary Mediation Chains and Hypercube Domination* · math.CO · math.ST

核心 · Main　[19c](../notes/15-19-recovery/19c_missing.md)　/　配套 · Support　[19](../notes/15-19-recovery/19_path.md) · [19b](../notes/15-19-recovery/19b_adjacent.md)

- **主线**　[定理 1 与 7](AUDIT.md#p3) 用超立方体支配数刻画一类代价下的最坏识别损失，并将追加样本的极小极大风险精确归约到伯努利估计。<br>**Scope**　Cube domination controls the sharp loss for a family of costs. The risk with extra samples reduces exactly to Bernoulli estimation.
- **首查**　区分全部删一表、线性重编码后的表及缺少一张指定表。精确总体表和追加样本分开计。<br>**First check**　Compare all deletion tables, linear recoding and withholding the last deletion table. Charge new observations separately.

<a id="p4"></a>

### IV　Ulam–Kac 加法过程的对数不变原理
*A Logarithmic Invariance Principle for the Ulam–Kac Adder* · math.PR

核心 · Main　[6-D](../phase6/units/D.md)

- **主线**　[定理 1.1–1.2](AUDIT.md#p4) 给出固定历史抽样次数下的对数过程极限与首次通过时间。<br>**Scope**　Logarithmic process limits and first passage for a fixed number of draws.
- **首查**　核查泊松耦合、过程紧性和首次通过的尺度。VII 使用不同的抽样律。<br>**First check**　Audit coupling, tightness and passage-time scaling. VII uses a different sampling law.

<a id="p5"></a>

### V　观测成本未知且与结果相关时的极小极大均值估计
*Minimax Mean Estimation under Unknown and Informative Observation Costs* · math.ST

核心 · Main　[10l](../notes/10-observation/10l_retries.md)　/　配套 · Support　[10k](../notes/10-observation/10k_tails.md)

- **主线**　[定理 2.1、2.2、8.1](AUDIT.md#p5) 涵盖一般等待成本下的均值风险与置信区间，以及没有个体上限的几何重试。<br>**Scope**　Mean risk and confidence intervals under general waiting costs, plus geometric retries without an individual cap.
- **首查**　区分逐路径预算和期望预算。个体上限下的几何重试均值定理保留在 [F14](RESERVE.md#r11)，XI 估计零点质量。<br>**First check**　Distinguish pathwise and expected budgets. F14 treats capped geometric mean estimation. XI estimates the zero atom.

<a id="p6"></a>

### VI　非确定性对数空间中重读预算的严格常数因子层次
*Strict Constant-Factor Hierarchies for Reread Budgets in Nondeterministic Logspace* · cs.CC

核心 · Main　[7B-M1](../research/phase7b/PROOFS.md) · [7B-M3](../research/phase7b/RATES.md) · [7B-C3](../research/phase7b/RATES.md)　/　配套 · Support　[7B-M2](../research/phase7b/TRANSFER.md) · [7B-M4](../research/phase7b/ORDER.md) · [7B-M5](../research/phase7b/MACHINES.md) · [7B-C1](../research/phase7b/PROOFS.md) · [7B-C2](../research/phase7b/TRANSFER.md) · [7B-C4](../research/phase7b/ORDER.md)　/　边界 · Scope　[7B-G1](../research/phase7b/ORDER.md) · [7B-G2](../research/phase7b/DEFINITIONS.md) · [7B-R1](../research/phase7b/MACHINES.md)　/　记录 · Record　[7B-A1](../research/phase7b/LITERATURE.md)

- **主线**　[定理 5.2、6.5](AUDIT.md#p6) 给出满足缩放条件的一般尺度饱和判据及超对数、次线性预算的严格常数因子层次。<br>**Scope**　General saturation under admissible rescaling and strict constant-factor hierarchies at eligible superlogarithmic sublinear scales.
- **首查**　分开核对不依赖下界的饱和、调用 I 的严格分离和 7B 的 Lean 覆盖范围。<br>**First check**　Separate lower-bound-free saturation, strict separation using I and the scope of the 7B Lean proofs.

<a id="batch2"></a>

## 第二批 VII–XII　近期写作 · Next manuscripts

XI 4.0 已公开。优先起草 VII、VIII、IX。X 先核勘误，XII 先查小字母表转换先例。<br>
XI v4.0 is public. Start with VII, VIII and IX. Check corrections for X and small-alphabet precedents for XII.

<a id="p7"></a>

### VII　均匀随机压缩树的展开规模、寄存器阶与高度
*Decompression Size, Register Order, and Height of Uniform Random Compacted Trees* · math.CO · math.PR

核心 · Main　[6-E](../phase6/units/E.md)

- **主线**　固定有序元数下，展开叶数的对数和寄存器阶为立方根量级，高度为三分之二次幂量级。整数矩递推入附录。<br>**Scope**　At fixed arity, log leaf count and register order grow as $n^{1/3}$ and height as $n^{2/3}$. Include moment recurrences.
- **首查**　先从同构类均匀分布重建后序抽样律，再分别审计典型量和矩。只主张增长阶。<br>**First check**　Reconstruct uniform sampling of isomorphism classes. Check typical size and moments separately.
- **对照 · Compare**　[Wallner §8.1](https://link.springer.com/article/10.1007/s00026-026-00816-y)

<a id="p8"></a>

### VIII　非确定性语义增量 GEN 的最优状态规模
*Tight State Bounds for Nondeterministic Semantic-Incremental Generation* · cs.CC

核心 · Main　[6-A](../phase6/units/A.md)　/　边界 · Scope　[6-G](../phase6/units/G.md)

- **主线**　单值全表的名字数为 $N$，目标状态规模为 $2^{\Theta(N\log\log N/\log N)}$。主张依赖所有相容到达前缀。<br>**Scope**　Matching state bounds for total tables, measured in universe size N, under the consistent-prefix restriction.
- **首查**　对照原始增量定义，检查失败前缀和每条出边。整数下界与外部黑卵石上界分别列证。<br>**First check**　Verify failed prefixes and outgoing tests. Separate the finite lower bound from the black-pebbling upper bound.
- **对照 · Compare**　[Wehr §5](https://arxiv.org/pdf/1101.2705#page=9) · [Gál, Koucký & McKenzie, Def. 3.6](https://doi.org/10.1007/s00224-007-9049-y)

<a id="p9"></a>

### IX　有限多环境决策中期望时间的迭代对数层次
*An Iterated-Logarithm Hierarchy for Expected Decision Time in Finite Multi-Environment MDPs* · cs.LO

核心 · Main　[08c](../notes/08-evidence/08c_layers.md)　/　配套 · Support　[08b](../notes/08-evidence/08b_adaptive.md) · [08e](../notes/08-evidence/08e_noise.md) · [08f](../notes/08-evidence/08f_switches.md) · [08g](../notes/08-evidence/08g_latency.md)

- **主线**　在固定有限模型中判定小错误下最坏期望次数的迭代对数阶，给出两个环境实现任意固定层的构造。<br>**Scope**　Classify worst-case expected time at small error and realize each fixed level with two environments.
- **首查**　审计首次越界后的续策和真实支持。已有极限可达性作前提，控制器状态数留给 XVI。<br>**First check**　Check continuation at first exit and true support. Use known limit-sure reachability. Leave memory to XVI.
- **对照 · Compare**　[ICALP 2025, Art. 150](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2025.150)

<a id="p10"></a>

### X　树上标记查询的常数与线性空间门槛
*Constant versus Linear Space Thresholds for Marked Tree Queries* · cs.FL · cs.CC

核心 · Main　[05j](../notes/05-automata/05j_pair_witness.md) · [05n](../notes/05-automata/05n_trichotomy_r6_const.md) · [05o](../notes/05-automata/05o_multimark_fixed_d.md)　/　配套 · Support　[05i](../notes/05-automata/05i_strahler.md)　/　边界 · Scope　[05m](../notes/05-automata/05m_phase4_repair.md)

- **主线**　对 $s$ 状态机器，零误差单标记情形下非常数与线性空间的最大有限分支阈值分别为 $\Theta(s^3)$、$\Theta(s^2)$。多标记另给直接判据。<br>**Scope**　Compare cubic and quadratic branching thresholds for exact single marks and give tests for multiple marks.
- **首查**　先读 05m 勘误。把增长三分性作为已有工具的应用，区分四次截断上界与紧界。<br>**First check**　Apply 05m first. Credit prior growth theory and distinguish the quartic cutoff from tight bounds.
- **对照 · Compare**　[Gallot, Lhote & Nguyên, Cor. 3.11](https://arxiv.org/pdf/2501.10270#page=25) · [Q5.1 另案 · Separate research plan](TREE_QUERY_PLAN.md)

<a id="p11"></a>

### XI　几何混合中零点质量的检测与估计
*Detection and Estimation of a Zero Atom in Geometric Mixtures under Adaptive Budgets* · math.ST

核心 · Main　[10o](../notes/10-observation/10o_detect.md) · [10p](../notes/10-observation/10p_mass.md)　/　配套 · Support　[10n](../notes/10-observation/10n_arrivals.md)　/　借用 · Tools　[10m · F14](RESERVE.md#r11)

- **主线**　[公开稿 4.0](AUDIT.md#p11) 比较零点质量的检测与估计。定理 2.6 推广无上限估计，定理 2.7 给出快速衰减包络下的深度门槛。<br>**Scope**　Detection versus estimation of a zero atom. Theorem 2.6 extends uncapped estimation. Theorem 2.7 treats depth thresholds for a rapidly decreasing family.
- **首查**　区分定理 2.1–2.2 的固定倍增包络、2.6 的充分深度和 2.7 的对数阶。<br>**First check**　Separate fixed doubling envelopes, the sufficient cap in 2.6 and the log-scale bounds in 2.7.
- **对照 · Compare**　[V §8](https://fishelket.com/work/minimax-mean-estimation-under-unknown-and-informative-observation-costs/) · [Lee & Valiant](https://arxiv.org/abs/1904.09228)

<a id="p12"></a>

### XII　固定字母表下双向无歧义自动机的 Hankel 秩
*Hankel Rank of Two-Way Unambiguous Automata over Fixed Alphabets* · cs.FL

核心 · Main　[6-TW](../phase6/units/TW.md)

- **主线**　把分块公式和固定窗口证明合写，聚焦特征零、固定字母表大小至少为二时的最大秩 $3^{n+o(n)}$。<br>**Scope**　Combine block and window arguments around base 3 at fixed alphabet size in characteristic zero.
- **首查**　复查穿越记录唯一性和二元构造，并与小字母表机器转换逐项比较。秩界本身不给出等价机器。<br>**First check**　Audit crossing uniqueness and binary realization. Separate rank from the cost of simulating an automaton.
- **对照 · Compare**　[Petrov, Petrov & Okhotin](https://arxiv.org/abs/2312.05909) · [Geffert & Okhotin](https://doi.org/10.1007/978-3-032-02602-6_13) · [TW 复核 · Review](../phase6/TW_REVIEW.md)

<a id="batch3"></a>

## 第三批 XIII–XVIII　专题整合 · Thematic papers

按独立定理组织早期参数分类、反馈与审计工作。XV 的两个假设先共用一张模型对照表。<br>
Group the parameter, feedback and audit results by theorem. Begin XV with a table contrasting the two witness requirements.

<a id="p13"></a>

### XIII　限幅累加器的修订空间与宽度分界
*Space Thresholds for Revisions of Clipped Accumulators* · cs.DM · cs.CC

核心 · Main　[01b](../notes/01-04-history/01b_exact.md) · [03b](../notes/01-04-history/03b_width.md) · [03c](../notes/01-04-history/03c_budget.md) · [03d](../notes/01-04-history/03d_order.md)　/　配套 · Support　[Base 03](../baseline/03_dynamics.md) · [Base 04](../baseline/04_revision.md) · [02](../notes/01-04-history/02_profile.md) · [02b](../notes/01-04-history/02b_segments.md) · [03](../notes/01-04-history/03_blocks.md)　/　边界 · Scope　[01](../notes/01-04-history/01_review.md)

- **主线**　从基线的两步修订反例出发，统一分析同号、异号、恰好与至多预算及撤销次序。<br>**Scope**　Classify storage by width, signs, edit order and exact versus upper edit budgets.
- **首查**　闭式作引理。单列实步长临界点、固定门限与查询承诺，分开有理和无理步长比。<br>**First check**　Use the closed form as background. Check critical widths, thresholds and rational versus irrational steps.

<a id="p14"></a>

### XIV　单点与区间承诺查询的通信成本
*One-Way Communication for Promised Point and Interval Queries* · cs.CC · cs.FL

核心 · Main　[06c](../notes/06-07-interfaces/06c_onepoint.md) · [06d](../notes/06-07-interfaces/06d_intervals.md)　/　配套 · Support　[04](../notes/01-04-history/04_information.md) · [06](../notes/06-07-interfaces/06_graphs.md) · [06b](../notes/06-07-interfaces/06b_type_levels.md)

- **主线**　当候选问题总数至多线性时，并列精确、公币和私币成本，再用区间问题检验五档分类的边界。<br>**Scope**　Compare exact, public-coin and private-coin costs with a linear query pool. Test the limits on intervals.
- **首查**　把跨全部历史的候选并集与逐行合法数分开。[II](AUDIT.md#p2) 给出实现指定指数的构造，未覆盖这里的稀疏查询分类。<br>**First check**　Count the union of queries across histories separately from each row’s domain. II constructs examples for specified exponents. The sparse-query classification remains here.

<a id="p15"></a>

### XV　布尔 DAG 求值中的真实地址见证
*Actual-Address Witnesses for Boolean DAG Evaluation* · cs.CC

核心 · Main　[6-B](../phase6/units/B.md) · [6-J](../phase6/units/J.md)　/　配套 · Support　[6-X](../phase6/units/X.md)　/　边界 · Scope　[6-RU](../phase6/units/RU.md)

- **主线**　比较每条成功路径都读真实地址与每个正例只需一条真实地址见证。并列状态下界与覆盖界。<br>**Scope**　Contrast all accepting walks with one honest witness per positive using size and coverage bounds.
- **首查**　分别列出 B、J 的图族和量词。独立审查提升引理，不能把特定分层图的上界外推。<br>**First check**　Keep B and J’s graph families distinct. Audit lifting and restrict the upper bound to its graph family.

<a id="p16"></a>

### XVI　无外部时钟的控制器与多重截止保证
*Controller Memory under Multiple Deadlines without an External Clock* · cs.LO

核心 · Main　[08i](../notes/08-evidence/08i_clock.md) · [08j](../notes/08-evidence/08j_joint.md)　/　配套 · Support　[08d](../notes/08-evidence/08d_patience.md) · [08h](../notes/08-evidence/08h_memory.md)

- **主线**　以控制器状态数为资源，比较硬截止、等待尾部和多个分离时间尺度的联合要求。<br>**Scope**　Classify controller memory under hard deadlines and simultaneous tail guarantees at separated scales.
- **首查**　核对均匀化只用于判定，执行时沿用原概率。说明内部随机性和计时的费用。<br>**First check**　Use uniformization only for the test. Account for the clock and randomness in the original process.

<a id="p17"></a>

### XVII　区分完美匹配与奇割的单调坐标数
*Monotone Coordinates for Separating Perfect Matchings from Odd Cuts* · cs.CC · math.CO

核心 · Main　[6-F](../phase6/units/F.md)

- **主线**　在每个坐标有电路规模上限时，求保持单调可分性的最少输出位，并研究取等结构。<br>**Scope**　Bound the number of coordinates under a per-coordinate circuit limit and study equality cases.
- **首查**　先核对从二分图到普通图的推广。取等结论保留分布和近似条件，勿作逐输入刚性。<br>**First check**　Check the extension beyond bipartite graphs. State the distribution and error in the stability result.
- **对照 · Compare**　[单调电路先例 · Monotone circuit comparison](https://arxiv.org/abs/2507.16105)

<a id="p18"></a>

### XVIII　事后选题与再次取样的双预算界
*Two-Stage Sampling under Adaptive Query Selection* · math.ST · cs.LG

核心 · Main　[10w](../notes/10-observation/10w_jointaudit.md)　/　配套 · Support　[10s](../notes/10-observation/10s_ownership.md) · [10t](../notes/10-observation/10t_sampling.md) · [10u](../notes/10-observation/10u_selection.md) · [10v](../notes/10-observation/10v_reopen.md)

- **主线**　刻画预先抽样和见题后复核的成本，比较固定问题、按报告选题和多个区间的并集查询。<br>**Scope**　Trade initial samples against fresh checks after a query is selected from a report.
- **首查**　固定谁看到报告及公共随机性，核对停止规则。精确档案位数作对照，与样本数分开。<br>**First check**　Specify access to the report and public randomness. Audit stopping rules and keep storage distinct from samples.

<a id="batch4"></a>

## 第四批 XIX–XXIV　收尾与去重 · Consolidation

动笔前对照前面批次的实稿。若主结论已被覆盖，把余下引理、反例或复算材料并回相关稿件，记录去向。<br>
Check actual earlier manuscripts first. If a main result is already covered, merge the remaining lemmas, examples or checks and record the destination.

<a id="p19"></a>

### XIX　同步词自动机何时需要线性摘要
*Linear-Space Criteria for One-Way Summaries of Regular Word Relations* · cs.FL · cs.CC

核心 · Main　[05](../notes/05-automata/05_local_codes.md) · [05b](../notes/05-automata/05b_anchors.md) · [05d](../notes/05-automata/05d_background.md) · [05e](../notes/05-automata/05e_dense.md)　/　配套 · Support　[05c](../notes/05-automata/05c_growth.md)　/　待解 · Open　[05f](../notes/05-automata/05f_unfinished.md)

- **主线**　以可重复探针、最小标记预算和稠密全定义问题的方向判据，刻画何时必须保存线性位。<br>**Scope**　Use repeatable probes, mark budgets and directional tests to characterize linear space.
- **首查**　分清部分稀疏与全定义稠密两套假设。05f 的迭代改进仍待证明。<br>**First check**　Separate sparse promises from total dense queries. Keep the proposed iteration in 05f open.

<a id="p20"></a>

### XX　偏序干预的相容性与最小反驳证书
*Compatibility and Minimal Refutations under Partially Ordered Interventions* · math.ST · math.CO

核心 · Main　[10d](../notes/10-observation/10d_paths.md)　/　配套 · Support　[10](../notes/10-observation/10_prediction.md) · [10b](../notes/10-observation/10b_doses.md) · [10c](../notes/10-observation/10c_poset.md) · [10e](../notes/10-observation/10e_cost.md) · [10r](../notes/10-observation/10r_staircase.md)　/　边界 · Scope　[10q](../notes/10-observation/10q_access.md)

- **主线**　从全序的有限检验推广到给定偏序，求揭示矛盾所需的制度数与最小偏离比例。<br>**Scope**　Determine the number of regimes needed to refute compatibility and bound the minimum deviation.
- **首查**　写清单调性、区间观测及联合限制。10q、10r 用于展示改变机制或读权后的区别。<br>**First check**　State monotonicity and observation assumptions. Use 10q and 10r as changes of model.

<a id="p21"></a>

### XXI　生成关系与 Odd 的负查询下界
*Negative-Probe Lower Bounds for Relational Generation and Odd* · cs.CC

核心 · Main　[6-M](../phase6/units/M.md) · [6-N](../phase6/units/N.md)　/　配套 · Support　[6-L](../phase6/units/L.md)　/　边界 · Scope　[6-R](../phase6/units/R.md)

- **主线**　用共同的投影与覆盖方法，研究接受见证至少要检查多少个不同零位。<br>**Scope**　Use projection and coverage to bound distinct zero probes on accepting witnesses.
- **首查**　保留 RELGEN 轨道与 Odd 匹配分布的差异。核对代价最小的见证，勿从负查询数推出一般状态下界。<br>**First check**　Separate the two distributions and minimize cost over witnesses. Do not infer unrestricted state lower bounds.

<a id="p22"></a>

### XXII　重开反馈链能节省多少存储
*Storage Savings from Reopening Feedback Chains* · cs.IT · cs.FL

核心 · Main　[15](../notes/15-19-recovery/15_release.md) · [16](../notes/15-19-recovery/16_savings.md)　/　配套 · Support　[08](../notes/08-evidence/08_evidence.md)

- **主线**　恢复整词时，给出固定重开次数的存储分类、线性系数及节省位数的二阶项。<br>**Scope**　Classify full-word recovery under reopening and quantify leading and second-order storage savings.
- **首查**　列明可选起点、每次重置和稳定历史条件，核对随重开次数增长的误差项。<br>**First check**　State the allowed starts and reset rule. Track the error term when the number of reopenings grows.

<a id="p23"></a>

### XXIII　受限分支阶下的同形树见证与验证
*Common-Shape Tree Witnesses under Strahler Bounds* · cs.FL · cs.CC

核心 · Main　[05h](../notes/05-automata/05h_tree_pair.md) · [05k](../notes/05-automata/05k_logcfl_boundary.md) · [05l](../notes/05-automata/05l_bounded_witness.md)　/　配套 · Support　[05g](../notes/05-automata/05g_p_vs_nl.md)　/　边界 · Scope　[6-HI](../phase6/units/HI.md)

- **主线**　以共同骨架见证的最小规模和压缩验证为中心，区分构造、验证和无标注求值的复杂度。<br>**Scope**　Bound common-shape witnesses and compare construction, verification and evaluation of compressed trees.
- **首查**　按 05m 修正归约并计入预言机成本。若独立见证定理不足，将证明并入 X 的算法附录。<br>**First check**　Apply 05m and charge oracle work. Merge into X if the witness theorem adds no independent result.

<a id="p24"></a>

### XXIV　含环程序的通信秩与有效环流
*Communication Rank and Productive Cycles in Branching Programs* · cs.CC

核心 · Main　[6-CY](../phase6/units/CY.md) · [6-FL](../phase6/units/FL.md)　/　配套 · Support　[6-PJ](../phase6/units/PJ.md)

- **主线**　对照结构环秩和单个输入实际可用的环，研究极值与实际可达区域的秩界。<br>**Scope**　Relate structural cycle rank to rank bounds on regions used on individual inputs.
- **首查**　区分接受矩阵与拒绝矩阵、任意域与特征二的结论。局部仿射表示只作比较。<br>**First check**　Distinguish acceptance from rejection and general fields from characteristic two. Treat affine models separately.

<a id="finish"></a>

## 怎样收尾 · Completion

1. **逐项决定去向。** 写完一篇，在[论文索引](README.md)登记定稿或公开版本。若并稿，保留原编号，注明并入哪篇和对应章节。暂不成篇的材料写明保留原因和位置。<br>**Record each decision.** Mark a completed or public manuscript in the index. Preserve merged IDs and point to the receiving paper and section. For archived items, record why and where.
2. **核对新增贡献。** 给每篇保留主定理、借用结果、模型限制、证明入口和最小复核材料。尤其核对 I 与 VI、II 与 XIV 与 XIX、V 与 XI、IX 与 XVI、X 与 XXIII。<br>**Distinguish contributions.** Trace each main theorem, inherited result, assumption, proof and check. Review the overlapping groups listed above.
3. **结束本轮。** 24 个编号都有成稿、并稿或归档记录，且[成果去向](MAP.md)都能追溯时，即可关闭本轮写作清单。投稿、录用和后续复核另行跟踪。备选课题和新研究计划可保留到以后。<br>**Close the writing round** once all 24 entries have a manuscript, merger or archive decision and every source is traceable. Track submission, acceptance and further reviews separately. The reserves and future research are optional.

[返回论文索引 · Back to papers](README.md)
