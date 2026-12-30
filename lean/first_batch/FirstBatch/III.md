# III　二元传导链与超立方体支配数

[六篇总览](../README.md) · [编号索引](Index.md)

对应 [2026-12-29 公开稿 Binary Mediation Chains and Hypercube Domination](../../../papers/pdf/binary-mediation-chains-and-hypercube-domination.pdf)。[总入口](III.lean) 使用命名空间 `FirstBatch.III`。

## 结论

原稿的定理 1、命题 2、引理 3、推论 4、命题 5、命题 6、定理 7 均有完整证明。缺列报告、相邻表、有限总体和抽样四个问题使用同一个完整路径费用 `F`。原稿 §4.4 引用的二元半径一覆盖密度极限也已独立证明。没有将该极限、运输强对偶、局部混合可行性或二项估计最优性列为额外假设。

| 公开稿 | Lean 结论 | 文件 |
|---|---|---|
| §1.1、§2、§3.1 的短例 | `Examples.two_decisions`、`two_separations`、`different_checks`、`common_coupling`、`uniform_segment` | [Examples](III/Examples.lean) |
| §2 模型、式 (1) | `realizes_iff`、`min_reads`、`pure_realization`、`pure_iff_pref`、`Adjacent.randomized`、`Adjacent.pure_iff_eta`、`eta_le_F`、`F_le_rho`、`F_one` | [Path](III/Path.lean)、[Cost](III/Cost.lean)、[Randomized](III/Randomized.lean) |
| 定理 1、式 (2)–(3) | `theorem1` 同时给出最大值及先选一个对照分布、再对所有费用和混合权重成立的等式。`theorem1_deleted` 直接使用少一列的联合分布 | [Main](III/Main.lean)、[Marginals](III/Marginals.lean) |
| §3.1、式 (4)–(5) | `diffEquiv`、`assemble_D`、`distance_D`、`pure_iff_dist`、`matching` | [Bits](III/Bits.lean)、[Path](III/Path.lean)、[Matching](III/Matching.lean) |
| §3.1、式 (5) 的网络流证明 | `Network.Flow.middle`、`Network.Flow.complete_optimal`、`Network.minimum_avoids_middle`、`Network.fixed_side`、`Network.Flow.witness`、`Network.maxflow_mincut`、`Network.matching` | [Flow](III/Flow.lean)、[FlowValue](III/FlowValue.lean)、[FlowChange](III/FlowChange.lean)、[FlowCut](III/FlowCut.lean)、[FlowWitness](III/FlowWitness.lean) |
| §3.2 局部可行性 | `Local.disagreement`、`Local.cells_means`、`Local.kimura`、`Local.local_edge`、`glue_chain` | [LocalSupport](III/LocalSupport.lean)、[Kimura](III/Kimura.lean)、[LocalTables](III/LocalTables.lean)、[Glue](III/Glue.lean) |
| §3.2 分数矩阵和极点 | `Perturb.fractional_matrix`、`extreme_iff` 对应分数项的非零双向扰动、极点的整数性。`degree_one_impossible`、`degree_two`、`degree_three`、`one_equation`、`more_edges`、`single_cycle` 和 `even_complementations` 证明各行列的约束、边数、四边或六边单圈和互补顶点的偶性。扰动由混合中一个正质量模式得到，在所有分数位置非零，在其余位置为零，并保持紧方程 | [Perturb](III/Perturb.lean) |
| 命题 2、式 (6) | `proposition2` 汇合 `Adjacent.proposition2` 的全链双向刻画、`feasible_exact` 和 `ranges_exact`。对不可行的表，所有位置均得到空区间 | [Profiles](III/Profiles.lean)、[Adjacent](III/Adjacent.lean)、[Band](III/Band.lean)、[Ranges](III/Ranges.lean) |
| §3.2 允许再次分离 | `Adjacent.attainable_iff`、`mean_rise`、`count_range`、`completion_iff`、`Program.size`、`Program.optimum`、`pure_reports` | [Completion](III/Completion.lean)、[Program](III/Program.lean)、[Randomized](III/Randomized.lean) |
| §4.1、式 (7)–(8) | `table_shift`、`shift_table`、`table_tv`、`optimal`、`weak_dual`、`strong_dual`、`F_sensitivity`，包含零质量路径 | [Finite](III/Finite.lean)、[Transport](III/Transport.lean)、[Deletion](III/Deletion.lean)、[Cost](III/Cost.lean) |
| §4.1、§5.1 的符号选择 | `conflicts_add`、`r_flip_both`、`translated_coupling`、`F_translated`、`orient_reports`。同时翻转两臂的同一组坐标会保留各次分离、最优费用及总变差距离。选择报告中奇校验的位移可反转式 (7) 的符号 | [Translated](III/Translated.lean) |
| §4.2、式 (9)、引理 3 | `Layout.grid_injective`、`grid_surjective`、`lemma3`、`slice_bound`、`Layout.upper`，两种符号方向都成立 | [Blocks](III/Blocks.lean)、[Slice](III/Slice.lean)、[Cube](III/Cube.lean)、[Rounding](III/Rounding.lean) |
| §4.3、式 (10) | `Layout.obstruction_lower` 对所有有正质量的对照路径成立。`Layout.extremizer`、`Construction.attain`、`original_construction`、`deleted_uniform` 给出共同达到界的分布及其报告 | [Attainment](III/Attainment.lean)、[Main](III/Main.lean)、[Marginals](III/Marginals.lean) |
| §4.4、图 1 | `gamma_volume`、`hamming_code`、`loss_bounds`、`perfect_loss`、`Examples.antipodes`、`figure_one`、`fifteen`，含 16,384 个体中的 14,336 例 | [Cube](III/Cube.lean)、[Values](III/Values.lean) |
| §4.4 的汉明码标号 | `Hamming.prefix_code` 把全部非零向量在前 $m=2^k-1$ 个坐标上各用一次，其后全为零，证明线性满射、核的基数 $2^{n-k}$ 和支配性 | [PrefixCode](III/PrefixCode.lean) |
| §5.1 的前缀基底 | `prefixBasis_apply` 和 `prefixBasis_repr` 给出基向量与系数。`prefixes_form_basis`、`prefix_parity_blocks` 证明线性无关、张成与两种奇偶块非空 | [PrefixBasis](III/PrefixBasis.lean) |
| 图 1 的八个顶点 | `Examples.figure_one_paths`、`Examples.figure_one_dimensions` 在 $d=6,7$ 的每个固定短块上逐点核实翻转前的分离数都是 0，翻转后有 6 个点分离一次，两个对极点仍为 0 | [FigureOne](III/FigureOne.lean) |
| §4.4 渐近式 | `covering_density` 对所有自然数维度的极限成立，`lambda_equivalent` 得到原稿的等价无穷小 | [Cover](III/Cover.lean)、[Powers](III/Powers.lean)、[Scale](III/Scale.lean)、[Asymptotic](III/Asymptotic.lean) |
| §5.1、推论 4 | `mask_parity`、`dimension_lower`、`original_dimension`、`original_minimizes`、`corollary4`、`corollary4_deleted`、`Examples.dimension_delta`、`recoding_four` | [Encoding](III/Encoding.lean)、[Main](III/Main.lean)、[Values](III/Values.lean) |
| §5.2、命题 5 | `move_excess`、`one_table_upper`、`proposition5`、`proposition5_deleted`、`hidden_from_pairs`。最后一项允许给出所有二元边际和完整对照分布 | [Partial](III/Partial.lean)、[Marginals](III/Marginals.lean)、[Adaptive](III/Adaptive.lean) |
| §5.2 具体取等构造 | `Withheld.Even.witness` 依照原文固定对照前缀均匀取偶校验串。治疗路径先取全补，再翻转任意预先指定的前缀位。`old_law`、`new_law` 给出两组相反的前缀奇偶性。命题 5 的首个证明 `Withheld.construction` 固定初始治疗前缀为偶校验，偶数长度时两种证人选取不同，均达到同一个最优值 | [TranslatedWithheld](III/TranslatedWithheld.lean) |
| §6 可行线段、费用范围和自适应观察 | `segment_formula`、`Ends.exact_interval`、`F_lipschitz`、`F_mix`、`exact_range`、`Tree.indistinguishable` | [Segment](III/Segment.lean)、[Main](III/Main.lean)、[Cost](III/Cost.lean)、[Samples](III/Samples.lean)、[Adaptive](III/Adaptive.lean) |
| §6.1、命题 6 | `population_iff`、`population_step`、`population_family`、`rank_unique`、`send_iff`、`proposition6`。宽度取最大值，所需位数取最小值 | [Population](III/Population.lean)、[Counts](III/Counts.lean) |
| §6.2、定理 7、式 (11) | `parity_observations`、`simulation`、`reduction`、`theorem7`、`theorem7_raw_square`。两种观察方案都允许实数值随机化估计量 | [Samples](III/Samples.lean)、[Decisions](III/Decisions.lean)、[Reduction](III/Reduction.lean)、[Minimax](III/Minimax.lean) |
| §6.2、式 (11) 的边界 | `rawBern_zero`、`theorem7_zero`、`theorem7_one`。当 $\Lambda_d=0$ 时，两种观察方案的最小最大风险均为 $\ell(0)$，特别包含 $d=1$ | [ZeroLoss](III/ZeroLoss.lean) |
| §6.2 计算奇偶所需的访问 | `Tree.parity_requires_all`、`all_parities_require_all`、`half_on_missed`、`uniform_parity_guess`。即使交错、自适应地访问独立个体，精确计算任一个体的奇偶校验仍要读遍该个体的坐标。全体输入均匀时，漏读事件内猜对和猜错的概率质量相等 | [TranslatedParity](III/TranslatedParity.lean) |
| §6.2 平方损失与后验均值 | `shrink_risk`、`Prior.posterior`、`Prior.posterior_mean`、`Prior.posterior_optimal`。另有用罗尔定理证明的 `zero_cross_term`、`bern_square_minimax`、`theorem7_square` | [Binomial](III/Binomial.lean)、[Prior](III/Prior.lean)、[Square](III/Square.lean) |
| §6.2 原文的贝塔先验证明 | `Prior.update`、`Prior.predictive_total`、`Prior.posterior_expectation`、`Prior.posterior_random`、`Prior.bayes_identity`、`Prior.least_favorable`、`Prior.lower`、`Prior.theorem7_raw_square`，含零样本及任意随机化输出 | [PriorLaw](III/PriorLaw.lean)、[PriorUpdate](III/PriorUpdate.lean)、[PriorMoments](III/PriorMoments.lean)、[PriorRisk](III/PriorRisk.lean)、[PriorMinimax](III/PriorMinimax.lean) |
| §6.2 置信度 | `empirical_tail`、`bern_test`、`confidence_order`。原文范围内最小样本数与给定尺度之比在 $[1/216,9]$ 内 | [Concentration](III/Concentration.lean)、[Testing](III/Testing.lean)、[Confidence](III/Confidence.lean) |

## 读法及证明选择

- `Word d` 是从 `Fin d` 到 `ZMod 2` 的函数，首位下标为 0。差分向量按原稿的 0 至 $d$ 编号。`Law X` 是有限集合上质量总和为 1 的非负实向量。`table p i x` 用原路径作下标，给出删列后对应格子的总质量。`deleted_cell` 和 `deletions_iff` 证明它与实际删列推前分布等价。
- 命题 2 中取 $d=n+1$。`Tables` 记两臂各时点均值和相邻不等概率。三项均值唯一确定一张二元表，`consecutive_identified` 证明这种记法保留完整相邻表。`Consistent` 要求单时点均值在单位区间内且每张相邻表均可行。`completion_iff` 证明这恰是任意完整路径补全存在的条件。
- `Meter` 逐项累计实数加减、取负和比较，取最小或最大值算一次比较。全体精确坐标范围用 $6+24(d-1)$ 次，再加一次判断可行性。允许分离时，显式线性规划使用 $2d-1$ 个实变量和 $12d-8$ 条标量不等式。实数比较采用经典数学语义，操作次数不涉及具体数值格式的位复杂度。
- 式 (5) 有两条独立证明。`matching` 使用从紧凸集分离导出的运输对偶和共同偏移取整。共同偏移只需在有限个取整阈值处分段。`Network.matching` 使用下述网络流证明。局部 Kimura 混合通过从非负且相容的表中反复减去一个有正质量的二元模式证明，每次严格减少正质量格子数。
- 外引 [6] 在此只需二元半径一的结论。分组构造采用 [Cohen 等《Covering Radius 1985–1994》§3](https://www.researchgate.net/publication/261264974_Covering_radius_1985-1994) 的字母表转换思路。形式证明以 $3^k$ 元域上的射影点分组，用一次翻转实现组内任意新符号，另留二进制校验位调整长度。`Cover.nearby` 从归一化的 3 的幂中选取相近两项，`Cover.lengths` 将构造放入每个充分大的二元立方体。这个推导不需要素数分布估计。
- 自适应观察的结论对固定独立随机种子逐点成立，允许交错读取有限个独立个体。定理 7 的随机化用每个观察值下任意的实数 Borel 概率分布表示。公开表是确定的输入。原始损失使用非负扩展实数积分，允许个别规则的风险无穷大。`projected_minimax` 证明投影前后最小最大风险相同。[ConfidenceRaw](III/ConfidenceRaw.lean) 的 `raw_reduction` 在每个非负风险阈值上核实原始估计量能否达到该阈值。`confidence_order_raw` 给出两种观察方案下未投影估计量的最小样本数，常数仍为 $1/216$ 与 $9$。

### 公开输入的联合可测性

[PublicBorel](III/PublicBorel.lean) 的 `Public.theorem7_borel` 与 `Public.theorem7_borel_square` 还处理更严格的随机化规则。固定任一样本和实数 Borel 集，要求输出落入该集合的概率关于公开输入 $(p,D)$ 联合 Borel 可测。`Public.fromBern_kernel`、`Public.simulate` 为两种观察方案构造这样的概率核，在不可行的公开表上约定输出 0。式 (11) 的一般损失结论和平方风险公式在此限制下仍然成立。

## 式 (5) 的最大流与最小割

以下声明在 `FirstBatch.III.Network` 内。`Flow.edge x y` 表示从治疗路径 $y$ 到对照路径 $x$ 的流量。流量守恒唯一确定另外两层，源点流出的各项为列和，流入汇点的各项为行和。`Flow.source`、`Flow.sink` 分别限制它们不超过 $q(y)$、$p(x)$，`Flow.middle` 证明纯边容量为 2 的约束自动满足。非纯边的流量必须为零。

`route_value` 将任意耦合的纯配对部分送入网络。反过来，`Flow.independent` 构造了一种剩余质量配对，`Flow.complete_optimal` 证明任意配对都能把最大流补成最优耦合。由此 `max_value` 给出最大流量 $1-\eta(p,q)$。

切割源点的代价为 1，切断任意中间弧的代价至少为 2。固定源点一侧的治疗路径集合 $T$ 时，`fixed_side` 和 `neighbor_cut` 给出最小割容量 $1-q(T)+p(N(T))$。`Flow.flexible` 收集能在保持各行流量与原来所有正流量弧的条件下留出源点余量的治疗路径。`Flow.saturated` 证明其邻居在最大流中均已饱和，`Flow.transfer` 将可用余量沿正流量弧传递。`Flow.witness` 用此集合构造与最大流同值的割，得到 `maxflow_mincut` 和式 (5)。这一证明直接处理实数容量。

## 定理 7 的贝塔先验与平方风险

以下声明均在 `FirstBatch.III.Prior` 内。$m>0$ 时令 $a=\sqrt m/2$。`prior` 是正规化的 $\operatorname{Beta}(a,a)$ 概率测度。对于有 $S$ 个 1 的观测串 $w$，`update` 给出任意非负可测函数的后验积分恒等式，后验参数为 $a+S$ 和 $a+m-S$。`predictive` 是该串的先验预测概率，等于后验和先验两个密度正规化常数的比值。所有串的预测概率均为正，且总和为 1。

`posterior_expectation` 证明后验均值为 $s_w=(S+\sqrt m/2)/(m+\sqrt m)$。`posterior_pythagoras` 给出固定估计值偏离 $s_w$ 后的风险增量。`posterior_random` 通过 Tonelli 定理把它推广到任意随机决策。对每个非负尺度 $L$，若 $A_w$ 是看到 $w$ 后的输出分布，`bayes_identity` 在非负扩展实数中证明

$$
\int R_\theta(A)\,d\pi_m(\theta)
=\frac{L^2}{4(1+\sqrt m)^2}
+\sum_w \Pr_{\pi_m}(w)\int L^2(z-s_w)^2\,dA_w(z).
$$

这里 $R_\theta$ 使用原始平方损失。零样本时取 $\pi_0=(\delta_0+\delta_1)/2$ 和 $s_\varnothing=1/2$，相同等式仍成立。`equalizer` 证明正样本量时收缩规则的风险恒定。`empty_risk` 给出零样本时的风险函数，最坏情形在两端点达到。`bayes_equalizer` 和 `bayes_value` 得到上式首项就是最优贝叶斯风险，`least_favorable` 对任意其他先验给出比较。`lower` 用先验平均风险不超过最坏风险得到下界。最后 `bernoulli_minimax` 与式 (11) 在 $L=\Lambda_d$ 时推出 `Prior.theorem7_raw_square`，覆盖完整路径及仅看奇偶校验两种方案。这条证明不调用 `zero_cross_term` 或 `bern_square_lower`。

## 复核

在本 Lean 工程目录运行 `lake build +FirstBatch.III`。用 `import FirstBatch.III` 后的 `#print axioms FirstBatch.III.theorem1` 可查看指定定理依赖。入口及 67 个子模块共 1,456 个定理声明，含自动生成项。Lean 内核重放了 1,959 项逻辑声明，传递公理检查的结果限于 `propext`、`Classical.choice`、`Quot.sound`。目前没有已知的未证明编号结论。
