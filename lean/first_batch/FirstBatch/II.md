# II　部分正则接口的有理幂空间谱

[六篇总览](../README.md) · [编号索引](Index.md)

原文为 [Rational Powers in Partial Regular Relations，2026 年 12 月 29 日版](../../../papers/pdf/rational-powers-in-partial-regular-relations.pdf)。统一入口为 [II.lean](II.lean)，下表省略命名空间 `FirstBatch.II`。在项目中导入 `FirstBatch.II` 即可查看所有结果。

## 主结果

`rational_powers p q hp hq` 的输入只有自然数 `p q` 和 `0 < p`、`p ≤ q`。结论给出一个由 B、L、R 组成的固定表达式 `a`，以及完整的 `TheoremOne p q a.compile`。不需要预先约分。

| 原文 | Lean 中可核对的结论 | 主要文件 |
| --- | --- | --- |
| 定理 1，页 2 | `TheoremOne.regular` 给出一台适用于所有长度的机器。两个字母表均有限。每个正长度上的局部双向归约、确定性通信量、式 (1)、整幂点、首项常数 1 和式 (2) 均在同一个存在性结论中。 | [II.lean](II.lean) |
| 引理 2，页 3 | `Network.path_queries` 对任意非空有限网络族给出最大最小割和 INDEX 双向归约。允许重边，边用独立标识区分。 `Network.min_cut` 和 `Arcs.cut_pack` 给出割的最小性及等势边不交路径族。 | [PathQueries](II/PathQueries.lean)、[Routes](II/Routes.lean)、[Flow](II/Flow.lean) |
| 引理 3，页 4 | `Pattern.synchronous` 是确定性的三值同步机。`Pattern.local_index` 保持每个合法输入对的答案。`Pattern.maximum` 证明所用最大值可达。`Expr.alphabet` 验证两侧每列分别需要至多 2d+1 和 3d+1 位。 | [Pattern](II/Pattern.lean)、[Finite](II/Finite.lean)、[Families](II/Families.lean) |
| 推论 4，页 6 | `conflict_graph` 同时给出团数、分数色数、色数都等于 2 的 k 次方，以及识别全部长度边关系的同步机。`Fractional` 采用非负独立集权重，分数色数取总权重的下确界。 | [Graph](II/Graph.lean)、[Conflict](II/Conflict.lean) |
| 命题 5，页 6 | `promise_gap` 适用于每个非基表达式。公开合法域的成本恰为 1。检查合法性与拒绝非法对的成本均在 n 与 (2d+1)n 之间。随机下界改为 (1−h₂(ε))n，`rate_pos` 保证线性系数为正。 | [Domain](II/Domain.lean)、[Reject](II/Reject.lean)、[Promise](II/Promise.lean) |

[Picking](II/Picking.lean) 还核实了两条具体选择规则。`Network.firstCut_spec` 把路径分解为不含割边的前缀、遇到的首条割边和后缀。`path_queries_first` 用该边在最小割表中的编号读取补零后的消息。`Expr.disclosed_first` 在所有长度之前固定字母序。`Hybrid.firstQuery_some` 刻画合法域中字典序最小的词，`lex_rule` 验证双方选用同一个参考词并按拼接结果解码。空域时参考词为 `none`，消息和解码默认取 0。

## 证明和未编号的论述

| 原文位置 | 结果与实现 |
| --- | --- |
| §1 开头 | [IllustrationOptimal](II/IllustrationOptimal.lean) 的 `Illustration.one_mark` 和 `one_mark_cost` 验证标记一个位置时的精确判定和通信量 n。 |
| §1.1 | [Examples](II/Examples.lean) 中 `square_fixed` 给出固定分块的最小值，`square_cost` 给出最大化后的整平方根。`square_queries` 数出全零方阵上的路径，[Grid](II/Grid.lean) 中 `square_query_words` 进一步证明实际合法查询串恰有 r^(r+1) 个。 |
| §1.1 的选点与消息 | [Illustration](II/Illustration.lean) 为块头和块内格子编号。[IllustrationPaths](II/IllustrationPaths.lean) 的 `Illustration.positions`、`square_words` 证明第 j 个查询恰取第 j 个头和每块的第 j 个格子。固定的 k 个查询串对全部 2^k 个赋值均合法并读回对应位。[IllustrationCut](II/IllustrationCut.lean) 的 `firstSmall_spec`、`square_summary` 验证并列时先选所有块头，再按从左到右的次序选择最短块。 |
| §1.1 的平方根界 | [IllustrationOptimal](II/IllustrationOptimal.lean) 的 `Illustration.square_le_area` 证明 k² ≤ hk ≤ n。`optimal_partition` 给出 r = ⌊√n⌋ 个长度至少为 r 的块，把余数 n−r² 加在最后一块。`padded_summary` 验证各分块共用 r 位消息，末尾补零。 |
| §2，通信模型 | [Network](II/Network.lean) 的 `Reduces` 是两侧各自的全函数。`SameCost.D_eq` 和 `SameCost.random_eq` 由双向归约推出最小成本相同。[Exact](II/Exact.lean) 与 [Random](II/Random.lean) 使用固定长度二进制消息。误差逐个合法对限定。`Rcost.zero` 给出零误差成本。 |
| §2，全定义关系 | [Rows](II/Rows.lean) 的 `Total.reg_equal`、`canonical_reg`、`row_count`、`exact_iff` 证明等价行、最小代表与最少消息数的联系。`partial_failure` 给出部分行的反例。[Growth](II/Growth.lean)、[Progression](II/Progression.lean) 证明 `Reg.growth`。[Total](II/Total.lean) 的 `Total.dichotomy`、`Total.no_intermediate_any` 排除 0 与 1 之间的纯幂。后者接受任意有限状态类型，允许仅在正长度上全定义。 |
| §3.1，式 (3)–(4) | `Net.bundle`、`Net.series`、`Net.parallel` 递归构造边、路径、割及打包。`Net.minimal`、`Net.packing_le` 证明最优性。`Pattern.L_value` 和 `Pattern.R_value` 给出精确的最小值与和。 |
| §3.1，图 1 | [IllustrationFigure](II/IllustrationFigure.lean) 的 `Illustration.figure_one` 适用于任意三个子网络和任意内部路径。在实际输入串上，上图取第二个头并经过全部子网络，下图只经过第二个子网络并在各个新边束各取一条边。 |
| §3.2，轨道和验证 | [Layer](II/Layer.lean)、[Tracks](II/Tracks.lean)、[Blocks](II/Blocks.lean) 处理块首、标记和两侧独立恢复形状。[Canonical](II/Canonical.lean) 的 `Expr.zero_unused` 证明未用字段可全置零。[Scan](II/Scan.lean)、[TrackLang](II/TrackLang.lean)、[BlockLang](II/BlockLang.lean)、[Synchronous](II/Synchronous.lean) 证明同步正则性。跳过子块时依然检查内层块首。`Separated.paths` 对畸形输入也定义本地映射。 |
| §4，式 (5)–(6) | [Partitions](II/Partitions.lean) 的 `Pattern.ordered_L`、`ordered_R` 把最大值写成有序分拆上的优化。[Power](II/Power.lean) 的 `Pair.left`、`right`、`k_upper`、`at_power` 以整数幂不等式证明递推。`expression_exists` 按分母强归纳，`inverse_coprime` 另验互素性。`Pattern.k_mono` 用末块延长证明单调性。[Asymptotic](II/Asymptotic.lean) 证明 `Pair.floor_bounds` 和 `Pair.ratio`。 |
| §4，整数效应 | `twoThirds_six`、`six_floor`、`twoThirds_seven` 分别给出 k₆ = 2、⌊6^(2/3)⌋ = 3、k₇ = 3。 |
| §5，确定性与随机通信 | `index_messages`、`index_D` 给出 INDEX 精确成本。[Lower](II/Lower.lean) 用噪声似然和指数函数切线证明 `index_random_lower`。[Sphere](II/Sphere.lean)、[Moments](II/Moments.lean)、[Binomial](II/Binomial.lean)、[Upper](II/Upper.lean) 通过汉明球面、有限表平均和二项分布给出 `exists_code`、`index_random_upper`、`SameCost.random_bounds`。同一码表适用于所有输入和所有坐标，小长度与零误差单独处理。 |
| §5，第 5 页条件熵证明 | [Information](II/Information.lean) 的 `TapeOn.information`、`Reduces.information` 和 `Expr.entropy_lower` 将每一位的条件熵上界、完整互信息不等式和式 (2) 的下界接到原协议。下面单列证明细节。 |
| §5.1，图和双候选例子 | `coloring_iff` 给出消息类与着色的对应。[Parity](II/Parity.lean) 的 `identify_complete`、`identify_messages`、`identify_random` 验证完全冲突图、精确成本 n 和 b 次公开奇偶校验的误差上界 2^(−b)。 |
| §5.2，二元字母表 | [CodeReg](II/CodeReg.lean)、[Binary](II/Binary.lean)、[BinaryGrowth](II/BinaryGrowth.lean) 中 `Expr.codes` 选用统一码长 b = 3d+1。`Pattern.binary_machine` 检查编码与不足一个码字的末尾零填充。`Pattern.coded_local`、`binary_D` 给出 N ≥ b 时与 ⌊N/b⌋ 的局部等价和精确成本。`Pair.binary_ratio` 给出首项系数 b^(−p/q)。[IllustrationBinary](II/IllustrationBinary.lean) 的 `rational_powers_binary` 将固定机器、编码、双向归约、随机和确定性成本界及渐近等式合为同一存在性定理。 |
| §6，承诺的作用 | `Hybrid.one`、`splice_correct` 把参考查询和当前查询拼接，仅需双方采用相同的固定选择规则。`Pattern.opposite` 给出相同合法域和相反答案。`Expr.legality_hard` 用单点块或单长块嵌入 n 位 INDEX。 |

## 补充核对

[Diagram](II/Diagram.lean)、[Parallel](II/Parallel.lean) 和 [Series](II/Series.lean) 为每种形状给出实际的有向图。顶点包括两个端点和互不相交的内部顶点。并联只识别两对端点，串联只识别一个接点。严格递增的顶点秩排除了重复顶点。[Realization](II/Realization.lean) 的 `Net.Realization` 记录路径的有序边表。[Routing](II/Routing.lean) 的 `routes`、`routes_incidence` 和 `cutValue` 证明路径双射、边的逐项归属和最小割值。每条边都保留了原有标识。

[Shapes](II/Shapes.lean) 中 `Expr.realization` 对所有表达式和形状递归给出上述图。`Expr.shapes_finite`、`shapes_nonempty`、`maximum_cut`、`real_queries` 和 `network_index` 把原文引理 2 接到实际的同步输入上。主定理采用这条归约链。`rational_powers_networks` 同时给出非空有限形状族、最大最小割和两段双向归约。

随机协议允许任意概率空间上的独立随机带和实数权重。[Collapse](II/Collapse.lean) 把有限响应表的分布压缩为实数权重的有限概率律，并反向构造离散概率空间。[Tapes](II/Tapes.lean) 的 `TapeOn.seeded` 支持一般类型层级的概率空间。`Taped` 量化两个独立概率空间，公开模型允许编码器使用解码器可见的随机带，私有模型规定编码器忽略该带。只要求每个固定输入上的输出事件可测。两种模型分别按联合响应表和独立响应表归并。反方向用 [Independent](II/Independent.lean) 的 `random_iff_seeded` 在看到输入前生成独立随机表。

在有限任务上，`random_iff_taped` 和 `tapeCost_eq` 保持完整的可行位数集合及其最小值。`TheoremOne.randomized_tapes` 明确给出可达到的最小位数与式 (2)。`promise_gap_tapes` 给出命题 5 的任意概率空间版本。

## 第 5 页的条件熵证明

下列定义和辅助定理位于 `FirstBatch.II.Information`。输入 Z 在 k 位二进制串中均匀选取，与随机带相互独立。U 为公开种子，M 为消息，长度为 b 位。编码器只接收输入和事先抽取的随机性，所有查询使用同一条消息。

[InformationMutual](II/InformationMutual.lean) 中的 `Bounds` 同时给出每个坐标的最优预测错误率至多 ε、$H(Z_j\mid M,U)\le h_2(\varepsilon)$ 和下列不等式。

$$
b\ge H(M\mid U)\ge I(Z;M\mid U)
  \ge k-\sum_j H(Z_j\mid M,U)
  \ge (1-h_2(\varepsilon))k.
$$

| 原文步骤 | 核对位置 |
| --- | --- |
| 以位计量的熵 | [InformationEntropy](II/InformationEntropy.lean) 中的 `H` 为负二进制对数的加权平均，零概率项贡献为零。`fair_entropy`、`entropy_le_bits`、`entropy_subadditive` 分别给出均匀输入的熵、消息熵上界和任意相关比特的熵次可加性。 |
| 消息和后验 | [InformationChannel](II/InformationChannel.lean) 的 `bayes`、`bayes_mean` 与 `chain_rule` 给出联合概率和联合熵的两种展开。零概率消息的后验可取均匀分布，所有涉及该消息的加权项均为零。 |
| 最优预测和错误标志 | [InformationPrediction](II/InformationPrediction.lean) 的 `optimal_prediction` 证明取较小后验错误率的确定性预测不劣于任意随机预测。`entropy_as_error` 证明已知预测后，错误标志的熵等于待估比特的熵。 |
| 公开种子平均 | [InformationMeasurable](II/InformationMeasurable.lean) 验证后验和最优预测器的可测性及各熵的可积性。`Regular.mutual_message` 证明 $I(Z;M\mid U)=H(M\mid U)-H(M\mid Z,U)$。[InformationJensen](II/InformationJensen.lean) 的 `Regular.bit_entropy_error`、`bit_upper` 与 `information_bound` 用二元熵的凹性和单调性完成证明，涵盖 ε = 0。 |
| 原随机带上的概率 | [InformationTapes](II/InformationTapes.lean) 固定公开种子，按发送方私有带的原分布求消息分布。`posterior_event`、`message_event` 对每个公开可测事件给出联合概率和边际概率等式。`channel_risk` 对每个输入与查询保持错误率。`original_information` 直接适用于原双带模型。 |
| 独立的接收方私有带 | [InformationReceiver](II/InformationReceiver.lean) 的 `three_tape_information` 允许公开种子、发送方私有带、接收方私有带分别取自三个任意概率空间。条件变量 U 只含公开种子。 |
| 有限种子及实际任务 | [InformationFinite](II/InformationFinite.lean) 的 `finite_information` 保留原有限种子的实权重。[Information](II/Information.lean) 中 `Random.information_lower` 处理随机编码器，`Reduces.information` 对整组输入都合法的固定查询应用同一组熵界，`Expr.entropy_lower` 给出所有表达式的通信量下界。 |

## 外部结果及核验范围

| 原文引用 | 处理方式 |
| --- | --- |
| [2] 的经典随机访问码上界 | [Upper](II/Upper.lean) 中 `index_random_upper` 对任意正长度证明所需结论，包含只用编码器私有随机性的实现。下界有两条独立证明。[Lower](II/Lower.lean) 使用似然不等式，[Information](II/Information.lean) 使用原文第 5 页的条件熵论证。 |
| [4] 的单位容量路径与割 | [Flow](II/Flow.lean) 中 `Arcs.cut_pack` 用残量网络和增广路径给出所需版本，任意有限有向重图均可。 |
| [5] 的正则语言计数二分 | [Progression](II/Progression.lean) 中 `Reg.growth` 直接证明所用的多项式界或等差数列上的指数增长。 |
| [3]、[8] 的特征图解释 | [Exact](II/Exact.lean) 的 `coloring_iff` 直接证明所需的消息类与着色对应。 |
| [1]、[6]、[7] | 原文用作研究背景及构造来源，未引入外部定理假设。 |

固定机器和码表由存在性证明给出，部分构造使用经典选择。证明范围为论文的数学结果，未重建所引论文的其余内容。Lean 4.19.0 与 mathlib v4.19.0 下，入口及 66 个子模块共 1,190 个定理声明，含自动生成项。Lean 内核重放了 1,884 项逻辑声明。传递公理检查只得到 `propext`、`Classical.choice`、`Quot.sound`。
