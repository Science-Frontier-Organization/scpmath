# V　观测成本未知且与结果相关时的极小极大均值估计

[论文](../../../papers/pdf/minimax-mean-estimation.pdf) · [Lean 入口](V.lean) · [编号索引](Index.md) · [几何分布与幂律](VGeo.md) · [复验](../README.md)

命名空间为 `FirstBatch.V`。入口的 `minimax`、`confidence` 和 `geometric_retries` 可直接用于自然数预算的实验。`Retry.After.theorem81` 和 `Retry.After.interval81` 还允许成功后继续付费观察独立的成功标志。

## §§1–2　实验和风险

[Model](V/Model.lean) 用 `Case = ℕ × I` 表示 $(T,Y)$，其中 $I=[0,1]$。时间编码 0 表示永不完成，正整数保持原义。上限 `none` 表示无穷，`some 0` 是另一个零额度情形。即使 $T=\infty$，潜在结果仍计入均值。联合律任意，不要求 $T$ 和 $Y$ 独立。[Products](V/Products.lean) 和 [IID](V/IID.lean) 构造每个对象附有独立均匀种子的可数乘积实验。

| 协议层次 | 可核查内容 |
|---|---|
| [Purchase](V/Purchase.lean) | 下界允许提前知道所有成本和种子，只要求期望支出受限。未买到的结果可以任意改动，购买决定和输出保持不变。 |
| [Protocol](V/Protocol.lean) 与 [Plan](V/Plan.lean) | 路径预算分配、支出和可见记录，按序给出每一轮的额度。 |
| [Adaptive](V/Adaptive.lean) | 每个时刻最多给一个对象支付一个单位，允许暂停和恢复。`Plan.execute` 将上界规则编译到这个模型，`adaptive_class` 接入下界。 |
| [Observable](V/Observable.lean)、[ObservableRun](V/ObservableRun.lean) 和 [ObservableAction](V/ObservableAction.lean) | `Online.policy_iff` 刻画可测的在线实现。决策只有空闲和选择对象两种，未到达时只能看到已付时间和未完成标志。 |
| [ObservableReplay](V/ObservableReplay.lean) 和 [ObservableOutput](V/ObservableOutput.lean) | `first_reveal`、`replay_eq`、`evaluate_prefix`、`estimate_tape` 和 `confidence_tape` 从种子与逐次应答回放动作、花费和输出，第一次揭示后不重复读取结果。 |

[RiskOrder](V/RiskOrder.lean) 和 [RiskFormula](V/RiskFormula.lean) 的 `eq21`、`eq22` 证明半径形式与原文的嵌套下确界、上确界等价。每个候选估计量对所有相容总体固定，平方不可积时风险取正无穷。[Minimax](V/Minimax.lean) 的 `theorem21` 统一处理所有包含顺序方案且允许上述下界实验控制的策略类。上界构造不读取边际律 $F$。对 $0<δ\le 1/10$，令 $L=\ln(1/δ)$ 和 $G(b)=A_F(b)+u_D$，入口给出

$$
G(B)/130 \le ρ \le 5G(B),\qquad
G(B/L)/130 \le ρ_δ \le 1331205 G(B/L).
$$

[Comparison](V/Comparison.lean) 的 `eq25` 给出截断半阶矩。已知完整成本边际和只知道可见部分时，[Identification](V/Identification.lean) 和 [VisibleLaw](V/VisibleLaw.lean) 都给出同一闭区间 $[l_D,l_D+u_D]$，包括两端及任一中间点的构造。[Criterion](V/Criterion.lean) 的 `eq27` 在成本几乎处处有限且无上限时给出平方根速率的充要条件。[Tails](V/Tails.lean)、[ReviewTail](V/ReviewTail.lean) 和 [Heavy](V/Heavy.lean) 处理 (2.8)、层蛋糕积分与倒数尾部，并构造均值无穷而半阶矩有限的分布。若把 $F$ 也放进最坏情况，[ReviewGlobal](V/ReviewGlobal.lean) 给出永不到达时的常数量级风险。

## §3 和附录 A　下界

1. [Bernoulli](V/Bernoulli.lean)、[BernLaw](V/BernLaw.lean)、[Tilt](V/Tilt.lean) 和 [Signals](V/Signals.lean) 构造与同一个 $F$ 相容的两种伯努利扰动。`lemma31` 控制一个结果带来的相对熵。
2. [Selection](V/Selection.lean) 以终端可见坐标集描述购得的记录。[Accounting](V/Accounting.lean) 和 [Chain](V/Chain.lean) 在有限坐标上作换测度，再通过可积控制取极限。对数似然增量可正可负。[Tally](V/Tally.lean)、[ExactKL](V/ExactKL.lean) 和 [KLLimit](V/KLLimit.lean) 证明非负条件信息总量、`Selection.exact_chain` 和 `Selection.entropy_limit`。这里相对熵采用对可见有界检验函数的变分表达。
3. [Transcript](V/Transcript.lean) 和 [ReviewPaid](V/ReviewPaid.lean) 的 `Adaptive.eqA1`、`Purchase.eqA1_expected`、`Purchase.eq36`、`Purchase.eq38` 处理截断记录、极限和首次揭示的付费计数。它们涵盖硬预算和期望预算两种情况。
4. [Information](V/Information.lean) 证明 `Purchase.lemma32` 的 $B/(64b)$ 信息界、`proposition31` 和 `corollary31`。[Testing](V/Testing.lean)、[TestingRisk](V/TestingRisk.lean) 及 [ReviewTesting](V/ReviewTesting.lean) 用两点检验导出误差约束。[CapLower](V/CapLower.lean) 的 `proposition32` 利用不可见部分构造观测相同的两个总体。
5. [AppendixA](V/AppendixA.lean) 给出 (A.3)、(A.4)、最小化及 $p=0.9$ 的严格常数。有限最优参数 $\ln(p/(1-p))$ 的范围为 $1/2<p<1$。在 $p=1$ 直接用 `leftTail_one`、`chernoff_one` 证明左尾为零，避免代入无穷参数。

## §§4–5　随机等待和停止平均

[Patience](V/Patience.lean) 用一个独立均匀变量实现截断的生存函数 $P(K\ge j)=j^{-1/2}$，$1\le j\le H$。[Harmonic](V/Harmonic.lean)、[Round](V/Round.lean)、[RoundMoments](V/RoundMoments.lean) 与 [ReviewRound](V/ReviewRound.lean) 证明引理 4.1 的两种原始读数的期望、二阶矩和成本界。[Spending](V/Spending.lean)、[Budget](V/Budget.lean) 和 [Feasible](V/Feasible.lean) 给出实际付款与最后一个完成轮数 $N$。预算耗尽时，没有完成的轮次不计入平均，花费仍计入预算。

[Partition](V/Partition.lean)、[Exchange](V/Exchange.lean)、[Sandwich](V/Sandwich.lean)、[Variance](V/Variance.lean)、[Stopped](V/Stopped.lean) 和 [ReviewStopped](V/ReviewStopped.lean) 逐步证明引理 5.1。假设各轮独立同分布，$1\le X\le h$ 且 $Z$ 平方可积，同一轮的 $X$ 和 $Z$ 可相关。对 $M>3h$，

$$
EW=EZ,\qquad
\frac{\operatorname{Var}(Z)EX}{M+2h}\ \le\
\operatorname{Var}(W)=E\frac{(Z_1-Z_2)^2}{2N}\
\le\ \frac{\operatorname{Var}(Z)EX}{M-3h}.
$$

[RealStopped](V/RealStopped.lean) 中的 `lemma51_realized` 对任意概率空间上的独立同分布成对序列证明上述结论，允许 $1\le X\le h$ 只几乎处处成立。`Realized.N` 直接从原序列定义，并证明它几乎必然是预算内的最大轮数。`Realized.W` 为对应的实际停止平均。证明涵盖可测性、二次可积性以及等式右端的可积性，下标 0、1 对应原文的 1、2。

[RealThresholds](V/RealThresholds.lean) 将所需预算分开。`unbiased_realized` 在 $M\ge h$ 且收益可积时给出无偏性。`stopped_var_realized` 在 $M\ge 2h$ 且收益二次可积时给出方差等式。[RMS](V/RMS.lean) 和 [ReviewBias](V/ReviewBias.lean) 再控制截断偏差和投影误差。[ReviewNaive](V/ReviewNaive.lean) 在 $B=H=64$ 的例子中证明照搬方差上界会失效。这解释了为什么上界方案要给最后一轮留出余量。

## §§6–7　联合区间和相关例子

| 位置 | 文件及证明内容 |
|---|---|
| §§6.1–6.2 | [MGF](V/MGF.lean)、[Counts](V/Counts.lean)、[Good](V/Good.lean) 的 `lemma61`、`lemma62` 给出完成数和每组失败概率的控制。[RealCounts](V/RealCounts.lean) 的 `lemma61_realized` 直接用给定成本序列证明 (6.8)、(6.9)，从 $1\le X\le m$ 几乎处处成立和 $a\le EX\le 2a$ 推出 $m,a>0$。 |
| §§6.3–6.4 | [Median](V/Median.lean)、[Majority](V/Majority.lean)、[Band](V/Band.lean) 和 [Confidence](V/Confidence.lean) 推导可测端点、奇数组的多数放大与 `theorem22`。 |
| §6.5 | [Groups](V/Groups.lean)、[Grid](V/Grid.lean)、[GroupPlan](V/GroupPlan.lean) 和 [BandPath](V/BandPath.lean) 将独立各组放到同一条输入流。`theorem22_path` 同时保证覆盖和长度，`executable_band` 给出逐路径规则。[ReviewGroups](V/ReviewGroups.lean) 的 `eq625_path` 覆盖整个截断识别区间。[DetailsBand](V/DetailsBand.lean) 中的 `eq625_raw` 给出两端中位数的界。`eq625_original` 对实际观测流证明，以至少 $1-\delta$ 的概率，$\mu\in[\ell,\ell+u]\subseteq I$ 与 $\operatorname{length}(I)\le u+8\cdot66560\,a/\sqrt{m}$ 同时成立。`eq627` 和 `eq631` 核对指数常数与分组取整。 |
| §6 末、§9 | [Million](V/Million.lean) 的 `million` 在每个对象耗时 1 且每组预算为一百万时给出半径 $1040000/1000001$，裁剪后仍为 $[0,1]$，说明常数对实际区间长度的影响。 |
| §§7.1–7.4 | [Truncation](V/Truncation.lean) 的 `eq74` 是随机截断的逐样本等式。[ReviewFiltration](V/ReviewFiltration.lean) 给出首次超支是停止时刻而最后完成轮数可以不是停止时刻的例子。[ReviewMedian](V/ReviewMedian.lean) 给出中位数改变期望的算例。 |

**确定性等待上限的校勘。** 第 7–8 页 §4.2 的末段提到把等待时间固定为 $K=H$ 时仍使用 $\sqrt T$ 权重。按 §7.2 的包含概率，若 $T\le H$ 且有限，固定等待的包含概率是 1，可见结果的逆概率权重也应为 1。[FixedPatience](V/FixedPatience.lean) 的 `wrong_weight` 取 $T=H=4$、$Y=1/2$，原权重给出 1，目标均值是 $1/2$。`correct` 证明修正后的恒等式。随机等待方案及主结果仍使用原稿的 $\sqrt T$。

## §8　几何重试

[RetryModel](V/RetryModel.lean)、[RetryTrials](V/RetryTrials.lean) 和 [RetrySimulation](V/RetrySimulation.lean) 从潜在对象 $(q,Y)$ 和独立随机数构造逐次尝试，证明首次成功时间的条件律及可数对象的联合律。$q=0$ 的对象仍贡献目标均值。[几何分布与幂律说明](VGeo.md) 详列边际混合、条件矩和表 8.1。

* [RetryPolicy](V/RetryPolicy.lean)、[RetryAttempt](V/RetryAttempt.lean)、[RetryCondition](V/RetryCondition.lean)、[RetrySeries](V/RetrySeries.lean) 和 [RetryCharge](V/RetryCharge.lean) 证明尝试前不能用未来的结果决策，在已知成功率时将信息代价控制到每次付费。[RetryLower](V/RetryLower.lean) 和 [RetryMinimax](V/RetryMinimax.lean) 给出 (8.10)–(8.13)、定理 8.1 及区间结论。
* 成功后若仍可付费重试，[AfterSeeds](V/AfterSeeds.lean)、[AfterSplice](V/AfterSplice.lean)、[AfterTrials](V/AfterTrials.lean) 和 [AfterSignals](V/AfterSignals.lean) 分解种子，在首次成功处拼接，证明 `Retry.After.packet_law`。每个对象的全部成功标志均具有原先的条件联合律，先前的记录不变。
* [AfterPolicy](V/AfterPolicy.lean) 把使用额外标志的规则化为仅观察首次成功的下界实验。[AfterMinimax](V/AfterMinimax.lean) 给出同样的均方根、高概率和区间常数。[AfterRisk](V/AfterRisk.lean) 校验极值次序。[AfterOracle](V/AfterOracle.lean) 的 `Oracle.rms_lower` 和 `Oracle.hp_lower` 允许预知所有成功率且只约束期望尝试次数。[AfterOrders](V/AfterOrders.lean) 的 `same_order`、`negative_moment` 和 `table81` 将条件、风险阶及三种幂律情形传至允许继续重试的模型。

**§8.4 的信息边界。** [DetailsTrials](V/DetailsTrials.lean) 的 `attempt_after_prefix` 对任意有限历史给出下一次响应的联合概率。若 $0<q<1$，已知 $q$ 后下一次仍有两种可能。`attempt_endpoints` 证明当 $q=0$ 或 $1$ 时，响应已确定。[DetailsPeek](V/DetailsPeek.lean) 考虑允许提前看到未来标志的比较实验。若 $\nu((0,1])>0$，`peek_success` 证明几乎必然能从任意给定位置起选出第一个立即成功的对象，且该选择可测。若 $\nu(\{0\})=1$，即使预读也没有任何成功。`no_success_example` 给出目标为 1 的具体例子。定理 8.1 的合法策略不允许这种预读。

## 附录 B　有限算例

| 算例 | Lean 核对 |
|---|---|
| 325 组 | [AuditSynthetic](V/AuditSynthetic.lean) 和 [ReviewBranch](V/ReviewBranch.lean) 从五个合成律出发，枚举等待上限的分支，核对一阶矩、二阶矩和成本界。 |
| 540 组 | [AuditRenewal](V/AuditRenewal.lean)、[ReviewRenewal](V/ReviewRenewal.lean) 和 [ReviewRenewalMoments](V/ReviewRenewalMoments.lean) 对应完成轮数的分布、更新方程和两个原始读数的均值。`four_means` 核对四个 $1/2$。 |
| 225 组及其 150 组子集 | [AuditPacking](V/AuditPacking.lean)、[AuditTable](V/AuditTable.lean)、[AuditLaw](V/AuditLaw.lean)、[AuditPairs](V/AuditPairs.lean)、[AuditReciprocal](V/AuditReciprocal.lean) 和 [AuditVariance](V/AuditVariance.lean) 用自然数打包精确递推，并证明结果等于相应积分。[AuditScenarios](V/AuditScenarios.lean)、[AuditChecks](V/AuditChecks.lean) 和 [AuditRange](V/AuditRange.lean) 核对每一组及比值的极值，保留八位小数为 0.94372848 和 1.21497967。 |
| 投影例 | [Truncation](V/Truncation.lean) 的 `projection_bias` 验证原始均值 $1/2$、投影后均值 $1/4$。 |
| 12 组完全相关的读数与成本 | `Audit.perfect_correlation`、`Audit.example7` 核对精确等式及界。$h=2,M=7$ 时均值 $1/2$，方差 $107/1920$。这里用一般恒等式和精确递推复核结果。 |

加上 `verify.py --paper V --reproduce-v` 可再核对 [存档脚本](../../../src/retry.py) 和 [数据](../../../data/retry.json)，并以精确分数重算第 6 项的 12 组例子。此步骤单独运行 Python，不改变上面的 Lean 定理。

这些算例核对的是论文列出的数学量。原工作笔记采用较早等待上限的五组模拟不能用来证明 §6 的覆盖率，后者由一般定理直接给出。
