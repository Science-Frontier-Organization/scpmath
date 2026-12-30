# 第四篇 §4 的函数中心极限定理、§5.5 碰撞代价和附录 A.2、C.4

原文见 [第 13–16、21–22、33 和 38 页](../../../../papers/pdf/ulam-kac.pdf)。本组入口为 [CLTAppendix.lean](CLTAppendix.lean)，其中极限定理本身可单独导入 [CLTPoisson.lean](CLTPoisson.lean)，下文省略命名空间 `FirstBatch.IV`。原文的 λ 在代码中写作 μ。

## 可直接使用的结论

* `Poisson.proposition41` 适用于任意满足齐次泊松过程定义的输入。结论给出连续模型的均值和方差增长率、(0 < μ < 1) 与 (v > 0)，并用同一条标准布朗运动表述两条路径律的弱收敛。
* `Poisson.proposition41_exists` 连同泊松样本空间、概率律和有限窗口点云一并给出。布朗运动使用 [Wiener.standard](Wiener.lean)，泊松过程来自 [process_exists](PPPProcess.lean)。[ContinuousRates](ContinuousRates.lean) 中 `Process.rates_iff` 将连续模型增长率与网格常数等同。
* `Poisson.Process.weak_interpolation` 和 `Poisson.Process.weak_j1` 分别以 `ProbabilityMeasure PathSpace` 和 `ProbabilityMeasure DPath` 为值，在 mathlib 的弱拓扑中给出 `Tendsto`。可以自行指定具有同一标准布朗运动性质的极限过程。T 取实数，趋向正无穷。

## 原文与代码

| 原文 | Lean 结果 | 说明 |
| --- | --- | --- |
| (4.1)–(4.2) | [Y](CLTPoissonPath.lean)、[lineY](CLTPoissonClock.lean)、`lineY_knot`、`lineY_cell` | Y 保留跳跃之间的线性漂移。插值先做到 ⌈T⌉，再按原文截取最后一段。 |
| §4.1，(4.3)–(4.12) | [single_block](CLTBlock.lean)、[quantitative_clt](CLTReplace.lean)、[scalar_limit](CLTScalar.lean)、[Process.scalar_weak](CLTPoissonMotion.lean) | 给出定量的分块正态替换证明。对任意 1 ≤ J ≤ n，光滑测试函数的误差至多为常数倍的 J/√n + 1/√J。先固定 J 令 n 增大，再令 J 增大。终点极限为标准正态律。 |
| §4.2，(4.13)–(4.17) | [tensor_limit](CLTWindows.lean)、[pieces_limit](CLTFDD.lean)、[Process.increments_weak](CLTPoissonMotion.lean) | 先处理不相交的独立窗口。用 [光滑截断](CLTCutoff.lean) 与可数覆盖得到开集下界。实际前缀的有限增量向量收敛到布朗增量向量。 |
| §4.3，(4.18)–(4.26) | [increment_fourth](CLTIncrements.lean)、[maximal_fourth](CLTMaximal.lean)、[oscillation](CLTOscillation.lean)、[coarse_error](CLTCrossing.lean)、[step_transfer](CLTTransfer.lean) | 网格上的前缀增量允许非平稳。割缺陷单独控制，二分递归把四阶矩界提升为块内最大波动界。粗分 d 段的误差概率界为 C/d + C′d/√n。由此直接得到 [grid_limit](CLTUniform.lean)。 |
| (4.27)–(4.29) | [diagonal_mesh](CLTPoissonDiagonal.lean)、[Process.integer_limit](CLTPoissonInteger.lean)、[cell_squeeze](CLTPoissonSqueeze.lean)、[horizon_transfer](CLTPoissonClock.lean) | 由 [raster_integers](RasterLimit.lean) 的逐样本最终相等及 [raster_law](Occupancy.lean) 选定确定性网格，全部整数前缀同时匹配的失败概率至多 1/(n+1)。单元内使用未中心化 F 的单调性，另计线性漂移。最后将整数时间改为实数时间。 |
| (4.30) | [Process.moving_weak](CLTPoissonMotion.lean) | 对任意确定性时刻 u(T) → t，且最终落在单位区间内，边缘律趋于均值 0、方差 t 的正态律。包括 t = 0。 |

[CLT.lean](CLT.lean) 单独提供 `Grid.proposition41_grid`。这条中间结果适用于任意 N(i) → ∞ 且 M(i) ≥ N(i)³ 的正网格细度序列。连续模型的最终陈述不带网格假设。

## 两个路径空间

* [CLTPoissonSpace](CLTPoissonSpace.lean) 用单位闭区间上的连续函数空间及一致范数。通过有限折线的极限证明逐坐标可测性给出随机路径的可测版本，`weak_path` 将开集下界转为 Borel 概率律弱收敛。
* [CLTPoissonMetric](CLTPoissonMetric.lean) 与 [CLTPoissonDPath](CLTPoissonDPath.lean) 将单位区间上的右连续有左极限函数唯一地在区间外补零。J₁ 距离采用固定端点的递增同胚，时间误差与数值误差取最大值后求下确界，再截断于 1。代码验证三角不等式和分离性。
* [CLTPoissonShifts](CLTPoissonShifts.lean) 构造有限个跳时的递增对齐变换。[CLTPoissonRegulated](CLTPoissonRegulated.lean) 由有限开覆盖控制每个跳点两侧的振幅，证明任意 càdlàg 路径的网格阶梯采样在 J₁ 中逼近原路径。[CLTPoissonWeakJ1](CLTPoissonWeakJ1.lean) 的 `toD_aemeasurable`、`J1_event` 和 `weak_J1` 因此只需逐坐标几乎处处可测性和样本路径的正则性。
* [CLTPoissonMeasurable](CLTPoissonMeasurable.lean) 证明实际泊松泛函的坐标可测性。对零测例外样本，`pack` 和 `toD` 允许以零路径代替。中间的 `PathLimit` 可用外测度表述，最终两条弱收敛定理都使用概率测度。

## §4.3 与附录 C.4 的矩界和紧性

| 原文 | Lean 结果 | 说明 |
| --- | --- | --- |
| (4.18)–(4.23) | [Process.integer_fourth](CLTFourth.lean)、[Process.increment_fourth](CLTFourthGrid.lean)、`OnIntegers.normalized`、`OnIntegers.unit` | 先把网格增量的四阶矩经 Fatou 引理传到整数时刻，继而处理实数 s ≥ 0、t − s ≥ 1。中心化增量的四阶矩至多为 C(t − s)²。 |
| (C.11)–(C.13)、(4.24) | [lineY_delta](CLTFourthCell.lean)、`OnIntegers.same_cell`、`OnIntegers.local_bound`、[Process.lineY_fourth](CLTFourthLine.lean) | 先比较单格内的斜率，再分开首尾两段与中间整格。对任意 T > 0 及任意 s,t ∈ [0,1] 统一得到 K(t − s)²。 |
| (4.25)–(4.26) 的紧性 | [Tight.tail_bound](CLTFourthDyadic.lean)、[Tight.compact_tube](CLTFourthCompact.lean)、[Tight.compact_escape](CLTFourthTight.lean)、`Process.lineY_tight` | 严格证明插值律族的 `IsTightMeasureSet`。取起点为零、第 n 层相邻二进增量至多 M(9/10)ⁿ 的函数集合之闭包。通过有限网格值离散化证明紧性，再用几何级数给出一致的 O(M⁻⁴) 逃逸概率界。 |
| (C.14)、(4.27)–(4.29) | [lineY_comparison](CLTFourthError.lean)、[Process.maximal_increment](CLTFourthProbability.lean)、`Process.uniform_interpolation` | 单格插值误差受未中心化增量控制。T ≥ 1 时归一化单位增量超过 ε 的并事件概率至多 K/(ε⁴T)。一致误差超过 ε 的事件在完备化下可测，概率趋于零。 |

## §5.5 与附录 C.3 的端点碰撞

* [CLTCollisionCells](CLTCollisionCells.lean) 和 [CLTCollisionCount](CLTCollisionCount.lean) 用首尾落入不同钟格、格距不超过 R 的真实泊松点定义可容许区间。每一格将其关联区间数 Dᵢ 计入 J = ∑ᵢ Dᵢ(Dᵢ − 1)/2。若两条区间同时共享两个格，则计两次。
* [degree_mean](CLTCollisionMoment.lean) 和 [square_sum](CLTCollisionArea.lean) 给出 (5.28) 及相应的均值平方和界。[removed_le](CLTCollisionAverage.lean) 与 `survivor_unique` 证明被碰撞淘汰的区间不超过 2J，且剩余区间的端点格互不冲突。
* [Poisson.Collision.lemma56](CLTCollision.lean) 取 R = log²(n + 2)，对任意 b ≥ 1、实数 p ≥ 1 证明 `MemLp` 以及 (5.29)。可取统一的对数幂 5，前置常数只依赖 b 和 p。
* 证明采用对钟格的有限染色。对每种染色只保留跨色区间，且只在指定颜色一侧计入有序碰撞。不同计数格的平面区域互不相交，因而对应泊松计数独立。每个有序碰撞至少在八分之一的染色中保留。[averaged_power](CLTCollisionAverage.lean) 用 Jensen 不等式回到 J 的矩，再调用泊松阶乘矩和独立非负变量和的矩界。原文 (C.8)–(C.10) 的逐条区间染色论证在此由钟格染色论证替代。

## 附录 A.2 的独立有符号和

[Rosenthal.appendixA2](CLTRosenthal.lean) 在任意概率空间上对任意独立、中心化的实随机变量有限和证明式 (A.2)，只需整数 k ≥ 2 阶绝对矩有限。`Rosenthal.constant k` 只依赖 k，允许变量非对称、取负值且无界。证明先用 [CLTRosenthalBounds](CLTRosenthalBounds.lean) 展开绝对值的 k 次幂，再用 [CLTRosenthalIncrement](CLTRosenthalIncrement.lean) 中的独立性和零均值消去一次项。[CLTRosenthalSum](CLTRosenthalSum.lean) 对所有子和取最大 (k − 2) 阶绝对矩，进而吸收入 k 阶矩估计。奇数阶和偶数阶适用同一个证明。

[Rosenthal.uncentered](CLTRosenthalShift.lean) 给出非中心化公式，保留均值和的 k 次绝对幂，并用 Jensen 不等式控制中心化变量的矩。§5 碰撞估计可以直接使用独立非负变量版本，逻辑上无需依赖这一条更一般的中心化不等式。

## 证明范围与核验

这里重证命题 4.1、引理 5.6、连续插值的四阶矩、紧性和一致误差结论。中心极限定理采用分块正态替换和开集逼近。紧性另有直接证明。没有将 Lyapunov 判据或 Kolmogorov 紧性判据作为额外假设，也没有将原文每个中间等式都单独命名。

Lean 4.19.0 与 mathlib v4.19.0 下，`CLTAppendix.lean` 及其导入的 `FirstBatch.IV.CLT*` 共 57 个模块、522 个定理声明，含自动生成项。传递公理检查只得到 `propext`、`Quot.sound`、`Classical.choice`。
