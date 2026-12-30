# IV　Ulam–Kac 加法过程的对数不变原理

[六篇总览](../README.md) · [编号索引](Index.md)

主对照为 [2026-12-29 博客修订稿](https://fishelket.com/wp-content/uploads/2026/12/ulam-kac-2026-12-29.pdf)，同时保留 [2026-12-24 原稿](../../../papers/pdf/ulam-kac.pdf) 的核对结果。见 [修订版对照](IV/Revised.md)。命名空间为 `FirstBatch.IV`，入口为 [IV.lean](IV.lean)。

## 如何理解已证明的结论

[`logarithmic_invariance_and_first_passage`](IV/BorelLimit.lean) 同时构造连续泊松过程、布朗运动和由泊松极限定义的绝对常数。`FullLaw` 中的 `forward_weak`、`inverse_weak` 分别给出正向过程与首次越界过程在 Skorokhod 路径空间 `D[0,1]` 上的 Borel 概率测度弱收敛。对 `FullLaw.forward` 应用 `ForwardLaw.interpolated`，得到折线插值在 `C[0,1]` 一致拓扑下的弱收敛。越界路径对负门槛参数用正部延拓，与原文所有非负门槛的定义相同。两个极限分别为 `B(√t)` 与 `−u B′(u)`，其中 `B′(u) = √2 B(u/2)` 仍为标准布朗运动。这里证明了两条路径律分别收敛，未断言它们在乘积路径空间上联合收敛。

[RealizationInput](IV/RealizationInput.lean) 中 `Pointers` 只要求各个指针可测、相互独立、在该行可选的下标上均匀。`Pointers.preserves` 从这些条件确定完整的无穷联合律，`adder_unique` 在同一个概率一事件上确定全部递推值。[RealizationTransfer](IV/RealizationTransfer.lean) 和 [RealizationLaw](IV/RealizationLaw.lean) 的 `Realization.universal` 把两项定理写成对任意此类概率空间的断言。两条路径的弱收敛、折线插值、端点极限、几乎处处收敛、均值、方差和各阶矩都在给定的抽样空间上计算。常数在选取分支数和抽样空间之前确定。

另一条无条件定理 [`marked_logarithmic_invariance_and_first_passage`](IV/DirectLaw.lean) 还给出原文标记槽构造下的耦合族。该定理的量词和证明依赖如下。

1. 先在同一个齐次泊松过程上用实数窗口递推证明 `Process.continuous_lemma32`，从均值与方差增长率得到原文的 λ、v。代码中的 `μ` 对应这里的 λ。由 `AddOne.strict` 的加点与倾斜论证得到 `0 < v` 和 `λ < 1`。对所有实数 `t ≥ 1`，同时给出 `0 ≤ λt − m(t) ≤ 129` 与 `|V(t) − vt| ≤ 21000√t`。
2. 再对每个整数 `b ≥ 1` 取 `μ_b = 2λ√b`、`σ_b² = 2v√b`。对每个长度 n，`T n` 是原始无限指针过程和上述泊松实现的耦合。它允许随 n 改变，同一个 `T n` 同时处理全部前缀 `0 ≤ m ≤ n` 和所有矩阶。[UniformCouplings](IV/AllPrefixes.lean) 给出每个实数 `p ≥ 1` 的五次对数界。[Marked.prescribed](IV/MarkedGlue.lean) 还证明最大前缀误差的 `eLpNorm` 与标记槽构造中的相应值完全相等。
3. `Poisson.Process.marked_full` 将这些结论用于任意给定的齐次泊松实现与标准布朗运动。`Process.rates_iff` 识别连续斜率与网格极限，`Process.clock_limit` 用命题 4.1 得到真实泊松过程的时钟极限，`UniformCouplings.full` 在同一族联合律上完成第 6 节的传递。两个总定理共享第 4 节的有限占位格过程极限与第 7 节的反演工具。

[Main.lean](IV/Main.lean) 中 `theorems_1_1_and_1_2` 证明了两个主定理的联合结论，`bonner_conjecture` 给出 b = 1 的普通中心极限定理。这两个端点没有概率极限或常数存在性前提。底层随机变量来自独立均匀指针，布朗运动取实际构造的 `Wiener.path`。两个绝对常数在选择 b 之前固定。详细结论由 [ForwardLaw](IV/Conclusions.lean) 和 [PassageLaw](IV/FirstPassage.lean) 展开。下方另列原文连续泊松模型定义和证明路线的对照情况。

| 主定理 | 核心声明与证明 |
|---|---|
| 定理 1.1(1) | `main_uniform` 以有限网格的过程极限和共同耦合转到全部前缀，`main_J1` 给出台阶过程带连续中心化项的 J₁ 极限。`logLine_weak` 是线性插值后在连续路径空间 Borel 概率测度上的弱收敛 |
| 定理 1.1(2)(3) | `ClockGrid.log_bounds` 给出原始概率空间上一致归一化矩界。由此得到任意非负实数阶绝对矩和自然数阶有符号矩收敛、几乎处处强律、方差渐近。`mean_estimate` 的均值余项至多 `C(b)log⁵(n+2)` |
| 定理 1.1(4)、(1.7) | `internal_path`、`internal_bounded` 给出内部节点数对数的端点极限和所有上述矩收敛。`Grid.Absolute.bonner` 使用准确的 `2λ` 和 `√(2v)` |
| (1.7) 之后的唯一性 | [BonnerUnique](IV/BonnerUnique.lean) 中 `NormalLimit.normalization_unique` 从同一实随机变量序列的两种标准正态弱极限推出两组漂移与正尺度相同。`Grid.Absolute.bonner_unique` 据此唯一确定 `μ = 2λ`、`σ = √(2v)`，对另一组常数不附加矩收敛条件 |
| 定理 1.2 | `theorem_1_2` 是正向 J₁ 极限和端点矩收敛到越界极限的独立推论。`Grid.Absolute.passage` 将正向过程结论接入，`theorems_1_1_and_1_2` 进一步构造全部参数和极限过程 |

## 逐节对照

| 论文位置 | 已由 Lean 检查的结果 | 文件 |
|---|---|---|
| (1.2)，命题 2.1，§2.4 | 有放回的带标签指针、递推的唯一实际值、按幂集筛选两两不交子集的独立计数及二者相等，叶数与内部节点数关系 | [Adder](IV/Adder.lean) |
| §2.4 有序图与展开树 | 第一个子节点沿单一路径遍历所有顶点，可达性等价于标号严格递减，图无环且源、汇各唯一。`uniform` 证明每个有序图的质量是 `(n!)⁻ᵇ`。将图完全展开为归纳树，`joint_counts` 证明叶和内部节点计数的精确联合律。`weak_tree_limit` 直接在有限均匀图的展开树叶数路径上给出 J₁ 弱极限 | [ChainGraph](IV/ChainGraph.lean)、[ChainTree](IV/ChainTree.lean)、[ChainLaw](IV/ChainLaw.lean)、[ChainLimit](IV/ChainLimit.lean) |
| §1.1 的随机抽样 | 可数独立均匀积、单槽概率、全部有限边际、递推及两类过程的有限前缀事件可测性 | [Sampling](IV/Sampling.lean) |
| 引理 2.2、2.3 | 单次删除的计数与对数界，含内部替代项的指数界 | [Collections](IV/Collections.lean)、[Intervals](IV/Intervals.lean) |
| 引理 2.4、(3.6)–(3.9)、(3.31)–(3.32) | 纠正的切分恒等式，非负缺陷，每个交叉项的内侧折扣，新增一个区间的代价 | [Intervals](IV/Intervals.lean)、[Erratum](IV/Erratum.lean) |
| (5.7)、(5.16)、引理 5.4、(5.24) | 对角均值、短指针概率平方和、匹配方向及均值差的逐行和总和上界 | [Clock](IV/Clock.lean) |
| (5.33) | 在给出每个长区间的留存见证、共同区间标签与端点格子匹配后，所有前缀同时适用的确定性误差 | [Deletion](IV/Deletion.lean)、[Alignment](IV/Alignment.lean) |
| (6.11)–(6.17)、(6.24)、(6.25) | 一致八阶矩界推出强律，过程和矩界推出任意非负实数阶绝对矩与自然数阶有符号矩收敛，方差渐近，内部节点对数误差 | [StrongLaw](IV/StrongLaw.lean)、[WeakLaw](IV/WeakLaw.lean)、[Moments](IV/Moments.lean)、[Asymptotics](IV/Asymptotics.lean)、[Adder](IV/Adder.lean) |
| 引理 7.1、(7.5)–(7.9) | 严格首次越界时间的存在、右连续、越界量、与非严格约定之差，正向强律推出一致反演 | [Adder](IV/Adder.lean)、[Inversion](IV/Inversion.lean) |
| (7.10)–(7.21) | 时间与尺度变换，连续极限处的 J₁ 和一致开集判据，随机时钟局部一致反演，布朗运动归一化 | [TimeChange](IV/TimeChange.lean)、[PathLaw](IV/PathLaw.lean)、[InverseContinuity](IV/InverseContinuity.lean)、[Skorokhod](IV/Skorokhod.lean)、[J1Transfer](IV/J1Transfer.lean)、[Brownian](IV/Brownian.lean) |
| (7.13)、(7.35)、§7.5 | `StandardBrownian.equation713` 核对时间放大后的二阶混合矩，`equation735` 和 `inverse_variance` 证明逆过程在 u、v 处的协方差为 `uv min(u,v)`，方差为 `u³`。`passage_exp_iff` 等价地刻画 `Xₙ > exp y` 的越界事件 | [PassageCovariance](IV/PassageCovariance.lean) |
| (7.22)–(7.31) | 对 `a ≥ 2`，按原文正尾下取整、负尾上取整。`equation725` 与 `equation730` 是两侧的 Markov 界。`equation728` 给出从 `1` 到 `√a` 的 `x⁻²ᑫ` 界、其后正尾的 `x⁻⁽ᑫ⁄²⁾` 界和统一双尾界。`equation731` 经 (A.7) 对每个实数 `r ≥ 1` 得到 `Zₐ` 的 `r+1` 阶矩一致有界及 r 次绝对幂一致可积 | [PassageRatio](IV/PassageRatio.lean)、[PassageStrict](IV/PassageStrict.lean)、[PassageRates](IV/PassageRates.lean)、[PassageSupplement](IV/PassageSupplement.lean) |
| §7.4、定理 1.2 | `passage_tail` 给出双尾统一估计，推出 (7.32)–(7.34) 的矩收敛、均值及方差极限，定理 1.1 到定理 1.2 的推论 | [PassageTails](IV/PassageTails.lean)、[TailMoments](IV/TailMoments.lean)、[FirstPassage](IV/FirstPassage.lean) |

## 公式校勘

2026-12-29 修订稿已改正引理 2.4 和 §2.5。下面前两项中的反例只针对 2026-12-24 原稿。附录 A.3、A.4、A.5 在两个版本中表述相同，后三项列出所需条件和修正。

原稿第 6 页 (2.9) 将选中跨切点区间 `(x,y]` 后可用的两个窗口写成其内部两段。其他区间必须完全落在 `x` 左方或 `y` 右方。取区间 `(0,1]`、`(2,6]` 和切点 4，实际计数为 4，原式右端为 3。Lean 已用实数端点证明反例 `printed_cut_counterexample`。修订稿的 (2.9) 改用外侧窗口，与 [Intervals](IV/Intervals.lean) 的 `cut_count` 及第 8 页 (3.6) 一致。选中 `(x,y]` 后其余区间的右端点至多为 x，或左端点至少为 y。此式允许切点本身为端点，也允许不同标签具有相同端点。

原稿第 7 页 §2.5 的启发段把长为 t 的窗口中的区间个数的均值写作 t 的量级。若指完整窗口，按第 3 节的定义其精确均值为 `t²/2`。在 [WindowScale](IV/WindowScale.lean) 中，`Process.no_linear_window_count` 排除线性上界，`Process.window_scales` 区分点数均值、对数计数均值与对数计数标准差的三个尺度。修订稿已明确写出二次面积与对数计数的两种不同尺度。新增的四区间例子和 §5.1 中时钟因子 2 的来源见 [修订版对照](IV/Revised.md)。

第 33 页附录 A.3 的一般有符号实数协方差公式需要保证乘积可积。取 `A = wedge(0,√2)`，点数 N 的分布为 Poisson(1)。令 `H = (−1)ᴺ e N!/(N+1)²`，则 H 可积而 NH 的正、负部分积分都无穷。原二维点过程上的反例见 [IntegrabilityWindow](IV/IntegrabilityWindow.lean) 的 `Poisson.Integrability.counterexample`。非负型 (A.4) 可取扩展积分。对一般可测空间上的泊松随机测度，加点按增加一个单位质量解释，允许同一位置出现多个点。实值版的 `Counts.mecke_integrable_iff`、`Counts.covariance` 及非负版的 `Counts.mecke_lintegral` 见 [PPPAddGeneral](IV/PPPAddGeneral.lean)。第 3 节中 `F` 和条带点数都有二阶矩，所需乘积可积性已另行证明。

第 33 页附录 A.4 的 (A.6) 之后将 `w² + 2wᵏ⁺¹ + w²ᵏ` 对 `0 ≤ w ≤ 1` 的上界写作 `3w²`。取 w = 1 就得到 4 > 3。`PPP.coefficient_three_fails` 证明该反例，`PPP.coefficient_four` 给出修正的系数 4。原文的 (A.5) 仍然成立，见 [PPPAddProducts](IV/PPPAddProducts.lean)。

第 34 页附录 A.5 中的矩阶按 `0 < p < q` 理解。零阶矩恒为 1，不能直接代入带前因子 p 的 (A.7)。若采用负矩阶，`(0,1]` 上的均匀随机变量是一例反例，尽管其上尾从 1 开始恒为零，负一次矩却发散。两种边界情形分别见 [TailOrder](IV/TailOrder.lean) 的 `zeroth_order_formula_fails` 与 `negative_order_counterexample`。

## 记号与证明差异

- 指针行从零编号，第 `i` 行对应原文第 `i+1` 步。有限类型保证每个槽指向合法的历史项。
- `PathLimit` 与 `J1Limit` 以开集的 Portmanteau 下界表示弱收敛。`J1Open` 使用固定端点的递增时间同胚，`J1Limit` 还包含右连续和左极限。对固定坐标，`PathLimit.eval` 给出 mathlib 的概率测度弱拓扑收敛。
- `StandardBrownian` 要求坐标可测、几乎处处连续及从零出发、增量服从给定方差的中心高斯分布和互不交叠区间上的增量独立。高斯律使用 mathlib 的 `gaussianReal`。布朗运动由可数独立高斯坐标及二分细化构造，见 [Wiener](IV/Wiener.lean)。
- (3.6)–(3.9) 的有限区间恒等式与折扣界由 `cut_count`、`cut_exp`、`cutWeight_le`、`cutWeight_le_witnesses` 给出。引理 3.1 有两条证明。按 [修订稿式 (3.6)–(3.13) 的连续证明](IV/PPP.md)，`Poisson.Cut.direct_lemma31` 使用单位窗口占用概率、分箱独立性与泊松矩界。另一条经网格上的统一指数矩、固定实窗口计数几乎处处最终一致和 Fatou 引理推出。
- 第 4 节以分块正态替换和开集逼近证明过程极限，另以二进增量构造紧集，具体误差和拓扑见 [CLT 说明](IV/CLT.md)。时钟格的短前驱组成整数区间，直接求和得到每行均值差不超过 `R²/(4i)`。
- 第 7 节对正偏差采用原偏差的四分之三以吸收取整。主证明对 `a ≥ 4` 从正向的 `4q` 阶矩界推出 `P(|Zₐ| ≥ x) ≤ C(q,b)x⁻ᑫ`，统一适用于 `x ≥ 1`。它通过整数壳层求和与截断给出所需的任意固定非负实数阶绝对矩和自然数阶有符号矩的收敛。另有从 `a ≥ 2` 开始的原文分段估计与 (A.7) 积分证明，使用同一个正向结论。`ForwardLaw.passage_supplement` 同时给出这一范围内的全部整数阶绝对矩一致有界与 (7.35)。

## 通过有限占位格逼近的另一条证明路线

这里另外定义了有限网格模型。每个非对角端点方格有一个独立指示量，取值为 1 的概率是 `1 − exp(−面积)`。每个被占据的方格提供一个区间，端点占用所在的整个格子。两个区间共用端点格子时不能同时选中。这些有限格结果单独成立，与连续泊松模型的结论分列。

| 对应环节 | 已检查的有限格结果 | 文件 |
|---|---|---|
| §3、§5 的独立性和合并 | 有限概率空间的期望、方差、协方差，非同分布独立占位律、分块独立及限制、空盒概率刻画，按任意映射合并得到粗格的正确占位律 | [FiniteLaw](IV/FiniteLaw.lean)、[Bits](IV/Bits.lean)、[BoxLaw](IV/BoxLaw.lean) |
| 引理 3.1 | 标签替换、平移不变、内侧折扣每两单位平均至多 3/4、左右折扣和至多 `8M`、切分缺陷 `D` 的统一界 `E exp D ≤ 129` 和任意整数阶矩。每单位有 `M ≥ 1` 个格子，允许非齐次占位概率 | [Relabel](IV/Relabel.lean)、[Grid](IV/Grid.lean)、[Discount](IV/Discount.lean)、[CutMoment](IV/CutMoment.lean) |
| 引理 3.2 的均值与方差 | 近似可加序列的二进放大极限、独立的左右窗口分解及方差线性上界。每个网格有一对斜率，对全部整数长度 `n`，均值误差至多 387，方差误差至多 `150000√n` | [Dyadic](IV/Dyadic.lean)、[GridStats](IV/GridStats.lean)、[Rates](IV/Rates.lean) |
| 引理 3.2 的高阶中心矩 | 对任意固定整数 `p`，`E ∣F − E F∣^(2p) ≤ Cₚ n^p`。常数对所有网格、正整数长度一致，展开中由独立性和中心化消去最高的混合项 | [PowerBounds](IV/PowerBounds.lean)、[Expansion](IV/Expansion.lean)、[Centered](IV/Centered.lean) |
| 引理 3.3 | 每个网格上 `E Z ≤ exp n`，短带长度和方差质量下界，单格新增的期望增量有统一正下界，投影方差下界、逐格改变占位律、相对熵上界，推出 `0 < μ₀ < 1` 和 `0 < v₀`，三个不等式都有与网格无关的正裕量 | [Annealed](IV/Annealed.lean)、[Strip](IV/Strip.lean)、[Gap](IV/Gap.lean)、[Influence](IV/Influence.lean)、[Entropy](IV/Entropy.lean)、[Tilt](IV/Tilt.lean)、[Strict](IV/Strict.lean) |
| (1.3) 的绝对常数 | 两个网格通过乘积网格细化比较。对任意 `M ≥ n³`，细化前后对数计数的二阶均方根差至多 75。由此得到网格趋细时均值与方差斜率的共同极限，保留正裕量。对极限斜率，网格均值误差至多 537，方差误差至多 `462000√n`。与连续泊松定义的等同见下表 `Process.rates_iff` | [Projection](IV/Projection.lean)、[Fiber](IV/Fiber.lean)、[Refinement](IV/Refinement.lean)、[Compare](IV/Compare.lean)、[Absolute](IV/Absolute.lean) |
| 命题 5.1 的联合概率空间 | 有限支持的可变独立积与投影、公共边际的精确拼接，实际均匀指针过程的任意有限前缀积分，齐次细格和所有短格子的同时匹配。联合律与后续取矩阶数无关 | [FiniteProduct](IV/FiniteProduct.lean)、[Independent](IV/Independent.lean)、[Glue](IV/Glue.lean)、[PointerBridge](IV/PointerBridge.lean)、[GridPath](IV/GridPath.lean)、[Join](IV/Join.lean) |
| 引理 5.3 | 占位恰一次时选择该目标，其他情况下按剩余概率抽样。完整边际恰为均匀分布，单槽漏配代价的任意正整数阶矩均为短率平方量级，所有槽的总误差具有多对数矩界 | [SlotLaw](IV/SlotLaw.lean)、[MultiHit](IV/MultiHit.lean)、[SlotCost](IV/SlotCost.lean)、[ArrayMoments](IV/ArrayMoments.lean)、[Slots](IV/Slots.lean) |
| 引理 5.4–5.5 | 所有带槽标签的短盒联合独立，去标签后按行强度为 `b/i`。向上取整时钟格长、用独立附加占位补足面积。新增取整误差的总强度至多 2 | [Raw](IV/Raw.lean)、[MergeSlots](IV/MergeSlots.lean)、[ClockGrid](IV/ClockGrid.lean)、[Rounding](IV/Rounding.lean) |
| 引理 5.6 | 模式计数矩归纳、占位总数矩、共享端点的有序对矩上界及全部碰撞标签的删除代价。假设端点强度上界和强度平方和上界，适用于非等宽有限格 | [Monomials](IV/Monomials.lean)、[Collision](IV/Collision.lean)、[Endpoint](IV/Endpoint.lean) |
| (5.33) 的短指针部分 | 同一行重复占位的全部整数阶矩，短指针到粗格再到细格的部分标签对应、任意前缀同时适用的确定性比较 | [RawCollision](IV/RawCollision.lean)、[PrefixComparison](IV/PrefixComparison.lean)、[Match](IV/Match.lean)、[MatchFine](IV/MatchFine.lean) |
| 引理 5.6、(5.28)–(5.32) | 时钟邻域的指标估计、端点强度平方和、对角占位和细格碰撞代价的任意整数阶矩 | [Neighborhood](IV/Neighborhood.lean)、[FineMoments](IV/FineMoments.lean) |
| 引理 5.2 | 按内部可用区间族的倒数对长边计费。离散过程只检查每行第一个槽，不相交的内窗给出独立折扣。细格上用空窗概率得到同一折扣。两侧都证明了长边删除的任意正整数阶矩界 | [LongCost](IV/LongCost.lean)、[LongClock](IV/LongClock.lean)、[IndepOther](IV/IndepOther.lean)、[BlockTest](IV/BlockTest.lean)、[DiscBlocks](IV/DiscBlocks.lean)、[FineBlocks](IV/FineBlocks.lean)、[LongMoments](IV/LongMoments.lean) |
| 命题 5.1 的有限格版 | `ClockGrid.coupling_polylog` 证明同一耦合、同一随机误差同时支配所有前缀，任意正整数阶矩至多 `C(b,k)(1 + log(n+2))^(5k)`。截断半径取 `3Δ₀(1 + ⌈log²(n+2)⌉)`，每个时钟格长向上取整到网格，终点偏差至多 1 | [DeleteDisc](IV/DeleteDisc.lean)、[DeleteFine](IV/DeleteFine.lean)、[CouplingBound](IV/CouplingBound.lean)、[Scale](IV/Scale.lean)、[Polylog](IV/Polylog.lean) |

## 第 6 节的传递和原文连续模型

| 论文位置 | 已检查的结果 | 文件 |
|---|---|---|
| (6.1)–(6.10) | 两个相邻整时刻夹住每个观测，时钟误差一致趋零，归一化尺度比趋于一，例外事件概率趋于零，所有开集的精确边际 | [Negligible](IV/Negligible.lean)、[Travel](IV/Travel.lean)、[Readout](IV/Readout.lean)、[MainLocal](IV/MainLocal.lean)、[JointLimit](IV/JointLimit.lean)、[Forward](IV/Forward.lean) |
| 定理 1.1 的连续插值 | 插值在每个结点取原值，连续且坐标可测，概率测度在 `C([0,1],ℝ)` 的弱拓扑收敛 | [MainLine](IV/MainLine.lean) |
| (6.1)–(6.11) 及 §6.4 的实数时钟证明 | `clock_sharp` 在 t = 0 取得最佳一致时钟误差 `1/√(n+1)`。`Process.clock_weak` 给出真实泊松点集在全部阶梯时刻的 J₁ 弱极限。对命题 5.1 的任一耦合，`equation68_lp` 与 `equation68` 证明归一化最大误差在各 Lᵖ 中及依概率趋于零。`UniformCouplings.transfer` 通过精确分解 (6.9) 推出正向极限，`equation610`、`equation611` 和 `mean_estimate` 给出泊松时刻与原始对数的矩界及均值余项 | [ClockSampling](IV/ClockSampling.lean)、[ClockRead](IV/ClockRead.lean)、[CouplingSmall](IV/CouplingSmall.lean)、[ContinuousTransfer](IV/ContinuousTransfer.lean)、[DirectMoments](IV/DirectMoments.lean)、[CoupledMoments](IV/CoupledMoments.lean)、[CoupledMean](IV/CoupledMean.lean) |
| 原文第 3 至 7 节的联合结论 | 对每个给定泊松实现，先用 `glue_clocks` 同时对齐 n+1 个有限观测。`Marked.prescribed` 把原文标记槽耦合投影到这个实现，不改变任意矩阶下的最大前缀误差范数。`UniformCouplings.full` 在同一联合律族上完成均值、矩、强律与两个过程极限 | [ClockGlue](IV/ClockGlue.lean)、[MarkedGlue](IV/MarkedGlue.lean)、[DirectLaw](IV/DirectLaw.lean) |
| (6.11)–(6.25) | 相邻整数网格窗口的一致中心矩、平均误差和指针矩的直接推导，端点正态极限和内部节点数的矩收敛 | [LevelStats](IV/LevelStats.lean)、[DiscreteStats](IV/DiscreteStats.lean)、[EndpointLaw](IV/EndpointLaw.lean)、[Conclusions](IV/Conclusions.lean) |
| (6.21)–(6.24)、(6.29) | `UniformCouplings.equation621` 对中心化差给出精确协方差分解与估计，随后分别界定方差之差与泊松时刻的余项。`section_six_exists` 在全部 b 之前固定两个绝对常数，证明方差余项为 `O_b(n^(1/4)log⁵ n)`，并对每个 `0 ≤ t ≤ 1` 给出高斯边际 `N(0,√t)` 的弱极限，包含 t=0 的退化情形 | [SectionSixVariance](IV/SectionSixVariance.lean)、[SectionSixCenter](IV/SectionSixCenter.lean)、[SectionSixScale](IV/SectionSixScale.lean)、[SectionSixGap](IV/SectionSixGap.lean)、[SectionSixAsymptotic](IV/SectionSixAsymptotic.lean)、[SectionSixMarginal](IV/SectionSixMarginal.lean)、[SectionSix](IV/SectionSix.lean) |
| (3.1)–(3.4) | 同一个局部有限点过程、一致有限窗口、无端点平局以及避开概率。逐层独立泊松点数和条件位置的构造，有限不交区域计数的联合律 | [Process](IV/Process.lean)、[PPP](IV/PPP.lean)、[ContinuousModel](IV/ContinuousModel.lean) |
| 连续模型投影 | 半开方格占位律、含非齐次密度的上下界、任意固定实窗口上的计数几乎处处最终一致，特别是所有整数前缀同时一致 | [Pixel](IV/Pixel.lean)、[OccupancyArea](IV/OccupancyArea.lean)、[OccupancyTiles](IV/OccupancyTiles.lean)、[OccupancyFinite](IV/OccupancyFinite.lean)、[OccupancyMap](IV/OccupancyMap.lean)、[Occupancy](IV/Occupancy.lean)、[RasterExact](IV/RasterExact.lean)、[RasterLimit](IV/RasterLimit.lean) |
| 引理 3.1、(3.6)–(3.13) | 任意 `1 ≤ ρ ≤ 2`，切分误差有一致的指数矩与任意实数 `p ≥ 1` 的 Lᵖ 上界。`Cut.eq36` 至 `Cut.eq313` 另给出逐项连续窗口证明，`Cut.direct_lemma31` 不依赖网格矩界 | [PPPCut](IV/PPPCut.lean)、[PPPCutExact](IV/PPPCutExact.lean) |
| 引理 3.2–3.3 | 对每个齐次泊松过程，`Process.lemma32` 在所有实数 `t ≥ 1` 上给出平均误差 ≤ 584、方差误差 ≤ `2200000√t` 与任意偶数阶中心矩界。`Process.rates_iff` 证明原文连续斜率与有限格极限相同。`Process.lemma33` 给出其严格不等式 | [RasterAverage](IV/RasterAverage.lean)、[RasterDominated](IV/RasterDominated.lean)、[RealWindow](IV/RealWindow.lean)、[ContinuousRates](IV/ContinuousRates.lean)、[ContinuousMoments](IV/ContinuousMoments.lean) |
| (3.15)–(3.18) | 相离实数窗口在任意允许强度下的联合独立性，齐次过程任意两个实现间的窗口平移同分布，均值缺陷及正斜率下界 | [StableEvents](IV/StableEvents.lean)、[WindowTranslate](IV/WindowTranslate.lean)、[WindowIndependent](IV/WindowIndependent.lean)、[WindowMean](IV/WindowMean.lean) |
| (3.19)–(3.24) | 中心化协方差、独立和方差、方差线性上界 `4356(1+t)`、实窗口近似可加性和二进放大的误差控制 | [ContinuousCov](IV/ContinuousCov.lean)、[WindowVariance](IV/WindowVariance.lean)、[WindowDyadic](IV/WindowDyadic.lean) |
| 引理 3.2 的实数斜率 | `real_slope` 从局部有界与平方根量级的加法缺陷直接构造斜率，`Process.direct_rates` 对连续泊松过程的均值和方差推出两个极限 | [RealStability](IV/RealStability.lean)、[DirectRates](IV/DirectRates.lean) |
| (3.25)–(3.29) | 直接在连续泊松模型中展开独立和的每一项，以低两阶的中心矩控制混合项，用可调小参数控制中心化切分缺陷，再对矩阶和时间归纳。结合已证明的斜率存在性，`Process.continuous_lemma32` 给出更强的均值误差 `0 ≤ μt − m(t) ≤ 129` 和方差误差 `≤ 21000√t` | [ContinuousExpansion](IV/ContinuousExpansion.lean)、[ContinuousMixed](IV/ContinuousMixed.lean)、[ContinuousRecurrence](IV/ContinuousRecurrence.lean)、[ContinuousGrowth](IV/ContinuousGrowth.lean) |
| (3.30)–(3.38)、附录 A.3 | 连续过程有限强度 Mecke 公式、加点增益下界与协方差，推出 `V(T) ≥ d₀²(T−1/2)` | [PPPAddCov](IV/PPPAddCov.lean)、[PPPAddGeneral](IV/PPPAddGeneral.lean) |
| (3.39) | 精确解出占位格上的期望递推，支配收敛得到任意实数 `t ≥ 0` 的 `E exp F(t) = cosh t` 与无穷级数表示 | [AnnealedGeom](IV/AnnealedGeom.lean)、[AnnealedLimit](IV/AnnealedLimit.lean) |
| (3.39) 的各项 | 以最大右端点为标准逐项拆分实际相容子集，`AddOne.Series.eq339_terms` 证明大小恰为 k 的子集数的期望等于 `t^(2k)/(2k)!`，并证明按大小求和的表示 | [PPPAddSeries](IV/PPPAddSeries.lean) |
| (3.40)–(3.45) | 连续泊松强度的倾斜与导数、显式三阶余项、精确熵代价和两条极限斜率的严格不等式 `AddOne.strict` | [PPPTiltRates](IV/PPPTiltRates.lean) |
| (4.3)、(4.5)–(4.7) | `Splits.independent`、`same_law` 证明齐次情形下等长分块独立同分布。`equation45` 逐样本把 `F(T)` 分解为 j 个孤立窗口的对数计数之和及恰好 j−1 个切分缺陷。修订稿取 `j = ⌊T^(1/3)⌋`、`h = T/j`，`equation47` 对每个实数 `p ≥ 1` 给出缺陷和的 Lᵖ 范数至多 `Cₚ j` 且除以 `√T` 趋于零。该缺陷界也适用于 `1 ≤ ρ ≤ 2`。`mean_bound` 将均值夹在 `0` 和 `129j` 之间 | [WindowSplits](IV/WindowSplits.lean)、[WindowTelescoping](IV/WindowTelescoping.lean) |
| 命题 4.1 | 网格过程极限及其到真实连续泊松路径的传递，实数时间长度与插值 | [CLTUniform](IV/CLTUniform.lean)、[CLTPoissonClock](IV/CLTPoissonClock.lean)、[CLTPoissonMotion](IV/CLTPoissonMotion.lean) |
| 联合律扩展 | 两个任意概率空间上共享可数边际的精确胶合 | [MeasureGlue](IV/MeasureGlue.lean) |
| 命题 5.1 | `proposition_5_1` 在 `Sample b × Ω` 上得到一个耦合概率测度，两个边际分别为原始无限指针过程与真实泊松过程。每个 n 使用同一个联合律和一个最大前缀误差，对所有实数 `p ≥ 1` 都有 `eLpNorm ≤ C(b,p)(1+log(n+2))⁵`。证明利用更细的整数倍网格比较所有粗边界，时钟取整只增加总期望至多 1 的细带命中数 | [NestedRaster](IV/NestedRaster.lean)、[Stripe](IV/Stripe.lean)、[Mismatch](IV/Mismatch.lean)、[ContinuousPrefix](IV/ContinuousPrefix.lean)、[LiftJoint](IV/LiftJoint.lean)、[LinkedMoment](IV/LinkedMoment.lean)、[AllPrefixes](IV/AllPrefixes.lean) |
| 引理 5.2、(5.4)–(5.7)、附录 C.1–C.2 | `Windows.lemma52` 使用原文半径 `R = log²(n+2)`、固定窗长 `h = 4√b`。两侧坏事件的并概率至多 `4n² exp(-R/(32h))`。在好事件上，每条长边有至少 `R/(16h)` 个互不相交的短见证。对任意原始指针与连续过程的耦合，`Windows.removal` 同时控制所有前缀和任意长边删除子集。统一删除代价在每个实数 `p ≥ 1` 的 Lᵖ 中是任意逆幂的小量。任意对角删除的代价范数至多 `C(b,p)(1+log(n+2))` | [WholeWindows](IV/WholeWindows.lean)、[DiscHit](IV/DiscHit.lean)、[CloudHit](IV/CloudHit.lean)、[WindowEvent](IV/WindowEvent.lean)、[Witness](IV/Witness.lean)、[DiscWitness](IV/DiscWitness.lean)、[CloudWitness](IV/CloudWitness.lean)、[WindowChargeMoment](IV/WindowChargeMoment.lean)、[WindowDecay](IV/WindowDecay.lean)、[DiagonalCharge](IV/DiagonalCharge.lean)、[WindowRemoval](IV/WindowRemoval.lean) |
| 引理 5.3–5.5、附录 A.1 和 A.4 | `Poisson.Marked.ptr_law` 给出整个离散历史的积均匀律。`cost₁_bound`、`cost₂_bound` 在同一个标记与补点概率空间上控制分槽偏差和均值匹配。独立背景过程补齐短矩形以外的部分。`process` 验证全域点过程，`mismatch_le` 给出矩形数差绝对值总和的逐样本控制 | [PPPDiscrepancy](IV/PPPDiscrepancy.lean)、[PPPMatchJoint](IV/PPPMatchJoint.lean)、[PPPMatchProcess](IV/PPPMatchProcess.lean)、[PPPMatchFull](IV/PPPMatchFull.lean) |
| 引理 5.6、附录 C.3 的连续模型 | 在任意齐次泊松过程上计数真实短矩形。跨颜色区间的阶乘矩控制碰撞次数 J，各格度数至少二时删除至多 2J 个区间，存留的每个端点格唯一。对所有实数 `p ≥ 1`，`Collision.lemma56` 给出五次对数界 | [CLTCollision](IV/CLTCollision.lean)、[CLTCollisionAverage](IV/CLTCollisionAverage.lean) |
| §5.5–5.6、(5.33)–(5.34) | `Poisson.Marked.proposition51` 是按原文全部四阶段构造的另一条直接证明。直接匹配各矩形存留点与同一格对的离散槽，保留点的端点序和所有前缀关系完全一致。未匹配和碰撞的总误差至多 `T₁ + T₂ + 4J`，加上长边和对角删除项即得到最大前缀误差。联合律只依赖 b、n，半径为 `log²(n+2)`，全部实数 `p ≥ 1` 统一适用 | [BoxMatching](IV/BoxMatching.lean)、[BoxPrefix](IV/BoxPrefix.lean)、[BoxRows](IV/BoxRows.lean)、[BoxClean](IV/BoxClean.lean)、[BoxCuts](IV/BoxCuts.lean)、[BoxComparison](IV/BoxComparison.lean)、[BoxNorm](IV/BoxNorm.lean)、[BoxJoint](IV/BoxJoint.lean) |
| 附录 C.1、(C.1)–(C.6) | `Windows.Halves.equationC1` 至 `equationC6` 给出任意实窗长的指标条件、取整计数误差 ≤ 1 和真实指针命中概率。对 `h ≥ 4√b`、`r ≥ 1`、`b ≤ 4r`，右半窗中至少一个槽指向左半窗的期望行数 ≥ `h²/32`，`empty_probability` 给出全部未命中的概率 ≤ `exp(−h²/32)`。泊松侧占用概率为 `1−exp(−h²/2)` | [AppendixWindowGeometry](IV/AppendixWindowGeometry.lean)、[AppendixWindowTrials](IV/AppendixWindowTrials.lean)、[AppendixWindow](IV/AppendixWindow.lean) |
| 引理 5.2 的任意充分大窗长、(C.7) | 对每个固定的实数 `h ≥ 8√b`，`Windows.Wide.whole_windows` 给出端点格间至少 `R/h−4` 个完整窗口。`equationC7` 在 `n ≥ 1` 时给出坏事件概率至多 `8n² exp(−R/(32h))`。`occupied_windows` 对每个前缀中每对长边端点格，分别在两模型中给出至少 `R/(16h)` 个有短见证的原文半开窗口。`Wide.removal`、`Wide.lemma52` 给出同一事件上的删除损失和全空间的各阶范数界 | [AppendixWindowWide](IV/AppendixWindowWide.lean)、[AppendixWindowEvent](IV/AppendixWindowEvent.lean)、[AppendixWindowRemoval](IV/AppendixWindowRemoval.lean) |
| 附录 C.1–C.2 的窗口与删除次序 | `clock_edge` 在 `h = 4√b` 时给出窗口边界对应的精确整数下标 `(2r)²`。离散侧只看每行第一个槽，`discrete_rare` 和 `cloud_rare` 分别给出任意 k 个指定正编号窗口全部为空的概率至多 `4⁻ᵏ`。`witnessed_loss` 对保留在删除集之外的见证计费，`removal` 量化每个前缀和任意长边删除子集。最后在全长点集上标记碰撞，统一限制到各前缀 | [WholeWindows](IV/WholeWindows.lean)、[DiscHit](IV/DiscHit.lean)、[CloudHit](IV/CloudHit.lean)、[Witness](IV/Witness.lean)、[WindowRemoval](IV/WindowRemoval.lean)、[BoxPrefix](IV/BoxPrefix.lean) |
| 附录 C.3、(C.8)–(C.10) | `Poisson.ItemColor` 在每个矩形内按点数逐条编号，给每条区间附加一枚独立公平硬币，两个端点共用同一颜色。`equationC8`、`type_independent` 对每色固定一个端点类型后证明跨色、跨格联合独立的泊松律及均值界。`Jrb_expand` 展开四个方向对，`Jrb_mean` 给出固定点集时红蓝碰撞的期望为 J/2。`equationC9` 证明任意实数 `p ≥ 1` 有 `‖J‖ₚ ≤ 2‖Jrb‖ₚ`，`equationC10` 给出任一固定方向对的泊松积矩界 | [AppendixColorMarks](IV/AppendixColorMarks.lean)、[AppendixColorLaw](IV/AppendixColorLaw.lean)、[AppendixColorEdges](IV/AppendixColorEdges.lean)、[AppendixColorTypes](IV/AppendixColorTypes.lean)、[AppendixColorAverage](IV/AppendixColorAverage.lean)、[AppendixColorJensen](IV/AppendixColorJensen.lean)、[AppendixColor](IV/AppendixColor.lean) |
| (5.29)–(5.32) 的逐条染色证明 | `mixed_indep` 证明每个固定方向对内的各格乘积变量独立。`group_moment` 对这一方向对应用独立和的矩界。`Jrb_norm` 用三角不等式合并四个方向对。`Poisson.ItemColor.lemma56` 再用 (C.9) 得到五次对数界，所需常数为 `8 · unitCost(b,⌈p⌉)` | [AppendixColorGroup](IV/AppendixColorGroup.lean)、[AppendixColorMoment](IV/AppendixColorMoment.lean)、[AppendixColorCost](IV/AppendixColorCost.lean) |
| 附录 A.1、A.4 | (A.1) 的整阶矩界和独立和的泊松律，(A.5) 的独立积矩界与 (A.6) 展开。后续系数 3 的反例及 4 的正确上界见上文 | [PPPDiscrepancyShift](IV/PPPDiscrepancyShift.lean)、[PPPDiscrepancySum](IV/PPPDiscrepancySum.lean)、[PPPDiscrepancyMoment](IV/PPPDiscrepancyMoment.lean)、[PPPAddProducts](IV/PPPAddProducts.lean) |
| 附录 A.1 的展开 | `pow_stirlingSecond` 证明第二类 Stirling 数与下降阶乘展开。`factorial_moment` 证明 $E[(N)_j]=\lambda^j$，`poisson_stirling_moment` 得到普通矩多项式，包含零参数、零次。`appendixA1_stirling_sum` 对独立和使用同一估计 | [Stirling](IV/Stirling.lean) |
| 附录 A.2 | 任意概率空间上有限个独立实变量的一般有符号 Rosenthal 不等式，适用于任意整数阶 ≥ 2，含非中心化版 | [CLTRosenthal](IV/CLTRosenthal.lean)、[CLTRosenthalShift](IV/CLTRosenthalShift.lean) |
| §8.1 | 任选一个介于典型增长率与均值增长率之间的 $c$。事件 $\{\ln X_n\ge c\sqrt n\}$ 的概率趋于 0，但对任意正整数 $k$，该事件对 $E[X_n^k]$ 的贡献比例趋于 1。`rare_events` 把文中关于少见路径权重的说明写成这个可检验的推论。`descriptive_values` 另核对 $b=1$ 的两项样本近似数。 | [RealizationRare](IV/RealizationRare.lean)、[RealizationDiscussion](IV/RealizationDiscussion.lean) |
| §8.2 | 把确定前驱也换成独立均匀抽样时，第二步取值为 2 的概率是 $1/4$。保留确定前驱的二叉模型在任何指针分布下该概率均为 0。`predecessor_required` 只比较有限步分布，未断言替代过程的增长阶。 | [RealizationDiscussion](IV/RealizationDiscussion.lean) |
| 附录 A.3 | `Counts.covariance` 在乘积可积时证明 (A.3)，`Counts.mecke_lintegral` 证明非负扩展积分的 (A.4)。`Integrability.counterexample` 在面积为 1 的窗口内证明只要求 H 可积时不能保证协方差有定义 | [PPPAddGeneral](IV/PPPAddGeneral.lean)、[Integrability](IV/Integrability.lean)、[IntegrabilityWindow](IV/IntegrabilityWindow.lean) |
| 附录 A.5 | 对任意非负随机变量与实数 `0 < p < q`，从上尾界推出实积分形式的 (A.7) 及 `E Zᵖ ≤ 1 + pC/(q−p)`。`zeroth_order_formula_fails` 核对零阶时积分公式失效，`negative_order_counterexample` 核对上尾界不能保证负阶矩 | [LayerCake](IV/LayerCake.lean)、[TailOrder](IV/TailOrder.lean) |
| 附录 A.7 | `Grid.Absolute.equationA10` 给出任意实数阶 p ≥ 1 的 (A.10)。`both_uniform` 给出正向和越界两个过程的任意非负绝对幂在 mathlib `UniformIntegrable` 意义下的一致可积性 | [UniformMoments](IV/UniformMoments.lean)、[UniformLogarithms](IV/UniformLogarithms.lean) |
| 附录 A.6、C.4 | 原始实数时间插值的四阶矩、最大单位增量、插值一致误差、以显式紧集和尾界证明插值律族紧性 | [CLTAppendix](IV/CLTAppendix.lean)、[CLTFourthTight](IV/CLTFourthTight.lean) |
| §6.6、附录 B.1 | 有限历史的精确枚举、离散原始矩与期望递推、精确均值公式、(6.27) 和典型指数与均值指数的严格差 | [History](IV/History.lean)、[核查说明](IV/History.md) |
| 附录 B.1 末表 | 对记录的两组各 256 个整数 $X_{16384}$，用有余项界的实对数估计确认样本均值和无偏样本方差分别除以 $2\sqrt{bn}$ 后，全部四个结果与表中数字的距离严格小于 0.0000005 | [SampleRounded](IV/SampleRounded.lean) |
| 附录 B.2–B.3 | 对记录的 27 组小计、324 次试验、11 项总数和 249 个保留项的端点证书，检查 11,124 个前缀在格表示与点表示下的动态规划计数以及实际相容子集数分别相等。此处核对有限记录，不验证伪随机数生成器 | [PPPBench](IV/PPPBench.lean) |

## 核对范围

主定理、命题 4.1 和命题 5.1 已证明。另见[泊松模型与计数](IV/PPP.md)、[布朗运动构造](IV/Wiener.md)、[过程极限与紧性](IV/CLT.md)、[历史枚举与均值](IV/History.md) 四份专项说明。第 5 节同时保留通过占位网格和通过原文标记槽的两条证明。引理 5.6 的主证明用端点格着色与独立泊松阶乘矩，另有附录 C.3 的逐条区间着色证明，从原式 (C.8)–(C.10) 直接导出同一结论。第 8 节没有对总体常数给出带置信界的数值估计。文献比较和开放问题未作为定理或假设。

[SampleData](IV/SampleData.lean) 保存两组模拟终值及各自的整数证书。[SampleLog](IV/SampleLog.lean) 用 128 次幂比较、六阶泰勒多项式及明确的余项界夹住对数，[SampleBox](IV/SampleBox.lean) 把证书转换成实数上下界，[SampleStats](IV/SampleStats.lean) 再对和、平方和及以 255 为分母的样本方差作区间估计。这些是给定样本的描述统计，未据此推断总体常数。

在 `lean/first_batch` 下为 `verify.py` 加上 `--reproduce-iv`，可同时核对原脚本生成的 512 个整数、27 组统计和 324 次试验中每个保留区间的端点及格号。程序用共同分母 $2^{51}$ 表示记录的二进制端点。在不同平台上，解释器、随机数和浮点库的差异可能导致这个可选比对失败。

附录 B.3 从 `scpmath` 仓库根目录运行以下两条命令。第一份脚本的模拟种子为 `202612221233 + b`，第二份为 `202612221734`。记录是有限核对的输入，Python 解释器、随机数生成器和浮点模拟本身不在 Lean 证明范围内。

```sh
python -I -B -X utf8 phase6/source/scripts/audit_chains.py
python -I -B -X utf8 phase6/source/scripts/audit_coupling.py
```
