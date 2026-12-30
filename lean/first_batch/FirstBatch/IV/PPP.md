# IV　泊松点过程与连续切分缺陷

本页对照 [12 月 29 日博客修订稿](https://fishelket.com/wp-content/uploads/2026/12/ulam-kac-2026-12-29.pdf) 与 [12 月 24 日仓库原稿](../../../../papers/pdf/ulam-kac.pdf)。[PPP.lean](PPP.lean) 汇总 §3.1–3.2 的过程构造、有限窗口分布与引理 3.1 的网格证明。[PPPCutExact](PPPCutExact.lean) 汇总修订稿式 (3.6)–(3.13) 的连续证明。以下声明使用命名空间 `FirstBatch.IV.Poisson`。

两处正文改动直接关系到泊松模型。修订稿式 (2.9) 在选中跨切点的 $(x,y]$ 后，使用两个外侧窗上的乘积 $Z(s,x)Z(y,t)$，允许端点相接。[RevisedCut](RevisedCut.lean) 的 `Revised.eq29` 保留标签，`Revised.Example.twelve` 验证四区间例的计数为 12。修订稿 §2.5 将长度 $t$ 的齐次泊松窗内区间数均值写为 $t^2/2$，与 $F(t)=\log Z(0,t)$ 的线性均值增长区分开。[WindowScale](WindowScale.lean) 给出相应定理。旧版这两处的反例只涉及 12 月 24 日文本，详见[版本对照](Revised.md)。

## 过程及其分布

[Process](Process.lean) 将上三角区域 $0\le x<y$ 上局部有限的点集表示为一列有限点集 $A_N$。其定义域为 $0\le x<y<N$，小窗口等于大窗口的限制。检验 $(s,t]$ 时取 $N>t$，因此包含 $y=t$ 的点。强度条件 `Intensity ρ` 是面积测度 $m$ 满足 $m\le ρ\le 2m$。`intensity_of_density` 将原稿的密度条件 $1\le r(x,y)\le 2$ 转成这个条件，允许在零测集上例外。

| 声明 | 结论 |
|---|---|
| `process_exists` | 面积强度下存在概率空间和满足所有 `Process` 条件的点过程 |
| `process_exists_of_intensity`、`process_exists_full` | 任意允许强度下的存在性，后者同时给出计数分布和不相交区域的乘积分布 |
| `Process.same_window_law`、`Process.same_observation_law` | 同强度下，窗口的所有可测避开事件及由其生成的可测观测具有相同分布 |
| `Process.count_measurable`、`Process.count_law`、`Process.count_probability` | 有界可测区域 $D$ 内的计数可测，具有参数 $ρ(D)$ 的泊松分布和相应的点概率 |
| `Process.counts_law`、`Process.counts_independent`、`Process.counts_windows_law` | 任意有限族两两不相交可测区域的联合计数分布是边缘分布的乘积，可分别使用不同窗口 |
| `wedge_area`、`Process.window_count_law`、`Process.window_count_mean` | 面积强度下，$s\le x<y\le t$ 的计数服从均值为 $(t-s)^2/2$ 的泊松分布 |
| `Process.count_mean`、`Process.count_exp_integrable` | 允许强度下计数的均值及任意实指数矩的可积性 |
| `Process.logZ_exp_integrable`、`Process.logZ_integrable_pow`、`Process.logZ_memLp` | $Z$ 可积，$F=\log Z$ 的所有非负整数阶矩有限，且对每个实数 $p>0$ 有 $F\in L^p$ |

[PPPShell](PPPShell.lean) 按 $n\le y<n+1$ 将区域分层，证明每层质量有限且为正。[PPPProduct](PPPProduct.lean) 和 [PPPSampling](PPPSampling.lean) 取可数乘积测度。各层相互独立，每层按该层质量抽取一个泊松计数，并独立地从归一化的层内强度分布抽取一列点。

[PPPCloud](PPPCloud.lean) 取每列的前若干点，个数由该层计数给出。所有候选点都落在对应层中且不同候选点间无端点重合的事件具有概率一。在例外样本上将所有窗口定义为空集，保证构造处处一致。对每个事先固定的实数切点 $u$，几乎处处每个窗口均无端点等于 $u$。这里的概率一事件可以依赖 $u$。

[PPPTally](PPPTally.lean) 证明计数可测。[PPPGenerating](PPPGenerating.lean)、[PPPTest](PPPTest.lean) 和 [PPPProcess](PPPProcess.lean) 计算计数的概率生成函数，由特征函数唯一性得到泊松分布和避开概率 $e^{-ρ(D)}$。[PPPJoint](PPPJoint.lean) 和 [PPPIndependent](PPPIndependent.lean) 将计算推广到有限个不相交区域，用 [WienerChar](WienerChar.lean) 的有限维特征函数唯一性得到联合独立性。

[PPPCloudSpace](PPPCloudSpace.lean) 以避开事件生成窗口上的可测结构。对每个固定的有限点集，细分网格时，区域内被占据的小格数最终恰等于区域内的点数。由此证明计数对该可测结构可测。再由生成族上的测度唯一性，[PPPUniversal](PPPUniversal.lean) 将上述计数定律传递给满足 `Process` 及强度条件的任意实现。[PPPTriangle](PPPTriangle.lean) 积分计算实数窗口面积，[PPPMoments](PPPMoments.lean) 计算泊松均值与矩生成函数，[PPPWindow](PPPWindow.lean) 给出 (3.1)–(3.3) 之后使用的可积性。

## 引理 3.1

式 (3.4) 的 `defect A ω s u t` 等于 $D=F(s,t)-F(s,u)-F(u,t)$。对任意 $s\le u\le t$，所有允许的强度和任意满足 `Process` 的概率空间都可使用以下结论。

| 声明 | 结论 |
|---|---|
| `Process.defect_measurable`、`Process.defect_nonneg` | $D$ 几乎处处可测且几乎处处非负 |
| `Process.integrable_exp_defect`、`Process.exp_defect` | $e^D$ 可积且 $\mathbb E[e^D]\le129$ |
| `Process.integrable_defect_pow`、`Process.defect_moment` | 对整数 $k\ge0$ 有 $\mathbb E[D^k]\le129k^k$，采用 $0^0=1$ |
| `Process.integrable_defect`、`Process.defect_mean_le` | $D$ 可积且 $\mathbb E[D]\le129$ |
| `Process.integrable_defect_rpow`、`Process.defect_moment_real` | 对实数 $p>0$ 有 $\mathbb E[\lvert D\rvert^p]\le129p^p$ |
| `Process.lemma31` | 对实数 $p\ge1$ 给出 `MemLp` 与 `eLpNorm` 上界 $C_p=(129p^p)^{1/p}$，即式 (3.5) |

这里用有限网格上的估计证明式 (3.5)。[PPPCutGrid](PPPCutGrid.lean) 借助 [Occupancy](Occupancy.lean) 的网格占据强度界与 [CutMoment](CutMoment.lean) 的指数矩估计，给出所有网格上统一的常数 129。[RasterLimit](RasterLimit.lean) 对三个固定窗口给出几乎处处最终相等。[PPPCutExp](PPPCutExp.lean) 使用 Fatou 引理将指数矩估计传至连续模型。[PPPCut](PPPCut.lean) 再用 $x^p\le p^p e^x$ 和实际的 $L^p$ 范数公式得到结论。

### 修订稿式 (3.6)–(3.13) 的连续证明

导入 `FirstBatch.IV.PPPCutExact` 后，以下声明位于 `FirstBatch.IV.Poisson.Cut`。证明直接处理 $0\le s\le u\le t$，保留左端点 $s$，因此无需平移强度函数。取任意整数 $N>t$，用同一有限点集 $A_N$ 计算各窗。

| 式号 | 声明与内容 |
|---|---|
| (3.6)–(3.8) | [PPPCutRatio](PPPCutRatio.lean) 的 `eq36`、`eq37`、`eq37_window` 将确定性计数分解用于实际过程，给出 $e^D=1+R$。`eq38` 将每个严格跨切点的区间的贡献控制在 $1/(Z(x,u)Z(u,y))$ 以内。 |
| (3.9) | [PPPCutTiles](PPPCutTiles.lean) 的 `eq39` 使用半开单位窗 $[a,a+1)$，对满足 $a\le x<y<a+1$ 的点计数。左右两组被占据的单位窗分别给出 $2^{A_L}$ 和 $2^{A_R}$ 的计数下界。 |
| (3.10) | [PPPCutBoxes](PPPCutBoxes.lean) 的 `Nij_fiber`、`eq310` 按 $i=\lfloor u-x\rfloor$、$j=\lfloor y-u\rfloor$ 分类，证明 $R\le\sum_{i,j}N_{ij}2^{-A_{ij}}$，其中 $A_{ij}=A_L+A_R$。`off_bins` 证明有限指标范围外的项恒为零。`box_area` 和 `box_mean` 给出裁剪后的盒面积至多 1、泊松均值至多 2。 |
| 独立性 | [PPPCutGeometry](PPPCutGeometry.lean) 的 `tile_area` 和 `region_disjoint` 证明各单位窗对应的三角形面积为 $1/2$，它们与跨切点盒两两不交。[PPPCutIndep](PPPCutIndep.lean) 的 `independent_record`、`independent_tiles`、`independent_box` 证明所有指示量相互独立，且 $N_{ij}$ 与 $A_{ij}$ 独立。 |
| (3.11) | [PPPCutWeights](PPPCutWeights.lean) 的 `occupied_probability` 证明占据概率至少为 $q=1-e^{-1/2}$。对每个实数 $p>0$，`decay_pos` 和 `eq311` 给出 $c_p=-\log(1-q+q2^{-p})>0$ 与 $\mathbb E[2^{-pA_{ij}}]\le(1-q+q2^{-p})^{i+j}\le e^{-c_p(i+j)}$。 |
| (3.12) | [PPPCutCount](PPPCutCount.lean) 的 `Nij_law`、`Nij_moment` 给出泊松计数律与 $\mathbb E[N_{ij}^p]\le M_p=p^p\exp(2(e-1))$。`term_moment` 和 `eq312` 对每个实数 $p>0$ 给出 $\lVert N_{ij}2^{-A_{ij}}\rVert_p\le M_p^{1/p}e^{-c_p(i+j)/p}$。 |
| (3.13) | [PPPCutSeries](PPPCutSeries.lean) 的 `normSeries` 为 $\mathbb N^2$ 上各项范数之和。`series_finite` 把它化为有限和，`series_bound` 以等比级数控制。[PPPCutExact](PPPCutExact.lean) 的 `defect_log` 和 `eq313` 依次使用 $0\le D=\log(1+R)\le R$ 和 $L^p$ 三角不等式，给出 $\lVert D\rVert_p\le\sum_{i,j}\lVert N_{ij}2^{-A_{ij}}\rVert_p<\infty$。 |

`direct_nonnegative` 与 `direct_lemma31` 对每个实数 $p\ge1$ 给出 `MemLp` 和统一上界 $M_p^{1/p}(1-e^{-c_p/p})^{-2}$，没有调用网格上的缺陷估计。若端点允许为负，`clamp_defect` 利用所有点几乎处处满足 $0\le x<y$，将三个端点截到非负半轴而保持缺陷不变。

## §3.4　连续点过程中的严格常数

[PPPTiltRates](PPPTiltRates.lean) 汇总连续证明。以下声明位于 `FirstBatch.IV.Poisson.AddOne`。`strict` 只用齐次 `Process` 和 `Rates` 定义中的两个极限，未调用有限网格模型的严格常数结论。

| 式号 | Lean 声明及其内容 |
|---|---|
| (3.30)–(3.32) | [PPPAddPoint](PPPAddPoint.lean) 的 `gain` 是插入一个点后对数计数的变化。`eq331`、`eq332` 对所有原来不含该点的点集成立。`eq332_ae` 处理每个固定点几乎处处的情形。`Q_nonneg`、`gain_nonneg`、`gain_le` 分别给出 $Q\ge0$ 及 $0\le\Delta F\le\log 2$。 |
| (3.33)–(3.35) | `Q_decomposition` 把 $Q$ 写成两个切分误差和一个短窗口对数计数之和。[PPPAddJensen](PPPAddJensen.lean) 的 `q_moment`、`triangle_short`、`triangle_double` 给出齐次与一般强度下的 $C_0=258+\frac12\log2$ 和 $C_1=258+\log2$。`g_convex`、`gain_jensen`、`eq335`、`uniform_gain` 给出各自的下界 $d_i=\log(1+e^{-C_i})>0$。 |
| (3.36)–(3.38) | [PPPAddStrip](PPPAddStrip.lean) 的 `strip_area` 证明 $T\ge1$ 时开条带的面积为 $T-\tfrac12$。[PPPAddCov](PPPAddCov.lean) 证明 `M_mean`、`M_variance`、`eq337`、`eq338` 和 `variance_lower`，得到 $V(T)\ge d_0^2(T-\tfrac12)$。 |
| (3.39) | [AnnealedLimit](AnnealedLimit.lean) 的 `Process.equation339` 给出总和。[PPPAddSeries](PPPAddSeries.lean) 的 `Series.eq339_terms` 给出每个样本按子集大小求和的等式，以及每个 $k\ge0$ 的真实 $k$ 元相容子集数的可积性和期望 $T^{2k}/(2k)!$，包括 $T=0$。 |
| (3.40)–(3.41) | [PPPTiltDeriv](PPPTiltDeriv.lean) 的 `mean_deriv` 由泊松指数矩控制积分号下的导数。[PPPTiltExpect](PPPTiltExpect.lean) 的 `eq340` 在 $s\in[0,1]$ 各点给出导数等于期望加点代价的面积积分。`derivative_lower`、`eq341` 由强度一致下界和中值定理得到均值增长量。 |
| (3.42) | [PPPTiltLaw](PPPTiltLaw.lean) 的 `eq342`、`L_mean`、`tilted_prob` 证明似然比公式，得到同一样本空间上重新加权的概率测度。[PPPTiltVoid](PPPTiltVoid.lean) 的 `tilted_process` 检查每个观测窗口的避开概率，证明强度恰在条带内增加 $s$。 |
| (3.43)–(3.45) | [PPPTilt](PPPTilt.lean) 的 `cancel_tilt`、`eq343`、`eq344`、`eq345` 给出 Jensen 不等式、对数似然比均值及最终比较。取 $\varepsilon_0=\min(1,d_1/2)>0$，`bracket_pos` 证明修正项严格为正。 |
| 引理 3.3 结尾 | `bracket_asymptotic` 给出 $s\ge0$ 时余项的绝对值至多 $s^3$。`strip_ratio`、`log_cosh_ratio`、`variance_rate_lower`、`mean_rate_upper` 取实数时间极限，推出 $v\ge d_0^2$ 和 $\lambda\le1-\mathrm{bracket}(\varepsilon_0)$。 |

逐项证明 (3.39) 时，[PPPAddSeriesComb](PPPAddSeriesComb.lean) 的 `Series.coeff_step` 按唯一的最后一个区间分类。[PPPAddSeriesMark](PPPAddSeriesMark.lean) 和 [PPPAddSeriesLaw](PPPAddSeriesLaw.lean) 证明带标记的 Mecke 公式 `Series.marked_mecke`，被积函数可同时依赖该点和整个窗口点集。[PPPAddSeriesMeas](PPPAddSeriesMeas.lean) 验证所需的联合可测性并导出期望递推。[PPPAddSeriesIntegral](PPPAddSeriesIntegral.lean) 的 `Series.term_wedge` 积分得到每一步从 $T^n/n!$ 到 $T^{n+2}/(n+2)!$ 的公式。

## §5.3　泊松计数与伯努利指示量

导入 [PPPDiscrepancy](PPPDiscrepancy.lean) 后，以下声明位于 `FirstBatch.IV.Poisson.Discrepancy`。对每个 $q\in[0,1]$，先抽取 $N\sim\operatorname{Poisson}(q)$ 和独立辅助硬币。若 $N>0$，则令 $B=1$。若 $N=0$，则令 $B$ 等于该硬币，其成功率为 $(q-1+e^{-q})/e^{-q}$。因此 $B$ 与 $N$ 相关，不同槽之间独立。

| 原稿 | 声明与对应模块 |
|---|---|
| (5.8)–(5.11) | [PPPDiscrepancyPair](PPPDiscrepancyPair.lean) 中 `trial_count`、`conditional`、`trial_bit`、`endpoints` 证明泊松边缘分布、零计数下的条件成功率、伯努利边缘分布及 $q=0,1$ 的边界行为 |
| (5.14) | [PPPDiscrepancyGap](PPPDiscrepancyGap.lean) 中 `gap_mean`、`gap_mean_le`、`gap_moment` 证明 $Y=\lvert N-B\rvert$ 满足 $\mathbb E[Y]=2(q-1+e^{-q})\le q^2$ 及 $\mathbb E[Y^k]\le C_kq^2$ |
| (5.12)、(5.15)–(5.16) | [PPPDiscrepancyArray](PPPDiscrepancyArray.lean) 中 `pair_indep`、`Y_indep`、`total_moment` 处理可数乘积空间及任意有限子族。[PPPDiscrepancyClock](PPPDiscrepancyClock.lean) 中 `T₁_eq`、`shortRate_bound`、`budget_le`、`budget_cutoff` 采用原稿的槽范围 $1\le i\le n$、$1\le r\le b$，在 $R=\log^2(n+2)$ 下给出 $\sum_{i,r}q_i^2\le(1+\log(n+2))^5$ |
| (5.17) | [PPPDiscrepancyRosenthal](PPPDiscrepancyRosenthal.lean) 中 `PPP.eq517` 给出三项上界。对独立非负变量先证明更强的 `PPP.positive_sum_bound`，只用各项期望之和的 $k$ 次方与各项 $k$ 次矩之和。证明在 $S^k=\sum_i X_i S^{k-1}$ 中逐个剔除当前项，使用独立性和幂不等式。本步骤无需引用附录 A.2 的一般中心化 Rosenthal 不等式 |
| 引理 5.3、(5.13) | `lemma53_int` 对任意正整数阶给出 $L^k$ 范数界，`lemma53` 由概率空间上的范数单调性推广到实数 $p\ge1$。右侧统一为 $C_p(1+\log(n+2))^5$ |

## §5.3–5.4　共同标记、补充强度和原始联合分布

导入 [PPPMatchFull](PPPMatchFull.lean) 并打开 `FirstBatch.IV.Poisson.Marked`。以下定理同时使用一个联合分布 `joint b n`，其中 $b\ge1$，$n$ 是给定的前缀上界。抽样过程与矩阶 $p$ 无关。

| 声明 | 结论 |
|---|---|
| `ptr_law` | `ptr b` 的推前测度恰为 [Sampling](Sampling.lean) 中的 `pointerLaw b`，包含全部可数个离散指针 |
| `process` | `cloud b n` 给出下至任意小窗口、上至任意大窗口的同一个齐次单位强度泊松过程 |
| `cost₁_bound`、`cost₂_bound` | 泊松与伯努利计数间的差异 $T_1$、补充点数 $T_2$ 都满足对任意实数 $p\ge1$ 的 $L^p$ 范数上界 $C_p(1+\log(n+2))^5$ |
| `mismatch_le` | 将每个短矩形中的离散指针数与连续点数相减，取绝对值后对全部短矩形求和，几乎处处不超过 $T_1+T_2$ |

1. [PPPMark](PPPMark.lean) 将泊松项数、辅助硬币、独立位置序列和备用离散标记放到同一个样本空间。位置序列独立于泊松项数及辅助硬币。对每个泊松项，标记由连续位置的左端点所在格确定。[PPPMarkBox](PPPMarkBox.lean) 与 [PPPMarkMix](PPPMarkMix.lean) 的 `spread_with_label` 给出联合分布。标记在可选集合中均匀，给定标记为 $j$ 时位置在 $C_j\times C_i$ 中均匀。有限数组的计数分裂与叠加由 [PPPMarkCounts](PPPMarkCounts.lean) 的 `items_joint_law` 证明。
2. [PPPMarkSlot](PPPMarkSlot.lean) 中 `pointer_of_count` 在泊松计数为正时使用首个点的标记。零计数且 $B=1$ 时使用独立位置序列的首个标记。若 $B=0$，则使用在非可选集合上均匀的备用指针。空的可选集合不产生短项，备用的虚设位置不参与计数。`slot_short`、`slot_long` 和 `slot_pointer` 给出精确概率。[PPPMatchProjection](PPPMatchProjection.lean) 进一步证明整列推前测度及 $T_1$ 的分布传递。
3. [PPPMatch](PPPMatch.lean) 以互不相交的两类索引同时抽取原有槽和独立新增项。`source_indep` 与 `superposition` 给出独立性和逐样本加法等式。内部索引 $(i,j)$ 先写终点格，再写起点格。引理 5.4 中 $\Delta_j\Delta_i>b/i$ 由 [Clock](Clock.lean) 的 `match_direction` 提供。
4. [PPPMatchMean](PPPMatchMean.lean) 的 `one_slot_box`、`original_box`、`added_box`、`both_box_law` 给出单槽均值 $1/i$、原始均值 $b/i$、补充均值 $\Delta_j\Delta_i-b/i$ 及合并后的泊松分布。`matched_counts` 在全部短矩形的并集上给出任意互不相交可测区域的单位强度联合计数分布。
5. [PPPMatchCost](PPPMatchCost.lean) 中 `T₂_eq`、`T₂_law`、`T₂_mean` 证明实际新增点数及 (5.23) 的均值。`extraMean_le` 给出 $T_2^*\le R^2(1+\log(n+1))/4$。该界来自时钟格长度的望远镜求和，直接推出 (5.24)。`lemma55` 给出引理 5.5 的各阶矩结论。
6. [PPPMatchJoint](PPPMatchJoint.lean) 和 [PPPMatchWindow](PPPMatchWindow.lean) 以独立背景过程填充短矩形之外的区域。短矩形中保留上述原有点和补充点。[PPPMatchSimple](PPPMatchSimple.lean) 与 [PPPMatchProcess](PPPMatchProcess.lean) 证明所有窗口的一致性、端点分离和任意可测区域的避开概率。
7. [PPPMatchCounts](PPPMatchCounts.lean) 将点的标签计数转成真实点集计数。[PPPMatchGood](PPPMatchGood.lean) 与 [PPPMatchDistance](PPPMatchDistance.lean) 验证每个槽的公共标记及计数差，再将原稿的槽索引转换成 Lean 中从零开始的索引。[PPPMatchFull](PPPMatchFull.lean) 逐样本求和，得出用来比较全部前缀的 `mismatch_le`。

## 附录 A.1、A.4

[PPPDiscrepancyShift](PPPDiscrepancyShift.lean) 在参数 $\lambda\ge0$ 下直接由概率质量函数得到泊松移位恒等式及二次移位恒等式。`PPP.appendixA1` 给出 $\mathbb E[N^k]\le C_k(\lambda+\lambda^k)$。[PPPDiscrepancySum](PPPDiscrepancySum.lean) 的 `PPP.poisson_sum` 与 `PPP.poisson_sum_moment` 证明独立泊松变量的有限和也满足该结论。

[PPPDiscrepancyMoment](PPPDiscrepancyMoment.lean) 的 `PPP.poisson_product_bound` 对均值均不超过 $w$ 的两个独立泊松变量给出 (A.5) 的 $C_kw^2(1+w)^{2k-2}$ 上界。`PPP.poisson_collision_bound` 对单变量的有序二阶碰撞数 $N(N-1)$ 给出同阶的幂矩上界。两者都同时给出实值被积函数的可积性。

[PPPAddProducts](PPPAddProducts.lean) 的 `PPP.appendixA6` 给出 (A.6) 的上界和多项式展开。两个版本紧接着对 $0\le w\le1$ 写成 $w^2+2w^{k+1}+w^{2k}\le3w^2$。在 $w=1$ 时左侧为 4，`coefficient_three_fails` 对每个 $k$ 都给出反例。`coefficient_four` 证明 $k\ge1$ 时此处可改为 $4w^2$，`coefficient_four_uniform` 对所有 $w\ge0$ 给出 $4w^2(1+w)^{2k-2}$ 的统一上界。这个修正不改变 (A.5)。

## 附录 A.3　一般强度和有限窗口的加点公式

[PPPAddGeneral](PPPAddGeneral.lean) 的 `AddOne.General.Counts` 在任意可测空间 $E$ 上以有限强度可测集的计数记录点过程。记录取值为自然数，允许强度有原子，同一位置也能有多个点。每个集合的记录几乎处处等于同一个随机测度对该集合的取值。给定通常的泊松边缘分布和不相交区域计数的独立性，泛函只要求对这些计数生成的可测结构可测。强度的总质量可以是无穷。

- [PPPAddCount](PPPAddCount.lean) 从泊松概率质量函数得到乘积泊松分布按任一坐标加权后的移位公式。[PPPAddSplit](PPPAddSplit.lean) 把任意有限组可能重叠的观测区域分解成不相交的可测区域。[PPPAddTests](PPPAddTests.lean) 将每个小区域上的移位求和，得到有限维分布恒等式。
- `Counts.mecke_measure` 由所有有限维分布的唯一性得到整条计数记录的加点恒等式。`Counts.mecke_lintegral` 对非负可测泛函证明 (A.4)，允许两侧无穷。
- `Counts.mecke_integrable_iff` 证明 $H(\Pi)\Pi(A)$ 可积等价于插入一点后的被积函数在联合测度上可积。`Counts.mecke_integral` 和 `Counts.covariance` 给出实值 (A.4) 与 (A.3)。将协方差解释为有限实数时，除 $H(\Pi)$ 可积，还需要 $H(\Pi)\Pi(A)$ 可积。两个版本都只写了 $H$ 可积，[IntegrabilityWindow](IntegrabilityWindow.lean) 的 `Integrability.counterexample` 给出反例。正文中 `F_L₂` 和 `M_L₂` 确保乘积可积。
- 对正文所用的有限点集，[PPPAddWindow](PPPAddWindow.lean)、[PPPAddBias](PPPAddBias.lean) 和 [PPPAdd](PPPAdd.lean) 直接从避开事件生成的可测结构证明 `AddOne.Window.mecke_lintegral`、`mecke_integral` 和 `covariance`。[PPPAddObservable](PPPAddObservable.lean) 证明窗口对数计数可测。此处点集插入与计数加一对每个固定点几乎处处一致。

## 附录 B.2　324 次固定种子试验

[原始脚本](../../../../phase6/source/scripts/audit_coupling.py) 的 SHA-256 为 `019ce3056cbf34a0bd25504d5fef486d0e2a57781c62eef1d2b213b7905766bd`。在仓库根目录以 CPython 3.14.6 执行 `python -I -B -X utf8 phase6/source/scripts/audit_coupling.py`，使用脚本内的固定种子 202612221734。脚本全部断言通过，输出与原稿表格的 11 个数字逐项一致。

[PPPBenchData](PPPBenchData.lean) 记录 27 组小计和每次试验的保留项。表中半径记录为 $10R$，连续坐标以 $2^{51}$ 为共同分母，整数分子来自 Python 的 `float.as_integer_ratio()`，没有十进制舍入。[PPPBench](PPPBench.lean) 给出所有前缀上的计数结论。导入 `FirstBatch.IV.PPPBench` 后，相关声明位于 `FirstBatch.IV.Poisson.Bench`。

| 声明 | Lean 核对的内容 |
|---|---|
| `schedule_correct`、`validated` | 全部参数组合和每组 12 次试验。检查每组的指针数恒等式、删薄为零、保留项数及各端点的格归属。格归属通过正整数平方不等式检验 |
| `table_correct` | 对 27 组小计求和，按原表次序得到 $324,11124,0,31753,6799,3302,3281,2646,14486,7163,249$ |
| `counts` | 从逐次记录独立求和得到 324 次试验、11,124 个前缀和 249 个保留项 |
| `run_valid`、`compatible_iff` | 每次试验的保留项均按右端点严格递增，各项不共用端点格。任意两项的离散比较 $i\le j'$ 等价于连续比较 $y\le x'$ |
| `all_comparisons` | 对每次试验和每个 $0\le k\le n$，按最近相容前项执行的动态规划在离散与连续两侧结果相等。另由 `countPacks_congr` 直接证明真实的相容子集数相等 |

脚本生成的随机数、浮点运算和逐次记录属于实验输入。Lean 对给定记录作精确核对，未形式化 Python 解释器或伪随机数实现。前述解析定理均不依赖这些实验记录。

<details>
<summary>复现分组小计和精确端点数据</summary>

将以下代码从仓库根目录交给同一版本的 Python 执行。记录函数只在原脚本的 `trial` 返回时读取局部变量。输出的三部分依次为共同分母、各组小计和逐次记录，按原顺序每 12 次记录对应一个 `Block`。

```python
import json, runpy, sys
traces=[]
def capture(frame,event,arg):
    if event=="return" and frame.f_code.co_name=="trial" and frame.f_code.co_filename.endswith("audit_coupling.py"):
        f=frame.f_locals
        traces.append([f['b'],round(f['R']*10),f['n'],f['simple']])
script = runpy.run_path("phase6/source/scripts/audit_coupling.py")
trial,totals=script["trial"],script["totals"]
keys = ["samples","prefixes","thinned","added_long","added_short","bernoulli_only","poisson_excess","diagonal","discrete_long","tied_pairs_deleted","preserved"]
rows=[]
sys.setprofile(capture)
for b in (1,2,4):
    for R in (0.3,2.5,20):
        for n in (4,21,75):
            start=totals.copy()
            for _ in range(12):
                trial(n,b,R)
            rows.append([b,round(R*10),n]+[totals[k]-start[k] for k in keys])
sys.setprofile(None)
assert len(traces)==324 and sum(len(t[3]) for t in traces)==249
assert [sum(r[3+i] for r in rows) for i in range(len(keys))]==[324,11124,0,31753,6799,3302,3281,2646,14486,7163,249]
scale=max(v.as_integer_ratio()[1] for t in traces for x,y,j,i in t[3] for v in (x,y))
def encode(v):
    a,d=v.as_integer_ratio()
    assert scale%d==0
    return str(a*(scale//d))
for t in traces:
    t[3]=[[encode(x),encode(y),j,i] for x,y,j,i in t[3]]
print(json.dumps([str(scale),rows,traces]))
```

</details>
