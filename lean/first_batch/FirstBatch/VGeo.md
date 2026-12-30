# V　第 8 节的几何重试分布与幂律例子

对应 [Minimax Mean Estimation under Unknown and Informative Observation Costs](../../../papers/pdf/minimax-mean-estimation.pdf) 第 16–19 页。入口为 [GeoSummary](V/GeoSummary.lean)，命名空间为 `FirstBatch.V`。下表列出几何分布和渐近分析部分。自适应策略、信息下界和定理 8.1 的合并证明见 [RetryMinimax](V/RetryMinimax.lean) 及其依赖。

| 公开稿 | Lean 结论 | 文件 |
|---|---|---|
| §8.1 的首次成功时间 | `geo_prob`、`geo_never`、`geo_succ_real`、`geo_tail_real`、`geo_hit_real`、`geoKernel`、`geoMix_apply`、`geoMix_never` | [Geo](V/Geo.lean) |
| 式 (8.1)、(8.9) 所用的权重估计 | `retryWeight`、`retryRate`、`retryWeight_range`、`retryWeight_sq`、`retryRate_antitone` | [Geo](V/Geo.lean) |
| 式 (8.5) 和 (8.6) 的条件均值及上界 | `geo_lintegral`、`geo_lintegral_zero`、`geo_mean`、`geo_billed`、`geo_half`、`geo_rate_upper` | [GeoMean](V/GeoMean.lean) |
| §8.2 双侧比较和 §8.4 的中间结论 | `geo_half_tail`、`geo_rate_lower`、`geoMix_rate`、`geo_comparison`、`geo_mass`、`retryRate_atom`、`geo_upper` | [GeoCompare](V/GeoCompare.lean) |
| 式 (8.14) 及其密度 | `PowerLaw.exists_measure`、`map_eq`、`no_atoms`、`strict_cdf`、`integral` | [GeoPower](V/GeoPower.lean) |
| 式 (8.15)、空区间和精确积分 | `PowerLaw.rate_one`、`eq815`、`rate_noncritical`、`rate_critical` | [GeoIntegral](V/GeoIntegral.lean) |
| 表 8.1 同一对象重试列的三个速率 | `PowerLaw.rate_formula`、`critical_formula`、`order_low`、`order_critical`、`order_high` | [GeoOrders](V/GeoOrders.lean) |
| §8.5 等待时间和负矩 | `retry_mean`、`retry_mean_finite_iff`、`retryMoment_finite_iff`、`PowerLaw.moment_lt_top_iff`、`mean_finite_iff`、`root_moment_finite_iff` | [GeoMoments](V/GeoMoments.lean) |
| §8.5 任意成功率分布的平方根速率判据 | `retryRate_truncated`、`retryMoment_iSup`、`retry_root_criterion_along`、`retry_root_theta_iff` | [GeoCriterion](V/GeoCriterion.lean) |
| 表 8.1 和表后结论传到定理 8.1 的实际风险 | `geo_root_moment`、`Retry.adaptive_order`、`adaptive_root_iff_integrable`、`PowerLaw.table_low`、`table_critical`、`table_high`、`usual_rate_iff`、`contrast` | [GeoSummary](V/GeoSummary.lean) |

## 定义和边界情况

成功率属于闭区间 `I = [0,1]`。沿用全文约定，自然数 0 表示从不成功，正整数表示首次成功的尝试序号。对正成功率，把 mathlib 从 0 计数的几何分布平移一位。成功率为零时，分布集中在从不成功的状态。因而第 $j$ 次尝试前尚未成功的事件为 `{t | j ≤ t ∨ t = 0}`，其概率为 `(1-q)^(j-1)`。首次在第 $j$ 次成功的概率等于此概率乘以 $q$，该结论覆盖两个端点。

混合分布由 `Measure.bind` 构造。对每个正实数预算 $b$ 和每个概率分布 $ν$，证明得到

$$
\frac{A_ν(b)}{2\sqrt{2}} \le A_F(b) \le A_ν(b), \qquad
P(T=\infty)=ν(\{0\})\le A_ν(b).
$$

等待时间和负矩的期望取值于扩展非负实数。成功率为零时对正阶负矩的贡献是正无穷。任意概率分布下，等待时间的期望等于 $E q^{-1}$，通常的平方根风险阶成立当且仅当 $E q^{-1/2}<\infty$。这里的充要条件通过对截断负半次矩使用单调收敛定理得到。

## 幂律结论

`PowerLaw` 的假设仅含参数范围和式 (8.14) 的分布函数。证明先构造满足条件的分布，再从分布函数推出任意满足条件的概率分布的密度。表中的阶用 Lean 的 `=Θ[atTop]` 表达，先对趋于无穷的实数预算证明解析结果，再对整数预算的最小最大均方根风险应用定理 8.1。

| 指数 | 同一对象重试的风险阶 |
|---|---|
| $0<β<1/2$ | $Θ(B^{-β})$ |
| $β=1/2$ | $Θ((\log B)/\sqrt B)$ |
| $β>1/2$ | $Θ(B^{-1/2})$ |

对每个 $a>0$ 都有 $E q^{-a}<\infty\iff a<β$。因此在 $1/2<β\le1$ 时，坚持等待每个对象成功会使平均尝试次数无穷，预算内估计依然达到平方根风险阶。该合取命题为 `PowerLaw.contrast`。

表 8.1 的另一列引用文献 [9] 的新对象实验，原稿明确将其列为参照并声明未独立核对全部渐近式。本节证明覆盖本稿的同一对象重试模型，不把文献 [9] 的数值作为假设或结论。

## 允许首次成功后继续观察

若付费重试还可以得到新的成功标志，[AfterSignals](V/AfterSignals.lean) 的 `Retry.After.packet_law` 核对拼接后的完整联合分布。[AfterOrders](V/AfterOrders.lean) 的 `Retry.After.same_order`、`negative_moment`、`table81` 证明上表和负半次矩判据也适用。协议、风险和区间的对应关系见[第五篇总说明](V.md)。
