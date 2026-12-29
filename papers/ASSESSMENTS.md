# 论文增量与简评 · Manuscript advances and assessments

[论文索引及全文 · Papers and full texts](README.md#fulltext) · [版本与定理核对 · Versions and results](AUDIT.md) · [原始材料 · Sources](MAP.md)

**增量评级**按公开稿相对仓库原始文稿的数学增量分三档。重大拓展引入新定理或扩大适用范围，定量强化给出更精确的界，证明细化补全已有论证。评级仅供项目内部比较，同行评议和证明验证另计。<br>
**Advance** compares each manuscript with its source notes. The three levels distinguish new results or wider scope, sharper bounds and proof detail. These internal assessments are separate from peer review and verification.

| 论文 · Paper | 增量评级 · Advance | 成果简评 · Assessment | 证明与复核 · Evidence |
|---|---|---|---|
| **[I](PLAN.md#p1)**<br>语义只读一次 | [定量强化](AUDIT.md#p1)<br>Sharper bounds | 给出可重读小比例数据位时，指数下界仍成立的显式长度条件。<br>An explicit length threshold preserves the exponential bound when a small fraction of data bits may be reread. | 组合核心经 Lean 验证，重读推论为纸证<br>Core in Lean, reread corollary on paper |
| **[II](PLAN.md#p2)**<br>有理幂通信成本 | [重大拓展](AUDIT.md#p2)<br>Major | 最小割给出每个长度的精确位数，还能确定随机通信成本的首项。<br>A minimum cut determines the exact bit count and the leading randomized cost. | 纸证，有限枚举<br>Proof and enumeration |
| **[III](PLAN.md#p3)**<br>二元传导链 | [重大拓展](AUDIT.md#p3)<br>Major | 同一族分布让多种代价同时达到最坏值，追加样本的风险可精确归约为伯努利估计。<br>One family attains the bounds for several costs. Extra sampling reduces to Bernoulli estimation. | 纸证，小维算例<br>Proof and small cases |
| **[IV](PLAN.md#p4)**<br>Ulam–Kac 加法过程 | [证明细化](AUDIT.md#p4)<br>Proof detail | 同时控制所有前缀，把对数增长的过程极限用于首次越界时间。<br>Coupling all prefixes transfers the log-growth limit to first passage. | 纸证，耦合算例<br>Proof and coupling checks |
| **[V](PLAN.md#p5)**<br>观测成本与均值 | [定量强化](AUDIT.md#p5)<br>Sharper bounds | 用双向界把未知等待成本下的置信区间推广到无个体上限的几何重试。<br>Two-sided bounds extend confidence intervals to uncapped geometric retries. | 纸证，有限预算算例<br>Proof and budget checks |
| **[VI](PLAN.md#p6)**<br>重读预算层次 | [重大拓展](AUDIT.md#p6)<br>Major | 对满足缩放条件、增长快于对数的次线性预算，即使只差一个常数因子也能严格分层。<br>Admissible superlogarithmic sublinear scales admit strict constant-factor hierarchies. | 线性核心经 Lean 验证，一般推广为纸证<br>Linear core in Lean, extensions on paper |
| **[XI](PLAN.md#p11)**<br>零点质量 · v4.0 | [重大拓展](AUDIT.md#p11)<br>Major | 无上限估计可用任意已知包络。对一族快速衰减包络，还刻画了所需的重试深度。<br>Uncapped estimation covers arbitrary known envelopes. A rapid-decay family yields a retry-depth threshold. | 纸证，有限深度算例<br>Proof and finite-depth checks |

## 复核提示 · Notes for reviewers

- [I 与 VI](AUDIT.md#p6)　VI 的定理 5.2 可独立于下界检查。定理 6.5 使用 I 的非一致下界，详见[依赖关系](../research/phase7b/DEPENDENCIES.md)及 VI 第 8 节。<br>
  VI, Theorem 5.2 is independent of the lower bound. Theorem 6.5 uses the nonuniform bound from I. See the [dependencies](../research/phase7b/DEPENDENCIES.md) and VI §8.
- [V 与 XI](AUDIT.md#p11)　V 估计结果均值，XI 检测和估计零点质量。个体上限下的几何重试均值问题单列为 [F14](RESERVE.md#r11)。<br>
  V estimates an outcome mean. XI tests for and estimates a zero atom. [F14](RESERVE.md#r11) covers mean estimation with capped geometric retries.
- 引用时请注明版本。博客未标版本的稿件可用[核对表中的日期和文件校验值](AUDIT.md#versions)定位。<br>
  Cite the version reviewed. For unversioned texts, the [date and file digest](AUDIT.md#versions) identify the copy.
