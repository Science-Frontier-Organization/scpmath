# 第四篇第 6.6 节及附录 B.1

[原文](../../../../papers/pdf/ulam-kac.pdf)及[核对程序](../../../../phase6/source/scripts/audit_chains.py)。导入 [FirstBatch.IV.History](History.lean)，以下声明均在 `FirstBatch.IV.Checks` 中。

## 从独立指针到均值增长率

[HistoryBook](HistoryBook.lean) 定义 `Book b n`，其中第 i 行为 b 个可重复的指针，每个指针落在 0 到 i（含）之间。行号从 0 起算。`snocRow` 给出加一行的双射，`numBooks` 证明共有 (n!)ᵇ 条历史。`preserves_values` 和 `snap_snoc` 证明加一行只在末端增加一个递推值，`total` 证明递归求和与逐条枚举相同。`counts_intervals` 对每条历史调用区间表示，重复指针也按标号分别计数。

[HistoryMean](HistoryMean.lean) 的 `sum_books`、`raw_moment` 在原始无穷乘积概率空间中把有限求和除以 (n!)ᵇ，适用于任意自然数阶矩。`mean_recurrence` 从独立均匀指针推导
\[
 (n+1)(a_{n+1}-a_n)=b\sum_{i=0}^{n}a_i,\qquad a_0=1.
\]
[HistoryPoly](HistoryPoly.lean) 的 `exact_mean`、`audit_mean` 以二项式恒等式解出 \(a_n=\sum_{j=0}^n\binom nj b^j/j!\)，也核对了原程序里的期望公式。

[HistoryBound](HistoryBound.lean) 直接证明 (6.27)。上界来自指数级数，下界在 \(\sqrt{bn}\ge b+1\) 时取第 \(\lfloor\sqrt{bn}-b\rfloor\) 项，其余长度用 \(a_n\ge1\)。由 `lower` 和 `upper` 得到任意 b ≥ 1 和 n ≥ 0 时
\[
 0\le 2\sqrt{bn}-\log a_n\le 2\bigl(b+2+\log(n+2)\bigr).
\]
`eq627` 给出大 O 形式。此处未把文献 [5] 的渐近式设为前提。

[HistoryGap](HistoryGap.lean) 中 `eq628` 给出原归一化下的几乎处处收敛和依概率收敛。`exponent_gap` 用主定理的同一对常数，比较 \(\log E[X_n]\)、\(\log X_n\)、内部节点数的对数，并证明 \(\log X_n / \log E[X_n]\) 几乎处处和依概率收敛到 \(\lambda<1\)。其中 `Grid.Absolute` 的无条件存在性见 [Main](Main.lean) 的 `theorem_1_1`。

## 附录 B.1 的精确表

| 项目 | Lean 结果 |
|---|---|
| 五个端点的十条区间 | [HistoryCut](HistoryCut.lean) 的 `family_counts`、`five_positions` 给出 1,024 个区间族、5,120 次切分、5,120 次删除。`dp` 证明按右端点排序的动态规划等于全部相容子集的个数。`omission` 对所有内部区间的相容子集给出删除不等式。这些断言对任意有限区间族成立。切分采用原稿 (3.6) 的恒等式，关于 (2.9) 见 [Erratum](Erratum.lean)。 |
| 九条带标号区间 | [HistoryColor](HistoryColor.lean) 的 `color_average` 对任意有限标号集和任意自然数配对权重求和。[HistoryNine](HistoryNine.lean) 的 `endpoint_count` 使用程序记录的九条区间，保留两份 (0,2)，核对 512 种着色、J = 25 和跨色共端点数总和 6,400。 |
| 五组递推 | [HistoryTable](HistoryTable.lean) 的 `history_table` 对 (b,n) = (1,6)、(1,7)、(2,3)、(2,4)、(3,3) 逐行验证历史数、不同输出数及一至三阶原始和。具体整数写在定理陈述中。 |

[HistoryDigits](HistoryDigits.lean) 以 8,192 为基数打包频数。`exact_digit` 由总历史数小于基数证明无进位，`exact_distinct` 与 `exact_moment` 由此还原取值数和各阶矩。表的算术由 Lean 内核归约完成。附录内按固定种子得到的浮点模拟值属于历史运行记录，不作为概率定理或参数的定义。
