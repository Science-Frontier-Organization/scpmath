# AD　自适应重数与编码障碍

**Adaptive multiplicities and coding barriers**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　B / C / F / G

## 研究问题 · Question

不同路线可能采用不同的检查办法，即使每份输入都只被检查几遍，也不能直接把各段成功的概率相乘。三位输入就能暴露问题。把同一输入的多种说明分开计数，才得到带修正的估算。

## 待核命题 · Claim for review

对拥塞至多 $k$ 的自适应模式支持，$\prod_i W_i\ge\mu(D)^k e^{-\mathcal E}$，修正项有 Ad2 的三种界。三比特反例否定若干无修正式。在 Er1 的固定类型条件下，自适应抹除码在抹除比例不超过一半时码率为一，超过一半时为二元熵。

For adaptive selected pattern supports of congestion at most $k$, $\prod_i W_i\ge\mu(D)^k e^{-\mathcal E}$ with three correction bounds in Ad2. A three-bit example refutes uncorrected variants. Adaptive erasure codes have rate one through erased fraction $1/2$, and binary entropy above it in Er1's fixed type setting.

## 证明与材料 · Proofs and supporting text

- [Adaptive multiplicities of literal tests between fixed states](../source/ADAPTIVE.md)
- [Can high entropy of the inputs make the exterior records dense?](../source/ERASURE.md)

相关单元 · Related units　[C · 布尔语义只读一次的覆盖下界](C.md) · [V · 线性时间见证的内部支持数](V.md) · [U · 强制探测与同时切割的局限](U.md)

## 反驳入口与适用边界 · Where to challenge the proof

一个输入上选中的出现次数不能限制其他输入上事件描述的重叠。重新选择可能改变重读。组合码未必可由小规模可靠程序实现。

Recompute the relative entropy identity using the positive product law before conditioning. On the three-bit cube distinguish description mass from the probability of the event. For erasures test both ordered pairs on the same fixed joint type before concatenation.

A bound on the number of occurrences chosen on an input need not bound overlaps between event descriptions elsewhere. Reselection may change rereads. The erasure code is a combinatorial object with no guarantee of realizability by a sound small program.

## 形式化范围 · Formal scope

无 Lean 证明。自适应实验涉及 Ad1–4，切割实验只测拼接想法。

No Lean proof. The replayed adaptive experiment concerns Ad1–4. The cut-capacity check tests the joining idea only, with no independent asymptotic code verification.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit AD
~~~

- [adaptive](../source/scripts/audit_adaptive.py) · [结果 · Reference](../source/audit/adaptive_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Reimer on disjoint occurrence](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/proof-of-the-van-den-bergkesten-conjecture/8732DD27B55177AA737CC41A423186F2), [Finner on fixed dependencies](https://doi.org/10.1214/aop/1176989534) and [the fixed-type capacity theorem](https://www.renyi.hu/~simonyi/permcapori.pdf#page=10) are separate antecedents.
