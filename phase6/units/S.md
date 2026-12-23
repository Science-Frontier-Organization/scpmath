# S　单调承诺问题与不相容的全域扩展

**Monotone promise interpolation and incompatible extensions**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　C / E / F

## 研究问题 · Question

两个解题办法在指定样本上可以总是给出相同答案。要求它们在任何样本上都一致，会强得多。对这里这组样本，做到这一点就与解决原来的复杂性问题相连，因此不能用它直接完成证明。

## 待核命题 · Claim for review

同一乘积承诺问题分别有一致对数空间算法和一致多项式规模单调电路，并有高分离深度和线性单侧零测试下界。存在同时属于单调 P 和一致 NL 的同一个全域扩展，当且仅当 P 等于 NL。

A product promise admits a uniform log-space algorithm and a separate uniform polynomial-size monotone circuit with large separating depth and a linear one-sided zero-test lower bound. A single total extension simultaneously in monotone P and uniform NL exists exactly if P equals NL.

## 证明与材料 · Proofs and supporting text

- [A common promise with two algorithms and the cost of a single extension](../papers/S_PROMISE.md)

### 补充材料 · Companion notes

- [同一承诺问题的两种算法、深度下界和全化的代价](../source/INTERPOLATION.md)

相关单元 · Related units　[L · 稀疏投影、清零与共同困难分布](L.md) · [M · 生成关系上的线性负查询代价](M.md) · [N · 普通图与二分图上的 Odd](N.md)

## 反驳入口与适用边界 · Where to challenge the proof

两个算法在承诺以外可以分歧。承诺内的极小输入未必是全域函数的极小正例。检查合取型真值表归约。等价式没有判定其中任何一端。Q 使用另一全函数。

Test the list construction on repeated input rows and output columns. Count sunflower cores by support and internal pattern. Condition on odd color parity only after bounding the unconditioned compression error. In the product argument use the unconditioned minimal layout, with all exterior constants fixed before the words.

Separate promise algorithms can disagree outside the promise. Minimal promised inputs are not necessarily prime implicants of a completion. The recovery is by a conjunctive truth-table reduction. The equivalence does not settle either direction. Q concerns a different total family.

## 形式化范围 · Formal scope

乘积分布、近似、列表生成和一致性等价均无 Lean 证明。

No Lean proof of the product distribution, approximation argument, list generator or uniform class equivalence.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit S
~~~

- [interpolation](../source/scripts/audit_interpolation.py) · [结果 · Reference](../source/audit/interpolation_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Cavalar et al., §3](https://arxiv.org/pdf/2507.16105v2#page=5) supplies the odd-cut and approximation context. The uniform list proof here uses a finite small-term sunflower argument.
