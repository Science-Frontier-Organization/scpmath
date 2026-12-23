# N　普通图与二分图上的 Odd

**Odd on ordinary and bipartite graphs**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

局部形式化 · Selected formal components。分项证据 · Evidence across components　A / C / F / H

## 研究问题 · Question

把人分成若干互相连通的小组，只有每组人数都是偶数才通过。即便输入恰好是人人配成一对，小程序在几乎所有这样的配对上也要确认大量关系不存在。这道题有小程序可用，所以这个代价确实会发生。

## 待核命题 · Claim for review

Odd 要求每个无向连通分量的顶点数均为偶数。在 $K_{2n}$ 或 $K_{n,n}$ 的均匀完美匹配上，若带符号程序对 Odd 的负例可靠且 $\log(S+2)\le c_0 n^{1/6}/(\log n)^{5/6}$，有任何成功路径查询至多 $c_1 n^2$ 个不同零位的概率至多 $2^{-c_2 n}$。

For a uniform perfect matching on $K_{2n}$ or $K_{n,n}$ the probability of any accepting walk costing at most $c_1 n^2$ distinct negatives is at most $2^{-c_2n}$ for an Odd-sound signed program with $\log(S+2)\le c_0 n^{1/6}/(\log n)^{5/6}$. The linear order and the exponential order of the tail at a fixed small cost fraction are tight.

## 证明与材料 · Proofs and supporting text

- [Negative tests on a uniform perfect matching](../papers/N_ODD.md)
- [Increasing the program-size range for Odd](../source/ODD_EXPANDER.md)

### 补充材料 · Companion notes

- [Odd 的严格下界、负边分布与均匀完美匹配](../source/ODD.md)
- [Odd 的线性负查询下界](../source/ODD_LINEAR.md)
- [继续攻击 Odd 的平方根指数](../source/FRONTIER.md)

相关单元 · Related units　[L · 稀疏投影、清零与共同困难分布](L.md)

## 反驳入口与适用边界 · Where to challenge the proof

核对普通图与二分图的簇构造、奇偶、支持集及条件概率。抽样只需完美匹配。该问题存在多项式规模确定性程序。

Try to break the subcubic minor after removing overloaded vertices. Independence is used only before removal. Verify availability of one physical port, parity of a disabled path, isolation of all chosen ports, and transitivity on the absent edges after conditioning only on the actual matching. A choice of witness using the hidden permutation would invalidate the Markov step.

The auxiliary graph is an existence proof. The sampler needs only the matching. The theorem is asymptotic with large absolute constants, even total order, and one-sided rejection on Odd negatives. There are correct polynomial-size deterministic programs.

## 形式化范围 · Formal scope

Odd、Shatter、Cover 核验收缩与提升、奇偶及计数构件。随机宿主、单调分离和尾界未全部形式化。

Odd verifies connectivity under contraction and lifting, odd cluster sums, even padding and a local survival implication. Shatter covers the weighted count. Cover implements a finite covering argument. They omit the random host, port construction, circuit separation and conditional probabilities.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[Odd](../source/lean/Odd.lean) · [Cover](../source/lean/Cover.lean) · [Shatter](../source/lean/Shatter.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit N
~~~

- [base](../source/scripts/audit.py) · [结果 · Reference](../source/audit/results.json)
- [linear](../source/scripts/audit_linear.py) · [结果 · Reference](../source/audit/linear_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Cavalar et al., v2, §3.3](https://arxiv.org/pdf/2507.16105v2#page=8) supplies the separator bound. [Krivelevich, Theorem 8.1](https://www.claymath.org/wp-content/uploads/2022/03/Krivelevich-Clay-Lecture.pdf#page=18) supplies the embedding method. [Reingold](https://omereingold.wordpress.com/wp-content/uploads/2014/10/sl.pdf) supplies connectivity in L.
