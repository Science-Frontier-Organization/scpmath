# P　低空间语言中的负测试反例

**Low-space counterexamples for negative tests**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

局部形式化 · Selected formal components。分项证据 · Evidence across components　A / C / F / G / H

## 研究问题 · Question

有些删边问题用普通小机器就能判断，也能用不带否定的浅电路判断。但用这种路径程序求解时，却常常要逐一确认大量边仍然存在。多问很多个零位可以和小记忆同时出现。

## 待核命题 · Claim for review

有一个 $M$ 位全定义一致单调语言属于 L 和单调 NC²，并有共同的极小正例分布。对规模至多 $2^{c\log^2 M}$ 的可靠带符号程序，存在一条代价至多 $c'M$ 个不同零位的成功路径的概率至多 $2^{-c''M}$。

There is a total uniform monotone language in L and mNC² on $M$ bits with a common minimal-positive distribution. For sound signed programs of size at most $2^{c\log^2 M}$ the probability of some walk costing at most $c'M$ distinct zero positions is at most $2^{-c''M}$. It gives a separate $N^3$-scale consequence on a restricted relational layout.

## 证明与材料 · Proofs and supporting text

- [Linear negative cost for a monotone language in deterministic logspace](../papers/P_COUNTER.md)

### 补充材料 · Companion notes

- [线性负查询下界与显式正分布](../source/LINEAR.md)
- [第 6.3 节的部分解答：在 L 和 mNC² 内仍需近一次幂数量的负查询](../source/DUAL_CUT.md)

相关单元 · Related units　[L · 稀疏投影、清零与共同困难分布](L.md)

## 反驳入口与适用边界 · Where to challenge the proof

普通多项式规模程序确实存在。配套的受限关系分布未必极小。仅给极小完全图扩块仍可能有多项式规模单调公式。

Verify the disconnection orientation of the deletion variables, that each cut is minimal by the two terminal stars, and that shattering plus deletion of the complement realizes the full smaller problem. Contract branch sets without negating variables. Union bound the probabilities of individual zeroings before any program merger.

Here ordinary polynomial programs exist. The companion relational distribution in this paper need not be minimal. Enlarging the blocks on a very small complete graph instead can leave a polynomial monotone formula.

## 形式化范围 · Formal scope

Shatter 核验抽象带权计数和重建。扩展图、子式、对数空间算法及尾概率另审。

Shatter.weighted, one_sided and recover verify the abstract counting and reconstruction interface. The expander, minor, logspace algorithm, program lower bound and tail parameters are not formalized here.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[Shatter](../source/lean/Shatter.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit P
~~~

- [linear](../source/scripts/audit_linear.py) · [结果 · Reference](../source/audit/linear_results.json)
- [sampler](../source/scripts/audit_sampler.py) · [结果 · Reference](../source/audit/sampler_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Grigni and Sipser, Corollary 3.4](https://www.cs.emory.edu/~mic/papers/4.pdf#page=12) supplies the directed monotone dual lower bound. [Reingold, Theorem 4.1](https://omereingold.wordpress.com/wp-content/uploads/2014/10/sl.pdf#page=12) supplies the ordinary L upper bound. The common sparse cut distribution is the transfer under review.
