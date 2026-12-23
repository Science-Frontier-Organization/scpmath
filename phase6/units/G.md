# G　地址可用性、相容路径与事后核验

**Address availability, consistency and late verification**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

局部形式化 · Selected formal components。分项证据 · Evidence across components　C / F / G / H

## 研究问题 · Question

同样要查一张表，有些程序能先看最后的核对清单，另一些必须先按记录证明存放清单的位置可用。哪怕每个开关都有可能改变答案，放行一个位置反复提前读取就可能让程序小得多。几个例子使用不同的受限表。

## 待核命题 · Claim for review

若干彼此不同的独立单元限制分别给出线性确定性语义程序对 $2^{\Omega(N/\log N)}$ 非确定性语法程序的分离、普通判定容易但语义程序需上述指数规模的分离，以及每个自由单元都重要却只需提前反复使用一个最终可达名字的线性确定性构造。

There are independent-cell restrictions with linear deterministic semantic size versus nondeterministic syntactic size $2^{\Omega(N/\log N)}$, and others with trivial ordinary decision cost versus the same exponential semantic lower bound. On a further table restriction every free cell matters and repeated early use of one eventually reachable name suffices for linear deterministic size.

## 证明与材料 · Proofs and supporting text

- [Availability of physical addresses in restricted generation problems](../papers/G_ACCESS.md)

### 补充材料 · Companion notes

- [同一生成子问题上的语法与语义增量指数分离](../source/SEPARATION.md)
- [生成一个地址的代价与读取答案的代价](../source/ADDRESS.md)
- [延后核对与一个无需先证实的名称](../source/LATE.md)

相关单元 · Related units　[A · 语义增量生成程序的状态规模](A.md)

## 反驳入口与适用边界 · Where to challenge the proof

核对三者的输入域。提前使用例外按名字计，同一名字可用多次。不能把不同限制上的最优值比较当成完整 GEN 的分离。

Check disjointness of the physical cell types and the case of a repeated or missing parent. For the syntactic bound use an inconsistent concatenation. For the semantic bound stop before an unknown query and verify that the preceding answers coincide. In the certificate layout force any selected cell onto the actual branch before flipping it.

The three restrictions need not coincide. An early-use exemption is for a name, possibly used many times. No separation for unrestricted full GEN follows by comparing the optima on these subproblems.

## 形式化范围 · Formal scope

复用了 A 的部分构件，三种输入布局及分离没有完整 Lean 证明。

The network and peak inputs are shared with A. No Lean statement certifies the three product layouts or their separations. The diagonal test includes the late-certificate small cases.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[AssemblyRate](../source/lean/AssemblyRate.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit G
~~~

- [semantic](../source/scripts/audit_semantic.py) · [结果 · Reference](../source/audit/semantic_results.json)
- [assembly](../source/scripts/audit_assembly.py) · [结果 · Reference](../source/audit/assembly_results.json)
- [diagonal](../source/scripts/audit_diagonal.py) · [结果 · Reference](../source/audit/diagonal_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Gál, Koucký and McKenzie, §3.3](https://www.iro.umontreal.ca/~mckenzie/GMK2008.pdf#page=9) distinguish compatible and arbitrary arrivals. The subproblem comparison is local. See A for the network lemmas.
