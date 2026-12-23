# J　布尔 DAG 上的一条全程真实地址见证

**One honest witness in Boolean DAG evaluation**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

局部形式化 · Selected formal components。分项证据 · Evidence across components　C / F / H

## 研究问题 · Question

这里把要求放松到每份真输入里只找一条全程读对行的成功路线。有些图上，小程序连这样的路线都极少找得到。一般程序仍可能靠读别的行做出正确判断。图的存在由随机选择证明，没有交付快速识别所有好图的方法。

## 待核命题 · Claim for review

存在不超过 $n$ 个门、扇入至多二的单输出布尔图。若可靠程序满足 $\log(S+2)\le c\sqrt n/\log^6 n$，则在均匀正例全表中，具有一条全程只查真实地址的成功路径者至多占 $2^{-\Omega(n/\log^{12}n)}$。

On some single-output Boolean DAGs of at most $n$ gates and fan-in at most two, a sound program with $\log(S+2)\le c\sqrt n/\log^6 n$ has an entirely actual-address accepting walk on at most $2^{-\Omega(n/\log^{12} n)}$ of uniform full positive tables. Only one such witness per covered input is needed. Separate completion-degree and replicated-gate cost bounds use the same result.

## 证明与材料 · Proofs and supporting text

- [One actual-address witness for Boolean DAG evaluation](../papers/J_HONEST.md)

### 补充材料 · Companion notes

- [只需一条真地址见证的非确定性布尔 DAG 求值下界](../source/ONESIDE.md)
- [离散子序列直接传递的区间引理](../source/ANCHORS.md)
- [地址限制的两种放宽与冲突横截数](../source/ONESIDE_COST.md)

相关单元 · Related units　[X · 单比特 XOR 提升与路径、割的联合代价](X.md)

## 反驳入口与适用边界 · Where to challenge the proof

核查表平移后哪一个地址实际违反参考方程。两个表中任意不同的单元不一定违反方程。图的存在用概率法，仅需一条合规见证。

Test the ternary character functional on every translated frequency, including output moves. Condition on the descendant matrices before sampling the ancestor matrix. Verify the marked subsequence used for both children is the same and check the local substitution on arbitrary ternary assignments. In the communication step use the reference table on only one side.

Graph existence is probabilistic. An arbitrary differing cell of two translated tables can violate no reference equation, as witnessed by AND at the off-run address. Neither this graph nor the promise in I gives an unrestricted state separation.

## 形式化范围 · Formal scope

Displace 中的位移与根收费结论处理给定代价和距离数据。矩阵、编译、秩和最终渐近界另审。

Displace.displacement and rootCharge prove the inference on marked times for certified distance and cost data. Matrix existence, character functional, compilation, path and cut degrees, rank and final asymptotics are paper obligations.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[Displace](../source/lean/Displace.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit J
~~~

- [oneside](../source/scripts/audit_oneside.py) · [结果 · Reference](../source/audit/oneside_results.json)
- [xor](../source/scripts/audit_xor.py) · [结果 · Reference](../source/audit/xor_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

The rank method is in X. Compare [de Rezende et al., reversible pebbling and lifting](https://eccc.weizmann.ac.il/report/2019/186/revision/4/download/). The earlier all-success-path question in [Wehr §5](https://arxiv.org/pdf/1101.2705#page=9) does not fix this weaker existential convention.
