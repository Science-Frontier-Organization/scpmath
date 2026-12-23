# Q　同时属于 L 和单调 P 的一个全函数

**One monotone total function in L and monotone P**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

局部形式化 · Selected formal components。分项证据 · Evidence across components　A / C / F / H

## 研究问题 · Question

把一批有先后顺序的三进制计算规则放在一起，问是否互相矛盾。只用“且、或”也能逐站算完，但候选下界说明很难把串行步骤压缩到很少。输入按规定加长后，允许普通运算的机器只需对数工作空间。两种结论针对不同资源。

## 待核命题 · Claim for review

三角仿射相容性族有 $m=2^\ell$ 个站点和 $b=3^{10}m+24$ 个开关，存在一致多项式规模单调电路及普通一致 NC² 电路，二输入单调深度为 $\Omega(m/\ell^{12})$。取 $\ell=\lfloor\sqrt{\lfloor\log N\rfloor}\rfloor$ 并按文中方式补长和扩块，所得全函数属于 L 和 mP。若 $\log(S+2)\le c\sqrt{m/\ell^{12}}$，在可抽样的共同极小正例分布上，存在至多查询 $c'N/(\ell^{12}\log(\ell+2))$ 个零位的成功路径的概率至多 $2^{-\Omega(m/\ell^{12})}$。

The triangular affine consistency family with $m=2^\ell$ stations and $b=3^{10}m+24$ switches has small uniform monotone circuits and ordinary uniform NC² circuits. Binary monotone depth is $\Omega(m/\ell^{12})$. At $\ell=\lfloor\sqrt{\lfloor\log N\rfloor}\rfloor$ and with the specified OR blocks the total family is in L and mP. For $\log(S+2)\le c\sqrt{m/\ell^{12}}$ the chance of some walk costing at most $c'N/(\ell^{12}\log(\ell+2))$ zero slots is at most $2^{-\Omega(m/\ell^{12})}$ on a common samplable minimal-positive measure.

## 证明与材料 · Proofs and supporting text

- [A triangular affine consistency problem with small monotone circuits and large monotone depth](../papers/Q_AFFINE.md)

### 补充材料 · Companion notes

- [多项式规模单调电路与确定对数空间交集内的单调深度](../source/AFFINE.md)
- [只需一条真地址见证的非确定性布尔 DAG 求值下界](../source/ONESIDE.md)
- [离散子序列直接传递的区间引理](../source/ANCHORS.md)

相关单元 · Related units　[J · 布尔 DAG 上的一条全程真实地址见证](J.md) · [L · 稀疏投影、清零与共同困难分布](L.md) · [X · 单比特 XOR 提升与路径、割的联合代价](X.md)

## 反驳入口与适用边界 · Where to challenge the proof

检查矩阵是否严格三角、补长后空间是否按总长度计算。共同分布是混合分布。已知的小空间算法排除了用它证明一般状态分离。

Test a double rail with another digit missing. For the monotone circuit check repeated parents and simultaneous satisfaction of all active rows. Follow the three-point restriction inside eight symbols, then the preconditioned column sampling and the conditional moments of bad node weight. Verify the fallback is a minimal positive.

The L algorithm uses the padded size and the rows are strictly triangular. The sampling law is a mixture. It need not be uniform over all minimal positives. Different-characteristic span program separations already have precedents. The ordinary L algorithm rules out a general state separation here.

## 形式化范围 · Formal scope

Displace 仅核验标记时刻推论。抽图、循环群秩、电路与机器翻译和分布仍须纸笔复核。

The marked-time deduction in Displace is a component only. Neither the graph sampling, cyclic-group rank proof, circuit and machine translations nor the measure have an end-to-end formal proof.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[Displace](../source/lean/Displace.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit Q
~~~

- [affine](../source/scripts/audit_affine.py) · [结果 · Reference](../source/audit/affine_results.json)
- [xor](../source/scripts/audit_xor.py) · [结果 · Reference](../source/audit/xor_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Pitassi and Robere, STOC 2018, §7](https://www.cs.toronto.edu/~toni/Papers/pr-stoc18.pdf#page=12) include distinct-characteristic span separations. [Cavalar and Oliveira, Theorem 5.6](https://arxiv.org/pdf/2305.06821#page=24) concerns a different input scope. The specific conjunction of upper bounds and depth is the local claim.
