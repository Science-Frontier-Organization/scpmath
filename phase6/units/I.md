# I　真实地址处成功计算的权重

**Mass of successful computations at true addresses**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　C / F / G

## 研究问题 · Question

先对每个真输入分别算出成功路线里有多大比例很少读错行，再把这些比例平均。这个平均数可能极小，同时每个真输入仍有一条完全读对的路线。两件事可以同时发生。

## 待核命题 · Claim for review

固定 $0<\eta<1/2$。在 Ma1 奇偶承诺上，若 $\log_2(S+2),\log_2(T+2)\le m^{1/2-\eta}$，对均匀正例，长度至多 $T$ 的成功路径中、误址涉及至多 $\gamma m$ 个不同门的权重占比的期望至多 $2^{-\Omega(\sqrt{m/\log m})}$。分母为零时计零。

Fix $0<\eta<1/2$. On the parity promise of Ma1, for $\log_2(S+2),\log_2(T+2)\le m^{1/2-\eta}$, the mean over uniform positives of the within-input weight fraction of accepting walks of length at most $T$ with wrong addresses at at most $\gamma m$ distinct gates is $2^{-\Omega(\sqrt{m/\log m})}$ or smaller. A zero denominator contributes zero.

## 证明与材料 · Proofs and supporting text

- [How much of the accepting mass can use the true addresses?](../source/PATH_MASS.md)

### 补充材料 · Companion notes

- [线性多个错误前驱值对与二元图上的线性错误表项](../source/ROBUST_ADDRESSES.md)
- [一般低歧义程序求 DAG 值时必须使用多少错误地址](../source/ADDRESS_COST.md)

相关单元 · Related units　[B · 只查真实地址的布尔 DAG 求值](B.md) · [H · 最终生成域与错误地址](H.md)

## 反驳入口与适用边界 · Where to challenge the proof

先在每个输入内归一化，再取均值。权重是固定非负边权乘积与长度因子之积。按当前可选边数归一化需另行模拟。有环时只计简单路径会破坏替换。

Track prefix and suffix lengths and the total weight in Ma3–4. Test zero weights, two distinct walks of equal length and unequal completions per input. Check the denominator is recomputed for each input. Reconstruct the width-two parity counterexample.

Weights are fixed nonnegative edge products times a length factor. Probabilities normalized by currently feasible edges need a separate simulation. One good witness is possible on this promise. Counting only simple paths in a cyclic graph loses closure under replacement.

## 形式化范围 · Formal scope

加权替换未形式化。有限实验包含零权和外部上下文变化。

No Lean proof of the weighted replacement argument. The reuse test checks finite weighted records, including zero weights and changing outside contexts.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit I
~~~

- [stack](../source/scripts/audit_stack.py) · [结果 · Reference](../source/audit/stack_results.json)
- [reuse](../source/scripts/audit_reuse.py) · [结果 · Reference](../source/audit/reuse_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

The promise and weighting convention are defined in Ma1. The graph construction uses the same [expander reference](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf#page=69) and time graph as H. The one-bit promise of B is expressly excluded.
