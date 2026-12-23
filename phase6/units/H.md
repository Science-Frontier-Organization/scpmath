# H　最终生成域与错误地址

**Final-domain restrictions and incorrect addresses**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

局部形式化 · Selected formal components。分项证据 · Evidence across components　C / F / H

## 研究问题 · Question

有的名称在完整输入里永远造不出来。若每条成功路线都不能问到这些名称，所需状态数就很大。如果只要求一条路线省查询，证明还需限制一个输入能有多少条成功路线。这是两种不同的约束。

## 待核命题 · Claim for review

若每条成功路径都只用最终生成域中的名字，GEN 与文中指定的 RELGEN 变体需要 $2^{\Omega(\sqrt{N\log N})}$ 个状态。在文稿的歧义限制和 $S\le N^a$、$\log K\le cN/\log N$ 下，用至多 $\epsilon N$ 个域外名字的见证至多覆盖共同正例分布的 $2^{-\Omega(N/\log N)}$。另一图族给出低歧义下的线性误址代价。

With all successful walks confined to the final generated domain, GEN and the specified RELGEN variants need $2^{\Omega(\sqrt{N\log N})}$ states. With $S\le N^a$ and $\log K\le cN/\log N$, walks using at most $\epsilon N$ outside names cover at most $2^{-\Omega(N/\log N)}$ of a common positive distribution. On other DAGs, low ambiguity forces linear wrong-address cost with an exponentially small exceptional fraction.

## 证明与材料 · Proofs and supporting text

- [Excursions outside a generated set and wrong addresses in DAG evaluation](../papers/H_DOMAIN.md)

### 补充材料 · Companion notes

- [层叠图上的覆盖序列与单条成功计算](../source/STACK.md)
- [任意读序的区间边界与完整成功路下界](../source/INTERVALS.md)
- [一般低歧义程序求 DAG 值时必须使用多少错误地址](../source/ADDRESS_COST.md)
- [线性多个错误前驱值对与二元图上的线性错误表项](../source/ROBUST_ADDRESSES.md)
- [从语义增量到任意程序的切口探测下界](../source/LEAK.md)
- [用熵估计和小规模搜索构造稀疏时间图](../source/TIME.md)
- [线性负查询下界与显式正分布](../source/LINEAR.md)

相关单元 · Related units　[A · 语义增量生成程序的状态规模](A.md) · [B · 只查真实地址的布尔 DAG 求值](B.md) · [M · 生成关系上的线性负查询代价](M.md)

## 反驳入口与适用边界 · Where to challenge the proof

歧义上限必须覆盖混合输入。分别检查一次成功路径的代价、多个试探后缀的并集及每个正例仅存在一条合规路径的假设。

Mark only after fixing all witnesses. In sparse relations include a negative query of another output at a production address in the word. Construct one common hybrid and check distinct edge sequences. For the wrong-address bound include the entire walk in avoidance and allow several nonzero entries per hybrid gate.

A union over multiple attempted suffixes is a third statistic. The $K$ cap must include hybrid inputs. An existential good witness alone does not justify the universal splice. Wrong probes are compatible with a correct unrestricted computation.

## 形式化范围 · Formal scope

Stack.stack_boundary 核验带显式连接的局部区间命题。配色、混合输入、歧义估计和渐近结论仍为纸证。

Stack.stack_boundary checks the localized interval statement with explicit links. Other components of A and B can be reused. The coloring, mixed inputs, ambiguity estimates, robust graph application and full rates here are paper proofs.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[Stack](../source/lean/Stack.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit H
~~~

- [stack](../source/scripts/audit_stack.py) · [结果 · Reference](../source/audit/stack_results.json)
- [exchange](../history/1256/scripts/audit_intervals.py) · [结果 · Reference](../history/1256/audit/intervals_results.json)
- [reuse](../source/scripts/audit_reuse.py) · [结果 · Reference](../source/audit/reuse_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[The pebbling survey, §10.1](https://people.csail.mit.edu/jakobn/research/PebblingSurveyTMP.pdf#page=77) gives the stacked superconcentrator precedent. The arbitrary-word segment and simultaneous hybrid arguments are local. Time graph V1 is used only for the robust linear charge.
