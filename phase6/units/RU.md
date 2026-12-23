# RU　区间前件计费法的极限

**The limits of interval predecessor charges**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　C / F / G

## 研究问题 · Question

只记录一段读取中缺了多少前置名称，这种计数本身有上限。可以安排一串名称，使任意一段缺得都不太多。这串名单没有算出实际答案，所以不能当成小程序。

## 待核命题 · Claim for review

入度至多 $d$ 的任意 $m$ 点 DAG 有首次出现顺序符合拓扑序的覆盖词，长度至多 $b(2^{\lceil m/b\rceil}-1)$，各区间边界至多 $(d+1)b$。结合分层图下界，定入度下对数长度与最大边界二者较大值的最坏最优阶为 $\Theta(\sqrt m)$。

Every $m$-vertex DAG of indegree at most $d$ admits a topologically first-occurring covering word of length at most $b(2^{\lceil m/b\rceil}-1)$ with every interval boundary at most $(d+1)b$. With the stack lower bound the worst optimum of the maximum of log length and boundary is $\Theta(\sqrt m)$ at bounded indegree.

## 证明与材料 · Proofs and supporting text

- [A universal limitation of interval boundaries in DAG query words](../source/RULER.md)

### 补充材料 · Companion notes

- [Fixed stacks admit a matching deterministic upper bound](../source/LAYER_UPPER.md)
- [树求值、催化空间和误址计数的精确接口](../source/CATALYTIC.md)

相关单元 · Related units　[B · 只查真实地址的布尔 DAG 求值](B.md)

## 反驳入口与适用边界 · Where to challenge the proof

出现于区间任何位置就算在内。覆盖词没有提供正确节点值或求值算法。结论仅约束按独立端点对计费的证明。

Check intervals that touch only a suffix or prefix of a block. Between the two largest distinct block indices all smaller required blocks must occur completely. Check the lower-bound graph and its size, including padding. Unions charge one boundary per interval.

Presence anywhere in a selected interval counts. The word supplies neither correct values nor an evaluator. The result only constrains arguments that charge independent pairs of endpoints. Near the product bound there is still a logarithmic gap to maximum pebble price.

## 形式化范围 · Formal scope

标尺序列的证明未形式化。B 中分层图输入另有范围。有限枚举只核对短词和并集。

No Lean proof of the ruler argument. The stack lower input has its own scope in B. Enumerations check short truncated words and unions.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit RU
~~~

- [reuse](../source/scripts/audit_reuse.py) · [结果 · Reference](../source/audit/reuse_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

The matching lower witness is the stack construction B. The general pebbling background is [Nordström, §7](https://people.csail.mit.edu/jakobn/research/PebblingSurveyTMP.pdf). No priority is claimed for the binary ruler sequence.
