# A　语义增量生成程序的状态规模

**Semantic incremental generation**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

特定整数下界 H，其他结论另审 · H for the stated integer lower bound。分项证据 · Evidence across components　B / C / F / H

## 研究问题 · Question

只有第一种物品可以直接取用。每次查合成表前，沿途的记录都得能说明两种原料已可制造。哪怕程序会猜、会重来，这条规矩也迫使它区分极多中间情形。证明连最后失败的试走也要检查，放开这一点就不能沿用这份证明。

## 待核命题 · Claim for review

对充分大的单值全表宇宙 $N$，正确的非确定性语义增量 GEN 程序的最小状态数为 $2^{\Theta(N\log\log N/\log N)}$。每条相容到达前缀都必须允许其终点的每项待查操作。上界另用已发表的黑卵石结果。

For every sufficiently large table universe of size $N$, the minimum number of states of a correct nondeterministic semantic-incremental GEN program is $2^{\Theta(N\log\log N/\log N)}$. The lower bound is for every compatible arrival prefix and every outgoing test. The cited black-marking upper bound is a separate input.

## 证明与材料 · Proofs and supporting text

- [State lower bounds for nondeterministic generation and thrifty DAG evaluation](../source/INCREMENTAL_PAPER.md)
- [A local pebbling lemma using private binary trees](../source/PORT_PEBBLING.md)
- [A single-chain implementation for generation on all large universes](../papers/A_ASSEMBLY.md)

### 补充材料 · Companion notes

- [独立档案 A　非确定性语义增量 GEN](../source/A_GEN.md)
- [非确定性语义增量 GEN 的标记下界](../source/SEMANTIC.md)
- [语义增量 GEN 的最优非确定性规模与域外试探](../source/OPTIMAL.md)
- [Gilbert–Tarjan 图上允许各块免费放若干卵石](../source/LOCAL_PEBBLING.md)
- [A2　一个全长单值表构造与状态下界](../source/ASSEMBLY.md)
- [从语义增量到任意程序的切口探测下界](../source/LEAK.md)

## 反驳入口与适用边界 · Where to challenge the proof

尝试让一次最终失败的试走先产生一个未知名字。核对每行是否只有一个生产者、峰值位置是否早于终止开关、计数前是否已固定保留项数。只约束成功路径会失去这一步。

Start with the statement of PrefixSI, then try to make a trial suffix produce an unknown name before any unknown argument is used. Verify why suffix need forbids this and why a failing trial still constrains outgoing arguments. Check that every row has one producer, the price peak is before the terminal switch, and the mask fixes the number retained before the factorial estimate.

A successful-path-only restriction loses the trial argument. Syntactic incrementality is stronger. The signed relational transfer requires constraints on both kinds of tests. No unrestricted program lower bound follows.

## 形式化范围 · Formal scope

AssemblyRate.gen_lower 覆盖充分大规模上的整数下界。外部上界、与原问题的模型对应和关系版本另审。

AssemblyRate.gen_lower fully checks the all-large-$N$ integer inequality in the defined total-table model. Optimum.optimal is the conditional finite theorem. Semantic.states_exponential and gkm_bound are earlier endpoints. The external marking theorem, asymptotic upper bound, relational transfer and correspondence to published models remain paper obligations.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[AssemblyRate](../source/lean/AssemblyRate.lean) · [Nonvacuity](../source/lean/Nonvacuity.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit A
~~~

- [assembly](../source/scripts/audit_assembly.py) · [结果 · Reference](../source/audit/assembly_results.json)
- [semantic](../source/scripts/audit_semantic.py) · [结果 · Reference](../source/audit/semantic_results.json)
- [private](../source/scripts/audit_private.py) · [结果 · Reference](../source/audit/private_results.json)
- [exchange](../history/1256/scripts/audit_intervals.py) · [结果 · Reference](../history/1256/audit/intervals_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Wehr §5](https://arxiv.org/pdf/1101.2705#page=9) poses two questions. [Gál, Koucký and McKenzie, Definition 3.6](https://www.iro.umontreal.ca/~mckenzie/GMK2008.pdf#page=9) fixes the availability quantifier. The address is tested before checking its answer. The earlier syntactic and deterministic bounds have different hypotheses.
