# R　危险冲突、生成闭包与负测试守卫

**Conflicts, closures and guarding negative literals**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

局部形式化 · Selected formal components。分项证据 · Evidence across components　C / F / G / H

## 研究问题 · Question

一条路线若同时要求某个条件成立和不成立，就没有真实输入能走通。要安全地免查一些否定条件，必须给每条本会误收的路线至少留一个冲突。即使几乎所有条件都得保留，小程序仍然可能存在。

## 待核命题 · Claim for review

对正确程序，放行 $T$ 以外的全部负测试保持正确，当且仅当 $T$ 击中所有危险路径的正负冲突集。若 $L=\lceil\log_2(S+N+2)\rceil$、$L^4=o(N)$，则 RELGEN 的横截数 $\tau\ge N^3-O(N^2 L^4)$。指定闭包轨迹和典型极大负例上的局部界各有额外条件。

Waiving negative literals outside $T$ preserves correctness exactly when $T$ hits all dangerous conflicts. If $L=\lceil\log_2(S+N+2)\rceil$ and $L^4=o(N)$, then $\tau\ge N^3-O(N^2 L^4)$ on RELGEN. Prescribed closure traces and simultaneous local bounds on a typical maximal negative are proved separately.

## 证明与材料 · Proofs and supporting text

- [Guarding dangerous walks in signed branching programs](../papers/R_CONFLICT.md)

### 补充材料 · Companion notes

- [危险图路、击中集与规范化](../source/CONFLICT.md)
- [同一极大否例上的局部横截、匹配和实际闭包多样性](../source/LOCAL.md)
- [实际生成闭包的指定交集和冲突匹配](../source/CLOSURES.md)
- [允许状态复制、沿路选择守卫与相容矩形](../source/BOUNDARY.md)
- [只禁止有限次危险拼接的矩形判据会失效](../source/SPLICE.md)

相关单元 · Related units　[L · 稀疏投影、清零与共同困难分布](L.md) · [M · 生成关系上的线性负查询代价](M.md) · [N · 普通图与二分图上的 Odd](N.md) · [P · 低空间语言中的负测试反例](P.md)

## 反驳入口与适用边界 · Where to challenge the proof

构造有环路径并删环，检查是否丢失原标记。小程序也可能有不可删除的单点冲突。高横截数或相容覆盖数不能直接下推一般状态数。

Check whether a cut is the actual closure or only contains it. Verify that marked walks collect all supplies on one walk, dualization occurs after squaring or making a circuit, and small transversals are chosen before representatives. Attack the splicing argument by allowing new fragments at intermediate states.

On cyclic graphs, loop erasure can lose marks. Singleton conflicts can be indispensable on small programs. Boundedly many splices do not simulate arbitrary recombination. A high compatibility cover or hitting number alone gives no general state lower bound. Whole-cell GEN guards are a separate version.

## 形式化范围 · Formal scope

Conflict 核查全局与出现位置判据、私有守卫及 Horn 极小性。Cover 核验有限覆盖。渐近提取和局部尾界另审。

Conflict covers the occurrence and global criteria, a private-guard argument and Horn minimality comparisons. Cover gives a finite covering lemma. The asymptotic extraction, local tails and formula conversion remain on paper.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[Conflict](../source/lean/Conflict.lean) · [Cover](../source/lean/Cover.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit R
~~~

- [conflict](../source/scripts/audit_conflict.py) · [结果 · Reference](../source/audit/conflict_results.json)
- [semantic](../source/scripts/audit_semantic.py) · [结果 · Reference](../source/audit/semantic_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Gál, Koucký and McKenzie, §3.1, Theorem 4.4 and Remark 4.5](https://www.iro.umontreal.ca/~mckenzie/GMK2008.pdf#page=12) discuss the stronger tight model and inconsistent paths. [Jukna, Theorem 1](https://web.vu.lt/mif/s.jukna/ftp/local-circuits.pdf#page=4) gives earlier local-state ideas. The hitting-set direction was proposed by the project initiator.
