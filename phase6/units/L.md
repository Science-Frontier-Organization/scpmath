# L　稀疏投影、清零与共同困难分布

**Projections, zeroing and common hard measures**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

局部形式化 · Selected formal components。分项证据 · Evidence across components　A / B / C / F / G / H

## 研究问题 · Question

先把每组中真正亮起的灯告诉程序，再看它选择哪条路线，最后才抽取全暗各组的隐藏位置。这个顺序让命中概率有据可算。很多小电路合起来都不能覆盖所有真例时，可以找到一批对每个小程序都难的输入。一般证明没有告诉人怎样快速抽取这批输入。

## 待核命题 · Claim for review

设非空有限正例族为 $\mathcal A$。每个所需正例以至少 $\rho>0$ 的概率保留时，至多 $\lceil(1+\ln\lvert\mathcal A\rvert)/\rho\rceil$ 份投影即可覆盖。在未激活的等宽块内，若不同负位至多 $D(q+1)/2$ 个，枚举清零至多 $q$ 块可使 $\rho\ge1/2$。若 $T$ 个可靠电路不能覆盖，则在非平凡范围有共同子集使单个电路的覆盖率至多 $(1+\ln\lvert\mathcal A\rvert)/T$。对多项式规模的正确程序，原始 RELGEN 深度论证给出负查询下界 $\Omega(N^3/\log^{43/4}N)$，并可将分母指数改为任意固定的 $10+\eta$（$\eta>0$）。

A sparse lift retaining each required positive with probability at least $\rho$ needs at most $\lceil(1+\ln|\mathcal A|)/\rho\rceil$ projection copies. At most $D(q+1)/2$ negative positions in inactive equal-width blocks give $\rho\ge1/2$ with zeroing through $q$. A non-cover by $T$ sound circuits gives a common hard subset of coverage at most $(1+\ln|\mathcal A|)/T$ in the nontrivial range. The original RELGEN depth calculation yields denominators $\log^{43/4}N$ and $\log^{10+\eta}N$.

## 证明与材料 · Proofs and supporting text

- [Sparse projections, one-sided coverage and the cost of zero tests](../papers/L_PROJECT.md)

### 补充材料 · Companion notes

- [投影、单侧覆盖和原始变量计费](../source/PROOFS.md)
- [原路线 A、B 的独立核验及回到 SCPmath](../source/APPLICATIONS.md)
- [共享前件嵌入与 RELGEN 的更强下界](../source/PACKING.md)
- [RELGEN 极小正例上的近线性负查询下界](../source/MINIMAL.md)

## 反驳入口与适用边界 · Where to challenge the proof

先固定真实输入和接受路径，再揭示零块的隐藏位置。检验严格不等号、不同块宽和清零后的可靠性。贪心证明本身不保证有效抽样。负变量宽度和清零已有文献先例。

Choose a real path before sampling hidden zero-block slots. Test the equality case of the strict bound, a nonmonotone base function and unequal widths. Confirm soundness on every zeroed negative and charge both the matrix squarings and the outer OR. Check the closed superset proof even for cyclic rules.

The finite subcover condition is exact for this OR construction. The simple costs are sufficient. The greedy subset need not be efficiently samplable. A specified orbit requires a separator lower bound on that orbit. For the full RELGEN target the correct small class might be empty.

## 形式化范围 · Formal scope

Projection、Cover、Reach 仅核验投影、计数、覆盖及闭包构件。外部复杂性下界和参数换算另审。

Projection checks abstract walk supports, repair and finite counting. Cover checks an integer greedy bound. Reach checks closure projections and a packing interface. These do not formalize the external complexity results, full circuit implementation or asymptotic parameter substitution.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[Projection](../source/lean/Projection.lean) · [Reach](../source/lean/Reach.lean) · [Cover](../source/lean/Cover.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit L
~~~

- [base](../source/scripts/audit.py) · [结果 · Reference](../source/audit/results.json)
- [linear](../source/scripts/audit_linear.py) · [结果 · Reference](../source/audit/linear_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Jukna–Lingas §7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol126-stacs2019/LIPIcs.STACS.2019.41/LIPIcs.STACS.2019.41.pdf#page=13) treats the minimal-input width and NBP simulation. [Filmus et al., Theorem 3.1 and Corollary 3.2](https://www.cs.toronto.edu/~yuvalf/MonotoneSwitchingNetworks.pdf#page=9) bound undirected networks. The direction of the depth simulation matters.
