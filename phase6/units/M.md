# M　生成关系上的线性负查询代价

**Linear negative-query cost on generated relations**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

局部形式化 · Selected formal components。分项证据 · Evidence across components　A / C / F / H

## 研究问题 · Question

固定一套每条都必需的生成规则，只打乱中间物品的名字。若小程序不会误收失败输入，它几乎不可能在这组样本上只查少量不存在的规则就成功。还不知道能否用这样的小程序正确处理所有输入。单值表另按读到默认答案的格子计算。

## 待核命题 · Claim for review

固定 $0<\eta<1/4$。在 $N$ 个名字上有一个可有效构造的、闭包为全域的极小正关系重标号轨道。对每个满足 $\log(S+2)\le N^{1/4-\eta}$ 的可靠带符号程序，存在一条使用至多 $cN^3$ 个不同零位的接受路径的概率至多 $2^{-\Omega(N)}$。

For each fixed $0<\eta<1/4$ there is one efficiently constructible orbit of full-closure minimal relations on $N$ names. Every signed sound program of $\log(S+2)\le N^{1/4-\eta}$ has probability at most $2^{-\Omega(N)}$ of an accepting walk using at most $cN^3$ distinct zeros there. There are separate circuit, escape-box and single-valued variants.

## 证明与材料 · Proofs and supporting text

- [A distribution on one orbit of minimal generating relations](../papers/M_RELGEN.md)
- [Variants of the generating-relation bound](../papers/M_VARIANTS.md)

### 补充材料 · Companion notes

- [极小正例上的全线性下界和指数尾率](../source/SHARP.md)
- [生成全部顶点的单一极小正例轨道](../source/SATURATED.md)
- [单一置换轨道上的极小正例负查询下界](../source/ORBIT.md)
- [用熵估计和小规模搜索构造稀疏时间图](../source/TIME.md)
- [随机保留顶点后可布置提升卵石搜索的有向图](../source/ROUTING.md)
- [共享前件嵌入与 RELGEN 的更强下界](../source/PACKING.md)
- [RELGEN 极小正例上的近线性负查询下界](../source/MINIMAL.md)
- [正实例的逃逸规则与负查询](../source/ESCAPE.md)
- [单值运算表的平凡回答、紧计算与冲突](../source/GEN.md)
- [第二条 RELGEN 证明。非空弧一致子域的单侧深度下界](../source/ARC.md)

相关单元 · Related units　[L · 稀疏投影、清零与共同困难分布](L.md) · [N · 普通图与二分图上的 Odd](N.md) · [P · 低空间语言中的负测试反例](P.md)

## 反驳入口与适用边界 · Where to challenge the proof

轨道独立于程序。可靠只要求不误收负例。小规模完整求解器可能不存在。逃逸盒结论用另一分布，单值表的计费对象另有定义。

Try to violate the coupling flow inequalities after cleaning. Audit the path-intersection dependency count, the lifted clause under the last relay, and the first derivation of the old target. Recompute each density second moment with two independent option indices sharing the same draws. Never expose the unused value of a late pair at an active slot. Check two hidden endpoints and constant incidence on the third.

A full correct small program might not exist. Other minimal orbits need not be hard. The single-valued bound counts whole cells returning 1. Escape cost uses a different, potentially nonminimal orbit. Constants depend on fixed loss in the exponent. The actual generator only constructs a representative and permutes names.

## 形式化范围 · Formal scope

Reach、Cover、Shatter、Conflict.Horn 核验若干有限步骤。路由、条件分布、复杂性和常数范围仍是纸证。

Reach, Cover and Shatter address elementary embeddings, finite coverage and weighted shattering. Conflict.Horn gives productivity and two comparisons of minimal systems. No Lean proof of the routing, conditional distributions, graph generation complexity, separation or quantitative theorem.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

[Reach](../source/lean/Reach.lean) · [Cover](../source/lean/Cover.lean) · [Shatter](../source/lean/Shatter.lean) · [Conflict](../source/lean/Conflict.lean)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit M
~~~

- [orbit](../source/scripts/audit_orbit.py) · [结果 · Reference](../source/audit/orbit_results.json)
- [saturated](../source/scripts/audit_saturated.py) · [结果 · Reference](../source/audit/saturated_results.json)
- [sampler](../source/scripts/audit_sampler.py) · [结果 · Reference](../source/audit/sampler_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Göös–Pitassi, §4.2](https://www.cs.toronto.edu/~toni/Papers/block-sensitivity.pdf#page=19), [Blocki–Cinkoske, Theorem 16](https://drops.dagstuhl.de/storage/00lipics/lipics-vol185-itcs2021/LIPIcs.ITCS.2021.64/LIPIcs.ITCS.2021.64.pdf#page=8) and [Hoory–Linial–Wigderson, Theorem 8.2](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf#page=69) supply the search, port existence and spectral inputs.
