# 研究目录 · Research index

[全库目录 · Catalogue](../CATALOG.md) · [第六阶段 · Phase 6](README.md) · [证据标记 · Grades](EVIDENCE.md) · [证明依赖 · Dependencies](PROOF_DEPENDENCIES.md) · [复算 · Reproduction](REVIEW.md)

编号标识一组审查材料。点击中文或英文题名查看双语命题、条件、反驳要点和证明入口。每行的字母是本组各部分所涉的证据等级，不能整行套用最高等级。如有差异，以中文为准。

Each ID names a review unit. Both titles lead to a bilingual statement, scope, challenges and proof links. Grades describe individual components. No single grade applies to the whole row. The Chinese text takes precedence.

[优先复核的六个问题 / Six priority questions](#priority) · [地址与见证 / Addresses and witnesses](#addresses) · [负查询、单调性与闭包 / Negative queries, monotonicity and closure](#queries) · [并行求值、拼接与读取结构 / Parallel evaluation, splicing and read structure](#structure) · [环、秩与自动机 / Cycles, rank and automata](#cycles) · [与历史摘要的联系 / History summaries](#history)

<a id="priority"></a>

## 优先复核的六个问题 · Six priority questions

| ID | 中文 | English | 分项 · Grades |
|---|---|---|---|
| A | [语义增量生成程序的状态规模](units/A.md) | [Semantic incremental generation](units/A.md) | B C F H |
| B | [只查真实地址的布尔 DAG 求值](units/B.md) | [Thrifty evaluation of Boolean DAGs](units/B.md) | B C F G H |
| C | [布尔语义只读一次的覆盖下界](units/C.md) | [Boolean semantic read-once programs](units/C.md) | C F H |
| D | [随机历史加法的对数极限](units/D.md) | [Logarithmic limits for random addition chains](units/D.md) | C F G |
| E | [均匀压缩树的解压规模](units/E.md) | [Uniform compacted trees and decompression](units/E.md) | C F G |
| F | [匹配与奇割的单调压缩](units/F.md) | [Matching versus odd cuts after monotone preprocessing](units/F.md) | A C F G |


<a id="addresses"></a>

## 地址与见证 · Addresses and witnesses

| ID | 中文 | English | 分项 · Grades |
|---|---|---|---|
| G | [地址可用性、相容路径与事后核验](units/G.md) | [Address availability, consistency and late verification](units/G.md) | C F G H |
| H | [最终生成域与错误地址](units/H.md) | [Final-domain restrictions and incorrect addresses](units/H.md) | C F H |
| I | [真实地址处成功计算的权重](units/I.md) | [Mass of successful computations at true addresses](units/I.md) | C F G |
| J | [布尔 DAG 上的一条全程真实地址见证](units/J.md) | [One honest witness in Boolean DAG evaluation](units/J.md) | C F H |
| K | [指定对角地址上的局部约束](units/K.md) | [A designated set of diagonal addresses](units/K.md) | C F G |


<a id="queries"></a>

## 负查询、单调性与闭包 · Negative queries, monotonicity and closure

| ID | 中文 | English | 分项 · Grades |
|---|---|---|---|
| L | [稀疏投影、清零与共同困难分布](units/L.md) | [Projections, zeroing and common hard measures](units/L.md) | A B C F G H |
| M | [生成关系上的线性负查询代价](units/M.md) | [Linear negative-query cost on generated relations](units/M.md) | A C F H |
| N | [普通图与二分图上的 Odd](units/N.md) | [Odd on ordinary and bipartite graphs](units/N.md) | A C F H |
| O | [典型极小证书、歧义与平均成本](units/O.md) | [Typical minimal witnesses, ambiguity and mean cost](units/O.md) | B C F G |
| P | [低空间语言中的负测试反例](units/P.md) | [Low-space counterexamples for negative tests](units/P.md) | A C F G H |
| Q | [同时属于 L 和单调 P 的一个全函数](units/Q.md) | [One monotone total function in L and monotone P](units/Q.md) | A C F H |
| R | [危险冲突、生成闭包与负测试守卫](units/R.md) | [Conflicts, closures and guarding negative literals](units/R.md) | C F G H |
| S | [单调承诺问题与不相容的全域扩展](units/S.md) | [Monotone promise interpolation and incompatible extensions](units/S.md) | C E F |


<a id="structure"></a>

## 并行求值、拼接与读取结构 · Parallel evaluation, splicing and read structure

| ID | 中文 | English | 分项 · Grades |
|---|---|---|---|
| T | [曲面上的并行单调求值](units/T.md) | [Parallel evaluation on surfaces](units/T.md) | A B C F G |
| U | [强制探测与同时切割的局限](units/U.md) | [Forcing tests and limitations of simultaneous cuts](units/U.md) | B C F G |
| V | [线性时间见证的内部支持数](units/V.md) | [Internal support counts for linear-time witnesses](units/V.md) | A C F G |
| W | [读取次数分布与一阶矩](units/W.md) | [Reading profiles and first moments](units/W.md) | C F |
| X | [单比特 XOR 提升与路径、割的联合代价](units/X.md) | [One-bit XOR lifting and simultaneous path and cut costs](units/X.md) | A B C F G |
| Y | [部分矩阵与参考表的障碍](units/Y.md) | [Partial matrices and reference tables](units/Y.md) | C F G |
| Z | [短计算的代数覆盖](units/Z.md) | [Algebraic covers of short computations](units/Z.md) | A B C F G |
| MO | [单调函数的重复读取障碍](units/MO.md) | [A monotone read-once obstruction](units/MO.md) | C F G |
| CR | [读取次序、出现图与树宽](units/CR.md) | [Read order, occurrence graphs and treewidth](units/CR.md) | C F G |
| RU | [区间前件计费法的极限](units/RU.md) | [The limits of interval predecessor charges](units/RU.md) | C F G |
| AD | [自适应重数与编码障碍](units/AD.md) | [Adaptive multiplicities and coding barriers](units/AD.md) | B C F G |


<a id="cycles"></a>

## 环、秩与自动机 · Cycles, rank and automata

| ID | 中文 | English | 分项 · Grades |
|---|---|---|---|
| CY | [反馈与最大通信秩](units/CY.md) | [Maximum communication rank with feedback](units/CY.md) | A B C F |
| FL | [真实输入上的有效环与有界环流](units/FL.md) | [Productive cycles and bounded circulations](units/FL.md) | C F |
| DG | [对偶连通多项式的系数](units/DG.md) | [Dual connectivity coefficients](units/DG.md) | C F G H |
| FR | [双向非确定性自动机的有效循环](units/FR.md) | [Productive loops of two-way nondeterministic automata](units/FR.md) | A C F H |
| UF | [特殊空间界下的一致机器](units/UF.md) | [Uniform small-space consequences with special bounds](units/UF.md) | A B C F |
| PJ | [有向文字程序的仿射可行性](units/PJ.md) | [Affine feasibility for directed literal programs](units/PJ.md) | B C G |
| TW | [双向无歧义自动机的 Hankel 秩](units/TW.md) | [Hankel rank of two-way unambiguous automata](units/TW.md) | A C F H |


<a id="history"></a>

## 与历史摘要的联系 · History summaries

| ID | 中文 | English | 分项 · Grades |
|---|---|---|---|
| HI | [树历史与预言机深度的计费](units/HI.md) | [Accounting for tree history and oracle depth](units/HI.md) | A B C E |
