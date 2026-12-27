# 树上单点查询的随机单向通信 · Research plan

*Randomized One-Way Communication for Regular Set Systems on Trees*

**研究计划，待证 · Proposed research, unverified**　cs.CC · cs.FL

[论文索引 · Papers](README.md) · [分批计划 · Plan](PLAN.md) · [成果去向 · Map](MAP.md) · [备选与归档 · Reserves](RESERVE.md) · [研究计划 · Research](TREE_QUERY_PLAN.md)

## 问题 · Question

双方知道一棵有限有序满二叉树的形状和公共标签。每个节点还有一个隐藏标签。发送者知道所有隐藏标签，只能发一条消息。接收者随后指定一个节点，询问固定树自动机在该点打标时的布尔输出。所有节点都可问。对每份输入和每个问题，错误概率分别至多 $\epsilon$。取树大小至多 $N$ 时的最坏消息位数。

Both parties know the ordered full binary tree and its public labels. Alice sees all hidden labels and sends one message. Bob then marks one node and requests the Boolean output of a fixed tree automaton. Every node is admissible. Bound the error by $\epsilon$ for each input and query, and measure worst-case bits over trees of at most $N$ nodes.

**起点**　[05n](../notes/05-automata/05n_trichotomy_r6_const.md) §4.2 的 Q5.1、[05o](../notes/05-automata/05o_multimark_fixed_d.md) 的规范代表和 [06c](../notes/06-07-interfaces/06c_onepoint.md) 的词上对照。[X](PLAN.md#p10) 负责精确判定和分支门槛。本计划只研究随机通信问题，不计入 24 个论文编号。<br>
**Starting point**　Q5.1, canonical representatives and the word case. Paper X covers exact tests and branching thresholds. This randomized question has no numbered paper yet.

## 拟检验的分类 · Conjectured classification

把同一棵公共树上每种不同的完整答案列成一行，每个节点占一列。所谓阶梯，是指重排行列后出现的方形子矩阵，其第 $i$ 行恰在前 $i$ 列为 1。考察所有允许树上的最大行数和阶梯大小。设误差为固定常数 $0<\epsilon<1/2$。**下表是待验证的目标。**

Each distinct answer vector on a public tree gives a row, with one column per node. A ladder of order $m$ is a square submatrix that can be reordered so that row $i$ has ones exactly in its first $i$ positions. Consider maximum row count and ladder order across the allowed trees. **The table is a target** for fixed positive error below one half.

| 结构 · Structure | 精确 · Exact | 公币 · Public coins | 私币 · Private coins |
|---|---:|---:|---:|
| 行数有界 · Bounded rows | $O(1)$ | $O(1)$ | $O(1)$ |
| 行数多项式且无界，阶梯有界 · Unbounded polynomial rows, bounded ladders | $\Theta(\log N)$ | $O(1)$ | $\Theta(\log\log N)$ |
| 行数多项式，阶梯无界 · Polynomial rows, unbounded ladders | $\Theta(\log N)$ | $\Theta(\log N)$ | $\Theta(\log N)$ |
| 行数指数增长 · Exponentially many rows | $\Theta(N)$ | $\Theta(N)$ | $\Theta(N)$ |

## 优先验证什么 · Proof obligations

1. **先检查最难的一格。** 行数多项式且阶梯有界时，尝试把每行写成常数张真实合法代表行的逐位异或。每张代表行应可用一个节点和有限标记指定。若代表行不合法，就可能人为引入新阶梯。<br>**Start with the bounded-ladder case.** Test whether every row is the bitwise XOR of a bounded number of actual admissible rows, each selectable by a single node and finite tag. Artificial rows could introduce new ladders.
2. **核查结构条件。** 检查树自动机分量内上下文的唯一性，尤其是多处分支变化和链段拼接。随后独立验证代表行与节点构成的二分图是否满足宽度和稳定性前提。<br>**Check structure.** Audit context uniqueness within components, branching and chain splicing. Verify width and stability assumptions for the representative-row incidence graphs.
3. **补全判定与下界。** 验证无界阶梯能否在规模可控的树上实现，给出有效判定和单向下界。另审私币的打包下界、共享随机数的消除和误差依赖。<br>**Check decidability and lower bounds.** Control the tree size needed for large ladders. Verify the private-coin packing bound, removal of shared randomness and error dependence.
4. **区分仍未解决的问题。** 此分类即使成立，也需另证局部 Type 3 模板的必要性、原机器的随机分支阈值及多点或部分查询的推广。<br>**Keep extensions separate.** Necessity of the local Type 3 pattern, random branching thresholds in the original machine and multiple or partial queries require additional arguments.

## 先例与成篇条件 · Prior work and publication criteria

- [Gallot, Lhote & Nguyên, Corollary 3.11 and Theorem 3.12](https://arxiv.org/pdf/2501.10270#page=25)　核对 MSO 集合查询增长与有限对一重参数化能推出哪些部分。<br>Identify what follows from growth and finite-to-one reparameterization of MSO set queries.
- [Harms, Wild & Zamaraev, Theorem 4.1](https://www.wild-inter.net/publications/harms-wild-zamaraev-2025.pdf#page=30)　核对遗传图类、有界双宽度及稳定性条件。<br>Check the hereditary-class, bounded twin-width and stability hypotheses.

只有分类定理、判定过程和与先例的实质差异都经独立复核，才考虑单独编号。若仅得到 X 中已知判据的直接推论，纳入 X 的讨论。<br>
Consider a separate paper after independent review of the classification, decision procedure and difference from prior work. A direct consequence of X can stay in its discussion.
