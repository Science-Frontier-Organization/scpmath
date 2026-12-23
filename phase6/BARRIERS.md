# 一般 P 与 NL 的论证停在哪里 · Where the general argument stops

[首页 · Home](README.md) · [English scope report](P_VS_NL_BARRIERS.md) · [反例 · Counterexamples](source/COUNTEREXAMPLES.md)

有些小程序可以反复翻查同一份输入。必须翻查很多空格，未必表示必须同时记住很多答案。真正需要解释的是，在其他输入上重复使用同一个状态，为什么会迫使程序犯错。对某些前缀只许查可用名字、成功时只许查真实地址、每个数据位只读一次的模型，我们有不同的状态下界候选。每一项都要单独核查它限制了哪些路径。

A small program can revisit its input. Many probes need not require simultaneous storage of the answers. A state-counting proof would need to explain why reusing a state across inputs entails an error. The proposed bounds impose different conditions on available names, actual addresses and repeated reads. Check exactly which paths are constrained in each case.

| 已得到的结果 · Result | 缺少的推论 · Missing implication |
|---|---|
| [A](units/A.md)、[B](units/B.md)、[C](units/C.md) 的特定状态下界 · Restricted state lower bounds | 没有一般程序保持小规模且满足这些条件的转换。<br>No general small-program normalization is supplied. |
| [M](units/M.md)、[N](units/N.md)、[Q](units/Q.md) 的负查询成本 · Negative test costs | 低空间算法也可支付很高的查询成本。<br>Low-space algorithms can incur high query costs. |
| [R](units/R.md) 的冲突守卫 · Conflict guards | 全局要保留的测试数不等于单个状态要记忆的位数。<br>Global guard requirements need not translate into bits held in one state. |
| [F](units/F.md) 的压缩下界 · Restricted preprocessing | 未排除更贵的坐标、带否定的预处理或其他归约。<br>More expensive coordinates, signed preprocessing and other reductions remain possible. |
| [CR](units/CR.md)、[RU](units/RU.md)、[Y](units/Y.md) 的结构和方法障碍 · Method limitations | 路径出现图、区间计费或特定矩阵补全的结论不能直接套到任意程序状态图。<br>These limits concern occurrence graphs, interval charging or selected matrix completions. |
| [TW](units/TW.md)、[FR](units/FR.md)、[UF](units/UF.md) 的机器结论 · Machine-specific results | 词长范围、终止约定、秩和实际空间要求各不相同。<br>Length, halting, rank and space conventions differ. |

还要避免逻辑循环。如果接受 M 给出的下界，那么从“一致 RELGEN 属于 NL”推出“存在违反该下界的廉价程序”就和否定前件等价。非一致目标是 P 是否包含在 NL/poly 中。这两条路线都没有在本稿中得到判定。

There is also a logical circle. Assuming M, the conclusion that a cheap program violating its bound exists is false. Deriving that conclusion from uniform NL membership for RELGEN would already require ruling out that membership. The nonuniform question asks whether P is contained in NL/poly. Neither question is settled here.


## 未解与待核 · Open questions and qualifications (D)


| 问题 | 具体缺口或边界 |
|---|---|
| $\mathrm P=\mathrm{NL}$ 是否成立，$\mathrm P\subseteq\mathrm{NL}/\mathrm{poly}$ 是否成立 | 既没有一致 NL 算法覆盖 P 完全问题，也没有排除不受限的小带符号程序或给出一致分离。详见[障碍报告](P_VS_NL_BARRIERS.md) |
| 从危险路径及逃逸闭包到状态数 | [R](units/R.md) 识别哪些删除保持可靠性，不能由大量击中需求推出同时存储的比特数。已有 L 对照与人工路径反例 |
| 跨段重读和可替换性 | [C](units/C.md) 量化读一次与少量重读。[V](units/V.md)、[W](units/W.md)、[AD](units/AD.md)、[Z](units/Z.md) 仍留有内部重数、次数向量、适应性或多项式次数条件。尚无任意读取结构的超多项式状态结论 |
| 消除真实地址与前缀可用性 | [A](units/A.md)、[B](units/B.md)、[H](units/H.md)、[J](units/J.md)、[K](units/K.md) 约束不同。任何一种都不能默认为普通程序的规范形。平衡叠层在指定模型已匹配，任意高卵石图没有同一上界证明 |
| 一般均匀样本与可采样性 | [L](units/L.md) 的抽象覆盖论证没有普遍的高效采样保证。[M](units/M.md) 的一个饱和轨道不能替代全部标号极小正例。[O](units/O.md) 的低歧义均值结果另有量词 |
| 树与历史问题 | [HI](units/HI.md) 的层级口径有一致性、深度和预言机计费条件。旧层级之间的严格分离没有由本次复算给出。[D](units/D.md)、[E](units/E.md) 未提供全部局部极限、精确首项或对任意抽样律的结论 |
| 公开问题的当前状态与优先权 | 同一问题是否早有等价解法，是否有后续更正，应由熟悉该子方向的研究者独立判断。现有查新不构成排他性判断 |
| 双向机器与空间 | [TW](units/TW.md) 固定字母表的有限状态数精确最值、全部正特征的匹配下界并未证明。[FR](units/FR.md) 未给多项式长度见证。[UF](units/UF.md) 不适用于通常双对数界 |
| 形式证明到文献原题 | 仍需逐一核对机器模型、编码、图族、生成规则和资源约定。D、E、F、FR、UF 和 TW 的完整结论均未机械化。见[核验边界](FORMAL.md) |

## 条件关系 · Conditional implications (E)

- 若接受 M 的负查询下界，从“一致 RELGEN 属于 NL”推出“存在低于该下界的多项式规模正确程序”，等价于否定前件。把结论换成能立刻产生同一廉价程序的全局击中集，也遇相同逻辑障碍。
- [S](units/S.md) 的特定承诺若有同一个同时在 NL 和 mP 的总扩张，就得到 P 与 NL 的等式，反方向也在该文讨论。[Q](units/Q.md) 使用另一构造，没有证明这个指定扩张。
- [早期卵石计数](source/OPTIMAL.md) 有依赖构造数据的有限式。对 A 中的指定单值表模型，后来的 [AssemblyRate](source/lean/AssemblyRate.lean) 已补足整数下界所需的具体组装。不得把早期条件版当作最新缺口，也不得由此免去外部上界与模型翻译的审查。
