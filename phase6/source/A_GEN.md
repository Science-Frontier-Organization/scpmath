# 独立档案 A　非确定性语义增量 GEN

辅助记录 · Companion　[A · 语义增量生成程序的状态规模](../units/A.md) · [版本与勘误 · Edition notes](../EDITION.md)

A2 版，2026-12-22。原文 A，上界 B，下界纸证 C，单值表状态下界的全长度整数形式 H，实验 F。未经人类同行评议。档案字母与证据等级分开。

**给非专业读者。** 只有物品 1 可直接取用。一张大表写着任意两件物品能合成什么。目标是得到最后一件。程序可以猜、回头查、重复查同一格。但这类程序每次准备问到哪两件东西时，必须能从沿途已有的记录证明它们可以制造。这个要求非常贵。即使可以同时考虑许多猜法，程序仍需要极多种可分辨的中间状态。本档案给出了代价的增长速度。允许程序随时打听还没有制造依据的东西，就脱离了这项证明的范围。这也是普通计算机可能避开下界的地方。

## 1　原始问题、模型和历史结果

- [Wehr，arXiv:1101.2705v1，2011-01-14，第 9 页 §5](https://arxiv.org/pdf/1101.2705#page=9) 提出两类非确定性模型的超多项式下界问题，其中本档案对应语义增量 GEN。其 Theorem 3、Corollary 1 的下界是确定性结果。[作者主页](https://www.cs.toronto.edu/~wehr/) 只是文献线索，可能滞后。
- [Gál、Koucký、McKenzie，Theory of Computing Systems 43 (2008) 159–184，Definition 3.6](https://www.iro.umontreal.ca/~mckenzie/GMK2008.pdf#page=9)。同文 pp.162–163 Definition 2.1 的程序有 N 种回答。pp.166–167 要求到达状态的所有相容前缀上，**每条出边**查询的两个前件可由该前缀已读三元组从 1 生成。语法版还包括不相容前缀。期刊稿 p.174 Theorem 5.4 已给非确定性语法版 $2^{\Omega(N/\log N)}$，并未把这个证明用于非确定性语义版。§4 的紧计算与不相容路径另有假设。较早 [Dagstuhl 版本](https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol06111/DagSemProc.06111.10/DagSemProc.06111.10.pdf) 的编号不能照搬。
- 输入是任意单值表 $g:[N]^2\to[N]$。约束对所有可相容到达前缀生效，**包括之后根本不成功的尝试**。不必存在一条共同前缀适合全部输入。将子图的闭包交替代已读产生关系、只查成功前缀、只在小承诺上保证可扩充性均可能改变问题。见 [Pp5](PORT_PEBBLING.md)。在全表上，把约束改成每次可实际走过的边都只能查询全表闭包中的前件，量化所有前缀，等价性已核验。一个无条件转移可用 (1,1) 的全部返回值并联代替。状态标号测试移到出边即可。多个源汇也可加常数个状态。
- [Hopcroft–Paul–Valiant 1977 的有界入度黑标记上界，Nordström 综述 Theorem 6.1，印页 46](https://people.csail.mit.edu/jakobn/research/PebblingSurveyTMP.pdf#page=46) 加 GKM Proposition 5.1(2) 给所需上界。Gilbert–Tarjan 图及区间法的先例见综述 §7、Lemma 7.4。再次查找英文语义增量、GEN、nondeterministic、incremental、marking、inconsistent path、thrifty 与相关作者组合，未找到对上述语义量词给出同阶非确定性下界的来源。检索非穷尽。文献原文有时需要从索引的期刊 PDF 页访问。仍需查同期预印本、会议集及学位论文。

## 2　定理和相互对照的证明

**定理 A。** 在上述 N 元全表模型上正确计算 GEN 的非确定性语义增量程序所需的最少状态数为
$$
 2^{\Theta(N\log_2\log_2 N/\log_2 N)}.
$$
同阶适用于语法增量、计边版本和关系版的指定推广。关系推广要求正、负询问的两个前件都受限，只有正回答增加闭包。将一张单值表解释成关系图时，负查询可展开为该格的其余回答。原论文并未直接定义相同的双符号关系模型。把确定性程序视成非确定性特例，只能自动转移下界。多项式规模的一般 NBP 不受本定理限制。

先读 [A2 单链构造及全长换算](ASSEMBLY.md)。每个目标位置有专用连续槽，前一名称和更早一个端口名决定下一名称。它给出后续 Pp2–6 所需的全部性质，取代下列 Pp1 的私有树实现。两者共享其余证明。

1. 对照 [Pp1–7](PORT_PEBBLING.md) 和 [Q5](OPTIMAL.md)。Pp1 为新表的逐格构造。Pp2–3 从实际位置得到局部费用。Pp4 让每个块选择预先确定一个保留数目。Pp5 给每个时刻一个真实程序状态。Pp6 用同状态试后缀和下降乘积计数，Pp7 说明机械边界。最后 Q5 以有界大小的集合为状态，非确定性寻找标记顺序。这一路下界不需以高黑白标记价格定理作前提。这一证明的关键在于失败的试走一旦已经到达某状态，该状态所有出边也受约束。
2. 较早稿 [原主稿](INCREMENTAL_PAPER.md) §§1–5 及 [局部卵石](LOCAL_PEBBLING.md)、[试走](LEAK.md)、[最优定理](OPTIMAL.md) 提供另一条图论实现。它还把程序在相同状态重启并尝试多条后缀时，用到的像外前件名称的**并集**纳入权衡。这不自动成为一条真实路的外部查询数。两版共享阶乘解码核心，不能当作独立团队复审。
3. [早期证明 I](SEMANTIC.md) 的 $2^{\Omega(N/\log N)}$ 较弱界仍成立，独立于后来的局部图。简短证明见主稿 §2。早先的 [反例与修正](SEPARATION.md) 不否定 I、Q 或 Pp。只要求每个正例有一条按规定成功的路径会失去反事实试走的合法性。即使某条失败路径只是拖延，语义量词也要检查它。只约束真实成功路的条件 F 需看单独论证，不能引用本定理代替。

## 3　形式化范围、非空性、可复现性

[Optimum](lean/Optimum.lean) 中 compatible_iff 及 optimal，经 Lean 4.19.0 全新目录 [重编和依赖回溯](audit/optimum_dependencies.json)。12 模块，150 条具名定理中 97 条进入有限下界。另有 Visits.universal_links 在选定图和标签前给槽矩阵，LocalPrice.peak 给整棵网络的局部价格，History.account 给实际后缀证书，Charges.budget 针对任意所列记录给数值界。以 n 个基表内部名称、h 个候选值、权重 H、块常数 C、$D=2^{64C}$ 计，前提包括 Frame、$1\le H\le n\le h$、$Dn\le h-n$、$4DKH\le h-n$、正基表和模型条件，结论 $S\ge K^H$。这条有限定理继续保留。A2 新增 [Assembly](lean/Assembly.lean) 的全部高度实例和 [AssemblyRate](lean/AssemblyRate.lean) 的任意大规模结果。gen_lower 给绝对正整数 K 和门槛，任意两不同端点、所有充分大 N、全部满足 PrefixSI、Sound、Complete 的 S 状态程序都有 $N L(L(N))\le K L(N)L(S)$，L 为向下取整的二进制对数。[隔离依赖重放](audit/assembly_dependencies.json) 共 14 模块 202 条具名定理，主结论含自身用 167 条。无须再假设 Frame 或图族。**仍由纸笔负责**的是私有树的替代实现、旧 Q 的一般试探版、平均接受率、外部黑标记上界、渐近语言和原文模型对读及关系版。

早期 [Semantic](lean/Semantic.lean) 未改写。states_exponential 依赖 45 条具名定理，gkm_bound 依赖 52 条，均含自身。[旧依赖](audit/semantic_dependencies.json) 和 [非空性](lean/Nonvacuity.lean) 保留。有限受限程序存在，按顶点数增长再区分是否多项式。低负查询上界与语义增量状态上界是不同命题。

用 Python 3.12 和 Lean 4.19.0 在仓库根目录运行以下命令，必要时换成可执行文件完整路径。

~~~text
python -I -B -X utf8 phase6/source/scripts/checklean.py lean AssemblyRate Nonvacuity
python -I -B -X utf8 phase6/tools/check_graph.py
python -I -B -X utf8 phase6/source/scripts/audit_semantic.py
python -I -B -X utf8 phase6/source/scripts/audit_private.py
python -I -B -X utf8 phase6/source/scripts/audit_assembly.py
~~~

[原实验](audit/semantic_results.json) 与 [新构造实验](audit/private_results.json) 供对读。新实验种子 202612221729，实际宽度系数 256 下 $H=1,2$，第二张表有 2,561,536 个名称，包含 3,415,859 次查询的真实轨迹。有限小图以完整联结实现，规模满足每目标上限。$H=4,8$ 另取缩小宽度作程序检查。验证无格碰撞、必要性、私有归属、后缀需求、240 组数值和 486 个非平凡掩码。没有用有限样本证明所有规模。

[单链复算](audit/assembly_results.json) 独立保留，种子 202612222026，实宽至高度 4 逐区间验证，另有缩小实例的删格检查。详见 [As5](ASSEMBLY.md)。

## 4　优先反驳点

请检查尚未使用的名字能否在代表后缀里先产生、无效出边是否真的受约束、所有实际试走对每份表的相容性、进入子图后的高费用区间是否能向外延伸至父图低费用边界、私有点是否按目标分组且互不重叠，以及构造的两个常数是否随 N 增长。对重读同一格、程序回路、无条件边、失败路径、重复状态均保留原量词。拟公开前仍需独立人工对读与新近文献复核。
