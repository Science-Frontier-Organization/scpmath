# 独立档案 B　非确定性 thrifty DAG 求值

辅助记录 · Companion　[B · 只查真实地址的布尔 DAG 求值](../units/B.md) · [版本与勘误 · Edition notes](../EDITION.md)

B1 版，2026-12-22。证据 A 为原题与文献，C 为纸证，H 为下面限定的 Lean 定理，F 为有限复算。尚未经人类同行评议，未判定全球优先权。

**给非专业读者。** 把计算画成一张共用中间结果的表格。每个格都有一张小表，告诉你看到上游的某种结果时，本格应填什么。普通程序可以先读任何一行。受限程序可以猜、可以重来，但最终通过检查的路线中，每次都得读真正适用的那行。有些只有两路输入的表格要求这类程序有极多状态。程序失败时可以读错任意多行。去掉这条规则后，我们证明下界所用的特殊样本只看一位就够了。一般 P 与 NL 问题还差对随意查看表项的程序建立状态下界。

## 1　原题与答案

[Dustin Wehr，arXiv:1101.2705v1，2011-01-14](https://arxiv.org/pdf/1101.2705#page=9)，PDF 物理页 2–3 Definitions 2–5 及第 9 页 §5。定义为每个固定、连通、单根、至少两点的有向无环图 G 和字母表大小 $k\ge2$，源为输入值，内部点为输入函数表。判断根是否取值 1。§5 问能否对一般共享 DAG 上非确定性 thrifty 分支程序，或对非确定性语义增量 GEN，证明超多项式下界。两问可分开回答。取二值域即 $k=2$，把 YES 值记为 true。困难性随图族的顶点数增长，无意断言固定一张常数大小图时关于 k 的超多项式下界。

[主稿](BOOLEAN_DAG_PAPER.md) Theorem 1 及 §8 给出以下完整答案。存在常数 $c>0$，对每个顶点预算 $m\ge c$，存在连通单根、无重复前件、入度至多二的图，实际顶点数不超过 m，及整数 b，使 $m<cb^2$，任一正确且**每条真实接受游走**上只问真地址的非确定性程序状态数均严格大于 $2^b$。计所有叶与表格，输入位数为顶点数的 1 至 4 倍。补一条恒等链可恰取 m 点。故以点数和输入位数计均为超多项式。可多初态、任意顺序、重读、含环、无条件转移。计边的更严模型或把查询写在状态上的程序也适用。只要求每个正例有一条合规路的弱化不适用。

本地 [定义与唯一性](lean/Dag.lean) 对节点表、外部地址表示、求值、正确性和真地址条件逐一定义。指定表只看该门的有序前件，可独立改变每一格。物理门满足原题图条件。必需和充分条件的互译在主稿 §8。全输入存在合规程序 [Guess](lean/Guess.lean)。[承诺版](lean/Bridge.lean) 的额外结论是有一位读取的普通程序；这句话不能用于任意表。

## 2　完整证明和反例

主稿 §§2–8 是自足纸证。若短路未读某个常表，改变这一门的常值，即可破坏后继门的真地址，或翻转输出。短接受路的读词必须经过每层，反复二分所得某段仅在前层遗漏的必需前件就很多。固定这段的两个端点、前层编号、遗漏集合和其余比特，任意两条记录相同的路线都能交换中段。交换后仍须真地址，故遗漏值全部恢复。这一计数没有假定路线顺序单调、读取所有正确的格后才能离开，或歧义数小。比较链和仅在地址 1 存数据的一元门把每个逻辑查表变成二入图。即便非法地址也有完整、正确匹配的模拟答案。参数和有限扩展证明见主稿 §§3–4、8。

[固定图上界](LAYER_UPPER.md) 用按层保留或深度优先重算，给平衡叠层族确定性真地址程序同阶的 $2^{O(\sqrt m)}$ 上界，故该族上两种程序的对数规模均为 $\Theta(\sqrt m)$。一般长宽比要加位置开销。一列门的反例否定直接丢掉多项式因子。 [任意覆盖词限制](RULER.md) 只限制一类边界计数证明。[误址版](ROBUST_ADDRESSES.md)、[成功路线占比](PATH_MASS.md) 放宽地址的方式各异，均为 C，不是主稿的前提。

## 3　文献和限制

- [Komarath–Sarma，arXiv:1301.1425v2，2013，Definition 7 与 Proposition 11，PDF 6、8 页](https://arxiv.org/pdf/1301.1425#page=6) 给出树上的成功路量词与查询覆盖的先例。[Cook 等，arXiv:1005.2642，第 10 页](https://arxiv.org/pdf/1005.2642#page=10) 的终态路条件也够强。旧期刊文 [更正](https://www.cs.toronto.edu/~sacook/homepage/correction_pebbles.pdf) 不能忽略。本证不使用其错误引理。Wehr 的确定性下界不直接涵盖这里的程序。
- [Hoory–Linial–Wigderson，Construction 8.1、Theorem 8.2](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf#page=69) 提供另一族可高效构造的谱图。有限版独立使用计数存在性，由此不给出高效搜图结论。超集中器叠层有早期卵石先例，详见主稿 §2。
- [Cook–Mertz 与后续工作](CATALYTIC.md) 允许访问非实际表项，树展开的输入长也会改变。另有催化带资源。不能拿这些算法直接反驳本结论。共享 DAG 和完整二叉树分开。
- 截至本版，复查 arXiv、会议和作者页面，以 thrifty、nondeterministic DAG evaluation、semantic incremental GEN、fractional pebbling、Boolean table branching program 等组合查找。尚未定位同范围结果。未排除同义命名、博士论文和同期预印本。原题对应、显式性和全部加强版仍需独立外审。

## 4　复核顺序

[FullDag.all_sizes](lean/FullDag.lean) 是完整独立输入版。它量化程序及包含其全部状态的有限表，证明每一充分大预算下的整数界、图形条件、全域正确求值与合规程序存在。14 模块共检查 188 条具名定理，总入口依赖 136 条，另一个承诺入口 Bridge.all_sizes 依赖 127 条，均含自身。见 [依赖表](audit/full_dag_dependencies.json)。未机械化显式谱图、对原题文字的翻译、精确补齐、渐近分析与配套上界。先在仓库根目录用 Python 3.12 及 Lean 4.19.0 运行以下命令。可替换其中的 lean 为可执行文件完整路径。

~~~text
python -I -B -X utf8 phase6/source/scripts/checklean.py lean FullDag
python -I -B -X utf8 phase6/tools/check_graph.py
python -I -B -X utf8 phase6/source/scripts/audit_stack.py
python -I -B -X utf8 phase6/source/scripts/audit_reuse.py
~~~

[叠层实验](audit/stack_results.json) 种子 202612221331，含 1,050,696 次二入求值和 4,202,784 条测试转移、612 次换段。[补充实验](audit/reuse_results.json) 种子 202612221633，含位置例外、覆盖词与路线权重。有限抽查不证明渐近命题。审查时重点尝试以隐含地址读取、交换后可能重复结点、多个代表相同地址、合规程序为空、拓扑不连通等情况攻击主证明。
