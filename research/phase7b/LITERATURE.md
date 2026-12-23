# Phase 7B 先例与模型核对

核对时间 2026-12-23 UTC。本文的“未确认”只指下述检索，没有优先权或仍为开放问题的推断。未将未公开研究档案上传到检索服务。

## 1. 改变模型定位的直接先例 A

[Jukna 与 Razborov，Neither reading few bits twice nor reading illegally helps much，Discrete Applied Mathematics 85 (1998), 223–238，作者版](https://web.vu.lt/mif/s.jukna/ftp/few.pdf#page=14) 的 §4，印刷页 **236 页末至 237 页开头**，定义 16 后的未编号段落给出了直接的量词先例。对 ordinary nondeterministic programs 放宽条件，正例有某条遵守读配额的接受路径即可，其他接受和拒绝路径可越额。文中称这些放宽后的模型为 strong。本文称其 ordinary strong 版本，以区别同一段还谈到的强语义游戏。对一次配额就是本文的存在只读一次非一致核心；对论文的 $(1,+s)$ 配额就是本文按重读的不同变量数计费的版本。第 224 页和第 228 页附近已有这一配额和 eraser machines 的背景。**撤回对配额本身、存在量词或其结合的任何新颖性暗示。** 没有从该文确认对应的统一复杂度类已采用固定名称。保留工作记号并在定义处署明先例。

- §3.2，pp.232–233，定义 10 允许超额回答者介入，正确性涉及对抗和合作策略。正常读取总给真实位的本模型没有这种玩家。该节定理 11 和后续 13–15 不能直接当作这里的下界。
- §4 定义 16 本身把限制放在源点出发的每条一致路径。只读定义 10、16 就停下，容易漏掉其后的精确先例。Phase 6 的先例记录在这一点上需要补充。老版本已冻结。
- 该文 ordinary 节点模型的测试有两个后继，猜测可经二叉树完成。对有自由边和单文字边的多项式规模程序，合并完全相同的边后，每对状态至多 $2n+1$ 种边。用猜测树选择边，再验证一个文字，失败转拒绝。循环可按至多状态数减一条边展开，因为可删去接受游走中的回路，删除测试不会增大重读坐标数。反向把测试节点展开为两条边，猜测化成自由边。接受语义与合规见证的存在保持。大小在多项式层次相同，指数下界只损失常数因子，不能宣称每种尺寸定义的数值恰相等。
- 第 237 页报告的是当时对 strong 模型的知识状态。检索到的后续资料不能据此推定今天的首创权。[1996 年技术报告](https://eccc.weizmann.ac.il/report/1996/037/) 另有摘要，定位以上述正式版为准。

## 2. 容易混淆的先例

- [Jukna，Boolean Function Complexity，节录 p.464，Research Problem 16.12](https://web.vu.lt/mif/s.jukna/boolean/probl16-12.pdf)，[作者补记](https://web.vu.lt/mif/s.jukna/boolean/1NBPa.html) 开头。限制每条相容源汇路径。补记为二元全函数、DAG、节点数。该限制蕴含本文的存在条件。举一个不满足全称条件的具体程序只说明程序谓词不同，不能证明两个语言类严格不同。
- [Cook、Edmonds、Medabalimi、Pitassi，ICALP 2016，第 36 篇](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.36/LIPIcs.ICALP.2016.36.pdf#page=2)，36:2 定义，36:4 计费方式，36:10 起关于字母表的讨论。约束所有一致成功路径，数据是三元，不能把一个三元查询拆为两比特后假设程序按组查询。其插值和拼接是 Phase 6 的方法先例。[Edmonds、Medabalimi、Pitassi，CCC 2018，第 15 篇，15:4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol102-ccc2018/LIPIcs.CCC.2018.15/LIPIcs.CCC.2018.15.pdf#page=4) 也区分了二元问题。
- [Li 与 McKenzie，arXiv:2305.11276，2023-05-18，§8 p.28](https://arxiv.org/pdf/2305.11276#page=28) 将布尔语义非确定性只读一次下界列为当时的挑战。在 p.7 的程序介绍处只写了正例方向，不能把这个方向单独作为本项目的计算定义。
- [Razgon，arXiv:1510.05486v2，pp.2–4](https://arxiv.org/pdf/1510.05486v2#page=4) 另有限制出现模式的语义模型。[Lachish 与 Razgon，arXiv:1604.01560v2，p.2](https://arxiv.org/pdf/1604.01560v2#page=2) 区分语法和语义。语法型路径限制可以限制与任何输入都不相容的路径。
- [Jukna，A nondeterministic space-time tradeoff for linear codes，作者版 pp.1–2，Theorem 1](https://web.vu.lt/mif/s.jukna/ftp/tradeoff-web.pdf#page=2) 与 [Jukna 教材作者版第 17 章开头，PDF 第 476 页](https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf#page=476) 已对总测试次数使用每个正例存在短见证的量词。线性码定理使用足够大的有限域，矩阵输入不计入向量测试配额。二元总输入、按不同重复地址计费不是同一假设。某个位可被读许多次但重读支持只有一；短见证也可在少数位置浪费次数同时根本不读多数坐标。

## 3. 检索边界

检索包含 strong 1-n.b.p.、ordinary strong read-once、1-s.r.n.、semantic 1-NBP、$ (1,+s)$、quota、read-once accepting path、linear time nondeterministic branching programs、eraser machines、one-way logspace、布尔语义和 read-k。查找通用索引、作者页面、会议原文、ECCC 和 arXiv 全文。索引噪音较大，尤其“strong”未必指 1998 年的定义。将来检索应优先顺着该文 §4 的引用链，注意扫描件的连字符、OCR 断字与 1/I/l 混淆。

## 4. 统一模型、擦除和重复配额的复查

- [Hartmanis 与 Mahaney，SIAM Journal on Computing 10 (1981)，Languages Simultaneously Complete for One-Way and Two-Way Log-Tape Automata](https://epubs.siam.org/doi/abs/10.1137/0210027)。可见的出版者摘要明确使用 1-NL 和单遍扫描。全文未能直接打开，本文不转述其更细的输入约定，也不用其完备性或分离定理作为证明依赖。以下比较允许单遍机预知长度，足以覆盖更弱的长度约定。
- [Razborov，Lower Bounds for Deterministic and Nondeterministic Branching Programs，§7，作者版 PDF 第 13 页](https://people.cs.uchicago.edu/~razborov/files/fct.pdf#page=13)。该文讨论擦除式图灵机及每条一致前缀的 read-k 配额，另区分开关整流网络的 almost consistent 前缀。这与对原输入的任意尝试都可得到真位、只要求某条成功计算合规有实质差别。没有免费可观察的“已经读过”标志或可写输入。
- [Sofronova 与 Sokolov，CCC 2021 第 17 篇](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2021.17)，[ECCC TR21-028，§2.1，第 5 页，定义 2.2 附近](https://eccc.weizmann.ac.il/report/2021/028/download/#page=5)。同一个 $(1,+k)$ 数值限制，但其语义版约束每条一致源汇路径。论文研究矛盾公式对应的搜索任务。不得把其参数或确定性路径上的全称条件移到任意非确定性接受见证上。
- [Trevisan，CS172，NL，定理 2 与定理 3，第 2 页](https://theory.stanford.edu/~trevisan/cs172-04/notenl.pdf#page=2)。配置图给出 $\mathrm{NL}\subseteq\mathrm P$，对数空间多对一归约保持确定性对数空间。标准复杂度类解释的背景文献。本项目需要额外跟踪逐次读地址，普通语言归约不会自动保留它。
- [2026 年 ECCC TR26-115](https://eccc.weizmann.ac.il/report/2026/115/) 讨论 read-once **parity** branching programs。奇偶验收与存在验收不同。这里只核过摘要以排除直接同名误读。

查新局限还包括一部分出版商只提供摘要，最近的未索引稿和其他语言资料可能遗漏。本项目的 Phase 6 C 属于直接内部前提，不能将已经存在的非一致只读一次界重复计算为 Phase 7B 的新结果。
