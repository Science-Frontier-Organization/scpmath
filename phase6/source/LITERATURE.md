# Phase 6B 直接来源、既有结果与查新边界

[首页 · Home](../README.md) · [目录 · Index](../INDEX.md) · [版本与勘误 · Edition notes](../EDITION.md)

检索与核对截至 2026-12-22。链接尽量指向实际查读版本。页码以文内页为主，遇无连续页码时用 PDF 页。下述“未找到”只覆盖本轮检索，不构成优先权证书。原成果与本地加强分别列出。没有向第三方发送本地研究稿。

## 1　单值 GEN、增量与标记

- [Gál、Koucký、McKenzie，Incremental Branching Programs，Theory of Computing Systems 43 (2008), 159–184](https://www.iro.umontreal.ca/~mckenzie/GMK2008.pdf#page=2)。本轮以可读取的期刊 PDF 逐段核查，作者站直接访问有时返回访问限制。参考 [Dagstuhl 2006 较早版](https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol06111/DagSemProc.06111.10/DagSemProc.06111.10.pdf)，术语及定理号不可混用。期刊 pp.162–163 Definition 2.1 使用 $n$ 元答案的表格程序。pp.164–165 Definition 3.1、Proposition 3.3 区分单值、关系和允许额外平凡答案的紧计算。pp.166–167 Definition 3.6 的语义量词是所有**一致的到达前缀**，而且检查所有出边。语法版把不一致前缀也纳入。pp.167–170 Proposition 4.1、Theorems 4.2、4.4、Remarks 4.3、4.5 涉及不相容路径、紧计算及单调下界。§5.1 p.172 标记，p.173 Proposition 5.1(2) 从低空间标记到**非确定性语法增量**程序，p.174 Proposition 5.3、Theorem 5.4 的高标记和语法增量下界。原文没有把语法下界转给非确定性语义模型。按原文表格等式展开负查询是单向限制，不把同一格的不同返回当成独立关系位。
- [Wehr，arXiv:1101.2705，2011](https://arxiv.org/pdf/1101.2705)，Theorem 3 及 Corollary 1，后者在 PDF 第 8 页。解决确定性语义增量的指数下界，陈述取无穷多个长度。[作者主页](https://www.cs.toronto.edu/~wehr/) 仍把非确定性称为更困难的未结问题。网页可能滞后。这一记录不能证明不存在后来的论文。本轮另用 semantic-incremental、semantic incremental、nondeterministic、GEN、marking、thrifty、inconsistent paths 及作者姓名组合查找。尚未定位对 Definition 3.6 给出 [I](SEMANTIC.md) 或 [Q](OPTIMAL.md) 同范围非确定性结果的原文。
- [Nordström，PebblingSurveyTMP，139 页稿](https://people.csail.mit.edu/jakobn/research/PebblingSurveyTMP.pdf)。p.3 黑白规则，§5 超集中器，p.46 Theorem 6.1 给 Hopcroft–Paul–Valiant，JACM 24(2), 332–337 (1977) 的有界入度黑标记 $O(n/\log n)$ 上界。p.51 Theorem 7.1、§7 Definition 7.2、Lemma 7.4、Lemmas 7.6–7.9 为 Gilbert–Tarjan 图与区间证明。本文依据上述综述给出的精确形式，不宣称重读了全部历史初版。普通价格不提供“密集位置只要少量位即可记录”的结论，见 [K3–4](LOCAL_PEBBLING.md)。HPV 加 GKM 的模拟即可给 Q 的**上界**，不把上界单独算作新发现。

## 2　否定宽度、路径与查新

- [Jukna、Lingas，STACS 2019，论文 41](https://drops.dagstuhl.de/storage/00lipics/lipics-vol126-stacs2019/LIPIcs.STACS.2019.41/LIPIcs.STACS.2019.41.pdf)，Definitions 1.2、1.3，41:3–4。关键量词为每个素蕴涵至少一个便宜的相容延拓。其它项可以任意昂贵，零项不收费。摘要所列每个非零项都便宜只是一种充分条件，见 p.41:4。计不同文字。Theorems 1.6、1.8，41:5，给从有界宽度到单调计算和平均宽度近似的归约。§2，41:6，使用按集合置零的子电路。§7，41:13，明确推广到有向无环的非确定性分支程序。不能把“极小正例选一条最便宜路”“对选集清零”和“推广到 NBP”认作本轮首创。原文还指出 Amano–Maruoka 有前例。较早 [ECCC TR18-154](https://eccc.weizmann.ac.il/report/2018/154/) 和 [JCSS 期刊记录](https://www.sciencedirect.com/science/article/pii/S0022000022000411) 用作版本对照。不把出版平台摘要替代 STACS 正式定义。
- 带符号有环 NBP 在真实路上可去环，不增加不同负位数。对极小正例，正支持必等于该正例，所以与上述宽度精确对接。$r(B)$ 还对所有其它正例最大化，不能无理由把二者视为同一数值。有环图的冲突闭包见证不服从同一去环推论。
- 本轮新增候选是宽度的线性数量级、具体分布的指数小例外、允许规模范围、[U](ORBIT.md) 的单轨道、[Dp](ESCAPE.md) 对闭包边界收费及 [AVERAGE](AVERAGE.md) 的两种均值。它们使用已有规约思想与本地不同的覆盖论证。NOT 门的数量、输入否定的全程序种类数、所有项的最大宽度、取最优关联项后的宽度、平均宽度须分别列账。

- [Jukna，The effect of null-chains on the complexity of contact schemes，FCT 1989](https://web.vu.lt/mif/s.jukna/ftp/FCT-89.pdf#page=9)，§5，pp.254–255，已讨论必要极小项和由非矛盾链直接实现一定比例的方案。相当关注“成本为零”的旧问题。该模型中的接触网络方向、链与极小项定义需要逐个比对。[Jukna，Lower bounds on the complexity of local circuits](https://web.vu.lt/mif/s.jukna/ftp/local-circuits.pdf#page=3)，pp.442–443，给局部变量和每输入可实现分支数的双参数限制及 Theorem 1。不要把 [BOUNDARY](BOUNDARY.md) 的字典、相容矩形、路径付费自动标为首次使用局部冲突。这些早期论文提供直接的模型前史。
- [Nearly Optimal Negation Bounds for Monotone Boolean Functions，arXiv:2612.00464](https://arxiv.org/abs/2612.00464) 等近期结果涉及内部 NOT 数。此类下界并不自动给出真项的不同负位下界，反向也不成立。对通常的电路把每门连同补门同时生成可以移动取反至输入，所测的是得到的语法证树。不能把这个操作当作保留原 NOT 数的变换。

## 3　单调深度、通信与嵌入

- [Raz、McKenzie，Separation of the Monotone NC Hierarchy，FOCS 1997](https://courses.cs.washington.edu/courses/cse599i/24sp/papers/RazMcKenzie_1999_focs.pdf)，§3，pp.237–238，Corollary 3.5。所链文件名虽含 1999，内容是会议稿。金字塔及 GEN 的超多对数深度已知。不能从单调限制分离直接推出一般并行或空间分离。
- [Filmus、Pitassi、Robere、Cook，Average Case Lower Bounds for Monotone Switching Networks，2014-02-13 全文](https://www.cs.toronto.edu/~yuvalf/MonotoneSwitchingNetworks.pdf)，§2.1 p.4 关系位，§2.3 p.6 Definition 2.5 无向网络，Theorem 2.8 p.8，Theorem 3.1、Corollary 3.2、Theorem 3.3 p.9，Appendix B pp.31–32。Corollary 3.2 的参数是每个固定 $\epsilon>0$ 的 $2^{\Omega(\epsilon N^{1/2-\epsilon})}$ 状态。由深度 $d$ 的扇入二单调电路展开树，串并联成 $2^{O(d)}$ 的无向单调网络，可反推深度。应用到有向单调 NBP 时先以重复平方产生电路。未把定向边直接改成双向。完整数值见 [APPLICATIONS](APPLICATIONS.md)。
- [Potechin，arXiv:0911.0664](https://arxiv.org/pdf/0911.0664)，Theorem 1.13，p.6，所求谓词是有向可达性，执行设备是无向单调 switching network。把“输入图是有向图”和“程序图是有向图”分开。不能把这份下界拿去排除有向单调 NBP 求可达。
- [Göös、Pitassi，Communication Lower Bounds via Critical Block Sensitivity，33 页作者稿](https://www.cs.toronto.edu/~toni/Papers/block-sensitivity.pdf)，Theorem 1 p.3，Theorem 4 p.6，Corollary 6 p.7，Lemma 9 p.10，§4.2、Eq.(2) 与 Lemma 16，pp.18–20。通信模型及常数 gadget、临界输入的违例定位见 [P2](PACKING.md)。引文给出所需深度量级的先例。本地证明为保留指定正轨道复写编码，不把其基础通信结果列为新定理。
- [Grigni、Sipser，作者稿](https://www.cs.emory.edu/~mic/papers/4.pdf)，Theorem 3.2 p.11、Corollary 3.4 p.12。无向连通的**对偶**在删除位上单调，其有向单调 NBP 的规模下界是 [LINEAR](LINEAR.md) 的入口。[Reingold，2008-05-03 作者稿](https://omereingold.wordpress.com/wp-content/uploads/2014/10/sl.pdf)，Theorem 4.1 p.12 给无向可达在 L。组件计数逐一重算即可判定 Odd。L 与小单调电路在对偶删除问题上同时成立。L1 对带符号程序的线性成本与覆盖率在此基础上推导。
- [Hoory、Linial、Wigderson，IAS 稿](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf)，Construction 8.1、Theorem 8.2，p.69，八正则环面图。另用对称性、惰性化和固定次幂控制谱范数。[Alon、Seymour、Thomas，1990](https://thomas.math.gatech.edu/PAP/nonplsep.pdf)，(1.2) p.801，排除团 minor 时的平衡分隔。 [Blocki、Cinkoske，ITCS 2021](https://drops.dagstuhl.de/storage/00lipics/lipics-vol185-itcs2021/LIPIcs.ITCS.2021.64/LIPIcs.ITCS.2021.64.pdf)，Construction 15 与 Theorem 16，p.64:8，删点后的端口互达。本地 [TIME](TIME.md) 只用互达，不能假定所有连通路径点不交。S3 的不交布线另证。

- [Sheshadri，arXiv:2608.07611v2，2026-12-16](https://arxiv.org/pdf/2608.07611)，pp.1、5–7，尤其 Theorem 5。对象为另外的 span test 等函数，讨论门数与 NOT 数；所述部分 Lean 验证是作者项目的记录。其统一 NC² 上界不自动给出 L 或 NL，指数大单调**规模**也不满足 mP。与本地查找的全函数不同。

## 4　Odd、匹配与对照

- [Cavalar 等，Monotone Circuit Complexity of Matching，arXiv:2507.16105v2](https://arxiv.org/pdf/2507.16105v2)，Theorem 1 p.1、Theorem 2 p.2、§3 pp.5–8，特别是 p.6 的参数及 §3.3 p.8。原证明所需正例就是完美匹配，否例取奇割，至少有一个奇阶分量。沿原分离证明保留 $\log^3 S\log^2 h=\Omega(h)$ 的数量级，详见 [O2](ODD.md)。只引用较松的幂形式也有 [T1](ODD_LINEAR.md) 写出的保守程序规模结论。注意二分图 $h$ 为单侧顶点数。Odd 全奇度生成子图与每分量阶数偶等价，生成树删环证书见 O1。
- [Rao，作者 PDF，核对 2026-09-03 版](https://homes.cs.washington.edu/~anuprao/pubs/matchinglowerbound.pdf)，Corollary 2，及 [ECCC TR26-129 记录](https://eccc.weizmann.ac.il/report/2026/129/)。小顶点覆盖集合可与 Odd 正例重合，故匹配间隙的平方根型指数未直接转给 Odd。该记录存在修订，本站链接有时只返回页面提示，未把未读到的所有新版当作已经排除。本文使用 Cavalar 等的版本，改进指数另列为开放方向。
- [Edmonds，Paths, Trees, and Flowers，1965](https://www.cs.mun.ca/~kol/courses/6743-w15/papers/edmonds65-blossom.pdf) 的匹配算法给一般多项式大小布尔电路的非空性，并未用作 Match 在 NL 的依据。Match 的极小正例恰为所有完美匹配。Odd 的极小正例还含其它全奇度森林，故两种平均在 [AVERAGE](AVERAGE.md) 中可以相反。

## 5　mP 交小空间与旧层级

- [Cavalar、Oliveira，arXiv:2305.06821](https://arxiv.org/pdf/2305.06821)，Theorem 1.5 p.8、Theorem 5.6 p.24 与 §5 的 Post 格。有限固定的布尔约束语言按该文的可满足性输入约定，若为多项式单调规模且需要超多对数单调深度，则 $\operatorname{Pol}$ 必为 $E_2$ 或 $V_2$，都是 AC⁰ 多对一 P 完全。理由是规模已排除包含在 $L_3$ 的情形，深度迫使包含于 $E_2$ 或 $V_2$。真子克隆只剩投影，因为任一依赖至少两个变量的非空合取或析取可经认同变量产生二元运算。改变编码时若同时交换输入与输出极性，可对偶化电路。这里没有覆盖任意图族上受限的 CSP、承诺问题或任意函数。这一路线及 [INTERPOLATION W5](INTERPOLATION.md) 分别有精确的障碍，不能合称一般否证。
- [Limaye、Mahajan、Sarma，ECCC TR06-009](https://eccc.weizmann.ac.il/report/2006/009/download/#page=20)，摘要和 p.20，Theorem 17 前一句明确把 $\mathrm{AC}^1(\mathrm{LogCFL})$ 与 $\mathrm{SAC}^2$ 视为相同；定理 17 本身给平面单调电路求值上界。未在该处找到适配所有深度计费的完整证明。[Venkateswaran，JCSS 1991](https://www.sciencedirect.com/science/article/pii/0022000091900206) 提供 LOGCFL 的电路刻画，[Borodin 等，SIAM J. Comput. 18(3), 559–578，1989](https://www.cs.toronto.edu/~bor/Papers/two-applications-complementation-via-inductive-counting.pdf) 有补封闭。对旧报告的计费另见本目录的 [层级核对](HIERARCHY.md)。
- [Alekseev 等，MFCS 2025，Catalytic Computing and Register Programs Beyond Log-Depth](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/html/LIPIcs.MFCS.2025.6/LIPIcs.MFCS.2025.6.html) 讨论可恢复辅助带的催化空间，与标准工作空间必须区别。引用更新记录并不表示传统的空间上界已由催化结果证明。

## 6　后续查新优先级

先核查是否已有非确定性语义增量的显式状态下界、局部卵石位置编码、以试走并集计的模型。其次核查均匀匹配上的否定宽度是否有独立的线性先例、Odd 均匀极小正例的平均上界和单轨道极小生成实例。最后对照负查询、negative literals、non-monotone switching networks、null chains、locality、read-once、thrifty、semantic、splitting programs 等不同名词。不能只搜索本项目给参数取的名字。

## 7　歧义度、一般空间与枚举

- [Hoza，ECCC TR26-323，Theorem 1.1，pp.1–2](https://eccc.weizmann.ac.il/report/2026/323/download/#page=1) 自述证明 NL=UL，按近期预印本引用，独立于本地主要下界。[Reinhardt、Allender，作者稿](https://people.cs.rutgers.edu/~allender/papers/nlul.pdf) 摘要及正文此前已给非一致对应。用无歧义机器转存在性时不能额外推断能保持原最省负查询成本，见 [Ua6](AMBIGUITY.md) 的 OR。后续 [ECCC TR26-340](https://eccc.weizmann.ac.il/report/2026/340/download/) 涉及有辅助栈的模型，不由此消去栈。
- [Andrew Elvey Price、Wenjie Fang、Michael Wallner，arXiv:1908.11181v3，2020-08-20](https://arxiv.org/pdf/1908.11181v3)，Definition 2.1 p.4，Theorem 1.1 p.2，三角递推 p.3。使用 relaxed binary tree，允许指向任何已完成角色，引用 $r_n$ 的阶，不引用作者写作猜测的精确当量。先序分配非源非汇标号、极小正例计数、平均及歧义度应用见 [UNIFORM](UNIFORM.md)。

## 8　树历史、自动机与链的随机展开

- [Manosij Ghosh Dastidar、Michael Wallner，AofA 2024](https://drops.dagstuhl.de/storage/00lipics/lipics-vol302-aofa2024/LIPIcs.AofA.2024.15/LIPIcs.AofA.2024.15.pdf#page=2)，Theorem 1、Definition 3，p.15:2，多叉 relaxed 计数。 [DECOMPRESSION](DECOMPRESSION.md) §2 的归一化界只需较弱的单边式，附录 A 另有初等证明。二元 compacted 的定义由 §7 所引 EPFW Definition 2.2 p.4，比例从其 Theorem 1.1 得。
- [Michael Wallner，The Decompressed Tree Size of k-Ary Chains，Annals of Combinatorics，2026-04-25](https://link.springer.com/article/10.1007/s00026-026-00816-y)，Definition 2.4、Theorem 3.1、§8.1 第 1、3 项。文中以内部点数计。链的平均值含 $\exp(2\sqrt{(k-1)n})n^{-1/4}$ 项。第 3 项问无限制压缩树的展开大小，本地证明给 $\exp(\Theta(n^{1/3}))$ 的阶和固定矩，不给首项渐近等价。第 1 项关于链的典型性另见 [CHAINS](CHAINS.md)，须结合下两篇早期文献。局部查新未见同样范围的证明，并非正式首创认定。
- [Ben-Naim、Krapivsky，cond-mat/0208072，2002](https://arxiv.org/pdf/cond-mat/0208072#page=2)，式 (6)、Fig.2 是数值分布。 [Gage Bonner，On the moments of the Ulam–Kac adder，Journal of Applied Probability，2026，DOI 10.1017/jpr.2026.10136](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7966B8510069EBDCC2A55A22AC10C3E9/S0021900226101363a.pdf/on_the_moments_of_the_ulamkac_adder.pdf#page=2)，式 (1.1) 二元递推，p.2 Conjectures 1.1、1.2，p.3 Theorem 1.1 给的是前项的正整数矩对数主阶。Kac 的一二阶主阶在 p.1 已述。切勿把这些算作本轮发现。对数中心极限是第二项。当前先以本地完整证明 C 记录，另查是否已有同结论。Ulam 的两个历史下标独立且无固定前一项的过程也不等同于此递推。

## 9　成功路与 thrifty 求值的区别

- [Wehr 2011，PDF p.9 §5](https://arxiv.org/pdf/1101.2705#page=9) 并列两项问题。一个是一般 DAG 的非确定性 thrifty 程序，另一个是 GEN 的非确定性语义增量程序。[Ia7](INTERVALS.md) 与 [Q](OPTIMAL.md) 分别对应。没有把两种模型的归约方向当成已证明的等价。
- [Komarath、Sarma，arXiv:1301.1425v2，2013-11-16，Definition 7 p.6，Proposition 11 p.8](https://arxiv.org/pdf/1301.1425#page=6) 对树规定任何输入的任一**真实接受计算**。先前有一次读与位独立条件下的结果；必查询全部点这一观察有明确先例。 [Cook、McKenzie、Wehr、Braverman、Santhanam，arXiv:1005.2642，p.10](https://arxiv.org/pdf/1005.2642#page=10) 的非确定性定义对以终态结束的计算生效，足以用于只看成功的 Ia7。[2013 更正](https://www.cs.toronto.edu/~sacook/homepage/correction_pebbles.pdf) 针对 ACM ToCT 的 Theorem 5.15，固定树高 4 的证明，未借用原稿错处。Ia3 的对数长度代价在完整树上有具体序列反例，不能把 DAG 的定理擅自移植到满二叉树。

## 10　层叠图、二入布尔编码与模型复核

- [Wehr 2011 原文](https://arxiv.org/pdf/1101.2705#page=9)，PDF 第 9 页 §5 的问题明确区分一般 DAG 的非确定性 thrifty 与 GEN 的非确定性语义增量。PDF 第 3 页 Definition 5 的确定性定义按到达状态的真实输入量化。新证使用非确定性成功路定义。再次核对 [Komarath–Sarma，arXiv:1301.1425](https://arxiv.org/pdf/1301.1425#page=6) PDF 第 6 页 Definition 7，在树上直接按任意输入的任一接受计算要求地址正确，Prop.11 是树上的先例。旧 [Cook 等 2012](https://doi.org/10.1145/2077336.2077337) 讨论树求值，勿将 St5 用于满二叉树。
- [Nordström 卵石综述](https://people.csail.mit.edu/jakobn/research/PebblingSurveyTMP.pdf#page=77) §10.1 Definition 10.3 与 Theorem 10.4，印页 77，给 Lengauer–Tarjan 1982 叠层超集中器和黑白卵石时空权衡。§5 Lemma 5.4 与 Theorem 5.5 给传递的卵石版本。本稿 St1 对任意读词，St4–10 改用二分扩展图；后者的有限定理从独立的整数计数构图，不以卵石价格为前提。显式版本沿用 [HLW 的谱界](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf#page=69)。
- 再检索英文组合，包括 nondeterministic thrifty DAG evaluation、semantic incremental GEN、Boolean dag evaluation、superpolynomial lower bound，并区分 arXiv、ECCC、作者主页。仍主要命中上述树结果和 [Wehr 主页](https://www.cs.toronto.edu/~wehr/)。未发现等价的一般 DAG 布尔受限下界或 Q 的非确定性语义版本。检索空缺不证明未发表。希望独立审稿时另查学位论文、技术报告、最新会议和早期不同命名。

## 11　布尔语义读取，文献与量词

- [Jukna 与 Razborov，ECCC TR96-037](https://eccc.weizmann.ac.il/report/1996/037/)，[Discrete Applied Mathematics 85(3) (1998), 223–238](https://www.sciencedirect.com/science/article/pii/S0166218X98000420)。逐项复核 [公开作者稿的镜像](https://citeseerx.ist.psu.edu/document?doi=1e3234f27e81dd855b9e723fa6bebaf2a3ae4017&repid=rep1&type=pdf#page=12) §§3.1–3.2、Definition 10、Theorems 11,13,14,15 及 [§4 Definition 16](https://citeseerx.ist.psu.edu/document?doi=1e3234f27e81dd855b9e723fa6bebaf2a3ae4017&repid=rep1&type=pdf#page=16)。§3 的 semantic 指对配额外错误回答有对抗与协同量词，所立定理不自动适用于这里只管实际相容接受路的模型。§4 所提 (1,+1) 非确定性与有向 1-s.r.n. 的历史问题最相近。Definition 16 甚至约束每条从源开始的相容前缀，允许环，因而 [本稿](BOOLEAN_ONCE_PAPER.md) 的廉价成功路下界若经外审成立即同时适用这些较强约束。须区别测试全分叉结点与边上的单一守卫。
- [Jukna，A nondeterministic space-time tradeoff for linear codes](https://web.vu.lt/mif/s.jukna/ftp/tradeoff-web.pdf#page=2) 作者稿 Theorem 1、Lemma 1、Claim 2。$q\ge2^{3k+10}$ 的多值域，$kn$ 次时间，$n^2$ 个矩阵格允许免费读，证明实际使用两个二项因子。方向与模型详见 分段研究（未收录）。[Beame、Jayram、Saks，JCSS 63 (2001), 542–572](https://homes.cs.washington.edu/~beame/papers/branch.pdf) 对语义、字母表和小常数要逐案对照。普通确定性、随机程序的下界不能自动转给这里的非确定性。
- [Cook、Edmonds、Medabalimi、Pitassi，ICALP 2016，36:6–12](https://drops.dagstuhl.de/storage/00lipics/lipics-vol055-icalp2016/LIPIcs.ICALP.2016.36/LIPIcs.ICALP.2016.36.pdf#page=6)。三元语义一次读，Lemma 3、4 的嵌入矩形，Lemmas 5–7 的域上低次多项式随机取值，§5 的二元单瓶颈反例。本文明确沿用其**函数构造思路**，给新的布尔分段计数和明确的全位计时、全体正例均匀及线性少量重读版本。[Edmonds、Medabalimi 与 Pitassi，CCC 2018 15:4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol102-ccc2018/LIPIcs.CCC.2018.15/LIPIcs.CCC.2018.15.pdf#page=4)、[Jukna 书的后续补记](https://web.vu.lt/mif/s.jukna/boolean/1NBPa.html) 都把布尔情形单列。按 semantic read-once、Boolean non-deterministic time length、1-s.r.n.、weakly read-once、branching programs 等关键词复查，尚未发现相同证明。不能靠检索宣告首创。
- [Gargano、Körner、Vaccaro，JCTA 68 (1994) 296–315](https://doi.org/10.1016/0097-3165(94)90108-2) 原始出版信息，[Brightwell 等文中的 Thm.13 p.8](https://www.renyi.hu/~simonyi/permcapori.pdf#page=8) 明确给有向固定类型族的 min 公式。得到 [Ca](CUT_CAPACITY.md) 的等量多切口障碍。本文另给有限证明。未以题录代替全文。
- [MFCS 2016，Shattered Sets and the Hilbert Function §3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol058-mfcs2016/LIPIcs.MFCS.2016.70/LIPIcs.MFCS.2016.70.pdf#page=8) 和 [Filmus 的 Smolensky 方法讲义](https://www.cs.toronto.edu/~yuvalf/Smolensky.pdf) 涉及布尔函数限制的多项式空间维数。维数本身早有先例。本稿只将私有证书的分布计数、相应多段应用作为待查新的独立内容。

## 12　中期复核更新

- [催化求值的版本表](CATALYTIC.md) 列 Cook–Mertz 2020、2024 及扩充版和 Henzinger–Pyne–Ragavan rev.1。另标记 TR26-044 撤回版本。未以催化带的空白空间充当普通空间。
- [F 的查新和小规模例外](F_MATCHING.md) 核 Cavalar 等 v2 Lemmas 1、2 和 STOC 2026 记录，区分坐标数、代数投影、单调深度。全文见 [F 证明](MATCHING_WIRES.md)。
- 项目内部的第一轮对读 核 GKM 2008 166–167 页的原文定义与 RELGEN 扩展。原站有时提示临时不可用，检索索引保有 26 页期刊排版原文。补核 [Bonner arXiv v2 版本说明](https://arxiv.org/abs/2303.03606) 和 [Wallner arXiv 记录](https://arxiv.org/abs/2604.18617)。问题定位以期刊正文为准。

## 中期复核补充　2026-12-22

- [Gál、Koucký、McKenzie 2008 期刊版](https://www.iro.umontreal.ca/~mckenzie/GMK2008.pdf#page=16) 印页 174 Theorem 5.4 的 $2^{\Omega(N/\log N)}$ 是非确定性**语法**增量下界。印页 166–167 Definition 3.6 的单值语义模型与本项目的 RELGEN 推广分开。[Wehr §5](https://arxiv.org/pdf/1101.2705#page=9) 两问的模型对应及后续查新见 [A](A_GEN.md)、[B](B_DAG.md)。布尔弱读一次以 [原书问题页](https://web.vu.lt/mif/s.jukna/boolean/probl16-12.pdf) 和 [补记](https://web.vu.lt/mif/s.jukna/boolean/1NBPa.html) 为准，详 [C](C_BOOLEAN.md)。
- [Bonner 期刊 PDF 第 2 页](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7966B8510069EBDCC2A55A22AC10C3E9/S0021900226101363a.pdf/on_the_moments_of_the_ulamkac_adder.pdf#page=2) 的 Conjecture 1.2 是标准正态，第 19 页涉及首过问题。[arXiv v2 式 (1.6)](https://arxiv.org/pdf/2303.03606v2#page=2) 的右侧不同。版本差异与本地推论见 [D](D_CHAINS.md)，不把首过推论当作原猜想的文字要求。
- [Wallner 期刊 §8.1](https://link.springer.com/article/10.1007/s00026-026-00816-y) 及 [预印本第 16 页](https://arxiv.org/pdf/2604.18617#page=16) 的第三问是 unrestricted compacted trees。[E](E_TREES.md) 只声称数量级，分布不由主链模型的极限替代。
- [Cavalar 等 v2](https://arxiv.org/pdf/2507.16105v2#page=3) 的向日葵定理有明确图类。[F](F_MATCHING.md) 的多输出压缩、普通图迁移及近似分类作为本地 C。[近期无歧义和催化版本](CATALYTIC.md) 仅在各自模型下引用。Hoza 的 TR26-323 作为预印本定理使用，不作为本地无条件下界的依赖。

## 13　单调深度、路径与线性代数

- [Pitassi、Robere，STOC 2018，作者版，Theorem 1.1，§7 Theorems 7.1–7.3，PDF pp.12–13](https://www.cs.toronto.edu/~toni/Papers/pr-stoc18.pdf#page=12)。明确已有将 Nullstellensatz 度提升到线性代数覆盖的定理、关系 GEN 的各域下界和**不同特征**域间的强指数分离。Theorem 7.3 以 NP 作为所构造函数的普通上界，不应把这项描述误报成同一个 L 交 mP 例子。Af 的工作目标是三角有覆盖约束下同一全函数的两个上界及深度，场间差距本身不得列为首次。Theorem 1.1 的通用充分部件条件与 Af4 单个循环八元和部件的直接秩证明需分别核验。
- [de Rezende、Meir、Nordström、Pitassi、Robere、Vinyals，ECCC TR19-186 rev.4](https://eccc.weizmann.ac.il/report/2019/186/revision/4/download/)，§1.3、Lemmas 1.4、4.2、Theorem 4.6。[KRW composition，Computational Complexity 2024，PDF p.16](https://jakobnordstrom.se/docs/publications/KRWcomposition_CompCplx.pdf#page=16) 已用二元域自逆。完整对照见 [Xr 的查新](XOR_LIFT.md)。[de Rezende、Meir、Nordström、Robere，CCC 2019](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2019.18) 及[期刊版](https://jakobnordstrom.se/docs/publications/NullstellensatzSizeDegreeTrade-offs_CompCplx.pdf) 有可逆卵石与标准卵石矛盾的对应。Os3 涉及另一个可相消的三值列移动问题，不能直接套原价格结论。
- [Cavalar、Oliveira，arXiv:2305.06821](https://arxiv.org/pdf/2305.06821#page=24)，Theorem 5.6 见前文。Af 要求严格三角拓扑及全覆盖，输入缺组时的输出另定，并非一般固定约束语言的任意实例。最近的 [Negations are powerful even in small depth](https://arxiv.org/abs/2512.19515) 和 [Sheshadri 的 span test](https://arxiv.org/pdf/2608.07611#page=5) 若给出本身超多项式单调**规模**下界，就不满足同一族的 mP 要求。未从这些结果推出任何新的一般复杂性分离。
- [Datta、Gupta，TR22-147 rev.3](https://eccc.weizmann.ac.il/report/2022/147/revision/3/download/) Theorem 1、§4，[Limaye、Mahajan、Sarma](https://www.imsc.res.in/~meena/papers/mpcvp-jl.pdf) Theorems 5.8、6.2。各自输入面、曲面定向、一般求值与数据单调电路区别列在 [Sf](SURFACE.md) 最后和 [Sf7–10](SURFACE_APPLICATIONS.md)。
- [Ajtai，Theory of Computing 1，2005，§§2–3](https://theoryofcomputing.org/articles/v001a008/v001a008.pdf#page=8)、[Beame 等，Lemmas 4.1–4.10](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=11) 的二次型、分段与记录方法见 [Sm 的对读](STEMS.md)。[Hoza 2026 记录](https://eccc.weizmann.ac.il/report/2026/323/) 和 [TR26-340 §2](https://eccc.weizmann.ac.il/report/2026/340/download/) 处理语言可无歧义识别，并未提供本地每个内部端点对的支持族界。
- 本轮联合检索 monotone size/depth、monotone NC intersection、linear equations、ternary pebbling、characteristic、small gadget lifting、thrifty nondeterministic DAG 等。查新覆盖不全。特别需要由熟悉证明复杂性与单调电路的研究者确认相同上界是否在其他名字下出现，不能单凭没有关键词命中而断言优先权。
