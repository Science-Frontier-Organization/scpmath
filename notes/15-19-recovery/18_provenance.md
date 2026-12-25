# 研究沿革、责任与公开复现说明

归属为 SCP Math。UTC 时点记录问题形成、被反例修改或复核的时间。日志不能单独证明优先权，候选定理并未全部经过外部检查。数字在各自模型和检验层级内理解。保留了早期的预期错误和修正记录。

## 1　先有的问题与推导

| 来源 | 公开材料与证据边界 |
|---|---|
| SCP Math 的原始问题 | 过去在什么条件下仍影响行为，换一组合法干预要额外知道多少，行动如何选择核验证据。未公开材料不在本库 |
| 早期工程线索 | 35 条合成反馈顺序、24 个立即分叉、9 个潜在分叉、2 个权重合流。更严格复核见 [独立参考](../11-14-methods/12b_gates.md) |
| 先前 Codex 工作 | [数学基线](../../baseline/04_revision.md) 给 R1–R6 与 P、Q 构造。基线是本地先有成果的公开版本。已剥离对非公开实现和原始档案的要求，保留数值例与早期局限 |
| 另一 OpenAI 会话 | 延伸 P、Q 得 R7 与 R8，提供 R9 的固定点充分条件。已有期望结果为核查者知晓。下文“独立”指另作证明或编程 |
| 此阶段 Codex 研究 | 从 2026-12-20 02:21:02 UTC 起。在 SCP Math 提出的任务下作新证明、程序、反例和评价。早期到当前的公开摘记见 [log.tsv](../../data/log.tsv)。该表按发布权限编辑，保留假设被拒和局部失败。封存之后的进展查 Git 和 [更新记录](../../CHANGELOG.md) |
| 外部先例 | 分层核对[第一批](../09-prior-work/09_prior_art.md)、[后续核对](../09-prior-work/09b_further.md)、[递归观察](../09-prior-work/09c_observation.md)、[接口与时间](../09-prior-work/09d_extensions.md)、[缺失访问](../09-prior-work/09e_access.md)、[R9 复杂性与同形兼容性](../09-prior-work/09f_r9_complexity.md)、[数学库](../11-14-methods/14_openai_math.md)。尚未找到相同结果不意味着原创性得到认证 |

## 2　按结果核对推导者与检验

时间为 2026-12-20 的 UTC，取相应工作日志条目的分钟，表中相近时间表示同一轮研究。代码栏列出在 `src/` 下的模块名，结果在 `data/` 下同名 JSON。旧断言的提出者按上表归属。除另有说明，拓展由本轮 Codex 给出。数值检验的计数、失败案例与参数在对应章节和数据内。

| 记录时间 | 命题与责任边界 | 对照程序或证据 |
|---|---|---|
| 02:27–03:12 | R1–6。重新证明、校验共同合法性及补长。R6 主要由成熟理论直接得到 | replicate，shocks，information，旧封存复跑 |
| 02:29–02:37 | A1–3。同向末值表的后缀记录和有限预算规范形 | shocks，blocks，离散与连续分开 |
| 02:31–02:47 | R7、R8 复核，B1–4。原参数、必要域、实比例和收缩反例分列 | blocks，contract，Separation 中的核心蕴含 |
| 02:37–02:53 | R9 加可达与接口条件。C1–4 以多区间、有限幺半群与分解树加强 | monoid，Separation.R9 |
| 02:56 | D。部分域的每个有理幂构造 | spectrum，双向构造及独立穷举 |
| 03:05 | M 的精确式是已有着色和确定性泄露的适用情形。条件正规三分与公币覆盖 | information，代表自动机与答案交叉核对 |
| 03:09 | G1–3。标准同步图，按输入编码细分的判定归约，G3 依赖列明的外部预印本 | graphs。程序仅验有限构件，不能验证不可判定 |
| 03:22 | E1–4。生产、保留、权限、来源，行动覆盖与资源匹配。基础采用既有图与拟阵定理 | evidence，decision，见 [E](../08-evidence/08_evidence.md) |
| 03:22–03:34 | F1–3。旧中层命题的绝对差被拒，改成带符号预测。两制度、全序及污染模型 | gating，flows，dose，Gates |
| 03:31–03:41 | 本地合成回放新增边界、级联与同文五人 | 公开数值方程见 surrogate |
| 03:41–03:47 | J、K。由五人可见性提出，作用对象换成已知潜在位的可重复读取 | release，burst。语义强于真实回放 |
| 04:04 | V1–2，重新评价理论问题。从识别到行动增加有效性桥 | [11](../11-14-methods/11_synthesis.md)，[11a](../11-14-methods/11a_validity.md)，非人群数据 |
| 02:25–04:07 | OpenAI 数学库。外部定理逐一比对，移植思路限于所列假设 | catalogue.py，catalogue.json，papers.json，transfer |
| 04:08–04:19 | L1–3。受 Family 122 启发。观测限于末值，另导符号剥离与曲线覆盖 | erasure，Erasure.identified |
| 04:32–04:34 | L4–6。低有理率、代数条件与稀疏档案，含计算机辅助有限闭包证明 | residue，spacing |
| 04:39、05:37–05:48 | F4–6。剂量偏序、最小拒绝证书、固定证据路径的最优核验成本 | poset，zigzag，trialcost，costcurve |
| 04:44–04:45 | R3e。恰好 k，公币与私币精度 | exact。别与至多 k 合并 |
| 04:56–05:13 | C5。路径判定和 NL 完全性 | anchors 与 monoid 比较 542 个机器预算组合 |
| 04:58–05:10 | B5。含同向全表的混合两处修订，所有宽度、比值、门限 | width。二次无理数用精确运算 |
| 05:21–05:25 | C6。极大开放邻域稀疏，多次迭代对数，使用已有有限类型图定理 | typelevels，见 [06b](../06-07-interfaces/06b_type_levels.md) |
| 05:28–05:34 | B6。同号预算、宽度、准确率和共币 | budget，Barriers 的排序与压缩核心 |
| 05:50–06:00 | E5 是已有 limit-sure 问题的适用与代价分析。E6、E7 是本轮期望时长和记忆细分 | adaptive，layers，patience |
| 06:16–06:25 | E8、E9。极小误报、初始授权、最坏切换和平均切换的区别 | noisy，assignment。数值采用有理游走与有限先验下界 |
| 06:28–06:46 | F7、F9。回写的时点反向差与长期相区。后者可用既有随机游走泛函方法 | recur。另给初等格点证明 |
| 06:30–06:46 | F8、F10、F11。混合披露、精确矩、带费用统计极限与对数因子 | slopes，analytic。构造、原对偶、积分三类检验 |
| 06:46–07:01 | 将结果回写综合评价，保留第一次修正。补形式证明 sameScan | [第 11 篇](../11-14-methods/11_synthesis.md)，Gates.sameScan |

## 3　Lean 能替这份报告承担多少

使用 [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) 和自带 Std。无 mathlib、网络依赖或预编译的本题结论。版本号由入口打印。各文件可单独执行。末尾用 `#print axioms` 查看依赖，允许标准的 propext、Classical.choice、Quot.sound。无 sorry。仅对形式化文件中的命题承担机器核验。

| 文件 | 通过的内容 | 仍由人工数学或外部证据负责 |
|---|---|---|
| [Separation](../../proofs/Separation.lean) | 整数缩放下安全域的 R7 向上与反射向下，R8 变换、投影区间及窄尾塌缩，R9 任意状态类型上的拼接读出 | 特定编码的完整实参数域、一般宽度分类及复杂性。对有限词的连续等式可由有理数共缩放与稠密性传递，严格阈值另用纸笔区间 |
| [Barriers](../../proofs/Barriers.lean) | B6 的抽象坏、好谓词单调时，双位置表有序且保留首个决定性事件的判断 | 如何以限幅器得到这些谓词、组合数计价、全部下界 |
| [Gates](../../proofs/Gates.lean) | 已给类型质量的两制度相容性和差值，单调流的投影，任意长度整数区间链定理与两种扫描等价 | 真实测量等同于潜在类型、违背人口的解释、四档最小性、偏序和统计费用 |
| [Area](../../proofs/Area.lean) | E12 的两世界有理概率无环判别图，两个单侧误差都很小时的乘积大小下界 | 计费模型、确定化、带秩多世界与分层期限推广 |
| [Erasure](../../proofs/Erasure.lean) | p=1/2 时，全掩码终值整数测试和相同推出等长编码相同 | 一般参数、模闭包计算、逆算放大、样本复杂度 |
| [GatePath](../../proofs/GatePath.lean) | H1，任意长二元路径的单输入函数可填性、相邻差分距离与重新分开次数、纯传导的邻接条件 | 运输费用、统计识别与实际权限解释 |
| [IntervalFlow](../../proofs/IntervalFlow.lean) | H2，带逐项上下限和损失区间的整数链，局部投影与前扫等价性 | 奇偶替换、局部几何与中介假设另审 |
| [Local](../../proofs/Local.lean) | 有限半群稳定性、C9 返回词、C5 关系上的两个自环点和十轨中的一次重复读出 | 整树剪裁、信息下界、判定复杂性 |
| [Hybrid](../../proofs/Hybrid.lean) | C11 混合前后文的降秩、擦除数和路径替换 | 自动机、条件验证、分解、协议与判定另证 |
| [Transport](../../proofs/Transport.lean) | C10，同一分量中任意出入点能免费接合时，指定锚点和自由锚点达到的精确费用相同 | 具体十轨图、计算复杂度和线性位数的逆向证明 |
| [TreePair](../../proofs/TreePair.lean) | R9 第二阶段，二叉树同形关系与 `R_pair` 最小不动点等价、`Q_reach` 对角化、承诺 `R_pair` 下 4 轨 `R_mark` 与 2 轨 `Q_sep` 路径坍缩、重置为 0 的贪心簇计数上界、重置为 1 反例（`k=3, N=7`）及活跃簇路径不等式（无公理或仅 `propext`, `Quot.sound`） | `NL` 空间实现、LCA 闭包与路径补标整体拼装、Ramsey 抽取 |
| [TreeGen](../../proofs/TreeGen.lean) | R9 第二阶段，候选 `GEN` 树机全状态至多 5 节点可达、`(u,V) ∈ R_pair ↔ u ∈ ⟨B⟩`、否例单标记答案表三分与至多 3 表上界，以及验证变体 `A'` 上 `R_FULL` 不动点与 `R_pair(A')=R_FULL ↔ t ∈ ⟨B⟩`（仅 `propext`, `Quot.sound`, `Classical.choice`） | `≤_fo` / `≤_m^L` 归约形式化与 `P` 上界 |
| [TreeIndex](../../proofs/TreeIndex.lean) | R9 第二阶段，抽象左脊柱 R9 读出及正例同形 `T_t/T_V` 线性编码族的规模、合法位置、精确读出与答案表单射性（仅 `propext`, `Quot.sound`, `Classical.choice`） | 公币逐问随机误差 `ε ∈ (0,1/2)` 的二元熵信息下界 |
| [Strahler](../../proofs/Strahler.lean) | R9 第三阶段，15 条核心定理：Horton–Strahler 数基础界、`ShapeCtx` 上下文重复稳定化、`monotone_const_subinterval` 鸽巢引理、`R_0/R_{k+1}` 一维分层及精确 HS 的 4 轨 `R_mark` / 2 轨 `Q_sep` 等价（无公理或仅 `propext`, `Classical.choice`, `Quot.sound`） | `NSPACE[O((k+1) log n)]` 空间实现、Immerman–Szelepcsényi、Ramsey 提取与 `≤_m^L` 归约 |
| [PairWitness](../../proofs/PairWitness.lean) | R9 第三阶段，8 条核心定理：`upairsFrom` 无序对计数、最小共同见证正反序双剪枝、`R_pair` 高度/HS `≤ s(s+1)/2-1` 与规模 `≤ 2^{s(s+1)/2}-1`、`Q_reach ≤ s-1`、`R_mark ≤ s(s+1)/2` 及脊柱模板统一阶数上界 `≤ s(s+1)/2+1`（仅 `propext`, `Classical.choice`, `Quot.sound`） | 渐近常数 $1/4$ vs $1/2$ 缺口改进与二进制截断的图灵机复杂度归约 |
| [CoprimePeriod](../../proofs/CoprimePeriod.lean) | R9 第三阶段，18 条核心定理：互素周期机 $A_{m,n}$ 之全状态 `≤5` 节点可达（L1）、共同骨架叶深度同余与 `mn ∣ h`（L2，内含自证 Bézout）、最小 HS/节点数与完全树紧性（L3）、`HS ≤ mn` 四表分类与 `≤4` 表上界（L4）、`HS ≤ mn+1` 线性 `INDEX` 编码与单射答案表（L5）（无公理或仅 `propext`, `Classical.choice`, `Quot.sound`） | 公币随机误差熵界与 L6 对一般 $s$ 的奇偶拼接推论 |
| [SacMagma](../../proofs/SacMagma.lean) | R9 第三阶段修复，9 条核心定理：修复 `4aa960d` 中 `check_sac_magma` 之 OR 门误编；证明 `(sel_g, tag_g, wire_g)` 全定义单值原群编码的可靠性、完备性与 HS 界 `≤ andDepth+1`、语义等价、抬升 `+2`、脊柱 `+3` 及原四输入电路反例核验（仅 `propext`, `Classical.choice`, `Quot.sound`） | `FL` 对数空间转换器机器级形式化 |
| [BoundedWitness](../../proofs/BoundedWitness.lean) | R9 第四阶段，13 条核心定理：Pascal 累和与极值树、`leaves ≤ P(height, HS)`、保 `HS` 无序对正反序剪枝上界、自证 Bézout 互素引理、`CoprimePascal(m,n,k)` 状态数/深度同余/叶数节点数下界及 `pascalTree` 精确达标（仅 `propext`, `Classical.choice`, `Quot.sound`） | `k` 渐近估算与共享 DAG 节点表 `L` 验证器机器级形式化 |
| [LayeredMagma](../../proofs/LayeredMagma.lean) | R9 第四阶段，12 条核心定理：`liftShape_hs`、`r9_spine_hs_bound`、无界扇入 `AC` 左梳原群等价与 `HS ≤ andDepth+1`、分层守卫图 `STCON` 原群等价与 `HS ≤ layer+1`、深度 `H` 扇入 2 布尔子电路无栈有限 DFS 图等价与唯一输出（仅 `propext`, `Classical.choice`, `Quot.sound`） | `FL` `(t,g)`-副本分层、`PadState` 填充、`NL = coNL` 编码及 `NC²` 图灵机级归约 |
| [Phase4Repair](../../proofs/Phase4Repair.lean) | R9 第四阶段专项修复及 `5abb49a` 复核修订，**25 条**核心定理：`PadState` 可达死状态填充与 `AlphaPad` 字母表填充；5 状态二元反例 `A_first1` / `A_ge1`；纯 `FL` `(t,g)`-副本严格分层 `copyLayer_correct`；以及 3 节点樱桃 `liftGenTree`、`allVTree_liftShape_evalU`、`magma_to_pad_rpair`（`R_{B+2}`）、`padEncodeTree`（`HS ≤ B+3` 精确读出与单射）与端到端 **`magma_to_pad_index_family`**（无公理或仅 `propext`, `Classical.choice`, `Quot.sound`） | 图灵机级 `FL` 转换器、`IS` 归约及 `A_ge1` 随机误差二分+Fano 界 |
| [CoprimeTriple](../../proofs/CoprimeTriple.lean) | R9 第五阶段，**10 条**核心定理：三互素周期机 $A_{\mathrm{EQ}}/A_{\mathrm{GT}}$ 全状态 `≤7` 节点可达、路径同余 $m_1 m_2 m_3 \mid h$、精确最小 HS 与节点数、低阶全局表数上界（`A_EQ ≤ 4`, `A_GT ≤ 5`）、高阶 `EQ`/`GT` 精确读出矩阵与无线性模板（仅 `propext`, `Classical.choice`, `Quot.sound`） | 公币 Fano 熵下界与一般 $s$ 填充之渐近算术 |
| [TripleWitness](../../proofs/TripleWitness.lean) | R9 第五阶段，**8 条**核心定理：$S_3$ 无序三元组计数 $\binom{s+2}{3}$、最小见证 $S_3$ 置换剪枝、$R_{\mathrm{triple}}$ / $R_{\mathrm{mark3}}$ 阶界与 7 轨 `Type 1` 模板统一阶上界 $\binom{s+2}{3}+1$（仅 `propext`, `Classical.choice`, `Quot.sound`） | 常数因子 $1/27$ vs $1/6$ 缺口分析 |
| [Type1TreeIDA](../../proofs/Type1TreeIDA.lean) | R9 第五阶段，**7 条**核心定理：5 状态分层表 `G5Layer` 精确充要性、7 轨 `Type 1` 模板 HS/规模/预算/两两区分性（$\Omega(\log N)$）与 `Type 3` 精确上三角 `GT` 读出矩阵（仅 `propext`, `Classical.choice`, `Quot.sound`） | MSO 翻译（*TheoretiCS* 2026 Thm 2.15）、Ramsey 对齐与复杂性类归约 |
| [FixedBinTrie](../../proofs/FixedBinTrie.lean) | R9 第五阶段，**6 条**核心定理：固定二元字母表 $\Sigma_X=\{0,1\}$ 双字典树机 `A_bin` 之精确 HS 界、任意预算全局可靠性与 `HS = D.hs + 2` 线性 `INDEX` 完备性（无公理或仅 `propext`, `Classical.choice`, `Quot.sound`） | `FL` 转换器与 $\gamma$ 取整算术 |
| [CanonicalTreeRep](../../proofs/CanonicalTreeRep.lean) | R9 第五阶段，**7 条**核心定理：`cmpTree` 全序、GPT 命题 A 之规范最小代表存在唯一性与公共查询分离、有限变换幺半群幂等幂 $r=s!$、GPT 命题 B 之 $(2d+1)$ 块切割与 T5.9 之 $(4d+4)$ 块相邻空白对切割（仅 `propext`, `Classical.choice`, `Quot.sound`） | 规范代表正则自动机确定化/裁剪与 *TheoretiCS* 2026 Thm 2.8/2.15 |
| [MultiMarkTemplate](../../proofs/MultiMarkTemplate.lean) | R9 第五阶段，**5 条**核心定理：`hs_le_unmarked_plus_marks`、`G1Layer`/`G4Layer` 精确充要性、分摊预算 8 轨 `INDEX` 充分性与双侧（$O(s^2+c)$ 与预算无关 $O(s^4)$）`G4` HS 截断定理（仅 `propext`, `Classical.choice`, `Quot.sound`） | Knuth 广义 Dijkstra 与固定 $k$ Pascal 预算截断之机器级 `NL`/`P` 实现 |

本文没有把通过若干例子、Lean 文件中较弱的抽象蕴含或精确有限枚举，说成整套报告已经过机器验证。传统数学引理的依赖和竞争解释仍须看对应正文。

## 4　追加研究的记录

| 时间 UTC | 推导者与问题 | 对照与状态 |
|---|---|---|
| 07:11–07:17 | 本轮 Codex，F12。允许极低概率人群，去掉共同正下界，给分布上包络与统一多项式 | [tailrisk](../../src/tailrisk.py)。见 [F12](../10-observation/10k_tails.md) |
| 07:13–07:25 | 本轮 Codex，F13、F13b。按同一类型重试，推广到任意首次到达时间。撤回随机预算下“必有偏”的工作猜测 | [retry](../../src/retry.py)。无偏性有 Glynn 与 Heidelberger 的直接先例，方差恒等式与非渐近界另证。225 个精确方差测试 |
| 07:20–07:27 | 本轮 Codex，F14。稳定试验加个人上限，双预算下的截断深度和精度 | [tailrisk](../../data/tailrisk.json)。732 个核值、561 次估计恒等式、18 对匹配分布。末段最初误设次数上限，有失败记录和更正 |
| 07:21–07:31 | 本轮 Codex，F15。有限表的严格正概率与零点判别。矩阵条件为已有数学 | [arrivals](../../src/arrivals.py)。1,620 个有效真值、432 次轮数检验、1,316 个粗网格表 |
| 07:31–07:39 | 本轮 Codex，F16–17。相同限制下检测 π=0 和估计 π 各自的极限 | [capacity](../../src/capacity.py)。36 项自适应最优信息对照，动态规划累计 16,452 个缓存状态，12 对有理插值，152 个分层构造 |
| 07:39 起 | 本轮继续查新与再评价 | [09c 第四、五节](../09-prior-work/09c_observation.md)，[公开版中层命题](../11-14-methods/11_synthesis.md)。无社会样本。后续改证与校验时间见日志 |

### 追加复核后的新记录

| 时间 UTC | 推导者与问题 | 对照与状态 |
|---|---|---|
| 07:51–07:58 | 本轮 Codex，B7。指定位于原词中哪一处更早，改变活跃区和无理临界波动 | [order](../../src/order.py)，265,268 次重放，保留首版切点的反例 |
| 08:02–08:08 | 本轮 Codex，C7。标记压缩为外部先例，五类位数与证明为本轮 | [onepoint](../../src/onepoint.py)，55,463 行证书展开 |
| 08:14–08:24 | 本轮 Codex，C8。由一位置推广的尝试得到两个端点反例，随 k、ε 的紧阶 | [intervals](../../src/intervals.py)，119,866 项表中算术、重叠筛选与条件后缀检验 |
| 08:27–08:38 | 本轮 Codex，E10。全尾部、分位、各次矩、指数费用与精确有限计划 | [latency](../../src/latency.py)，有理数线性规划原对偶证书，保留指数费用端点猜测的反例 |
| 08:29–08:48 | 本轮 Codex，E11。尾尺度、随机计时与状态数 | [weibull](../../src/weibull.py)，672 份日程，144 条世界分布 |
| 08:38–08:48、09:00 | 本轮 Codex，E12。有限截止的均匀化与带秩体积、指数尾计数器。二元面积界另作形式证明 | [deadline](../../src/deadline.py) 的两种判定及 [Area.area](../../proofs/Area.lean) |
| 08:49–08:54 | 本轮 Codex，E13。结合 E10 和 E12，按分层的高置信期限判定最优状态数 | [stages](../../src/stages.py)，35 个指定例，7,000 项随机核对。三级构造初版失败已更正 |
| 08:54–08:59 | 本轮继续文献核查 | [09d](../09-prior-work/09d_extensions.md)。再次读取 openai/math 最新可见提交，仍为基线所列版本 |
| 09:01 | 本轮 Codex，E12 的两世界面积下界通过形式化 | [Area](../../proofs/Area.lean) |
| 09:03–09:14 | 本轮 Codex，GATE、先验预测与分层结果 | [精确对照](../../src/gatecalc.py)。只公开数值处理，不公开引擎与实验桥接器 |
| 09:07–09:27 | 本轮 Codex，F18–20。机会净效应、三档检验、事后选取制度范围的条件存储 | [opportunity](../../src/opportunity.py)，[ownership](../../src/ownership.py) |
| 09:27–09:42 | 本轮 Codex，给 C5 补显式运行界，C9 改用 Green 关系给第二证明、增长预算与最坏机族 | [paths](../../src/paths.py)，[levels](../../src/levels.py)，[maxchain](../../src/maxchain.py)，[形式证明](../../proofs/Local.lean) |
| 09:44–09:45 | 本轮 Codex，对逐问和整体测量的 F21 提出候选 | 在首份封存时尚未完成证明和程序，不列入该版已证结果 |
| 09:45 起 | 单独准备公开归档。先冻结，再从结果和公开材料构建版本 | [surrogate](../../src/surrogate.py) 在公开导出时新增，重新构建全部 984 个合成数值实例 |
| 10:01–10:13 | 本轮 Codex，F21 完整证明、程序和归属。候选从单点集合扩到连续区间并 | [sampling](../../src/sampling.py)，[查新与竞争解释](../09-prior-work/09e_access.md) |
| 10:14–10:20 | 本轮 Codex 从旧表计数得到 B8。旋转词及三参数复合有先例 | [逐高度公式与步长分界](../01-04-history/02b_segments.md)，[segments](../../src/segments.py) |
| 10:22–10:27 | 本轮 Codex，F22，把事后提问从固定范围推进到依赖报告的选择。通用依赖界采用已有信息理论 | [预算与上下界](../10-observation/10u_selection.md)，[selection](../../src/selection.py) |
| 10:27–10:32 | 本轮 Codex，F23，增加得知问题后的独立取证预算。两阶段均允许自适应 | [双预算](../10-observation/10v_reopen.md)，[reopen](../../src/reopen.py) |
| 10:32–10:43 | 本轮 Codex，F24，将挑题与重开证据的费用一起计算。序贯检验设想由少量独立位置核对替代 | [预算域](../10-observation/10w_jointaudit.md)，[jointaudit](../../src/jointaudit.py) |
| 10:44–10:53 | 本轮 Codex，H1，从第九问形成的间接规则作用检验 | [判据与先例](19_path.md)，[mediation](../../src/mediation.py)，[形式化](../../proofs/GatePath.lean) |
| 10:53–11:00 | 本轮 Codex，H2，先分配共同前驱，再改用 3×3 偶校验，查到已有局部几何定理，归属修正 | [传导区间](19b_adjacent.md)，[adjacent](../../src/adjacent.py)，[形式化](../../proofs/IntervalFlow.lean) |
| 11:01–11:11 | 本轮 Codex，H3，先得球体积界，再以满射切片改进到所有维度的精确恒等式 | [缺一列](19c_missing.md)，[missingpath](../../src/missingpath.py) |
| 11:12–11:18 | 本轮 Codex，第四次修正与独立预测检验设计，无人群资料 | [九问重评](../11-14-methods/11b_reappraisal.md)，[检验](../11-14-methods/13b_protocol.md)，[程序](../../src/protocol.py) |
| 11:25–11:36 | 本轮 Codex，C10，按背景强分量共享区间费用，以单条代表边限制全局模板长度 | [降阶与反例](../05-automata/05d_background.md)，[程序](../../src/background.py)，[形式化](../../proofs/Transport.lean) |
| 11:38–12:02 | 本轮 Codex，C11，从字典序的方向差异出发，用主理想下降界定可恢复的行，再用分解森林推广到整词 | [稠密随机判定](../05-automata/05e_dense.md)，[代数](../../src/dense.py)，[路径](../../src/densecheck.py)，[恢复](../../src/hybrid.py)，[形式化](../../proofs/Hybrid.lean) |
| 12:05 UTC 暂停 | 本轮 Codex，结束推导，记录 C12 未证设想、失败路径与证据分级。交付后停留在暂停状态 | [未完成](../05-automata/05f_unfinished.md)，[交接](../../RESEARCH_HANDOFF.md)，[总报告](../../FINAL_REPORT.md) |
| 2026-12-21 | 独立 AI 辅助后续研究（第一阶段），R9 与 P vs NL：复核 C5/C10/C11 并加强至一阶等价；证树历史 R9_tree(1) 二分与 P 完全、精确零误差 R6_det,const 9 轨 NL 完全、R6_det 属 PSPACE 及单调/无序分离。未解决一般 P vs NL | [05g](../05-automata/05g_p_vs_nl.md)（提交 `58dd1e3`）。初稿仅手写数学证明与文献查新，部分缺陷见下行第二阶段修订 |
| 2026-12-21 | 独立 AI 辅助后续研究（第二阶段）与归档发布：同形兼容性 `R_pair`、常数规模可达性下的 P 完全性、承诺 `R_pair` 的 NL/P 复杂度分解，及 [05g](../05-automata/05g_p_vs_nl.md) 四项修订（重置为 0 簇计数、活跃簇路径界、`d≥2` 降级猜想、定理 5 与路线 D 障碍边界勘误） | [05h](../05-automata/05h_tree_pair.md)，[09f](../09-prior-work/09f_r9_complexity.md)，[总报告](../../FINAL_REPORT.md)，[交接单](../../RESEARCH_HANDOFF.md)，[TreePair](../../proofs/TreePair.lean)，[TreeGen](../../proofs/TreeGen.lean)，[TreeIndex](../../proofs/TreeIndex.lean)（Lean 4.19.0 Std 全 13 份通过，无 `sorryAx`）；归档重跑基线 6 组与全部 67 个 Python 模块；小规模树穷举为会话内临时内存脚本 |
| 2026-12-21 | 独立 AI 辅助后续研究（第三阶段）与归档发布：Horton–Strahler 分支复杂度分层与 H1–H4（`k=0` 常数、固定 `k≥1` `NL`-complete 且 `≤3` 节点见证、可变一元/二进制 `k` `P`-complete 且 `≤5` 节点见证、$k=O(\log^c n)$ 插值）、无序对剪枝上界及互素周期同步 $A_{m,n}$ 之 L1–L6、$K(s)=\Theta(s^2)$ 与 $W_{\mathrm{pair}}(s)=2^{\Theta(s^2)}$。未解决一般 `P vs NL` | [05i](../05-automata/05i_strahler.md)，[05j](../05-automata/05j_pair_witness.md)，[09f](../09-prior-work/09f_r9_complexity.md)，[strahler.py](../../src/strahler.py)，[strahler.json](../../data/strahler.json)，[Strahler](../../proofs/Strahler.lean)，[PairWitness](../../proofs/PairWitness.lean)，[CoprimePeriod](../../proofs/CoprimePeriod.lean)（提交 `4aa960d`；其中 `check_sac_magma` OR 门误编见下行修复） |
| 2026-12-21 | 独立审查修复（针对 `4aa960d`）：复现 `B={'x0'}` 反例并修复 `check_sac_magma` 为全定义单值 `(sel_g, tag_g, wire_g)` 原群编码；新增 `SacMagma.lean`（9 条定理）及 16 赋值穷举/边界/80 随机电路/`STCON→A_G`/`tight3`/鸽巢紧性扩审；修正 `05i` 两处笔误与 `05j` L6 偶数 `s` 证明。`SAC^c`-hardness、`LOGCFL`-hardness、H1–H4 与渐近紧界全部保留 | [SacMagma](../../proofs/SacMagma.lean)，[strahler.py](../../src/strahler.py)，[strahler.json](../../data/strahler.json)，[05i](../05-automata/05i_strahler.md)，[05j](../05-automata/05j_pair_witness.md)，[09f](../09-prior-work/09f_r9_complexity.md)（Lean 4.19.0 Std 全 17 份通过，无 `sorryAx`；基线 6 组与全部 68 个 Python 模块重跑通过） |
| 2026-12-22 | 独立 AI 辅助后续研究（第四阶段）与归档发布：`LOGCFL` 边界、`AC^c`/`NC^{c+1}`-hardness（任意固定 $\gamma>0$ 下 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor\gamma\log_2 n\rfloor)$ 为 `NC²`-hard 且 `NL-Depth(O(log n))`-complete）、`∈ LOGCFL ⟹ NC²=AC¹=LOGCFL` 条件反驳、Bienvenu et al. (2017) 完整正文五问审查、$W(s,k)$ 精确 Pascal 紧界与 `CoprimePascal(m,n,k)`（固定 $k$ 达 $\Theta_k(s^{2k})$、对数 $k$ 达 $\log_2 W=(2c\pm o(1))\log_2^2 s$）及共享 DAG 压缩分离。未解决一般 `P vs NL` | [05k](../05-automata/05k_logcfl_boundary.md)，[05l](../05-automata/05l_bounded_witness.md)，[09f](../09-prior-work/09f_r9_complexity.md)，[bounded_witness.py](../../src/bounded_witness.py)，[bounded_witness.json](../../data/bounded_witness.json)，[BoundedWitness](../../proofs/BoundedWitness.lean)，[LayeredMagma](../../proofs/LayeredMagma.lean)（提交 `fc30f00`，其中漏洞 A/B/C 见下行修复） |
| 2026-12-22 | 独立审查修复（针对 `fc30f00`）：修复漏洞 A/B/C、对齐 `AC^c[NL]` 并收紧 `W(s,k)` 次阶项至 $s=2^{100}$ | [05m](../05-automata/05m_phase4_repair.md)，[Phase4Repair](../../proofs/Phase4Repair.lean)（提交 `5abb49a`，其中 `liftShape` 5 节点误用与六项表述瑕疵见下行复核修订） |
| 2026-12-22 | 独立复核修订（针对 `5abb49a`）：修正 `LayeredMagma.lean` 与 `Phase4Repair.lean` 中 `liftShape .leaf` 为 3 节点樱桃；补全端到端 `magma_to_pad_index_family`（`R_{B+2}` 与 5 节点 `W` 底座 `HS ≤ B+3`，增至 25 条定理）；修正 DFS 精确上界 `3(3^{H+1}-1)/2`、`U ≤ s²`、`CoprimePascal` 字母表 `(m+n)(k+1)+1`、`A_ge1` `q<ℓ` 索引、纯整数 `d₀` 参数及漏洞 C 表述；新增独立全状态对填充 DP 与全部复核回归测试 | [05m](../05-automata/05m_phase4_repair.md)，[05k](../05-automata/05k_logcfl_boundary.md)，[05l](../05-automata/05l_bounded_witness.md)，[LayeredMagma](../../proofs/LayeredMagma.lean)，[Phase4Repair](../../proofs/Phase4Repair.lean)，[bounded_witness.py](../../src/bounded_witness.py)，[bounded_witness.json](../../data/bounded_witness.json)（提交 `23e13c0`，Lean 4.19.0 Std 全 20 份通过，无 `sorryAx`；基线 6 组与全部 69 个 Python 模块重跑通过） |
| 2026-12-22 | 独立 AI 辅助后续研究（第五阶段 Phase 5A/5B）及外部 GPT Q5.4 独立复核与扩展：逐页核验 *TheoretiCS* 2026 正式 60 页 PDF；建立精确零误差三分性（T5.1）、`R6_{tree,const}(1,k)` 7 轨 `Type 1` 与全谱系复杂度（T5.2）、$K_{\mathrm{const}}^{\mathrm{det}}(s)=\Theta(s^3)$ vs $K_{\mathrm{lin}}(s)=\Theta(s^2)$（T5.3，修复 `A_EQ` `eval_0=D` 营救并拆分随机三次上界）、5 行 Fano `GT` 紧界（T5.4）、`AC(k(n))[NL]` 与催化空间边界（T5.5）及固定二元字母表 `A_bin`（T5.6）；**独立复核外部 GPT 提出之 Q5.4 规范最小历史代表证明（命题 A/B/C，保留原始归属）并扩展 T5.8（独立于预算之 $O(s^4)$ `G4` 截断与二进制 $d$ 复杂度分类）与 T5.9（任意 $d\ge 1$ 7 轨 `Type 1` 刻画）**；完成方向 A（Q5.1 950 对精确 TD）与方向 C（Mantel 障碍与 4 态 `HS=5` 见证）探索 | [05n](../05-automata/05n_trichotomy_r6_const.md)，[05o](../05-automata/05o_multimark_fixed_d.md)，[09f](../09-prior-work/09f_r9_complexity.md)，[trichotomy.py](../../src/trichotomy.py)，[trichotomy.json](../../data/trichotomy.json)，[CoprimeTriple](../../proofs/CoprimeTriple.lean)，[TripleWitness](../../proofs/TripleWitness.lean)，[Type1TreeIDA](../../proofs/Type1TreeIDA.lean)，[FixedBinTrie](../../proofs/FixedBinTrie.lean)，[CanonicalTreeRep](../../proofs/CanonicalTreeRep.lean)，[MultiMarkTemplate](../../proofs/MultiMarkTemplate.lean)（Lean 4.19.0 Std 全 26 份通过，零警告、零 `sorryAx`；基线 6 组与全部 70 个 Python 模块重跑通过） |

## 5　复现与边界

完整指令见 [README](../../README.md)。主线基线环境为 CPython 3.12.16 与 Lean 4.19.0 Std；2026-12-22 第五阶段本地归档亦在 CPython 3.14.6 与 Lean 4.19.0 Std 下完整重跑基线 6 组、全部 70 个 Python 主实验模块与全部 26 份 Lean 源码。AI 贡献声明：2026-12-20 主线由 Codex 参与；外部独立模型（GPT）在第五阶段提供了 `SCPmath-Phase5A-Q54.md` 中固定 $d\ge 1$ 规范最小历史代表法（命题 A/B/C）的原始证明思路；2026-12-21–2026-12-22 第一至五阶段研究（独立推导、对抗复核、理论扩展、Lean 形式化、查新与归档撰写）由独立 AI 辅助流程在 SCP Math 设定的研究目标与授权下完成；尚无外部人类专家或机构对证明完成独立审定。公开版可核验数学、数值及论文定位表。参考数据来自人为构造，按方案和数值全部重建。部分分支取已知的固定分数，以布尔条件表示回读，不能用此检验真实存储。数值与本地离线集成试验吻合，外部读者不需访问非公开工程。

[论文核查程序](../../src/catalogue.py) 默认只读本地缓存。若要重做公共来源核查，给它一个新建的专用缓存路径，例如 `python -I -B -X utf8 src/catalogue.py CACHE --fetch --scope focus`。只有显式传入 `--fetch` 才会从原发布者下载。请按其各自条款使用，缓存不属于本库。公开书目只给可复核定位和独立分析，没有上传论文。