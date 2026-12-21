# 补充查新　R9 复杂性相变、同形兼容性、Strahler 分层与障碍文献

检索与复核截面为 2026-12-21 UTC。沿用[主表](09_prior_art.md)相同的 A–D 覆盖口径：A 表示已有同一定理、公式或经典等价表述；B 表示已有一般定理加短特化、编码或标准组合即可得到；C 表示已有相关方法，但仍需实质构造、判据或证明；D 仅表示在本次检索范围内未找到直接覆盖，**不等于全球首创**。本文件统一收束 [05g_p_vs_nl.md](05g_p_vs_nl.md)（第一阶段）、[05h_tree_pair.md](05h_tree_pair.md)（第二阶段）与 [05i_strahler.md](05i_strahler.md) / [05j_pair_witness.md](05j_pair_witness.md)（第三阶段）的外部文献与原创性审查记录，**尚无外部同行审定**。

## 1　外部核心先例与相关仓库对照

| 领域 | 文献 / 仓库定位 | 迁移关系与严格边界 |
|---|---|---|
| 原群生成与 $\mathrm{P}$-完全性 | Jones & Laaser (1977), *Complete problems for deterministic polynomial time*, TCS 3(1): 105–117 | $\mathrm{GEN}$ 在 $\le_m^L$ 与 $\le_{\mathrm{fo}}$ 下为 $\mathrm{P}$-complete（A），直接支撑 `05g` 定理 2(4) 与 `05h` 引理 E |
| 结合 vs 非结合代数分支程序 | Barrington & McKenzie (1991), *Oracle branching programs and Logspace versus P*, I&C 95(1): 96–115 | 区分结合半群成员性（$\mathrm{NL}$-complete）与非结合原群生成（$\mathrm{P}$-complete）的经典范式（A/B），与 $\mathrm{R9}_{\mathrm{word}}$ vs $\mathrm{R9}_{\mathrm{tree}}(1)$ 相变同源 |
| 树自动机基本判定与乘积工具 | Veanes (1997), *On Computational Complexity of Basic Decision Problems of Finite Tree Automata*, Uppsala TR 133；Comon et al., *Tree Automata Techniques and Applications (TATA)* | 自底向上树自动机非空性 $\mathrm{P}$-complete、多机交非空性 $\mathrm{EXPTIME}$-complete 及乘积配对构造（A/B），但不直接刻画离线单标记通信摘要空间与常数可达性下的 $R_{\mathrm{pair}}$ 分解 |
| 自动机歧义度与正则增长率 | Weber & Seidl (1991)；Allauzen, Mohri & Rastogi (2008)；Gawrychowski, Krieger, Rampersad & Shallit (2010), IJFCS 21(4) | IDA 与乘积 SCC 判据（A/B）支撑 `05g` 定理 3 必要性；NFA 指数增长率属 $\mathrm{NL}$ 直接排除 `05g` 反例 3 |
| 树分解森林 | Colcombet (2007), *A combinatorial theorem for trees*, ICALP 2007；Bojańczyk (2009) | 作为树版 C11 与固定 $d\ge 2$ 跨簇耦合猜想的潜在工具（尚未建立归约） |
| 无序描述复杂性与树同构 | Etessami & Immerman (1995/2000), *Tree Canonization and Transitive Closure*, LICS 1995 / I&C 163(1)；Lindell (1992)（有序树同构属 $\mathrm{L}$） | 有界度无序树同构 $\notin \mathrm{FO}(\mathrm{TC}+\mathrm{C})$ 直接支撑 `05g` 定理 5(2)；有序算法界定该无序分离绝不外推至一般 $\le_m^L$ |
| 单调电路深度下界 | Karchmer & Wigderson (1990)；Raz & McKenzie (1999), *Separation of the Monotone NC Hierarchy*, Combinatorica 19(3): 403–435 | 直接支撑 `05g` 定理 5(1) 对全定义语法谓词 $\mathrm{Template}_{\mathrm{R9}}$ 的单调 $\mathrm{NC}$ 非 $\mathrm{P}$-完全分离；不外推至非单调归约 |
| 复杂性障碍文献 | Ruzzo, Simon & Tompa (1984)；Wilson (1988)；Razborov & Rudich (1997)；Naor & Reingold (1997)；Aaronson & Wigderson (2009)；Impagliazzo, Kabanets & Kolokolova (2009) | 按 `05g` 勘误后的路线 D 严格区分：RST 确定性预言机带模型（排除相对化技巧）、自然证明（仅限非一致下界）与代数化（须指定具体空间代数预言机模型） |
| 时间-空间模拟进展 | Cook & Mertz (STOC 2024), *Tree Evaluation is in Space $O(\log n\cdot \log\log n)$*；Ryan Williams (STOC 2025), *Simulating Time With Square-Root Space* | 仅作长期路线 C 评估；二者距 $O(\log n)$ 非确定性空间仍存在本质鸿沟，无直接归约桥梁 |
| 描述复杂性 Lean 4 库 | `PierreSenellart/descriptive-complexity` — Senellart & Gnatenko (2026), *Descriptive Complexity in Lean: Completeness by First-Order Reductions*, [arXiv:2609.18261](https://arxiv.org/abs/2609.18261) | 提供基于一阶解释的 $\mathrm{FO}(\mathrm{TC})$ / $\mathrm{FO}(\mathrm{LFP})$ 形式化框架，具较高后续迁移价值（`05g` 命题 P4），但本阶段尚未接入 |
| `openai/math` 固定版本 | 提交 `25d68c071b4859f800ddbe07a3d51f37830104d2`（详见[第 14 篇](14_openai_math.md)）：F129、F134、F379 及预印本 *Exact Derandomization of Logarithmic Space*（2026-09-23，仍待学界完整审定） | $\mathrm{L}=\mathrm{RL}=\mathrm{BPL}$ 即便成立仅消除对数空间随机性，与 $\mathrm{P}$ vs $\mathrm{NL}$ 逻辑独立；F129/F134/F379 亦无直接归约至 $\mathrm{P}$ vs $\mathrm{NL}$ |
| `anthropics/formal-math` | `vp-vnp/`、`eth/`、`3sum-apsp/`、`lattices/` | 面向算术电路、细粒度时间与格问题，未见可迁移至布尔 $\mathrm{P}$ vs $\mathrm{NL}$ 的定理 |
| Horton–Strahler 数与寄存器函数 | Ershov (1958), *On Programming of Arithmetic Operations*, CACM 1(8): 3–6；Flajolet, Raoult & Vuillemin (1979), *The Number of Registers Required for Evaluating Arithmetic Expressions*, TCS 9(1): 99–125 | Strahler 数 / 寄存器函数定义及 $2^{\mathrm{HS}+1}\le |S|+1$ 为经典结果（A）；`Strahler.lean` 对其及单洞上下文重复稳定化作了独立机械化 |
| 树求值、卵石博弈与寄存器复杂度 | Paterson & Hewitt (1970), *Comparative Schematology*, Record of the Project MAC Conference on Concurrent Systems and Parallel Computation, pp. 119–127 | 区分二叉树求值的最小寄存器数（Strahler/pebbling）与时间复杂度（A），支撑 `05i` 中“分支阶数下界 $\not\Rightarrow$ 时间下界”的严格警示 |
| Strahler 数计算复杂度（DAG / TSLP） | Ganardi & Lohrey, *On the Complexity of Computing Strahler Numbers* | 证明 DAG/TSLP 压缩树上精确 Strahler 数判定为 $\mathrm{P}$-complete，固定 $k\ge 2$ 时 TSLP 上 $\mathrm{st}(t)\ge k$ 为 $\mathrm{NL}$-complete、DAG 上固定 $k\ge 3$ 为 $\mathrm{L}$-complete（A/B）；与 `05i` §5.2 对压缩见证求值 vs 局部标注验证的复杂度区分高度契合 |
| Strahler 数与不动点牛顿迭代 | Esparza, Kiefer & Luttenberger (2010), *Newtonian Program Analysis*, JACM 57(6): Art. 33；Esparza, Luttenberger & Schlund (2014), *A Brief History of Strahler Numbers*, LATA 2014, LNCS 8370: 1–13 | 以 Strahler 数分层刻画上下文无关方程最小不动点及牛顿迭代轮次（A/B）；`05i` §2 将该思想迁移至同形树对 $R_k$ 二维关系的一维闭包与 4/2/8 轨搜索 |
| 上下文无关推导维数与有界指数 | Salomaa (1969), *On the Index of a Context-Free Grammar and Language*, I&C 14(5): 474–477；Gruska (1971), *A Few Remarks on the Index of Context-Free Grammars and Languages*, I&C 19(3): 216–223 | 文法 index / derivation dimension 与受限分支阶数同源（A/B），但不直接刻画全定义树自动机的离线单标记通信摘要与 $R_{\mathrm{pair}}$ 最小见证 |
| 半无界电路 $\mathrm{SAC}^c$ 与 $\mathrm{LOGCFL}$ | Ruzzo (1980), *Tree-size Bounded Alternation*, JCSS 21(2): 218–235；Venkateswaran (1991), *Properties that Characterize LOGCFL*, JCSS 43(2): 380–404；Borodin, Cook, Dymond, Ruzzo & Tompa (1989) | 定义 $\mathrm{LOGCFL}=\mathrm{SAC}^1$ 并证其对补封闭（A/B），直接支撑 `05i` §5.1 的 $k=O(\log^c n)$ 插值下界与开放问题 Q3.1 |

## 2　三阶段逐项原创性与覆盖边界总表

| 命题 / 成果 | 所在文档 | 档位 | 覆盖与差额说明 |
|---|---|---|---|
| 核心 R9 证明独立复核与 $\mathrm{R9}\equiv_{\mathrm{fo}}\mathrm{STCON}$ | [05g](05g_p_vs_nl.md) 定理 1 | **B** | 基于仓库 C5/C10/C11 与标准二进制编码、一阶串联图技巧的加强与独立核验 |
| $\mathrm{R9}_{\mathrm{tree}}(1)$ 脊柱模板二分性与 $\mathrm{P}$-完全性（不含固定 $d\ge 2$ 猜想） | [05g](05g_p_vs_nl.md) 定理 2 | **C/D** | 树自动机非空性/`GEN` 为 A，顶树簇划分为 A/B；全定义二叉树自动机单标记离线摘要空间线性阶等价于单洞脊柱模板之完整逆向证明、$(R_{\mathrm{pair}},R_{\mathrm{mark}})$ 不动点-8 轨分解及与 $\mathrm{R9}_{\mathrm{word}}$ 的精确相变未在检索中见同一覆盖 |
| $\mathrm{R6}_{\mathrm{det,const}}$ 9 轨刻画与 $\mathrm{NL}$-完全性 | [05g](05g_p_vs_nl.md) 定理 3 | **C/D** | 依托 Weber–Seidl IDA 与 C5 `anchors`（B）；三倍超级块吸收构造及从 $2^{O(s^2)}$ 确定化压至 9 轨 $\mathrm{NL}$-complete 属实质降阶，未见现成同一定理 |
| $\mathrm{R6}_{\mathrm{det}}\in\mathrm{PSPACE}$ 及 12 轨带交换充分条件 | [05g](05g_p_vs_nl.md) 定理 4 | **C** | 利用配对关系 NFA 全域性与有限半群 Suschkewitsch 核（A/B），较双确定化实现超指数空间改进并定位张量积-和乐缺口 |
| 单调 $\mathrm{NC}$ 与无序 $\mathrm{FO}(\mathrm{TC}+\mathrm{C})$ 下非 $\mathrm{P}$-完全 | [05g](05g_p_vs_nl.md) 定理 5 | **B/C** | 核心下界直接引用 Raz–McKenzie (1999) 与 Etessami–Immerman (1995/2000)（A/B）；常数纤维分选子集匹配原群归约与移植至 $\mathrm{R9}_{\mathrm{word}}$ vs $\mathrm{R9}_{\mathrm{tree}}(1)$ 属具体构造（C） |
| 全状态 $\le 5$ 节点可达下 $\mathrm{R9}_{\mathrm{tree}}(1)$ 与 $R_{\mathrm{pair}}$ 成员判定 $\mathrm{P}$-完全（含引理 D 三表封堵） | [05h](05h_tree_pair.md) 引理 A–E | **C/D** | 基于 $\mathrm{GEN}$ 归约（A）；未在检索中见强制常数规模全状态可达见证下的同形兼容性与单标记离线摘要 $\mathrm{P}$-完全性构造 |
| 承诺正确 $R_{\mathrm{pair}}$ 下 $\mathrm{R9}_{\mathrm{tree}}(1)$ 为 $\mathrm{NL}$-complete，而验证最小不动点 $R=R_{\mathrm{pair}}(A)$ 为 $\mathrm{P}$-complete | [05h](05h_tree_pair.md) 定理 F | **C** | 技术内核为 4 轨/2 轨路径坍缩（Lean 已核验）及扩充自动机 $A'$ 上的不动点/最小性分离 |
| `TreePair.lean`、`TreeGen.lean`、`TreeIndex.lean` 独立机械化 | [proofs/](proofs/TreePair.lean) | **B/C** | 面向本项目具体树自动机定义、组合引理与候选构造的无 mathlib（仅 `Std`）Lean 4.19.0 形式化（27 条定理） |
| 单调/半无界 `SAC^c` 至单值 `GEN` 的 `(sel_g, tag_g, wire_g)` 编码（修复 `4aa960d` 之 `check_sac_magma` OR 门误编） | [05i](05i_strahler.md) §5.1、[SacMagma](proofs/SacMagma.lean) | **B** | 用独立选择/标签/线元消去跨门与重复操作数冲突属标准电路到原群 `FL` 归约（对照 Jones & Laaser 1977、Ruzzo 1980），本轮补齐精确 HS 界 `≤ andDepth + 1`（抬升 `+2`、脊柱 `+3`）的 Lean 4.19.0 形式化与反例回归；`SAC^c`-hardness 与 `LOGCFL`-hardness 结论保留 |
| $\mathrm{HS}$ 分层算法、上下文重复稳定化及 $\mathrm{R9}_{\mathrm{tree}}(1, k)$ 谱系（H1–H4，含 $\le 3$ 节点见证 `STCON` 归约） | [05i](05i_strahler.md) §1–§5 | **B/C/D** | HS 基础与牛顿分层为 A/B；将固定 $k$（$\mathrm{NL}$-complete，$\le 3$ 节点见证）、$k=O(\log^c n)$（$\mathrm{SAC}^c$-hard 且属 $\mathrm{NSPACE}[O(\log^{c+1} n)]\cap\mathrm{P}$）与可变一元/二进制 $k$（$\mathrm{P}$-complete，$\le 5$ 节点见证）统一绑定至同形树离线单标记摘要与精确 $\kappa=\kappa_{\mathrm{template}}$，在本次检索中未见同一覆盖 |
| 无序对正反序剪枝得 $R_{\mathrm{pair}}$ 最小见证 $\mathrm{HS}\le \binom{s+1}{2}-1$、$R_{\mathrm{mark}}\le \binom{s+1}{2}$、模板 $\le \binom{s+1}{2}+1$ | [05j](05j_pair_witness.md) §1、[PairWitness](proofs/PairWitness.lean) | **B/C** | 标准路径剪枝为 A/B；显式利用交换 $(p,q)\leftrightarrow(q,p)$ 对称性把上界从 $s^2-1$ 压至 $s(s+1)/2-1$ 并机械化至 `template_hs_upper_bound`（区分脊柱打标与旁枝打标）属扎实细化 |
| 互素周期同步自动机 $A_{m,n}$（全状态 $\le 5$ 节点可达）与 $K(s)=\Theta(s^2)$、$W_{\mathrm{pair}}(s)=2^{\Theta(s^2)}$（L1–L6） | [05j](05j_pair_witness.md) §2–§3、[CoprimePeriod](proofs/CoprimePeriod.lean) | **C/D** | 中国剩余定理/互素周期为 A；在全状态 $\le 5$ 节点显式可达且消去双向捷径前提下，同时精确给出 $\mathrm{HS}\le mn$ 至多 4 张答案表、`HS=mn+1` 线性 `INDEX` 编码（严格分离固定 $A_{m,n}$ 与 $2^{\Theta(s^2)}$ 模板常数）及 $s^2/4-O(s)\le K(s)\le s^2/2+O(s)$，本次检索未见同一覆盖 |
| `Strahler.lean`、`PairWitness.lean`、`CoprimePeriod.lean`、`SacMagma.lean` 独立机械化 | [proofs/](proofs/Strahler.lean) | **B/C** | 共 50 条无 `sorryAx` 核心定理（仅 Lean 4.19.0 + `Std`），涵盖 HS 基础、稳定化、分层等价、无序对剪枝、$A_{m,n}$ 之 L1–L5 及修复后的 `SAC→GEN` 单值原群等价与 HS 界 |

## 3　查新盲区与后续排重清单

1. **树变换器与同形树关系通信文献**：需进一步检索 *shape-preserving tree transducers*、*provenance circuits* 与 *reduced tree automata product complexity* 中是否已存在与引理 B/D 或承诺 $R_{\mathrm{pair}}$ 分解等价的定理。
2. **描述复杂性精确元数层级**：需核查有序或无序 $\mathrm{FO}(\mathrm{TC}_k)$（$k\le 10$）元数分离文献，检验 `05g` 命题 P3 的元数界是否已有更强一般结果。
3. **有限半群笛卡尔平方张量约束**：针对 `05g` 命题 P1（$\mathrm{R6}_{\mathrm{det}}$ 是否坍缩至 $\mathrm{NL}$），需检索带对合自同构的 Rees 矩阵子半群与布尔关系全覆盖文献。
4. **树自动机最小共同见证常数因子**：针对 `05j` 的 $1/4$ vs $1/2$ 常数缺口（$K(s)/s^2$），需检索 *tree automata intersection witness size*、*finite automata synchronizing pair length* 及 *non-commutative permutation group period* 相关文献，确认是否已有更紧的多周期构造或对称上界。
5. **检索局限**：本次查新以公开英文文献、预印本及上述开源仓库为主，未覆盖付费墙全文、非英语文献或不同术语下的等价表述。所有标为 **D** 或 **C/D** 的条目均应按候选审稿对待，不作全球首创宣称。
