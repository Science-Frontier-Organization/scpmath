# 补充查新　R9 复杂性相变、同形兼容性与障碍文献

检索与复核截面为 2026-12-21 UTC。沿用[主表](09_prior_art.md)相同的 A–D 覆盖口径：A 表示已有同一定理、公式或经典等价表述；B 表示已有一般定理加短特化、编码或标准组合即可得到；C 表示已有相关方法，但仍需实质构造、判据或证明；D 仅表示在本次检索范围内未找到直接覆盖，**不等于全球首创**。本文件统一收束 [05g_p_vs_nl.md](05g_p_vs_nl.md)（第一阶段）与 [05h_tree_pair.md](05h_tree_pair.md)（第二阶段）的外部文献与原创性审查记录，**尚无外部同行审定**。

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

## 2　两阶段逐项原创性与覆盖边界总表

| 命题 / 成果 | 所在文档 | 档位 | 覆盖与差额说明 |
|---|---|---|---|
| 核心 R9 证明独立复核与 $\mathrm{R9}\equiv_{\mathrm{fo}}\mathrm{STCON}$ | [05g](05g_p_vs_nl.md) 定理 1 | **B** | 基于仓库 C5/C10/C11 与标准二进制编码、一阶串联图技巧的加强与独立核验 |
| $\mathrm{R9}_{\mathrm{tree}}(1)$ 脊柱模板二分性与 $\mathrm{P}$-完全性（不含固定 $d\ge 2$ 猜想） | [05g](05g_p_vs_nl.md) 定理 2 | **C/D** | 树自动机非空性/`GEN` 为 A，顶树簇划分为 A/B；全定义二叉树自动机单标记离线摘要空间线性阶等价于单洞脊柱模板之完整逆向证明、$(R_{\mathrm{pair}},R_{\mathrm{mark}})$ 不动点-8 轨分解及与 $\mathrm{R9}_{\mathrm{word}}$ 的精确相变未在检索中见同一覆盖 |
| $\mathrm{R6}_{\mathrm{det,const}}$ 9 轨刻画与 $\mathrm{NL}$-完全性 | [05g](05g_p_vs_nl.md) 定理 3 | **C/D** | 依托 Weber–Seidl IDA 与 C5 `anchors`（B）；三倍超级块吸收构造及从 $2^{O(s^2)}$ 确定化压至 9 轨 $\mathrm{NL}$-complete 属实质降阶，未见现成同一定理 |
| $\mathrm{R6}_{\mathrm{det}}\in\mathrm{PSPACE}$ 及 12 轨带交换充分条件 | [05g](05g_p_vs_nl.md) 定理 4 | **C** | 利用配对关系 NFA 全域性与有限半群 Suschkewitsch 核（A/B），较双确定化实现超指数空间改进并定位张量积-和乐缺口 |
| 单调 $\mathrm{NC}$ 与无序 $\mathrm{FO}(\mathrm{TC}+\mathrm{C})$ 下非 $\mathrm{P}$-完全 | [05g](05g_p_vs_nl.md) 定理 5 | **B/C** | 核心下界直接引用 Raz–McKenzie (1999) 与 Etessami–Immerman (1995/2000)（A/B）；常数纤维分选子集匹配原群归约与移植至 $\mathrm{R9}_{\mathrm{word}}$ vs $\mathrm{R9}_{\mathrm{tree}}(1)$ 属具体构造（C） |
| 全状态 $\le 5$ 节点可达下 $\mathrm{R9}_{\mathrm{tree}}(1)$ 与 $R_{\mathrm{pair}}$ 成员判定 $\mathrm{P}$-完全（含引理 D 三表封堵） | [05h](05h_tree_pair.md) 引理 A–E | **C/D** | 基于 $\mathrm{GEN}$ 归约（A）；未在检索中见强制常数规模全状态可达见证下的同形兼容性与单标记离线摘要 $\mathrm{P}$-完全性构造 |
| 承诺正确 $R_{\mathrm{pair}}$ 下 $\mathrm{R9}_{\mathrm{tree}}(1)$ 为 $\mathrm{NL}$-complete，而验证最小不动点 $R=R_{\mathrm{pair}}(A)$ 为 $\mathrm{P}$-complete | [05h](05h_tree_pair.md) 定理 F | **C** | 技术内核为 4 轨/2 轨路径坍缩（Lean 已核验）及扩充自动机 $A'$ 上的不动点/最小性分离 |
| `TreePair.lean`、`TreeGen.lean`、`TreeIndex.lean` 独立机械化 | [proofs/](proofs/TreePair.lean) | **B/C** | 面向本项目具体树自动机定义、组合引理与候选构造的无 mathlib（仅 `Std`）Lean 4.19.0 形式化 |

## 3　查新盲区与后续排重清单

1. **树变换器与同形树关系通信文献**：需进一步检索 *shape-preserving tree transducers*、*provenance circuits* 与 *reduced tree automata product complexity* 中是否已存在与引理 B/D 或承诺 $R_{\mathrm{pair}}$ 分解等价的定理。
2. **描述复杂性精确元数层级**：需核查有序或无序 $\mathrm{FO}(\mathrm{TC}_k)$（$k\le 10$）元数分离文献，检验 `05g` 命题 P3 的元数界是否已有更强一般结果。
3. **有限半群笛卡尔平方张量约束**：针对 `05g` 命题 P1（$\mathrm{R6}_{\mathrm{det}}$ 是否坍缩至 $\mathrm{NL}$），需检索带对合自同构的 Rees 矩阵子半群与布尔关系全覆盖文献。
4. **检索局限**：本次查新以公开英文文献、预印本及上述开源仓库为主，未覆盖付费墙全文、非英语文献或不同术语下的等价表述。所有标为 **D** 或 **C/D** 的条目均应按候选审稿对待，不作全球首创宣称。
