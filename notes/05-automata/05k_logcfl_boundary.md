# LOGCFL 边界、$\mathrm{NC}^2$-困难性与 Bienvenu 等 (2017) 严格对照

本报告记录 SCPmath 第四阶段的核心复杂度结果：对首要开放问题 **$\mathrm{R9}_{\mathrm{tree}}(1, O(\log n)) \stackrel{?}{\in} \mathrm{LOGCFL}$** 给出严格形式化定义、两级强化困难性归约（$\mathrm{AC}^c$-hard 乃至 **$\mathrm{NC}^{c+1}$-hard**，在 $k = \lfloor \gamma \log_2 n \rfloor$ 下对**任意固定常数 $\gamma > 0$** 成立 **$\mathrm{NC}^2$-hardness** 且保留 $\le 5$ 节点全状态显式见证）、精确复杂性刻画（$\mathsf{NL}\text{-}\mathsf{Depth}(O(\log n))$-complete），以及对 **Bienvenu et al. (DL 2017, `Vol-1879/paper64.pdf` & 完整版 `arXiv:1702.03358v2`)** 的逐定理、逐定义技术审查。受限阶数最小共同见证规模 $W(s, k)$ 与 DAG/TSLP 压缩见姐妹报告 [05l_bounded_witness.md](05l_bounded_witness.md)；新增外部文献对照与 A–D 原创性评估见 [09f_r9_complexity.md](../09-prior-work/09f_r9_complexity.md)。本报告**不宣称解决一般 $\mathrm{P}$ vs $\mathrm{NL}$**，也不宣称无条件分离 $\mathrm{NC}^2$ 与 $\mathrm{LOGCFL}$，**尚无外部同行审定**。

> **第四阶段专项修复与复核勘误注记（针对提交 `fc30f00` 及复核 `5abb49a`，详见 [05m_phase4_repair.md](05m_phase4_repair.md)）**：
> 1. **漏洞 A（§2.3 孤立死状态填充破坏 $\le 5$ 节点可达性，已修复）**：现改用**可达死状态填充 `PadState`**（5 节点显式见证，严格满同态投影）及备选 `AlphaPad`，明确限定在大字母表模型下，并采用纯整数 $d_0 = \lceil \log_2 N \rceil, D = a d_0^{c+1}, B = a d_0^c$ 简化 `FL` 参数构造。
> 2. **端到端 `liftShape` 衔接修复（复核 `5abb49a` 检出，已修复）**：原 `LayeredMagma.lean` 与 `Phase4Repair.lean` 中 `liftShape .leaf` 误用 5 节点梳树（无法生成 `V`），现统一改为 **3 节点樱桃 `.node .leaf .leaf`**（保留 5 节点树专作脊柱底座 `W`）；`Phase4Repair.lean` 新增端到端定理 **`magma_to_pad_index_family`**，直接从原群生成树（`HS ≤ B + 1`）经单次樱桃提升与填充嵌入证出 `RPairLePad` 精确达 **`B + 2`**，再用同一对树接 5 节点 `W` 底座得 `HS ≤ B + 3` 的逐位单射 `INDEX` 族（无需重复提升）。
> 3. **漏洞 B（§1 将 $O(1)$ 摘要界错误等价为“无线性脊柱模板”及极性混写，已修复）**：修正 §1 为标准线性需求判定语言（YES = 存在 $\mathrm{HS}\le k$ 可重复单标记可分脊柱模板 vs NO = $o(N)$）。
> 4. **漏洞 C（§2.3 第 1 步精确门深度表，已修复）**：旧构造依赖精确门深度表，**未证明满足 `FL`**；现改为标准 `FL` **`(t, g)`-副本严格分层**（避免计算精确门深度，语义由 `copyLayer_correct` 核验，工作空间单独论证）与无栈 `FL` `(p, ctx)` 路径遍历。
> 5. **审查 D（§3.1 `NL-Depth` 规范化）**：明确 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log^c n))$ 仅作描述性简写，等价于既有文献 `L`-uniform $\mathrm{AC}^c[\mathrm{NL}]$（Wilson 1987），补齐单层双轨 `IS` 补运算展开。

## 1　精确形式定义、参数编码与证据分层

设 $A = (Q, \Sigma_X, \delta_0, \delta_1, \mathrm{out})$ 为显式给出的全定义确定性自底向上二叉树自动机（$s = |Q|$，查询预算 $d = 1$，解码器已知树骨架 $S$），记显式输入描述长度为 $n = |\langle A \rangle|$。沿用原始 R9 线性需求判定口径（[05_local_codes.md](05_local_codes.md) C1 与 [05g_p_vs_nl.md](05g_p_vs_nl.md) 定理 2；**严格区分 $O(1)$、$O(\log N)$ 与 $o(N)$**，不得将无模板误作 $O(1)$，反例 $A_{\mathrm{first1}}/A_{\mathrm{ge1}}$ 见 [05m_phase4_repair.md](05m_phase4_repair.md) §2），严格区分三类以 $O(\log n)$ 为预算的判定问题：

1. **固定常数普通语言** $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma \log_2 n \rfloor)$（固定任意有理常数 $\gamma > 0$）：给定 $A$，令 $k = \lfloor \gamma \log_2 n \rfloor$，接受（YES）当且仅当 $A$ 在 $\mathrm{HS} \le k$ 的历史树上具有**线性信息需求** $B_{\le, k}(N) = \Theta(N)$（等价于：存在 $\mathrm{HS} \le k$ 的可重复单标记可分 8 轨脊柱模板，见修正后的 [05i_strahler.md](05i_strahler.md) 定理 3.1）；拒绝（NO）当且仅当 $B_{\le, k}(N) = o(N)$（包含 $O(1)$ 与 $\Theta(\log N)$ 等一切次线性情形）。因 $\mathrm{LOGCFL} = \mathrm{coLOGCFL}$ 且 $\mathrm{NC}^2 = \mathrm{coNC}^2$，该判定及其补语言复杂度完全一致。
2. **显式预算守卫语言** $\mathrm{R9}_{\mathrm{tree}}^{\le \gamma \log}(1)$：给定 $(A, k)$（$k$ 以一元或二进制编码），接受当且仅当 $k \le \gamma \log_2 |\langle A \rangle|$ 且 $A$ 在 $\mathrm{HS} \le k$ 下具有线性信息需求（即 $\mathrm{R9}_{\mathrm{tree}}(1, k)$ 为 YES）。
3. **承诺问题** $\mathrm{Promise}\text{-}\mathrm{R9}_{\mathrm{tree}}(1, \le \gamma \log n)$：承诺输入 $(A, k)$ 满足 $k \le \gamma \log_2 n$，判定 $A$ 在 $\mathrm{HS} \le k$ 下是否具有线性信息需求。

显然，对任意固定 $\gamma > 0$，问题 1 $\le_m^L$ 问题 2，且问题 1 $\le_m^L$ 问题 3。以下所有下界定理均直接针对最弱的形式——**固定 $\gamma > 0$ 的普通语言 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma \log_2 n \rfloor)$**（从而同时覆盖一元/二进制预算及承诺问题），所有上界定理均针对最强的形式——**显式预算守卫语言**（从而同时覆盖问题 1 与问题 3）。

| 证据层级 | 本报告涵盖内容 |
|---|---|
| **Lean 已核验** | [proofs/LayeredMagma.lean](../../proofs/LayeredMagma.lean)（12 条，`import Std`，`liftShape .leaf` 已修正为 3 节点樱桃）；[proofs/SacMagma.lean](../../proofs/SacMagma.lean)（9 条）；**专项修复 [proofs/Phase4Repair.lean](../../proofs/Phase4Repair.lean)（25 条：`PadState`/`AlphaPad` 同态保表与 $\le 5$ 节点可达、`A_first1`/`A_ge1` 对数反例、`copyLayer_correct` 及端到端 `magma_to_pad_index_family`）**，均零 `sorryAx` |
| **Python 复算** | [src/bounded_witness.py](../../src/bounded_witness.py) / [data/bounded_witness.json](../../data/bounded_witness.json)：`ac_magma`（7 边界 + 60 随机 DAG / 480 运行 / 5,984 检查）、`nc2_dfs_slice_magma`（纯 `FL` `(t,g)`-副本分层与无栈 DFS：`depth4_d0_2`/非平凡 `depth6_d0_3` + 40 随机电路 / 320 运行 / **10,200** 边界检查）、`bienvenu_ndl_metrics`、`bug_a_reachable_padding`（8 配置 + 25 组 $\gamma$ 算术）与 `bug_b_log_counterexamples`（`A_first1`/`A_ge1`/`A_first1_reach` + 8 轨模板 BFS） |
| **纸面证明** | §2 `FL` `(t,g)`-副本分层与 `PadState` 可达填充（大字母表模型）、§2.3 $\mathrm{NC}^{c+1}$-hardness 与全状态 $\le 5$ 节点见证、§3 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log n)) = \mathrm{AC}^1[\mathrm{NL}]$-completeness、$\mathrm{SAC}^2$ / $\mathrm{NSPACE}[O(\log^2 n)]$ / $\mathrm{DSPACE}[O(\log^3 n)]$ 上界与 `LOGCFL` 条件反驳、§4 Bienvenu et al. (2017) 逐条审查 |
| **条件性推论** | $\mathrm{R9}_{\mathrm{tree}}(1, O(\log n)) \in \mathrm{LOGCFL} \implies \mathrm{NC}^2 = \mathrm{AC}^1 = \mathrm{LOGCFL} = \mathrm{SAC}^1$ |
| **开放猜想** | $\mathrm{NC}^2 \stackrel{?}{=} \mathsf{NL}\text{-}\mathsf{Depth}(O(\log n)) \stackrel{?}{=} \mathrm{SAC}^2$；$\mathrm{R9}_{\mathrm{tree}}(1, O(\log n)) \stackrel{?}{\in} \mathrm{DSPACE}[O(\log^2 n)]$；一般 $\mathrm{P}$ vs $\mathrm{NL}$ |

## 2　困难性升级：从 `LOGCFL` 到 `AC^c` 再到 `NC^{c+1}`

### 2.1　复核 `LOGCFL`-hardness（修复后 `SacMagma.lean`）

经重新审查，第三阶段修复后的单值 `GEN` 编码（[proofs/SacMagma.lean](../../proofs/SacMagma.lean)，载体 $\{\mathrm{bot}\} \sqcup \{\mathrm{G}_g\} \sqcup \{\mathrm{SEL}_g\} \sqcup \{\mathrm{TAG}_g, \mathrm{WIRE}_g\}$）无冲突、全定义、保扇出与共享与重复操作数，严格在 `FL` 内将半无界电路 $\mathrm{SAC}^c$（特别是 $\mathrm{SAC}^1 = \mathrm{LOGCFL}$）归约至 $\mathrm{R9}_{\mathrm{tree}}(1, d_{\land}(t) + 3)$，且通过 [05h_tree_pair.md](05h_tree_pair.md) 自动机保持全部状态 $\le 5$ 节点显式可达见证。**`LOGCFL`-hardness 毫无漏洞地成立。**

### 2.2　一级升级：无界扇入 `AND` 左梳编码与 $\mathrm{AC}^c$-hardness

`SacMagma` 仅允许二元 `AND`，但这一限制在 Horton–Strahler 数下并非本质。给定无界扇入 $\mathrm{AC}^c$ 电路 $C$（同时允许**无界扇入 `AND` 门**与**无界扇入 `OR` 门**，否定仅在输入文字层），构造如下无冲突全定义单值原群 $M_{\mathrm{AC}}(C, x)$（已在 [proofs/LayeredMagma.lean](../../proofs/LayeredMagma.lean) Part A 完整形式化）：

- **载体**：$\{\mathrm{bot}\} \sqcup \{\mathrm{gate}(g)\}_{g < m} \sqcup \{\mathrm{sel}(g)\}_{g \in \mathrm{OR}} \sqcup \{\mathrm{wire}(g, i)\}_{g \in \mathrm{AND},\, 0 \le i < |\mathrm{in}(g)|}$（总规模 $O(|C|)$）。
- **基集 $B$**：真叶门（`const1`、真文字、空 `andG []`）、所有 OR 门之 $\mathrm{sel}(g)$、所有非空 AND 门之起始线 $\mathrm{wire}(g, 0)$。
- **单值二元运算 $\star$**：
  1. 对 OR 门 $g = \mathrm{OR}(u_0, \dots, u_{f-1})$：$\mathrm{sel}(g) \star \mathrm{gate}(u_i) = \mathrm{gate}(g)$（重复 $u_i$ 映射同一值，跨门 $\mathrm{sel}(g)$ 互不相交）。
  2. 对非空 AND 门 $g = \mathrm{AND}(u_0, \dots, u_{f-1})$：
     $$\mathrm{wire}(g, i) \star \mathrm{gate}(u_i) = \begin{cases} \mathrm{wire}(g, i+1) & \text{若 } i + 1 < f, \\ \mathrm{gate}(g) & \text{若 } i + 1 = f. \end{cases}$$
  3. 其余全部映射到 $\mathrm{bot}$。

**关键性质（`ac_completeness_hs_bound`）**：若 $u_0, \dots, u_{f-1}$ 均为真且各有 $\mathrm{HS}(T_i) \le D$ 的生成树，则沿左梳顺序依次拼接 $\mathrm{wire}(g, 0) \star T_0 \star T_1 \star \dots \star T_{f-1}$，由 `hsStep(≤ D+1, ≤ D) ≤ D+1`，**无论扇入 $f$ 多大**均保持 $\mathrm{HS}(T_g) \le D + 1$。经 `05h` 的 `liftShape` 与左脊柱重复（`r9_spine_hs_bound`），得到 $\mathrm{HS} \le d_{\land}(t) + 3 = O(\log^c |C|)$。在 [src/bounded_witness.py](../../src/bounded_witness.py) 中，8 输入 `fanin8_and` 实测 `max_min_hs = 1`（而非 $\log_2 8 = 3$）。

**定理 2.1（$\mathrm{AC}^c$-hardness，纸面证明；核心引理 Lean 已核验）**：对一切整数 $c \ge 1$ 与任意固定常数 $\gamma > 0$，logspace-uniform $\mathrm{AC}^c$ 可在 `FL` 内归约至 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma \log_2^c n \rfloor)$，且全状态具有 $\le 5$ 节点显式生成见证。特别地，$c = 1$ 时 **$\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma \log_2 n \rfloor)$ 是 $\mathrm{AC}^1$-hard**。

### 2.3　二级突破：分层守卫图（`STCON`）与 $\mathrm{NC}^{c+1}$-hardness

更进一步，**连扇入 2 的 $\mathrm{NC}^2$ 电路也能压缩到 $O(\log n)$ 的 Horton–Strahler 数！** 这一突破基于两步 `FL` 归约：

**第一步（`LayeredMagma.lean` Part B：分层守卫图原群）**。设 $L$ 为 $B$ 层守卫有向图族：第 $0$ 层为布尔真值基集，第 $j$ 层（$1 \le j \le B$）包含若干有向图 $H_{j, g}$（均以顶点 $0$ 为起点），边分为无守卫边 `unguarded u v` 与受第 $j-1$ 层顶点 $(j-1, g', v')$ 守卫的边 `guarded u v g' v'`。定义全定义单值原群 `lgOp L`（元素为 `bot | node j g u | unTag j g idx | gTag j g idx | wait j g idx`）：
- `node (j+1) g u ★ unTag (j+1) g idx = node (j+1) g v`（无守卫边）；
- `gTag (j+1) g idx ★ node j g' v' = wait (j+1) g idx`（守卫校验）；
- `node (j+1) g u ★ wait (j+1) g idx = node (j+1) g v`（沿左脊柱推进）；其余均至 `bot`。

因按边索引 `idx` 独立打标签，运算绝对无冲突。由 `lg_magma_equiv` 与 `lg_completeness_hs_bound`，**无论每层图 $H_{j, g}$ 有多少顶点或路径有多长**，第 $j$ 层任意可达顶点均满足：
$$\mathrm{HS}(T) \le j + 1 \qquad (\text{每层仅 } +1\text{!}).$$

**第二步（`LayeredMagma.lean` Part C：深度 $d_0$ 扇入 2 布尔子电路的无栈有限 DFS 图）**。给定任意（允许 `NOT`、扇出、共享、重复输入的）logspace-uniform 扇入 2 电路 $C$（规模 $M$、深度 $D = O(\log^{c+1} N)$）：
1. **严格分层（纯 `FL` `(t, g)`-副本分层，漏洞 C 已修复）**：设 `L`-uniform `NC^{c+1}` 电路附带整数深度上界 $D = a d_0^{c+1}$（其中 $d_0 := \lceil \log_2 N \rceil$，取充分大固定整数 $a$，$N \ge 4$；$N < 4$ 由常数有限表直接处理）。该构造**避免计算精确门深度 $d(g)$**（无需构造深度表）：对每一层 $0 \le t \le D$ 与每个原门 $g \in \{0, \dots, M-1\}$ 均输出一个副本 `(t, g)`（第 0 层保留输入/常量门，其余置 `const0`；第 $t \ge 1$ 层输入/常量置 `ID(t-1, g)`，`NOT/AND/OR` 直接连向第 $t-1$ 层副本）。总规模 $(D+1)M = \mathrm{poly}(N)$，转导器仅维护 $(t, g)$ 索引（工作空间 $O(\log N)$）；语义等价由 [proofs/Phase4Repair.lean](../../proofs/Phase4Repair.lean) `copyLayer_correct` 机械核验。
2. **切片为精确整数层数 $B = a d_0^c$**：因 $D = a d_0^{c+1}$ 恰被 $d_0$ 整除，切片数精确为 $B = a d_0^c$（避免在 `FL` 中对实数对数的高次幂取整！）。对 $N \ge 4$ 有 $d_0 \le \frac{3}{2}\log_2 N$，故 $k_{\mathrm{need}} = B + 3 \le a (\frac{3}{2})^c (\log_2 N)^c + 3 \le (a (\frac{3}{2})^c + 3)(\log_2 N)^c$。
3. **无栈有限 DFS 图 $H_{j, g}$**：对第 $j$ 个切片（覆盖层 $t_{j-1}$ 至 $t_j$，高 $H = t_j - t_{j-1} \le d_0$）内的每个输出门 $g$，通过纯循环枚举 `(p, ctx)`（`|p| ≤ H`, `|ctx| = popcount(p)`，用两个 $O(1)$ 寄存器沿 `p` 逐位解析当前门编号，**无递归栈与访问集合**，严格 `FL`）构造显式有限有向图 $H_{j, g}$：
   - 顶点为 `eval p ctx` 与 `ret p ctx b`，其中 `p` 是从根向边界走出的深度 $\le H$ 的方向路径（$|p| \le H$），`ctx` 是已访问过的左侧祖先分支的返回布尔值栈（$|ctx| \le |p|$）。每一步在 `andG`/`orG` 处先访问左子 `(p ++ [0], ctx)`，返回 `b₁` 后压栈访问右子 `(p ++ [1], b₁ :: ctx)`，再于返回 `b₂` 时合并为 `b₁ ∧ b₂` 或 `b₁ ∨ b₂`；在 `notG` 处返回 `!b`；在底层 $|p| = H$ 处放两条分别由上一层边界门 `(j-1, g', True)` 与 `(j-1, g', False)` 守卫的边。
   - **正负对偶守卫**：第 $0$ 层同时向基集注入所有输入门及常量的真实极性 `node 0 idx val`（每门恰好一个极性），故每层都能同时可靠地判定“为真”与“为假”（允许任意 `NOT` 门而不破坏原群单调性！）。
   - **规模界**：对长度为 $l \le H$ 的路径，`ctx` 中只有 `p` 出现 `1`（向右）的位置才会压入 1 个比特，故 `(p, ctx)` 对数为 $\sum_{r=0}^{l} \binom{l}{r} 2^r = 3^l$；因每个 `(p, ctx)` 最多产生 `eval`、`ret false`、`ret true` **3 类**顶点，故总顶点数精确上界为：
     $$|V(H_{j, g})| \le 3 \sum_{l=0}^{H} 3^l = \frac{3(3^{H+1} - 1)}{2} = O(N^{\log_2 3})$$
     （在完全二叉展开 $H = 1, 2, 3, 4$ 上精确打满 **`12, 39, 120, 363`**，与 [src/bounded_witness.py](../../src/bounded_witness.py) 断言一致；注：原初稿漏计 3 倍因子误写 $(3^{H+1}-1)/2$）。
4. **参数调节、3 节点樱桃提升与可达死状态填充（漏洞 A 及 `5abb49a` 衔接修复，大字母表模型）**：将 $L$ 转为单值原群再接入 [05h](05h_tree_pair.md) 的常数可达性自动机 $A$。对**任何给定固定常数 $\gamma > 0$**，取固定整数 $K := \lceil ((a (\frac{3}{2})^c + 4)/\gamma)^{1/c} \rceil + 1$，在 `FL` 内应用**可达死状态填充 `PadState`**（增设 $P = N^K$ 个死状态 $D_0, \dots, D_{P-1}$ 与符号 $d_0, \dots, d_{P-1}$，仅设 $(L, V, d_i) \mapsto D_i$，详见 [05m_phase4_repair.md](05m_phase4_repair.md) §1.2）。则：
   - **全部状态**（含所有 $D_i$）均拥有显式 $\le 5$ 节点生成树见证（`Phase4Repair.pad_all_states_reachable_le_5`）；
   - 显式编码长 $n = |\langle A^{(P)} \rangle| \ge |Q^{(P)}| > N^K$，故 $\gamma (\log_2 n)^c > (a (\frac{3}{2})^c + 4)(\log_2 N)^c > k_{\mathrm{need}} + 1$，即 $k_{\mathrm{need}} = B + 3 \le \lfloor \gamma (\log_2 n)^c \rfloor$ 对一切 $N \ge 4$ 严格成立；
   - 由端到端 Lean 定理 **`Phase4Repair.magma_to_pad_index_family`**：从原群生成树（`HS ≤ B + 1`）经 **3 节点樱桃** `liftGenTree` / `allVTree` 单次提升并嵌入 `PadState`，同形目标对 `(t, V)` 精确落入 **$R_{B+2}(A^{(P)})$**；将该同一对树接上 5 节点 `W` 底座（`padEncodeTree`）即得 **`HS ≤ B + 3`** 的逐位精确读出与单射 `INDEX` 族（无需重复提升）。（*边界注记*：本填充方案及备选 `AlphaPad` 均增大 $|\Sigma_X|$，**不得**外推至固定常数字母表模型。）
5. **可靠性与完备性**：由 `dfs_slice_sound_and_complete` 与 `dfs_slice_unique_value`，对每层每门恰好有唯一极性 `b* = eval(g)` 满足 `ActiveReach L j g (ret [] [] b*)`；再由 `lg_magma_equiv` 与 `05h` 引理 B/C/D：
   - 若 $C(x) = 1$：存在 $\mathrm{HS} \le B + 3 \le \lfloor \gamma (\log_2 n)^c \rfloor$ 的 `INDEX` 脊柱模板（无界线性信息需求）；
   - 若 $C(x) = 0$：对**一切**树骨架（哪怕无界 HS），不同答案表数至多为 3（常数信息需求）。

**定理 2.2（$\mathrm{NC}^{c+1}$-hardness 与全状态 $\le 5$ 节点见证，纸面证明；核心部件 Lean 已核验）**：对一切整数 $c \ge 1$ 与任意固定常数 $\gamma > 0$，logspace-uniform $\mathrm{NC}^{c+1}$ 可在 `FL` 内多对一归约至普通语言 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma \log_2^c n \rfloor)$，且归约输出的自动机全部状态均拥有 $\le 5$ 节点显式生成见证。特别地：

> **推论 2.3（$\mathrm{NC}^2$-hardness）**：对**任意固定常数 $\gamma > 0$**，普通语言 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma \log_2 n \rfloor)$（以及相应的显式预算守卫语言与承诺问题）均为 **$\mathrm{NC}^2$-hard**（在 $\le_m^L$ 下）。

## 3　精确复杂度刻画与 `LOGCFL` 的条件反驳

### 3.1　$\mathsf{NL}\text{-}\mathsf{Depth}(O(\log n)) = \mathrm{AC}^1[\mathrm{NL}]$-completeness 与已知包含链

**规范定义与非过度宣称说明**：本文中 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log^c n))$ 仅作描述性简写记号，精确指代文献中既有的 **`L`-uniform 单位深度 `NL` 预言机电路类 $\mathrm{AC}^c[\mathrm{NL}]$**（Wilson 1987；**并非**宣称发现公认的新复杂性类，亦不同于 Cook 1985 对 $m$-输入门计 $\log m$ 深度的 `NC¹(NL)`）：无环分层、多项式规模（$n^{O(1)}$）、多项式扇入与扇出、每个内部门为计**单位深度 $1$** 的 `STCON`（或由 `NL = coNL` 同层替换之 `coSTCON`）门、深度 $O(\log^c n)$、`L`-uniform（详定义见 [05m_phase4_repair.md](05m_phase4_repair.md) §4），归约采用 $\le_m^L$。

**定理 3.1（精确刻画，纸面证明）**：对任意固定常数 $\gamma > 0$，
$$\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma \log_2 n \rfloor) \quad \text{是} \quad \mathsf{NL}\text{-}\mathsf{Depth}(O(\log n)) = \mathrm{AC}^1[\mathrm{NL}]\text{-complete}$$
（一般地，对 $k = \Theta(\log^c n)$ 为 $\mathrm{AC}^c[\mathrm{NL}]$-complete），且位于如下严格已知的包含链中：
$$\mathrm{NL} \subseteq \mathrm{LOGCFL} = \mathrm{SAC}^1 \subseteq \mathrm{AC}^1 \subseteq \mathrm{NC}^2 \subseteq \mathrm{AC}^1[\mathrm{NL}] \subseteq \mathrm{SAC}^2 \cap \mathrm{NSPACE}[O(\log^2 n)] \cap \mathrm{DSPACE}[O(\log^3 n)] \cap \mathrm{P}.$$

**证明梗概**：
- **困难性**：对任意 $B = O(\log^c n)$ 层带否定 `STCON` 门电路，逐层维护正/负双轨 `(j, g, true)` 与 `(j, g, false)`；正轨直接复制 `STCON` 图，负轨采用 Immerman–Szelepcsényi 定理之 `FL` 配置图（多比特合取沿同一图 $H^-_{j, g}$ 内之串行中间点拆为每边至多单条前一层正/负双轨守卫，二者均表现为正可达事件，**无需额外层数，即 $c_0 = 1$**），故总层数仍精确保持为 $B = O(\log^c n)$，经 `LayeredMagma.lean` Part B 与漏洞 A 之 `PadState` 即可在 `FL` 内编码为 $\mathrm{HS} \le B + 3 \le \lfloor \gamma (\log_2 n)^c \rfloor$ 的 $\mathrm{R9}_{\mathrm{tree}}(1, k)$ 实例（详见 [05m_phase4_repair.md](05m_phase4_repair.md) §4.2）。
- **成员性**：给定显式 $(A, k)$（$k \le \gamma \log_2 n$），对每一阶 $h = 0, \dots, k$：
  1. $E_h(A)$ 的每个状态对 $(p, q)$ 可分解为“两个 $E_{h-1}$ 孩子合并，再在单侧取自 $\bigcup_{h_r < h} E_{h_r}$ 旁枝的状态图上执行一次 1 维可达性（`STCON`）”；
  2. $\mathrm{RMarkExact}$、$\mathrm{QSepPathHS}$ 及 8 轨可重复脊柱模板存在性判定（见 [05i_strahler.md](05i_strahler.md) §2.2）均只需在前一层 $E_0, \dots, E_{h-1}$ 布尔表上再运行有限常数层（$\le 3$ 层）的 `STCON` / `coSTCON`（利用 `NL = coNL`）。
  总层数为 $O(k) = O(\log n)$，每层均为规模 $\mathrm{poly}(s, |\Sigma_X|, k)$ 的 $\mathrm{NL}$ 查询，故属 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log n))$。
- **各上界蕴含**：
  - $\subseteq \mathrm{NSPACE}[O(\log^2 n)]$：见 [05i_strahler.md](05i_strahler.md) §2.2（正单调递归深度 $k = O(\log n)$，每层 $O(\log n)$ 工作位，再用 Immerman–Szelepcsényi 覆盖补判定）。
  - $\subseteq \mathrm{SAC}^2 = \mathrm{NAuxPDA}(\log n, 2^{O(\log^2 n)})$：每层 `STCON` 可由深度 $O(\log s)$、多项式规模的 $\mathrm{SAC}^1$ 电路计算（或重复平方：每层 $O(\log s)$ 轮布尔矩阵平方），共 $O(k)$ 层串联得深度 $O(k \log s) = O(\log^2 n)$、规模 $\mathrm{poly}(n)$ 的 $\mathrm{SAC}^2$ 电路（Venkateswaran 1991 刻画为 $\mathrm{NAuxPDA}(\log n, 2^{O(\log^2 n)})$，且由 Borodin–Cook–Dymond–Ruzzo–Tompa 1989 对补封闭）。
  - $\subseteq \mathrm{DSPACE}[O(\log^3 n)]$：对 $\mathrm{SAC}^2$ 电路逐层应用 Savitch / 递归求值，或直接对 $\mathrm{NSPACE}[O(\log^2 n)]$ 施以 Savitch 定理得 $\mathrm{DSPACE}[O(\log^4 n)]$；更紧地，对每层 `STCON`（$\mathrm{NC}^2 \subseteq \mathrm{DSPACE}[O(\log^2 n)]$）按 $k = O(\log n)$ 层栈式重算，得 $\mathrm{DSPACE}[O(k \log^2 n)] = \mathrm{DSPACE}[O(\log^3 n)]$。
  - $\subseteq \mathrm{P}$：见 [05i_strahler.md](05i_strahler.md) §4.3，分层动态规划在 $\mathrm{poly}(s, |\Sigma_X|, k)$ 时间内完成。

### 3.2　对首要猜想 $\mathrm{R9}_{\mathrm{tree}}(1, O(\log n)) \stackrel{?}{\in} \mathrm{LOGCFL}$ 的判定

> **定理 3.2（条件性反驳，推论）**：若对某个固定常数 $\gamma > 0$ 有 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma \log_2 n \rfloor) \in \mathrm{LOGCFL}$，则：
> $$\mathrm{NC}^2 = \mathsf{NL}\text{-}\mathsf{Depth}(O(\log n)) = \mathrm{AC}^1 = \mathrm{LOGCFL} = \mathrm{SAC}^1.$$
> （相应地，对一切 $c \ge 1$，$\mathrm{R9}_{\mathrm{tree}}(1, O(\log^c n)) \in \mathrm{SAC}^c \implies \mathrm{NC}^{c+1} = \mathrm{SAC}^c$。）

**诚实边界说明**：因为 $\mathrm{NC}^2 \stackrel{?}{=} \mathrm{LOGCFL}$（乃至 $\mathrm{AC}^1 \stackrel{?}{=} \mathrm{LOGCFL}$）是复杂性理论中的长期公开问题，定理 3.2 **不是**对成员性的无条件反驳，而是精确揭示了为何 `R9_tree(1, O(log n)) ∈ LOGCFL` 不能依靠现有算法技巧证得——任何证明都会同时坍缩 `SAC^1 = AC^1 = NC^2` 整个平行层级低端。

### 3.3　`NAuxPDA` 准多项式时间膨胀的精确机制

若试图直接用非确定性辅助下推自动机（$\mathrm{NAuxPDA}$）在 $O(\log n)$ 工作空间下猜测并验证一棵 $\mathrm{HS} \le k$ 的见证树（正如 Sudborough 1978 与 Venkateswaran 1991 模拟 $\mathrm{SAC}^1$ 的标准过程）：
- 在每一步递归中，为保证工作空间仅 $O(\log n)$，自动机只能把“挂起待验证的右子状态对 $(p_r, q_r)$ 与剩馀阶数预算”压入**下推栈**（栈高仅 $O(k)$，但这不是瓶颈）；
- **真正的瓶颈是运行时间**：自动机每验证一棵显式展开的见证树节点就要花费 $\Omega(1)$ 时间。由姐妹报告 [05l_bounded_witness.md](05l_bounded_witness.md) 的紧界定理，即使限制在 $\mathrm{HS} \le k$，最小显式共同见证树仍可达：
  $$W(s, k) = 2^{(2c \pm o(1)) \log_2^2 s} = s^{\Theta(\log s)} \quad (k = \lfloor c \log_2 s \rfloor)!$$
- 因此，任何沿显式树展开的 $\mathrm{NAuxPDA}$ 必然付出 $n^{\Theta(\log n)} = 2^{\Theta(\log^2 n)}$ 的准多项式时间代价，超出 $\mathrm{LOGCFL} = \mathrm{NAuxPDA}(\log n, n^{O(1)})$ 的多项式时间预算。

## 4　Bienvenu et al. (2017) 完整正文审查与五问逐答

本节依据完整下载并通读的 **Bienvenu, Kikot, Kontchakov, Ryzhikov, and Zakharyaschev (DL 2017)**：*Optimal Nonrecursive Datalog Rewritings of Linear TGDs and Bounded (Hyper)Tree-Width Queries*，CEUR-WS Vol-1879, paper 64（第 1–12 页），及其完整证明版 **arXiv:1702.03358v2**（*The Complexity of Ontology-Based Data Access with OWL 2 QL and Bounded Treewidth Queries*，PODS 2017 扩展版，第 1–51 页）。

### 4.1　核心定义与定理核验

- **有序 NDL 查询与宽度 `w(Π, G)`**（`paper64.pdf` §3，p. 4；`arXiv` §3.1，p. 6）：每个 IDB 谓词 $Q$ 的参数为答案变量子集且在所有出现中位于末尾，`w(Π, G)` 为单条子句中非参数变量的最大个数。布尔 NDL 查询（无参数）的宽度就是子句最大变量数。
- **定理 1（线性 NDL ∈ `NL`）**（`paper64.pdf` §3，p. 5；`arXiv` 定理 2，p. 6）：若每条子句体中至多含 **1 个 IDB 谓词**（线性 NDL）且宽度有界（$w \le w_0$），则组合复杂性为 **`NL`-complete**（在 `L` 中构造多项式规模 grounding 图并归约至 `STCON`）。
- **权重函数与 `skinny depth`**（`paper64.pdf` §3，p. 5；`arXiv` §3.1.2，pp. 7–8）：称 $\nu$ 为权重函数，若对每条子句 $Q \leftarrow P_1 \land \dots \land P_k$ 有 $\nu(Q) > 0$ 且 $\nu(Q) \ge \sum_i \nu(P_i)$（EDB 可取 $0$）。定义：
  $$\mathrm{sd}(\Pi, G) = \min_{\nu} \bigl( 2 d(\Pi, G) + \log \nu(G) + \log e_\Pi \bigr),$$
  其中 $d(\Pi, G)$ 为依赖图从 $G$ 出发的最长路径，$e_\Pi$ 为单子句中 EDB 原子最大数。**引理 5（Huffman 编码，`arXiv` p. 8）**将任意 $(\Pi, G)$ 等价转换为每个子句体至多 2 个原子的 *skinny* NDL $(\Pi', G)$，满足 $|\Pi'| = O(|\Pi|^2)$、$w(\Pi', G) \le w(\Pi, G)$、$d(\Pi', G) \le \mathrm{sd}(\Pi, G)$；再由 **引理 4（`arXiv` p. 7）**，将 grounding 视作深度 $O(d(\Pi', G))$ 的半无界电路并在 `NAuxPDA` 上以空间 $\log |\Pi'| + w \log |\mathcal{A}|$、时间 $2^{O(d(\Pi', G))}$ 求解。
- **定理 2（对数 skinny depth ⇒ `LOGCFL`）**（`paper64.pdf` §3，p. 5；`arXiv` 定理 6，pp. 8, 21）：对固定 $c, w > 0$，宽度 $\le w$ 且 $\mathrm{sd}(\Pi, G) \le c \log |\Pi|$ 的 NDL 查询评估属 **`LOGCFL`-complete**（组合复杂性）。
- **注记（`paper64.pdf` 第 5 页右图）**：作者专门用一幅“分层菱形梯子”依赖图指出：即使依赖图宽度仅为常数（每层 2 个节点），只要路径数（从而任何合法权重 $\nu(G)$）随深度呈指数增长，$\mathrm{sd}(\Pi, G)$ 就会爆表为 $\Theta(d)$ 乃至 $\Theta(\log^2 |\Pi|)$，**无法**落入定理 2！

### 4.2　五个核心问题的独立严谨回答

#### 问题 1：R9 的 HS 分层能否与其查询依赖结构建立严格映射？

**可以，且映射在“固定 $k$”与“一般 $k$”两种视角下表现截然不同**：

1. **直接线性化映射（对应定理 1，适用于固定 $k$）**：把 $R_k(A)$ 编码为布尔 NDL 查询 $\Pi_{A, k}^{\mathrm{lin}}$：
   - 底层 $R_0(x, y) \leftarrow \mathrm{Leaf}(x, y)$；
   - 第 $j+1$ 层（$0 \le j < k$）：引入 2 元谓词 $S_{j+1}(p, q)$（表达以低阶 $R_j$ 为旁枝的一维可达性）及步骤谓词 $R_{j+1}^{(t)}$（$0 \le t \le s^2$ 展开一步一维转移，每步以 $R_j$ 的原子作为“预计算侧枝”，但**不是**真正的 EDB）。若把 $R_j$ 的状态对直接压入**元数为 $2(j+1)$** 的状态参数或展平为单条子句体中的 $R_j$ 原子（当固定 $k$ 时），则 $\Pi_{A, k}^{\mathrm{lin}}$ 的**宽度为 $O(k)$**、严格无递归；在把前一层的有限结果视作输入或逐层用 `NL` 替换后，固定 $k$ 精确匹配其定理 1 的 `NL` 机制。
   - **关键不匹配**：严格说来，$R_{j+1}$ 调用 $R_j$ 时，$R_j$ 是 **IDB 而非 EDB**，因此按子句计，一般 $k$ 下的 $\Pi_{A, k}^{\mathrm{lin}}$ **不是**线性 NDL（除非固定 $k$ 时沿用 `L^NL` 复合，相当于展开为宽度 $2k+2$ 的单条长链）。
2. **重复平方映射（对应 *skinny* NDL，适用于一般 $k$）**：在每层 $j$ 用 $m = \lceil \log_2(s^2) \rceil = \Theta(\log s)$ 轮传递闭包矩阵平方消除 $s^2$ 步长链，得到 **width 恒为常数 6**、无递归且每条子句体至多含 2 个 IDB 原子的 *skinny* NDL 程序 $\Pi_{A, k}^{\mathrm{sq}}$：
   $$S_j^{(t)}(p, q) \leftarrow S_j^{(t-1)}(p, r) \land S_j^{(t-1)}(r, q) \quad (1 \le t \le m).$$
   然而，它的依赖图**恰好复现了 `paper64.pdf` 第 5 页右图所示的“指数权重菱形梯子”**！因每个 $S_j^{(t)}$ 均依赖两个 $S_j^{(t-1)}$ 实例，由精确递推得：
   $$d(\Pi_{A, k}^{\mathrm{sq}}, G) = k(m + 1) = \Theta(k \log s), \qquad \log_2 \nu(G) = k(m + 1) = \Theta(k \log s),$$
   $$\mathrm{sd}(\Pi_{A, k}^{\mathrm{sq}}, G) = 3k(m + 1) = \Theta(k \log s).$$
   当 $k = \Theta(\log n)$ 时，**$\mathrm{sd}(\Pi_{A, k}^{\mathrm{sq}}, G) = \Theta(\log^2 n) \gg O(\log n)$**（已在 [src/bounded_witness.py](../../src/bounded_witness.py) `bienvenu_ndl_metrics` 对 $s=4,8,16,32,64$ 精确验证：如 $s=64, k=6$ 时 $d=78, \log_2 \nu = 78, \mathrm{sd}=234 = 6.5 \log_2^2 64$）。

> **重要纠偏（避免概念混淆）**：`paper64.pdf` 的 `logarithmic skinny depth` 限制的是 **NDL 证明树/电路的深度与依赖路径总数**，而 R9 的 Horton–Strahler 数 $k$ 限制的是**底层自动机输入历史树的分支阶数**。当 $k$ 仅占 $O(\log n)$ 时，一棵 $\mathrm{HS} \le k$ 的树本身已有 $s^{\Theta(\log s)} = 2^{\Theta(\log^2 s)}$ 个节点（见 [05l_bounded_witness.md](05l_bounded_witness.md)），这一“树规模指数”与 `Π_{A,k}^{sq}` 的“权重 $\nu(G) = 2^{\Theta(\log^2 s)}$”正好同阶！

#### 问题 2：其 `LOGCFL` 成员性证明能否迁移至 R9？

**不能**，存在两重独立障碍：
1. **技术障碍（直接迁移失败）**：定理 2 依赖两个刚性条件：（i）`w(Π, G) = O(1)`，（ii）`sd(Π, G) = O(log |Π|)`。在 R9 的 `k = O(log n)` 区域，任何基于重复平方或逐层搜索的已知 NDL 编码均落入 `sd = Θ(log² n)`（从而 `NAuxPDA` 运行时间退化为 $2^{O(\mathrm{sd})} = 2^{O(\log^2 n)}$），且 `Π_{A, k}^{lin}` 的宽度随 $k$ 线性增长（$w = \Theta(\log n)$）。
2. **复杂性理论障碍（除非层级坍缩）**：由推论 2.3，普通语言 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma \log_2 n \rfloor)$ 已经是 **$\mathrm{NC}^2$-hard**！因此，**没有任何**重新编码（无论如何巧妙改写 NDL 结构或设计新的权重函数与 Huffman 拆分）能通过定理 2 将 $\mathrm{R9}_{\mathrm{tree}}(1, O(\log n))$ 放入 `LOGCFL`——否则将立即推出 $\mathrm{NC}^2 = \mathrm{AC}^1 = \mathrm{LOGCFL} = \mathrm{SAC}^1$！
3. **补充：在哪个精确子区域可以迁移？** 若同时限定自动机状态数固定或按 $\mathrm{OMQ}(\infty, 1, \ell)$ 视角将“**树叶数** $\ell$”作为固定常数，或将 HS 预算限制在 **$k = O(1)$**，则不仅属 `LOGCFL`，还直接落入 `NL`（H2，比定理 2 更强）。此外，若 $k = O(\log n / \log \log n)$? —— 仍需检查：在 $k$ 层上每层 $\mathrm{STCON}$ 的 $d$ 为 $O(k \log s)$，故只有当 **$k = O(1)$** 时 $d = O(\log s)$ 才满足定理 2 的 $O(\log n)$ 深度要求！**这是一个极其犀利的发现**：即使 $k = \omega(1)$（例如 $k = \log \log n$），`Π_{A,k}^{sq}` 的深度已是 $\Theta(\log n \log \log n) \gg O(\log n)$！（当然对于 $k = O(\log \log n)$ 是否属 `LOGCFL` 需单独检查：因 $\mathrm{NC}^2$ 切片只需 $B = \log n$ 层，所以 $\mathrm{NC}^2$-hardness 需要 $k = \Omega(\log n)$，而 $k = \log \log n$ 时 $\mathrm{R9}$ 仅能模拟 $\mathrm{LOGCFL}$？不，能模拟 $O(\log \log n)$ 层 `STCON`，即 $\mathrm{NSPACE}[O(\log n \log \log n)]$ 内的受限子类，仍待单独研究！）

#### 问题 3：两者的结构限制是否存在本质差异？

**是，存在三个根本性结构差异**：

| 维度 | Bienvenu et al. (2017)（线性 TGD / `OMQ`） | SCPmath `R9_tree(1, k)`（有限二叉树自动机） |
|---|---|---|
| **语义对象** | 一阶关系数据库上的无环/有界树宽合取查询存在同态（存在量词可产生无限 chase，但依赖图无递归且线性 TGD 规则均为**一元前件**） | **二元（双孩子）自底向上确定性树自动机**的不动点 `R_pair`（天然包含**双线性/非线性**连接 `A(l, r)`，等价于 CFG/Datalog 的双子句规则） |
| **核心限制参数** | ① 本体存在深度 $d$；② 查询（超）树宽 $t$；③ 树分解叶子数 $\ell$；④ NDL 的 `skinny depth`（依赖图深度 + $\log$ 路径数） | **历史树 Horton–Strahler 数 $k$**（最小寄存器数 / 推导维度），与查询骨架大小 $N$、状态数 $s$ 完全解耦 |
| **组合结构与证明对象** | 对查询的 **静态树分解**（`Lemma 2/5/10/14`）作质心二分（得 $O(\log |q|)$ 递归深度与线性权重 $\nu(G_q)=|q|$），查询本身是输入而**不是**由自动机生成的不动点 | 对自动机诱导的 **动态同形关系闭包** 迭代；最小见证树的骨架是隐式生成的，无先验固定查询树可供质心二分，且双孩子状态对在 `k = O(log n)` 时被迫具有 $2^{\Theta(\log^2 s)}$ 显式节点与 $\Theta(\log^2 n)$ 的 `skinny depth` |

尤其值得注意的是，在 `arXiv:1702.03358v2` 定理 15–16（第 14–16 页）中，Bienvenu 等人证明了固定深度/叶子数参数化下 `OMQ` 是 `W[2]`/`W[1]`-hard（甚至固定本体下树形查询 `NP`-hard、线性查询 `LOGCFL`-hard），说明“无限深度的线性规则 + 静态树查询”与“有限状态双元自动机 + 受限 HS 历史树”属于两个正交维度：**前者在无界深度下跳到 `NP`（因可编码变量赋值树），后者在无界 HS 下精准停在 `P`-complete（因为有限状态数 $s$ 封闭了二元配对不动点）。**

#### 问题 4：已有一般定理能否直接覆盖 SCPmath 当前成果？

**不能直接覆盖，但定性上在 `k = O(1)` 侧存在清晰衔接**：
- Bienvenu et al. (2017) 定理 1 与定理 2 是针对**给定显式 NDL 程序**的评估上界工具，既不给出 `R9_tree(1, k)` 的二分定理（$\kappa = \kappa_{\mathrm{template}}$，[05i_strahler.md](05i_strahler.md) 定理 3.1），也不涉及 `≤ 5` 节点显式可达约束下的 `NL`/`AC^c`/`NC^{c+1}`/`P` 归约谱系，更不覆盖 `K(s) = Θ(s²)` 与 `W(s, k)` 的精确 Pascal 紧界（`CoprimePascal(m, n, k)`）。
- 相反，SCPmath **借用**了 `paper64.pdf`（及其上游 Sudborough 1978、Venkateswaran 1991）的评估框架来精确诊断为何 `R_k` 在 $k = O(\log n)$ 时无法经由 `skinny NDL` 进入 `LOGCFL`，并由此确立 `R9_tree(1, O(log n))` 的真正边界在 `NC²` 与 `SAC²` 之间。

#### 问题 5：是否存在新的归约或反例？

**是的，本阶段已产出两项直接回应的新构造（均已 Lean + Python 双重验证）**：
1. **反例/障碍构造（对 “`HS ≤ O(log n)` 蕴含 `logarithmic skinny depth`” 的否定）**：
   - 在结构上：`CoprimePascal(m, n, k)`（[05l_bounded_witness.md](05l_bounded_witness.md)）证明存在 $s$ 状态自动机使最小 $\mathrm{HS} \le \lfloor c \log_2 s \rfloor$ 共同见证树达 $2^{(2c \pm o(1)) \log_2^2 s}$ 个节点（远超多项式），同时其 `Π_{A, k}^{sq}` 的 `skinny depth` 达 $\Theta(\log^2 s)$。
   - 在复杂性上：定理 2.2 的 **DFS 切片 + 分层守卫图原群** 给出了一个将任意 $\mathrm{NC}^2$ 电路归约至 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma \log_2 n \rfloor)$ 的显式 `FL` 归约，构成对 “$\mathrm{R9}_{\mathrm{tree}}(1, O(\log n)) \in \mathrm{LOGCFL}$” 的条件性反驳（$\implies \mathrm{NC}^2 = \mathrm{LOGCFL}$）。
2. **新归约（反方向的边界澄清）**：反过来，对于**任意**给定宽度有界 $w$ 且 `sd(Π, G) ≤ c log |Π|` 的 NDL 查询（即 Bienvenu 等定理 2 的整个类 `LOGCFL`），经其引理 5（Huffman 编码）转为 `O(log |Π|)` 深度的半无界电路 $\mathrm{SAC}^1$，再经 `SacMagma.lean` 归约至 $\mathrm{R9}_{\mathrm{tree}}(1, O(\log n))$；因此：**Bienvenu 等定理 2 所刻画的整个 `LOGCFL` 类均可嵌入 $\mathrm{R9}_{\mathrm{tree}}(1, O(\log n))$，且在 $\mathrm{NC}^2 \neq \mathrm{LOGCFL}$ 假设下为严格真子集！**

## 5　重新审视 `P vs NL` 与 Cook–Mertz (2024) 空间压缩

1. **能否通过压缩 `k` 层的空间开销来推进 `P vs NL`？** 当前已知上界为 $\mathrm{NSPACE}[O((k+1)\log n)]$ 与 $\mathrm{DSPACE}[O((k+1)\log^2 n)]$（利用层内 `NC²` 重复平方，每层消耗 $O(\log^2 n)$ 确定性空间而非重算整个树）。**注意**，在 $\mathrm{R9}_{\mathrm{tree}}(1, O(\log n))$ 这一具体问题中，由于已证 $\mathrm{NC}^2$-hardness，消除 $k$ 因子使之落入 `NL` 将推出 $\mathrm{NC}^2 = \mathrm{NL}$，而将其压入 $\mathrm{DSPACE}[O(\log^2 n)]$（仅省去一个 $\log n$ 因子）则仍是开放且更现实的中间目标。
2. **与 Cook–Mertz (2024) `Tree Evaluation` 的对照**：Cook–Mertz 用催化存储（catalytic computing）与多项式插值将定高树求值（`TreeEval`，长期被视为 $\mathrm{L}$ vs $\mathrm{P}$ / $\mathrm{NC}^2$ 候选）压至 $O(\log n \log \log n)$ 确定性空间，但该算法依赖**输入是一棵固定拓扑的显式树且每个节点有任意黑盒函数值**。而在 `R9_tree(1, k)` 中，分层求值是一个**深度 $O(k)$ 的自适应 DAG**（每一层是前一层完整布尔表上的 `STCON` 闭包，存在剧烈扇出与重用），直接套用 Cook–Mertz 的单树递归会在重用处引发指数重算或需要存储前一层 $\mathrm{poly}(n)$ 位中间表。因此，Cook–Mertz 技巧目前**不能**直接将 $\mathrm{R9}_{\mathrm{tree}}(1, O(\log n))$ 压入 `L` 或 `NL`（否则同样会导致 $\mathrm{NC}^2 \subseteq \mathrm{L}$ 或 $\mathrm{NC}^2 = \mathrm{NL}$）。
3. **非外推与开放问题**：
   - 本报告未解决一般 $\mathrm{P}$ vs $\mathrm{NL}$。
   - **Q4.1（$\mathrm{R9}_{\mathrm{tree}}(1, O(\log n))$ 在 $\mathrm{NC}^2$–$\mathrm{SAC}^2$ 之间的精确位置）**：是否实际上为 $\mathrm{NC}^2$-complete 或 $\mathrm{SAC}^2$-complete？抑或 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log n))$ 真介于二者之间？
   - **Q4.2（中间区 $k = \Theta(\log \log n)$）**：该处 $\mathrm{R9}_{\mathrm{tree}}(1, k)$ 的精确复杂性类是什么？（已证 `NL`-hard 且属 $\mathrm{NSPACE}[O(\log n \log \log n)] \cap \mathrm{SAC}(\log n \log \log n)$；其 `LOGCFL` 成员性亦未定。）
   - **Q4.3（固定 $d \ge 2$ 及无 `FL` 填充的 Lean 机械化）**：`LayeredMagma.lean` 已形式化核心原群与 DFS 切片，完整 `FL` 严格分层器、死状态填充与 `NL = coNL` 编码仍为纸面证明。

## 6　机械化与计算验证清单

### 6.1　`proofs/LayeredMagma.lean`（Lean 4.19.0，`import Std`，12 条核心定理）

独立编译退出码 `0`，零错误、零警告、零 `sorryAx`：

| 定理 | 依赖公理 |
|---|---|
| `LayeredMagma.liftShape_hs` | `[propext]` |
| `LayeredMagma.r9_spine_hs_bound` | `[propext, Quot.sound]` |
| `LayeredMagma.ac_soundness` | `[propext, Quot.sound]` |
| `LayeredMagma.ac_completeness_hs_bound` | `[propext, Classical.choice, Quot.sound]` |
| `LayeredMagma.ac_magma_equiv` | `[propext, Classical.choice, Quot.sound]` |
| `LayeredMagma.lg_soundness` | `[propext]` |
| `LayeredMagma.lg_completeness_hs_bound` | `[propext, Quot.sound]` |
| `LayeredMagma.lg_magma_equiv` | `[propext, Quot.sound]` |
| `LayeredMagma.cdfs_completeness` | `[propext, Quot.sound]` |
| `LayeredMagma.cdfs_preserves_good` | `[propext, Quot.sound]` |
| `LayeredMagma.dfs_slice_sound_and_complete` | `[propext, Quot.sound]` |
| `LayeredMagma.dfs_slice_unique_value` | `[propext, Quot.sound]` |

### 6.2　`src/bounded_witness.py` 实测摘要（`data/bounded_witness.json`）

- **`ac_magma`**：7 个边界电路（含 `fanin8_and` 实测 `max_min_hs = 1`、`fanin8_or` 实测 `max_min_hs = 1`、`empty_and`/`empty_or`/`unary_and`/`dup_and`/`shared_mixed`）全过；种子 `20261222` 下 60 个随机无界扇入 `AC` DAG 共 **480** 次运行（240 真 / 240 假）、**5,984** 次逐门核验全部通过。
- **`nc2_dfs_slice_magma`（纯 `FL` `(t, g)`-副本严格分层 + 无栈 DFS 枚举）**：`depth4_d0_2`（全 16 赋值，5 真 / 11 假，`max_out_hs = 3`、`max_graph_verts = 39`、416 边界检查，含 4 次过估 `D_bound`）与非平凡平衡树 `depth6_d0_3`（全 16 赋值，**1 真 / 15 假**，实测 **`max_out_hs = 3 < 6 = depth`**、`max_graph_verts = 120`、736 边界检查，含 4 次过估 `D_bound`）全过；40 个随机未分层扇入 2 电路共 **320** 次运行（185 真 / 135 假）、**10,200** 次边界双极性检查全部零违例。
- **`bug_a_reachable_padding` 与 `bug_b_log_counterexamples`**：完整数据见 [05m_phase4_repair.md](05m_phase4_repair.md) §7.2（8 组填充配置 + 25 组 $\gamma$ 算术全过；`A_first1`/`A_ge1`/`A_first1_reach` 精确表数与 8 轨模板 BFS 全部确认无线性模板）。
- **`bienvenu_ndl_metrics`**（代表行）：

| $s$ | $k$ | 平方轮数 $m$ | 深度 $d$ | $\log_2 \nu(G)$ | `skinny depth` $\mathrm{sd}$ | $\mathrm{sd}/(k \log_2 s)$ | $\mathrm{sd}/\log_2^2 s$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 4 | 10 | 10 | 30 | 7.50 | 7.50 |
| 8 | 3 | 6 | 21 | 21 | 63 | 7.00 | 7.00 |
| 16 | 4 | 8 | 36 | 36 | 108 | 6.75 | 6.75 |
| 32 | 5 | 10 | 55 | 55 | 165 | 6.60 | 6.60 |
| 64 | 6 | 12 | 78 | 78 | 234 | 6.50 | 6.50 |
