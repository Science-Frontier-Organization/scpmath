# 第四阶段专项修复与对抗性审查报告（针对提交 `fc30f00`）

本报告完整记录对 SCPmath 第四阶段公开提交 `fc30f00`（标签 `phase4-r9-2026-12-22`）及其上游第三阶段/第二阶段依赖链的专项修复与对抗性审查结果。本次审查逐项核验了独立审查指出的两项重大问题（**漏洞 A** 与 **漏洞 B**），并在全链条 `NC²`-hardness 审计中额外检出并修复了一项 `FL` 一致性缺陷（**漏洞 C**），同时完成了 `NL-Depth(O(log n))` 规范定义审查（**审查 D**）与 $W(s, k)$ 紧界常数与量词审查（**审查 E**）。

**状态声明**：本报告保留全部原始错误、成因分析、修复前后对比与证明边界，不掩盖历史缺陷，**不宣称解决一般 $\mathrm{P}$ vs $\mathrm{NL}$**，**不启动第五阶段研究**，**尚无外部同行审定**。所有新增机械化定理见 [proofs/Phase4Repair.lean](../../proofs/Phase4Repair.lean)（Lean 4.19.0，仅 `import Std`，**25 条**定理，零 `sorryAx`）。

> **复核修订记录（针对提交 `5abb49a` 的独立复核意见）**：
> 1. **核心衔接修复（`liftShape` 3 节点樱桃与端到端 Lean 桥接）**：原 `LayeredMagma.lean` 与 `Phase4Repair.lean` 中 `liftShape .leaf` 误取 5 节点树（`.node .leaf (.node .leaf .leaf)`，无法在 `stepU` 下生成 `V`），且原 `pad_lift_spine_hs_bound` 先假定同形树对已有 $\mathrm{HS}\le B+1$ 再做重复提升。现已将两文件中的 `liftShape .leaf` 统一修正为 **3 节点樱桃 `.node .leaf .leaf`**（保留 5 节点树专作脊柱底座 `W`），并在 [Phase4Repair.lean](../../proofs/Phase4Repair.lean) 中新增 **`magma_to_pad_index_family`** 等 6 条定理：直接从带标签原群生成树（`HS ≤ B + 1`）出发，经单次樱桃提升与 `PadState` 嵌入证出 $(t, V) \in R_{B+2}(A^{(P)})$（与复核报告之 $B=1$ 双守卫边 `v0 → v1 → v2` 最小 `HS = 3` 实例精确吻合！），并将同一对树接上 5 节点 `W` 底座一次证出 `HS ≤ B + 3`、逐位精确读出与单射答案表。
> 2. **六项精确表述与回归同步修正**：统一漏洞 C 说明（“旧构造依赖精确门深度表，未证明满足 `FL`”）、修正 DFS 顶点数上界为 **$3(3^{H+1}-1)/2$**（完全二叉展开 $H=1\dots 4$ 精确达 `12, 39, 120, 363`）、修正 $U = s(s+1)/2-1 \le s^2$（非 $s^2/2$）、修正 `CoprimePascal` 字母表规模为 $(m+n)(k+1)+1$（仅内部转移忽略标签）、修正 `A_ge1` 随机下界索引为前缀长度 $\ell\in\{0,\dots,m\}$ 与回答 $\mathbf{1}[q<\ell]$、为 `exact_s_checks` 增设真正包含填充死状态的独立 $Q_{\mathrm{full}}^2$ 全状态对 DP，并采用纯整数 $d_0=\lceil\log_2 N\rceil, D=a d_0^{c+1}, B=a d_0^c$ 简化 `FL` 填充参数。

---

## 0　总览与波及范围矩阵

| 编号 | 原始位置（`fc30f00`） | 问题概述 | 真实波及范围 | 修复方法与证据 | 对核心结论的影响 |
|---|---|---|---|---|---|
| **漏洞 A** | [05k_logcfl_boundary.md](05k_logcfl_boundary.md) §2.3 | 用“孤立死状态”将自动机规模填充至 $N^K$，直接违反全状态 $\le 5$ 节点显式生成见证要求 | 仅 `05k` §2.3；核查 `05h` 引理 A/E 与 `05j` L6 均独立合法（`05j` L6 偶数 $s$ 已用可达 $D'$） | 改用**可达死状态填充 `PadState`**（5 节点显式见证 + 严格满同态投影）并给出**历史字母表填充 `AlphaPad`** 备选方案；补齐 $\gamma, K, N\ge 4$ 取整与小 $N$ 查表（Lean 已核验 9 条定理） | `NC^{c+1}`-hardness 与全状态 $\le 5$ 节点见证在大字母表显式自动机模型下**严格保留**（明确不得外推至固定常数字母表） |
| **漏洞 B** | [05i_strahler.md](05i_strahler.md) §1、定理 3.1(2)；传播至 [05k_logcfl_boundary.md](05k_logcfl_boundary.md) §1 | 将“不存在产生 $\Theta(N)$ 线性需求的可重复脊柱模板”错误等价于“存在 $O(1)$ 常数摘要界”；`05k` §1 另有一处正否极性反转 | **`05i` §1 与定理 3.1(2)**、**`05k` §1** 命中；`05`/`05b`/`05d`/`05e`、`05g` 定理 2（写明 $\Theta(N)$ vs $o(N)$）、`05h`、`05j` 均未受污染 | 构造并 Lean 形式化两个 5 状态二元反例 $A_{\mathrm{first1}}$、$A_{\mathrm{ge1}}$（及 $\le 3$ 节点全可达变体 $A_{\mathrm{first1}}^{\le 3}$），实证 $\Theta(\log N)$ 精确空间且无 8 轨模板；**将 `05i` 定理 3.1(2) 修正降级为 $B_{\le,k}(N)=o(N)$**；修正 `05k` §1 语言定义与极性 | **实质修正**：原 `05i` 定理 3.1(2) 之 “$O_{s,k}(1)$ 表数上界”撤回；`R9_tree(1,k)` 回到原始线性需求（$\Theta(N)$ vs $o(N)$）口径，**H1–H4、$\kappa=\kappa_{\mathrm{template}}$、$K(s)=\Theta(s^2)$ 与 `NC²`-hardness 严格保留**；另立 `R6_{tree,const}(1,k)` 为开放问题 |
| **漏洞 C**（扩审新检） | [05k_logcfl_boundary.md](05k_logcfl_boundary.md) §2.3 第 1 步；[src/bounded_witness.py](../../src/bounded_witness.py) `strict_layer_circuit` | 旧构造依赖按门深度 $d(g)$ 构造的整张深度表再插直通门 `ID`，**未证明满足 `FL`** | `05k` §2.3 与 `bounded_witness.py` 第 3 部分 | 改用标准 `FL` **`(t, g)`-副本严格分层**（避免计算精确门深度，规模 $(D+1)M$）与无栈 `FL` `(p, ctx)` 路径遍历；语义由 Lean `copyLayer_correct` 核验，工作空间单独给出论证 | 补齐完整 `FL` 归约链；`NC^{c+1}`-hardness **无须降级** |
| **审查 D** | [05k_logcfl_boundary.md](05k_logcfl_boundary.md) §3.1 | $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log n))$ 定义过于简略，缺少一致性、扇入、嵌套、否定处理与既有预言机电路文献对照 | `05k` §3.1、`09f` | 补齐完整形式定义、双轨正负线 Immerman–Szelepcsényi 证明、与 Cook (1985) `NC¹(NL)` / Wilson (1987/1990) 之关系及非过度宣称声明 | 仅作描述性简写类定位，不宣称为公认新复杂性类 |
| **审查 E** | [05l_bounded_witness.md](05l_bounded_witness.md) §3.1–§3.2、§5.2 | 需核验固定 $k$ 隐含常数不可外推至增长 $k$、`CoprimePascal` 真实状态数与精确 $s$ 填充、量词一致性及 DAG vs 显式树区分 | `05l` §3、§5.2 | 改用 1 节点叶可达死状态填充至精确 $s\ge 5k+6$；给出精确非渐近双侧界 $2c\log_2^2 s - 3c\log_2 s\log_2\log_2 s - O_c(\log_2 s) \le \log_2 W \le 2c\log_2^2 s - c\log_2 s\log_2\log_2 s + O_c(\log_2 s)$；精确整数表扩展至 $s=2^{100}$ | 紧界结论全部成立且显著收紧次阶误差项；显式对齐一般 $s$ 状态模型与量词 |

---

## 1　漏洞 A：多项式填充与 $\le 5$ 节点全状态可达性的冲突

### 1.1　原始错误与原因

在 `fc30f00` 的 [05k_logcfl_boundary.md](05k_logcfl_boundary.md) §2.3 第 4 步中，为对任意固定常数 $\gamma > 0$ 将 `NC²` 切片预算 $k_{\mathrm{need}} = B + 3$ 压入 $\lfloor \gamma \log_2 n \rfloor$，原文本写出：

> “可进一步用孤立死状态进行 `FL` 多项式填充使 $n = N^K$ ... 在 `FL` 内向自动机填充 $N^K$ 个无害死状态”

**根因**：孤立死状态不在任何无标记树的值域中，直接破坏了第二阶段 [05h_tree_pair.md](05h_tree_pair.md) 的核心前提——**每个状态 $q \in Q$ 均具有至多 $5$ 个节点的显式无标记生成树见证**。

### 1.2　两种严格修复方案

#### 方案一（主修复）：可达死状态填充 `PadState`（适用于 `05h` 自动机 $A(S, \star, B, t)$）

给定第二阶段 `GEN` 自动机 $A = A(S, \star, B, t)$（状态集 $Q = S \sqcup \{L, V, W, A, D\}$，字母表 $\Sigma_X = S \sqcup \{V, W, A, D\}$）与任意填充整数 $P \ge 0$，定义填充自动机 $A^{(P)}$：

- **状态集**：$Q^{(P)} = Q \sqcup \{D_0, \dots, D_{P-1}\}$（$|Q^{(P)}| = |Q| + P$）。
- **历史字母表**：$\Sigma_X^{(P)} = \Sigma_X \sqcup \{d_0, \dots, d_{P-1}\}$（$|\Sigma_X^{(P)}| = |\Sigma_X| + P$）。
- **投影**：$\pi_Q(q) = q$（$q\in Q$）、$\pi_Q(D_i) = D$；$\pi_\Sigma(x) = x$（$x\in\Sigma_X$）、$\pi_\Sigma(d_i) = D$。
- **全定义确定性转移**：
  1. 叶节点：一律输出 $L$；
  2. 新增可达规则：对每个 $0 \le i < P$，仅当 $(q_l, q_r, x) = (L, V, d_i)$ 时，无标记输出 **$D_i$**；
  3. 其余全部无标记转移：$\delta_0^{(P)}(q_l, q_r, x) = \delta_0(\pi_Q(q_l), \pi_Q(q_r), \pi_\Sigma(x))$（自动落在原 $Q$ 内）；
  4. 有标记转移：$\delta_1^{(P)}(q_l, q_r, x) = \delta_1(\pi_Q(q_l), \pi_Q(q_r), \pi_\Sigma(x))$（仅 $(W, V) \mapsto A$，其余 $\mapsto D$）；
  5. 输出：$\mathrm{out}^{(P)}(q) = \mathrm{out}(\pi_Q(q))$（仅原态 $A$ 输出 $1$）。

**逐项证明**（已在 [proofs/Phase4Repair.lean](../../proofs/Phase4Repair.lean) 第 1 部分机械化核验）：

1. **全定义与确定性**：`padStepU` / `padStepM` 为完备无冲突全函数，每一三元组输出唯一状态。
2. **全状态 $\le 5$ 节点显式见证**（`pad_all_states_reachable_le_5`）：原状态 $q\in Q$ 沿用 [05h](05h_tree_pair.md) 引理 A 的 1/3/5 节点见证（全部字母嵌入 $\Sigma_X \hookrightarrow \Sigma_X^{(P)}$）；每个新增死状态 $D_i$ 由显式 5 节点树 $\mathrm{node}(d_i, \mathrm{leaf}(V), \mathrm{node}(V, \mathrm{leaf}(V), \mathrm{leaf}(V)))$ 无标记生成。
3. **严格满同态不变性**（`pad_evalU_proj`、`pad_evalM_proj`、`pad_ansTable_proj`）：因为 $\pi_Q(D_i) = D = \delta_0(L, V, D)$ 且 $D$ 在原机中为严格吸收死态（作为任一孩子时 $\delta_0, \delta_1$ 恒输出 $D$），故对**任意**树 $T$ 与位置 $p$ 有：
   $$\pi_Q(\mathrm{eval}_0^{(P)}(T)) = \mathrm{eval}_0(\pi_\Sigma(T)), \qquad \pi_Q(\mathrm{eval}_1^{(P)}(T, p)) = \mathrm{eval}_1(\pi_\Sigma(T), p),$$
   从而 $\mathrm{Ans}^{(P)}(T) = \mathrm{Ans}(\pi_\Sigma(T))$。结合反向嵌入 $\iota: \Sigma_X \hookrightarrow \Sigma_X^{(P)}$（`pad_ansTable_embed`），对**每一棵**骨架 $\sigma$：
   - **答案表集合完全相等**（`pad_ansTable_set_eq`）；
   - YES/NO 结果、否例 $\le 3$ 表上界、正例线性 `INDEX` 编码与 $\mathrm{HS}$ 均严格不变；
   - **无意外同形兼容性泄漏**（`pad_rpairLe_orig_iff`）：对所有 $k\ge 0$ 与原状态对 $(p, q)\in Q^2$，$(p, q)\in R_k(A^{(P)}) \iff (p, q)\in R_k(A)$。特别地，$(D_i, \cdot)$ 与 $(\cdot, D_i)$ 在下一步必塌缩至 $(D, \cdot)$ / $(\cdot, D)$，绝不能生成 $(t, V)$、$W$ 或 $A$；
   - **HS 不增**（`pad_lift_spine_hs_bound`）：正例经 `liftShape` 与左脊柱重复后仍保持 $\mathrm{HS} \le B + 3$。

#### 方案二（备选方案）：冗余历史字母表填充 `AlphaPad`

对**任意**全定义确定性树自动机 $A$（不仅限于 `05h`），选定任一既有符号 $x_0 \in \Sigma_X$，添加 $P$ 个冗余字母 $d_0, \dots, d_{P-1}$，使其全部叶/内点/有标记转移与 $x_0$ 完全一致。`Phase4Repair.lean` 中 `alphaPad_ansTable_set_eq` 与 `alphaPad_reach_le_preserved` 证明：状态数不增、逐骨架答案表集合不变、且原有全状态 $\le c$ 节点可达性原样保留。

**字母表边界声明**：方案一与方案二**均增大了历史字母表规模 $|\Sigma_X|$**（随输入规模多项式增长），属于显式大字母表自动机模型。**严禁**将此填充结果直接外推至**固定常数历史字母表**（如 $\Sigma_X = \{0, 1\}$）模型；固定字母表下全状态 $\le 5$ 节点可达在计数上本就不可能容纳超过 $O(1)$ 个可达状态（$|Q| \le \sum_{c\in\{1,3,5\}} C_{(c-1)/2} |\Sigma_X|^c = O(1)$）。

### 1.3　任意固定 $\gamma > 0$ 的纯整数参数算术、`FL` 可构造性与小 $N$ 处理

为避免在 `FL` 中对实数对数的高次幂取整，采用纯整数参数（`NC^{c+1}`，$c \ge 1$，$N \ge 4$）：

1. 令 $d_0 := \lceil \log_2 N \rceil$（仅由输入长度位宽直接得出），取充分大固定整数 $a$ 使电路深度上界不超过 $D := a d_0^{c+1}$；切片数精确整除为 $B := a d_0^c$。因 $N \ge 4$ 时 $\log_2 N \ge 2$ 且 $d_0 < \log_2 N + 1 \le \frac{3}{2}\log_2 N$，所需总分支阶数满足：
   $$k_{\mathrm{need}} = B + 3 \le a \left(\frac{3}{2}\right)^c (\log_2 N)^c + 3 \le \left(a \left(\frac{3}{2}\right)^c + 3\right)(\log_2 N)^c.$$
2. 固定常数整数：
   $$K := \left\lceil \left(\frac{a (3/2)^c + 4}{\gamma}\right)^{1/c} \right\rceil + 1.$$
3. 在 `FL` 内设填充量 $P = N^K$（直接输出 $D_0, \dots, D_{N^K - 1}$ 与 $d_0, \dots, d_{N^K - 1}$），此时显式编码长度 $n = |\langle A^{(P)} \rangle| \ge |Q^{(P)}| > N^K$（严格 $\mathrm{poly}(N)$），故 $\log_2 n > K \log_2 N$，从而：
   $$\gamma (\log_2 n)^c > \gamma K^c (\log_2 N)^c \ge \left(a \left(\frac{3}{2}\right)^c + 4\right)(\log_2 N)^c > k_{\mathrm{need}} + 1.$$
   取下整即严格得：
   $$k_{\mathrm{need}} = B + 3 \le \lfloor \gamma (\log_2 n)^c \rfloor \qquad (\text{对一切 } N \ge 4 \text{ 成立}).$$
4. **小规模实例（$N < 4$）**：输入长度至多 3 位，仅存在有限个实例；`FL` 归约器内置常数规模查表，直接将 $N < 4$ 的正例/否例映射为固定的正例/否例常规模板自动机（其本身亦满足 $\le 5$ 节点可达与 $k_{\mathrm{need}} \le \lfloor \gamma (\log_2 n)^c \rfloor$；若固定常规模板 $n_0$ 不足以令 $\lfloor \gamma (\log_2 n_0)^c \rfloor \ge k_0$，则一次性对其应用方案一 `PadState` 填充至足够大的常数 $n_0'$ 即可！）。
5. **`FL` 可构造性**：转导器只需维护常数个 $O(\log N)$ 位计数器（遍历 `0 .. N^K - 1`，因 $K$ 为固定常数），逐条吐出状态表、字母表、转移表与每个状态的显式 $\le 5$ 节点见证树。**完全无须计算 $n$ 的精确位长或运行指数级搜索**。

---

## 2　漏洞 B：常数摘要空间与“无可重复线性脊柱模板”的错误等价

### 2.1　原始错误、成因与波及范围审查

在 `fc30f00` 的 [05k_logcfl_boundary.md](05k_logcfl_boundary.md) §1 第 1 条中，原文本将 $\mathrm{R9}_{\mathrm{tree}}(1, k)$ 写为判定是否输出“有界（存在常数摘要界）”，并称其等价于“不存在 $\mathrm{HS} \le k$ 的可重复单标记可分脊柱模板”。追根溯源，**这一错误实际来自第三阶段 [05i_strahler.md](05i_strahler.md) §1 第 11 行与定理 3.1(2)**（误称无 $\mathrm{HS}\le k$ 模板时，每个 $\mathrm{HS}\le k$ 骨架上不同答案表数至多为 $C(s, k)$，即 $O_{s,k}(1)$），且 `05k` §1 还同时把“输出有界 = NO 线性”与“YES = 线性模板存在”的极性混写在一起。

经逐文件全面核查，波及范围如下：

| 文件 | 是否命中漏洞 B | 核查证据 |
|---|---|---|
| [05_local_codes.md](05_local_codes.md)（C1–C4） | **未命中** | 明确写明无证书时为 $O(\log(N+1))$（含常数及更慢增长），非 $O(1)$ |
| [05b_anchors.md](05b_anchors.md) / [05d_background.md](05d_background.md) / [05e_dense.md](05e_dense.md) | **未命中** | 均针对线性 $\Theta(N)$ vs $O(\log N)$（或 $O(N^\alpha \log N)$）判定 |
| [05g_p_vs_nl.md](05g_p_vs_nl.md) 定理 2 | **未命中** | 定理 2 仅声称 `(i) 存在模板 ⟺ (ii) B_≤(N) = Θ(N)`，反向证明依赖至少 $2^{\epsilon N}$ 张表（线性位） |
| [05h_tree_pair.md](05h_tree_pair.md) 引理 A–E、定理 F | **未命中** | 否例通过具体构造证明 $\le 3$ 表（严格 $\subset o(N)$），定理 F 沿用 `05g` 定理 2 的线性判定口径 |
| [05j_pair_witness.md](05j_pair_witness.md) L1–L6 | **未命中** | L4 对特定 $A_{m,n}$ 在 $\mathrm{HS}\le mn$ 上直接证明 $\le 4$ 表（严格 $\subset o(N)$） |
| **[05i_strahler.md](05i_strahler.md) §1、定理 3.1(2)** | **直接命中** | 误将 `05g` 定理 2 反向弱化为 “$\le C(s, k)$ 张表 / $O_{s,k}(1)$”；现**严格修正降级为 $B_{\le,k}(N) = o(N)$** |
| **[05k_logcfl_boundary.md](05k_logcfl_boundary.md) §1** | **直接命中** | 继承 `05i` 的错误并反转极性；现修正为标准线性信息需求语言（YES = 存在 $\mathrm{HS}\le k$ 可重复脊柱模板） |
| `proofs/*.lean`（修复前 19 份） | **未命中** | 无任何 Lean 定理声称“无模板 $\implies O(1)$” |
| `src/*.py`（修复前 69 份） | **未命中** | 仅检测具体构造小表数与 4/8 轨模板存在性；现已永久新增 $A_{\mathrm{first1}}/A_{\mathrm{ge1}}$ 回归 |

### 2.2　严格反例构造：`A_first1`、`A_first1_reach` 与 `A_ge1`

构造 5 状态、二元字母表 $\{0, 1\}$、全定义确定性自底向上二叉树自动机 **$A_{\mathrm{first1}}$**（语义：在左脊柱二进制串上查询被标记位是否为**第一个 `1`**）：

- **状态与输出**：$Q = \{L, Z, O, Y, D\}$，仅 $\mathrm{out}(Y) = 1$，其余为 $0$。
- **叶转移**：一律 $\mapsto L$。
- **无标记转移 $\delta_0(q_l, q_r, x)$**：$(L, L, 0)\mapsto Z$，$(L, L, 1)\mapsto O$，$(Z, L, 0)\mapsto Z$，$(Z, L, 1)\mapsto O$，$(O, L, \_)\mapsto O$，$(Y, L, \_)\mapsto Y$，其余 $\mapsto D$。
- **有标记转移 $\delta_1(q_l, q_r, x)$**：仅 $(L, L, 1)\mapsto Y$ 与 $(Z, L, 1)\mapsto Y$，其余（含一切叶节点）$\mapsto D$。

同时定义两个变体：
1. **阈值变体 $A_{\mathrm{ge1}}$**（语义：被标记位是否位于**第一个 `1` 或其后**）：仅在 $\delta_1$ 中新增 $(O, L, \_)\mapsto Y$，其余完全相同。
2. **全状态 $\le 3$ 节点可达变体 $A_{\mathrm{first1}}^{\le 3}$**：增设符号 `2, 3` 且仅 $(L, L, 2)\mapsto Y$、$(L, L, 3)\mapsto D$，其余同 $A_{\mathrm{first1}}$（使全部 5 个状态均可由至多 3 节点无标记树显式生成）。

**已证明并 Lean 机械化的精确性质**（[proofs/Phase4Repair.lean](../../proofs/Phase4Repair.lean) 第 2 部分）：

1. **左梳骨架上的精确 $\Theta(\log N)$ 零误差空间**：对任意 $m \ge 1$，左梳骨架 $S_m = \mathrm{leftComb}(m)$ 满足 $|S_m| = 2m + 1$ 与 $\mathrm{HS}(S_m) = 1$（`leftComb_size`、`leftComb_hs`）。$A_{\mathrm{first1}}$ 与 $A_{\mathrm{ge1}}$ 在 $S_m$ 上**恰好**产生 $m + 1$ 张两两不同的单标记答案表（下界 `f1_leftComb_exact_lower`、`ge1_leftComb_exact_lower`；上界 `f1_ansTable_in_list`、`ge1_ansTable_in_list`），故精确零误差摘要空间为 $\lceil \log_2(m+1) \rceil = \Theta(\log N) \neq O(1)$。
2. **任意骨架上的对数上界（无线性需求）**：对**任意**骨架 $S$（哪怕 $\mathrm{HS}$ 无界！），$A_{\mathrm{first1}}$ 与 $A_{\mathrm{ge1}}$ 的不同答案表总数均 $\le \mathrm{leftDepth}(S) + 1 \le |S|$（其中 `f1_evalM_unique_Y` 证唯一 `.Y` 位点，`ge1_evalM_downward` 证向下封闭前缀族）。因此对一切 $k \ge 1$：
   $$B_{\le, k}(N) = \Theta(\log N) = o(N), \qquad \text{故 } \kappa = \infty,\ \text{不存在任何 8 轨可重复脊柱模板！}$$
3. **随机逐问误差下依然排除 $O(1)$（针对 $A_{\mathrm{ge1}}$，自包含证明）**：注意 $A_{\mathrm{first1}}$ 在公币逐问误差 $\varepsilon \in (0, 1/2)$ 下仍存在 $O(1)$ 位指纹协议（只需哈希第一个 `1` 的编号，答 $1$ 当且仅当询问位置指纹匹配，单向碰撞率可控）；**但阈值变体 $A_{\mathrm{ge1}}$ 在左梳 $S_m$ 上编码了单向 Greater-Than（$\mathrm{GT}_m$）问题**，可通过如下 4 步自包含论证给出 $\Omega_\varepsilon(\log m / \log\log m) = \omega(1)$ 位下界：
   - 设前缀长度 $\ell \in \{0, \dots, m\}$（**$\ell = 0$ 恰对应全零表**；$\ell \in \{1, \dots, m\}$ 对应自根起前 $\ell$ 个脊柱节点输出 $1$ 的前缀表），询问位置 $q \in \{0, \dots, m-1\}$，目标答案为 $\mathbf{1}[q < \ell]$。设单向公币协议消息长 $b$ 位，对任意 $\ell, q$ 满足 $\Pr_U[D(E(\ell, U), U, q) \neq \mathbf{1}[q < \ell]] \le \varepsilon < 1/2$。
   - 取独立公币副本数 $t = \lceil \frac{2}{(1 - 2\varepsilon)^2} \ln(4 h) \rceil = O_\varepsilon(\log\log m)$，其中 $h = \lceil \log_2(m+1) \rceil$，并行发送 $t b$ 位消息并做多数投票 $D'$。由 Hoeffding 不等式，对每个固定 $(\ell, q)$，错误概率 $\le 1 / (4 h)$。
   - 对每个固定 $\ell$，其标准二分查找在正确回答下依次询问的路径 $(q_1(\ell), \dots, q_h(\ell))$ **仅依赖 $\ell$ 而独立于公币 $U'$**。对该路径上的 $h$ 次询问应用并集界，全部答对从而精确恢复 $\ell$ 的概率 $\ge 1 - h \cdot \frac{1}{4h} = \frac{3}{4}$。
   - 对均匀 $L^* \in \{0, \dots, m\}$ 应用 Fano 不等式：$t b \ge I(L^*; M' \mid U') \ge \frac{3}{4}\log_2(m+1) - h_2(1/4)$，故 **$b = \Omega_\varepsilon(\log N / \log\log N) = \omega(1)$**（同时仍严格满足 $O(\log N) = o(N)$ 且无线性模板）！

   因此无论采用确定性零误差还是公币逐问随机误差，“无线性模板 $\iff O(1)$”均不成立。

> **概念严格分层**：必须严格区分 $O(1)$、$O(\log N)$（含 $\Theta(\log N)$ 与 $\Theta(\log N / \log\log N)$）、$o(N)$、$\Omega(N)$ 与 $\Theta(N)$。此前仓库在词历史中把“$O(1)$ vs $\Omega(\log N)$”单独命名为 **$\mathrm{R6}_{\mathrm{det,const}}$**（`05g` 定理 3），而将“$\Theta(N)$ vs $o(N)$”命名为 **$\mathrm{R9}$**。树历史下同理：
> - **$\mathrm{R9}_{\mathrm{tree}}(1, k)$**：判定线性信息需求 $\Theta(N)$（存在 $\mathrm{HS}\le k$ 的 8 轨可重复脊柱模板）vs 次线性 $o(N)$（不存在此类模板）。**所有 H1–H4、$\kappa=\kappa_{\mathrm{template}}$、$K(s)=\Theta(s^2)$、$\mathrm{NC}^{c+1}$-hardness 均针对此标准语言严格成立！**
> - **$\mathrm{R6}_{\mathrm{tree,const}}(1, k)$**（新标为开放问题）：判定 $O(1)$ vs $\omega(1)$。由 $A_{\mathrm{first1}}$ 与 $A_{\mathrm{ge1}}$ 知其严格不同于 $\mathrm{R9}_{\mathrm{tree}}(1, k)$，待后续研究。

### 2.3　`05i` 定理 3.1(2) 的修正与等 `HS` 区间细节收紧

原 [05i_strahler.md](05i_strahler.md) 定理 3.1(2) 声称“若不存在 $\mathrm{HS}\le k$ 的可重复脊柱模板，则答案表总数至多 $C(s, k)$（$O_{s,k}(1)$）”。**现正式撤回该过强陈述，修正为**：

> 若 $A$ 不存在 $\mathrm{HS} \le k$ 的可重复单标记可分脊柱模板，则 $B_{\le, k}(N) = o(N)$（同时对任意固定 $\varepsilon \in (0, 1/2)$ 有 $B_{\varepsilon, k}^{\le}(N) = o(N)$）。

**逻辑闭合核验（为何 `o(N)` 证明严格成立）**：反证假设 $B_{\le, k}(N) \neq o(N)$，即存在常数 $\epsilon > 0$ 与无穷多棵满足 $\mathrm{HS}(S_N) \le k$ 的骨架使答案表数 $\ge 2^{\epsilon N}$。此时 `05g` 定理 2 的修正版簇划分（重置为 0，`|B| ≤ 3N/k`）与活跃簇路径界（`a(u) + 2 ≤ 4·2^{L(u)}`）严格给出长度 $L = \Omega(\log N)$ 的串联活跃单洞段路径；取 $N$ 足够大使得 $L \ge (k+1)R + k$（其中 $R = R_{\mathrm{Ramsey}}(s)$），由 `Strahler.monotone_const_subinterval` 得长度 $R$ 的等 HS 子区间 $f(i) \equiv h^* \le k$。因主脊柱进入 $D_{a+1}$ 时已携带 $\mathrm{HS} = f(a) = h^*$，该子区间内**任一处**出现 $\mathrm{HS} \ge h^*$ 的旁枝均会立即迫使 `hsStep(h*, ≥ h*) ≥ h* + 1 > h*`，与 $f(i) \equiv h^*$ 矛盾！故 $[a, a+R]$ 内**全部旁枝**均严格满足 $\mathrm{HS} < h^*$。直接在此区间做 Ramsey 抽取并结合 `repeatCtxHS_stabilize`，即得合法的 $\mathrm{HS} \le h^* \le k$ 可重复单标记可分脊柱模板，矛盾！（注意：此处 `κ(A) = κ_template(A)` 依然精确成立，因为 $\kappa(A)$ 的定义本就是“存在线性信息需求的最小 $k$”，而非“非常数摘要的最小 $k$”！）

---

## 3　`NC²`-Hardness 全 8 步归约链条审查（含漏洞 C 修复）

将 `NC^{c+1}`（特别地 $c = 1$ 即 `NC²`）到普通语言 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma (\log_2 n)^c \rfloor)$ 的完整归约拆解为 8 个独立步骤逐一审计。

### 3.1　额外检出的漏洞 C：`strict_layer_circuit` 深度表分层未证明满足 `FL`

在 `fc30f00` 的 [05k_logcfl_boundary.md](05k_logcfl_boundary.md) §2.3 第 1 步与 [src/bounded_witness.py](../../src/bounded_witness.py) 中，原实现通过预先构造整张门深度表 $d(g)$ 再插入直通门 `ID` 进行严格分层。**对抗审查发现**：旧构造依赖精确门深度表，**未证明满足 `FL`**（仅在有界深度/特殊格式下易于直接求值；在一般未分层 DAG 上计算精确门深度并无已知对数空间算法）。同样，Python 原 `build_dfs_slice_graph` 使用了显式 `stack` 与 `seen_verts`，未演示无栈 `FL` 枚举。

**修复**：
1. 改用标准 **`(t, g)`-副本严格分层**（避免计算精确门深度！设电路附带整数深度上界 $D = a d_0^{c+1}$，对每个 $t\in\{0,\dots,D\}$ 与原门 $g\in\{0,\dots,M-1\}$ 均输出一个副本）：
   - $t = 0$：输入/常量门保留原类型，其余门置 `const0`；
   - $t \ge 1$：输入/常量门置 `ID((t-1, g))`，`NOT(u)` / `AND(u, v)` / `OR(u, v)` 直接连向上一层副本 `(t-1, u)` / `(t-1, v)`；
   - 输出门取 `(D, g_{\mathrm{out}})`。
   **语义与工作空间分离论证**：Lean 4.19.0 定理 `Phase4Repair.copyLayer_correct` 机械核验了语义等价（只要 `f2Depth C g ≤ t` 即有 `copyLayerEval C x t g = f2Eval C x g`）；转导器工作空间单独由纸面论证——只需维护嵌套循环计数器 `(t, g)` 与原电路读取指针（总位宽 $O(\log(DM)) = O(\log N)$），无须任何门深度表或递归栈。
2. 切片 DFS 图采用**无栈无集合 `FL` 路径枚举**（已在 `bounded_witness.py::build_dfs_slice_graph_fl` 实现）：枚举所有 $|p| \le H$ 的方向位串 `p` 与长度等于 `popcount(p)` 的左侧返回上下文 `ctx`，每步仅用 $O(1)$ 个寄存器 `(cur_t, cur_g)` 沿 `p` 逐位解析当前门编号。

### 3.2　8 步全链条逐项审计表

| 步骤 | 映射 | 可靠性与完备性（正/否例） | 输出规模与编码长度 | `FL` 一致性 | $\mathrm{HS}$ 上界 |
|---|---|---|---|---|---|
| 1 | `L`-uniform `NC^{c+1}` 电路 $C$（$M = \mathrm{poly}(N)$, 整数深度界 $D = a d_0^{c+1}$） | 保持原布尔语义；输入 $x$ 为 $N$ 位串（$N < 4$ 查表） | $O(M)$ | 给定标准 `L`-uniform `NC^{c+1}` 族定义 | — |
| 2 | `(t, g)`-副本严格分层电路 $C_{\mathrm{lay}}$（漏洞 C 已修） | `Phase4Repair.copyLayer_correct`：$\mathrm{eval}(t, g) = \mathrm{eval}(g)$（$\forall t \ge d(g)$） | $(D+1)M = \mathrm{poly}(N)$ | 纯嵌套 `(t, g)` 扫描，避免计算深度，严格 `FL` | — |
| 3 | 按 $d_0 = \lceil \log_2 N \rceil$ 切片得 $B = a d_0^c$ 层子电路 | 边界值双向传递 | 精确整除 $B = a d_0^c$ | 整数除法 `t // d_0`，`FL` | — |
| 4 | 无栈有限 DFS 图族 $L = \{H_{j, g}\}$（双极性 `True`/`False` 守卫） | `LayeredMagma.dfs_slice_sound_and_complete` & `dfs_slice_unique_value`：每层每门恰好唯一极性可达 | 每图 **$\le 3(3^{H+1}-1)/2 = O(N^{\log_2 3})$** 顶点（含 `eval`, `ret false`, `ret true` 三类顶点） | 无栈枚举 `(p, ctx)`（总长 $O(\log N)$ 位）+ 逐位走 `p` 解析门，严格 `FL` | — |
| 5 | 分层守卫图单值原群 $M_{\mathrm{LG}}(L)$ | `LayeredMagma.lg_magma_equiv`：$\mathrm{node}(j, g, u) \in \langle B \rangle \iff \mathrm{ActiveReach}(L, j, g, u)$ | 元素数 $O(|V(L)| + |E(L)|) = \mathrm{poly}(N)$，乘法表 $\mathrm{poly}(N)$ | 按边索引 `idx` 独立打标，常数寄存器逐对输出，严格 `FL` | $C(x)=1 \implies \exists T,\ \mathrm{HS}(T) \le B + 1$（`lg_completeness_hs_bound`） |
| 6 | 第二阶段树自动机 $A(M_{\mathrm{LG}}, \mathrm{target})$（[05h](05h_tree_pair.md)） | `TreeGen` 引理 A/B/C/D：正例经 **3 节点樱桃** `liftGenTree` 得同形 $(t, V)$，否例全骨架 $\le 3$ 表 | 状态数 $|S| + 5 = \mathrm{poly}(N)$，字母表 $|S| + 4$ | 逐三元组输出表，严格 `FL` | 同形 $(t, V)$ 精确落于 **$R_{B+2}$**（`magma_to_pad_rpair`）；接 5 节点 `W` 底座得 **`HS ≤ B + 3`** |
| 7 | `PadState` 可达死状态填充 $A^{(P)}$（$P = N^K$，漏洞 A 已修） | `Phase4Repair`：`pad_all_states_reachable_le_5`、`pad_ansTable_set_eq`、`pad_rpairLe_orig_iff` | $n = |\langle A^{(P)} \rangle| > N^K = \mathrm{poly}(N)$ | 常数个 $O(\log N)$ 位计数器输出 $D_i, d_i$ 与 5 节点见证，严格 `FL` | 端到端 **`magma_to_pad_index_family`**：$R_{B+2}$ 与 `HS ≤ B + 3 ≤ ⌊γ (log₂ n)^c⌋` |
| 8 | 标准线性需求普通语言 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor \gamma (\log_2 n)^c \rfloor)$（漏洞 B 已修） | YES ($C(x)=1$) $\implies$ $\Theta(N')$ 线性信息需求；NO ($C(x)=0$) $\implies \le 3$ 表 $= O(1) \subset o(N')$ | 显式输入即 $A^{(P)}$ 与每状态 $\le 5$ 节点见证表 | 前 7 步皆为 `FL`，有限复合仍严格 `FL`（标准日志空间转导器复合定理） | $k_{\mathrm{need}} \le \lfloor \gamma (\log_2 n)^c \rfloor$ |

**对抗隐患排雷检查**：
- **隐式指数展开？** 否。第 4 步 `d_0 = ⌈log₂ N⌉` 使 $3^{d_0} \le 3 N^{\log_2 3} < 3 N^{1.585}$ 严格多项式；无需展开任何见证树。
- **隐藏递归栈？** 否。DFS 栈被显式编码进有限图顶点 `(p, ctx)`（总位宽 $\le 2 d_0 = O(\log N)$），枚举器本身纯循环无递归。
- **非一致建议？** 否。仅依赖固定常数 $a, c, \gamma$（从而固定常数 $K$）与有限 $N < 4$ 表；电路族为标准 `L`-uniform `NC^{c+1}`。
- **预计算目标答案？** 否。第 0 层仅写入输入位 $x_i$ 与常量 $0/1$；其余每一步均为纯局部语法改写。
- **循环论证？** 否。归约完全从 `NC^{c+1}` 单向映射至 `R9_tree(1, ⌊γ(log₂ n)^c⌋)`。

---

## 4　`NL-Depth(O(log^c n))` 专项规范化审查

针对 `05k` §3.1 提出严格形式化定义与文献定位，**明确声明**：`NL-Depth(O(log^c n))` 在本报告中**仅作为描述性简写记号**，用以精确标定 $\mathrm{R9}_{\mathrm{tree}}(1, \Theta(\log^c n))$ 在标准复杂性谱系中的位置，**不宣称为公认的新复杂性类，也不通过量身定制类名称宣称任何实质突破**。

### 4.1　形式定义

对整数 $c \ge 0$，定义 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log^c n))$ 为满足以下全部条件的语言 $L \subseteq \{0, 1\}^*$ 之集合：

1. **电路模型**：存在一族多项式规模（$S(n) = n^{O(1)}$）、无环有向分层布尔电路 $\{C_n\}$，输入门为 $\{x_1, \dots, x_n, \neg x_1, \dots, \neg x_n, 0, 1\}$。
2. **门类型与扇入**：每个内部门 $g$ 为一个 **$\mathrm{STCON}$ 预言机门**（或 $\mathrm{coSTCON}$ 门；二者可由 Immerman–Szelepcsényi 定理在同层互相替换），其输入为来自严格更低层的多项式个布尔导线，将这组导线按规定编码解释为一张顶点数 $V_g = \mathrm{poly}(n)$ 的有向图的边指示位（附带固定起点 $s_g$ 与终点 $t_g$），输出 $1$ 当且仅当 $s_g \to^* t_g$。允许任意多项式扇出与多项式扇入。
3. **深度计费**：每个 $\mathrm{STCON}$ 门计为**单位深度 $1$**，全电路深度至多 $O(\log^c n)$。
4. **一致性**：标准 `L`-uniformity（确定性对数空间转导器在输入 $1^n$ 上可输出任意门 $g$ 的类型、层号及输入导线索引映射）。
5. **归约口径**：默认采用确定性对数空间多对一归约 $\le_m^L$。

### 4.2　否定与补运算的双轨严格处理

1. **类内对补封闭**：将顶层输出门替换为取反（即把顶层 `STCON` 门换为 `coSTCON` 门，由 `NL = coNL` 仍可用单个 `STCON` 门在同层实现），故 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log^c n)) = \mathrm{co}\mathsf{NL}\text{-}\mathsf{Depth}(O(\log^c n))$。
2. **在困难性归约（向单调 `LayeredGraph` 编码）中的无漏洞处理**：任意含正负导线的 $\mathrm{STCON}$ 门电路，对每层每个门 $g$ 同时维护**正轨** `node(j, g, true)`（判定 $g = 1$）与**负轨** `node(j, g, false)`（判定 $g = 0$）。对每个 `STCON` 门 $g$：
   - **正轨图 $H^+_{j, g}$** 直接复制其有向图，每条边由前一层正导线 `(j-1, g', true)` 守卫；
   - **负轨图 $H^-_{j, g}$**（判定 `coSTCON`）利用 Immerman–Szelepcsényi 定理（`NL = coNL`）之确定性 `FL` 归约所产生的配置有向图：单步配置转移至多读取常数个前一层边指示位的真值（`(j-1, g', true)`）或假值（`(j-1, g', false)`），将多比特合取沿同一图 $H^-_{j, g}$ 内之串行辅助中间点拆为每边至多单条守卫，即可在**同一层（$c_0 = 1$，不增层数！）**实现纯正守卫模拟（两条轨道在前一层均表现为正可达事件 `ActiveReach L (j-1) g' b`），故总层数仍精确保持为 $B$（$\mathrm{HS} \le B + 3$）。
   - **特别注记**：`SAC²` 上界论证同理干净——每层 `STCON` 门由多项式规模、深度 $O(\log n)$ 的 `SAC¹` 电路计算（`NL ⊆ LOGCFL = SAC¹`），$O(\log^c n)$ 层串联即得深度 $O(\log^{c+1} n)$、多项式规模的 `SAC^{c+1}` 电路（`c = 1` 即 `SAC²`）。

### 4.3　与公认复杂性类及预言机电路文献的关系

| 文献 / 复杂性类 | 预言机门计费与扇入 | 与 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log^c n))$ 的精确关系 |
|---|---|---|
| `AC⁰(NL)` | 常数深度、多项式扇入 `NL` 门 | 等于 **`NL`**（因 `NL` 对 `AC⁰` 归约与补封闭） |
| Cook (1985) `NC¹(NL)` | 扇入 $m$ 之 `NL` 门计深度 $\lceil \log_2 m \rceil$ | 不同计费口径：因 $m$-输入 `NL` 门计 $\log m$，深度 $O(\log n)$ 无法串联 $\Theta(\log n)$ 个多项式扇入 `NL` 门（若固定深度 $O(1)$ 则仅覆盖 `NL`），故弱于单位深度 `O(log n)` 的 $\mathrm{AC}^1[\mathrm{NL}]$ |
| Wilson (1987) `AC^c[NL]` | **单位深度 $1$**、多项式扇入 `NL` 门，深度 $O(\log^c n)$ | **精确对应！** $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log^c n))$ 本质即 `L`-uniform 单位深度 `NL` 预言机电路类 $\mathrm{AC}^c[\mathrm{NL}]$ |
| `NC²` / `SAC²` / `NSPACE[O(log² n)]` / `DSPACE[O(log³ n)]` | 标准无预言机类 | $\mathrm{NC}^2 \subseteq \mathrm{AC}^1[\mathrm{NL}] \subseteq \mathrm{SAC}^2 \cap \mathrm{NSPACE}[O(\log^2 n)] \cap \mathrm{DSPACE}[O(\log^3 n)] \cap \mathrm{P}$ |

**纠正说明**：`NL-Depth(O(log^c n))` 实质就是文献中已有的 `L`-uniform **$\mathrm{AC}^c[\mathrm{NL}]$**（单位深度 `NL` 预言机电路）的别名。后续引用统一注明 $\mathsf{NL}\text{-}\mathsf{Depth}(O(\log^c n)) = \mathrm{AC}^c[\mathrm{NL}]$，不将其包装为新发明的复杂性类。

---

## 5　第四阶段 $W(s, k)$ 紧界独立审查（`05l`）

逐项核验 [05l_bounded_witness.md](05l_bounded_witness.md) 的五项关键细节：

1. **模型与量词完全对齐**：$W(s, k)$ 对**全部**状态数 $|Q| \le s$ 的全定义确定性自底向上二叉树自动机（**无** $\le 5$ 节点可达限制、**无**字母表大小限制）及全部 $(p, q)\in R_k(A)$ 取极大-极小。上界 `BoundedWitness.rpairLe_min_witness_size_le_pascal` 对任意 $|Q| \le s$ 成立；下界 `CoprimePascal(m, n, k)` 是状态数 $s_{\mathrm{base}} = (m+n)(k+1)+1$ 的合法全定义确定性自动机，**历史字母表 `CPSym` 大小为 $(m+n)(k+1)+1$（包含 `symA`、`symB`、`symD`，叶转移 `cpLeaf` 依赖标签，仅内部转移 `cpInt` 忽略标签**；*勘误*：原误称字母表仅 1 个符号，但单符号确定性自动机在每一骨架上仅有一种历史，不可能产生非对角状态对！）。若额外要求全状态可达，只需在 [05l](05l_bounded_witness.md) §3.1 中用 **1 节点叶可达死状态**（引入符号 $d_i$ 使 $\mathrm{leaf}(d_i) \mapsto D_i$，内部含任何 $D_i \mapsto \mathrm{dead}$）替代原“孤立死状态”表述，即可在精确 $|Q| = s$ 下保持 `min_size`、`min_hs` 不变且全状态可达（已在 `bounded_witness.py::cp_min_witness_dp_with_pad` 中以完整 $Q_{\mathrm{full}}^2$ 转移表独立验证 9 组实例）。
2. **`CoprimePascal(m, n, k)` 真实状态数与最小 $s$ 阈值**：
   - 状态数 $s_{\mathrm{base}} = (m+n)(k+1)+1$（Lean `cpStateList_length` 已核验）。
   - 取 $(m, n) = (r, r+1)$（$r \ge 2$，保证 $\gcd(r, r+1)=1$ 且 $m, n \ge 2$），则 $s_{\mathrm{base}} = (2r+1)(k+1)+1$。
   - **精确充分阈值**：$r = 2$ 时 $s_{\mathrm{base}} = 5(k+1)+1 = 5k + 6$。故对一切 $s \ge 5k + 6$，取 $r = \lfloor \frac{s-1}{2(k+1)} - \frac{1}{2} \rfloor \ge 2$ 即可用 1 节点叶可达死状态精准填至 $|Q| = s$。
3. **严禁将固定 $k$ 的隐含常数外推至增长 $k$**：
   - 固定 $k \ge 1$ 下，$D = r(r+1) - 1 = \frac{s^2}{4(k+1)^2} - O_k(s)$，从而下界主项为 $\frac{2}{k! (4(k+1)^2)^k} s^{2k}$，对比上界 $\frac{2}{2^k k!} s^{2k}$，**二者比值含 $(2(k+1)^2)^{-k} = k^{-\Theta(k)}$ 的剧烈衰减因子**！
   - 因此固定 $k$ 的 $\Theta_k(s^{2k})$ **绝不能**直接代入 $k = \lfloor c \log_2 s \rfloor$。
4. **对数预算 $k = \lfloor c \log_2 s \rfloor$ 的精确非渐近证明（收紧次阶误差项）**：
   直接从 Lean 已核验的精确 Pascal 双侧界出发（记 $L = \log_2 s$，$k = \lfloor c L \rfloor$，要求 $s$ 足够大使得 $r \ge 2$ 且 $k \ge 1$）：
   - **上界**：$U = s(s+1)/2 - 1 \le s^2$（对一切 $s \ge 1$ 成立；*勘误*：原误写 $U \le s^2/2$，对所有 $s > 2$ 差 $(s-2)/2$），由 $\sum_{j=0}^{k} \binom{U}{j} \le (k+1) \frac{U^k}{k!}$ 及 $k! \ge (k/e)^k$ 得：
     $$\log_2 W(s, k) \le k \log_2 \frac{e U}{k} + \log_2(2(k+1)) \le 2c L^2 - c L \log_2 L + O_c(L).$$
   - **下界**：$r = \Theta(s/k)$ 满足 $D = r(r+1)-1 = \Omega(s^2 / k^2)$，由 $\binom{D}{k} \ge (D/k)^k$ 得：
     $$\log_2 W(s, k) \ge k \log_2 \frac{D}{k} = k (2 L - 3 \log_2 k - O(1)) \ge 2c L^2 - 3c L \log_2 L - O_c(L).$$
   - **结论**：精确成立（误差甚至明确到 $-3c L\log_2 L$ 至 $-c L\log_2 L$ 之间！）：
     $$2c \log_2^2 s - 3c \log_2 s \log_2 \log_2 s - O_c(\log_2 s) \le \log_2 W(s, \lfloor c \log_2 s \rfloor) \le 2c \log_2^2 s - c \log_2 s \log_2 \log_2 s + O_c(\log_2 s),$$
     即 $\log_2 W(s, \lfloor c \log_2 s \rfloor) = (2c + o(1))\log_2^2 s$（且 $o(1) = -\Theta_c(\frac{\log_2\log_2 s}{\log_2 s}) < 0$，**比值从下方严格趋近 $2c$**！）。
5. **DAG 共享见证与显式树见证的严格区分**：显式树规模 $W(s, k)$ 在对数预算下为拟多项式 $s^{(2c - o(1))\log_2 s}$；共享骨架 DAG 见证规模 $W_{\mathrm{DAG}}(s, k) \le s^2(k+1)$ 严格多项式（带逐节点状态标注验证属 `L`，无标注 DAG 求值仍 `P`-complete，构造存在性在可变 $k$ 下 `P`-complete）。二者量词与资源模型绝不混用。

---

## 6　对原创性评估、复杂度结论与开放问题的影响

1. **原创性与先例档位**：
   - `05i` 定理 3.1(2) 由“$O_{s,k}(1)$”降级为“$o(N)$”，**不降低**其余核心成果（`05g`–`05l`）的 A–D 档位，但提醒后续须补充单向 `GT` 与树自动机 `O(1)` vs `ω(1)`（`R6_{tree,const}(1, k)`）的文献对照。
   - `NL-Depth(O(log^c n))` 在 [09f_r9_complexity.md](../09-prior-work/09f_r9_complexity.md) 中显式对齐至既有文献 **Cook (1985)** 与 **Wilson (1987/1990)** 的 `L`-uniform $\mathrm{AC}^c[\mathrm{NL}]$（单位深度 `NL` 预言机电路），撤除任何“新复杂性类”误解。
   - 漏洞 A/C 修复强化了 `NC^{c+1}`-hardness 的严格性，使大字母表 $\le 5$ 节点可达版本彻底无漏洞。
2. **明确未解决的开放问题**：
   - 一般 $\le_m^L$ 下的 $\mathrm{P}$ vs $\mathrm{NL}$；
   - $\mathrm{NC}^2 \stackrel{?}{=} \mathrm{AC}^1[\mathrm{NL}] \stackrel{?}{=} \mathrm{SAC}^2$ 以及 $\mathrm{R9}_{\mathrm{tree}}(1, O(\log n)) \stackrel{?}{\in} \mathrm{DSPACE}[O(\log^2 n)]$；
   - **`R6_{tree,const}(1, k)`**（新增，来自漏洞 B）：树历史 $\mathrm{HS} \le k$ 下精确零误差（或逐问随机）$O(1)$ vs $\omega(1)$ 的可判定性与复杂度；
   - 固定历史字母表模型下的受限可达性归约（不可直接套用 `PadState`/`AlphaPad`）；
   - `CoprimePascal` 的 $\le 5$ 节点全状态可达嵌入及 `R9_tree(1, k)` 对 $W^{\le 5}(s, k)$ 的匹配下界；
   - 漏洞 A 之 `PadState`、`FL` 转换器、`coSTCON` 双轨 Immerman–Szelepcsényi 归约的完整图灵机级 Lean 形式化。

---

## 7　验证清单

### 7.1　`proofs/Phase4Repair.lean`（Lean 4.19.0，`import Std`，**25 条**核心定理）

独立编译退出码 `0`，零错误、零警告、零 `sorryAx`（另 `proofs/LayeredMagma.lean` 同步修正 `liftShape .leaf` 为 3 节点樱桃，12 条定理亦零警告、零 `sorryAx`）：

| 定理 | 依赖公理 |
|---|---|
| `Phase4Repair.pad_all_states_reachable_le_5` | `[propext]` |
| `Phase4Repair.pad_evalU_proj` | `[propext]` |
| `Phase4Repair.pad_evalM_proj` | `[propext]` |
| `Phase4Repair.pad_ansTable_proj` | `[propext, Quot.sound]` |
| `Phase4Repair.pad_ansTable_embed` | `[propext, Quot.sound]` |
| `Phase4Repair.pad_ansTable_set_eq` | `[propext, Quot.sound]` |
| `Phase4Repair.pad_rpairLe_orig_iff` | `[propext]` |
| `Phase4Repair.alphaPad_ansTable_set_eq` | `[propext, Quot.sound]` |
| `Phase4Repair.alphaPad_reach_le_preserved` | `[propext]` |
| `Phase4Repair.leftComb_hs` | `[propext, Quot.sound]` |
| `Phase4Repair.leftComb_size` | `[propext, Quot.sound]` |
| `Phase4Repair.f1_evalU_ne_Y` | `[propext]` |
| `Phase4Repair.f1_evalM_unique_Y` | `[propext, Quot.sound]` |
| `Phase4Repair.f1_ansTable_in_list` | `[propext, Classical.choice, Quot.sound]` |
| `Phase4Repair.f1_leftComb_exact_lower` | `[propext, Quot.sound]` |
| `Phase4Repair.ge1_ansTable_in_list` | `[propext, Classical.choice, Quot.sound]` |
| `Phase4Repair.ge1_leftComb_exact_lower` | `[propext, Quot.sound]` |
| `Phase4Repair.copyLayer_correct` | `[propext, Quot.sound]` |
| `Phase4Repair.allVTree_liftShape_evalU` | *不依赖任何公理* |
| `Phase4Repair.liftGenTree_evalU` | `[propext]` |
| `Phase4Repair.magma_to_pad_rpair` | `[propext, Quot.sound]` |
| `Phase4Repair.padEncodeTree_hs_le` | `[propext, Quot.sound]` |
| `Phase4Repair.padEncodeTree_readout` | `[propext, Quot.sound]` |
| `Phase4Repair.padEncodeTree_ansTable_injective` | `[propext, Classical.choice, Quot.sound]` |
| `Phase4Repair.magma_to_pad_index_family` | `[propext, Classical.choice, Quot.sound]` |

### 7.2　Python 回归核验（`src/bounded_witness.py` → `data/bounded_witness.json`，9,484 字节）

全部断言通过（退出码 `0`）：

- **`bug_a_reachable_padding`**：8 组正/否 `GEN` 实例 × `PadState`/`PadAlpha` 配置均通过（`max_witness_size = 5`，1–5 叶全部 **23 种**满二叉树骨架之答案表集合与原机完全一致，否例表数 `≤ 3`，`R_0/R_1/R_2` 限制到原状态对上完全相等）；**25 组**纯整数 `d_0 = ⌈log₂ N⌉, D = a d_0^{c+1}, B = a d_0^c` 预算取整算术检查全过；另纳入 `5abb49a` 复核报告三组回归——（i）3 节点樱桃 vs 5 节点梳树（仅樱桃可出 `V`）；（ii）`B = 1` 双守卫边 `v0 → v1 → v2`（`pad = 0, 2` 均精确 `[False, False, True, True]`，即 `R_pair` 首次在 `HS = 3 = B + 2` 出现）；（iii）两元素 `GEN` 5 节点底座 + 7 节点旁枝重复 `1..5` 次（4 种填充配置均得正例 `[3, 5, 9, 17, 33]`、否例 `[3, 3, 3, 3, 3]`）。
- **`bug_b_log_counterexamples`**：
  - `A_first1`、`A_ge1` 在 `leftComb(1..10)`（`HS = 1`）上精确产生 `[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]` 张答案表（`m = 1..6` 亦经全 $2^m$ 树穷举核对），`A_first1_reach`（全 5 状态 `≤ 3` 节点可达）精确产生 `[3, 4, 5, 6, 7, 8, 9, 10, 11, 12]` 张表；
  - 全部 23 种 1–5 叶骨架（含 `HS = 2`）上界 `≤ leftDepth(S) + 1`（`A_first1_reach` 为 `+ 2`）零违例（`max_count_minus_bound = 0`）；
  - 通用 8 轨可重复脊柱模板精确 BFS：`A_first1 = false`、`A_ge1 = false`、`A_first1_reach = false`、3 状态 `INDEX` 对照机 `= true`。
- **`nc2_dfs_slice_magma`（纯 `FL` `(t, g)`-副本严格分层 + 无栈 DFS 枚举 + 精确上界 `3(3^{H+1}-1)/2`）**：`depth4_d0_2`（16 赋值，5 真 / 11 假，416 边界检查，含 4 次过估 `D_bound`）与非平凡 `depth6_d0_3`（16 赋值，1 真 / 15 假，`max_out_hs = 3 < 6`，736 边界检查，含 4 次过估 `D_bound`）全过；40 个随机电路 × 8 赋值（320 运行、**10,200** 次边界双极性检查）零违例；完全二叉展开 `H = 1, 2, 3, 4` 精确顶点数验证为 **`12, 39, 120, 363`**。
- **`coprime_pascal` 扩验**：`k = 1, 2, 3` 下 **9 组** 1 节点叶可达精确 `s ≥ 5k + 6` 填充核验（改用**真正纳入全部填充死状态与完整 $Q_{\mathrm{full}}^2$ 转移表**的 `cp_min_witness_dp_with_pad`）全过；`c = 1` 精确整数渐近比如下：

| $s_{\mathrm{target}}$ | $k$ | $\log_2 W_{\mathrm{lo}}$ | $\log_2 W_{\mathrm{hi}}$ | `ratio_lo` | `ratio_hi` |
|---:|---:|---:|---:|---:|---:|
| 64 | 6 | 16.4185 | 57.6320 | 0.4561 | 1.6009 |
| 1024 | 10 | 89.9604 | 169.2229 | 0.8996 | 1.6922 |
| $2^{20}$ | 20 | 524.2285 | 719.9226 | 1.3106 | 1.7998 |
| $2^{40}$ | 40 | 2533.2368 | 3001.8410 | 1.5833 | 1.8762 |
| $2^{100}$ | 100 | 17944.5927 | 19376.2350 | **1.7945** | **1.9376** |

两比值均严格从下方单调逼近 $2c = 2.0$，与 §5 第 4 条收紧后的 $-\Theta_c(\log\log s / \log s)$ 误差项完全吻合。
