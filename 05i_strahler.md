# R9 分支复杂度分层：Horton–Strahler 数、阶数二分与复杂度谱系

本文件记录 SCPmath 第三阶段关于 **Horton–Strahler（HS）历史分支复杂度** 与 $\mathrm{R9}_{\mathrm{tree}}(1, k)$ 复杂度分类的研究成果。互素周期下界构造 $A_{m,n}$ 与紧界 $K(s)=\Theta(s^2)$ 见姐妹报告 [05j_pair_witness.md](05j_pair_witness.md)；新增外部文献对照与 A–D 原创性评估见 [09f_r9_complexity.md](09f_r9_complexity.md)。本报告**不宣称解决一般 $\mathrm{P}$ vs $\mathrm{NL}$**，所有机械化定理仅限无 mathlib 的 Lean 4.19.0（`Std`）局部核验（[proofs/Strahler.lean](proofs/Strahler.lean)），其余纸面证明与开放猜想均显式标层，**尚无外部同行审定**。

## 1　定义、基本性质与证据分层

对有限满二叉树骨架 $S \in \mathrm{Shape}$，定义 Horton–Strahler 数 $\mathrm{HS}(S)$：

$$\mathrm{HS}(\mathrm{leaf}) = 0, \qquad \mathrm{HS}(\mathrm{node}(l, r)) = \mathrm{hsStep}(\mathrm{HS}(l), \mathrm{HS}(r)) = \begin{cases} a + 1 & \text{若 } a = b, \\ \max(a, b) & \text{若 } a \neq b. \end{cases}$$

记全定义确定性自底向上二叉树自动机为 $A = (Q, \Sigma_X, \delta_0, \delta_1, \mathrm{out})$（$s = |Q|$，查询预算 $d=1$，解码器已知树骨架 $S$）。定义受限问题 $\mathrm{R9}_{\mathrm{tree}}(1, k)$：仅允许满足 $\mathrm{HS}(T) \le k$ 的历史树 $T$，仍沿用长度上包络与最坏情况摘要空间，判定是否存在固定常数 $C$ 使所有规模 $N$ 的合法骨架下摘要空间均受限为 $C$（否则无界/线性增长，详见 [05g_p_vs_nl.md](05g_p_vs_nl.md) §2 与 [05h_tree_pair.md](05h_tree_pair.md) §1 的正式定义）。

为避免把未形式化结论误报为已机械化，全文使用五级标签：

| 层级 | 含义 | 本报告涵盖内容 |
|---|---|---|
| **Lean 已核验** | 无 `sorry`/`admit`/自设公理，仅依赖 `[propext, Classical.choice, Quot.sound]` 子集 | [proofs/Strahler.lean](proofs/Strahler.lean) 的 15 条定理（见 §7） |
| **Python 复算** | 离线确定性脚本，与规范 JSON 逐字节比对 | [src/strahler.py](src/strahler.py) / [data/strahler.json](data/strahler.json) |
| **纸面证明** | 完整推导并经对抗性复查，尚未接入 Lean | §2 空间上界、§3 Ramsey 提取与 $\kappa=\kappa_{\mathrm{template}}$、§4 H1–H4 完整归约、§5 层级与 DAG/TSLP 刻画 |
| **条件性推论** | 依赖未证复杂性假设 | 若 $\mathrm{P}\neq\mathrm{NL}$，则固定 $k$ 与可变 $k$ 的判定边界不可坍缩 |
| **开放猜想** | 明确未闭合问题 | $\mathrm{R9}_{\mathrm{tree}}(1, O(\log n))\in\mathrm{LOGCFL}$？；一般 $\mathrm{P}$ vs $\mathrm{NL}$；固定 $d\ge 2$ 之分支分层 |

### 1.1　基础结构引理（Lean 已核验）

1. **零阶刻画**（`hs_zero_iff_leaf`）：$\mathrm{HS}(S) = 0 \iff S = \mathrm{leaf}$；且对任意 $a, b$，$\mathrm{hsStep}(a, b) \ge 1$（`hsStep_pos`）。
2. **高度与规模双向界**（`hs_le_height`、`pow2_hs_le_size`、`size_le_pow_height`）：
   $$\mathrm{HS}(S) \le \mathrm{height}(S), \qquad 2^{\mathrm{HS}(S)+1} \le |S| + 1 \le 2^{\mathrm{height}(S)+1},$$
   其中 $|S|$ 为节点总数（叶为 $1$），$\mathrm{height}$ 按边数计算（叶为 $0$）。
3. **阶数上界分解**（`hsStep_le_iff`）：
   $$\mathrm{hsStep}(a, b) \le k \iff k \ge 1 \land a \le k \land b \le k \land (a < k \lor b < k).$$
4. **单洞上下文重复稳定化**（`evalCtxHS_le_succ_maxSide`、`evalCtxHS_bump_at_maxSide`、`repeatCtxHS_stabilize`）：
   设 $c$ 为单洞骨架上下文，$\mathrm{maxSideHS}(c)$ 为 $c$ 中所有旁枝骨架 HS 的最大值。对任意 $h \in \mathbb{N}$ 有 $\mathrm{evalCtxHS}(c, h) \le \max(h, \mathrm{maxSideHS}(c)+1)$；当 $c \neq \mathrm{hole}$ 且迭代次数 $m \ge 2$ 时，精确稳定为：
   $$\mathrm{repeatCtxHS}(c, m, h) = \max(h, \mathrm{maxSideHS}(c) + 1).$$
   因此任意非空脊柱上下文重复任意多次都不会导致 HS 无限增长。
5. **单调阶数鸽巢引理**（`monotone_const_subinterval`）：若 $f:\mathbb{N}\to\mathbb{N}$ 单调不减且 $f((k+1)R+k) \le k$，则存在 $a$ 使 $[a, a+R] \subseteq [0, (k+1)R+k]$ 上 $f(i) \equiv f(a)$。

## 2　按 HS 分层的算法与空间复杂度

定义精确阶数层与累积层：
$$E_h(A) = \{(p, q) \in Q^2 \mid \exists T_1 \sim T_2,\ \mathrm{HS}(T_1) = h,\ \mathrm{eval}_0(T_1)=p,\ \mathrm{eval}_0(T_2)=q\},$$
$$R_k(A) = \bigcup_{h=0}^k E_h(A).$$

### 2.1　递归一维刻画（Lean 已核验）

- **零阶**（`rpairLe_zero_iff`）：$R_0(A) = \{(\delta_0^{\mathrm{leaf}}(x_1), \delta_0^{\mathrm{leaf}}(x_2)) \mid x_1, x_2 \in \Sigma_X\}$。
- **步进闭包**（`rpairLe_succ_iff_step`）：$R_{k+1}(A) = \mathrm{RPairStep}(A, R_k(A))$，即包含 $R_k(A)$ 且对“一侧已在当前层、另一侧取自 $R_k(A)$ 旁枝”的一维转移封闭的最小关系。
- **精确阶数 4 轨标记路径与 2 轨分离路径**（`rmarkExact_iff_path`、`rmarkLe_iff_exact_path`、`qsepHS_iff_path`）：
  将 `05h` 的 4 轨 $R_{\mathrm{mark}}$ 与 2 轨 $Q_{\mathrm{sep}}$ 附带**精确**截断 HS 计数器 $h \in \{0,\dots,k\}$：
  - `RMarkExactPath A h r₀ r₁ m₀ m₁`：记录标节点到根的精确 HS 递增轨迹，每一步以 $E_{h_r}(A)$ 旁枝复合。
  - `QSepPathHS A k h u₀ u₁`：从任意满足 $h' \le k$ 且 $\mathrm{out}(u'_0)\neq\mathrm{out}(u'_1)$ 的终态出发，沿单一上下文向回搜索，每步旁枝取自 $E_{h_r}(A)$ 的对角元并满足 $\mathrm{hsStep}(h, h_r)=h'$。

> **注意区分“精确 $h$”与“至多 $k$”**：$Q_{\mathrm{sep}}$ 必须追踪精确 $h \in \{0,\dots,k\}$，因为 $\mathrm{hsStep}(h, h_r) = h+1$ 当 $h = h_r$ 而 $\max(h, h_r)$ 当 $h \neq h_r$，若仅记录“$\le k$”会在判断能否再挂载一个同阶旁枝时产生误判。同样，$E_h(A)$ 不能简单等同于 $R_h(A)\setminus R_{h-1}(A)$，因为同一状态对 $(p, q)$ 可在多个不同精确阶数 $h$ 上同时实现。

### 2.2　$O((k+1)\log n)$ 非确定性空间定理（纸面证明）

设显式输入规模为 $n$（自动机与参数编码总长）。因为 $R_k$、$E_h$、$\mathrm{RMarkExactPath}$、$\mathrm{QSepPathHS}$ 以及 8 轨脊柱模板存在性谓词 $\mathrm{Template}_{\le k}(A)$ 的递归定义是**全正单调**的（不依赖对 $R_{k-1}$ 的否定）：

1. 判定 $(p, q) \in R_{k+1}$ 可在 $Q^2$ 上执行非确定性可达性搜索（每步猜一个符号对与一个来自 $R_k$ 的旁枝 $(r_1, r_2)$，递归调用验证 $R_k(r_1, r_2)$）。递归深度为 $k+1$，每层仅存当前状态对、旁枝对、步计数器，耗费 $O(\log n)$ 位，总非确定性空间 $O((k+1)\log n)$。
2. 同理，判定 $(p, q) \in E_h$（$h\ge 1$）：先非确定性地沿“主枝保持精确 $h$、旁枝取自 $E_{h_r}$ 且 $h_r < h$”走若干步，终点必须由两个 $E_{h-1}$ 孩子合并而成；每层递归使阶数严格减 $1$，总空间同样为 $O((h+1)\log n)$。
3. 在 $\mathrm{RMarkExactPath}$、$\mathrm{QSepPathHS}$ 与 8 轨重复脊柱模板搜索（需在猜出基态 $w$、其精确 $h_w$、旁枝最大阶数 $M < k$ 及稳定阶数 $h_{\mathrm{stab}}=\max(h_w, M+1)\le k$ 后，验证双分支上下文 $(C_0, C_1)$ 均保持 $(w,w)$，某单标记位点输出可分对 $(m_0, m_1)$ 且满足 $(h_{\mathrm{stab}}, m_0, m_1)\in Q_{\mathrm{sep}}^{\le k}$，且两分支均保持 $(m_0, m_1)$——见 `src/strahler.py` 之 `has_8track_template` 的一维原型）中，所有对 $E_{h_r}$ 的查询均为正调用，总非确定性空间仍为 $O((k+1)\log n)$。
4. 若判定问题是“不存在模板”（即否例识别），对 $S(n) = O((k+1)\log n) \ge \log n$ 应用 Immerman–Szelepcsényi 定理（$\mathrm{NSPACE}[S(n)] = \mathrm{coNSPACE}[S(n)]$），故补判定亦属 $\mathrm{NSPACE}[O((k+1)\log n)]$。

**严格警示**：当 $k$ 随输入规模变化时，$O((k+1)\log n)$ **不是** $\mathrm{NL}$ 上界；只有对**固定常数 $k$**，才有 $O((k+1)\log n) = O(\log n)$，即属 $\mathrm{NL}$。

## 3　最小必要分支阶数：$\kappa(A)$ 与 $\kappa_{\mathrm{template}}(A)$ 的等价性

严格区分两个定义：
- $\kappa(A)$：使 $\mathrm{R9}_{\mathrm{tree}}(1, k)$ 在自动机 $A$ 上具有线性信息需求（即存在常数 $c_A > 0$ 与无穷多合法骨架 $S_i$ 满足 $\mathrm{HS}(S_i)\le k$ 且摘要空间 $\ge c_A |S_i|$）的最小 $k$；若不存在，记为 $\infty$。
- $\kappa_{\mathrm{template}}(A)$：使 $A$ 存在可任意重复且全部无标记重复树及单标记读出树均满足 $\mathrm{HS}\le k$ 的合法单标记可分脊柱模板（即 `05g` 定理 2 定义的双分支 8 轨模板加上阶数预算 $\le k$）的最小 $k$；若不存在，记为 $\infty$。

### 定理 3.1（受限阶数二分与 $\kappa(A) = \kappa_{\mathrm{template}}(A)$，纸面证明；核心部件 Lean 已核验）

对任意固定全定义确定性二叉树自动机 $A$ 与任意整数 $k \ge 0$：
1. 若存在 $\mathrm{HS} \le k$ 的可重复单标记可分脊柱模板，则对任意长度 $N$，将模板重复 $N$ 次得到同骨架树族，其节点规模为 $c_0 + c_1 N$（$c_0, c_1$ 仅依赖 $A, k$ 与所选模板），HS 恒 $\le k$（由 `Strahler.repeatCtxHS_stabilize`），精确零误差信息需求为 $\Omega(N)$，固定逐问随机误差 $0<\varepsilon<1/2$ 下亦为 $\Omega(N)$（由标准 $\mathrm{INDEX}$ 单向通信下界）。
2. 反之，若不存在 $\mathrm{HS} \le k$ 的此类模板，则存在仅依赖 $(s, k)$ 的常数 $C(s, k)$，使得对**每一棵**满足 $\mathrm{HS}(S)\le k$ 的固定骨架 $S$，不同单标记答案表总数至多为 $C(s, k)$，故摘要空间与信息需求为 $O_{s,k}(1)$。
3. 因此：
   $$\kappa(A) = \kappa_{\mathrm{template}}(A) \in \{1, 2, \dots\} \cup \{\infty\}.$$

**证明梗概（对 `05g` 定理 2 之 HS 截断适配）**：
方向 (1) 直接沿用 `05g` 定理 2(1) 与 `repeatCtxHS_stabilize`。注意模板重复 $m \ge 2$ 次后，所有无标记树之 HS 精确稳定于 $\max(h_w, M+1)\le k$；单标记树在标记位点处若在主脊柱上则 HS $\le \max(h_w, M+1)\le k$，若在旁枝内则 HS $\le \max(\max(h_w, M+1), h_{\mathrm{mark}}+1)$（须在模板定义中要求此值 $\le k$）。

方向 (2) 沿用 `05g` 定理 2 修正后的树簇划分（重置为 0 版，见 `TreePair.greedyMark0_bound`）与活跃簇路径界（`TreePair.active_path_bound`）。设骨架 $S$ 满足 $\mathrm{HS}(S)\le k$ 且包含足够多（超过仅依赖 $(s,k)$ 的 Ramsey 阈值 $M(s,k)$）的可区分位点，则必存在一条包含至少 $L = (k+1)R + k$ 个串联活跃单洞段的根叶路径，其沿着路径自底向上计量的 $\mathrm{HS}$ 值函数 $f(0)\le f(1)\le \dots \le f(L) \le k$ 单调不减。由 `Strahler.monotone_const_subinterval`，必存在长度 $R = s^8 + 1$（覆盖 8 轨上下文态空间）的**等 HS 子区间** $[a, a+R]$ 使 $f(i) \equiv h^* \le k$。在此子区间内，所有挂载的旁枝 HS 均不超过 $h^*$，且在重复 8 轨状态对出现的子段 $c$ 中，因输入输出 HS 均为 $h^*$ 且未触发阶数跃升，将 $c$ 的旁枝最大阶数 $M$ 代入 `evalCtxHS_bump_at_maxSide` 可得 $M < h^*$（否则连续经过两个含 $M$ 旁枝的段将迫使 $f$ 至少升至 $M+1 > h^*$，矛盾！除非仅有一处含 $M$ 旁枝，此时将 $R$ 扩大一倍至 $2(s^8+1)$ 即可在不含 $M$ 旁枝的一半上提取重复段）。再由 `repeatCtxHS_stabilize`，重复提取段任意多次仍保持 HS $\le h^* \le k$，且单标记树也保持在 $h^* \le k$ 之内，从而得到合法的 $\mathrm{HS}\le k$ 可分模板，矛盾！

> **常数警示**：提取阈值 $M(s,k)$ 依赖 $(s,k)$，当自动机 $A$ 固定时属于常数；当 $s$ 变化时，即使模板本身的 HS 界仅为 $O(s^2)$，模板的**树节点数**可高达 $2^{\Theta(s^2)}$（见 [05j_pair_witness.md](05j_pair_witness.md) 的 $A_{m,n}$ 构造）。切勿将固定 $A$ 下的 $\Theta_A(N)$ 混淆为对 $(A, N)$ 一致的多项式常数。

## 4　命题 H1–H4 的完整分类与证明

以下四项结论均针对确定性对数空间多对一归约 $\le_m^L$（以及明确标出的无界 HS 情形）。

### 4.1　H1：$k = 0$ 时信息需求恒为常数（纸面证明 + Lean 零阶引理）

由 `Strahler.hs_zero_iff_leaf`，$\mathrm{HS}(S) = 0$ 当且仅当 $S = \mathrm{leaf}$。合法骨架唯一（节点数 1），查询仅包含无标记与叶标记共 2 个布尔输出，故任意自动机在 $\mathrm{HS}\le 0$ 下的不同答案表数至多 $2^2 = 4$，精确零误差摘要空间恒 $\le 2$ 位（$O(1)$），判定语言平凡。

### 4.2　H2 与 H4（固定 $k \ge 1$）：$\mathrm{R9}_{\mathrm{tree}}(1, k)$ 为 $\mathrm{NL}$-complete，且全状态 $\le 3$ 节点可达（纸面证明）

- **成员性**：由 §2.2，对固定常数 $k \ge 1$，模板判定与补判定均属 $\mathrm{NSPACE}[O((k+1)\log n)] = \mathrm{NL} = \mathrm{coNL}$。
- **困难性（含显式 $\le 3$ 节点生成见证，满足 H4 的加强版本）**：从有向图可达性 $\mathrm{STCON}$ 出发，作 $\le_m^L$ 归约。
  给定有向图 $G=(V,E)$ 与顶点 $s, t \in V$。若 $s = t$，直接输出固定正例（如 $V_0=\{0,1\}, E_0=\{(0,1)\}, s_0=0, t_0=1$）。否则设 $s \neq t$，构造全定义确定性自动机 $A_G$：
  - 状态集 $Q = V \sqcup \{L_0, W, A, D\}$（$|Q| = |V| + 4$），历史字母表 $\Sigma_X = V \sqcup \{W, A, D\}$，仅 $A$ 输出 $1$，其余均输出 $0$。
  - **无标记转移** $\delta_0(q_l, q_r, x)$：
    1. 所有叶节点输出 $L_0$。
    2. $(L_0, L_0, x) \mapsto x$（对一切 $x \in V \cup \{W, A, D\}$）。
    3. $(W, L_0, x) \mapsto W$；$(A, L_0, x) \mapsto A$。
    4. 对 $u \in V$：$(u, L_0, x) \mapsto \begin{cases} A & \text{若 } u = t \land x = A, \\ v & \text{若 } x = v \in V \land ((u, v) \in E \lor v = u), \\ D & \text{其余情形。} \end{cases}$
    5. 其余所有情形（含一切 $q_r \neq L_0$ 或 $q_l = D$）输出 $D$。
  - **有标记转移** $\delta_1(q_l, q_r, x)$：仅 $(W, L_0, x) \mapsto s$；其余（含所有叶节点）输出 $D$。

  **核验四步**：
  1. **全状态 $\le 3$ 节点显式见证（H4）**：$L_0$ 由单个叶节点生成（规模 1）；每个 $q \in V \cup \{W, A, D\}$ 由 $\mathrm{node}(q, \mathrm{leaf}, \mathrm{leaf})$ 生成（规模 3），可由对数空间归约器显式写出。
  2. **正例（$s \to^* t$）在 $\mathrm{HS}=1$ 处实现线性 $\mathrm{INDEX}$**：设 $r = |V| - 1$。因允许 $v = u$ 自环，若 $s \to^* t$ 则必存在长度**恰好**为 $r$ 的路径 $s = v_0 \to v_1 \to \dots \to v_r = t$（归约器无须知道该路径）。沿左梳骨架构造长度为 $N$ 位的编码树：底层为 $\mathrm{node}(W, \mathrm{leaf}, \mathrm{leaf})$（HS = 1），每 1 位对应 $r+1$ 个左梳内部节点（右孩子恒为叶，HS 保持为 1）：若 $b_j = 1$，依次贴标签 $v_1, \dots, v_r, A$；若 $b_j = 0$，依次贴标签 $W, W, \dots, W$（立刻转入 $D$）。无标记根恒为 $W$（输出 0）；在位 $j$ 块底打标记产生 $s$，沿左脊柱上行至块顶若 $b_j=1$ 则达 $A$ 并由规则 3 吸收至根（输出 1），若 $b_j=0$ 则入 $D$（输出 0）。树规模为 $3 + 2N(r+1) = \Theta_G(N)$，HS $= 1 \le k$，形成 $2^N$ 张不同答案表与精确 $\mathrm{INDEX}$ 读出。
  3. **否例（$s \not\to^* t$）在任意骨架（乃至无界 HS）上至多 2 张答案表**：注意到规则 5 强制任何非叶右孩子（其状态 $\neq L_0$）上的单标记直接坍缩为 $D$。因此 $\mathrm{eval}_1(T, p) \neq D$ 仅可能发生在左脊柱节点 $p$，且 $p$ 处及 $p$ 以上所有右孩子必为叶（状态 $L_0$），$p$ 处左孩子无标记值必为 $W$，标记将 $W$ 变为 $s$。此后的向上转移仅沿规则 4（及到达 $A$ 后规则 3）推进；归纳可得沿途状态始终落在 $\{u \in V : s \to^* u\} \cup \{D\}$ 中。因为 $s \not\to^* t$，故永不触发 $(t, L_0, A) \mapsto A$，从而对**一切**树 $T$ 与一切位点 $p$ 恒有 $\mathrm{eval}_1(T, p) \neq A$（全为 0）。叠加无标记根输出（$0$ 或 $1$），任意固定骨架上的不同答案表数至多为 **$2$**（更强于 $O(|V|)$ 界），信息需求恒为 $O(1)$。
  4. **对所有固定 $k \ge 1$ 成立**：因正例仅用 HS $=1 \le k$，否例对任意 HS 均恒为 $\le 2$ 表，同一归约同时确立一切固定 $k \ge 1$ 的 $\mathrm{NL}$-completeness。

> **对抗注记**：$A_G$ 甚至对非无环有向图也成立（不需要 DAG 假设），且若 $s \neq t$ 则 `s = t` 边界由显式预处理排除。同时请确认规则 4 中的 $v = u$ 不可能跨越不存在的边。因为规则 2 禁止输出 $L_0$，任何内部节点的无标记求值都不等于 $L_0$，所以任何非左脊柱的右子树旁枝都无法劫持 $W$ 或 $A$ 的传递。

### 4.3　H3 与 H4（可变 $k$）：一元与二进制编码均为 $\mathrm{P}$-complete

- **成员性（含二进制 $k$）**：由 [05j_pair_witness.md](05j_pair_witness.md) 定理 `template_hs_upper_bound`，若 $A$（$s$ 状态）存在有限 $\kappa_{\mathrm{template}}(A)$，必有 $\kappa_{\mathrm{template}}(A) \le s(s+1)/2 + 1$。因此给定输入 $(A, k)$（无论 $k$ 以一元还是二进制编码），可先在多项式（甚至对数）时间内安全截断为 $k' = \min(k, s(s+1)/2 + 1)$。此时 $k' = O(s^2)$，运行 §2.2 的分层动态规划计算 $E_0, \dots, E_{k'}$、精确 HS 的 $R_{\mathrm{mark}}$ / $Q_{\mathrm{sep}}$ 及 8 轨可重复脊柱模板判定，总时间为 $\mathrm{poly}(s, |\Sigma_X|, k') = \mathrm{poly}(n)$，故 $\mathrm{R9}_{\mathrm{tree}}(1, k) \in \mathrm{P}$。
  - **关键检查**：若 $k = 0$，由 H1 恒为否；若 $k \ge s(s+1)/2 + 1$，截断不改变任何合法答案，因为有限 $\kappa(A) = \kappa_{\mathrm{template}}(A) \le s(s+1)/2 + 1$。
- **困难性（含显式 $\le 5$ 节点见证，H4）**：直接复用 [05h_tree_pair.md](05h_tree_pair.md) 中从 $\mathrm{GEN}(S, \star, B, t)$ 到全状态 $\le 5$ 节点可达自动机 $A(S, \star, B, t)$ 的 $\le_m^L$ 归约，并输出预算 $k = s(s+1)/2 + 1$（这里 $s = |S| + 5$；无论是写出一元串 $1^k$ 还是二进制表示，长度均为 $O(s^2)$，均可在对数空间内生成）。
  - 若 $t \in \langle B \rangle$，由 `05h` 引理 C，存在由 `V`-形状树 $T_t, T_V$ 与规模 5 的 $T_W$ 构成的脊柱模板；由 [05j_pair_witness.md](05j_pair_witness.md) 的最小见证定理，可将其旁枝压缩至 $\mathrm{HS} \le s(s+1)/2 - 1$，模板本身重复后 HS $\le s(s+1)/2 + 1 = k$（实际上对于 `05h` 中 `Q_reach` 单树本身，`T_t` 可压缩至 $\mathrm{HS}\le s-1$，`T_V = \mathrm{allVTree}(T_t.\mathrm{shape})` 保持同形且同 HS $\le s-1$，故整个模板 HS $\le s \le k$）。
  - 若 $t \notin \langle B \rangle$，由 `05h` 引理 D，即使不限制 HS，每个固定骨架的不同答案表数亦至多 3，故受限于 $\mathrm{HS} \le k$ 时亦恒为 $O(1)$。

因此，**无论 $k$ 采用一元还是二进制编码，也无论是否强制附带 $\le 5$ 节点显式全状态生成见证，$\mathrm{R9}_{\mathrm{tree}}(1, k)$ 均严格为 $\mathrm{P}$-complete**。

## 5　插值复杂度谱系与重新审视 $\mathrm{P}$ vs $\mathrm{NL}$

### 5.1　按 $k(n)$ 生长率的复杂度阶梯

结合 §2.2 的 $\mathrm{NSPACE}[O((k+1)\log n)]$ 上界与单调 $\mathrm{SAC}^c$ 电路到单值 $\mathrm{GEN}$ 原群的标准编码（参见 [src/strahler.py](src/strahler.py) 的 13 门小样例 `sac_magma`）：

| 分支阶数上界 $k(n)$ | 已知上界 | 已知下界 | 备注 |
|---|---|---|---|
| $k = 0$ | $O(1)$ 摘要空间 | — | 仅叶骨架（H1） |
| 固定常数 $k \ge 1$ | $\mathrm{NL}$ | $\mathrm{NL}$-complete（$\le 3$ 节点见证） | H2 + H4 |
| $k = O(\log n)$ | $\mathrm{NSPACE}[O(\log^2 n)] \cap \mathrm{P}$ | $\mathrm{LOGCFL}$-hard（$\mathrm{SAC}^1$） | $\in \mathrm{LOGCFL}$？**开放** |
| $k = O(\log^c n)$ | $\mathrm{NSPACE}[O(\log^{c+1} n)] \cap \mathrm{P}$ | $\mathrm{SAC}^c$-hard | 介于 $\mathrm{NL}$ 与 $\mathrm{P}$ 之间的精细阶梯 |
| 可变 $k$（一元或二进制） | $\mathrm{P}$ | $\mathrm{P}$-complete（$\le 5$ 节点见证） | H3 + H4（借助 `05j` 的 $O(s^2)$ 安全截断） |

**关于 $\mathrm{SAC}^c$-hardness 的构造边界**：对深度 $O(\log^c n)$、扇入无界的单调 OR 层与扇入 2 的单调 AND 层交替电路，将每个无界 OR 门改写为左梳二叉树（新增节点使 HS 至多加 1，而不是按 $\log n$ 增长），每个二元 AND 门将左右孩子 HS 合并至多加 1。因此在 `05h` 的单值 `GEN` 编码中，电路求值为真等价于 $t \in \langle B \rangle$ 存在 HS 至多 $O(\log^c n)$ 的推导树。`src/strahler.py` 的 `sac_magma` 在一个 13 门（$d_{\mathrm{AND}}=2, d_{\mathrm{OR}}=2$）样例上实测 `or1_hs=1, or2_hs=2, top_hs=2`。

### 5.2　对任务第五节六个 $\mathrm{P}$ vs $\mathrm{NL}$ 问题的逐项回应

1. **固定 vs 可变分支阶数的资源差异**：在受限模型 $\mathrm{R9}_{\mathrm{tree}}(1, k)$ 中，固定 $k$ 给出 $\mathrm{NL}$-complete，可变 $k$（即使二进制且限 $\le 5$ 节点见证）给出 $\mathrm{P}$-complete。这精确刻画了“$\mathrm{NL}$ 与 $\mathrm{P}$ 之间的资源跃迁”如何表现为“非结合推导的分支/寄存器栈深度从 $O(1)$ 变为无界（至多 $O(s^2)$）”。
2. **最小不动点的 HS 分层刻画**：$R_{\mathrm{pair}}(A) = \bigcup_{k=0}^{s(s+1)/2-1} R_k(A)$ 把二维并行树不动点分解为至多 $\binom{s+1}{2}$ 层的一维可达性闭包，与半群/文法中的牛顿迭代（Esparza–Kiefer–Luttenberger 2010）在结构上同源（见 [09f](09f_r9_complexity.md)）。
3. **指数级共同历史见证的压缩表示**：`05j` 的 $A_{m,n}$ 中最小显式共同见证树有 $2^{mn+1}-1 = 2^{\Theta(s^2)}$ 个节点，但可用**共享骨架的 DAG 或树直线程序（TSLP）**在 $O(mn) = O(s^2)$ 规模内精确表示（例如 $P_{k+1} = \mathrm{node}(P_k, P_k)$ 仅需 $k+1$ 个节点）。
4. **压缩表示的构造、验证与求值复杂度**（须严格区分是否附带节点状态标注）：
   - **构造**（给定 $(A, p, q)$ 输出共享骨架 DAG/TSLP 见证）：$\mathrm{P}$-complete（因存在性即 $R_{\mathrm{pair}}$ 成员判定）。
   - **验证**（给定共享骨架 DAG 与两侧逐节点的显式状态标注 $(q_1(v), q_2(v))$ 及标号，检验局部转移一致性与根节点为 $(p, q)$）：属于 **$\mathrm{L}$**（仅需对每个 DAG 节点查一次局部转移表）。
   - **求值**（不给状态标注，仅给共享骨架 DAG 与叶/内部标号，计算根节点状态）：$\mathrm{P}$-complete（由单调/一般电路求值直接归约；对照 Ganardi–Lohrey 关于 DAG/TSLP 上 Strahler 数求值的 $\mathrm{P}$-完全性）。若仅给两棵独立未共享的 TSLP 并询问是否同形，亦属多项式时间范畴而非平凡对数空间。
5. **与既有 $\mathrm{P}$-完全等价重述的实质差异**：本阶段并未证明 $\mathrm{P} \neq \mathrm{NL}$ 或 $\mathrm{P} = \mathrm{NL}$。实质新增在于（a）将 `05h` 的同形兼容性与 HS 分层精确绑定，（b）证明最小必要阶数 $\kappa=\kappa_{\mathrm{template}}$ 与 $K(s)=\Theta(s^2)$ 的紧阶（`05j`），（c）在保持显式常数规模全状态可达见证的严苛前提下确立从 $\mathrm{NL}$ 到 $\mathrm{SAC}^c$ 再到 $\mathrm{P}$ 的连续分支阶数谱系。
6. **更精细的层级**：§5.1 的 $k(n) = O(\log^c n)$ 给出 $\mathrm{SAC}^c$-hard 与 $\mathrm{NSPACE}[O(\log^{c+1} n)]$ 的插值窗口，但能否把 $k=O(\log n)$ 紧定在 $\mathrm{LOGCFL}$-complete 仍是开放问题。

> **严格非外推声明**：
> - 指数级最小显式树见证 $\not\Rightarrow$ 指数时间下界（存在 $O(s^2)$ 规模共享 DAG 见证）。
> - 分支阶数下界 $\not\Rightarrow$ 一般图灵机空间下界。
> - 固定 $k$ 属 $\mathrm{NL}$ $\not\Rightarrow$ 可变 $k$ 属 $\mathrm{NL}$。
> - $\mathrm{R9}_{\mathrm{tree}}(1, k)$ 的阶数相变 $\not\Rightarrow$ $\mathrm{P} \neq \mathrm{NL}$。

## 6　主要风险、未闭合缺口与开放命题

1. **Q3.1（$\mathrm{R9}_{\mathrm{tree}}(1, O(\log n))$ 是否属 $\mathrm{LOGCFL}$）**：当前仅证得 $\mathrm{SAC}^1$-hard 与 $\in \mathrm{NSPACE}[O(\log^2 n)] \cap \mathrm{P}$；因 8 轨模板存在性涉及递归一维可达与补判定（$\mathrm{coNSPACE}$），而 $\mathrm{LOGCFL}$ 对补封闭（Borodin–Cook–Dymond–Ruzzo–Tompa 1989），尚待核验是否可用半无界电路直接模拟 `R_k` 分层。
2. **Q3.2（`05i` 定理 3.1 的完整 Lean 机械化）**：`Strahler.lean` 已核验 `repeatCtxHS_stabilize`、`monotone_const_subinterval` 与分层关系等价，但完整的 Ramsey 提取与通信下界仍为纸面证明。
3. **Q3.3（多标记 $d \ge 2$ 之分支阶数分层）**：`05g` 已将固定 $d \ge 2$ 之二分性降级为猜想，其在 HS 受限下的分层行为亦未闭合。

## 7　Lean 4.19.0 形式化核验清单（`proofs/Strahler.lean`）

在 Lean 4.19.0（无 mathlib，仅 `import Std`）下独立编译退出码 `0`，零错误、零警告、零 `sorryAx`。全部 15 条 `#print axioms` 输出如下：

| 定理 | 依赖公理 |
|---|---|
| `Strahler.hsStep_le_iff` | `[propext, Classical.choice, Quot.sound]` |
| `Strahler.hs_zero_iff_leaf` | `[propext, Quot.sound]` |
| `Strahler.hs_le_height` | `[propext, Quot.sound]` |
| `Strahler.pow2_hs_le_size` | `[propext, Quot.sound]` |
| `Strahler.size_le_pow_height` | `[propext, Quot.sound]` |
| `Strahler.plugShape_hs` | `[propext]` |
| `Strahler.evalCtxHS_le_succ_maxSide` | `[propext, Quot.sound]` |
| `Strahler.evalCtxHS_bump_at_maxSide` | `[propext, Quot.sound]` |
| `Strahler.repeatCtxHS_stabilize` | `[propext, Quot.sound]` |
| `Strahler.monotone_const_subinterval` | `[propext, Quot.sound]` |
| `Strahler.rpairLe_zero_iff` | `[propext, Quot.sound]` |
| `Strahler.rpairLe_succ_iff_step` | `[propext, Classical.choice, Quot.sound]` |
| `Strahler.rmarkExact_iff_path` | `[propext]` |
| `Strahler.rmarkLe_iff_exact_path` | `[propext]` |
| `Strahler.qsepHS_iff_path` | *不依赖任何公理* |
