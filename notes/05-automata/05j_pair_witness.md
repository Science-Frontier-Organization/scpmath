# 同形状态对的最小见证与互素周期同步：$K(s)=\Theta(s^2)$

本文件建立第三阶段的核心定量定理：一般 $s$ 状态全定义确定性二叉树自动机上的无序对剪枝上界、互素周期同步构造 $A_{m,n}$ 的完整证明（引理 L1–L6），以及最小必要分支阶数函数 $K(s)=\Theta(s^2)$ 与最小共同骨架见证规模 $W_{\mathrm{pair}}(s)=2^{\Theta(s^2)}$ 的双侧界。配套分支复杂度分层与 $\mathrm{R9}_{\mathrm{tree}}(1, k)$ 复杂度谱系见 [05i_strahler.md](05i_strahler.md)，先例审查见 [09f_r9_complexity.md](../09-prior-work/09f_r9_complexity.md)。本报告包含 Lean 4.19.0（`Std`）机械化证明（[proofs/PairWitness.lean](../../proofs/PairWitness.lean) 与 [proofs/CoprimePeriod.lean](../../proofs/CoprimePeriod.lean)）与离线 Python 复算（[src/strahler.py](../../src/strahler.py)），**尚无外部同行审定**，且**不外推为一般 $\mathrm{P}$ vs $\mathrm{NL}$ 结论**。

## 1　无序对剪枝与一般 $O(s^2)$ 上界（Lean 已核验）

设 $A$ 为状态数 $s = |Q| \ge 1$ 的全定义确定性自底向上二叉树自动机，记 $B = \lfloor s(s+1)/2 \rfloor$。

### 定理 1.1（最小共同见证高度、HS 与规模上界，`PairWitness.lean`）

1. **无序对枚举**（`upairsFrom_length_mul2`）：列举所有无序对 $\{a, b\} \subseteq Q$ 得到长度恰为 $s(s+1)/2$ 的列表 `upairsFrom qs`（$2 \cdot |\mathrm{upairsFrom}(Q)| = s(s+1)$）。
2. **正反序双剪枝**（`min_witness_no_repeat_upair`）：对任意 $(p, q) \in R_{\mathrm{pair}}(A)$，取节点总数最小的同形见证树对 $(T_1, T_2)$（存在性由 `rpair_exists_min_witness`）。则任意根叶路径上的严格祖先 $a$ 与后代 $b$ 处的状态对 $p_a = (\mathrm{eval}_0(T_1|_a), \mathrm{eval}_0(T_2|_a))$ 与 $p_b = (\mathrm{eval}_0(T_1|_b), \mathrm{eval}_0(T_2|_b))$ 必满足：
   $$p_a \neq p_b \qquad \land \qquad p_a \neq (p_{b,2}, p_{b,1}).$$
   - 若 $p_a = p_b$，同时将 $T_1|_a, T_2|_a$ 替换为 $T_1|_b, T_2|_b$，保同形、保求值且严格缩小节点数，矛盾。
   - 若 $p_a = (p_{b,2}, p_{b,1})$，**交换后**将 $T_1|_a$ 替换为 $T_2|_b$、将 $T_2|_a$ 替换为 $T_1|_b$，仍保同形（因 $T_1|_b \sim T_2|_b$）、保两侧求值且严格缩小节点数，矛盾。
3. **$R_{\mathrm{pair}}$ 紧阶上界**（`min_witness_height_bound`、`rpair_low_witness`）：每条根叶路径包含 $\mathrm{height}+1$ 个互异无序状态对，故：
   $$\mathrm{height}(T_1) \le \frac{s(s+1)}{2} - 1, \qquad \mathrm{HS}(T_1) \le \frac{s(s+1)}{2} - 1, \qquad |T_1| + 1 \le 2^{s(s+1)/2}.$$
4. **单树可达性锐界**（`qreach_low_witness`）：对任意 $q \in Q_{\mathrm{reach}}(A)$，存在单树见证满足 $\mathrm{height}(T) \le s - 1$ 且 $\mathrm{HS}(T) \le s - 1$。
5. **单标记 $R_{\mathrm{mark}}$ 界**（`rmark_low_hs`）：对任意 $(r_0, r_1, m_0, m_1) \in R_{\mathrm{mark}}(A)$，保留根到标记位点的路径不变，将路径外每个旁枝替换为其最小 $R_{\mathrm{pair}}$ 见证（HS $\le B - 1$）。于是标记位点处 HS $\le B$，向上经过至多一处同阶旁枝后稳定不超过 $B$，即：
   $$\mathrm{HS}(T_0) \le \frac{s(s+1)}{2}.$$
6. **脊柱模板统一分支阶数上界**（`template_hs_upper_bound`）：设 $h_{\mathrm{base}} \le s - 1$、分离尾部 $\mathrm{maxSideHS}(c_{\mathrm{sep}}) \le s - 1$（由 `qreach_low_witness` 压得）。对任意重复次数 $m \in \mathbb{N}$：
   - **脊柱直接打标情形**（循环体 `c_loop_spine` 所有旁枝压至 $R_{\mathrm{pair}}$，故 $\mathrm{maxSideHS} \le B - 1$）：无标记及标记树满足 $\mathrm{evalCtxHS}(c_{\mathrm{sep}}, \mathrm{repeatCtxHS}(c_{\mathrm{loop\_spine}}, m, h_{\mathrm{base}})) \le B = s(s+1)/2$；
   - **旁枝内部打标且全副本同骨架情形**（循环体 `c_loop_side` 所有副本携带压缩后的 $R_{\mathrm{mark}}$ 同形旁枝，故 $\mathrm{maxSideHS} \le B$）：全部树满足 $\mathrm{evalCtxHS}(c_{\mathrm{sep}}, \mathrm{repeatCtxHS}(c_{\mathrm{loop\_side}}, m, h_{\mathrm{base}})) \le B + 1 = s(s+1)/2 + 1$；
   - **单次插入标记旁枝情形**（$h_{\mathrm{mark}} \le B$ 挂在 HS $\le B$ 的脊柱上再经 `c_loop_spine` 重复）：HS $\le B + 1 = s(s+1)/2 + 1$。

由此在 [05i_strahler.md](05i_strahler.md) 定理 3.1 下得到一般上界（纸面推论）：
$$K(s) \le \frac{s(s+1)}{2} + 1 \le s^2 + 1 \quad (s \ge 1), \qquad W_{\mathrm{pair}}(s) \le 2^{s(s+1)/2} - 1.$$

> **注记**：`template_hs_upper_bound` 对基态 $h_{\mathrm{base}}$ 使用 `qreach_low_witness`（$\le s-1$）且要求 `c_sep` 来自对角可达旁枝（$\le s-1$）。对于一般的非对角尾部，仅当其不高于 $B-1$ 时给出 $B$（脊柱打标）与 $B+1$（旁枝打标），在 `05i` 中所有标准脊柱模板均满足上述条件。

## 2　互素周期同步构造 $A_{m,n}$

取任意互素整数 $m, n \ge 2$（$\gcd(m, n) = 1$）。构造全定义确定性自底向上二叉树自动机 $A_{m,n}$：
- 状态集 $Q = \{L, W, Y, D\} \sqcup \{A_0, \dots, A_{m-1}\} \sqcup \{B_0, \dots, B_{n-1}\}$，共 $s = m + n + 4$ 个状态。
- 历史字母表 $\Sigma_X = \{c_W, c_Y, c_D\} \sqcup \{c_{A,0}, \dots, c_{A,m-1}\} \sqcup \{c_{B,0}, \dots, c_{B,n-1}\}$。
- 输出函数：仅 $\mathrm{out}(Y) = 1$，其余状态均输出 $0$。
- **无标记转移** $\delta_0(q_l, q_r, x)$：
  1. 所有叶节点输出 $L$。
  2. $(L, L, x)$：$c_{A,0}\mapsto A_0$，$c_{B,0}\mapsto B_0$，$c_W\mapsto W$，$c_Y\mapsto Y$，其余 $\mapsto D$。
  3. $(L, A_0, c_{A,i}) \mapsto A_i$；$(A_0, L, c_{B,j}) \mapsto B_j$；该二配对配其他字母 $\mapsto D$。
  4. $(A_i, A_i, x) \mapsto A_{(i+1)\bmod m}$；$(B_j, B_j, x) \mapsto B_{(j+1)\bmod n}$。
  5. 对 $z \in \{W, Y\}$ 与 $r \in \{A_{m-1}, B_{n-1}\}$：$(z, r, x) \mapsto z$。
  6. 其余一切情形均转入 $D$（含 $i \neq i'$ 的 $(A_i, A_{i'})$、$j \neq j'$ 的 $(B_j, B_{j'})$ 及一切含 $D$ 或右侧含 $W/Y$ 的组合）。
- **有标记转移** $\delta_1(q_l, q_r, x)$：仅 $(W, B_{n-1}, x) \mapsto Y$；其余全部（含所有叶节点）输出 $D$。

## 3　引理 L1–L6 的完整证明

以下 L1–L5 全部在 [proofs/CoprimePeriod.lean](../../proofs/CoprimePeriod.lean) 中完成无 `sorry` 机械化核验；L6 为直接的渐近代数推论。

### 引理 L1（全状态 $\le 5$ 节点可达，`all_states_reachable_le_5`）

- $L$：$\mathrm{leaf}(c_D)$（1 节点）。
- $W, Y, D, A_0, B_0$：分别取 $\mathrm{node}(x, \mathrm{leaf}(c_D), \mathrm{leaf}(c_D))$，$x \in \{c_W, c_Y, c_D, c_{A,0}, c_{B,0}\}$（各 3 节点）。
- $A_i$（$0\le i < m$）：$\mathrm{node}(c_{A,i}, \mathrm{leaf}(c_D), T_{A_0})$（5 节点），其中 $T_{A_0}$ 为 $A_0$ 的 3 节点见证。
- $B_j$（$0\le j < n$）：$\mathrm{node}(c_{B,j}, T_{A_0}, \mathrm{leaf}(c_D))$（5 节点）。

### 引理 L2（共同骨架的叶深度同余与互素下界，`common_shape_path_congruence`、`target_pair_path_ge_mn`）

先注意到 $\mathrm{eval}_0(T) = L \iff T.\mathrm{shape} = \mathrm{leaf}$（`evalU_eq_L_iff_leaf`），因为 $\delta_0$ 从不输出 $L$。

对同形树对 $T_1 \sim T_2$ 若 $\mathrm{eval}_0(T_1)=A_i$ 且 $\mathrm{eval}_0(T_2)=B_j$，则对共同骨架的**每条根叶路径** $p$（按边数计长 $h = |p|$），必有：
$$h \ge 1, \qquad h - 1 \equiv i \pmod{m}, \qquad h - 1 \equiv j \pmod{n}.$$

**证明（结构归纳）**：$T_1, T_2$ 均不能为叶（叶输出 $L$）。令 $T_1 = \mathrm{node}(x_1, l_1, r_1)$、$T_2 = \mathrm{node}(x_2, l_2, r_2)$。考察 $\delta_0(l_1, r_1, x_1)=A_i$ 的三种可能前驱：
1. $(L, L)$（$i=0$）：则 $l_1, r_1$ 均为叶，由同形性 $l_2, r_2$ 亦为叶，故 $\mathrm{eval}_0(T_2)=B_j$ 必来自 $(L, L)$ 且 $j=0$。两片叶的深度均为 $h=1$，满足 $h-1 = 0 \equiv 0 \pmod{m, n}$。
2. $(L, A_0)$（左捷径）：则 $l_1$ 为叶而 $r_1$ 非叶；由同形性 $l_2$ 为叶（求值 $L$）而 $r_2$ 非叶（求值 $\neq L$）。但没有任何 $(L, q\neq L)$ 的转移能输出 $B_j$，矛盾！**左右捷径在共同骨架上互斥并完全消去。**
3. $(A_{i'}, A_{i'})$ 且 $(i'+1)\bmod m = i$：则 $l_1, r_1$ 均非叶，故 $l_2, r_2$ 均求值 $\neq L$，于是 $\mathrm{eval}_0(T_2)=B_j$ 必来自 $(B_{j'}, B_{j'})$ 且 $(j'+1)\bmod n = j$。对 $(l_1, l_2)$ 与 $(r_1, r_2)$ 应用归纳假设，再加 1 即得 $h-1 \equiv i \pmod m$ 且 $h-1 \equiv j \pmod n$。

特别地，对目标对 $(A_{m-1}, B_{n-1})$，每条根叶路径长度 $h$ 同时满足 $h \equiv 0 \pmod m$ 与 $h \equiv 0 \pmod n$。由 $\gcd(m, n) = 1$（`coprime_mul_dvd`，在 Lean 中自证 Bézout 恒等式 `bezout_aux`）得 $mn \mid h$；又 $h \ge 1$，故 $h \ge mn$。**注意该证明自动排除了非平衡树及捷径与递归混合使用的情形。**

### 引理 L3（最小阶数、最小节点数与完全二叉树紧性，`min_depth_bounds`、`target_pair_min_hs_and_size`、`perfect_achieves_target`）

对任意骨架 $S$，若每条根叶路径长度 $\ge d$，则由结构归纳（对 $d=0$ 平凡；对 $d=d'+1$，左右子树叶深度均 $\ge d'$）：
$$\mathrm{HS}(S) \ge d, \qquad |S| + 1 \ge 2^{d+1}.$$
代入 $d = mn$ 即得 $(A_{m-1}, B_{n-1})$ 的任意共同骨架均满足：
$$\mathrm{HS}(S) \ge mn, \qquad |S| \ge 2^{mn+1} - 1.$$
另一方面，高为 $mn$ 的完全平衡满二叉树 $P_{mn}$ 满足 $\mathrm{HS}(P_{mn}) = mn$ 且 $|P_{mn}| = 2^{mn+1}-1$。其同形标号 $T_A$（深度 1 放 $c_{A,0}$，其上全用递归规则 $(A_i, A_i)\to A_{(i+1)\bmod m}$）与 $T_B$（深度 1 放 $c_{B,0}$）分别求值为 $A_{(mn-1)\bmod m}=A_{m-1}$ 与 $B_{(mn-1)\bmod n}=B_{n-1}$，精确达到双下界。

### 引理 L4（$\mathrm{HS}\le mn$ 下每固定骨架至多 4 张答案表，`ansTable_tetrachotomy`、`low_hs_distinct_tables_le_4`）

这是对所有可能泄漏渠道（$Y$ 无标记捷径、$W$ 意外生成、非脊柱标记、非平衡树、捷径混用）的对抗性封堵证明：

1. **标记态封闭性与右支彻底消亡**（`evalM_Y_or_D`、`evalM_right_eq_D`）：对任意树 $T$ 与任意位置 $p$，$\mathrm{eval}_1(T, p) \in \{Y, D\}$；因为 $\delta_0$ 在右参数为 $Y$ 或 $D$ 时恒输出 $D$，故凡包含 `.right` 的位置必有 $\mathrm{eval}_1(T, p) = D$，只有纯左脊柱位置 `spinePath k` 可能输出 $Y$。
2. **$Y$ 捷径与 $W$ 标记的互斥**（`evalM_eq_Y_imp_evalU_W`、`evalU_eq_Y_imp_evalM_D`）：向上回溯可知，若某位置 $p$ 满足 $\mathrm{eval}_1(T, p) = Y$，则必有 $\mathrm{eval}_0(T) = W$。逆否即：若无标记根 $\mathrm{eval}_0(T) = Y$，则一切单标记位置恒输出 $D$（`0`），仅产生唯一答案表 $f_1 = (\text{none}\mapsto 1, \text{some}\ p\mapsto 0)$。
3. **$\mathrm{eval}_0(T) = W$ 迫使脊柱结构完全静态锁定**（`evalU_eq_W_spine_structure`、`evalU_eq_W_last_right_leaf`、`evalM_spine_eq_Y_iff_of_evalU_W`）：对任意求值 $W$ 的树 $T$，其骨架左脊柱底端最后一个右孩子必为 $\mathrm{leaf}$（即 $l_{\text{bot}} = \mathrm{node}(c_W, \mathrm{leaf}, \mathrm{leaf})$），且对于所有更靠上的右兄弟 $r_k$（$k + 1 < \mathrm{leftDepth}(S)$），其求值必满足 $\mathrm{eval}_0(r_k) \in \{A_{m-1}, B_{n-1}\}$；同时 `evalM T (spinePath k) = Y` 当且仅当 $\mathrm{eval}_0(r_k) = B_{n-1}$。
   - **关键封堵**：某个非歧义右兄弟 $r_k$ 即使也能生成 $D$，也不能被改成 $D$ 来翻转答案表，因为改成 $D$ 会立即杀死整条左脊柱的 $\mathrm{eval}_0 = W$，导致全表塌缩为 $f_0 \equiv 0$！
4. **至多一个歧义右兄弟**（`shapeIsAmbig_hs_ge_mn`、`hs_le_mn_at_most_one_ambig`）：称骨架 $r$ 为歧义的，若它既可生成 $A_{m-1}$ 又可生成 $B_{n-1}$。由 L3，任何歧义 $r$ 必有 $\mathrm{HS}(r) \ge mn$。若左脊柱上存在两个不同位置 $j_1 < j_2$ 均为歧义，则在 $j_1$ 处左孩子包含 $r_{j_2}$（故 HS $\ge mn$），右孩子为 $r_{j_1}$（HS $\ge mn$），合并后 $\mathrm{HS}(S) \ge mn + 1$，与 $\mathrm{HS}(S) \le mn$ 矛盾。
5. **四表分类定理**（`ansTable_tetrachotomy`）：对任意固定骨架 $S$（$\mathrm{HS}(S) \le mn$），静态定义四张表：$f_0$（全 $0$）、$f_1$（仅无标记位为 $1$）、$f_2$（标记位为 $1$ 当且仅当位于 `OnlyB` 右兄弟处）、$f_3$（同 $f_2$，并在唯一的歧义右兄弟 $j^*$ 处额外置 $1$；若无歧义兄弟则 $f_3 = f_2$）。任一树 $T$（$T.\mathrm{shape} = S$）的答案表必属 $\{f_0, f_1, f_2, f_3\}$，故至多 $4$ 张（`low_hs_distinct_tables_le_4`），信息需求恒为 $O(1)$。

### 引理 L5（$\mathrm{HS}\le mn+1$ 的线性 $\mathrm{INDEX}$ 编码与 $\kappa(A_{m,n})=mn+1$，`high_hs_index_family`）

取 $T_W = \mathrm{node}(c_W, \mathrm{leaf}(c_D), \mathrm{leaf}(c_D))$（规模 $3$，$\mathrm{HS}=1$），以及 L3 的完全平衡树 $T_A, T_B$（共同骨架 $P_{mn}$，$\mathrm{HS}=mn$，规模 $2^{mn+1}-1$）。对任意比特串 $b = b_0\dots b_{N-1} \in \{0, 1\}^N$，沿左脊柱依次拼接旁枝 $T_B$（若 $b_k=1$）或 $T_A$（若 $b_k=0$）：
- 树骨架仅依赖 $N$；总节点数为 $3 + N \cdot 2^{mn+1}$（`encodeTree_size`）。
- 所有编码树的 HS $\le mn + 1$（`encodeTree_hs_le`；当 $N\ge 2$ 时恰为 $mn+1$）。
- 无标记根恒为 $W$；第 $k$ 个脊柱节点打标记后输出 $1 \iff b_k = 1$（`encodeTree_readout`），产生 $2^N$ 张两两不同的答案表（`encodeTree_ansTable_injective`）。

结合 L4 与 L5，在固定 $A_{m,n}$ 下精确得到：
$$\kappa(A_{m,n}) = \kappa_{\mathrm{template}}(A_{m,n}) = mn + 1.$$

> **编码常数与渐近率的严格区分**：对**固定**的 $(m, n)$，上述编码树的规模是 $3 + N \cdot 2^{mn+1} = \Theta_{m,n}(N)$，关于输入位串长度 $N$ 确为线性，因而精确零误差与固定逐问随机误差下均为 $\Omega_{m,n}(N)$ 信息需求。但当 $(m, n)$ 随自动机规模 $s = m+n+4$ 变化时，单块模板常量 $2^{mn+1} = 2^{\Theta(s^2)}$ 呈指数爆炸——**绝不能将其隐藏为关于自动机输入规模的多项式常数**，也不能把该见证规模下界误读为时间下界。

### 引理 L6（$K(s)=\Theta(s^2)$ 与 $W_{\mathrm{pair}}(s)=2^{\Theta(s^2)}$ 的双侧界）

对任意 $r \ge 2$ 取互素对 $(m, n) = (r, r+1)$，则 $s = 2r + 5$，$mn = r(r+1) = (s-5)(s-3)/4 = s^2/4 - 2s + 15/4$。结合定理 1.1 的上界与 L3/L5 的下界：
$$\frac{s^2}{4} - O(s) \le K(s) \le \frac{s(s+1)}{2} + 1 = \frac{s^2}{2} + O(s),$$
且定义 $W_{\mathrm{pair}}(s)$ 为状态数 $\le s$ 自动机中某个可达同形状态对所需的最小共同骨架节点数之最大值，则：
$$2^{s^2/4 - O(s)} \le W_{\mathrm{pair}}(s) \le 2^{s^2/2 + O(s)} - 1, \quad \text{即 } W_{\mathrm{pair}}(s) = 2^{\Theta(s^2)}.$$
对于偶数 $s = 2r+6$（$r\ge 2$），无需另择互素对：直接在 $A_{r, r+1}$（状态数 $2r+5$）上**添加一个孤立死状态 $D'$**（一切既有转移均不变、任何含 $D'$ 的转移均落入 $D$，仅用新符号在 $(L, L)$ 上直达 $D'$ 以保持 $\le 5$ 节点可达），即得状态数恰为 $s = 2r+6$ 且 $\kappa = r(r+1)+1 = s^2/4 - O(s)$、$W_{\mathrm{pair}}(s) \ge 2^{r(r+1)+1}-1 = 2^{s^2/4 - O(s)}$ 的自动机（对任意足够大的 $s$ 统一成立）。

**开放常数缺口**：$K(s)/s^2$ 的上下界常数之间仍存在 $1/4$ 与 $1/2$ 的 2 倍差额（源于上界使用无序对总数 $\binom{s+1}{2} \sim s^2/2$，而双周期同步构造中 $s = m + n + 4$ 受限于 AM–GM 极值 $mn \le ((s-4)/2)^2 \sim s^2/4$）。能否用三周期或一般非交换置换群把下界常数提升至 $1/2$，或把上界压缩至 $s^2/4$，留作明确开放问题。

## 4　离线 Python 复算结果（`data/strahler.json`）

通过 [src/strahler.py](../../src/strahler.py) 以精确分层闭包（不展开指数树）及小树全枚举进行独立核验，全部断言通过：

### 4.1　互素参数族 $A_{m,n}$ 分层验证

| $(m, n)$ | $s$ | $mn$ | 实测可达最大节点 | 节点分布 `{1,3,5}` | `first_hs_target` | 最小完全树节点 $2^{mn+1}-1$ | 4 轨 `template` (`mn` / `mn+1`) | 8 轨 `template` (`mn` / `mn+1`) | $R_{\mathrm{pair}}$ 上界 / 模板上界 |
|---|---:|---:|---:|---|---:|---:|---|---|---:|
| $(2,3)$ | 9 | 6 | 5 | `{1:1, 3:5, 5:3}` | 6 | 127 | `false` / `true` | `false` / `true` | 44 / 46 |
| $(2,5)$ | 11 | 10 | 5 | `{1:1, 3:5, 5:5}` | 10 | 2,047 | `false` / `true` | `false` / `true` | 65 / 67 |
| $(3,4)$ | 11 | 12 | 5 | `{1:1, 3:5, 5:5}` | 12 | 8,191 | `false` / `true` | `false` / `true` | 65 / 67 |
| $(3,5)$ | 12 | 15 | 5 | `{1:1, 3:5, 5:6}` | 15 | 65,535 | — | — | 77 / 79 |
| $(4,5)$ | 13 | 20 | 5 | `{1:1, 3:5, 5:7}` | 20 | 2,097,151 | — | — | 90 / 92 |
| $(5,6)$ | 15 | 30 | 5 | `{1:1, 3:5, 5:9}` | 30 | 2,147,483,647 | — | — | 119 / 121 |
| $(6,7)$ | 17 | 42 | 5 | `{1:1, 3:5, 5:11}` | 42 | 8,796,093,022,207 | — | — | 152 / 154 |

注：对 $(2,3),(2,5),(3,4)$，脚本完整执行了精确 HS 分层的多步 4 轨必要判据（`has_hs_template`）与单步 8 轨充分判据（`has_8track_template`，同时要求双分支保持 $(w,w)$ 与可分对 $(m_0,m_1)$），均精确卡在 `mn = false, mn + 1 = true`。对 $(3,5)\text{–}(6,7)$，因 4/8 轨状态空间随 $mn$ 增长，仅运行了 $R_k$ 分层闭包（直接验证目标对在 $mn-1$ 层缺失、在 $mn$ 层首次出现）。

### 4.2　$A_{2,3}$ 低阶全枚举、混合极值与高阶符号测试

- **全枚举（1–6 叶，共 65 种骨架，HS $\le 2 \le 6$）**：不同答案表数量直方图 `{1: 59, 2: 4, 3: 2}`，最大值 $3 \le 4$。
- **非平衡混合 $\mathrm{HS}=6$ 骨架**（左脊柱自底向上依次挂 `OnlyB`、`OnlyA` 及单个 $P_6$ 歧义旁枝）：恰得 **$4$ 张**不同答案表（`[0,[0,0,0]]`、`[0,[0,0,1]]`、`[0,[1,0,1]]`、`[1,[0,0,0]]`），其中 $W$-根恰 $2$ 张，精确打满引理 L4 的上界 $4$。
- **符号化高阶脊柱（$b=1,2,3,4$）**：$b=1$（HS=6，规模 131）得 $2$ 张 $W$-根表；$b=2$（HS=7，259）得 $4$ 张；$b=3$（HS=7，387）得 $8$ 张；$b=4$（HS=7，515）得 $16$ 张，精确印证 $\mathrm{INDEX}$ 指数增长。
- **稳定化与剪枝自检（扩审增强）**：10,200 组 `repeatCtxHS` 稳定化验证、500 组单调序列鸽巢验证及 **16** 组精确鸽巢紧性反例（长度 $(k+1)R$ 无长 $R+1$ 常值段）全部通过；3 状态交换循环自动机（`swap3`）实现全部 9 个状态对，最大最小高度为 $2 \le 5 < 8$；显式 3 状态锐例 `tight3` 精确达到无序对上界 **`5 = 3·4/2 - 1`**；确定性随机 3 状态与 4 状态自动机各 50 台（共 100 台）最大最小高度分别为 $4 \le 5$ 与 $5 \le 9$，全部满足上界。低阶枚举中已同时断言左右两侧标记传播与 `step_m` 对历史符号无关，混合 $\mathrm{HS}=6$ 检查中的 $P_6$ 状态集改为自底向上精确计算。

## 5　Lean 4.19.0 形式化核验清单

两个文件均在 Lean 4.19.0（无 mathlib，仅 `import Std`）下独立编译退出码 `0`，零错误、零警告、零 `sorryAx`。

### 5.1　`proofs/PairWitness.lean`（8 条核心定理）

| 定理 | 依赖公理 |
|---|---|
| `PairWitness.upairsFrom_length_mul2` | `[propext, Quot.sound]` |
| `PairWitness.min_witness_no_repeat_upair` | `[propext, Quot.sound]` |
| `PairWitness.min_witness_height_bound` | `[propext, Classical.choice, Quot.sound]` |
| `PairWitness.rpair_low_witness` | `[propext, Classical.choice, Quot.sound]` |
| `PairWitness.qreach_low_witness` | `[propext, Classical.choice, Quot.sound]` |
| `PairWitness.rmark_low_hs` | `[propext, Classical.choice, Quot.sound]` |
| `PairWitness.repeatCtxHS_le` | `[propext, Quot.sound]` |
| `PairWitness.template_hs_upper_bound` | `[propext, Quot.sound]` |

### 5.2　`proofs/CoprimePeriod.lean`（18 条核心定理）

| 定理 | 依赖公理 |
|---|---|
| `CoprimePeriod.all_states_reachable_le_5` | `[propext, Quot.sound]` |
| `CoprimePeriod.common_shape_path_congruence` | `[propext, Quot.sound]` |
| `CoprimePeriod.target_pair_path_ge_mn` | `[propext, Quot.sound]` |
| `CoprimePeriod.min_depth_bounds` | `[propext, Quot.sound]` |
| `CoprimePeriod.target_pair_min_hs_and_size` | `[propext, Quot.sound]` |
| `CoprimePeriod.perfect_achieves_target` | `[propext, Quot.sound]` |
| `CoprimePeriod.evalM_Y_or_D` | `[propext]` |
| `CoprimePeriod.evalM_right_eq_D` | `[propext]` |
| `CoprimePeriod.evalM_eq_Y_imp_evalU_W` | `[propext, Quot.sound]` |
| `CoprimePeriod.evalU_eq_Y_imp_evalM_D` | `[propext, Quot.sound]` |
| `CoprimePeriod.hs_le_mn_at_most_one_ambig` | `[propext, Quot.sound]` |
| `CoprimePeriod.ansTable_tetrachotomy` | `[propext, Classical.choice, Quot.sound]` |
| `CoprimePeriod.low_hs_distinct_tables_le_4` | `[propext, Classical.choice, Quot.sound]` |
| `CoprimePeriod.encodeTree_size` | `[propext, Quot.sound]` |
| `CoprimePeriod.encodeTree_hs_le` | `[propext, Classical.choice, Quot.sound]` |
| `CoprimePeriod.encodeTree_readout` | `[propext, Quot.sound]` |
| `CoprimePeriod.encodeTree_ansTable_injective` | `[propext, Classical.choice, Quot.sound]` |
| `CoprimePeriod.high_hs_index_family` | `[propext, Classical.choice, Quot.sound]` |
