# 受限分支阶数下的最小共同见证规模 $W(s, k)$ 与压缩验证

本报告确立第四阶段关于 **Horton–Strahler 受限最小共同历史见证规模 $W(s, k)$** 的紧渐近界，以及显式展开树、共享骨架 DAG/TSLP 压缩表示、带标注验证、无标注求值与构造之间的严格复杂度分离。配套 `LOGCFL` 边界、`NC²`-hardness 及 Bienvenu 等 (2017) 审查见 [05k_logcfl_boundary.md](05k_logcfl_boundary.md)；先例对照见 [09f_r9_complexity.md](../09-prior-work/09f_r9_complexity.md)。本报告核心定量定理已在 Lean 4.19.0（[proofs/BoundedWitness.lean](../../proofs/BoundedWitness.lean)，13 条定理，零 `sorryAx`）中完成机械化验证，并经 [src/bounded_witness.py](../../src/bounded_witness.py) 离线复算，**尚无外部同行审定**。

## 1　定义与主定理

对任意状态数 $s = |Q| \ge 1$ 的全定义确定性自底向上二叉树自动机 $A$ 与整数 $k \ge 0$，记 $R_k(A) = \{(p, q) \in Q^2 \mid \exists T_1 \sim T_2,\ \mathrm{HS}(T_1) \le k,\ \mathrm{eval}_0(T_1)=p,\ \mathrm{eval}_0(T_2)=q\}$。定义：
$$W(s, k) = \max_{\substack{|Q| \le s \\ (p, q) \in R_k(A)}} \min \bigl\{ |T_1| : T_1 \sim T_2,\ \mathrm{HS}(T_1) \le k,\ \mathrm{eval}_0(T_1) = p,\ \mathrm{eval}_0(T_2) = q \bigr\},$$
其中 $|T_1|$ 为二叉树总节点数（叶为 $1$，内部节点 $1 + |l| + |r| = 2\cdot\mathrm{leaves}(T_1) - 1$）。同时定义精确 Pascal 累和与极值 Pascal 树：
$$P(h, k) = \sum_{j=0}^{k} \binom{h}{j} \quad \bigl(P(0, k) = P(h, 0) = 1,\quad P(h+1, k+1) = P(h, k+1) + P(h, k)\bigr),$$
$$\mathrm{pascalTree}(0, k) = \mathrm{pascalTree}(d, 0) = \mathrm{leaf}, \qquad \mathrm{pascalTree}(d+1, k+1) = \mathrm{node}\bigl(\mathrm{pascalTree}(d, k+1),\, \mathrm{pascalTree}(d, k)\bigr).$$
其叶数恰为 $P(d, k)$（`pascalTree_leaves`），节点数恰为 $2 P(d, k) - 1$（`pascalTree_size`），Horton–Strahler 数恰为 $\min(d, k)$（`pascalTree_hs`）。

> **主定理（$W(s, k)$ 的精确 Pascal 双侧界，Lean 已核验）**：
> 1. **一般上界**：对一切 $s \ge 1$ 与 $k \ge 0$，令 $U = \frac{s(s+1)}{2} - 1$，则：
>    $$W(s, k) \le 2 P(U, k) - 1 = 2 \sum_{j=0}^{k} \binom{s(s+1)/2 - 1}{j} - 1.$$
> 2. **匹配下界（`CoprimePascal(m, n, k)`）**：对任意互素整数 $m, n \ge 2$ 与 $k \ge 1$，存在状态数为 $s = (m + n)(k + 1) + 1$ 的全定义确定性二叉树自动机 $A_{m,n,k}$ 及其可达对 $(A_{m-1, k}, B_{n-1, k}) \in R_k(A_{m,n,k})$，其**任意**同形无标记见证树（甚至不限 HS！）均满足：
>    $$|T_1| \ge 2 P(mn - 1, k) - 1,$$
>    且由 $\mathrm{pascalTree}(mn - 1, k)$（$\mathrm{HS} = \min(mn - 1, k) \le k$）精确达到等号。

## 2　上下界证明要点（`BoundedWitness.lean`）

### 2.1　保 `HS` 无序对剪枝与 Pascal 上界

1. **组合叶数上界（`leaves_le_pascal`、`size_le_pascal`）**：对任意满二叉树骨架 $S$，有 $\mathrm{leaves}(S) \le P(\mathrm{height}(S), \mathrm{HS}(S))$。归纳时设 $H = \max(h_l, h_r)$：
   - 若 $\mathrm{HS}(l) = \mathrm{HS}(r) = r$，则 $\mathrm{HS}(S) = r + 1$，叶数 $\le 2 P(H, r) \le P(H, r+1) + P(H, r) = P(H+1, r+1)$；
   - 若 $\mathrm{HS}(l) \neq \mathrm{HS}(r)$（不妨 $\mathrm{HS}(l) < \mathrm{HS}(r) = r'+1$），则 $\mathrm{HS}(l) \le r'$ 且 $\mathrm{HS}(S) = r'+1$，叶数 $\le P(H, r') + P(H, r'+1) = P(H+1, r'+1)$。
2. **保 `HS` 的正反序双剪枝（`rpairLe_min_no_repeat_upair`、`rpairLe_min_height_bound`）**：与 [05j_pair_witness.md](05j_pair_witness.md) 的关键区别在于这里最小化的是 **$\mathrm{HS} \le k$ 集合内**的节点数。将祖先子树 $S_a$ 替换为后代子树 $S_b$（或在反序重复 $(p, q)$ 与 $(q, p)$ 时交换左右两棵树后再替换）时，因 $\mathrm{HS}(S_b) \le \mathrm{HS}(S_a)$（`shapeAt_hs_le`）且骨架上下文替换关于 `HS` 单调（`replaceShape_hs_le`），替换后新树的 **$\mathrm{HS}$ 仍 $\le k$** 且节点数严格减小，矛盾！
3. 因此任何最长根叶路径上至多出现 $\frac{s(s+1)}{2}$ 个互异无序状态对，即 $\mathrm{height}(T_1) \le U = \frac{s(s+1)}{2} - 1$。代入 `size_le_pascal` 并利用 $P$ 对双变元的单调性即得 `rpairLe_min_witness_size_le_pascal`。

### 2.2　`CoprimePascal(m, n, k)` 匹配下界

构造全定义确定性自动机 $A_{m,n,k}$：
- **状态集**：$Q = \{A(i, c)\}_{i \in \mathbb{Z}_m,\, 0 \le c \le k} \sqcup \{B(j, c)\}_{j \in \mathbb{Z}_n,\, 0 \le c \le k} \sqcup \{\mathrm{dead}\}$，总状态数恰为 $s = (m + n)(k + 1) + 1$（`cpStateList_length`）。
- **叶转移** `cpLeaf`：当 $c = 0$ 时允许任意 $A(i, 0)$ 与 $B(j, 0)$；当 **$c \ge 1$** 时**仅**允许 $A(0, c)$ 与 $B(0, c)$，其余 $\mapsto \mathrm{dead}$。
- **内部转移** `cpInt`（与符号无关）：
  $$(A(i, c),\, A(i, c-1)) \mapsto A((i+1)\bmod m,\, c), \qquad (B(j, c),\, B(j, c-1)) \mapsto B((j+1)\bmod n,\, c) \quad (c \ge 1),$$
  其余全部转入 $\mathrm{dead}$。
- **目标状态对**：$(A(m-1, k),\, B(n-1, k))$。

**核心归纳（`coprimePascal_depth_congruence`）**：沿任一同形见证 $(T_1, T_2)$ 从根向下走 $d$ 步（含 $r$ 次右转），两侧必同步处于 $(A(i, k-r), B(j, k-r))$ 且满足 $(d + i + 1) \equiv 0 \pmod{m}$、$(d + j + 1) \equiv 0 \pmod{n}$。若在 $d < mn - 1$ 时遇到一片右转次数 $r < k$ 的叶子，则 $c = k - r \ge 1$，迫使 $i = 0$ 与 $j = 0$，从而 $m \mid (d+1)$ 且 $n \mid (d+1)$。由 $\gcd(m, n) = 1$（`coprime_mul_dvd`）得 $mn \mid (d+1)$，与 $0 < d+1 < mn$ 矛盾！

因此共同骨架 $S$ 满足谓词 `DepthOrRight (m*n - 1) k S`（每片右转数 $< k$ 的叶子深度均 $\ge mn - 1$），由 `depthOrRight_leaves_ge_pascal` 得 $\mathrm{leaves}(S) \ge P(mn - 1, k)$。另一方面，显式标注 `labelA` / `labelB` 在 $\mathrm{pascalTree}(mn - 1, k)$ 上精确达到 `HS = min(mn - 1, k) ≤ k` 与节点数 $2 P(mn - 1, k) - 1$（`coprimePascal_pascalTree_achieves`）。

> **第四阶段专项审查补充注记（针对提交 `fc30f00`，详见 [05m_phase4_repair.md](05m_phase4_repair.md) §5）**：
> 1. **模型与量词对齐**：$W(s, k)$ 针对**全部** $|Q| \le s$ 全定义确定性自动机（无 $\le 5$ 节点可达限制、无字母表限制），§3.1 之精确 $s$ 填充现改用 **1 节点叶可达死状态**（阈值 $s \ge 5k + 6$）替代“孤立死状态”措辞；$W^{\le 5}(s, k)$ 仍列于 §7 第 2 条开放工作。
> 2. **固定 $k$ 与增长 $k$ 常数分离**：固定 $k$ 之上下界比值含 $k^{-\Theta(k)}$ 衰减因子，**不可**直接代入增长 $k$。§3.2 现改用直接非渐近 Pascal 推导收紧次阶误差为 $-3c L \log_2 L \le \log_2 W - 2c L^2 \le -c L \log_2 L$（加 $O_c(L)$），并把 §5.2 精确整数表扩展至 $s = 2^{100}$。

## 3　两类重要渐近区间的紧阶

### 3.1　固定常数 $k \ge 1$：精确多项式次数 $2k$

- **上界**：$U = s(s+1)/2 - 1 = \Theta(s^2)$，故 $P(U, k) = \sum_{j=0}^{k} \binom{U}{j} = \frac{1}{2^k k!} s^{2k} + O_k(s^{2k-1})$，即 $W(s, k) \le \frac{2}{2^k k!} s^{2k} + O_k(s^{2k-1})$。
- **下界**：对一切 **$s \ge 5k + 6$**，取互素对 $(m, n) = (r, r+1)$，其中 $r = \lfloor \frac{s-1}{2(k+1)} - \frac{1}{2} \rfloor \ge 2$，基础状态数 $s_{\mathrm{base}} = (2r+1)(k+1)+1 \le s$；多余 $s - s_{\mathrm{base}}$ 个状态用 **1 节点叶可达死状态**（新增符号 $d_i$ 使 $\mathrm{leaf}(d_i) \mapsto D_i$，内部含任何 $D_i \mapsto \mathrm{dead}$）精确填至 $|Q| = s$，不改变目标对最小见证与全状态可达性（已在 [src/bounded_witness.py](../../src/bounded_witness.py) `cp_min_witness_dp_with_pad` 中对 $k = 1, 2, 3$ 共 **9 组**实例实际纳入全部填充状态与完整 $Q_{\mathrm{full}}^2$ 转移表独立验证）。则 $mn - 1 = \frac{s^2}{4(k+1)^2} - O_k(s)$，得：
  $$W(s, k) = \Theta_k(s^{2k}).$$
  （*警示*：下界前导系数相对上界含 $(2(k+1)^2)^{-k} = k^{-\Theta(k)}$ 因子，**绝不可**把固定 $k$ 渐近式直接外推至增长 $k$。）

### 3.2　对数预算 $k = \lfloor c \log_2 s \rfloor$（固定 $c > 0$）：非渐近紧界与精确次阶项

记 $L = \log_2 s$，取 $k = \lfloor c L \rfloor$（设 $s$ 足够大使得 $k \ge 1$ 且 $s \ge 5k + 6$）：
- **上界**：$U = s(s+1)/2 - 1 \le s^2$（对一切 $s \ge 1$ 成立；注：原初稿误写 $U \le s^2/2$，在 $s > 2$ 时差 $(s-2)/2$，现按复核意见修正），由 $P(U, k) \le (k+1) U^k / k!$ 与 $k! \ge (k/e)^k$ 得：
  $$\log_2 W(s, k) \le k \log_2 \frac{e U}{k} + \log_2(2(k+1)) \le 2c L^2 - c L \log_2 L + O_c(L).$$
- **下界**：取 $(m, n) = (r, r+1)$ 且 $r = \Theta(s / k)$，则 $D = mn - 1 = \Omega(s^2 / k^2)$。由 $\binom{D}{k} \ge (D / k)^k$ 得：
  $$\log_2 W(s, k) \ge k \log_2 \frac{D}{k} = k \bigl(2 L - 3 \log_2 k - O(1)\bigr) \ge 2c L^2 - 3c L \log_2 L - O_c(L)!$$
- **合起来**：
  $$2c \log_2^2 s - 3c \log_2 s \log_2 \log_2 s - O_c(\log_2 s) \le \log_2 W(s, \lfloor c \log_2 s \rfloor) \le 2c \log_2^2 s - c \log_2 s \log_2 \log_2 s + O_c(\log_2 s),$$
  即 $\log_2 W(s, \lfloor c \log_2 s \rfloor) = (2c + o(1)) \log_2^2 s$（且负偏差为 $-\Theta_c(\log_2 s \log_2 \log_2 s)$，故比值从**下方**严格趋近 $2c$）。

（注：当 $k \ge \frac{s(s+1)}{2} - 1$ 时，$P(U, k) = 2^U$ 退化为 [05j_pair_witness.md](05j_pair_witness.md) 的无界阶数上界 $W_{\mathrm{pair}}(s) \le 2^{s(s+1)/2} - 1$。）

## 4　共享骨架 DAG/TSLP 压缩与资源复杂度分离

显式树规模 $2^{(2c \pm o(1))\log_2^2 s}$ 的爆炸完全来自**不同路径重复使用相同的状态对与剩余 HS 阶数**。定义共享骨架 DAG 见证：每个节点存储 `(p, q, h)`（$p, q \in Q,\ 0 \le h \le k$）、双侧输入标号 $(x_1, x_2)$ 与至多两条指向更低拓扑编号子节点的指针 `(left, right)`。

- **规模上界**：按精确阶数 $h = 0, \dots, k$ 自底向上首次发现时记录唯一节点，总节点数严格满足：
  $$W_{\mathrm{DAG}}(s, k) \le s^2 (k + 1) = \mathrm{poly}(s, k)$$
  （对于 `CoprimePascal(m, n, k)` 甚至仅需 $\le mn(k+1)$ 个节点，因为仅 $(i, j, c, d)$ 同步出现；而在 `s = 64, k = 6` 时 $W_{\mathrm{DAG}} \le 140$，对比显式树 $2^{16.4} \approx 8.8 \times 10^4$；在 `s = 1024, k = 10` 时 $W_{\mathrm{DAG}} \le 23,782$，对比显式树 $2^{90}$！）。

必须严格区分下列五种资源口径：

| 资源口径 | 复杂度 / 规模 | 说明 |
|---|---|---|
| **显式见证树规模 $W(s, k)$** | 固定 $k$: $\Theta_k(s^{2k})$；$k=\lfloor c\log_2 s\rfloor$: $2^{(2c \pm o(1))\log_2^2 s}$ | 含 `CoprimePascal` 严格匹配 |
| **共享骨架 DAG 规模 $W_{\mathrm{DAG}}(s, k)$** | $\le s^2(k+1) = \mathrm{poly}(s, k)$ | 彻底消除显式树爆炸（亦兼容 TSLP） |
| **带状态标注 DAG 验证**（给逐节点 $(p, q, h)$ 与拓扑序） | 时间 $O(|G|)$、工作空间 **`L`** | 仅逐节点检查 `lid, rid < nid`、局部转移表与 `hs = hsStep(h_l, h_r) ≤ k`；**无须展开树** |
| **无标注 DAG 求值**（仅给骨架 DAG 与叶/内标号） | **`P`-complete** | 模拟布尔电路求值，无须展开树但不能期望对数空间 |
| **DAG 见证构造**（给 $(A, k, p, q)$ 产出 DAG 见证） | 固定 $k$: $\mathrm{NL}$ 判定 / 函数搜索；可变 $k$: **`P`-complete** | 存在性即 $R_k$ 判定 |

**为何 DAG 压缩救不了多项式时间 `O(log n)` 工作空间的 `NAuxPDA`？**
虽然 $W_{\mathrm{DAG}}(s, k) \le s^2(k+1)$ 是多项式规模且能避免多项式时间验证器展开树（这就是为何 $\mathrm{R9}_{\mathrm{tree}}(1, k) \in \mathrm{P}$！），但 `NAuxPDA` 的**随机读写工作带只有 $O(\log n)$ 位**，无法存放一个 $\Omega(s^2)$ 节点 DAG 的记忆化表；其下推栈虽无空间限制，却只能做后进先出访问，无法随机查询先前验证过的共享子 DAG 节点。因此，除非利用某种完全不同于共享树验证的新算法（且由 [05k_logcfl_boundary.md](05k_logcfl_boundary.md) 推论 2.3，该算法必将坍缩 $\mathrm{NC}^2 = \mathrm{LOGCFL}$），`NAuxPDA` 无法在多项式时间内于 `O(log n)` 工作空间下验证 `R_k`（$k = \Theta(\log n)$）。

## 5　Python 复算结果（`data/bounded_witness.json`）

### 5.1　`CoprimePascal(m, n, k)` 精确 DP 与 DAG 压缩核验

| $(m, n, k)$ | $s$ | $D = mn - 1$ | 精确 DP `min_size` | $2P(D, k)-1$ | `min_hs` | 显式树已核验 | DAG 节点数（$\le mn(k+1)$） |
|---|---:|---:|---:|---:|---:|---|---:|
| $(2, 3, 1)$ | 11 | 5 | 11 | 11 | 1 | `true` | 11（$\le 12$） |
| $(2, 3, 2)$ | 16 | 5 | 31 | 31 | 2 | `true` | 15（$\le 18$） |
| $(2, 3, 3)$ | 21 | 5 | 51 | 51 | 3 | `true` | 18（$\le 24$） |
| $(2, 5, 2)$ | 22 | 9 | 91 | 91 | 2 | `true` | 27（$\le 30$） |
| $(3, 4, 2)$ | 22 | 11 | 133 | 133 | 2 | `true` | 33（$\le 36$） |
| $(3, 4, 3)$ | 29 | 11 | 463 | 463 | 3 | `true` | 42（$\le 48$） |
| $(3, 5, 2)$ | 25 | 14 | 211 | 211 | 2 | `false`（仅 DP/DAG） | 42（$\le 45$） |
| $(4, 5, 2)$ | 28 | 19 | 381 | 381 | 2 | `false`（仅 DP/DAG） | 57（$\le 60$） |

### 5.2　$k = \lfloor \log_2 s \rfloor$（$c = 1$）精确整数增长率表

| $s_{\mathrm{target}}$ | $k$ | $(m, n)$ | $s_{\mathrm{eff}}$ | $\log_2 W_{\mathrm{lo}}$ | $\log_2 W_{\mathrm{hi}}$ | $\frac{\log_2 W_{\mathrm{lo}}}{\log_2^2 s}$ | $\frac{\log_2 W_{\mathrm{hi}}}{\log_2^2 s}$ | DAG 上界 $mn(k+1)$ / $s^2(k+1)$ |
|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 64 | 6 | $(4, 5)$ | 64 | 16.4185 | 57.6320 | 0.4561 | 1.6009 | 140 / 28,672 |
| 128 | 7 | $(7, 8)$ | 121 | 28.8128 | 79.7757 | 0.5880 | 1.6281 | 448 / 131,072 |
| 256 | 8 | $(13, 14)$ | 244 | 45.5407 | 105.7446 | 0.7116 | 1.6523 | 1,638 / 589,824 |
| 512 | 9 | $(25, 26)$ | 511 | 66.5495 | 135.5558 | 0.8216 | 1.6735 | 6,500 / 2,621,440 |
| 1024 | 10 | $(46, 47)$ | 1024 | 89.9604 | 169.2229 | 0.8996 | 1.6922 | 23,782 / 11,534,336 |
| $2^{20}$ | 20 | $(24965, 24966)$ | $1{,}048{,}552$ | 524.2285 | 719.9226 | 1.3106 | 1.7998 | $1.31\times 10^{10}$ / $2.31\times 10^{13}$ |
| $2^{40}$ | 40 | $(13408678387, 13408678388)$ | $2^{40}$ | 2533.2368 | 3001.8410 | 1.5833 | 1.8762 | $7.37\times 10^{21}$ / $4.96\times 10^{25}$ |
| $2^{100}$ | 100 | $(\approx 6.28\times 10^{27}, +1)$ | $2^{100}$ | 17944.5927 | 19376.2350 | **1.7945** | **1.9376** | $3.98\times 10^{57}$ / $1.62\times 10^{62}$ |

此外，在 20 台确定性随机 3 状态与 4 状态全定义自动机上生成的共享骨架 DAG 均通过逐节点局部转移与精确 HS 检验，实测节点数与 $s^2(k+1)$ 之比最大为 `0.9074 ≤ 1`。

## 6　Lean 4.19.0 形式化核验清单（`proofs/BoundedWitness.lean`）

在 Lean 4.19.0（无 mathlib，仅 `import Std`）下独立编译退出码 `0`，零错误、零警告、零 `sorryAx`：

| 定理 | 依赖公理 |
|---|---|
| `BoundedWitness.pascalTree_leaves` | `[propext]` |
| `BoundedWitness.pascalTree_hs` | `[propext, Quot.sound]` |
| `BoundedWitness.leaves_le_pascal` | `[propext, Quot.sound]` |
| `BoundedWitness.size_le_pascal` | `[propext, Quot.sound]` |
| `BoundedWitness.rpairLe_min_no_repeat_upair` | `[propext, Quot.sound]` |
| `BoundedWitness.rpairLe_min_height_bound` | `[propext, Classical.choice, Quot.sound]` |
| `BoundedWitness.rpairLe_min_witness_size_le_pascal` | `[propext, Classical.choice, Quot.sound]` |
| `BoundedWitness.coprime_mul_dvd` | `[propext, Quot.sound]` |
| `BoundedWitness.cpStateList_length` | `[propext, Quot.sound]` |
| `BoundedWitness.depthOrRight_leaves_ge_pascal` | `[propext, Quot.sound]` |
| `BoundedWitness.coprimePascal_depth_congruence` | `[propext, Classical.choice, Quot.sound]` |
| `BoundedWitness.coprimePascal_min_leaves_and_size` | `[propext, Classical.choice, Quot.sound]` |
| `BoundedWitness.coprimePascal_pascalTree_achieves` | `[propext, Quot.sound]` |

## 7　已知限制与开放问题

1. **常数优化缺口**：对固定 $k \ge 1$，上下界均达到 $s^{2k}$ 阶，但前导常数间尚有由双周期 AM–GM（$mn \approx s^2/(4(k+1)^2)$）及上界 $U \approx s^2/2$ 导致的常数因子差（见 [05j_pair_witness.md](05j_pair_witness.md) 的类似 2 倍缺口）。
2. **`CoprimePascal` 的全状态常数可达性与 `R9` 嵌入**：本报告刻画的是 `R_pair` 层级下最小见证规模 $W(s, k)$；若要将 `CoprimePascal(m, n, k)` 直接嵌入带 $\le 5$ 节点全状态见证的 `R9_tree(1, k)` 并精确卡在 $\kappa = k+1$，只需参照 [05j_pair_witness.md](05j_pair_witness.md) 加入 `L, W, Y` 规则与左/右捷径（使 $s$ 仅增加常数），留作后续机械化工作。
3. **带状态标注 DAG 的 `L` 验证 Lean 化**：目前 DAG 生成与局部验证仅完成纸面证明与 Python 复算，尚未接入 Lean。
