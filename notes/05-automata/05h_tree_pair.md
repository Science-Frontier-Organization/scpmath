# R9 第二阶段研究报告：同形兼容性 $R_{\mathrm{pair}}$、常数规模可达性下的 $\mathrm{P}$-完全性与复杂度分解

**2026-12-21 第二阶段归档版（未获外部同行审定）。** 前承 [05g_p_vs_nl.md](05g_p_vs_nl.md)（同轮已修正其中四项证明/表述缺陷），两阶段统一查新与原创性评估见 [09f_r9_complexity.md](../09-prior-work/09f_r9_complexity.md)。

**证据边界声明**：下文严格区分两类结果：
- **Lean 4.19.0 机械核验**（仅依赖 `Std`，无 `sorry`/`admit`/自设公理）：[TreePair.lean](../../proofs/TreePair.lean)、[TreeGen.lean](../../proofs/TreeGen.lean)、[TreeIndex.lean](../../proofs/TreeIndex.lean) 中逐项列出的定义与定理（完整清单及 `#print axioms` 输出见第 4 节）。
- **人工纸笔证明**（未由 Lean 机械化）：$\le_{\mathrm{fo}}$ 与 $\le_m^L$ 归约、$\mathrm{NL}$/$\mathrm{P}$ 复杂度类归属与完全性结论、公币随机误差 $\varepsilon\in(0,1/2)$ 下的二元熵信息下界、固定 $d=1$ 二分性中的 Ramsey 与顶树组装。

---

## 0. 核心结论摘要

1. **常数规模可达性不消除 $\mathrm{R9}_{\mathrm{tree}}(1)$ 的 $\mathrm{P}$-完全性（引理 A–E）**：即使强制显式全定义确定性自底向上二叉树自动机的**每一个状态**均可由**至多 $5$ 个节点**的无标记树生成（并显式提供全部生成见证），$\mathrm{R9}_{\mathrm{tree}}(1)$ 仍在 $\le_{\mathrm{fo}}$ 与 $\le_m^L$ 下保持 **$\mathrm{P}$-complete**。单状态的生成复杂度被完全压至常数后，$\mathrm{P}$-困难性被完整转移并保留在**同形状态对兼容性关系** $R_{\mathrm{pair}}(A)$ 中。
2. **$R_{\mathrm{pair}}$ 成员判定本身在相同限制下 $\mathrm{P}$-complete**：对上述同一显式构造 $A(S,\star,B,t)$（全状态 $\le 5$ 节点可达），判定 $(t,V)\in R_{\mathrm{pair}}(A)$ 严格等价于 $t\in\langle B\rangle$，从而 $R_{\mathrm{pair}}$ 成员判定在 $\le_{\mathrm{fo}}$ 与 $\le_m^L$ 下亦为 **$\mathrm{P}$-complete**。
3. **反方向精确复杂度分解（定理 F）**：必须严格区分以下三个问题：
   - **（i）承诺正确 $R_{\mathrm{pair}}$ 表的 $\mathrm{R9}_{\mathrm{tree}}(1)$**：**$\mathrm{NL}$-complete**（上界经 $Q_{\mathrm{reach}}=\mathrm{diag}(R)$、2 轨 $Q_{\mathrm{sep}}$、4 轨单路径 $R_{\mathrm{mark}}$ 及内联 8 轨脊柱搜索完成；下界经一个与输入图无关的 $R_{\mathrm{pair}}=\{(L,L)\}\cup(Q\setminus\{L\})^2$ 构造给出，全状态 $\le 3$ 节点可达）。
   - **（ii）验证候选表 $R$ 是否等于 $R_{\mathrm{pair}}(A)$**：核验单步闭包/不动点条件 $\Phi_A(R)=R$ 属于 $\mathrm{FO}\subseteq\mathrm{L}$；但核验**最小**不动点 $R=R_{\mathrm{pair}}(A)$（即便承诺 $\Phi_A(R)=R$ 且全状态 $\le 5$ 节点可达）经扩充自动机 $A'$ 证明为 **$\mathrm{P}$-complete**（在 $\mathrm{coP}=\mathrm{P}$ 意义下）。
   - **（iii）从原始自动机 $A$ 计算 $R_{\mathrm{pair}}(A)$**：函数版本属 $\mathrm{FP}$（可在 $O(|Q|^4|\Sigma_X|^2)$ 时间内完成），成员判定版本为 $\mathrm{P}$-complete。
4. **对 $\mathrm{P}$ vs $\mathrm{NL}$ 的诚实评估**：上述分解将 $\mathrm{R9}_{\mathrm{tree}}(1)$ 精确拆解为 $\mathrm{LFP}(R_{\mathrm{pair}})\circ\mathrm{NL\text{-}spine}$——“非结合二元同形兼容性不动点”与“一维脊柱 $\mathrm{NL}$ 搜索”两层。这清晰排除了“单状态可达性是 $\mathrm{R9}_{\mathrm{tree}}(1)$ 唯一 $\mathrm{P}$-困难来源”的猜想，但**不**蕴含一般 $\mathrm{P}$ vs $\mathrm{NL}$ 的任何分离或坍缩，亦不得将承诺 $R_{\mathrm{pair}}$ 下的 $\mathrm{NL}$ 上界外推至无承诺问题。

---

## 1. 同形兼容性定义与候选构造（引理 A–E）

### 1.1 定义

对显式全定义确定性自底向上二叉树自动机 $A=(Q,\Sigma_X,\{\cdot,?\},\delta_{\mathrm{leaf}},\delta_{\mathrm{int}},\mathrm{out})$（查询预算 $d=1$），记无标记求值为 $\mathrm{eval}_0(T)\in Q$、在位置 $p\in V(T)$ 置唯一标记 `?` 的求值为 $\mathrm{eval}_1(T,p)\in Q$，定义**同形兼容性关系**：
$$R_{\mathrm{pair}}(A) = \big\{(p,q)\in Q^2 \;\big|\; \exists\text{ 具有相同骨架 }\sigma\text{ 的历史标记树 }(T_1,T_2)\text{ 使 }\mathrm{eval}_0(T_1)=p,\;\mathrm{eval}_0(T_2)=q\big\}.$$
显见 $Q_{\mathrm{reach}}(A) = \{q\in Q : (q,q)\in R_{\mathrm{pair}}(A)\}$，且 $R_{\mathrm{pair}}(A)$ 恰好是单调算子 $\Phi_A:2^{Q^2}\to 2^{Q^2}$ 的最小不动点，其中
$$\Phi_A(R) = \{(\delta_{\mathrm{leaf}}(x_1,\cdot),\delta_{\mathrm{leaf}}(x_2,\cdot)) : x_1,x_2\in\Sigma_X\} \cup \{(\delta_{\mathrm{int}}(l_1,r_1,x_1,\cdot),\delta_{\mathrm{int}}(l_2,r_2,x_2,\cdot)) : (l_1,l_2),(r_1,r_2)\in R,\; x_1,x_2\in\Sigma_X\}.$$
（该语义定义与归纳最小不动点的等价性已在 [TreePair.lean](../../proofs/TreePair.lean) `rpair_iff_lfp` 与 `qreach_iff_rpair_diag` 中机械核验。）

### 1.2 候选构造 $A(S,\star,B,t)$

给定有限原群生成问题 $\mathrm{GEN}$ 实例 $(S,\star,B,t)$（其中 $S$ 有限非空、$\star:S\times S\to S$、$B\subseteq S$、$t\in S$），构造全定义确定性二叉树自动机 $A=A(S,\star,B,t)$：
- **状态集**：$Q = S \sqcup \{L,V,W,A,D\}$（新增 5 态与 $S$ 互不相交）。
- **历史字母表**：$\Sigma_X = S \sqcup \{V,W,A,D\}$。
- **查询字母表与输出**：$\Sigma_Y = \{\cdot,?\}$，$d=1$；仅 $\mathrm{out}(A)=1$，其余状态均输出 $0$。
- **无标记转移（$\cdot$）**：
  1. 所有叶节点：$\delta_{\mathrm{leaf}}(x,\cdot) = L$。
  2. $(L,L,x,\cdot) \mapsto x$（若 $x\in B$）；否则 $\mapsto V$。
  3. $(L,V,x,\cdot) \mapsto x$（若 $x\in S\cup\{W,A,D\}$）；若 $x=V$ 则 $\mapsto D$。
  4. $(V,V,x,\cdot) \mapsto V$。
  5. $(u,v,x,\cdot) \mapsto u\star v$（$u,v\in S$）。
  6. 对 $z\in\{W,A\}$ 与 $r\in\{t,V\}$：$(z,r,x,\cdot) \mapsto z$。
  7. 其余情形全部 $\mapsto D$。
- **有标记转移（`?`）**：仅 $(W,V,x,?) \mapsto A$（对任意 $x\in\Sigma_X$）；其余所有情形（含全部叶节点）均 $\mapsto D$。

*(注：为避免记号冲突，形式化中状态与符号用 `GState.elem s`、`GState.A` 与 `GSym.elem s` 等区分。)*

### 1.3 引理 A（全状态至多 5 节点无标记可达）

**引理 A**：对任意 $(S,\star,B,t)$（含边界情形 $B=\emptyset$ 与 $B=S$），$Q$ 中每个状态 $q$ 均可由节点数 $\le 5$ 的无标记树生成，且显式生成见证为：
- $q=L$：单叶树 $\mathrm{leaf}(V)$（**1 节点**）；
- $q=V$：$\mathrm{node}(V,\mathrm{leaf}(V),\mathrm{leaf}(V))$（**3 节点**；因 $V\notin B$，对 $B=S$ 亦成立）；
- $q\in S\cup\{W,A,D\}$：$\mathrm{node}(q,\mathrm{leaf}(V),T_V)$（**5 节点**，其中 $T_V$ 为上述 3 节点树，由规则 3 直接得 $q$）。

*紧性与字母表说明*：由于只有满二叉树（节点数为奇数 $1,3,5,\dots$），且规则 1 仅输出 $L$、规则 2 仅输出 $B\cup\{V\}$，故对 $q\notin B\cup\{L,V\}$ 节点数下界恰好为 $5$，界 $5$ 紧。此处字母表 $\Sigma_X$ 随输入规模增长（$|\Sigma_X|=|S|+4$）；若同时强制固定常数大小字母表（如 $\{0,1\}$），则至少需 $\Omega(\log |Q|)$ 个节点才能以无标记树编码 $|Q|$ 个不同状态（计数下界：大小 $\le c$ 的二叉树仅 $|\Sigma_X|^c\cdot C_{(c-1)/2}$ 种），故 $5$ 节点界仅在大字母表显式自动机模型下成立。

*(Lean 核验：[TreeGen.lean](../../proofs/TreeGen.lean) `all_states_reachable_le_5`、`witnessTree_size_le_5`、`witnessTree_evalU`。)*

### 1.4 引理 B（同形兼容性充要条件）

定义**樱桃构造骨架**谓词 $\mathrm{IsVShape}(\sigma)$ 为满足以下两条的最小满二叉树骨架族：
1. 三节点樱桃 $\mathrm{node}(\mathrm{leaf},\mathrm{leaf})$ 满足 $\mathrm{IsVShape}$；
2. 若 $\sigma_1,\sigma_2$ 满足 $\mathrm{IsVShape}$，则 $\mathrm{node}(\sigma_1,\sigma_2)$ 亦满足 $\mathrm{IsVShape}$。

**引理 B**：对任意 $u\in S$，
$$(u,V)\in R_{\mathrm{pair}}(A) \iff u\in\langle B\rangle.$$
特别地，$(t,V)\in R_{\mathrm{pair}}(A) \iff t\in\langle B\rangle$。

**证明**：
- *刻画可生成 $V$ 的骨架*：因无标记内点转移从不输出 $L$，故 $\mathrm{eval}_0(T)=L \iff T$ 为叶。逐条检查规则 2–7，仅规则 2 $(L,L)$ 与规则 4 $(V,V)$ 可输出 $V$（规则 3 排除 $x=V$）。由结构归纳得：$\mathrm{eval}_0(T_2)=V \implies \mathrm{IsVShape}(\mathrm{shape}(T_2))$。反之，对任意 $\mathrm{IsVShape}(\sigma)$，将 $\sigma$ 全部标以 $V$ 得树 $\mathrm{allV}(\sigma)$ 满足 $\mathrm{eval}_0(\mathrm{allV}(\sigma))=V$。
- *($\Rightarrow$)*：设 $(T_1,T_2)$ 同形且 $\mathrm{eval}_0(T_1)=u\in S,\;\mathrm{eval}_0(T_2)=V$。则 $\mathrm{IsVShape}(\mathrm{shape}(T_1))$ 成立。对满足 $\mathrm{IsVShape}$ 的任何树 $T$ 做结构归纳，证明 $\mathrm{eval}_0(T)\in \{V,D\}\cup\langle B\rangle$：基例为樱桃 $(L,L)$，输出落于 $B\cup\{V\}\subseteq\langle B\rangle\cup\{V,D\}$；归纳步为两个樱桃构造子树（值在 $\langle B\rangle\cup\{V,D\}$）合并，仅规则 4（输出 $V$）、规则 5（$u_1,u_2\in\langle B\rangle\implies u_1\star u_2\in\langle B\rangle$）与规则 7（输出 $D$）可触发，规则 3 $(L,V)$ 与规则 6 $(W/A,r)$ 均永不触发。因 $u\in S$，必有 $u\in\langle B\rangle$。
- *($\Leftarrow$)*：若 $u\in\langle B\rangle$，按生成推导归纳构造樱桃构造树 $T_u$ 使 $\mathrm{eval}_0(T_u)=u$：基例 $b\in B$ 取 $\mathrm{node}(b,\mathrm{leaf}(V),\mathrm{leaf}(V))$；乘积 $u_1\star u_2$ 取 $\mathrm{node}(V,T_{u_1},T_{u_2})$。取 $T_2=\mathrm{allV}(\mathrm{shape}(T_u))$ 即同形且 $\mathrm{eval}_0(T_2)=V$。$\square$

*(Lean 核验：[TreeGen.lean](../../proofs/TreeGen.lean) `rpair_elem_V_iff`、`rpair_target_V_iff`。)*

### 1.5 引理 C（正例线性信息需求）

**引理 C**：若 $t\in\langle B\rangle$，则存在常数 $c\ge 3$（仅依赖 $A$）及一族同形编码树 $\{T(b)\}_{b\in\{0,1\}^m}$，满足：
1. 对任意 $b,b'\in\{0,1\}^m$，$T(b)$ 与 $T(b')$ 具有完全相同的骨架，节点总数均为 $N = 5 + m(c+1)$；
2. 对任意 $j\in\{0,\dots,m-1\}$，取左脊柱位置 $p_j = \mathrm{left}^j(\mathrm{here})$（均为合法内点），则 $\mathrm{out}(\mathrm{eval}_1(T(b),p_j)) = b_j$（用 $0=\mathrm{false},1=\mathrm{true}$ 表示）。
3. 从而精确零误差摘要空间满足 $B_\le(N) = \Theta(N)$，且对任意固定公币逐问误差 $\varepsilon\in(0,1/2)$，仍有 $B_\varepsilon^\le(N) \ge m(1-h_2(\varepsilon)) = \Omega(N)$。

**证明**：由引理 B 之 ($\Leftarrow$) 取樱桃构造树 $T_t$（大小 $c\ge 3$，无标记求值为 $t$）与同形树 $T_V=\mathrm{allV}(\mathrm{shape}(T_t))$（无标记求值为 $V$），并取引理 A 中生成 $W$ 的 5 节点树 $T_W$。递归定义：
$$T([]) = T_W, \qquad T(b_0 :: bs) = \mathrm{node}\big(V,\; T(bs),\; (\text{if } b_0=1 \text{ then } T_V \text{ else } T_t)\big).$$
- 骨架与规模：每增一位加 1 个脊柱内点与 1 棵大小 $c$ 的旁枝（$T_t$ 与 $T_V$ 同形），故同长串骨架全同且 $|T(b)| = 5 + |b|(c+1)$。
- 无标记自环：归纳得 $\mathrm{eval}_0(T(b))=W$（规则 6：$(W,t)\mapsto W$ 且 $(W,V)\mapsto W$）。
- 单标记精确读出：在 $p_0=\mathrm{here}$ 处标记，`?` 见 $(W,V)\mapsto A$（当 $b_0=1$）或 $(W,t)\mapsto D$（当 $b_0=0$）；在 $p_{k+1}=\mathrm{left}(p_k)$ 处标记，归纳得左侧有标记求值为 $A$（若 $b_{k+1}=1$）或 $D$（若 $b_{k+1}=0$），上方经规则 6 $(A,t/V)\mapsto A$、规则 7 $(D,t/V)\mapsto D$ 原样传至根。因仅 $\mathrm{out}(A)=1$，根输出恰为 $b_j$。
- 信息下界：精确零误差下不同 $b\in\{0,1\}^m$ 对应互异答案表（$2^m$ 张），故 $B_\le(N)\ge m=\Omega(N)$；公币逐问误差 $\varepsilon\in(0,1/2)$ 下，由标准单向 INDEX（以均匀随机 $B\in\{0,1\}^m$ 与单次独立查询 $p_j$ 结合 Fano 不等式 / 互信息链式法则）得解码器摘要位数 $B_\varepsilon^\le(N)\ge m(1-h_2(\varepsilon))=\Omega(N)$。上界由存储整棵历史树给出 $O(N)$（因 $|\Sigma_X|$ 对固定自动机 $A$ 为常数）。$\square$

*(Lean 核验：抽象脊柱读出 `tree_R9_readout` 及具体构造性质 1、2 与答案表单射性均在 [TreeIndex.lean](../../proofs/TreeIndex.lean) `positive_index_family` 中机械核验；公币熵界 $m(1-h_2(\varepsilon))$ 为纸笔证明。)*

### 1.6 引理 D（否例常数信息需求与对抗性审查）

**引理 D**：若 $t\notin\langle B\rangle$，则对**任意**固定骨架 $\sigma$，所有形如 $(T,\sigma)$ 的树在 $A$ 上产生的不同单标记答案表（含无标记查询 $\bot$ 与全部合法位置 $p\in V(\sigma)$）总数**至多为 $3$**，从而精确零误差最坏摘要空间满足 $B_\le(N)\le \lceil\log_2 3\rceil = 2 = O(1)$。

**完整证明（含全部潜在泄漏点封堵）**：
定义仅依赖骨架 $\sigma$ 的布尔谓词 $\mathrm{isWMarkPos}(\sigma,p)$：
- 若 $\sigma$ 为叶，或 $\sigma$ 左子为叶，恒为 $\mathrm{false}$；
- 若 $\sigma=\mathrm{node}(\sigma_l,\sigma_r)$ 且 $\sigma_l$ 非叶：
  - $p=\mathrm{here}$ 时取 $\mathrm{IsVShape}(\sigma_r)$；
  - $p=\mathrm{left}(p')$ 时递归取 $\mathrm{isWMarkPos}(\sigma_l,p')$；
  - $p=\mathrm{right}(p')$ 时取 $\mathrm{false}$。

依次证明四条关键不变量（逐一封堵 $A,W,D$ 捷径泄漏）：
1. **$\mathrm{eval}_1(T,p)\in\{A,D\}$**（有标记求值不可能产生 $L,V,W$ 或 $S$）：基例叶节点 `?` 出 $D$；内点 `?` 仅出 $A$ 或 $D$；标记在子树内时，经规则 6 $(A,r)\mapsto A/D$、规则 7 $(D,r)\mapsto D$ 及右侧 $(q_l,A/D)\mapsto D$（任何右侧标记必死于 $D$！）闭合在 $\{A,D\}$ 内。
2. **右侧标记全死**：由 (1) 知若标记落在任何节点的右子树中，该节点及所有祖先均为 $D$。特别封堵“在某个右旁枝 $R_i$ 内放 `?` 绕过 $(L,V)$ 或区分不同 $T_t$ 实现”的攻击！
3. **$\mathrm{eval}_1(T,p)=A \implies \mathrm{eval}_0(T)=W$**（反证推论：$\mathrm{eval}_0(T)\neq W \implies \forall p,\mathrm{eval}_1(T,p)=D$）：归纳：在 $p=\mathrm{here}$ 处仅 $(W,V)\to A$，此时无标记必 $(W,V)\to W$；在 $p=\mathrm{left}(p')$ 处若结果 $A$，则左侧有标记必 $A$（由 IH 得左侧无标记必 $W$）且右侧必为 $t$ 或 $V$（规则 6），故无标记 $(W,r)\mapsto W$。由此直接封堵“用无标记态 $A$ 同时夹带 `?` 标记信息”的攻击：**若 $\mathrm{eval}_0(T)=A$，则 $\forall p,\mathrm{eval}_1(T,p)=D$**；若 $\mathrm{eval}_0(T)\in S\cup\{L,V,D\}$，则无标记与全部单标记输出恒为 $0$！
4. **当 $t\notin\langle B\rangle$ 且 $\mathrm{eval}_0(T)=W$ 时，$\mathrm{eval}_1(T,p)=A \iff \mathrm{isWMarkPos}(\mathrm{shape}(T),p)$**：
   - *排除非樱桃右旁枝触发标记*：无标记产生 $W$ 仅三类情形：
     - $(L,V,W)$：左侧为叶，右侧樱桃构造，在 `here` 处 `?` 给 $D$，左侧叶 `?` 给 $D$，右侧 `?` 给 $D$；两边皆假。
     - $(W,t)$：左侧非叶（$\mathrm{eval}_0(l)=W\neq L$）。**关键步**：因 $t\notin\langle B\rangle$，由引理 B 知 $r$ 绝不可能满足 $\mathrm{IsVShape}(\mathrm{shape}(r))$（否则 $r$ 为樱桃构造树却求值出 $t\notin\langle B\rangle$，矛盾！），故 $\mathrm{isVShapeBool}(r)=\mathrm{false}$。同时 `stepM(W, t) = D`，在 `here` 处两边皆假；在 `left p'` 处由 IH 与规则 6 精确匹配；在 `right p'` 处两边皆假。
     - $(W,V)$：左侧非叶，右侧满足 $\mathrm{IsVShape}(\mathrm{shape}(r))$（故 $\mathrm{isVShapeBool}(r)=\mathrm{true}$）。在 `here` 处 `stepM(W, V) = A`，两边皆真；在 `left p'` 处由 IH 与规则 6 精确匹配；在 `right p'` 处两边皆假。

综上，对任意树 $T$（骨架为 $\sigma$），其单标记答案表 $\mathrm{Ans}(T):\mathrm{Option}\;\mathrm{Path}\to\mathrm{Bool}$ 必落于仅由 $\sigma$ 决定的至多 3 元集合
$$\big\{\;\mathrm{allFalse},\quad \mathrm{onlyUnmarked},\quad \mathrm{wTable}(\sigma)\;\big\},$$
其中 $\mathrm{allFalse}\equiv 0$、$\mathrm{onlyUnmarked}(\bot)=1$ 且其余为 $0$、$\mathrm{wTable}(\sigma)(\bot)=0$ 且 $\mathrm{wTable}(\sigma)(p)=\mathrm{isWMarkPos}(\sigma,p)$。故不同答案表总数 $\le 3$。$\square$

*(注：研究过程中的小规模 Python 穷举验证为临时内存脚本、未收入 `src/`，覆盖 6 组小实例全部至多 13 节点骨架与若干 21 节点混合旁枝对抗树，否例最大答案表数均严格 $\le 3$；上述结论的证明依据严格限于上文纸笔证明及 Lean 4.19.0 形式化：[TreeGen.lean](../../proofs/TreeGen.lean) `ansTable_trichotomy` 与 `no_instance_distinct_tables_le_3`。)*

### 1.7 引理 E（双问题在常数规模可达性下的 $\mathrm{P}$-完全性）

**引理 E**：给定显式全定义确定性自底向上二叉树自动机 $A$ **以及**每个状态 $q\in Q$ 的显式 $\le 5$ 节点无标记生成树见证：
1. 判定 $A\in\mathrm{R9}_{\mathrm{tree}}(1)$ 在 $\le_{\mathrm{fo}}$ 与 $\le_m^L$ 下均为 **$\mathrm{P}$-complete**；
2. 判定 $(p,q)\in R_{\mathrm{pair}}(A)$ 在 $\le_{\mathrm{fo}}$ 与 $\le_m^L$ 下均为 **$\mathrm{P}$-complete**。

**证明**：
- *上界（$\in\mathrm{P}$）*：$\mathrm{R9}_{\mathrm{tree}}(1)\in\mathrm{P}$ 由 [05g_p_vs_nl.md](05g_p_vs_nl.md) 定理 2(3) 给出；$R_{\mathrm{pair}}$ 成员判定由最小不动点 $\Phi_A$ 迭代至多 $|Q|^2$ 轮在多项式时间 $O(|Q|^4|\Sigma_X|^2)$ 内完成。
- *困难性（$\mathrm{GEN}\le_{\mathrm{fo}}\cdots$）*：从 Jones–Laaser (1977) 的有限原群生成问题 $\mathrm{GEN}$ 出发，输出构造 $A(S,\star,B,t)$、目标对 $(t,V)$ 及引理 A 的显式 $\le 5$ 节点见证表。因状态数 $|S|+5$、字母表大小 $|S|+4$，转移表与见证表均无量词一阶可定义（从而属确定性对数空间）。由引理 C、D 得 $A\in\mathrm{R9}_{\mathrm{tree}}(1)\iff t\in\langle B\rangle$；由引理 B 得 $(t,V)\in R_{\mathrm{pair}}(A)\iff t\in\langle B\rangle$。$\square$

---

## 2. 反方向研究：精确复杂度分解定理

**定理 F（$\mathrm{R9}_{\mathrm{tree}}(1)$ 围绕 $R_{\mathrm{pair}}$ 的复杂度分解）**：按输入对 $R_{\mathrm{pair}}$ 的三种访问方式，复杂度精确分化如下：

1. **承诺正确 $R_{\mathrm{pair}}$ 表下的 $\mathrm{R9}_{\mathrm{tree}}(1)$（记为 $\mathrm{PromiseRPair\text{-}R9_{tree}}(1)$）是 $\mathrm{NL}$-complete**（在 $\le_m^L$ 与 $\le_{\mathrm{fo}}$ 下）：
   输入为显式自动机 $A$ 及承诺精确等于 $R_{\mathrm{pair}}(A)$ 的完整关系表 $R\subseteq Q^2$。
   - **成员性（$\in\mathrm{NL}$）**：
     1. $Q_{\mathrm{reach}}(A) = \{q : (q,q)\in R\}$，直接查表属 $\mathrm{L}$。
     2. $Q_{\mathrm{sep}}(A)$：当且仅当在 $Q^2$ 上存在从 $(t_0,t_1)$ 到异答对 $(u_0,u_1)$ 的路径，每步取旁枝状态 $r\in Q_{\mathrm{reach}}$（即 $(r,r)\in R$）及符号 $x\in\Sigma_X$，沿左洞 $(\delta_{\mathrm{int}}(a,r,x,\cdot),\delta_{\mathrm{int}}(b,r,x,\cdot))$ 或右洞 $(\delta_{\mathrm{int}}(r,a,x,\cdot),\delta_{\mathrm{int}}(r,b,x,\cdot))$ 转移（已在 [TreePair.lean](../../proofs/TreePair.lean) `qsep_iff_path2` 中机械核验）。故 $Q_{\mathrm{sep}}$ 可由 **2 轨 $\mathrm{NL}$** 判定。
     3. $R_{\mathrm{mark}}(A)$：在含唯一标记 `?` 的同形树对 $(T_0,T_1)$ 中，所有**不在**根到标记点路径上的旁枝子树均不含标记，故其求值对直接落在 $R=R_{\mathrm{pair}}(A)$ 中！因此 $(r_0,r_1,m_0,m_1)\in R_{\mathrm{mark}}(A)$ 当且仅当在 $Q^4$ 上存在自叶标记（或内点标记配两对 $R$）出发、每步选 $(w_0,w_1)\in R$ 与 $(x_0,x_1)\in\Sigma_X^2$ 沿左/右路径推进至 $(r_0,r_1,m_0,m_1)$ 的路径（已在 [TreePair.lean](../../proofs/TreePair.lean) `rmark_iff_path4` 中机械核验）。故 $R_{\mathrm{mark}}$ 可由 **4 轨 $\mathrm{NL}$** 判定。
     4. 8 轨脊柱模板搜索：按 [05g_p_vs_nl.md](05g_p_vs_nl.md) 定理 2(3) 在 $Q^8\times\{0,1\}$ 上非确定性游走。每次无标记步直接查表 $R$，每次旁枝单标记步内联模拟 4 轨 $\mathrm{NL}$ 过程核验 $(r_0,r_1,r'_0,r'_1)\in R_{\mathrm{mark}}$，起始与终点分别内联检查 $s\in Q_{\mathrm{reach}}$ 与 2 轨 $Q_{\mathrm{sep}}(t_0,t_1)$。总工作空间为 $O(\log |Q|)$，故落于 $\mathrm{NL}$。（注：若固定常数 $d\ge 2$，任意含 $c\le d$ 处标记的树在各标记点的 LCA 闭包上至多有 $c-1$ 个分叉，故在承诺正确 $R_{\mathrm{pair}}$ 下固定 $d$ 的 $R_{\mathrm{mark}}^{(c)}$ 亦可由自顶向下递归分解 $c=c_1+c_2$、栈深至多 $d$ 并在总工作空间 $O(d\log |Q|)$ 内判定；但无承诺下固定 $d\ge 2$ 的完整二分性与 $\mathrm{P}$ 上界仍为开放猜想，见 [05g_p_vs_nl.md](05g_p_vs_nl.md) 第 1.2 节。）
   - **困难性（$\mathrm{NL}$-hard，来自 $\mathrm{STCON}$）**：给定有向图 $G=(V,E)$ 与源汇 $(u_0,u_1)$，构造全定义确定性树自动机 $A_G$（全状态 $\le 3$ 节点可达）：
     - $Q = V \sqcup \{L,W,D\}$，$\Sigma_X = \{\mathrm{init}_q : q\in Q\setminus\{L\}\}\sqcup\{\mathrm{step}_v : v\in V\}\sqcup\{b_0,b_1\}$，仅 $\mathrm{out}(u_1)=1$。
     - 叶节点全输出 $L$；无标记转移：$(L,L,\mathrm{init}_q)\mapsto q$，$(W,L,b_j)\mapsto W$，$(u_0,L,b_j)\mapsto u_0$（$j\in\{0,1\}$），$(v,L,\mathrm{step}_w)\mapsto w$（若 $(v,w)\in E$），其余 $\mapsto D$；有标记转移：仅 $(W,L,b_1,?)\mapsto u_0$，其余 $\mapsto D$。
     - **与输入图无关的平凡 $R_{\mathrm{pair}}$**：因任意 $p,q\in Q\setminus\{L\}$ 均可在 3 节点樱桃 $(L,L)$ 上分别标以 $\mathrm{init}_p,\mathrm{init}_q$ 生成，且内点从不输出 $L$，故对**任意**图 $G$，
       $$R_{\mathrm{pair}}(A_G) = \{(L,L)\} \cup (Q\setminus\{L\})^2.$$
       该表可在 $\mathrm{FO}$ 内直接输出且与 $G$ 的边集完全无关！
     - 正确性：若 $u_0\to^* u_1$（取路径 $u_0=v_0\to v_1\to\cdots\to v_r=u_1$，$r\ge 0$），则以 3 节点底树 $(L,L,\mathrm{init}_W)$ 起，沿左脊柱依次拼接 $m$ 个右子恒为 $L$、符号为 $b_i\in\{b_0,b_1\}$ 的编码节点，再在顶端拼接 $r$ 个右子恒为 $L$、符号为 $\mathrm{step}_{v_1},\dots,\mathrm{step}_{v_r}$ 的节点（全部 $2^m$ 棵树同形，节点总数 $3+2m+2r$）。在第 $i$ 个编码节点放 `?` 时，该节点输出 $u_0$（若 $b_i=b_1$）或 $D$（若 $b_i=b_0$），上方余下的编码节点分别保持 $u_0\mapsto u_0$、$D\mapsto D$，顶端路径节点将 $u_0$ 推至 $v_r=u_1$（输出 $1$）而 $D$ 恒留于 $D$（输出 $0$），精确实现单标记线性 INDEX（即使 $r=0$ 即 $u_0=u_1$ 亦然）。若 $u_0\not\to^* u_1$，因唯一有标记非死转移输出 $u_0$，且自 $u_0$ 经无标记转移仅能抵达 $u_0$ 的可达集（不含 $u_1$），故任意单标记查询输出恒为 $0$，全树至多产生 $2$ 张答案表（全 $0$ 或仅无标记为 $1$）。$\square$

2. **验证候选关系表 $R$ 的正确性**：
   - **验证闭包/不动点（$\Phi_A(R)\subseteq R$ 或 $\Phi_A(R)=R$）**：只需枚举 $(l_1,l_2),(r_1,r_2)\in R$ 与 $x_1,x_2\in\Sigma_X$，一阶量词有界，属 **$\mathrm{FO}\subseteq\mathrm{L}$**。
   - **验证最小不动点（$R=R_{\mathrm{pair}}(A)$），即使承诺 $\Phi_A(R)=R$ 且全状态 $\le 5$ 节点可达**：**$\mathrm{P}$-complete**（精确等价于 $\mathrm{coP}=\mathrm{P}$）。
     *证明（扩充自动机 $A'$）*：在第 1.2 节的 $A(S,\star,B,t)$ 上做两处微小修改得 $A'$：
     - 将规则 4 改为 $(V,V,D,\cdot)\mapsto D$，其余 $x\neq D$ 仍 $(V,V,x,\cdot)\mapsto V$；
     - 新增规则 4'：$(t,V,x,\cdot)\mapsto x$（若 $x\in S\cup\{W,A,D\}$），若 $x=V$ 则 $\mapsto D$。
     令 $R_{\mathrm{FULL}} = \{(L,L)\}\cup(Q\setminus\{L\})^2$。逐案核对（已在 [TreeGen.lean](../../proofs/TreeGen.lean) `verify_all_states_le_5`、`verify_RFull_fixed_point`、`verify_rpair_eq_RFull_iff` 中机械核验）：
     - 全状态仍由同一批 $\le 5$ 节点见证生成；
     - 对**任意** $(S,\star,B,t)$，无条件有 $\Phi_{A'}(R_{\mathrm{FULL}})=R_{\mathrm{FULL}}$（$R_{\mathrm{FULL}}$ 始终满足不动点承诺！）；
     - $R_{\mathrm{pair}}(A') = R_{\mathrm{FULL}} \iff t\in\langle B\rangle$（若 $t\notin\langle B\rangle$，樱桃构造树上规则 4' 永不触发，故 $(t,V)\notin R_{\mathrm{pair}}(A')$；若 $t\in\langle B\rangle$，则 $(t,V),(V,t),(L,L),(V,V)\in R_{\mathrm{pair}}(A')$ 一步生成全部 $R_{\mathrm{FULL}}$）。
     因此给定 $(A', R_{\mathrm{FULL}})$ 判定 $R_{\mathrm{FULL}} = R_{\mathrm{pair}}(A')$ 恰好等价于 $\mathrm{GEN}$！$\square$

3. **从原始自动机 $A$ 计算 $R_{\mathrm{pair}}(A)$**：由引理 E(2)，成员判定在 $\le_{\mathrm{fo}}$ 与 $\le_m^L$ 下为 $\mathrm{P}$-complete（即使附加全状态 $\le 5$ 节点见证）；完整关系表亦可在多项式时间 $O(|Q|^4|\Sigma_X|^2)$ 内计算。

### 2.1 对 $\mathrm{P}$ vs $\mathrm{NL}$ 意义的边界评注

定理 F 给出了一个清晰的复杂度分解现象：在 $\mathrm{R9}_{\mathrm{tree}}(1)$ 中，一旦提供完整的同形兼容性表 $R_{\mathrm{pair}}(A)$，剩余的单标记信息需求判定（包括 $Q_{\mathrm{reach}}$、$Q_{\mathrm{sep}}$、$R_{\mathrm{mark}}$ 及 8 轨脊柱搜索）全部坍缩为 $\mathrm{NL}$-complete；全部超出 $\mathrm{NL}$ 的难度（假设 $\mathrm{P}\neq\mathrm{NL}$）均集中在计算或校验最小不动点 $R_{\mathrm{pair}}(A)$ 的**无额外信息捷径**环节。然而，这本身仍是 $\mathrm{P}$ 与 $\mathrm{NL}$ 在“二元原群最小不动点 vs 一元传递闭包”上的代数刻画，**不能**将承诺 $R_{\mathrm{pair}}$ 下的 $\mathrm{NL}$ 上界外推至一般 $\mathrm{R9}_{\mathrm{tree}}(1)$ 或推出 $\mathrm{P}=\mathrm{NL}$ / $\mathrm{P}\neq\mathrm{NL}$。

*(注：研究过程中的小规模 Python 核验为临时内存脚本、未收入 `src/`，检查了 6 组 `GEN` 实例上 $A'$ 的 $\Phi_{A'}(R_{\mathrm{FULL}})=R_{\mathrm{FULL}}$ 与 $R_{\mathrm{pair}}(A')=R_{\mathrm{FULL}}\iff t\in\langle B\rangle$，以及 3 节点有/无路径图 $G$ 上 $A_G$ 的 $R_{\mathrm{pair}}(A_G)=R_{\mathrm{FULL}}$、正例 11 节点 2 位脊柱 5 张答案表与否例至多 9 节点 2 张答案表；严格证明依据为上文数学推导与 [TreeGen.lean](../../proofs/TreeGen.lean)。)*

---

## 3. 对 `05g_p_vs_nl.md` 的复核与四项修订摘要

本轮已完成 [05g_p_vs_nl.md](05g_p_vs_nl.md) 的逐项勘误与补全：
1. **定理 2 树簇划分计数错误**：确认重置为 1 在 $k=3, N=7$ 的完美二叉树上产生 $3>7/3$ 个标记（Lean `TreePair.reset1_counterexample`）；改为**重置为 0**，严格证得 $k\cdot m + r\le N$（Lean `TreePair.greedyMark0_bound`）、$|B|\le 3N/k$、每簇大小 $\le k-1$、簇总数 $\le 6N/k$，并更新 $k$、轮廓计数与 $|\mathcal{A}|\ge \frac{\epsilon N}{2(k-1)\log_2|\Gamma|}$。
2. **补全活跃簇路径引理**：发现原 $L\ge\log_2|\mathcal{A}|$ 在 $|\mathcal{A}|=2$ 时失效（根下两个 0-洞簇时 $L=0$），改写为压缩边界树上显式 1-洞块构造与 3 情形结构归纳，证得 $a(u)+2\le 4\cdot 2^{L(u)}$（Lean `TreePair.active_path_bound`），即 $L\ge \log_2(|\mathcal{A}|+2)-2$。
3. **固定 $d\ge 2$ 推广降级为猜想**：保留全部固定 $d\ge 1$ 的 $\mathrm{P}$-困难性；因 $d\ge 2$ 需允许底/顶上下文消耗标记（分预算 $c_{\mathrm{bot}}+c_{\mathrm{mid}}+c_{\mathrm{top}}\le d$）且多标记跨簇耦合破坏 $d=1$ 逆向归约，将其二分性与 $\mathrm{P}$ 上界明确降级为猜想。
4. **定理 5 与路线 D 障碍边界修正**：明确定理 5(1) 单调性针对全定义语法 10 轨模板谓词 $\mathrm{Template}_{\mathrm{R9}}(\Delta)$；修正定理 5(2) 中 $D_0=2$ 无商集与分选常数纤维闭合表述；删除路线 D 中“仅由 $\mathrm{FO}$ 等价自动继承三大经典障碍”的过宽断言，逐项厘清相对化（RST vs Ladner–Lynch）、自然证明（仅限非一致下界）与代数化（需具体空间代数预言机模型）的精确适用边界。

---

## 4. Lean 4.19.0 形式化清单与验证边界

全部三个新文件均独立运行（仅 `import Std`，无跨文件依赖、无 `mathlib`、无 `sorry`/`admit`/自设公理），由仓库脚本 `run.py --quick --lean <lean>` 逐一编译并验证 `#print axioms` 输出：

| 文件 | 机械核验的核心定理 | 依赖公理 | 未覆盖（仍依赖纸面证明） |
|---|---|---|---|
| [proofs/TreePair.lean](../../proofs/TreePair.lean) | `rpair_iff_lfp`、`qreach_iff_rpair_diag`、`rmark_iff_path4`、`qsep_iff_path2`、`greedyMark0_bound`、`greedyMark0_count`、`reset1_counterexample`、`active_path_bound` | 无公理（`qreach_iff_rpair_diag`、`qsep_iff_path2`、`reset1_counterexample`）；`propext`（`rpair_iff_lfp`、`rmark_iff_path4`）；`propext, Quot.sound`（`greedyMark0_bound`、`greedyMark0_count`、`active_path_bound`） | $\mathrm{NL}$ 对数空间实现、LCA 闭包与路径补标整体拼装、Ramsey 抽取 |
| [proofs/TreeGen.lean](../../proofs/TreeGen.lean) | `isVShapeBool_iff`、`all_states_reachable_le_5`、`rpair_elem_V_iff`、`rpair_target_V_iff`、`ansTable_trichotomy`、`no_instance_distinct_tables_le_3`、`verify_all_states_le_5`、`verify_RFull_fixed_point`、`verify_rpair_eq_RFull_iff` | `propext`（`isVShapeBool_iff`、`all_states_reachable_le_5`、`rpair_elem_V_iff`、`rpair_target_V_iff`、`verify_all_states_le_5`、`verify_RFull_fixed_point`）；`propext, Quot.sound`（`ansTable_trichotomy`、`no_instance_distinct_tables_le_3`）；`propext, Classical.choice, Quot.sound`（`verify_rpair_eq_RFull_iff`） | $\mathrm{GEN}\le_{\mathrm{fo}}\mathrm{R9}_{\mathrm{tree}}(1)$ 与 $R_{\mathrm{pair}}$ 归约的复杂度类定义及 $\mathrm{P}$ 上界 |
| [proofs/TreeIndex.lean](../../proofs/TreeIndex.lean) | `getBit_ext`、`repeat_fixed_spine`、`tree_R9_readout`、`encodeTree_sameShape`、`encodeTree_size`、`spinePath_valid`、`encodeTree_evalU`、`encodeTree_readout`、`encodeTree_ansTable_injective`、`positive_index_family` | `propext`（`repeat_fixed_spine`、`encodeTree_evalU`）；`propext, Quot.sound`（`tree_R9_readout`、`encodeTree_size`、`spinePath_valid`、`encodeTree_readout`）；`propext, Classical.choice, Quot.sound`（`getBit_ext`、`encodeTree_sameShape`、`encodeTree_ansTable_injective`、`positive_index_family`） | 公币逐问误差 $\varepsilon\in(0,1/2)$ 的二元熵界 $m(1-h_2(\varepsilon))$ |

*(注：Lean 4.19.0 实测编译全部零警告、零错误、无 `sorryAx`；关于有限树自动机之定义采用全函数 `TreeAut` / `stepU` / `stepM` 与归纳闭包 `InGen`，未通过弱化命题规避任何边界情形。)*

### 4.1 两阶段（05g + 05h）四级证据与状态分级总表

| 证据级别 | 包含结论 | 位置与边界 |
|---|---|---|
| **Lean 4.19.0 形式化验证**（仅 `Std`，零 `sorryAx`） | `R_pair` 最小不动点与 `Q_reach` 对角化；承诺 `R_pair` 下 4 轨 `R_mark` 与 2 轨 `Q_sep` 坍缩；重置为 0 簇计数上界与重置为 1 反例；活跃簇路径不等式；引理 A（$\le 5$ 节点可达）、引理 B（$(u,V)\in R_{\mathrm{pair}}\iff u\in\langle B\rangle$）、引理 C（正例同形编码与单射读出）、引理 D（否例三表封堵）；扩充机 $A'$ 上 $R_{\mathrm{FULL}}$ 不动点与最小性刻画 | [TreePair.lean](../../proofs/TreePair.lean)、[TreeGen.lean](../../proofs/TreeGen.lean)、[TreeIndex.lean](../../proofs/TreeIndex.lean)（共 27 条 `#print axioms` 核验定理） |
| **人工纸笔证明**（未获外部同行审定） | `05g` 定理 1（$\mathrm{R9}\equiv_{\mathrm{fo}}\mathrm{STCON}$）、定理 2（$d=1$ 完整二分性与 $\mathrm{P}$-完全性）、定理 3（$\mathrm{R6}_{\mathrm{det,const}}$ 9 轨 $\mathrm{NL}$-完全）、定理 4（$\mathrm{R6}_{\mathrm{det}}\in\mathrm{PSPACE}$ 及 12 轨带交换充分条件）、定理 5（单调 $\mathrm{NC}$ 与无序 $\mathrm{FO}(\mathrm{TC}+\mathrm{C})$ 分离）；`05h` 引理 C 的公币熵界、引理 E、定理 F（承诺 $R_{\mathrm{pair}}$ 为 $\mathrm{NL}$-complete 与最小不动点验证为 $\mathrm{P}$-complete） | [05g_p_vs_nl.md](05g_p_vs_nl.md)、[05h_tree_pair.md](05h_tree_pair.md) |
| **候选定理与未闭合路线** | 利用笛卡尔平方张量约束判定 $\mathrm{R6}_{\mathrm{det}}$ 是否坍缩至 $\mathrm{NL}$；通过 $(\mathrm{R9}_{\mathrm{word}},\mathrm{R9}_{\mathrm{tree}})$ 对偶审视 $\mathrm{P}$ vs $\mathrm{NL}$ | [05g_p_vs_nl.md](05g_p_vs_nl.md) §2 |
| **开放猜想与剩余缺口** | 一般 $\le_m^L$ 下 $\mathrm{P}$ vs $\mathrm{NL}$；固定 $d\ge 2$ 的 $\mathrm{R9}_{\mathrm{tree}}(d)$ 分预算二分性与 $\mathrm{P}$ 上界（已显式降级）；部分域与二进制预算 $\mathrm{R9}_{\mathrm{tree}}(d)$；树版 C11；无序 $\mathrm{FO}(\mathrm{TC}_k)$ 元数下界；C9 理想链长 $\rho$；C12 自举 | [05g_p_vs_nl.md](05g_p_vs_nl.md) §5、§7 |

---

## 5. 相关文献与原创性判断（A–D 口径；统一台账见 [09f_r9_complexity.md](../09-prior-work/09f_r9_complexity.md)）

- **既有先例**：
  - Jones & Laaser (1977), *Complete problems for deterministic polynomial time*, TCS 3(1): 105–117（$\mathrm{GEN}$ 的 $\mathrm{P}$-完全性，A）。
  - Veanes (1997), *On Computational Complexity of Basic Decision Problems of Finite Tree Automata*, Uppsala TR 133；Comon et al., *TATA*（树自动机非空性 $\mathrm{P}$-完全性、乘积自动机与同形配对工具，A/B）。
  - Barrington & McKenzie (1991), *Oracle branching programs and Logspace versus P*, I&C 95(1)（结合半群 vs 非结合原群二分范式，A/B）。
- **本轮结果档位**：
  - 常数规模（$\le 5$ 节点）全状态可达性下 $\mathrm{R9}_{\mathrm{tree}}(1)$ 与 $R_{\mathrm{pair}}$ 成员判定的 $\mathrm{P}$-完全性构造及引理 D 的三表封堵证明：**C/D**（基于 $\mathrm{GEN}$ 归约，未在本次检索中见同一限制下的相同定理；仍需继续对照树转换器/同形树关系验证文献排重）。
  - 承诺正确 $R_{\mathrm{pair}}$ 下 $\mathrm{R9}_{\mathrm{tree}}(1)$ 为 $\mathrm{NL}$-complete 而验证最小不动点 $R=R_{\mathrm{pair}}(A)$ 为 $\mathrm{P}$-complete 的精确分解：**C**（技术内核为 4 轨/2 轨路径坍缩与最小不动点验证分离）。
  - `TreePair.lean`、`TreeGen.lean`、`TreeIndex.lean` 的无 mathlib 机械化：**B/C**（面向本项目特定自动机模型与组合引理的独立形式化）。
