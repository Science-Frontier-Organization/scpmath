# R9 第五阶段（上）：精确零误差三分性、$\mathrm{R6}_{\mathrm{tree,const}}(1, k)$ 七轨判据、三次分支阈值与固定二元字母表

**状态**：第五阶段（Phase 5A 探索 + Phase 5B 独立对抗复核与 Lean 4.19.0 形式化）完整数学报告（2026-12-22 UTC，基线 `23e13c0` / `phase4-fix2-r9-2026-12-22`）。多标记固定/二进制 $d \ge 1$ 推广与对 GPT 外部 Q5.4 候选证明的独立复核见姊妹篇 [05o_multimark_fixed_d.md](05o_multimark_fixed_d.md)。

**证据等级标注规范**（延续第五阶段规则）：**A** = 已有文献定理；**B** = 已有文献在本模型下的直接推论；**C** = 本阶段新增且含完整纸笔证明之候选定理；**D** = 尚有明确缺口之候选论证；**E** = 条件性推论；**F** = 计算实验支持之猜想；**G** = 已被反例否定之猜想；**H** = 已由 Lean 4.19.0（仅 `Std`，零 `sorryAx`）机械化覆盖之组合核心。**本报告不宣称解决一般 $\mathrm{P}$ vs $\mathrm{NL}$，全部文稿均含 AI 辅助推导且尚无外部同行审定。**

---

## 0　核心成果与 Phase 5B 独立复核勘误总览

第四阶段专项修复（[05m_phase4_repair.md](05m_phase4_repair.md) §2）以反例 $A_{\mathrm{first1}}$ 与 $A_{\mathrm{ge1}}$ 揭示“无 8 轨线性脊柱模板”仅等价于 $o(N)$ 而非 $O(1)$，从而正式提出 **Q3.4（$\mathrm{R6}_{\mathrm{tree,const}}(1, k)$）** 与**精确零误差三分性**问题。本报告解决上述问题并确立五项主定理：

| 编号 | 命题摘要 | 证据等级 | Lean 4.19.0 覆盖 |
|---|---|---|---|
| **T5.1** | 固定全定义确定性树自动机 $A$、预算 $d=1$ 与任意 $k\in\mathbb{N}\cup\{\infty\}$，精确零误差长度上包络必落入三档 $B_{A,\le k}(N)\in\{O(1),\Theta(\log N),\Theta(N)\}$（多项式档精确为 $r\log_2 N \pm O(1)$，次数 $r$ 可计算） | **B** | —（依赖 *TheoretiCS* 2026 Cor. 3.11） |
| **T5.2** | $\mathrm{R6}_{\mathrm{tree,const}}(1, k)$（$B_{A,\le k}(N)=\omega(1)$ vs $O(1)$）由**单一 7 轨 `Type 1` Tree-IDA 模板**精确充要刻画；复杂度为：固定 $k\ge 1$ $\mathrm{NL}$-complete；$k=\lfloor\gamma\log_2^c n\rfloor$ $\mathrm{AC}^c[\mathrm{NL}]$-complete 且 $\mathrm{NC}^{c+1}$-hard；可变一元/二进制 $k$ 及 $k=\infty$ $\mathrm{P}$-complete | **C + H** | [Type1TreeIDA.lean](../../proofs/Type1TreeIDA.lean)（7 条）、[TripleWitness.lean](../../proofs/TripleWitness.lean)（8 条） |
| **T5.3** | 非常数与线性最大有限分支阈值的**立方级 vs 平方级精确分离**：对确定性精确零误差阈值 $K_{\mathrm{const}}^{\mathrm{det}}(s)=\Theta(s^3)$（$\frac{s^3}{27}-O(s^2)\le K_{\mathrm{const}}^{\mathrm{det}}(s)\le\frac{s^3}{6}+O(s^2)$）与 $W_{\mathrm{triple}}(s)=2^{\Theta(s^3)}$，严格高于 $K_{\mathrm{lin}}(s)=\Theta(s^2)$；随机逐问阈值满足下界 $K_{\mathrm{const}}^{\varepsilon}(s)\ge\frac{s^3}{27}-O(s^2)$（随机上界降级为条件/猜想） | **C + H**（随机上界 **E/F**） | [CoprimeTriple.lean](../../proofs/CoprimeTriple.lean)（10 条）、[TripleWitness.lean](../../proofs/TripleWitness.lean)（8 条） |
| **T5.4** | 单向公币逐问随机 `GT` 之自包含 5 行 Fano 紧界 $b\ge(1-h_2(\varepsilon))\lfloor\log_2(m+1)\rfloor$，将 $A_{\mathrm{ge1}}$ 与 $A_{\mathrm{GT}}$ 下界由 $\Omega_\varepsilon(\log N/\log\log N)$ 升至精确 $\Theta_\varepsilon(\log N)$；提出随机 `Type 3` 判据与 Q5.1 分析 | **C + H**（Q5.1 **D/F**） | [Type1TreeIDA.lean](../../proofs/Type1TreeIDA.lean)（`type3_exact_gt_matrix`） |
| **T5.5** | 统一预言机电路谱系 $\mathrm{AC}(k(n))[\mathrm{NL}]$ 与催化空间文献边界；显式区分确定性空间 $O(k\log^2 n)$ 与催化空间模拟 `SAC²` | **B / C / E** | — |
| **T5.6** | **固定二元字母表** $\Sigma_X=\{0,1\}$ 双字典树机 $A_{\mathrm{bin}}$：对任意固定有理 $\gamma>0$ 与 $c\ge 1$，普通语言 $\mathrm{R9}_{\mathrm{tree}}(1,\lfloor\gamma\log_2^c n\rfloor)$ 与 $\mathrm{R6}_{\mathrm{tree,const}}(1,\lfloor\gamma\log_2^c n\rfloor)$ 在固定二元字母表下仍为 $\mathrm{AC}^c[\mathrm{NL}]$-complete 与 $\mathrm{NC}^{c+1}$-hard（同时以计数下界 CE5.5 证明固定字母表不可强求常数节点全可达） | **C + H** | [FixedBinTrie.lean](../../proofs/FixedBinTrie.lean)（6 条） |

**Phase 5B 独立对抗复核修正的三项 Phase 5A 瑕疵**：
1. **正式期刊 PDF 编号对齐**：Phase 5A 初稿读取 `arXiv:2501.10270` HTML 渲染版导致定理编号整体偏大 +1/+4。Phase 5B 已下载并逐页核验正式发表版 **`arXiv:2501.10270v5` PDF**（*TheoretiCS*, Vol. 5, Article 20, Published Nov 27, 2026, 60 pp.），全文统一改用正式 PDF 编号：**Definition 2.7**（pp. 11–12）、**Theorem 2.8**（p. 12）、**Definition 2.14**（p. 15）、**Theorem 2.15**（p. 15）、**Lemma 2.16 / Claim 2.17**（p. 16）、**Theorem 3.8**（p. 24）、**Claim 3.10**（p. 24）、**Corollary 3.11**（p. 25）、**Theorem 3.12**（p. 25）。
2. **$A_{\mathrm{EQ}}$ 证明疏漏与 $A_{\mathrm{GT}}$ 低阶表数紧界**：Phase 5A 草稿曾误称 $A_{\mathrm{EQ}}$ 上 $\mathrm{eval}_0(T)=D$ 的树恒给全零表。经 4,334 条脊柱穷举核验（[src/trichotomy.py](../../src/trichotomy.py) `rescues_from_D = 952`），$A_{\mathrm{EQ}}$ 在无标记进入 $D$ 后可在唯一 $b^*$ 处打标被“营救”至 $Y$；而修订后的分类证明（并已由 [CoprimeTriple.lean](../../proofs/CoprimeTriple.lean) `eq_hs_le_prod_at_most_4_tables` 与 `gt_hs_le_prod_at_most_5_tables` 机械化核验）严格确立低阶全局紧界：$A_{\mathrm{EQ}}$ 至多 **4** 张表、$A_{\mathrm{GT}}$ 至多 **5** 张表（由底态 $O$ 引入全 $1$ 表，`rescues_from_D = 0`）。
3. **区分确定性与随机三次阈值**：采纳外部复核意见，严格拆分 $\kappa_{\mathrm{const}}^{\mathrm{det}}(A) \le \kappa_{\mathrm{const}}^{\varepsilon}(A) \le \kappa_{\mathrm{lin}}(A)$ 与对应的最大有限阈值 $K_{\mathrm{const}}^{\mathrm{det}}(s), K_{\mathrm{const}}^{\varepsilon}(s)$。$A_{\mathrm{GT}}$ 严格确立 $K_{\mathrm{const}}^{\varepsilon}(s) \ge s^3/27 - O(s^2)$，但因随机非常数需求可能严格晚于确定性非常数需求（乃至永保持 $O_\varepsilon(1)$，如 $A_{\mathrm{EQ}}$），随机三次上界 $K_{\mathrm{const}}^{\varepsilon}(s) \le O(s^3)$ 在 Q5.1 必要性未闭合前明确降级为**条件性/开放猜想（E/F）**。

---

## 1　T5.1：精确零误差三分性（证据等级：B）

沿用 [05h_tree_pair.md](05h_tree_pair.md) 与 [05i_strahler.md](05i_strahler.md) 的树历史模型：骨架 $S \in \mathrm{Shape}$ 为有左右次序的有限满二叉树，$|S|$ 为总节点数，$\mathrm{HS}(S)$ 为 Horton–Strahler 阶数。给定全定义确定性自底向上二叉树自动机 $A = (Q, \Sigma_X, \{\cdot, ?\}, \delta_0, \delta_1, \mathrm{out})$（输出字母表 $\Gamma$，$|\Gamma|\ge 1$），记 $M_A(S)$ 为骨架 $S$ 上全部合法历史 $x \in \Sigma_X^{V(S)}$ 产生的互异单标记答案表总数（每张表为映射 $f_x : V(S)\cup\{\bot\} \to \Gamma$，包含无标记查询 $\bot$ 及每个节点 $v\in V(S)$ 处打唯一标记的查询），并定义长度上包络：
$$
M_{A,k}(N) := \max_{\substack{|S|\le N \\ \mathrm{HS}(S)\le k}} M_A(S), \qquad B_{A,\le k}(N) := \lceil \log_2 M_{A,k}(N) \rceil.
$$

**定理 1.1（T5.1，精确零误差三分性；证据等级 B）**：对任意固定的全定义确定性二叉树自动机 $A$（预算 $d = 1$）与任意 $k \in \mathbb{N}\cup\{\infty\}$，存在可计算指标 $r \in \mathbb{N}\cup\{\infty\}$，使得：
- 若 $r = 0$，则 $M_{A,k}(N) = \Theta(1)$，故 $B_{A,\le k}(N) = O(1)$；
- 若 $1 \le r < \infty$，则 $M_{A,k}(N) = \Theta(N^r)$，故 $B_{A,\le k}(N) = r\log_2 N \pm O(1) = \Theta(\log N)$；
- 若 $r = \infty$，则 $M_{A,k}(N) = 2^{\Theta(N)}$，故 $B_{A,\le k}(N) = \Theta(N)$。

**证明（直接归约至 Gallot–Lhote–Nguyễn *TheoretiCS* 2026 PDF Theorem 3.8 & Corollary 3.11）**：
1. **骨架与 HS 约束**：取秩字母表 $\Sigma = \{a:0, b:2\}$，满二叉树骨架双射于 $\mathsf{T}\Sigma$ 且节点数 $|t| = |S|$。对固定 $k\in\mathbb{N}$，用 $k+2$ 状态确定性自底向上自动机 $\mathcal{H}_k$（截断计至 $k+1$）识别 $L_k = \{S:\mathrm{HS}(S)\le k\}$；由 Theorem 3.8（p. 24）得闭 MSO 公式 $\psi_k$；对 $k=\infty$ 取 $\psi_\infty := \top$。
2. **输出编码与单份历史约束**：若 $|\Gamma|=1$ 则 $M_{A,k}(N)\equiv 1$。否则取 $c := \lceil \log_2 |\Gamma|\rceil$ 与单射 $\mathrm{enc} : \Gamma \hookrightarrow \{0,1\}^c$，引入 $2c$ 个自由一元集合变量 $\vec{Y}_0 = (Y_{0,1},\dots,Y_{0,c})$（约束 $Y_{0,i}\subseteq\{\mathrm{root}\}$ 以编码无标记输出 $f(\bot)$）与 $\vec{Y} = (Y_1,\dots,Y_c)$（在每个节点 $v$ 处编码单标记输出 $f(v)$）。构造 MSO 公式：
   $$
   \Phi_{A,k}(\vec{Y}_0, \vec{Y}) \;\equiv\; \psi_k \land \mathrm{ValidCode}(\vec{Y}_0,\vec{Y}) \land \exists (X_\sigma)_{\sigma\in\Sigma_X}\,\exists (U_q)_{q\in Q}\,\Bigl(\mathrm{Part}(X)\land\mathrm{Part}(U)\land\mathrm{Run}_0(X,U)\land\mathrm{MatchRoot}(U,\vec{Y}_0)\land\forall v\,\mathrm{CheckMark}(v,X,U,\vec{Y})\Bigr).
   $$
   其中 $X, U$ 在 $\forall v$ **之外**被存在量词绑定，强制全部查询（含 $\bot$ 与所有 $v\in V(S)$）共享**同一份**合法历史 $x$ 及其唯一无标记运行 $U$；$\mathrm{CheckMark}(v,X,U,\vec{Y})$ 存在量化 $M = (M_q)_{q\in Q}$，约束非 $v$ 祖先节点 $M=U$、$v$ 处按 $\delta_1$ 更新、$v$ 之严格祖先按 $\delta_0$ 自底向上传递，并令根态输出匹配 $\vec{Y}(v)$。因 $A$ 全定义且确定，给定 $x$ 后 $U$ 及每个 $v$ 之 $M$ 均唯一，故 $|\text{?}\Phi_{A,k}(S)| = M_A(S)$（当 $\mathrm{HS}(S)\le k$）或 $0$（当 $\mathrm{HS}(S)>k$）。
3. **上包络与非零下界**：单叶骨架满足 $|\mathrm{leaf}|=1, \mathrm{HS}=0\le k$，故对一切 $N\ge 1$，
   $$
   \mathsf{growth}[\text{?}\Phi_{A,k}](N) = \max_{|S|\le N} |\text{?}\Phi_{A,k}(S)| = M_{A,k}(N) \ge 1.
   $$
   直接调用 *TheoretiCS* 2026 **Corollary 3.11**（p. 25）即得三档增长分类与可计算次数 $r$，取 $\lceil\log_2(\cdot)\rceil$ 证毕。$\square$

*适用边界*：(i) 仅适用于固定 $(A, k)$、精确零误差与长度上包络 $|S|\le N$（固定恰好 $|S|=N$ 不在 Corollary 3.11 直接范围内）；(ii) 对固定 $d\ge 2$，直接一元变量编码失效（CE5.4），但 [05o_multimark_fixed_d.md](05o_multimark_fixed_d.md) §1 经规范最小历史代表法（GPT 命题 A）将精确零误差三分性完整推广至任意固定 $d\ge 1$；(iii) 从 $\Phi_{A,k}$ 直接翻译至无歧义代表自动机 $\mathcal{B}_F$（Claim 3.10）需要至少双指数 $2^{s|\Gamma|^s}$ 状态，**不能**直接给出 `R6_{tree,const}(1, k)` 的复杂性分类（CE5.7），这正是下节 **T5.2** 的核心原创贡献。

---

## 2　T5.2：$\mathrm{R6}_{\mathrm{tree,const}}(1, k)$ 的 7 轨 `Type 1` Tree-IDA 精确刻画（证据等级：C + H）

定义判定问题 $\mathrm{R6}_{\mathrm{tree,const}}(1, k)$：给定全定义确定性树自动机 $A$（与预算 $k$），判定 $B_{A,\le k}(N) = \omega(1)$（即“**非常数**信息需求”；由 T5.1 等价于 $B_{A,\le k}(N) = \Omega(\log N)$）。补问题即常数摘要判定 $B_{A,\le k}(N) = O(1)$。

### 2.1　7 轨 `Type 1` 见证定义

称 $A$ 在预算 $\mathrm{HS}\le k$（$k\ge 1$）下具有 **`Type 1` 见证**，若存在：
- 旁枝阶上限 $0\le M < k$、可达基态 $u_0 \in Q_{\mathrm{reach}}(A)$（最小可达阶 $h_0$，记 $h_{\mathrm{stab}} := \max(h_0, M+1) \le k$）、状态 $p_1, t_0, t_1 \in Q$ 满足 $(h_{\mathrm{stab}}, t_0, t_1) \in Q_{\mathrm{sep}}(A, k)$；
- 非空 1-洞骨架 $\gamma$（所有旁枝 $\mathrm{HS}\le M$）、三份共享骨架 $\gamma$ 的历史上下文 $(W_0', V', W_1')$ 与唯一标记位点 $p^* \in V(\gamma)$（可在脊柱上，亦可在某旁枝内部），满足 **7 条同步轨道**：
  1. $W_0'$ 无标记：$u_0 \mapsto u_0$ 且 $p_1 \mapsto p_1$；
  2. $W_0'$ 在 $p^*$ 打标：$u_0 \mapsto^{p^*} p_1$；
  3. $V'$ 在 $p^*$ 打标：$u_0 \mapsto^{p^*} t_0$；
  4. $V'$ 无标记：$p_1 \mapsto t_1$；
  5. $W_1'$ 无标记：$t_0 \mapsto t_0$ 且 $t_1 \mapsto t_1$。

### 2.2　定理 2.1（T5.2 充要刻画与复杂度谱系；证据等级 C + H）

1. **精确充要性**：对任意全定义确定性树自动机 $A$ 与 $k\in\mathbb{N}\cup\{\infty\}$，$B_{A,\le k}(N) = \omega(1)$ 当且仅当 $k\ge 1$ 且 $A$ 在预算 $k$ 下存在 `Type 1` 见证。
2. **复杂度分类**：
   - $k = 0$：平凡为否（至多 $|\Gamma|^2$ 张表）；
   - 任意固定常数 $k \ge 1$：$\mathrm{R6}_{\mathrm{tree,const}}(1, k)$ 为 **$\mathrm{NL}$-complete**（即使强制全状态 $\le 3$ 节点显式可达见证）；
   - 对数多项式阶 $k(n) = \lfloor \gamma \log_2^c n \rfloor$（任意固定有理 $\gamma>0$、整数 $c\ge 1$）：为 **$\mathrm{AC}^c[\mathrm{NL}]$-complete** 且 **$\mathrm{NC}^{c+1}$-hard**（大字母表下保留全状态 $\le 5$ 节点见证；固定二元字母表下由 T5.6 同样成立）；
   - 可变输入 $k$（一元或二进制编码）及无界 $k = \infty$：为 **$\mathrm{P}$-complete**（即使强制全状态 $\le 5$ 节点显式可达见证）。

**证明概要与关键细节**（完整自包含展开见 [Type1TreeIDA.lean](../../proofs/Type1TreeIDA.lean) 与 [TripleWitness.lean](../../proofs/TripleWitness.lean)）：
- **充分性（Lean 机械化核验 `type1_split_pairwise_distinct`）**：取 $u_0$ 之最小 HS 底树 $T_{\mathrm{bot}}$（$\mathrm{HS}=h_0$）与 $(h_{\mathrm{stab}}, t_0, t_1)$ 之顶上下文 $C_{\mathrm{top}}$。对任意 $m\ge 1$ 与 $r\in\{0,\dots,m\}$ 令 $T_r := C_{\mathrm{top}}[(W_1')^{m-r}[V'[(W_0')^r[T_{\mathrm{bot}}]]]]$。所有 $T_r$ 共享同一骨架 $S_m$，满足 $|S_m| = \Theta_A(m)$ 且由 `repeatCtxHS_stabilize` 得 $\mathrm{HS}(S_m) \le k$。对任意 $0 \le r < r' \le m$，在第 $r+1$ 个 $\gamma$ 块的 $p^*$ 处打唯一标记，$T_r$ 经 $V'^{p^*}$ 至 $t_0$ 并由 $(W_1')^{m-r}$ 保持，输出 $\mathrm{out}(C_{\mathrm{top}}[t_0])$；$T_{r'}$ 经 $W_0'^{p^*}$ 至 $p_1$、经 $(W_0')^{r'-r-1}$ 保持 $p_1$、经无标记 $V'$ 至 $t_1$ 并由 $(W_1')^{m-r'}$ 保持，输出 $\mathrm{out}(C_{\mathrm{top}}[t_1]) \neq \mathrm{out}(C_{\mathrm{top}}[t_0])$。故产生 $\ge m+1$ 张两两互异答案表，$B_{A,\le k}(N) = \Omega(\log N)$。
- **必要性（基于 *TheoretiCS* 2026 Theorem 2.15 + Ramsey 对齐）**：当 $B_{A,\le k}(N) = \omega(1)$ 时必 $k\ge 1$。构造由 $\Phi_{A,k}$ 与 $\mathcal{H}_k$ 交集所得之裁剪无歧义代表自动机 $\mathcal{B}_F$（基于确定性标记树自动机 $\mathcal{A}_F$，Claim 3.10）。由 **Theorem 2.15**（p. 15，Caralp–Reynier–Talbot / Seidl 1989），裁剪后的 $\mathcal{B}_F$ 必含**重环**或**杠铃**：
  - *情形 1（重环）*：由 Theorem 2.8 得 $M_{A,k}(N) = 2^{\Theta(N)}$，从而由 [05i_strahler.md](05i_strahler.md) 定理 3.1 存在 $\mathrm{HS}\le k$ 之 8 轨线性模板 $(W_0, W_1, u_0, t_0, t_1)$。令 $W_0' := W_0, V' := W_1, W_1' := W_1, p_1 := t_0$（按需交换 $t_0, t_1$）直接给出 `Type 1` 见证。
  - *情形 2（杠铃 $\rho_1 \Rrightarrow_C \rho_2$，$\rho_1\neq\rho_2$）*：存在非空 1-洞上下文 $C$ 上之三条运行 $\rho_1\xrightarrow{C,y_0}\rho_1$、$\rho_1\xrightarrow{C,y_V}\rho_2$、$\rho_2\xrightarrow{C,y_1}\rho_2$ 及两端 $T_{\mathrm{bot}}, C_{\mathrm{top}}$。因 $\mathcal{A}_F$ 是确定性自底向上自动机，给定洞态 $\rho_1$ 后读相同标记 $y$ 必达唯一状态，故**恒有 $y_0 \neq y_V$**（单边决定，无须讨论 $y_1$）。在足够长骨架 $S_{2R+1} = C_{\mathrm{top}}[C^{2R+1}[T_{\mathrm{bot}}]]$ 上取实现 $y_0^R y_V y_1^R$ 的唯一对应合法历史 $x$，沿块边界记录双侧轮廓 $\pi(j)=(u(j), \mathrm{ctx}(j))\in Q\times\Gamma^Q$ 与无标记块变换 $\mu(C_{i..j})\in Q^Q$。先对下段 $[2, R]$ 施 Ramsey 抽取幂等块 $W_0$（长 $L_0$、变换 $e_0^2=e_0$），再对上段模 $L_0$ 同余边界施 Ramsey 抽取幂等块 $W_1$（长 $L_1=qL_0$、变换 $e_1^2=e_1$），夹出含 $C_{R+1}$ 的中间块 $V$（长 $pL_0$）。设 $b := q(p+1)-p \ge 1$，取**等长对齐三元组**（共同骨架 $\gamma = C^{q(p+2)L_0}$）：
    $$
    W_0' := W_0^{q(p+2)},\qquad V' := W_1 \circ V \circ W_0^b,\qquad W_1' := W_1^{p+2}.
    $$
    取 $p_C \in V(C)$ 使 $y_0(p_C) \neq y_V(p_C)$ 并令 $p^*$ 为 $p_C$ 在 $V'$ 所含 $C_{R+1}$ 拷贝中之位置。因该位置在 $W_0'$ 与 $V'$ 中上方均至少有一整个 $W_0$/$W_1$ 幂等块，故 $p_1 := W_0'^{p^*}(u_0)$ 满足 $e_0(p_1)=p_1$ 且 $\mathrm{ctx}_0(p_1)=y_0(p_C)$；$t_0 := V'^{p^*}(u_0)$ 满足 $e_1(t_0)=t_0$ 且 $\mathrm{ctx}_1(t_0)=y_V(p_C)$；$t_1 := \mu(V')(p_1)$ 满足 $e_1(t_1)=t_1$ 且 $\mathrm{ctx}_1(t_1)=\mathrm{ctx}_0(p_1)=y_0(p_C)\neq y_V(p_C)=\mathrm{ctx}_1(t_0)$。由 `evalCtxHS` 单调性及 $i_0\ge 2$，$\mathrm{evalCtxHS}(C_{\mathrm{top}}', h_{\mathrm{stab}})\le\mathrm{HS}(S_{2R+1})\le k$。若 $p^*$ 在旁枝内，该旁枝恰好对应 5 状态分层表 `G5Layer(M)` 的一个元素（已由 `g5Layer_iff_realizable` 核验）。
- **算法与复杂度**：分层计算 $R_{\mathrm{triple}}(\le M)$（3 轨）、`G5Layer(≤ M)`（5 轨）、$Q_{\mathrm{sep}}(A, k)$（2 轨）及 7 轨 `Type 1` 可达性（状态空间 $Q^7\times\{0,1\}$，按块耦合符号），全部为全正单调可达性调用，消耗 $\mathrm{NSPACE}[O((k+1)\log n)]$ 与 $O(k)$ 层 `NL` 门深度（$\mathrm{AC}(k)[\mathrm{NL}]$）。对可变 $k$（含二进制）与 $k=\infty$，由 **T5.3** 安全截断至 $k'=\min(k, \binom{s+2}{3}+1)=O(s^3)$ 得多项式时间上界 $\mathrm{P}$。困难性直接复用 `STCON → A_G`（固定 $k\ge 1$，YES 为 $\Theta(N)=\omega(1)$，NO $\le 2$ 表 $=O(1)$）、`AC^c[NL] → A^{(P)} / A_{\mathrm{bin}}`（对数多项式 $k$，NO $\le 3$ 表 / $1$ 表）与 `05h` `GEN → A`（可变/无界 $k$，NO $\le 3$ 表）。$\square$

**Phase 5B 大规模独立实验验证**：会话内独立 MITM 审计脚本（`audit_phase5b_fast.py`）对 6 大多样化转移族共 **1,250 台独立自动机、2,950 个 `(A, k)` 对**（$k\in\{1,2,3\}$：`uniform_s2` 600、`uniform_s3` 400、`sparse_dead_s3` 750、`sparse_dead_s4` 500、`cyclic_s3` 300、`branching_s4` 400）完成全量实测：**2,950 / 2,950 全部完成、0 超时、0 截断、0 单调性违例、0 反例**（所有判定无 `Type 1` 的负例在测试骨架上实测最大答案表数 $\le 5$）。确定性离线回归样本已永久纳入 [src/trichotomy.py](../../src/trichotomy.py)。

---

## 3　T5.3：三次分支阈值 $K_{\mathrm{const}}^{\mathrm{det}}(s)=\Theta(s^3)$ 与平方阈值分离（证据等级：C + H）

对每台全定义确定性树自动机 $A$（$d=1$），严格区分三种最小必要分支阶数（若在任何有限 $k$ 下均不成立则定义为 $\infty$）：
- $\kappa_{\mathrm{const}}^{\mathrm{det}}(A) := \min\{k\in\mathbb{N} : B_{A,\le k}(N) = \omega(1)\}$（精确零误差非常数阈值）；
- $\kappa_{\mathrm{const}}^{\varepsilon}(A) := \min\{k\in\mathbb{N} : R^{\to,\mathrm{pub}}_{A,\le k,\varepsilon}(N) = \omega(1)\}$（逐问公币随机非常数阈值，固定 $\varepsilon\in(0,1/2)$）；
- $\kappa_{\mathrm{lin}}(A) := \min\{k\in\mathbb{N} : B_{A,\le k}(N) = \Theta(N)\}$（线性需求阈值；精确零误差与逐问公币随机一致）。

显然对**每一台固定自动机 $A$** 均有单调不等式：
$$
\kappa_{\mathrm{const}}^{\mathrm{det}}(A) \;\le\; \kappa_{\mathrm{const}}^{\varepsilon}(A) \;\le\; \kappa_{\mathrm{lin}}(A).
$$
然而，对状态数不超过 $s$ 的自动机取**最大有限值**：
$$
K_{\mathrm{const}}^{\mathrm{det}}(s) := \max_{\substack{|Q_A|\le s \\ \kappa_{\mathrm{const}}^{\mathrm{det}}(A)<\infty}} \kappa_{\mathrm{const}}^{\mathrm{det}}(A), \qquad
K_{\mathrm{const}}^{\varepsilon}(s) := \max_{\substack{|Q_A|\le s \\ \kappa_{\mathrm{const}}^{\varepsilon}(A)<\infty}} \kappa_{\mathrm{const}}^{\varepsilon}(A), \qquad
K_{\mathrm{lin}}(s) := \max_{\substack{|Q_A|\le s \\ \kappa_{\mathrm{lin}}(A)<\infty}} \kappa_{\mathrm{lin}}(A),
$$
为何反而会出现 $K_{\mathrm{const}}^{\mathrm{det}}(s) = \Theta(s^3) \gg \Theta(s^2) = K_{\mathrm{lin}}(s)$？关键在于：**$\kappa_{\mathrm{const}}^{\mathrm{det}}(A)$ 有限的自动机集合严格大于 $\kappa_{\mathrm{lin}}(A)$ 有限的集合**——存在 $\kappa_{\mathrm{lin}}(A) = \infty$（永远不进入线性档）、却在 $\Theta(s^3)$ 阶才进入对数档的自动机！

### 3.1　定理 3.1（T5.3 三次紧界与立方-平方分离；证据等级 C + H）

1. **无序三元组 $S_3$-剪枝上界（[TripleWitness.lean](../../proofs/TripleWitness.lean) 8 条定理机械化核验）**：
   - 任意 $(p, q, r)\in R_{\mathrm{triple}}(A)$ 的节点数最小同形无标记三树见证沿任一根叶路径无重复无序多重集 $\{p_v, q_v, r_v\}$（否则可用 $S_3$ 置换替换子树导出更小见证），故 $\mathrm{HS} \le \mathrm{height} \le \binom{s+2}{3}-1$、节点数 $\le 2^{\binom{s+2}{3}}-1$。
   - 压缩单标记路径外之无标记旁枝得 $R_{\mathrm{mark3}}$ 最小阶 $\le \binom{s+2}{3}$，代入 **T5.2** 之 `Type 1` 模板得：
     $$
     K_{\mathrm{const}}^{\mathrm{det}}(s) \;\le\; \binom{s+2}{3} + 1 \;=\; \frac{s^3}{6} + \frac{s^2}{2} + \frac{s}{3} + 1 \qquad (s \ge 2).
     $$
2. **三互素周期同步自动机 $A_{\mathrm{EQ}}(m_1, m_2, m_3)$ 与 $A_{\mathrm{GT}}(m_1, m_2, m_3)$（[CoprimeTriple.lean](../../proofs/CoprimeTriple.lean) 10 条定理机械化核验）**：
   对任意两两互素整数 $m_1, m_2, m_3 \ge 2$，构造状态数 $s = m_1+m_2+m_3+6$（$A_{\mathrm{EQ}}$，状态 $\{L, T, U, Z, Y, D\}\sqcup A\sqcup B\sqcup C$）与 $s = m_1+m_2+m_3+7$（$A_{\mathrm{GT}}$，增设 $O$）的全定义确定性树自动机（完整转移见 [CoprimeTriple.lean](../../proofs/CoprimeTriple.lean) 第 301–384 行与 [src/trichotomy.py](../../src/trichotomy.py)）：
   - **全状态 $\le 7$ 节点显式可达**（经互斥捷径 $(L, T)\to U/A_i$、$(T, L)\to B_j$、$(U, L)\to C_\ell$）；
   - **三同形路径同余**：任何同形三树求值 $(A_i, B_j, C_\ell)$ 必同时排斥全部三条捷径，迫使每条根叶路径边数 $h$ 满足 $h-1\equiv i\pmod{m_1},\, j\pmod{m_2},\, \ell\pmod{m_3}$；对目标 $(a^*, b^*, c^*)$ 得 $m_1 m_2 m_3 \mid h$，故最小 $\mathrm{HS} = m_1 m_2 m_3$、最小节点数 $= 2^{m_1 m_2 m_3 + 1} - 1$（由完全树 $P_{m_1 m_2 m_3}$ 精确达标）；
   - **低阶全局常数封堵（Phase 5B 修订证明，Lean 机械化核验）**：对一切 $\mathrm{HS}(S) \le m_1 m_2 m_3$ 的任意骨架 $S$，左脊柱上至多存在一个能同时生成 $\{a^*, b^*, c^*\}$ 的三歧义右兄弟。严格追踪含 $\mathrm{eval}_0 = D$ 营救路径（$A_{\mathrm{EQ}}$）及底态 $O$ 全 $1$ 路径（$A_{\mathrm{GT}}$）后：
     - $A_{\mathrm{EQ}}$ 至多产生 **4** 张互异单标记答案表（在 `["abc", "bc"]` 与 `["ab", "abc", "bc"]` 上精确取等 4）；
     - $A_{\mathrm{GT}}$ 至多产生 **5** 张互异单标记答案表（在 `["ac", "abc", "bc"]` 上精确取等 5，且 $\mathrm{eval}_0=D$ 永不营救）；
   - **高阶精确读出与无线性模板**：在 $\mathrm{HS} \le m_1 m_2 m_3 + 1$ 下，沿左脊柱拼接 $P_{m_1 m_2 m_3}$ 上之 $(T_A, T_B, T_C)$ 得规模 $3 + m\cdot 2^{m_1 m_2 m_3 + 1} = \Theta_{m_1,m_2,m_3}(m)$ 之共同骨架，分别实现精确单位脉冲矩阵 `EQ`（$\mathbf{1}[i=j]$）与精确上三角阈值矩阵 `GT`（$\mathbf{1}[i\le j]$），且即使在无界 HS 下，所有骨架上 $A_{\mathrm{EQ}}$ 答案表数 $\le \mathrm{leftDepth}(S)+2$、$A_{\mathrm{GT}}$ 答案表数 $\le \mathrm{leftDepth}(S)+3$，故 $\kappa_{\mathrm{lin}} = \infty$！
   - 于是精确得：
     $$
     \kappa_{\mathrm{const}}^{\mathrm{det}}(A_{\mathrm{EQ}}) = m_1 m_2 m_3 + 1, \qquad
     \kappa_{\mathrm{const}}^{\mathrm{det}}(A_{\mathrm{GT}}) = \kappa_{\mathrm{const}}^{\varepsilon}(A_{\mathrm{GT}}) = m_1 m_2 m_3 + 1.
     $$
3. **渐近结论**：取两两互素族 $(6r+1, 6r+2, 6r+3)$ 辅以至多 17 个 3 节点叶可达死状态精确填至任意 $s \ge 30$：
   $$
   \frac{s^3}{27} - O(s^2) \;\le\; K_{\mathrm{const}}^{\mathrm{det}}(s) \;\le\; \frac{s^3}{6} + O(s^2), \qquad
   W_{\mathrm{triple}}(s) \;=\; 2^{\Theta(s^3)}, \qquad
   K_{\mathrm{const}}^{\varepsilon}(s) \;\ge\; \frac{s^3}{27} - O(s^2).
   $$
   （严格注记：对随机阈值 $K_{\mathrm{const}}^{\varepsilon}(s)$，若 Q5.1 猜想成立即 `Type 3 ∨ linear` 刻画随机非常数需求，则由 `Type 3` 之 $S_3$ 无序三元组剪枝立即推出 $K_{\mathrm{const}}^{\varepsilon}(s) \le \binom{s+2}{3}+1 = O(s^3)$；在 Q5.1 未完整证明前，随机三次**上界**仅按**条件性推论 E / 猜想 F** 记录。）

---

## 4　T5.4：公币逐问随机 `GT` 紧界、Type 3 模板与 Q5.1 分析（证据等级：C + H；Q5.1 为 D/F）

### 4.1　定理 4.1（T5.4 自包含 5 行 Fano 下界；证据等级 C）

设 Alice 持有 $\ell\in\{0,\dots,m\}$（$m\ge 1$），Bob 持有 $q\in\{0,\dots,m-1\}$，目标为 $f(\ell, q) = \mathbf{1}[q < \ell]$。任何单向公币随机协议（消息长 $b$ 位，对一切 $(\ell, q)$ 逐问错率 $\le \varepsilon \in (0, 1/2)$）必满足：
$$
b \;\ge\; \bigl(1 - h_2(\varepsilon)\bigr)\lfloor \log_2(m + 1) \rfloor \;=\; \Omega_\varepsilon(\log m).
$$

**证明**：令 $k := \lfloor\log_2(m+1)\rfloor \ge 1$。均匀采样 $X = (X_0,\dots,X_{k-1})\in\{0,1\}^k$（视作 $[0,2^k-1]\subseteq[0,m]$ 之二进制整数，最高位 $X_0$），独立均匀采样 $J\in\{0,\dots,k-1\}$，令 $Y := (X_0\dots X_{J-1} 1 0^{k-1-J})_2$ 与 $Q := Y - 1 \in [0, 2^k-2]\subseteq[0, m-1]$。立即有 $\mathbf{1}[Q < X] = \mathbf{1}[Y \le X] = X_J$。固定使平均错误率 $\le \varepsilon$ 的公币取值 $u^*$，记 $M := M(X, u^*)$ 与 $\varepsilon_j := \Pr[D(M, Q, u^*)\neq X_j \mid J=j]$。给定 $J=j$ 时 $Q$ 与 $X_{<j}$ 确定性互定且 $X_j \perp X_{<j}$，由 Fano 与数据处理不等式：
$$
1 - h_2(\varepsilon_j) \;\le\; I(X_j ; D(M, Q, u^*) \mid J=j) \;\le\; I(X_j ; M, X_{<j}) \;=\; I(X_j ; M \mid X_{<j}).
$$
对 $j=0,\dots,k-1$ 取平均，由 $h_2$ 凹性（Jensen）及互信息链式法则得 $1 - h_2(\varepsilon) \le \frac{1}{k} I(X; M) \le \frac{b}{k}$。$\square$

此定理直接把 [05m_phase4_repair.md](05m_phase4_repair.md) §2.2 之 $A_{\mathrm{ge1}}$ 及本报告 $A_{\mathrm{GT}}(m_1, m_2, m_3)$（$\mathrm{HS}=m_1 m_2 m_3 + 1$）的公币逐问随机下界收紧为精确 $\Theta_\varepsilon(\log N)$。

### 4.2　`Type 3`（GT 模板）与 Q5.1（随机三分性与必要性）最新进展

在 [Type1TreeIDA.lean](../../proofs/Type1TreeIDA.lean) 中，我们定义加强的 `Type 3` 模板（要求在同一杠铃上 $y_{\mathrm{below}} \neq y_{\mathrm{above}}$，即打标在切换位点之下与之上输出相异），并机械化证明其产生精确上三角 `GT` 矩阵（`type3_exact_gt_matrix`），经 T5.4 得 $R^{\to,\mathrm{pub}}_\varepsilon = \Omega_\varepsilon(\log N)$。

**Q5.1 开放问题深度调研（Phase 5B）**：
1. **单杠铃（$r=1$ 阶）完全闭合（证据等级 C）**：在任何单杠铃脊柱（经幂等幂 $r=s!$ 稳定后）上，单标记查询矩阵 $M[i, j]$ 仅在 $i<j$（$y_{\mathrm{below}}$）、$i=j$（$y_{\mathrm{at}}$）、$i>j$（$y_{\mathrm{above}}$）三区取值。若无 `Type 3` 则必 $y_{\mathrm{below}} = y_{\mathrm{above}}$，此时 $M$ 恒为常数矩阵或对角 `EQ` 矩阵（$I_m$ / $J - I_m$），单向公币随机复杂性为 $O(\log(1/\varepsilon)) = O_\varepsilon(1)$。
2. **一般 $r\ge 1$ 的文献警示与 MSO 正则路线（证据等级 D）**：外部通信复杂性文献（如 Feldman & Xiao 2015 及射影平面 $K_{2,2}$-free 关联矩阵）指出，对**任意**布尔矩阵，有界阈值维数（Threshold Dimension $\mathrm{TD}=O(1)$）本身**不能**自动推出 $O_\varepsilon(1)$ 单向公币随机通信。然而，对 *TheoretiCS* 2026 **Theorem 3.12** 给出的 MSO 有限对一重参数化（将多项式增长查询映至至多 $r$ 个树节点），任意 1 维正则二元关系 $R(x, y)$ 若排除任意大 `GT` 子矩阵，必分解为有界距离相等（$|x-y|\le C$）与最终周期同余（$(x\bmod p, y\bmod p)$）的有限布尔组合，故其单向公币通信仍为 $O_\varepsilon(1)$！将该 1 维正则归约推广至多切换位点与任意有界 HS 树骨架（证明不存在“伪 `EQ` 非 `Type 3` 的 MSO 树自动机”迫使 $\omega(1)$ 或 $\Theta(\log\log N)$ 随机空间）是 Q5.1 当前最清晰的待闭合缺口。
3. **大规模精确阈值维数实测（证据等级 F）**：会话内独立探索脚本（`explore_q51_type3.py` 经修复精确 `exact_threshold_dim` 复测，精确 TD 核验器亦已纳入 [src/trichotomy.py](../../src/trichotomy.py)）对 5 个手工对抗机（含 `A_DFS_lt`、`A_first1`、`A_ge1`、`A_same_cherry_EQ`、`A_two_EQs_deg2`）与 **950 个随机 `(A, k)` 对**（524 线性、51 仅 `Type 3`、97 `Type 1 \ (linear ∪ Type 3)`、278 常数）逐一检查：全部 97 台无 `Type 3` 的对数机在递增骨架（`lc5 → lc6 → lc7`, `rc5 → rc6`）上的精确阈值维数均稳定有界（$\mathrm{TD}\le 4$），**0 例反例**。

---

## 5　T5.5：$\mathrm{AC}(k(n))[\mathrm{NL}]$ 统一阶梯与催化空间文献边界（证据等级：B/C/E）

沿用 [05m_phase4_repair.md](05m_phase4_repair.md) §4 之 `L`-uniform 单位深度 `NL` 预言机电路类 $\mathrm{AC}(k(n))[\mathrm{NL}]$（Wilson 1987），综合 [05i](05i_strahler.md)、[05k](05k_logcfl_boundary.md)、[05m](05m_phase4_repair.md) 与本报告 **T5.2 / T5.6**：
- 对任意良构预算函数 $k(n)\in [1, O(s^2)]$（`R9`）或 $[1, O(s^3)]$（`R6_const`），$\mathrm{R9}_{\mathrm{tree}}(1, k(n))$ 与 $\mathrm{R6}_{\mathrm{tree,const}}(1, k(n))$ 均具统一双侧包含链：
  $$
  \mathrm{NC}\bigl(k(n)\log n\bigr) = \mathrm{AC}(k(n))[\mathrm{NC}^1] \;\subseteq\; \mathrm{AC}(k(n))[\mathrm{NL}] \;\subseteq\; \mathrm{SAC}\bigl(k(n)\log n\bigr) \cap \mathrm{NSPACE}\bigl[O(k(n)\log n)\bigr] \cap \mathrm{DSPACE}\bigl[O(k(n)\log^2 n)\bigr].
  $$
- **对数区 $k=\Theta(\log n)$**：$\mathrm{NC}^2 \subseteq \mathrm{AC}^1[\mathrm{NL}] \subseteq \mathrm{SAC}^2 = \mathrm{AC}^1[\mathrm{LOGCFL}] \cap \mathrm{NSPACE}[O(\log^2 n)] \cap \mathrm{DSPACE}[O(\log^3 n)]$。
  - 若 $\mathrm{R9}_{\mathrm{tree}}(1, O(\log n)) \in \mathrm{NC}^2$（或 $\in \mathrm{DSPACE}[O(\log^2 n)]$），则推出 $\mathrm{AC}^1[\mathrm{NL}] = \mathrm{NC}^2$（或 $\mathrm{AC}^1[\mathrm{NL}]\subseteq \mathrm{DSPACE}[O(\log^2 n)]$）；
  - 若 $\mathrm{R9}_{\mathrm{tree}}(1, O(\log n))$ 是 $\mathrm{SAC}^2$-hard，则推出 $\mathrm{SAC}^2 = \mathrm{AC}^1[\mathrm{NL}] \subseteq \mathrm{NSPACE}[O(\log^2 n)]$。
- **催化空间最新文献审查（2025）**：检索核验 **Cook, Li, Mertz & Pyne (2025)**（`CBPL = CL`）与 **Alekseev, Filmus, Mertz, Smal & Vinciguerra / Mertz et al. (2025)**（*Catalytic Computing and Register Programs Beyond Log-Depth*），后者利用**催化空间**（可借用并无损复原指数级预填辅助带）推进至 `SAC²` 方向，**并不**蕴含标准无催化 $\mathrm{DSPACE}[O(\log^2 n)]$ 上界，亦未消去无催化分层重算中的每层 $\log n$ 空间开销。
- **次对数区 $k = \Theta(\log\log n)$**：精确落于 $\mathrm{AC}(\log\log n)[\mathrm{NL}]$-complete（夹在 $\mathrm{NC}(\log n\cdot\log\log n)$ 与 $\mathrm{SAC}(\log n\cdot\log\log n)\cap\mathrm{NSPACE}[O(\log n\cdot\log\log n)]$ 之间），**尚未**证出 `LOGCFL`-hard 或 `∈ LOGCFL`。

---

## 6　T5.6：固定二元字母表 $\Sigma_X = \{0, 1\}$ 双字典树归约（证据等级：C + H）

[05m_phase4_repair.md](05m_phase4_repair.md) §1.5 曾遗留公开问题：去除大字母表后，在**固定二元字母表 $\Sigma_X = \{0, 1\}$** 下，任意固定 $\gamma > 0$ 的 $\mathrm{AC}^c[\mathrm{NL}]$-completeness / $\mathrm{NC}^{c+1}$-hardness 是否仍然成立？

### 6.1　计数障碍 CE5.5（证据等级 C）

在 $|\Sigma_X| = 2$ 下，节点数 $\le c$ 的满二叉树总数至多 $\sum_{m\text{ odd}\le c} C_{(m-1)/2}\, 2^m = 2^{O(c)}$，故任何具 $s$ 个状态且全状态 $\le c$ 节点可达的确定性树自动机必满足 $c = \Omega(\log s)$。因此，固定二元字母表下**不可能**同时保持常数 `≤ 5` 节点全状态可达性；自然可达阶变为 $O(\log n)$ 节点、但仍保持 **$\mathrm{HS} = 1$（或 $2$）**！

### 6.2　定理 6.1（T5.6 固定二元字母表双字典树机 $A_{\mathrm{bin}}$；证据等级 C + H）

给定原群生成实例 $(S, \star, B, t)$（$|B|\ge 1$）与填充规模 $P = N^K \ge 1$，令 $L_b := \max(1, \lceil\log_2 |B|\rceil)$、$L_P := \max(1, \lceil\log_2 P\rceil)$。构造固定二元字母表 $\Sigma_X = \{0, 1\}$ 的全定义确定性树自动机 $A_{\mathrm{bin}}$（详见 [FixedBinTrie.lean](../../proofs/FixedBinTrie.lean) 第 50–170 行）：
- 辅助基态 $L_0$（叶）、$L_1 = \delta_0(L_0, L_0, *)$；
- **基元字典树**（入口 $(L_0, L_1, x)\mapsto \mathrm{trieB}(1, x)$，左梳步进 $(\mathrm{trieB}(d, v), L_0, x)\mapsto \mathrm{trieB}(d+1, 2v+x)$，末步输出 $B[v]\in S$）：每棵基元生成树为左梳、**$\mathrm{HS} = 1$**（`baseTrieTree_hs`）；
- **填充字典树**（入口 $(L_1, L_1, x)\mapsto \mathrm{trieP}(1, x)$，左梳步进输出死态 $\mathrm{pad}(v)$，$0\le v < P$）：所有填充态显式可达且 $\mathrm{HS} = 2$（`padTrieTree_hs`），与 $S$ 严格不交；
- 原群转移 $(\mathrm{elem}\, u, \mathrm{elem}\, v, *)\mapsto \mathrm{elem}(u\star v)$（仅当 $u=v=t$ 时优先转入 $W$），脊柱 $(W/A_0/A_1, L_0, *)\mapsto W/A_0/A_1$，有标记仅 $(W, L_0, x, ?)\mapsto A_x$，仅 $\mathrm{out}(A_1)=1$。

**机械化核心结论（[FixedBinTrie.lean](../../proofs/FixedBinTrie.lean) 6 条定理全部零 `sorryAx`）**：
1. **全局可靠性（`abin_soundness_out_false`）**：若 $t\notin\langle B\rangle$，则对**任意**骨架、**任意**历史、**任意**（不限预算的）查询树，输出恒为 `false`（精确 1 张答案表，$O(1)$）！
2. **精确 HS 完备性（`abin_completeness_index_hs`）**：若 $t\in\langle B\rangle$ 且有原群生成树 $D$（$\mathrm{HS}(D) \le H$），则基元提升至 $\mathrm{HS} = H + 1$（`lift_magmaTree`），$W$ 与任意长度 $m$ 的 `INDEX` 左梳脊柱均满足 **$\mathrm{HS} = H + 2$**，精确读出 $2^m$ 张互异答案表（线性 $\Theta(N)$）！
3. **推论**：串联 [05k](05k_logcfl_boundary.md) / [05m](05m_phase4_repair.md) 的 `FL` 分层守卫图原群与 `PadState`（以 `trieP` 提供 $P = N^K$ 状态使总编码规模满足 $\lfloor \gamma \log_2^c n\rfloor \ge B + 3$），对**任意固定有理 $\gamma > 0$ 与整数 $c \ge 1$**，在**固定二元字母表 $\Sigma_X = \{0, 1\}$** 下，普通语言 $\mathrm{R9}_{\mathrm{tree}}(1, \lfloor\gamma\log_2^c n\rfloor)$ 与 $\mathrm{R6}_{\mathrm{tree,const}}(1, \lfloor\gamma\log_2^c n\rfloor)$ 均为 **$\mathrm{AC}^c[\mathrm{NL}]$-complete** 且 **$\mathrm{NC}^{c+1}$-hard**！

---

## 7　方向 C 探索：$1/4$ vs $1/2$ 与 $1/27$ vs $1/6$ 常数缺口的图论障碍

对 $K_{\mathrm{lin}}(s)/s^2 \in [1/4 - o(1),\, 1/2 + o(1)]$ 与 $K_{\mathrm{const}}^{\mathrm{det}}(s)/s^3 \in [1/27 - o(1),\, 1/6 + o(1)]$ 两处常数缺口，Phase 5B 开展了非对角原群与单环爬弦探索（已纳入 [src/trichotomy.py](../../src/trichotomy.py) `audit_q51_and_const_gap`）：
1. **有限规模突破 $q^2/4$**：4 状态确定性原群（3-环 `0→2→3→0` + 1 锚态 `1` 移相再注入）实现 `R_pair` 最小 $\mathrm{HS} = 5 > 4 = 4^2/4$；单环爬弦机在 $m=5, 7$ 上亦达 $\mathrm{HS}=8, 16$（比值 $0.320, 0.3265 > 0.25$）。
2. **渐近坍缩与 Mantel / 三角形捷径障碍**：单环爬弦在 $m=9$ 处即骤停于 $\mathrm{HS}=16$（此后 $m=11..19$ 退化为 $O(m)$）。内在机理清晰：记 $G_t = (Q, E_t)$ 为在 $\mathrm{HS}\le t$ 已可达之无序状态对构成的图；当用非对角规则 $\delta(a, b)=c$ 试图跨入新轨道时，只要 $G_t$ 中存在公共邻点 $u$ 满足 $\{u, a\}, \{u, b\}\in E_t$（形成三角形 $\{u, a, b\}$），即会提前触发捷径；而由 **Mantel 定理**，任何 $|E_t| > \lfloor q^2/4\rfloor$ 的图必含大量三角形（平均每条边 $\Omega(q)$ 个公共邻点）！同样，串联 $r$ 条互素环时，单一跨环规则 $\delta(X_{\mathrm{end}}, Y_{\mathrm{end}})=Z_0$ 同时与 $(X_{\mathrm{end}}, X_{\mathrm{end}})$ 及 $(Y_{\mathrm{end}}, Y_{\mathrm{end}})$ 结合，并发激活 $\{Z, X\}$ 与 $\{Z, Y\}$ 两条边，使串联图仍受二部边权界 $\le s^2/4$ 约束。故收紧 $1/4$ vs $1/2$（及 $1/27$ vs $1/6$）构成具有独立组合价值的开放问题。
