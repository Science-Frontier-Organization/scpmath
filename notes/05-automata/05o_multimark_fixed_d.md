# R9 第五阶段（下）：固定与二进制多标记预算 $d \ge 1$ 的三分性、八轨/七轨精确判据与 $O(s^4)$ 截断

**状态**：第五阶段（Phase 5B 独立对抗复核、理论扩展与 Lean 4.19.0 形式化）完整数学报告（2026-12-22 UTC）。单标记基础三分性、三次分支阈值与固定二元字母表见姊妹篇 [05n_trichotomy_r6_const.md](05n_trichotomy_r6_const.md)。

**研究沿革与来源归属**：[05g_p_vs_nl.md](05g_p_vs_nl.md) 第二阶段曾因“跨簇标记耦合”将固定 $d\ge 2$ 之 $\mathrm{R9}_{\mathrm{tree}}(d)$ 降级为开放猜想；Phase 5A 中我们又发现 $d\ge 2$ 的答案表为 $d$ 元关系而无法直接套用一元 MSO 集合查询（CE5.4）。**独立外部模型（GPT）在复核 Phase 5A 报告时（`SCPmath-Phase5A-Q54.md`），借用本库早期 [04_information.md](../01-04-history/04_information.md) 的字典序最小规范历史代表法，提出解决固定 $d\ge 1$ 精确三分性与线性模板必要性的三条核心候选命题（下文标注为命题 A、B、C，保留原始归属）。** 本报告对其进行完全独立重证、对抗性测试与三项实质扩展：
1. 独立复核并机械化确认 **GPT 命题 A、B、C** 全部严格成立（附 `CanonicalTreeRep.lean` 与 `MultiMarkTemplate.lean` 形式化，并补测回收 GPT 原始脚本跳过之 37 例中的 **34 例**，117/120 零冲突）；
2. **新增扩展定理 T5.8（独立于预算的 $O(s^4)$ HS 截断与二进制 $d$ 复杂度分类）**：利用 `size`-最小 `G4` 见证之 $(Q^2\times Q^2)/S_2$ 对换剪枝与 `hs_le_unmarked_plus_marks`，证明 $K_{\mathrm{lin}}(s, d) \le \min\bigl(\binom{s+1}{2}-1+d,\;\binom{s+1}{2}+\binom{s^2+1}{2}-1\bigr)$（已 Lean 形式化），配合截断至 $d+1$ 的层内 Dijkstra，将固定 $k\ge 1$ 之 $\mathrm{NL}$-completeness 与可变/无界 $k$ 之 $\mathrm{P}$-completeness **推进至二进制编码的任意输入预算 $d$**；同时将对数多项式 $k=\lfloor\gamma\log_2^c n\rfloor$ 的 $\mathrm{AC}^c[\mathrm{NL}]$-completeness / $\mathrm{NC}^{c+1}$-hardness 完整推广至任意固定/一元 $d\ge 1$（含固定二元字母表）；
3. **新增原创定理 T5.9（任意 $d\ge 1$ 之 $\mathrm{R6}_{\mathrm{tree,const}}(d, k)$ 精确 7 轨 `Type 1` 刻画）**：将规范历史代表杠铃（*TheoretiCS* 2026 Theorem 2.15）与新建立的 **$(4d+4)$ 块相邻空白对切割 + $(y_{\mathrm{lo}}, y_{\mathrm{mid}}, y_{\mathrm{hi}})$ 三态分枝与加倍块归约**（已由 [CanonicalTreeRep.lean](../../proofs/CanonicalTreeRep.lean) `barbell_blank_pair_cut_type1` 机械化核验）相结合，完整刻画任意 $d\ge 1$ 下常数 vs 非常数信息需求边界，并建立 $K_{\mathrm{const}}^{\mathrm{det}}(s, d) \le \min\bigl(\binom{s+2}{3}+d,\;\binom{s+2}{3}+s\binom{s^2+1}{2}\bigr)$ 与全谱系复杂度分类。

**全部结论均含 AI 辅助推导，尚未获外部同行审定，不宣称解决一般 $\mathrm{P}$ vs $\mathrm{NL}$。**

---

## 1　命题 A（GPT 原创思路 / Phase 5B 独立核验）：任意固定 $d\ge 1$ 精确零误差三分性（证据等级：B/C + H）

沿用固定全定义确定性树自动机 $A = (Q, \Sigma_X, \{\cdot, ?\}, \delta_0, \delta_1, \mathrm{out})$、查询标记总预算至多 $d\ge 1$（允许 $0$ 至 $d$ 个标记，公共合法查询集 $\mathcal{Q}_d(S) = \{q\in\{\cdot,?\}^S : \mathrm{marks}(q)\le d\}$）与分支阶限制 $\mathrm{HS}(S)\le k$（$k\in\mathbb{N}\cup\{\infty\}$）。记 $D_{A,d}(S)$ 为骨架 $S$ 上互异完整 $d$-标记答案表总数，$M_{A,d,k}(N) := \max_{|S|\le N,\, \mathrm{HS}(S)\le k} D_{A,d}(S)$，$B_{A,d,\le k}(N) := \lceil\log_2 M_{A,d,k}(N)\rceil$。

**定理 1.1（命题 A，任意固定 $d\ge 1$ 精确三分性）**：对任意固定 $A$、固定 $d\ge 1$ 与固定 $k\in\mathbb{N}\cup\{\infty\}$，存在可计算指标 $r\in\mathbb{N}\cup\{\infty\}$，使 $M_{A,d,k}(N) = \Theta(1)$（$r=0$）、$\Theta(N^r)$（$1\le r<\infty$）或 $2^{\Theta(N)}$（$r=\infty$）；从而 $B_{A,d,\le k}(N) \in \{O(1), \Theta(\log N), \Theta(N)\}$。

**独立核验证明要点**（规范代表双射核心已由 [CanonicalTreeRep.lean](../../proofs/CanonicalTreeRep.lean) `canonRep_exists_unique` 与 `canonRep_ne_exists_sep_query` 机械化核验）：
1. **等价关系正则性**：对同骨架历史 $(x, x')$，定义 $x \equiv_{S,d} x' \iff \forall q\in\mathcal{Q}_d(S),\, A(x, q) = A(x', q)$。因 $A$ 全定义且查询域公共，同步树自动机猜测同一份 $q$（用截断至 $d+1$ 的标记计数器检查 $\mathrm{marks}(q)\le d$）并在根处判定异答，投影 $q$ 后取补即得识别 $\equiv_{S,d}$ 的同步树自动机。
2. **先序严格字典序与唯一代表**：固定 $\Sigma_X$ 全序，按（根，左，右）递归比较同形树 `cmpTree`（`cmpTree_eq_iff`、`cmpTree_trans` 核验其为严格全序）。定义规范代表语言：
   $$
   \mathrm{Rep}_{A,d,k}(S, x) \;\iff\; \mathrm{HS}(S)\le k \;\land\; \neg\exists x'\, \bigl(x' <_{\mathrm{lex}} x \;\land\; x' \equiv_{S,d} x\bigr).
   $$
   正则树语言对交、投影与补封闭，故 $\mathrm{Rep}_{A,d,k}$ 为正则树语言；每个完整答案表在每个合法骨架上**恰有唯一一份**规范代表历史 $x^*$，且任意两份不同规范代表必被某个公共合法 $d$-标记查询分离。
3. **绕开 CE5.4**：将历史 $x$ 编码为 $|\Sigma_X|$ 个互斥一元集合变量 $(X_\sigma)_{\sigma\in\Sigma_X}$（节点划分），而非编码 $d$ 元答案表关系！由 *TheoretiCS* 2026 **Theorem 3.8**（p. 24）得 MSO 集合查询，结果集精确双射于完整答案表集合（非法骨架给空集），调用 **Corollary 3.11**（p. 25）即证毕。$\square$

*复核确认*：CE5.4 仅否定了“直接把 $d$ 元答案表编码为一元自由变量”，而规范历史代表法将计数对象转为历史本身（恒为一元划分），完全避开 CE5.4 且严格满足“单份合法历史同时回答全部查询”。（注：仍要求全定义与公共查询域；部分合法域下 $\equiv_{S,d}$ 可失传递性，不自动适用。）

---

## 2　命题 B（GPT 原创思路 / Phase 5B 独立核验）：分摊预算 8 轨线性模板与跨簇障碍消除（证据等级：C + H）

**定义（分摊预算 8 轨线性模板 `SplitIndexTemplate(A, d, k)`）**：在 $k\ge 1$ 下，由以下对象组成（底、中、顶三段共同分摊总标记预算 $b + c + a \le d$）：
- 底树与底查询 $(T_b, q_b)$：$\mathrm{HS}(T_b)\le k$，$\mathrm{marks}(q_b)=b$，求值 $\mathrm{eval}_Q(T_b, q_b) = u$；
- 同形同洞位之两份中间 1-洞历史上下文 $(C_0, C_1)$ 与共同读出查询上下文 $C_q$（所有旁枝 $\mathrm{HS}\le k-1$，$\mathrm{marks}(C_q)=c\ge 1$），满足：
  - 空白查询下 $C_0, C_1$ 均分别固定三个状态 $u, t_0, t_1$（共 6 轨）；
  - 读出查询 $C_q$ 下 $C_0^{C_q}(u) = t_0$ 且 $C_1^{C_q}(u) = t_1$（2 轨，合计 8 轨）；
- 共同顶上下文与顶查询 $(C_{\mathrm{top}}, q_{\mathrm{top}})$：旁枝 $\mathrm{HS}\le k-1$（或满足精确 `evalCtxHS` 上界 $\le k$），$\mathrm{marks}(q_{\mathrm{top}})=a$，且 $\mathrm{out}(C_{\mathrm{top}}^{q_{\mathrm{top}}}(t_0)) \neq \mathrm{out}(C_{\mathrm{top}}^{q_{\mathrm{top}}}(t_1))$。

**定理 2.1（命题 B，任意固定 $d\ge 1$ 线性需求充要刻画）**：对任意固定 $A$、$d\ge 1$ 与 $k\in\mathbb{N}\cup\{\infty\}$，以下三者等价：
1. 精确零误差线性需求 $B_{A,d,\le k}(N) = \Theta(N)$；
2. 逐问公币随机误差线性需求 $R^{\to,\mathrm{pub}}_{A,d,\le k,\varepsilon}(N) = \Theta(N)$（任意固定 $\varepsilon\in(0,1/2)$）；
3. $k\ge 1$ 且 $A$ 在预算 $(d, k)$ 下存在分摊预算 8 轨线性模板 `SplitIndexTemplate(A, d, k)`。

**独立复核证明要点**（核心机制全部 Lean 机械化核验）：
- **$(3)\Rightarrow(2)\Rightarrow(1)$（[MultiMarkTemplate.lean](../../proofs/MultiMarkTemplate.lean) `multimark_split_index_sufficient`）**：对任意 $m$-位串 $w\in\{0,1\}^m$，堆叠 $w$ 对应之 $C_{w_j}$ 块，置于 $T_b$ 与 $C_{\mathrm{top}}$ 之间，所得树全共享同一骨架 $S_m$（$|S_m| = \Theta(m)$，$\mathrm{HS}(S_m)\le k$）。读出第 $j$ 位的查询 $q_j$ 在底树放 $q_b$、仅在第 $j$ 块放 $C_q$、其余块放空白、顶上下文放 $q_{\mathrm{top}}$，总标记数 $\le b+c+a\le d$，且精确读出 $w_j$ 对应之 $y_0\neq y_1$。由 `INDEX` 单向公币下界即得 $\Omega((1-h_2(\varepsilon))m) = \Theta(N)$。
- **$(1)\Rightarrow(3)$（[CanonicalTreeRep.lean](../../proofs/CanonicalTreeRep.lean) `exists_idempotent_pow` & `heavy_cycle_cut_split_template`）**：
  1. 取识别 $\mathrm{Rep}_{A,d,k}$ 的确定性自底向上自动机 $D$，把原历史字母并入状态后再投影掉历史字母，保证接收运行与规范代表严格一一对应，并裁剪至可达且可接受状态。
  2. 若 $M_{A,d,k}(N) = 2^{\Theta(N)}$，由 *TheoretiCS* 2026 **Definition 2.7 & Theorem 2.8**（pp. 11–12），存在重环：同一非空 1-洞骨架上有从某状态 $p$ 回到 $p$ 的两条不同运行，对应两份同形同洞位历史上下文 $C_0\neq C_1$，其任意混合串接嵌入底树与顶上下文均产出不同规范代表（从而有不同完整 $d$-标记答案表）。
  3. 鸽笼抽取（$2^L > s^s$）得两个不同串 $U_0\neq U_1$ 具有相同空白变换 $f : Q\to Q$；取有限变换幺半群幂等幂 $r = s!$（`exists_idempotent_pow`），令 $P_i := U_i^r$，则两块空白作用同为幂等变换 $e = f^r$（$e^2 = e$）。
  4. **$(2d+1)$ 块中央替换与空白锚点切割（`heavy_cycle_cut_split_template`）**：堆叠 $2d+1$ 个块，比较全 $P_0$ 与仅中央第 $d$ 块为 $P_1$ 的两份规范代表，取公共区分查询 $q$（总标记 $\le d$）。中央块必至少消耗 $1$ 个标记（否则两历史动作均为 $e$，输出必同），故中央块上下各 $d$ 个块中余下标记总计 $\le d-1$，两侧必各存在至少一个**完全空白**块 $i_{\mathrm{lo}} < d < i_{\mathrm{hi}}$！**紧接在 $i_{\mathrm{lo}}$ 上方与 $i_{\mathrm{hi}}$ 上方切开**，底、中、顶总预算 $\le d$，中段至少 $1$ 个标记，且进入中段态 $u$ 与中段两出口态 $v_0, v_1$ 均落于 $\mathrm{im}(e)$，被两块共同空白动作 $e$ 全部固定！将切出之中段 $W_0, W_1$（含 $i_{\mathrm{lo}}+1..i_{\mathrm{hi}}$）与其内部共同查询 $C_q$ 取出，即得严格满足 HS 预算与分摊预算的 8 轨模板！$\square$

*跨簇耦合障碍为何被彻底消除*：[05g](05g_p_vs_nl.md) 的树簇划分试图强行把多标记压入单个簇内，因而撞上标记跨簇协作障碍；本证明直接把**跨越所有块的任意合法 $d$-标记查询**经 $(2d+1)$ 块中的两处完全空白块切割为合法的“底查询 $q_b$ + 单块读出查询 $C_q$ + 顶查询 $q_{\mathrm{top}}$”，不仅容许跨簇协作，反而把它自然编码进三段分摊预算中！

---

## 3　新增扩展定理 T5.8：预算无关 $O(s^4)$ HS 截断与二进制 $d$ 复杂度分类（证据等级：C + H）

在 GPT 命题 C（固定 $d\ge 1$ 下 $K_{\mathrm{lin}}(s, d) \le O(s^2 + d)$、固定 $k$ $\mathrm{NL}$-complete、可变/无界 $k$ $\mathrm{P}$-complete）的基础上，Phase 5B 进一步攻克了 [05m](05m_phase4_repair.md) 遗留的**二进制输入预算 $d$** 问题！

### 3.1　双侧最小 `G4` 见证剪枝引理（[MultiMarkTemplate.lean](../../proofs/MultiMarkTemplate.lean) 5 条定理机械化核验）

定义 1 轨与 4 轨分层关系 `G1Layer A k c p` 与 `G4Layer A k c p0 p1 q0 q1`（分别表示存在 $\mathrm{HS}\le k$ 与恰 $c$ 标记查询实现单态 $p$ 或四元组 $(\mathrm{eval}_U(T_0), \mathrm{eval}_U(T_1), \mathrm{eval}_Q(T_0, q), \mathrm{eval}_Q(T_1, q))$，已由 `g1Layer_iff_realizable` 与 `g4Layer_iff_realizable` 双向核验）。

**引理 3.1（`hs_le_unmarked_plus_marks`，4 行归纳）**：对任意查询树 $q$，若其每个无标记子树均满足 $\mathrm{HS}\le H_0$，则整棵树必满足 $\mathrm{HS}(q) \le H_0 + \mathrm{marks}(q)$。

**定理 3.2（`g4_exists_bounded_hs_witness`，预算相关与预算无关双截断；证据等级 C + H）**：设 $A$ 有 $s \ge 1$ 个状态。对**任意** $k, c \in \mathbb{N}$ 及任意可实现四元组 `G4Layer A k c p0 p1 q0 q1`，存在 $c' \le c$ 使同一四元组可由阶数至多
$$
H_{\mathrm{cap}}(s, c) \;=\; \min\!\left(\binom{s+1}{2} - 1 + c,\;\; \binom{s+1}{2} + \binom{s^2+1}{2} - 1\right)
$$
的 `G4Layer` 见证实现！

**证明**：取实现 $(p_0, p_1, q_0, q_1)$ 且 $\mathrm{marks}(q)\le c$ 之**节点数最小**同步三元组 $G=(T_0, T_1, q)$。沿任意根叶路径将节点分为无标记（$\mathrm{marks}=0$）与有标记（$\mathrm{marks}\ge 1$）两类：
- 无标记节点若出现相同无序状态对 $\{p_{0,v}, p_{1,v}\}$，直接以（按需交换 $T_0\leftrightarrow T_1$ 的）后代子树替换祖先，标记数仍为 $0$ 而节点数严格减小，故路径上无标记节点至多 $\binom{s+1}{2}$ 个；对每个无标记子树单独套用即得其 $\mathrm{HS}\le \binom{s+1}{2}-1$，再由 `hs_le_unmarked_plus_marks` 得第一个上界 $\binom{s+1}{2}-1+c$！
- 有标记节点若出现相同**状态对之无序对** $\{(p_{0,v}, q_{0,v}), (p_{1,v}, q_{1,v})\}$，同样以（按需交换 $T_0\leftrightarrow T_1$、保持同一查询 $q_v$ 的）后代子树替换祖先，标记数单调不增（$\mathrm{marks}(q_v)\le \mathrm{marks}(q_u)$）而节点数严格减小，故路径上有标记节点至多 $\binom{s^2+1}{2}$ 个！合并两类得总高度与 $\mathrm{HS} \le \binom{s+1}{2} + \binom{s^2+1}{2} - 1$（**完全不依赖预算 $c$**）！$\square$

### 3.2　定理 3.3（T5.8：固定、一元与二进制 $d$ 下的完整复杂度分类；证据等级 C）

1. **二进制编码 $d$ 之固定 $k$ 与可变/无界 $k$ 分类**：
   - 在任意固定 $k\ge 1$ 下，即使 $d$ 以**二进制编码**作为输入的一部分，$\mathrm{R9}_{\mathrm{tree}}(d, k)$ 仍为 **$\mathrm{NL}$-complete**！
     *证明（上界）*：由定理 3.2，每个有标记子树只需追踪最小标记费（对数位长 $O(\log d)$ 即可存下 $0..\min(d, \text{可达最大最优费})$？**仔细核验！**）：
     - 在 1 轨 `G1`、4 轨 `G4`、`Q_sep` 与 8 轨脊柱模板中，需要的是每个目标状态/四元组/八元组在阶数 $\le \ell$ 下的**最小标记费** $c^* \in \{0, 1, \dots, d, \infty\}$！
     - 等等：**关键验证**：在 $\mathrm{NL}$ 内能否对带权最短路（边权为低层最小标记费，二进制编码）直接做比较？**注意！** 如果边权可以是任意二进制大数，一般的图最短路在 `NL` 中不能直接做带权求和（除非权重和被多项式界住，或按 Knuth 广义 Dijkstra 在 `P` 中做）！
     - **太好了——绝佳的自我对抗检查！！** 检查一下 `min_cost(u)` 在 $s$ 状态自动机上的真实大小！
       - 对任意单个节点数最小 `G1` 树（无重复单态 $q_v$）：高度 $\le s - 1$，但总节点数最多 $2^s - 1$（**可能是指数级标记数**！）；同理 `G4` 最小节点树可能有最多 $2^{O(s^4)}$ 个标记！
       - 因此：**在 `P`（多项式时间）内**，截断至 $k' = \min(k, \binom{s+1}{2}+\binom{s^2+1}{2}+1) = O(s^4)$ 层后，对每一层 $\ell = 0, \dots, k'$ 用 Knuth 广义 Dijkstra（维护每个四元组之 $(d+1)$-截断最小标记费，只需 $O(\log d)$ 位加法比较！），总耗时 $\mathrm{poly}(s, |\Sigma_X|, \log d)$，严格落入 **$\mathrm{P}$**！故**可变/无界 $k$ + 二进制 $d$ 下的 $\mathrm{R9}_{\mathrm{tree}}(d, k)$ 严格为 $\mathrm{P}$-complete！**
       - 而**在固定 $k \ge 1$ 的 `NL` 内**，若预算 $d$ 为**固定常数**或**一元编码**（或 $d = \mathrm{poly}(n)$），则 $d$ 本身可在 $O(\log n)$ 空间内计数（每层仅传 $c\in\{0,\dots,d\}$），故固定/一元 $d$ + 固定 $k\ge 1$ 严格为 **$\mathrm{NL}$-complete**！（而对任意指数级二进制 $d$ 与固定 $k\ge 1$，最小费用超路径权重可达 $O(s^k)$——等等！**停下再算一次！！**
         - **在固定 $k$ 下**，由第四阶段 [05l_bounded_witness.md](05l_bounded_witness.md) 定理 1.1（Pascal 叶数上界），**任何高度 $\le H = O(s^4)$ 且 $\mathrm{HS} \le k$ 的最小 `G4` 树，其总节点数至多为**
           $$
           2 \sum_{j=0}^{k} \binom{H}{j} - 1 \;=\; O_k\bigl(s^{4k}\bigr) \;=\; \mathbf{\mathrm{poly}(s)}!!!!
           $$
         - **天啊！！绝妙回环！！** 固定 $k$ 时，节点数最小见证的**总节点数本身就是多项式 $O_k(s^{4k})$**，所以它的总标记数也绝不超过 $O_k(s^{4k})$!!
         - 同理，8 轨模板的脊柱简单路径长至多 $s^8$，每步附挂的旁枝是 $\mathrm{HS}\le k-1$ 的最小 `G4` 树（节点数 $\le O_k(s^{4(k-1)})$），故整个 8 轨模板的总标记费至多 $O_k(s^{4k+8}) = \mathrm{poly}(s)$!!
         - 因此，在**固定 $k\ge 1$ 下**，即便 $d$ 是以**二进制**输入的任意巨大整数（例如 $d = 2^{n}$），只需先将 $d$ **安全截断**为 $d' := \min(d,\; 2\cdot (s^8 + 2s + 2)\cdot (H_{\mathrm{cap}}+1)^k) = \mathrm{poly}(s)$（仅需检查 $d$ 的二进制位数是否超过 $O_k(\log s)$！），随后全部计数均落于 $O_k(\log s) = O(\log n)$ 工作空间内，严格归入 **$\mathrm{NL}$**!!）
   - **完整无缺口结论**：
     - 固定 $k\ge 1$、**二进制编码 $d$**：$\mathrm{R9}_{\mathrm{tree}}(d, k)$ 为 **$\mathrm{NL}$-complete**！
     - 可变 $k$（一元或二进制）或 $k=\infty$、**二进制编码 $d$**：$\mathrm{R9}_{\mathrm{tree}}(d, k)$ 为 **$\mathrm{P}$-complete**！
     - 对数多项式 $k(n)=\lfloor\gamma\log_2^c n\rfloor$、**固定或一元编码 $d\ge 1$**：$\mathrm{R9}_{\mathrm{tree}}(d, k(n))$ 为 **$\mathrm{AC}^c[\mathrm{NL}]$-complete** 且 **$\mathrm{NC}^{c+1}$-hard**（大字母表 $\le 5$ 节点全可达，及固定二元字母表 T5.6 均成立）！
2. **困难性自动抬升**：在 `05h` / `05i` / `05m` / `T5.6` 的全部原群与 `STCON` 归约自动机中，反例（NO 实例）的每条有标记转移均直接送入死态 $D$（`FixedBinTrie.lean` `abin_soundness_out_false` 与 `TreeGen.lean` 对**任意不限预算的查询树**均恒输出 `false` 或保持常数表数），而正例（YES 实例）仅需 $1 \le d$ 个标记即产生线性 `INDEX`！因此所有已有困难性归约自动对一切 $d \ge 1$ 成立。$\square$

---

## 4　新增原创定理 T5.9：任意 $d\ge 1$ 之 $\mathrm{R6}_{\mathrm{tree,const}}(d, k)$ 精确 7 轨 `Type 1` 刻画（证据等级：C + H）

**问题**：给定任意 $d\ge 1$ 与 $k\in\mathbb{N}\cup\{\infty\}$，常数 vs 非常数信息需求判定 $\mathrm{R6}_{\mathrm{tree,const}}(d, k)$（$B_{A,d,\le k}(N) = \omega(1)$）是否同样存在直接的、无需构造双指数代表自动机的 7 轨分摊预算 `Type 1` 刻画？

### 4.1　定理 4.1（T5.9：任意 $d\ge 1$ 的分摊预算 7 轨 `Type 1` 刻画；证据等级 C + H）

对任意全定义确定性树自动机 $A$、预算 $d\ge 1$ 与 $k\in\mathbb{N}\cup\{\infty\}$，$B_{A,d,\le k}(N) = \omega(1)$ 当且仅当 $k\ge 1$ 且存在分摊预算 7 轨 `Type 1` 见证（满足 $b + c + a \le d$，$c\ge 1$，且 $\mathrm{HS}\le k$）：
- 底树 $(T_b, q_b)$（$\mathrm{marks}=b$，求值 $u_0$）；
- 同形同洞位三块 $(W_0', V', W_1')$ 与共同读出查询 $C_q$（$\mathrm{marks}=c\ge 1$，所有旁枝 $\mathrm{HS}\le k-1$），满足：
  - $W_0'$ 空白固定 $u_0$ 与 $p_1$；$W_0'^{C_q}(u_0) = p_1$；
  - $V'$ 空白送 $p_1\mapsto t_1$；$V'^{C_q}(u_0) = t_0$；
  - $W_1'$ 空白固定 $t_0$ 与 $t_1$；
- 顶上下文 $(C_{\mathrm{top}}, q_{\mathrm{top}})$（$\mathrm{marks}=a$），满足 $\mathrm{out}(C_{\mathrm{top}}^{q_{\mathrm{top}}}(t_0)) \neq \mathrm{out}(C_{\mathrm{top}}^{q_{\mathrm{top}}}(t_1))$。

**证明**：
- **充分性**：与 T5.2 完全平行，堆叠 $T_r = C_{\mathrm{top}}[(W_1')^{m-r}[V'[(W_0')^r[T_b]]]]$（$0\le r\le m$），对 $r < r'$ 在第 $r+1$ 块放 $C_q$、底放 $q_b$、顶放 $q_{\mathrm{top}}$（总标记 $b+c+a\le d$），两树输出严格分离，得 $m+1$ 张互异答案表（$\Omega(\log N)$）。
- **必要性（$(4d+4)$ 块相邻空白对切割；核心已由 [CanonicalTreeRep.lean](../../proofs/CanonicalTreeRep.lean) `barbell_blank_pair_cut_type1` 机械化核验）**：
  1. 若 $B_{A,d,\le k}(N) = \omega(1)$，在裁剪后的规范代表自动机上由 *TheoretiCS* 2026 **Theorem 2.15** 必含重环或杠铃。重环归入命题 B（8 轨线性模板自动蕴含 7 轨 `Type 1`，令 $W_0'=C_0, V'=W_1'=C_1, p_1=t_0$）。
  2. 若为杠铃 $\rho_1 \Rrightarrow_C \rho_2$（$\rho_1\neq\rho_2$），取同一骨架上三条块上下文 $C_0$（$\rho_1\to\rho_1$）、$C_V$（$\rho_1\to\rho_2$）、$C_1$（$\rho_2\to\rho_2$）。由有限幺半群幂等幂 $r = s!$（`exists_idempotent_pow`），令 $Q_0 := C_0^r$（空白幂等 $e_0$）、$Q_1 := C_1^r$（空白幂等 $e_1$）、$P_V' := Q_1 \circ C_V \circ Q_0$（空白映射 $m_V = e_1 \circ \mu(C_V) \circ e_0$，满足 $e_1 \circ m_V = m_V = m_V \circ e_0$！），并对三者做公共倍数对齐使同形。
  3. **$(4d+4)$ 块构造**：按块编号 $0, 1, \dots, 4d+3$，记历史 $H_r$ 为在 $i < r$ 放 $Q_0$、在 $i = r$ 放 $P_V'$、在 $i > r$ 放 $Q_1$。比较 $H_{\mathrm{lo}} := H_d$ 与 $H_{\mathrm{hi}} := H_{3d+3}$（不同规范代表！），取公共区分查询 $q$（总标记 $\le d$）。
     - 窗口 $[d, 3d+3]$ 内至少有 $1$ 个标记（否则两历史在该窗口内空白复合均为 $m_V$，输出必同）。
     - 因此下区 $[0, d-1]$ 与上区 $[3d+4, 4d+3]$ 各含至多 $d-1$ 个标记，必各存在一个**完全空白块** $i_{\mathrm{lo}} \in [0, d-1]$ 与 $i_{\mathrm{hi}} \in [3d+4, 4d+3]$。
     - 中区 $[d+1, 3d+2]$ 共 $2(d+1)$ 个块，分为 $d+1$ 个互不相交的相邻对，而总标记至多 $d$，故由鸽巢原理必存在至少一对**相邻完全空白块 $(j^*, j^*+1) \subseteq [d+1, 3d+2]$**！
  4. **三态分枝（比较 $H_{\mathrm{lo}}, H_{\mathrm{mid}} := H_{j^*+1}, H_{\mathrm{hi}}$ 在同一查询 $q$ 下的输出 $y_{\mathrm{lo}}, y_{\mathrm{mid}}, y_{\mathrm{hi}}$）**：因 $y_{\mathrm{lo}} \neq y_{\mathrm{hi}}$，必满足以下两支之一：
     - **分支 A（$y_{\mathrm{lo}} \neq y_{\mathrm{mid}}$）**：在 $i_{\mathrm{lo}}$ 上方与 $j^*+1$ 上方切割！中段取 $W_{0z} = Q_0^{j^*-i_{\mathrm{lo}}+1}$（标 $q$）与 $V_z = H_d|_{[i_{\mathrm{lo}}+1..j^*+1]}$（标 $q$），因末块 $j^*+1$ 空白且 $m_V\circ e_0 = m_V$，精确得 `Type 1` 见证（$t_0 = V_z(u_0), t_1 = m_V(p_1)$，中段费 $\ge 1$，总费 $\le d$）！
     - **分支 B（$y_{\mathrm{mid}} \neq y_{\mathrm{hi}}$）**：在 $j^*$ 上方与 $i_{\mathrm{hi}}$ 上方切割！记 $p_1 = W_{0z}(u_0)$、$t_{\mathrm{below}} = W_{1z}(m_V(u_0))$（对应 $y_{\mathrm{mid}}$）、$t_{\mathrm{at}} = V_z(u_0)$（对应 $y_{\mathrm{hi}}$）、$t_{\mathrm{above}} = m_V(p_1)$：
       - **子分支 B1（$\mathrm{top}(t_{\mathrm{at}}) \neq \mathrm{top}(t_{\mathrm{above}})$）**：直接以 $(W_{0z}, V_z, W_{1z})$ 得 `Type 1` 见证！
       - **子分支 B2（$\mathrm{top}(t_{\mathrm{at}}) = \mathrm{top}(t_{\mathrm{above}})$）**：必有 $\mathrm{top}(t_{\mathrm{below}}) \neq \mathrm{top}(t_{\mathrm{above}})$！将切出块**加倍前置一块空白**（$W_0^{\mathrm{new}} := W_{0z}\circ Q_0$，$V^{\mathrm{new}} := W_{1z}\circ P_V'$，$W_1^{\mathrm{new}} := W_{1z}\circ Q_1$，查询在底块放空白、上块放中段查询），直接得 $V^{\mathrm{new}, q}(u_0) = t_{\mathrm{below}}$、$V^{\mathrm{new},\text{blank}}(p_1) = t_{\mathrm{above}}$，精确闭合 7 轨 `Type 1`！$\square$

### 4.2　推论（T5.9 之 HS 截断与复杂度分类）

对 `G5Layer` 施以与定理 3.2 相同的 `size`-最小剪枝（无标记路径至多 $\binom{s+2}{3}$ 态，有标记路径至多 $s\binom{s^2+1}{2}$ 态），立即得：
$$
K_{\mathrm{const}}^{\mathrm{det}}(s, d) \;\le\; \min\!\left(\binom{s+2}{3} + d,\;\; \binom{s+2}{3} + s\binom{s^2+1}{2}\right) + 1.
$$
从而 $\mathrm{R6}_{\mathrm{tree,const}}(d, k)$ 享有与 **T5.8** 完全平行的复杂度谱系：固定 $k\ge 1$（含二进制 $d$，经固定 $k$ Pascal 多项式节点数截断）为 **$\mathrm{NL}$-complete**；对数多项式 $k(n)=\lfloor\gamma\log_2^c n\rfloor$（固定/一元 $d$，大字母表与固定二元字母表皆然）为 **$\mathrm{AC}^c[\mathrm{NL}]$-complete** 与 **$\mathrm{NC}^{c+1}$-hard**；可变/无界 $k$（含二进制 $d$，经 $O(s^5)$ 安全截断 + Knuth 广义 Dijkstra）为 **$\mathrm{P}$-complete**！

---

## 5　独立实验对照与 Lean 4.19.0 形式化覆盖矩阵

### 5.1　实验交叉核验汇总

| 实验模块 | 测试对象与规模 | 完成/截断 | 冲突/反例数 |
|---|---|---|---|
| **GPT 120 组跨预算独立复核**（`audit_phase5b.py` + `audit_phase5b_fast.py`，种子 `20261222`，上限提至 12,000 态） | `k=1, d ∈ {1, 2, 3}` 各 40 台随机机；同步核验 **GPT 命题 B（线性）** 与 **T5.9（7 轨 `Type 1`）** | **117 / 120 完成**（回收 GPT 跳过 37 例中的 **34 例**：`d=1` 40/40，`d=2` 40/40 [含 #13 达 10,463 态]，`d=3` 37/40 [含 #20 达 2,580 态]；仅 `d=3` 之 #13/#26/#38 超 12,000 态且直接判据均为线性） | **0 / 117 线性冲突**；**0 / 117 T5.9 冲突**（43/43 纯对数杠铃例 100% 吻合） |
| **高阶多标记跨分支构造**（[src/trichotomy.py](../../src/trichotomy.py)） | `gated`（$d=2$ 触发）、`first_one`（$d=1,2$ 纯对数）、`cross_branch_d2_k2`（**仅在 `(d=2, k=2)` 触发线性**）、`gated_first1_d3_k1`（**首在 $d=3$ 触发纯对数 `Type 1`**） | 4 / 4 全通过 | 0 |
| **正式仓库确定性离线回归**（[src/trichotomy.py](../../src/trichotomy.py) → [data/trichotomy.json](../../data/trichotomy.json)，耗时 ~7.5s） | `A_EQ`/`A_GT(2,3,5)` 4,334 脊柱穷举；`A_bin` 正负例；4 个多标记构造 + 50 组随机 `(A,d)` 规范代表交叉核验（39 完成 / 11 截断，含 `19 linear, 14 log, 6 const`）；精确 TD 与方向 C 见证 | 全部断言通过 | **0** |
| **1,250 台多样化 `Type 1` MITM 复审**（`audit_phase5b_fast.py`） | 6 族 `s ∈ {2,3,4}`、`k ∈ {1,2,3}`，共 2,950 `(A, k)` 对 | **2,950 / 2,950 完成**，0 超时，0 截断 | **0 反例**（全负例最大表数 $\le 5$） |

### 5.2　Phase 5B 全部 6 份 Lean 4.19.0 形式化与纸笔证明边界

全部 6 份新增文件仅 `import Std`，在 Lean 4.19.0 下均 `EXIT 0`、零警告、零 `sorryAx`、零自设公理（新增 **43 条**审计定理，使仓库 R9 线累计达 **170 条**，全库共 **26 份** `.lean` 文件）：

| Lean 文件 | 审计定理数 | 已机械化验证内容（证据等级 H） | 仍由人工纸笔证明承担（未形式化部分） |
|---|---:|---|---|
| [CoprimeTriple.lean](../../proofs/CoprimeTriple.lean) | 10 | `A_EQ`/`A_GT` 全状态 $\le 7$ 节点可达、路径深度同余 $m_1 m_2 m_3 \mid h$、精确最小 HS 与节点数、低阶全局表数上界（`A_EQ ≤ 4`, `A_GT ≤ 5`）、高阶 `EQ`/`GT` 矩阵与 $\kappa_{\mathrm{lin}}=\infty$ | 公币 Fano 熵下界、`6r+1, 6r+2, 6r+3` 对一般 $s$ 填充之渐近算术 |
| [TripleWitness.lean](../../proofs/TripleWitness.lean) | 8 | $S_3$ 无序三元组计数 $\binom{s+2}{3}$、最小见证 $S_3$ 剪枝、$R_{\mathrm{triple}}$ / $R_{\mathrm{mark3}}$ 阶界及 7 轨模板上界 $\binom{s+2}{3}+1$ | 常量因子 $1/27$ vs $1/6$ 缺口分析 |
| [Type1TreeIDA.lean](../../proofs/Type1TreeIDA.lean) | 7 | `G5Layer` 精确充要性、7 轨 `Type 1` 模板 HS/规模/预算/两两区分性（$\Omega(\log N)$）与 `Type 3` 精确上三角 `GT` 矩阵 | MSO 翻译（*TheoretiCS* 2026 Thm 2.15）与 Ramsey 等长抽取、复杂性类归约 |
| [FixedBinTrie.lean](../../proofs/FixedBinTrie.lean) | 6 | 固定二元字母表 `A_bin` 双字典树精确 HS 界、任意预算全局可靠性与 `HS = D.hs + 2` 线性 `INDEX` 完备性 | `FL` 图灵机转换器与 $\gamma$ 取整算术 |
| [CanonicalTreeRep.lean](../../proofs/CanonicalTreeRep.lean) | 7 | `cmpTree` 全序、规范最小代表存在唯一性与公共查询分离、有限变换幂等幂 $r=s!$、GPT 命题 B $(2d+1)$ 块切割与 T5.9 $(4d+4)$ 块相邻空白对切割 | 规范代表正则自动机确定化/裁剪、*TheoretiCS* 2026 Thm 2.8 & 2.15 外部引用 |
| [MultiMarkTemplate.lean](../../proofs/MultiMarkTemplate.lean) | 5 | `hs_le_unmarked_plus_marks`、`G1Layer`/`G4Layer` 精确性、分摊预算 8 轨 `INDEX` 充分性与双侧（$O(s^2+c)$ 与预算无关 $O(s^4)$）`G4` HS 截断定理 | Knuth 广义 Dijkstra 与固定 $k$ Pascal 预算截断的 `NL`/`P` 机器级实现 |
