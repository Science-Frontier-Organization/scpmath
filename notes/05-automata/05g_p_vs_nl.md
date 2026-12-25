# 独立数学研究报告：R9 与 $\mathrm{P}$ vs $\mathrm{NL}$

**2026-12-21 两阶段归档版（未获外部同行审定）。** 证据边界：定理 1、3、4、5 及定理 2 的复杂度归约与 Ramsey 组装仍为纯文字数学证明；定理 2 中“重置为 0 的贪心簇计数上界”“重置为 1 反例（$k=3, N=7$）”与“活跃簇路径不等式”已在 Lean 4.19.0（[TreePair.lean](../../proofs/TreePair.lean)）中独立机械核验。关于固定 $d\ge 2$ 的二分性与 $\mathrm{P}$ 上界已在本轮修订中降级为猜想。第二阶段同形兼容性 $R_{\mathrm{pair}}$、常数规模可达性下的 $\mathrm{P}$ 完全性与复杂度分解见 [05h_tree_pair.md](05h_tree_pair.md)，统一查新与原创性评估见 [09f_r9_complexity.md](../09-prior-work/09f_r9_complexity.md)。

**研究对象**：`Science-Frontier-Organization/scpmath`（本地快照 `d38fe60`，核心文件 [FINAL_REPORT.md](../../FINAL_REPORT.md)、[RESEARCH_HANDOFF.md](../../RESEARCH_HANDOFF.md)、[05_local_codes.md](05_local_codes.md) 至 [05f_unfinished.md](05f_unfinished.md)、[04_information.md](../01-04-history/04_information.md)、[06_graphs.md](../06-07-interfaces/06_graphs.md)、[07_spectrum.md](../06-07-interfaces/07_spectrum.md)、[09_prior_art.md](../09-prior-work/09_prior_art.md)、[14_openai_math.md](../11-14-methods/14_openai_math.md) 及 Lean 源码 [Local.lean](../../proofs/Local.lean)、[Transport.lean](../../proofs/Transport.lean)、[Hybrid.lean](../../proofs/Hybrid.lean)）。

---

## 0. 核心裁决与总体结论

1. **原有 $\mathrm{NL}$ 完全性证明核验通过且可加强**：经逐行对抗性复核，仓库中 R9 的三类核心显式判定问题——稀疏标记预算 $\mathrm{R9}_{\mathrm{sparse}}$（C5/C10）、多项式候选查询 $\mathrm{R9}_{\mathrm{poly}}$（C5/C10）、全定义稠密随机单向成本 $\mathrm{R9}_{\mathrm{dense}}$（C11）——的 $\mathrm{NL}$ 完全性均严格成立，未发现逻辑漏洞；进一步可加强为与有向可达性 $\mathrm{STCON}$ 在**一阶归约 $\le_{\mathrm{fo}}$（甚至固定二元字母表）下相互等价**（定理 1）。
2. **关于 $\mathrm{R9}$ 是否 $\mathrm{P}$-complete 的精确逻辑状态**：在确定性对数空间多对一归约 $\le_m^L$ 下，因 $\mathrm{R9}$ 为 $\mathrm{NL}$-complete 且 $\mathrm{NL}$ 对 $\le_m^L$ 封闭，故
   $$\mathrm{R9}\text{ 是 }\mathrm{P}\text{-complete} \iff \mathrm{P} = \mathrm{NL}, \qquad \mathrm{R9}\text{ 不是 }\mathrm{P}\text{-complete} \iff \mathrm{P} \neq \mathrm{NL}.$$
   本次研究**未解决一般 $\le_m^L$ 下的 $\mathrm{P}$ vs $\mathrm{NL}$**。需严格区分等价重述与障碍继承：虽然 $\mathrm{R9}_{\mathrm{word}}\equiv_{\mathrm{fo}}\mathrm{STCON}$ 表明一般 $\le_m^L$ 下的非 $\mathrm{P}$-完全性证明即证明 $\mathrm{P}\neq\mathrm{NL}$，但仅凭一阶等价并**不**自动证明所有经典障碍（尤其非一致自然证明与特定预言机模型下的代数化）直接封锁一致 $\mathrm{P}\neq\mathrm{NL}$；具体适用边界见第 4 节路线 D。
3. **实质性新结果**：我们刻画了 R9 演化中“从指数幺半群坍缩至 $\mathrm{NL}$”的精确代数机制，并证明了四组独立新定理：
   - **定理 2（精确 $\mathrm{NL}\to\mathrm{P}$ 相变：树历史 $\mathrm{R9}_{\mathrm{tree}}$ 的二分性与 $\mathrm{P}$-完全性）**：将 R9 从线性词历史推广为二叉树历史（显式全定义确定性自底向上二叉树自动机，固定预算 $d=1$），证明其线性摘要空间仍等价于单洞上下文脊柱模板，但判定复杂度精确跃升为 **$\mathrm{P}$-complete**（在 $\le_m^L$ 与 $\le_{\mathrm{fo}}$ 下）。这把 $\mathrm{P}$ vs $\mathrm{NL}$ 精确压缩为同一 8 轨脊柱搜索前置状态生成的一元结合幺半群与二元非结合原群（magma）之差：$\mathrm{R9}_{\mathrm{tree}}(1) \le_m^L \mathrm{R9}_{\mathrm{word}}(1) \iff \mathrm{P} = \mathrm{NL}$。
   - **定理 3（精确零误差 $\mathrm{R6}_{\mathrm{det,const}}$ 的指数级降阶与 $\mathrm{NL}$ 完全性）**：针对 [04_information.md](../01-04-history/04_information.md) 中用 $2^{O(s^2)}$ 确定化判定的 R6 三分之 $O(1)$ vs $\Omega(\log N)$ 边界，证明其等价于一个 **9 轨锚点可达性条件**，从而是 **$\mathrm{NL}$-complete**。
   - **定理 4（精确零误差线性边界 $\mathrm{R6}_{\mathrm{det}}$ 的 $\mathrm{PSPACE}$ 上界与 Rees 和乐障碍）**：将 [04_information.md](../01-04-history/04_information.md) 中双确定化（$2^{2^{O(s^2)}}$）的精确零误差线性判定降至 **$\mathrm{PSPACE}$**，等价刻画为 $Q^2$ 上 4 字母配对关系 NFA 对 $\{00,01,10,11\}^*\setminus\{00,11\}^*$ 的接受性，并识别出阻碍其直接坍缩为 12 轨 $\mathrm{NL}$ 的极小理想 $K(\mathcal{S})$ Rees 矩阵和乐（holonomy）障碍。
   - **定理 5（两个受限模型下 $\mathrm{R9}_{\mathrm{word}}$ 非 $\mathrm{P}$-complete 的无条件证明）**：证明全定义语法 10 轨模板谓词 $\mathrm{Template}_{\mathrm{R9}}$ 在单调 $\mathrm{NC}$ 归约下无条件非 $\mathrm{P}$-complete（$\mathrm{mNL}\subseteq \mathrm{mNC}^2$ vs Raz–McKenzie 的 $\mathrm{mP}$ 下界），且在无序有限结构的 $\mathrm{FO}(\mathrm{TC}+\mathrm{C})$ 归约下无条件不能接受来自 $\mathrm{R9}_{\mathrm{tree}}(1)$ 或 $\mathrm{GEN}$ 的归约（通过定长纤维子集匹配原群归约与 Etessami–Immerman 的有界度树同构下界）。

---

## 1. 已经严格证明的结果

### 1.1 已有 $\mathrm{NL}$ 完全性证明的独立复核与加强（定理 1）

我们按输入规模 $L$、状态数 $s=|Q|$、边数 $E=|\Delta|$、历史长度 $n$ 与参数编码（固定常数 $d$ vs 二进制 $d$）严格分离口径，对仓库中全部 R9 判定问题逐项复核：

- **$\mathrm{R9}_{\mathrm{sparse}}$（C5/C10，[05b_anchors.md](05b_anchors.md)、[05d_background.md](05d_background.md)）**：
  - *二进制预算 $d$ 的对数空间截断*：外层图顶点数 $s^2$，内层 10 轨带标志图顶点数 $2s^{10}$，任意极小合法见证的标记费至多 $2s^{12}$（C10 进一步收紧至 $2s^{10}+s^8+s^2$）。确定性对数空间可在扫描二进制串 $d$ 时检查是否存在高于 $\lceil\log_2(2s^{12}+1)\rceil$ 的非零位，从而将 $d$ 截断至 $d'=\min(d, 2s^{12})$（占 $O(\log s)$ 位）。$\mathrm{NL}$ 机器只需维护当前外层对 $(s_0,s_1)$、全局剩余预算 $c\in\{0,\dots,d'\}$ 及内联模拟 10 轨区间时的 4 个锚点与 10 个活动坐标与 1 位 `used` 标志，总工作空间 $O(\log s)$。
  - *单值性承诺核验*：在 $\le d$ 预算下存在同输入异答等价于 $G\times G$ 中从 $I\times I$ 到异答终态对的最短 0/1 权路费 $\le \min(d, s^2-1)$，属 $\mathrm{NL}$；由 Immerman–Szelepcsényi 定理（$\mathrm{NL}=\mathrm{coNL}$），联合验证单值性与存在性仍在 $\mathrm{NL}$。
  - *C10 的换锚与每分量单代表边*：在 8 轨背景图 $B$ 的强连通分量 $K$ 内，任意对角路径 $\Delta u\to\Delta v$ 取 $Z=P$（同步跟踪第 1、6 轨），$\Delta w\to\Delta u$ 取 $Z=R$（同步跟踪第 3、8 轨），在稀疏模式下 $P=R=\cdot$ 零费且不破坏 `used` 标志；外层将同块 $u$ 边由 $(X_0,P)$ 导出的 $S_u\to S_v$ 与 $(X_0,R)$ 导出的 $T_v\to T_u$ 零费共同上下文夹住代表边 $S_v\to T_v$，费用严格守恒。
- **$\mathrm{R9}_{\mathrm{poly}}$（多项式候选查询，[05b_anchors.md](05b_anchors.md) §1 与 [paths.py](../../src/paths.py)）**：
  - *非确定投影机判据复核*：对裁剪后的 $(a,q)$ 投影机，若同 SCC 内有同起止、同 $a$、异 $q$ 的两路，接任一共同回边即得同 $a$ 异 $q$ 等长双环，产生 $2^{\Omega(|a|)}$ 个候选 $q$；反之若无双环，则 SCC 内 $(u,v,a)$ 唯一决定 $q$，故跨分量边及端点构成的常数个稀疏标记 $z$ 唯一决定 $q$（允许原机非确定且不同路径实现同一 $q$）。
  - *三副本恢复共同 $(L,Z,R)$ 复核*：在验证机 $\tilde{G}$ 上将 C5 稀疏模板的每一区间展开为 3 副本并在中副本放 $Z_{\mathrm{sparse}}$；对任意 $(j_1,\beta,j_3)\in\{0,1\}^3$，完整接受运行具有完全相同的 $(a^{(3)}, z^{(2)})$，而验证机保证给定 $(a,z)$ 时原查询 $q$ 唯一，因而三副本的原查询段分别独立于 $(j_1,\beta,j_3)$，给出原机所需的共同 $(L,Z,R)$。该步无漏洞。
- **$\mathrm{R9}_{\mathrm{dense}}$（C11，[05e_dense.md](05e_dense.md)）**：
  - *引理见证与半群分解*：在极小可达确定机变换幺半群 $M$ 中，当 $H=H^2$ 且 $l\in K(m)$ 时，$e=e^2\in H^1 m H^1 \implies e=(ec')m(d'e)$ 且 $l=(u'e)e(ev')$，所有因子严格落在 $H$ 内；对任意 $r\in H$ 由 $H=H^2$ 展开长度 $>|H|+2$ 的乘积并由前缀碰撞得 $r=phq$（$p,h,q\in H, h^2=h$）。由此三段块构造对全部 $j\in\{1,\dots,m\}$（含边界 $j=1,m$）精确给出 $lf(z)r$。
  - *混合擦除协议与 Lean 桥接*：[Hybrid.lean](../../proofs/Hybrid.lean) 形式化的 `telescope` 由 $R(a)=|aH^1|-1$、$S(b)=|H^1 b|-1$ 触发：若 $R(ax)=R(a)$，则 $a=axc$（$c\in H^1$），令 $e=(xc)^\omega\in H$（$c=1$ 时取 $x^\omega$）即有 $a=ae$ 且 $e\in H^1 x H^1$，从而任意后续前缀 $p=axu=aexu\in H^1 e H^1\subseteq K(x)$。单次固定 $(x,a,y)$ 的指纹碰撞并集界仅对 $O(N)$ 个短段与环境对求和，未对指数个查询求和，误差界严格成立。
  - *非极小/非确定机 10 轨必要性与单侧闭合*：由关系对 $(E,J)$ 的共同幂等化与广义双侧 `anchors`（对左右不同幂等关系 $E,J$ 同样成立，左用 $E$ 迭代、右用 $J^T$ 迭代），10 轨（确定机 8 轨）必要充分。进一步注意到新结构事实：**C11 的合法锚点集 `begin` 在背景图对角点中必为若干完整强连通分量之并**（因同 SCC 内 $\Delta u\to\Delta v$ 沿 $(X_0,P_0)$ 传递前文可达性，$\Delta v\to\Delta u$ 沿 $(X_0,R_0)$ 传递后文可分性），从而 [densecheck.py](../../src/densecheck.py) 的单侧闭合与去重不漏任何见证。

**定理 1（一阶等价与固定二元字母表加强）**：设 $\mathrm{R9}_{\mathrm{sparse}}(d)$（固定 $d\ge 1$）、$\mathrm{R9}_{\exists d}$（存在某常数 $d$）、$\mathrm{R9}_{\mathrm{poly}}$ 及确定性全定义 $\mathrm{R9}_{\mathrm{dense}}$ 均以显式转移表输入。则它们全部满足 $\mathrm{R9} \equiv_{\mathrm{fo}} \mathrm{STCON}$（在有序结构上的一阶多对一归约，严格强于 $\le_m^L$），且 $\mathrm{NL}$ 困难性在固定二元字母表 $\Sigma_X=\{0,1\}$、$\Sigma_A=\{*\}$、$\Sigma_Y=\{\cdot,?\}$ 及二元输出下依然成立。

**证明**：
- *$\mathrm{STCON} \le_{\mathrm{fo}} \mathrm{R9}$（固定二元字母表）*：给定有向图 $G=(V,E)$ 与 $(u_0,u_1)$，设 $k=\lceil\log_2 |V|\rceil$。对每个顶点 $v\in V$ 构造深度 $k$ 的满二叉树（共 $O(|V|^2)$ 状态），在树根读 `0` 且 $v=u_1$ 时跳转至 `WAIT`，读 `0` 且 $v\neq u_1$ 跳转至死态 `DEAD`；读 `1` 后用 $k$ 位二进制读出目标点 $w\in V$，若 $(v,w)\in E$ 跳转至 $w$ 否则至 `DEAD`。上述全部状态读 `?` 均进 `DEAD`。在 `WAIT` 上，$(0,\cdot),(1,\cdot)\mapsto \mathrm{WAIT}$，$(0,?)\mapsto \mathrm{ANS}_0$，$(1,?)\mapsto \mathrm{ANS}_1$；`ANS_b` 上读 $\cdot$ 自环、读 `?` 进 `DEAD`；仅 $\mathrm{out}(\mathrm{ANS}_1)=1$，余输出 $0$。该确定性全定义机规模 $O(|V|^2)$，由一阶公式直接定义；$u_0\to^* u_1$ 时 `WAIT` 可达且提供单标记 INDEX，不可达时恒输出 $0$。若需 $\mathrm{R9}_{\mathrm{poly}}$，将第二次 `?` 改为无转移即可保持每个 $n$ 至多 $n+1$ 个合法查询。
- *$\mathrm{R9} \le_{\mathrm{fo}} \mathrm{STCON}$*：以确定性 $\mathrm{R9}_{\mathrm{dense}}$ 为例，对每个三元组 $(s,t_0,t_1)\in Q^3$ 构造不相交的 3 段串联子图（单轨 $q_0\to^* s$，双轨 $(t_0,t_1)\to^* \mathrm{Diff}$，8 轨非空路 $(\Delta,s,s,0)\to^* (\Delta,t_0,t_1,1)$），将前段终点直连后段起点，加统一源汇，总顶点数 $O(s^{11})$，边关系无量词一阶可定义；前缀式与后缀式取并即可。$\mathrm{R9}_{\mathrm{sparse}}(d)$（固定 $d$ 且单值承诺下）类似，按剩余预算 $c\in\{0,\dots,d\}$ 复制 $d+1$ 层外层节点，对每对 $(S,T,c)$ 并联 10 轨内层子图并按单步标记费降层，总顶点数 $O(d s^{14})$，边关系一阶可定义。（若同时在无承诺下核验单值性，因非单值性为 $\mathrm{STCON}$ 实例，按 Immerman–Szelepcsényi 在有序结构上仍 $\le_{\mathrm{fo}} \mathrm{STCON}$。）$\square$

---

### 1.2 树历史 R9 的精确二分性与 $\mathrm{P}$-完全性（定理 2）

**定义（$\mathrm{R9}_{\mathrm{tree}}(d)$）**：给定显式**全定义确定性自底向上二叉树自动机** $A=(Q,\Sigma_X,\Sigma_Y,\cdot,\delta_{\mathrm{leaf}},\delta_{\mathrm{int}},\mathrm{out})$，其中历史为带叶/内点标记 $x:V(S)\to\Sigma_X$ 的有限满二叉树 $(S,x)$（大小 $|S|=N$ 节点），查询 $q:V(S)\to\Sigma_Y$ 在同一骨架 $S$ 上至多有 $d$ 处非空白标记（此处先固定 $d=1$，$\Sigma_Y=\{\cdot,?\}$）。自底向上求值：叶 $v$ 得 $\delta_{\mathrm{leaf}}(x(v),q(v))$，内点 $v$（左右子为 $l,r$）得 $\delta_{\mathrm{int}}(\mathrm{val}(l),\mathrm{val}(r),x(v),q(v))$，根输出 $\mathrm{out}(\mathrm{val}(\mathrm{root}))$。解码器获知骨架 $S$ 与查询 $q$（同词模型中获知长度 $n$ 与 $q$），$B_\le(N)$ 与 $B_\varepsilon^\le(N)$ 分别为 $|S|\le N$ 的最坏确定性零误差与公币逐问固定误差 $\varepsilon\in(0,1/2)$ 离线摘要位数。

**定义（同形单洞上下文脊柱模板）**：一对具有相同树骨架（含唯一洞叶 $\square$）的 1-洞树上下文 $(W_0[\square], W_1[\square])$，配一含单处 `?` 的查询标号 $Z$，以及锚点 $(s,t_0,t_1)\in Q^3$，满足：
1. $s\in Q_{\mathrm{reach}}$（存在无标记二叉树求值到 $s$）；
2. $(t_0,t_1)\in Q_{\mathrm{sep}}$（存在公共无标记 1-洞顶上下文 $C_{\mathrm{top}}[\square]$ 使 $\mathrm{out}(C_{\mathrm{top}}[t_0])\neq \mathrm{out}(C_{\mathrm{top}}[t_1])$）；
3. 无标记自环：$W_j[s]=s$ 且 $W_j[t_b]=t_b$（对所有 $j,b\in\{0,1\}$）；
4. 标记读出：$W_b^Z[s]=t_b$（对 $b\in\{0,1\}$）。

**定理 2（$\mathrm{R9}_{\mathrm{tree}}(1)$ 二分性与 $\mathrm{P}$-完全性）**：对任意显式全定义确定性自底向上二叉树自动机 $A$（固定预算 $d=1$）：
1. **结构二分性**：以下三项等价：
   - (i) 存在同形单洞上下文脊柱模板 $(s,t_0,t_1,W_0[\square],W_1[\square])$；
   - (ii) $B_\le(N)=\Theta(N)$；
   - (iii) 对任意固定 $0<\varepsilon<1/2$，$B_\varepsilon^\le(N)=\Theta(N)$。
2. **精确复杂度**：判定 $\mathrm{R9}_{\mathrm{tree}}(1)$ 在 $\le_m^L$ 与 $\le_{\mathrm{fo}}$ 下均为 **$\mathrm{P}$-complete**（即使限于固定二元字母表）。
3. **$\mathrm{P}$ vs $\mathrm{NL}$ 等价归约**：$\mathrm{R9}_{\mathrm{tree}}(1) \le_m^L \mathrm{R9}_{\mathrm{word}}(1) \iff \mathrm{P}=\mathrm{NL}$。

**完整证明**：

**(1) 充分性（(i) $\implies$ (iii) $\implies$ (ii)）**：取底树 $T_{\mathrm{bot}}$（求值 $s$）与顶上下文 $C_{\mathrm{top}}$（区分 $t_0,t_1$），固定大小分别为 $c_1,c_2$，$W_0,W_1$ 共同大小为 $c\ge 1$。对任意 $m\ge 1$ 及 $b=(b_1,\dots,b_m)\in\{0,1\}^m$，令
$$T(b) = C_{\mathrm{top}}\big[W_{b_m}[\cdots W_{b_2}[W_{b_1}[T_{\mathrm{bot}}]]\cdots]\big].$$
全部 $2^m$ 棵树共有同一骨架，节点总数 $c_1+c_2+cm=O(m)$。查询 $q^{(j)}$ 仅在第 $j$ 层块放 $Z$、其余放 $\cdot$。由自环与读出条件，根输出精确依赖于 $b_j$ 且两值相异。由单向 INDEX 的标准二元熵界，$B_\varepsilon^\le(N)\ge m(1-h_2(\varepsilon))=\Omega(N)$；直接存储整棵历史树给出 $O(N)$ 上界。

**(2) 必要性（(ii) $\implies$ (i)）**：设 $B_\le(N)=\Theta(N)$，故存在常数 $\epsilon>0$ 与无穷多棵二叉树骨架 $S_N$（取充分大的 $|S_N|=N\ge k$，$N\to\infty$），使得在 $S_N$ 上存在至少 $2^{\epsilon N}$ 张互不相同的单标记答案表 $f_x:(V(S_N)\cup\{\bot\})\to\Gamma$（包含无标记查询 $\bot$，尤其输出字母表满足 $|\Gamma|\ge 2$）。令 $|Q|=s\ge 1$，取常数簇参数
$$k = \left\lceil \frac{12s\log_2 s + 6\log_2 |\Sigma_X| + 2}{\epsilon} \right\rceil + 2.$$
- *第一步（二叉树顶树簇划分——重置为 0 修正版）*：注：原初稿在步骤 1 中将标记后的剩余子树大小“重置为 1”，这会导致 $k=3, N=7$ 的完美二叉树产生 $3$ 个标记，超过声称的 $N/k=7/3$（该反例已在 [TreePair.lean](../../proofs/TreePair.lean) `reset1_counterexample` 中机械验证；重置为 1 时上界仅能写为 $(N-1)/(k-1)$）。现改为**重置为 0**，严格重算全部常数如下（取 $N\ge k$）：
  1. 自底向上贪心累计未标记子树大小：叶节点返回 $(m,r)=(0,1)$；内点令 $w=1+r(l)+r(r)$，若 $w\ge k$ 则将当前点加入 $B_1$ 并返回 $(m(l)+m(r)+1,0)$，否则返回 $(m(l)+m(r),w)$。由结构归纳（对一切 $k\ge 2$，已在 [TreePair.lean](../../proofs/TreePair.lean) `greedyMark0_bound` 中验证）得 $k\cdot m(u)+r(u)\le |T_u|$ 且 $r(u)\le k-1$。故 $|B_1|\le \lfloor N/k\rfloor$，且因 $N\ge k$ 必有 $|B_1|\ge 1$。
  2. 将 $B_1$ 对最近公共祖先（LCA）取闭包并加入根节点得 $B_2$。非空有限集合的 LCA 闭包规模至多 $2|B_1|-1$（每个新增点对应压缩树的一个分叉内点，至多 $|B_1|-1$ 个），加入根节点后至多再增 $1$，故 $|B_2|\le 2|B_1|\le 2N/k$。
  3. 对 $B_2$ 中每对相邻边界点 $b_2<b_1$（路径内部不含 $B_2$ 中点），沿路径自底向上扫描其内部点 $v$，将 $v$ 及其挂接的非 $B_2$ 旁枝子树视作互不相交的顶点集合 $U_{b_2,b_1}\subseteq V(S_N)\setminus B_2$；每个挂接旁枝不含 $B_1$ 点，故大小 $\le k-1$。维护累计权重 `acc` 初值 `0`，每步置 $w=\mathrm{acc}+1+|\text{旁枝}|$，若 $w\ge k$ 则将 $v$ 加入 $B_3$ 并重置 `acc := 0`，否则置 `acc := w`。每次补标消耗 $U_{b_2,b_1}$ 中至少 $k$ 个互异顶点，且不同路径的 $U_{b_2,b_1}$ 两两不相交，补标亦不产生新 LCA，故 $|B_3|\le \lfloor (N-|B_2|)/k\rfloor \le N/k$。
  最终令 $B=B_2\cup B_3$，有 $|B|\le 3N/k$。删去 $B$ 后剩余连通块分成两类边不交簇：0-洞簇（挂接于单个边界点之下的子树）和 1-洞簇（位于相邻边界点 $b_2<b_1$ 之间的单洞上下文）。每簇均不含 $B_1$ 点且终止时累计权重 $<k$，故**每簇大小均 $\le k-1$**。因每个簇的根均是某个边界点 $b\in B$ 的互异子节点（二叉树每点至多 2 子），**簇总数 $M\le 2|B|\le 6N/k$**。
- *第二步（固定边界轮廓与活跃簇下界）*：对每个历史 $x\in\Sigma_X^{V(S_N)}$，定义其边界轮廓 $\pi(x)$ 包含：(a) 每个边界点 $b\in B$ 的历史字母 $x(b)\in\Sigma_X$；(b) 每个 0-洞簇的无标记根状态 $q_x(C)\in Q$；(c) 每个 1-洞簇的无标记 1-洞变换 $\mu_x(C)\in Q^Q$。因 $s\le s^s$（$s\ge 1$），不同轮廓总数至多
  $$|\Sigma_X|^{3N/k}\cdot (s^s)^{6N/k} = 2^{\frac{N}{k}(6s\log_2 s + 3\log_2|\Sigma_X|)} \le 2^{\epsilon N/2}.$$
  由鸽笼原理，存在固定轮廓 $\pi^*$ 与历史子族 $\mathcal{H}\subseteq\Sigma_X^{V(S_N)}$，满足 $|\mathcal{H}|\ge 2^{\epsilon N/2}$、全部 $x\in\mathcal{H}$ 具有互异答案表 $f_x$，且共有 $\pi^*$。
  对任意 $x\in\mathcal{H}$，任意边界点 $b\in B$ 的历史字母、两子无标记状态及外部顶上下文完全由 $\pi^*$ 唯一确定，故无标记根输出以及 `?` 落在 $B$ 上时的输出对所有 $x\in\mathcal{H}$ 恒同；而对每个簇 $C$，其外部环境（洞入口无标记状态与顶上下文变换）对所有 $x\in\mathcal{H}$ 完全相同，故 $f_x|_C$ 仅依赖于 $x|_C$。记活跃簇集 $\mathcal{A}=\{C: |\{f_x|_C:x\in\mathcal{H}\}|\ge 2\}$。对非活跃簇 $f_x|_C$ 在 $\mathcal{H}$ 上恒定，而每簇大小 $\le k-1$，故 $2^{\epsilon N/2}\le |\mathcal{H}|\le (|\Gamma|^{k-1})^{|\mathcal{A}|}$，从而
  $$|\mathcal{A}| \ge \frac{\epsilon N}{2(k-1)\log_2|\Gamma|} = \Omega(N).$$
  对每个活跃簇 $C\in\mathcal{A}$，取 $x^{(0)},x^{(1)}\in\mathcal{H}$ 与节点 $w_C\in C$ 使 $f_{x^{(0)}}(w_C)\neq f_{x^{(1)}}(w_C)$，且二者共有 $\pi^*$（故在 $C$ 上的无标记根状态或 1-洞变换严格相同）。
- *第三步（活跃簇树路径引理——补全证明与修正界）*：以 $B$ 为顶点构造压缩边界有根树 $\mathcal{T}$：每个 $u\in B$ 有左右两个子槽 $s\in\{L,R\}$（若 $u$ 是 $S_N$ 的叶，则两槽均空）。每个非空槽 $s$ 对应一个挂接于 $u$ 下方的 0-洞簇（此时 $a_s=0$）、或一个连向 $B$-子节点 $v_s$ 的 1-洞簇（此时 $a_s=a(v_s)$）、或直接连向 $B$-子节点 $v_s$ 的空边（记 $e_s=0, a_s=a(v_s)$）。记 $e_s\in\{0,1\}$ 为槽 $s$ 上对应簇是否属于 $\mathcal{A}$，则以 $u$ 为根的子树中活跃簇总数为 $a(u)=e_L+e_R+a_L+a_R$，且 $a(\mathrm{root})=|\mathcal{A}|$。
  固定一个底本历史 $x^*\in\mathcal{H}$。对任意 $u\in B$ 及连向 $B$-子节点 $v_s$ 的槽 $s$，定义 1-洞上下文块 $D(u,s)$ 为 $u$ 本身、槽 $s$ 上的 1-洞簇以及另一槽 $1-s$ 的整棵子树（洞 $\square$ 恰好置于 $v_s$ 处，故祖孙路径上不同节点所对应的上下文块顶点集两两严格不交）。每当存在至少一个活跃簇 $C\subseteq D(u,s)$——等价地，满足 $e_L+e_R\ge 1$ **或** $a_{1-s}\ge 1$——即称 $(u,s)$ 为一个**活跃 1-洞上下文段**：取 $C\in\mathcal{A}$ 及其证人 $(x^{(0)},x^{(1)},w_C)$，仅将 $x^*|_C$ 替换为 $x^{(0)}|_C$ 或 $x^{(1)}|_C$ 得 $\tilde{x}^{(0)},\tilde{x}^{(1)}$，由于 $x^{(0)},x^{(1)},x^*$ 同属 $\pi^*$，替换后仍保持 $\pi^*$ 与全部外部环境不变，故截取 $D_r^{(b)}=\tilde{x}^{(b)}|_{D(u,s)}$（$b\in\{0,1\}$）必满足 $\mu(D_r^{(0)})=\mu(D_r^{(1)})=\mu(x^*|_{D(u,s)})$，且在 $x^*$ 中把 $D(u,s)$ 替换为 $D_r^{(0)}$ 与 $D_r^{(1)}$ 并在 $w_C$ 放 `?` 时给出不同根输出。
  记 $L(u)$ 为从 $u$ 出发向后代走的一条路径上所含互不交活跃 1-洞上下文段的最大数目。注：原初稿声称 $L\ge \log_2|\mathcal{A}|$ 在 $|\mathcal{A}|=2$（根下方仅挂两个活跃 0-洞簇、无 $B$-子节点，故 $L=0$）时不成立。严格结构归纳证明：对一切满足 $a(u)\ge 1$ 的 $u\in B$，均有
  $$a(u)+2 \le 4\cdot 2^{L(u)}.$$
  （已在 [TreePair.lean](../../proofs/TreePair.lean) `active_path_bound` 中机械验证。）逐案验证：
  - *情形 1（$a_L=a_R=0$）*：$a(u)=e_L+e_R\le 2$，故 $a(u)+2\le 4\le 4\cdot 2^{L(u)}$。
  - *情形 2（恰好一侧含后代活跃簇，不妨 $a_L\ge 1, a_R=0$）*：若 $e_L+e_R=0$，则 $a(u)=a_L$ 且 $L(u)\ge L(v_L)$，由归纳假设即得；若 $e_L+e_R\ge 1$，则 $(u,L)$ 活跃故 $L(u)\ge L(v_L)+1$，从而 $a(u)+2\le (a_L+2)+2\le 4\cdot 2^{L(v_L)}+2\le 4\cdot 2^{L(v_L)+1}\le 4\cdot 2^{L(u)}$。
  - *情形 3（$a_L\ge 1$ 且 $a_R\ge 1$）*：不妨 $a_L\ge a_R$；因 $a_R\ge 1$，$(u,L)$ 活跃故 $L(u)\ge L(v_L)+1$，从而 $a(u)+2\le 2a_L+4=2(a_L+2)\le 4\cdot 2^{L(v_L)+1}\le 4\cdot 2^{L(u)}$。
  取 $u=\mathrm{root}$ 得 $L:=L(\mathrm{root})\ge \log_2(|\mathcal{A}|+2)-2\ge \log_2|\mathcal{A}|-2=\Omega(\log N)$。将路径上各段间的非活跃间隙并入相邻活跃段（底端与顶端余部并入 $T_{\mathrm{bot}}$ 与 $C_{\mathrm{top}}$），得到自底向上依次串联且无缝衔接的 $L$ 个 1-洞上下文段 $D_1[\square],\dots,D_L[\square]$。
- *第四步（Ramsey 幂等抽取与锚点定位）*：取 $N$ 充分大使得 $L\ge R_{s^s}(4)$（$s^s$ 色 4 团 Ramsey 数，仅依赖 $|Q|$）。对所有 $0\le i<j\le L$ 用组合无标记变换 $\mu(D_{i..j})\in Q^Q$ 染色，得到 $0\le i<j<k<\ell\le L$ 满足
  $$\mu(D_{i..j}) = \mu(D_{j..k}) = \mu(D_{k..\ell}) = e\in Q^Q, \qquad e\circ e = e.$$
  令 $W_0[\square], W_1[\square]$ 分别取整段 $D_{i..\ell}[\square]$，仅在中段 $D_{j..k}$ 的一个活跃段 $D_r$ 分别放入 $D_r^{(0)}, D_r^{(1)}$（其余固定为 $x^*$），$Z$ 在 $w_r$ 放 `?`。设 $u_i$ 之下的固定底树 $T_{\mathrm{bot}}$ 求值为 $q_{\mathrm{bot}}\in Q_{\mathrm{reach}}$，$u_\ell$ 之上的固定顶上下文为 $C_{\mathrm{top}}$。令 $s = e(q_{\mathrm{bot}})$、$t_b = W_b^Z(s)$。因 $e\circ e=e$，有 $s = \mu(D_{i..j})(q_{\mathrm{bot}})\in Q_{\mathrm{reach}}$ 且 $e(s)=s$；又 $W_b^Z = e \circ \nu(D_{j..k}^{(b)},?) \circ e$，故
  $$W_b^Z(s) = e(\nu(D_{j..k}^{(b)},?)(e(q_{\mathrm{bot}}))) = W_b^Z(q_{\mathrm{bot}}), \qquad e(t_b) = t_b.$$
  因在原树中两版本经 $C_{\mathrm{top}}$ 给出不同根输出，故 $(t_0,t_1)\in Q_{\mathrm{sep}}$，且 $W_0,W_1$ 无标记像均为 $e^3=e$，从而满足模板全部 4 项条件。

**(3) $\mathrm{P}$ 上界**：给定显式 $A$，按不动点与 8 轨搜索在多项式时间内判定模板存在性：
1. 计算 $Q_{\mathrm{reach}}\subseteq Q$（自叶集按 $\delta_{\mathrm{int}}(\cdot,\cdot,x,\cdot)$ 闭包的最小不动点，时间 $O(s^2|\Sigma_X|)$）；
2. 计算同形无标记对集合 $R_{\mathrm{pair}} = \{(r_0,r_1)\in Q^2 : \exists\text{ 同形无标记树对 }(T_0,T_1)\text{ 求值为 }(r_0,r_1)\}$（最小不动点，时间 $O(s^4|\Sigma_X|^2)$）；
3. 计算同形单标记四元组集合 $R_{\mathrm{mark}} = \{(r_0,r_1,r'_0,r'_1)\in Q^4 : \exists\text{ 同形 }(T_0,T_1)\text{ 含一处 }?\text{ 得无标记 }(r_0,r_1)\text{ 与有标记 }(r'_0,r'_1)\}$（从叶标记与内点标记出发，结合 $R_{\mathrm{pair}}$ 做最小不动点，时间 $O(s^6|\Sigma_X|^2)$）；
4. 计算 $Q_{\mathrm{sep}}\subseteq Q^2$（从异答对出发沿 $Q_{\mathrm{reach}}$ 逆向可达闭包，时间 $O(s^3|\Sigma_X|)$）；
5. 枚举锚点 $(s,t_0,t_1)\in Q_{\mathrm{reach}}\times Q_{\mathrm{sep}}$（或采用 C10 分量合并），在 $2s^8$ 顶点的 8 轨脊柱图上检查从 $(s,t_0,t_1,s,t_0,t_1,s,s,\mathrm{false})$ 到 $(s,t_0,t_1,s,t_0,t_1,t_0,t_1,\mathrm{true})$ 的可达性：每步沿左洞或右洞选 $(x_0,x_1)\in\Sigma_X^2$，或取 $(r_0,r_1)\in R_{\mathrm{pair}}$ 走无标记步/在脊柱当前点放 `?`，或取 $(r_0,r_1,r'_0,r'_1)\in R_{\mathrm{mark}}$ 将 `?` 置于旁枝子树。总时间 $O(s^{12}|\Sigma_X|^2)$（多项式时间）。

**(4) $\mathrm{P}$ 困难性（$\mathrm{GEN}\le_{\mathrm{fo}}\mathrm{R9}_{\mathrm{tree}}(1)$）**：给定有限原群生成问题 $\mathrm{GEN}$ 实例 $(S,\star,B,t)$（Jones–Laaser 1977，$\le_m^L$ 及 $\le_{\mathrm{fo}}$ 下 $\mathrm{P}$-complete）。设 $B\neq\emptyset$（否则输出恒零自动机）。构造显式全定义确定性二叉树自动机 $A$：
- 状态集 $Q = S \sqcup \{\mathrm{WAIT},\mathrm{ANS}_0,\mathrm{ANS}_1,\mathrm{DEAD}\}$；
- 历史字母表 $\Sigma_X = B\sqcup\{0,1,\mathrm{gen},\mathrm{enter}\}$。若在**有序** $\le_{\mathrm{fo}}$（含 $\mathrm{BIT}$）或 $\le_m^L$ 下要求固定二元字母表 $\{0,1\}$，可将内点标记合并为 $(u,v,0,\cdot)\mapsto u\star v$（原 `gen`）与 $(t,t,1,\cdot)\mapsto\mathrm{WAIT}$（原 `enter`），以单叶态 $L_0$ 服务 $(\mathrm{WAIT},L_0,x)$（$x\in\{0,1\}$），并用深度 $\lceil\log_2(|B|+1)\rceil$ 的左梳二进制字典树（增设 $O(|B|)$ 个中间态）生成各 $b\in B$；而在定理 5(2) 所用的**无序** $\le_{\mathrm{fo}}$ 中，则直接保留上述无序字母表 $\Sigma_X = B\sqcup\{0,1,\mathrm{gen},\mathrm{enter}\}$；
- 转移：叶 $(b,\cdot)\mapsto b$（$b\in B$）；内点 $(u,v,\mathrm{gen},\cdot)\mapsto u\star v$（$u,v\in S$）；内点 $(t,t,\mathrm{enter},\cdot)\mapsto \mathrm{WAIT}$；对任意 $b\in B$ 与 $x\in\{0,1\}$，内点 $(\mathrm{WAIT},b,x,\cdot)\mapsto \mathrm{WAIT}$、$(\mathrm{WAIT},b,x,?)\mapsto \mathrm{ANS}_x$、$(\mathrm{ANS}_c,b,x,\cdot)\mapsto \mathrm{ANS}_c$；其余全转 `DEAD`。仅 $\mathrm{out}(\mathrm{ANS}_1)=1$，其余输出 $0$。
若 $t\notin\langle B\rangle$，则 `WAIT` 不可达，从而 $\mathrm{ANS}_1$ 不可达，$B_\le(N)=0$。若 $t\in\langle B\rangle$，取生成 $t$ 的有限树 $T_t$，经 `enter` 得 `WAIT` 后在上方接任意长脊柱读位，得 $B_\le(N)=\Theta(N)$。构造显然是无序一阶可定义的（进而属确定性对数空间）。第 3 项由定理 1 与定理 2(2) 立得。$\square$

**定理 2 适用边界补注（第四阶段修复确认，2026-12-22）**：定理 2 刻画的二分严格是 **$\Theta(N)$（存在 8 轨模板）vs $o(N)$（不存在 8 轨模板）**，**绝不能**将否定 (i) 读作 $B_\le(N) = O(1)$。详见 [05m_phase4_repair.md](05m_phase4_repair.md) §2 及 [proofs/Phase4Repair.lean](../../proofs/Phase4Repair.lean) 中的 5 状态二元反例 $A_{\mathrm{first1}}$ 与 $A_{\mathrm{ge1}}$（二者在 `HS = 1` 左梳骨架上均无线性模板却达 $\Theta(\log N)$ 精确零误差摘要空间）。定理 2 本身不受该混淆影响。

**注与猜想（固定 $d\ge 2$ 的推广状态，已降级）**：对于任意固定常数 $d\ge 2$，**$\mathrm{P}$ 困难性**仍然无条件成立（沿用定理 2(4) 的 `GEN` 归约：当 $t\notin\langle B\rangle$ 时，不论允许多少处标记，`WAIT` 与 `ANS_1` 均不可达）。但**原初稿注记中关于固定 $d\ge 2$ 二分性与 $\mathrm{P}$ 上界“直接成立”的断言存在两处实质性障碍，现明确降级为猜想（Conjecture）**：
1. *模板形态必须放宽为分预算读出*：当 $d\ge 2$ 时，机器可消耗 $c_{\mathrm{bot}}$ 处标记在底树 $T_{\mathrm{bot}}$ 中解锁脊柱态、消耗 $c_{\mathrm{top}}$ 处标记在顶上下文 $C_{\mathrm{top}}$ 中开启区分、仅留 $c_{\mathrm{mid}}\ge 1$ 处标记在脊柱块 $W_b[\square]$ 中读位（满足 $c_{\mathrm{bot}}+c_{\mathrm{mid}}+c_{\mathrm{top}}\le d$）。例如在 $d=2$ 下，令仅在叶节点放 `?` 才能生成解锁态 $U$ 的树自动机，即可使 1 标记（$d=1$）恒输出 $0$ 而 2 标记（$d=2$）达线性空间；因此单一无标记 $T_{\mathrm{bot}}/C_{\mathrm{top}}$ 模板对 $d\ge 2$ 不充分。
2. *跨簇耦合破坏 $d=1$ 逆向归约*：在必要性方向，单次 $d$-标记查询可同时在至多 $d$ 个互异簇内放置标记，不同簇的答案表因此发生跨簇耦合，无法再如 $d=1$ 那样逐簇独立定义活跃集 $\mathcal{A}$ 并抽取单簇见证（补全可能需要树版 Colcombet 分解森林与多标记联合 Ramsey 论证）。因此将“固定 $d\ge 2$ 下 $\mathrm{R9}_{\mathrm{tree}}(d)$ 的分预算脊柱模板二分性及 $\mathrm{P}$-完全性”明确列为未证猜想（见第 5 节）。

---

### 1.3 精确零误差 R6 常数 vs 对数边界的 $\mathrm{NL}$ 完全性（定理 3）

考虑 [04_information.md](../01-04-history/04_information.md) 中的精确零误差问题：输入显式全定义确定性同步机 $M=(Q,\Sigma_X,\Sigma_A,\Sigma_Y,q_0,\delta,\mathrm{out})$，判定其精确最坏摘要空间 $B_\le(N)=\max_{|a|\le N}\lceil\log_2|\{F(x,a,\cdot):|x|=|a|\}|\rceil$ 满足 $B_\le(N)=O(1)$ 还是 $B_\le(N)=\Omega(\log N)$（记此判定问题为 $\mathrm{R6}_{\mathrm{det,const}}$）。原仓库采用 $2^{O(s^2)}$ 确定化判定。

**定理 3（$\mathrm{R6}_{\mathrm{det,const}}$ 的 9 轨刻画与 $\mathrm{NL}$ 完全性）**：对显式全定义确定性同步机 $M$：
1. $B_\le(N)=\Omega(\log N)$（等价于 $B_\le(N)=\omega(1)$）**当且仅当**存在五元组 $(s,p_0,p_1,t_0,t_1)\in Q^5$（$s$ 由 $q_0$ 经公共前缀可达，$(t_0,t_1)$ 经公共后缀异答可分），三个等长非空历史块 $(\widehat{W}_0,\widehat{W}_1,\widehat{V})$ 共享同一侧块 $a_{\mathrm{blk}}$，以及五个等长查询块 $(y_0,y_1,y_2,y_3,y_4)$，同步实现下列 9 条运行：
   $$s \xrightarrow{(\widehat{W}_0,y_0)} s, \quad (s,s) \xrightarrow{(\widehat{V},\widehat{W}_0,y_1)} (p_0,p_1), \quad (p_0,p_1) \xrightarrow{(\widehat{W}_1,\widehat{W}_0,y_2)} (p_0,p_1),$$
   $$(p_0,p_1) \xrightarrow{(\widehat{W}_1,\widehat{V},y_3)} (t_0,t_1), \quad (t_0,t_1) \xrightarrow{(\widehat{W}_1,\widehat{W}_1,y_4)} (t_0,t_1).$$
2. $\mathrm{R6}_{\mathrm{det,const}}$ 在 $\le_m^L$ 与 $\le_{\mathrm{fo}}$ 下均为 **$\mathrm{NL}$-complete**。

**完整证明**：
- *充分性*：设存在上述 9 轨见证及前后文 $u,v$。对任意 $m\ge 1$ 与 $0\le k\le m$，令 $z_k = u \widehat{W}_0^k \widehat{V} \widehat{W}_1^{m-k} v$（共享同一侧串，长度 $O(m)$）。对任意 $0\le k<k'\le m$，取查询 $y^{(k,k')}=y_{\mathrm{pre}} y_0^k y_1 y_2^{k'-k-1} y_3 y_4^{m-k'} y_{\mathrm{suf}}$。逐块追踪知 $(z_k,z_{k'})$ 依次经 $(s,s)\to(p_0,p_1)\to(p_0,p_1)\to(t_0,t_1)\to(t_0,t_1)\to\text{异答}$。故 $z_0,\dots,z_m$ 具有两两不同的答案行，$B_\le(N)\ge \log_2(m+1)=\Omega(\log N)$。
- *必要性*：若 $B_\le(N)=\omega(1)$，由 [04_information.md](../01-04-history/04_information.md) 的 R6 代表自动机与 Weber–Seidl IDA 判据，裁剪后的字典序最小代表机（按 $a$ 投影）存在双环或 IDA 结构：即等长非空块 $(W_0,W_1,V)$ 共享侧块 $a_{\mathrm{blk}}$ 与前后文 $u,v$，使对全部 $m$ 与 $0\le r<r'\le m$，$x_r=u W_0^r V W_1^{m-r} v$ 与 $x_{r'}$ 有不同答案行（双环情形取 $V=W_1$ 即归入同形）。记 $Q^2$ 上的配对转移关系 $R(U,U')=\{((p,q),(\delta(p,U,a,y),\delta(q,U',a,y))):y\}$。取正整数 $L$ 使 $E_0=R(W_0,W_0)^L$、$F=R(W_1,W_0)^L$、$E_1=R(W_1,W_1)^L$ 在有限关系半群 $\mathcal{B}(Q^2)$ 中同时幂等。令 $\widetilde{W}_0=W_0^L$、$\widetilde{W}_1=W_1^L$、$\widetilde{V}=VW_1^{L-1}$（三者等长且共侧块 $a_{\mathrm{blk}}^L$）。考虑 $z_k = x_{Lk} = u \widetilde{W}_0^k \widetilde{V} \widetilde{W}_1^{m-k} v$；由 $z_1$ 与 $z_3$（取 $m=4$）的答案行不同，存在一条从 $(q_0,q_0)$ 经 $u$ 到 $(u_0,u_0)$、再到异答终态对的配对运行：
  $$(u_0,u_0) \xrightarrow{E_0} (a_0,a_0) \xrightarrow{C_1} (c_0,c_1) \xrightarrow{F} (d_0,d_1) \xrightarrow{C_2} (e_0,e_1) \xrightarrow{E_1} (v_0,v_1),$$
  其中 $C_1=R(\widetilde{V},\widetilde{W}_0)$，$C_2=R(\widetilde{W}_1,\widetilde{V})$。对三个幂等关系 $E_0,F,E_1$ 各自应用 `anchors` 引理（由 $E=E^{s^2+2}$ 抽出重访自环态），分别分解为：
  $$(u_0,u_0)\xrightarrow{E_0}(s,s)\xrightarrow{E_0}(s,s)\xrightarrow{E_0}(a_0,a_0), \quad (c_0,c_1)\xrightarrow{F}(p_0,p_1)\xrightarrow{F}(p_0,p_1)\xrightarrow{F}(d_0,d_1),$$
  $$(e_0,e_1)\xrightarrow{E_1}(t_0,t_1)\xrightarrow{E_1}(t_0,t_1)\xrightarrow{E_1}(v_0,v_1).$$
  令三倍超级块 $\widehat{W}_0=\widetilde{W}_0^3$、$\widehat{W}_1=\widetilde{W}_1^3$、$\widehat{V}=\widetilde{W}_0\widetilde{V}\widetilde{W}_1$，前文扩为 $u\widetilde{W}_0$，后文扩为 $\widetilde{W}_1 v$。逐项核对：
  - $(\widehat{V},\widehat{W}_0)=(\widetilde{W}_0\widetilde{V}\widetilde{W}_1, \widetilde{W}_0\widetilde{W}_0\widetilde{W}_0)$ 恰好实现 $(s,s)\xrightarrow{E_0}(a_0,a_0)\xrightarrow{C_1}(c_0,c_1)\xrightarrow{F}(p_0,p_1)$；
  - $(\widehat{W}_1,\widehat{V})=(\widetilde{W}_1\widetilde{W}_1\widetilde{W}_1, \widetilde{W}_0\widetilde{V}\widetilde{W}_1)$ 恰好实现 $(p_0,p_1)\xrightarrow{F}(d_0,d_1)\xrightarrow{C_2}(e_0,e_1)\xrightarrow{E_1}(t_0,t_1)$；
  - 三个自环分别重复 3 遍仍自环。
- *$\mathrm{NL}$ 完全性*：在 $\mathrm{NL}$ 中猜测 $(s,p_0,p_1,t_0,t_1)$，验证单轨前缀可达与双轨后缀可分，并在 $Q^9$ 上猜一条非空路径逐列读 $(w_0,w_1,v,a,y_0,\dots,y_4)$ 从 $(s,s,s,p_0,p_1,p_0,p_1,t_0,t_1)$ 到 $(s,p_0,p_1,p_0,p_1,t_0,t_1,t_0,t_1)$。$\mathrm{NL}$ 困难性由定理 1 的同一归约直接给出。$\square$

---

### 1.4 精确零误差线性边界 $\mathrm{R6}_{\mathrm{det}}$ 的 $\mathrm{PSPACE}$ 上界与结构刻画（定理 4）

设 $\mathrm{R6}_{\mathrm{det}}$ 为判定显式全定义确定机 $M$ 是否满足精确零误差 $B_\le(N)=\Theta(N)$。

**定理 4（$\mathrm{R6}_{\mathrm{det}}\in\mathrm{PSPACE}$ 与配对关系 NFA 刻画）**：
1. $M\in\mathrm{R6}_{\mathrm{det}}$ **当且仅当**存在由某个共同前缀 $(x_{\mathrm{pre}},a_{\mathrm{pre}})$ 实现的前缀可达态集 $S_{\mathrm{pre}}\subseteq Q$（写其对角 $\Delta(S_{\mathrm{pre}})\subseteq Q^2$）、由某个共同后缀 $(x_{\mathrm{suf}},a_{\mathrm{suf}})$ 实现的后缀可分态对集 $T_{\mathrm{suf}}\subseteq Q^2$，以及由某个等长非空块对 $(X_0,X_1,a_{\mathrm{blk}})$ 实现的四张配对转移关系矩阵 $A_0=R(X_0,X_0)$、$A_1=R(X_1,X_1)$、$B_+=R(X_0,X_1)$、$B_-=R(X_1,X_0)\in \mathcal{B}(Q^2)$，使得状态集为 $Q^2$、字母表为 $\{00,01,10,11\}$、初态 $\Delta(S_{\mathrm{pre}})$、终态 $T_{\mathrm{suf}}$ 的 NFA $\mathcal{N}(A_0,A_1,B_+,B_-)$ 满足
   $$\{00,01,10,11\}^* \setminus \{00,11\}^* \subseteq L(\mathcal{N}(A_0,A_1,B_+,B_-)).$$
2. $\mathrm{R6}_{\mathrm{det}} \in \mathrm{PSPACE}$（较 [04_information.md](../01-04-history/04_information.md) 中双确定化 $2^{2^{O(s^2)}}$ 实现超指数级空间改进）。
3. **12 轨带交换充分条件（$\mathrm{NL}$ 可判定）**：若存在前缀可达 $s$、后缀可分 $(t_0,t_1)$ 及等长同侧块 $(W_0,W_1)$ 满足 $s\xrightarrow{W_0,P_0}s$、$s\xrightarrow{W_1,P_1}s$、$(s,s)\xrightarrow{(W_0,W_1,Z)}(t_0,t_1)$、$(t_0,t_1)\xrightarrow{(W_k,W_k,R_{kk})}(t_0,t_1)$（$k\in\{0,1\}$）、$(t_0,t_1)\xrightarrow{(W_0,W_1,R_{01})}(t_0,t_1)$，以及 $(t_0,t_1)\xrightarrow{(W_1,W_0,R_{10})}(t_0,t_1)$ **或** $(t_1,t_0)$，则 $M\in\mathrm{R6}_{\mathrm{det}}$。

**证明**：
- (1) 若 $B_\le(N)=\Theta(N)$，由 R6 代表机存在双环 $(X_0,X_1,a_{\mathrm{blk}})$ 与前后文 $(x_{\mathrm{pre}},x_{\mathrm{suf}})$ 使全部 $2^m$ 个词 $x(b)=x_{\mathrm{pre}} X_{b_1}\cdots X_{b_m} x_{\mathrm{suf}}$ 两两异行，等价于每个含至少一处 `01` 或 `10` 的列串 $\sigma\in\{00,01,10,11\}^m$ 对应的矩阵积将 $\Delta(S_{\mathrm{pre}})$ 连至 $T_{\mathrm{suf}}$。反向直接给出 $2^m$ 个两两异行历史。
- (2) $\mathrm{NPSPACE}=\mathrm{PSPACE}$ 算法：非确定性猜测 $S_{\mathrm{pre}}$（$s$ 位）、$T_{\mathrm{suf}}$（$s^2$ 位）与四张矩阵 $A_0,A_1,B_+,B_-$（$4s^4$ 位）；分别用 $O(s^4)$ 空间逐列猜测前文、后文与块对验证其可实现性；最后调用 $\mathrm{coNPSPACE}=\mathrm{PSPACE}$ 子过程核验 $\mathcal{N}(A_0,A_1,B_+,B_-)$ 不拒绝任何含 `01`/`10` 的串（追踪 $Q^2$ 的子集，占 $s^2$ 位）。
- (3) 对任意 $b\neq b'\in\{0,1\}^m$，取首异位 $j$（不妨 $b_j=0,b'_j=1$），前段用 $P_{b_i}$ 留于 $(s,s)$，第 $j$ 位用 $Z$ 至 $(t_0,t_1)$，后段无论在 $(t_0,t_1)$ 还是交换态 $(t_1,t_0)$ 均由对称性保持在 $\{(t_0,t_1),(t_1,t_0)\}\subseteq T_{\mathrm{suf}}$ 内。$\square$

---

### 1.5 单调归约与无序描述复杂性下的无条件非 $\mathrm{P}$-完全性（定理 5）

**定理 5**：
1. **单调复杂性分离**：在显式 NFA 上，10 轨（确定机 8 轨）模板存在谓词 $\mathrm{Template}_{\mathrm{R9}}(\Delta)$（定义在**全体**显式边指示比特串 $\Delta$ 上的全函数谓词，仅在单值承诺切片上与 R9 语义一致）对 $\Delta$ 是单调的，且落于 $\mathrm{mNL}\subseteq \mathrm{mNC}^2$（多项式规模、深度 $O(\log^2 s)$ 的单调布尔电路，由对 $2s^{10}\times 2s^{10}$ 内层邻接矩阵与 $s^2\times s^2$ 外层邻接矩阵做单调重复平方即得）。结合 Raz–McKenzie (1999) 的单调电路深度下界（$\mathrm{GEN}$ 与 $\mathrm{MCVP}$ 需单调深度 $\Omega(n^\varepsilon)$），**$\mathrm{Template}_{\mathrm{R9}}$ 在单调 $\mathrm{NC}$ 归约（及单调投影）下无条件不是 $\mathrm{P}$-complete**。（注：单值性承诺切片本身并非单调性质，本结论针对全定义语法模板谓词 $\mathrm{Template}_{\mathrm{R9}}$。）
2. **无序描述复杂性分离**：将显式同步机编码为不含内置线性序 $\le$ 的有限关系结构。
   - **成员性**：$\mathrm{R9}_{\mathrm{sparse}}(d)$（任意固定 $d\ge 1$）、$\mathrm{R9}_{\exists d}$（全局单值承诺下判定是否存在某常数 $d$ 使 $B_\le(N)=\Theta(N)$，由 C5/C10 可去预算计数，与 10 轨模板等价）、$\mathrm{R9}_{\mathrm{poly}}$、确定性 $\mathrm{R9}_{\mathrm{dense}}$ 及 $\mathrm{R6}_{\mathrm{det,const}}$ 均可在**无序 $\mathrm{FO}(\mathrm{TC})$** 中定义（$\mathrm{TC}$ 元数分别至多为 $10,10,10,8,9$；固定 $d$ 通过交替至多 $d$ 次单步收费与零费 $\mathrm{TC}$ 消去算术计数）。
   - **不可定义性**：对任意固定最大出度 $D_0\ge 2$，无序有根 $D_0$-叉树同构问题（$D_0\text{-TreeIso}$）经**保常数纤维大小的无序一阶商解释**归约至 $\mathrm{GEN}$：构造原群元素 $\mathrm{iso}(u,v)$（两子树同构）与 $\mathrm{match}(u,v,A,B)$（$A\subseteq\mathrm{Ch}(u), B\subseteq\mathrm{Ch}(v), 1\le |A|=|B|<D_0$ 存在同构双射）。特别地，**$D_0=2$ 时无需商集**（原群论域直接取 $V^2\cup\{\bot\}$）；一般固定 $D_0\ge 2$ 按子集基数 $r\in\{1,\dots,D_0-1\}$ 划分为 $O(1)$ 个互不相交的分选（sort），分别用有序 $r$-元组对的等价类表示 $(A,B)$，每类纤维大小恒为固定常数 $(r!)^2$（$\mathrm{iso}$ 类大小为 $1$）。定义单值二元运算：独子时 $\mathrm{iso}(u_1,v_1)\star\mathrm{iso}(u_1,v_1)=\mathrm{iso}(u,v)$，多子时 $\mathrm{iso}(u_1,v_1)\star\mathrm{iso}(u_1,v_1)=\mathrm{match}(u,v,\{u_1\},\{v_1\})$，增量配对 $\mathrm{match}(u,v,A,B)\star\mathrm{iso}(u',v')$ 扩充子集并在满配时提升为 $\mathrm{iso}(u,v)$。再复合定理 2(4) 的无序一阶归约 $\mathrm{GEN}\le_{\mathrm{fo}}\mathrm{R9}_{\mathrm{tree}}(1)$。因 $\mathrm{FO}(\mathrm{TC}+\mathrm{C})$ 对常数纤维大小的分选无序一阶商解释封闭（计数某分选上的等价类等价于将该分选上的原元组计数除以常数 $(r!)^2$），结合 Etessami–Immerman (1995/2000)（有界度无序树同构 $\notin \mathrm{FO}(\mathrm{TC}+\mathrm{C})$），得：
     $$\mathrm{R9}_{\mathrm{tree}}(1) \notin \mathrm{FO}(\mathrm{TC}+\mathrm{C}) \quad (\text{在无序有限结构上}).$$
   - **推论**：在无序 $\mathrm{FO}(\mathrm{TC}+\mathrm{C})$ 归约下，$\mathrm{R9}_{\mathrm{word}}$ 无条件**不能**接受来自 $\mathrm{R9}_{\mathrm{tree}}(1)$ 或 $\mathrm{GEN}$ 的归约（不是无序 $\mathrm{FO}(\mathrm{LFP})$-hard）。

**严格性边界**：定理 5(1) 与 5(2) **均不推出一般 $\le_m^L$ 下的 $\mathrm{P}\neq\mathrm{NL}$**。前者受限于单调与非单调复杂性的指数鸿沟（Razborov 1985; Tardos 1988）；后者源于无序结构的对称性障碍——在有序输入上，Lindell (1992) 已证明树同构属于 $\mathrm{L}\subseteq\mathrm{NL}$。定理 5 的真正价值在于给出了任何潜在 $\le_m^L$ 归约 $\mathrm{R9}_{\mathrm{tree}}(1)\to \mathrm{R9}_{\mathrm{word}}$ 必须同时跨越的两道门槛：**非单调性**与**依赖输入线性序的破缺对称性**。

---

## 2. 最有潜力的候选证明

我们严格区分“可近期攻克的 R9 内部复杂度问题”与“长期 $\mathrm{P}$ vs $\mathrm{NL}$ 纲领”两层候选路线。

### 候选证明 1（近期高潜力）：利用张量积结构判定 $\mathrm{R6}_{\mathrm{det}}$ 是否坍缩至 $\mathrm{NL}$

- **候选命题**：$\mathrm{R6}_{\mathrm{det}}$（全定义确定机的精确零误差线性空间）是否也属 $\mathrm{NL}$-complete？
- **核心思路**：在定理 4 中，通过对 $\{X_0,X_1\}^L$ 做对偶 Ramsey 染色与取有限半群 $\mathcal{S}=\langle E_0,e,e^{\mathrm{swap}}\rangle\subseteq\mathcal{B}(Q^2)$ 的极小理想（Suschkewitsch 核）$K(\mathcal{S})$，我们已证明抽象关系半群上存在 Rees 矩阵和乐 $g=ee^{\mathrm{swap}}e\in G_e$ 阻碍单锚点闭合。但 $R(W_0,W_1)$ 并非任意二元关系，而是满足**笛卡尔平方张量约束**：
  $$R(W_0,W_1) = \bigcup_{y\in\Sigma_Y^L} \big(f_{W_0}(y) \times f_{W_1}(y)\big).$$
  另一方面，结合 C11 的压缩框架（[05e_dense.md](05e_dense.md) §3–5）：若 $M$ 无 C11 模板（已在 $\mathrm{NL}$ 内检出），则对所有 $H=H^2$ 与 $l,r\in H$，令双边理想 $I_{l,r}=\{m\in H: l\notin K(m)\wedge r\notin K(m)\}$。若全部行 $g_{l,r}(w)$ 在长度 $B$ 上仅有次指数（或多项式）个不同行，把 C11 中的随机指纹替换为精确行编号即给出零误差次线性协议。因而 $M\in\mathrm{R6}_{\mathrm{det}}\setminus\mathrm{R9}_{\mathrm{dense}}$ 必然由 $H\setminus I_{l,r}$ 与 $I_{l,r}$ 之间的 $\mathcal{J}$-降阶（类似 `EQ` 中 $\mathrm{id}$ 落入 $\mathrm{kill}$）驱动。我们在探索中已验证：一旦存在查询 $y$ 使 $f_w(y)\in G_e$（正则顶 $\mathcal{J}$-类）而 $f_{w'}(y)$ 严格低于 $e$ 的 $\mathcal{J}$-序，则 $W_0=w^\omega, W_1=(w')^\omega$ 的全部 $2^m$ 串接在极小机中产生两两不同的变换（$e\notin H^1 d H^1$）。
- **尚未闭合之处**：需证明上述 $\mathcal{J}$-降阶判据（与 C11 模板之并）对精确零误差线性是**必要**的（排除纯群作用在无 C11 模板下产生指数多行，或证明其在 12 轨带交换或有限轨自动机内可检），并且验证固定外侧上下文 $(x_{\mathrm{pre}},x_{\mathrm{suf}})$ 对所有 $d'\in H^1 d H^1$ 的一致区分性。

### 候选证明 2（长期探索方向）：通过 $(\mathrm{R9}_{\mathrm{word}}, \mathrm{R9}_{\mathrm{tree}})$ 对偶对与催化/树求值压缩审视 $\mathrm{P}$ vs $\mathrm{NL}$

- **候选路线（正反两翼）**：
  - *正翼（试图证明 $\mathrm{P}=\mathrm{NL}$）*：定理 2 将 $\mathrm{P}$ vs $\mathrm{NL}$ 转化为：给定有限原群 $(S,\star)$ 的乘法表，能否在对数空间内把二元闭包 $t\in\langle B\rangle$ 编码为某同步有限自动机的 10 轨/8 轨线性锚点可达性。结合 Cook–Mertz (STOC 2024) 的树求值 $O((h+\ell)\log\ell)$ 催化空间算法与 Ryan Williams (STOC 2025) 的 $\mathrm{TIME}[t]\subseteq\mathrm{SPACE}[\sqrt{t\log t}]$ 突破，唯一非平凡的新角度是检查**低宽度/有界树宽或催化存储下的原群生成**能否嵌入多项式规模的同步单向变换幺半群。目前该方向尚无突破 $O(\log n\cdot \log\log n)$ 乃至 $O(\sqrt{t\log t})$ 降至 $O(\log n)$ 的已知机制。
  - *反翼（试图证明 $\mathrm{P}\neq\mathrm{NL}$）*：以 $\mathrm{R9}_{\mathrm{word}}$ 与 $\mathrm{R9}_{\mathrm{tree}}$ 作为有序结构上 $\mathrm{FO}(\mathrm{TC}_k,\le)$ 与 $\mathrm{FO}(\mathrm{LFP},\le)$ 的极简代数试验场，研究是否可对有序结构上的**有界元数 $\mathrm{TC}_k$** 或**一致分支程序**建立新的非相对化下界。目前仍缺乏突破相对化障碍并在有序结构上分离一致有界元数 $\mathrm{TC}$ 与 $\mathrm{LFP}$ 的新技术（各经典障碍的精确适用边界见第 4 节路线 D）。

---

## 3. 新发现的数学结构

### 3.1 R9 家族的完整复杂度相图

将仓库已有结果与本文新证定理统一按“历史拓扑、误差模型、查询密度、输入表示与长度量词”排列，暴露出清晰的复杂度相变脊线：

| 问题变体 | 历史拓扑 | 合法域与误差 | 查询类 | 输入表示 | 精确复杂度 | 来源 |
|---|---|---|---|---|---|---|
| 空预算 / 恒等检查 | 词 | 任意 | $d=0$ | 显式 DFA | $\mathrm{L}$ / $\mathrm{NL}$ | 常规 |
| $\mathrm{R9}_{\mathrm{sparse}}(d)$（固定/二进制 $d$）、$\mathrm{R9}_{\exists d}$ | 词 | 部分单值，精确或 $\varepsilon<1/2$ | 至多 $d$ 标记 | 显式 NFA | **$\mathrm{NL}$-complete**（$\equiv_{\mathrm{fo}}\mathrm{STCON}$） | C5/C10 + 定理 1 |
| $\mathrm{R9}_{\mathrm{poly}}$ | 词 | 部分单值，精确或 $\varepsilon<1/2$ | 每 $a$ 多项式候选 | 显式 NFA | **$\mathrm{NL}$-complete** | C5/C10 + 定理 1 |
| $\mathrm{R9}_{\mathrm{dense}}$ | 词 | 全定义，公币 $\varepsilon<1/2$ | 任意稠密 | 显式 DFA（或承诺 NFA） | **$\mathrm{NL}$-complete**（8/10 轨） | C11 + 定理 1 |
| **$\mathrm{R6}_{\mathrm{det,const}}$（$O(1)$ vs $\Omega(\log N)$）** | **词** | **全定义，精确零误差** | **任意稠密** | **显式 DFA** | **$\mathrm{NL}$-complete（9 轨）** | **本文定理 3** |
| **$\mathrm{R9}_{\mathrm{tree}}(1)$** | **二叉树** | **全定义，精确或 $\varepsilon<1/2$** | **至多 $1$ 标记** | **显式自底向上确定树机** | **$\mathrm{P}$-complete（$\equiv_{\mathrm{fo}}\mathrm{GEN}$）** | **本文定理 2（及 [05h](05h_tree_pair.md) 常数可达强化）** |
| **$\mathrm{R9}_{\mathrm{tree}}(d)$（固定 $d\ge 2$）** | **二叉树** | **全定义，精确或 $\varepsilon<1/2$** | **至多 $d$ 标记** | **显式自底向上确定树机** | **$\mathrm{P}$-hard（二分性与 $\mathrm{P}$ 上界降级为猜想）** | **本文修订注记** |
| **$\mathrm{R6}_{\mathrm{det}}$（$\Theta(\log N)$ vs $\Theta(N)$）** | **词** | **全定义，精确零误差** | **任意稠密** | **显式 DFA** | **$\mathrm{NL}$-hard，属 $\mathrm{PSPACE}$** | **本文定理 4** |
| 无承诺 NFA 全定义 R9 / 乘积多机 R9 | 词 | 含全域性或 $k$ 机交 | 任意 | 显式 NFA / $k$-DFA 列表 | **$\mathrm{PSPACE}$-complete** | C11 §6 / Kozen |
| 单长度 $n$ 最优位数 $b=1$ / $b\ge 2$ | 词 | 部分域，精确 | 任意稠密 | 显式 DFA + 一元/二进制 $n$ | $\mathrm{PSPACE}$ / $\mathrm{EXPSPACE}$ / $\mathrm{NEXPTIME}$ / $\mathrm{N2EXPTIME}$ 完全 | G2（[06_graphs.md](../06-07-interfaces/06_graphs.md)） |
| 全长度固定 $b\ge 1$ / 存在某常数 $b$ | 词 | 部分域，精确 | 任意稠密 | 显式 DFA | $\Pi^0_1$ 完全 / $\Sigma^0_2$ 完全 | G3（[06_graphs.md](../06-07-interfaces/06_graphs.md)） |

### 3.2 演化的本质：逐点锚点局部化原理 vs 二元原群不动点障碍

R9 算法从指数闭包（C1）演进至 $\mathrm{NL}$ 完全（C5/C10/C11）的深层机制并非偶然，而是**三条代数支柱**的共同产物：
1. **结合性触发逐点局部化（Pointwise Anchor Localization）**：在有限关系半群 $\mathcal{B}(Q)$ 中，全局幂等吸收方程 $E^2=E,\; EF=F=FE$（原本涉及 $2^{s^2}$ 状态空间）通过有限鸽笼原理（`anchors`）坍缩为单个状态上的局部自环 $E(s,s), E(t,t)$，从而只需追踪常数个状态坐标（8/9/10 轨）。
2. **一维线状见证导致固定深度 $\mathrm{TC}$ 嵌套**：尽管逆向证明使用了高维树结构（Simon 分解森林或 C9 的 $\mathcal{J}$-类递归树），但见证本身仍是一维词；即便 C5 允许 $d$ 个并发区间，外层仍只是嵌套深度 2 的 $\mathrm{TC}_2\circ \mathrm{TC}_{10}$，可在对数空间内联展开。
3. **$\mathrm{R9}_{\mathrm{tree}}(1)$ 的 $\mathrm{LFP}_{\mathrm{side}}\circ \mathrm{TC}_{\mathrm{spine}}$ 分解**：将历史从一维词升维至二叉树后，**线性空间的最终见证依然保持一维脊柱形态**（定理 2(1) 排除了纯分叉线性空间），但脊柱旁枝的无标记/单标记状态集合 $(Q_{\mathrm{reach}}, R_{\mathrm{pair}}, R_{\mathrm{mark}})$ 不再由一元结合复合生成，而由二元非结合原群运算生成，精确触发了从 $\mathrm{FO}(\mathrm{TC})$ 到 $\mathrm{FO}(\mathrm{LFP})$ 的复杂度相变。第二阶段（见 [05h_tree_pair.md](05h_tree_pair.md)）进一步将该非结合 $\mathrm{LFP}$ 困难性严格隔离于 $R_{\mathrm{pair}}$ 内部：一旦承诺提供正确的 $R_{\mathrm{pair}}$ 表，$Q_{\mathrm{reach}}$、$Q_{\mathrm{sep}}$ 与 $R_{\mathrm{mark}}$ 均坍缩至 $\mathrm{NL}$。

### 3.3 配对关系半群核 $K(\mathcal{S})$ 与交换对合和乐结构

在研究 $\mathrm{R6}_{\mathrm{det}}$ 时，自然涌现出一类带有对合自同构 $\sigma:(p,q)\mapsto(q,p)$ 的子半群 $\mathcal{S}=\langle E_0, e, e^{\mathrm{swap}}\rangle\subseteq\mathcal{B}(Q^2)$，且受限于张量积实现条件 $R(W_0,W_1)=\bigcup_y (f_{W_0}(y)\times f_{W_1}(y))$。其极小理想 $K(\mathcal{S})\cong \mathcal{M}(G; I, \Lambda; P)$ 中，$e$ 与 $e^{\mathrm{swap}}$ 生成 $2\times 2$ Rees 矩阵子半群，对应的回路和乐 $g=e e^{\mathrm{swap}} e\in G_e$ 控制了 $Q^2$ 上最小闭合接收集 $C$ 的基数。同时我们注意到 C11 背景图中 `begin` 对角点集关于背景 SCC 严格闭合（全进全出）。

---

## 4. 每条研究路线的具体障碍

| 研究路线 | 目标方向 | 具体技术障碍 |
|---|---|---|
| **路线 A**：利用 C5/C10 的 10 轨同步或外层宏边模拟 `MCVP`/`GEN` | 证 $\mathrm{R9}$ 是 $\mathrm{P}$-complete | 单个宏边内轨道数被锁定为常数（$\le 10$），无法递归展开深度 $\omega(1)$ 的二元 AND-树；外层路径虽可串联任意多个宏边，但节点 $(s_0,s_1)\in Q^2$ 仅携带 $2\log s$ 位状态，无法记忆前置 $n$ 个门的真值，且嵌套深度锁定为 2。只能求值有界路径宽度的电路（本就属 $\mathrm{NL}$）。 |
| **路线 B**：利用 C1 指数级变换幺半群 $M\subseteq Q^Q$ 或 C11 的 $2^{M\times M}$ 编码 `MCVP` 状态 | 证 $\mathrm{R9}$ 是 $\mathrm{P}$-complete | 虽然单个函数 $f\in Q^Q$ 可存储 $s\log s$ 位（足以记录电路全部门值），但有限自动机转移在 $Q^Q$ 中的复合 $(f\circ\tau)(q)=\tau(f(q))$ 是**逐坐标独立的一元操作**，无法在单步内组合两个不同坐标 $f(a)$ 与 $f(b)$ 计算 $f(a)\wedge f(b)$；左复合 $(\tau\circ f)(q)=f(\tau(q))$ 仅重排坐标。关系乘积 $\mathcal{B}(Q)$ 仅为布尔半环矩阵乘（属 $\mathrm{NL}\subseteq\mathrm{NC}^2$）。 |
| **路线 C**：引入催化空间 / 树求值压缩（Cook–Mertz 2024; Williams 2025） | 证 $\mathrm{R9}$ 是 $\mathrm{P}$-complete | Williams (STOC 2025) 仅将 $\mathrm{TIME}[n^k]$ 压至 $\mathrm{SPACE}[n^{k/2}\sqrt{\log n}]$（仍为多项式空间），Cook–Mertz (STOC 2024) 的树求值界对一般参数仍为 $O(\log n\cdot \log\log n)$ 且 `TreeEval` 未知是否 $\mathrm{P}$-complete，与 $O(\log n)$ 非确定性空间仍存本质鸿沟。 |
| **路线 D**：利用 R9 独有组合性质直接分离 $\mathrm{R9}$ 与 $\mathrm{P}$-complete 问题 | 证 $\mathrm{R9}$ 非 $\mathrm{P}$-complete | 由定理 1，$\mathrm{R9}\equiv_{\mathrm{fo}}\mathrm{STCON}$；在 $\le_m^L$ 下证明 $\mathrm{R9}$ 非 $\mathrm{P}$-complete 等价于证明**一致** $\mathrm{P}\neq\mathrm{NL}$。**严格勘误**：仅凭 $\mathrm{FO}$ 等价并**不**自动证明所有经典障碍一并生效，须逐项区分模型与适用范围：(1) **相对化障碍**（Ruzzo–Simon–Tompa 1984 确定性预言机带模型；Wilson 1988 构造了使 $\mathrm{NL}^A=\mathrm{P}^A$ 与 $\mathrm{NL}^B\neq\mathrm{P}^B$ 的预言机，与允许非确定预言机查询的 Ladner–Lynch 模型不同）仅排除**相对化（预言机不变）的证明技术**，并不排除利用 R9 具体非相对化结构的论证；(2) **自然证明障碍**（Razborov–Rudich 1997; Naor–Reingold 1997 在 $\mathrm{TC}^0\subseteq\mathrm{L}\subseteq\mathrm{NL}$ 中构造 PRF）仅针对**非一致**电路/空间下界（如 $\mathrm{P}\not\subseteq\mathrm{NL}/\mathrm{poly}$ 或 $\mathrm{P}\not\subseteq\mathrm{TC}^0/\mathrm{poly}$）且需满足构造性与大性，并**不**直接封锁一致 $\mathrm{P}\neq\mathrm{NL}$；(3) **代数化障碍**（Aaronson–Wigderson 2009; Impagliazzo–Kabanets–Kolokolova 2009）约束黑盒低次多项式算术化技巧，仅由 $\mathrm{R9}\equiv_{\mathrm{fo}}\mathrm{STCON}$ 并不能建立 $\mathrm{P}$ vs $\mathrm{NL}$ 的代数化障碍，须另行给出具体的有界空间代数预言机模型。 |
| **路线 E**：将单调分离或无序 $\mathrm{FO}(\mathrm{TC})$ 分离外推至一般 $\le_m^L$ | 证 $\mathrm{R9}$ 非 $\mathrm{P}$-complete | 定理 5 的两个无条件分离均无法外推：一般 $\le_m^L$ 可使用否定（突破单调深度下界，参见 Razborov/Tardos 在 $\mathrm{P}$ 内的单调与非单调指数分离），且字符串输入带有内置线性序 $\le$（突破无序对称性障碍，参见 Lindell 1992 证明有序树同构属 $\mathrm{L}$）。 |

---

## 5. 尚未闭合的证明缺口

1. **核心缺口（$\mathrm{P}$ vs $\mathrm{NL}$ 本身）**：在有序有限结构上，$\mathrm{FO}(\mathrm{TC},\le)\stackrel{?}{=}\mathrm{FO}(\mathrm{LFP},\le)$，等价于 $\mathrm{R9}_{\mathrm{tree}}(1)\stackrel{?}{\le}_m^L \mathrm{R9}_{\mathrm{word}}(1)$。
2. **$\mathrm{R6}_{\mathrm{det}}$ 的精确复杂度缺口**：目前夹在 $\mathrm{NL}\text{-hard}\subseteq \mathrm{R6}_{\mathrm{det}}\subseteq \mathrm{PSPACE}$ 之间；尚未判定笛卡尔平方张量约束是否总能消解 $K(\mathcal{S})$ 中的 Rees 和乐，或者能否用全定义 DFA 实现某种 $\mathrm{PSPACE}$-complete（或 $\mathrm{P}$-complete）的配对关系全域性实例。
3. **$\mathrm{R9}_{\mathrm{tree}}$ 的完整推广缺口**：定理 2 证明了**全定义**确定性二叉树自动机在 $d=1$ 下的二分性与 $\mathrm{P}$-完全性；尚未闭合的扩展包括：(a) **固定 $d\ge 2$**（$\mathrm{P}$ 困难性已证，分预算脊柱模板二分性与 $\mathrm{P}$ 上界已降级为猜想，主要障碍为顶/底消耗标记与多标记跨簇耦合）；(b) **部分合法域**树自动机（多区间同步约束类似 C2）；(c) **二进制输入预算 $d$**（当 $d$ 不再固定时，$R_{\mathrm{mark}}^{(c)}$ 的构造是否仍多项式时间？）；(d) **稠密查询随机单向树自动机**（树版 C11，能否用 Colcombet 树分解结合 C11 的混合擦除协议建立树版单侧增强索引二分？）。
4. **C9 理想链长 $\rho$ 与分次增长预算 $d(n)=\lfloor n^\alpha\rfloor$ 的判定缺口**：[05c_growth.md](05c_growth.md) 中 $\rho=0$ 属 $\mathrm{L}$（全双射检验），但对一般显式自动机计算 $\rho$（尤其输入参数 $r$ 判定 $\rho\ge r$）及判定固定有理数 $\alpha\in(0,1)$ 下的线性空间尚未给出多项式或 $\mathrm{PSPACE}$ 精确刻画。
5. **C12 自举缺口**：[05f_unfinished.md](05f_unfinished.md) 中把 C11 次线性界自举压至 $\exp(C_H(\ln(N+2))^{H/(H+1)})$ 的统一常数与随机带复用核算尚未闭合（注：该缺口不影响 C11 的 $\mathrm{NL}$ 完全性）。

---

## 6. 已排除的错误路线与反例

1. **反例 1（误用 $g_{l,r}(w)\neq g_{l,r}(w')$ 作为精确 $\mathrm{R6}_{\mathrm{det}}$ 的充分判据）**：
   - *拟想猜想*：若极小全定义 DFA 存在同侧等长段 $w,w'$ 使 $H(w)=H(w')=H=H^2$ 且存在 $l,r\in H$ 使 $g_{l,r}(w)\neq g_{l,r}(w')$，则精确零误差 $B_\le(N)=\Theta(N)$。
   - *反例*：全局异或机 `XOR`（$F(x,y)=\bigoplus_i(x_i\oplus y_i)$，2 状态，$M=\mathbb{Z}_2=\{\mathrm{id},\mathrm{flip}\}$）。取 $w=0, w'=1$，有 $H(0)=H(1)=\mathbb{Z}_2=H^2$，取 $l=r=\mathrm{id}$ 得 $g_{\mathrm{id},\mathrm{id}}(0)\neq g_{\mathrm{id},\mathrm{id}}(1)$。但 $D(00,11)\subseteq\mathrm{Diag}(M)$，整机在任意长度 $n$ 上仅有 **2 张不同答案行**，$B_\le(N)=1=O(1)$。原因在于群作用平移会在串联中周期碰撞。
2. **反例 2（通过单前缀门控把 NFA 全域性归约到 $\mathrm{R6}_{\mathrm{det}}$）**：
   - *拟想归约*：构造多项式规模全定义 DFA $M$，使得前缀 $u\notin L(\mathcal{A})$ 时载荷位 `0` 与 `1` 有不同行，而 $u\in L(\mathcal{A})$ 时两行完全相等。
   - *反驳证明*：对任意 $s$ 状态 DFA，集合 $L_{\mathrm{diff}}=\{u:\exists y,\, F(u\cdot 0,y)\neq F(u\cdot 1,y)\}$ 必被一个 $s^2$ 状态的 NFA 识别。若 $L_{\mathrm{diff}}=\overline{L(\mathcal{A})}$，则多项式规模 NFA 可识别任意 NFA 之补语言，与 NFA 求补的 $2^{\Omega(|Q_{\mathcal{A}}|)}$ 状态下界矛盾。
3. **反例 3（用“运行校验交相等”将 NFA 全域性归约到 $\mathrm{R6}_{\mathrm{det}}$）**：
   - *拟想归约*：令 $F(x,(z,c))=1 \iff (x=z)\wedge(c\text{ 是 }\mathcal{A}\text{ 在 }x\text{ 上的接受运行})$。
   - *反驳*：该机在长度 $n$ 上的不同行数恰为 $|L(\mathcal{A})\cap\{0,1\}^n| + \mathbf{1}[L(\mathcal{A})\cap\{0,1\}^n\neq\{0,1\}^n]$。因而 $B_\le(N)=\Theta(N)$ 等价于 $L(\mathcal{A})$ 具有指数增长率而非全域性；而由 Gawrychowski–Krieger–Rampersad–Shallit (2010)（及同态双环判据），判定 NFA 是否指数增长属于 **$\mathrm{NL}$**，无法给出 $\mathrm{PSPACE}$ 困难性。
4. **反例 4（猜测二叉树自动机可通过纯平衡分叉实现线性空间而不含脊柱模板）**：
   - 我们先后构造了 5 类刻意阻碍脊柱的树自动机测试（`A_leaf-guard` 禁止叶态与内点态混合、交替高度奇偶匹配机、`A_path-OR`、`A_antichain` 与 `A_merge-first-1`），发现在高度 1 或周期 $p$ 子树打包后全部自动退化出同形单洞上下文脊柱模板；最终由定理 2(1) 彻底排除该猜想。
5. **反例 5（猜测抽象配对关系半群中 $e$ 与 $e^{\mathrm{swap}}$ 必共享单个不动点）**：
   - *2 状态反例*：在 $Q=\{0,1\}$ 上令 $e$ 将 $Q^2$ 恒映至 $(0,1)$，则 $e^{\mathrm{swap}}$ 恒映至 $(1,0)$，二者均幂等但无共同不动点（仅在无序对 $\{(0,1),(1,0)\}$ 上闭合）。
   - *12 状态 $\mathbb{Z}_3$-和乐反例*：取四族态 $a_r,b_r,c_r,d_r$（$r\in\mathbb{Z}_3$），令 $e$ 保持 $p_r=(a_r,b_r)$、将 $q_r=(c_r,d_r)\mapsto p_{r+1}$、将 $p_r^{\mathrm{swap}}\mapsto q_r^{\mathrm{swap}}$、保持 $q_r^{\mathrm{swap}}$。其满足 $e^2=e$ 与对合一致性 $(e^{\mathrm{swap}})^{\mathrm{swap}}=e$，且 $g=ee^{\mathrm{swap}}e$ 在 $p_r$ 上实现模 $3$ 平移 $+1$；在任意由 $e,e^{\mathrm{swap}}$ 生成的新块中，群阶 $3$ 的和乐不可消除，最小闭合集必含全部 $6$ 对。该反例揭示了为何定理 4 不能直接套用 `anchors` 坍缩到单锚点（同时我们在尝试用 DFA 实现该例时发现，辅助恒等查询 $y_{\mathrm{id}0},y_{\mathrm{id}1}$ 因总定义态 $\bot$ 必与 $a_r,b_r$ 之一异答而意外泄露了 12 轨锚点 $(a_r,\bot)$，直接指向了第 2 节的张量积候选路线）。
6. **排除外部库的误迁移路线**：
   - `openai/math` 中关于 $\mathrm{L}=\mathrm{RL}=\mathrm{BPL}$ 的预印本（*Exact Derandomization of Logarithmic Space*, 2026，尚待学界完整审定）即便完全成立，仅消除对数空间随机性，与 $\mathrm{NL}$ vs $\mathrm{P}$ 逻辑独立；同库中 F379（算术层级 $\mathrm{VP}\neq\mathrm{VNP}$）、F129（2NFA/2DFA 状态下界）、F134（广义星高）均与布尔对数空间 vs 多项式时间无已知归约桥梁。
   - `anthropics/formal-math` 中的 `vp-vnp/`、`eth/`、`3sum-apsp/`、`lattices/` 同样针对算术电路、$k$-CNF 计数与细粒度时间/格问题，不蕴含 $\mathrm{P}$ vs $\mathrm{NL}$。

---

## 7. 可交给其他研究者继续推进的明确数学命题

- **命题 P1（$\mathrm{R6}_{\mathrm{det}}$ 的精确复杂度与张量-和乐坍缩猜想）**：
  给定显式全定义确定机 $M=(Q,\Sigma_X,\Sigma_A,\Sigma_Y,q_0,\delta,\mathrm{out})$，判定其精确零误差最坏摘要空间是否满足 $B_\le(N)=\Theta(N)$：
  1. 证明或反驳：**$\mathrm{R6}_{\mathrm{det}}$ 是 $\mathrm{NL}$-complete**（是否存在仅依赖 $s$ 的常数轨道数 $k$，使 $M\in\mathrm{R6}_{\mathrm{det}}$ 等价于 $G^k$ 上的锚点可达性？）；
  2. 具体代数检验问题：是否存在极小全定义 DFA $M$，满足 $M\in\mathrm{R6}_{\mathrm{det}}$、$M\notin\mathrm{R9}_{\mathrm{dense}}$，且 $M$ 不满足定理 4(3) 的 12 轨（带交换）充分条件？
- **命题 P2（树历史 R9 的稠密随机与部分域扩展）**：
  将定理 2 推广到下列两个自然模型并确定其复杂度是否保持 $\mathrm{P}$-complete：
  1. **树版 C11**：全定义确定性二叉树自动机、任意稠密查询、公币逐问固定误差 $0<\varepsilon<1/2$，问 $B_\varepsilon^\le(N)=\Theta(N)$ 是否等价于存在单侧增强索引单洞上下文模板（前缀/底侧或后缀/顶侧），且无模板时有 $O(N^\alpha\log N)$（$\alpha<1$）上界？
  2. **二进制预算 $\mathrm{R9}_{\mathrm{tree}}(d)$**：当 $d$ 以二进制作为输入时，能否利用 C10 风格的背景 SCC 共享避免对 $c\le d$ 建指数多 $R_{\mathrm{mark}}^{(c)}$ 状态，从而保持在 $\mathrm{P}$ 内？
- **命题 P3（无序 $\mathrm{FO}(\mathrm{TC}_k)$ 中 R9 的精确元数下界）**：
  我们在定理 5(2) 中给出确定性 $\mathrm{R9}_{\mathrm{dense}}\in \mathrm{FO}(\mathrm{TC}_8)$、$\mathrm{R6}_{\mathrm{det,const}}\in \mathrm{FO}(\mathrm{TC}_9)$、$\mathrm{R9}_{\mathrm{sparse}}(1)\in \mathrm{FO}(\mathrm{TC}_{10})$。在无序有限结构上，上述三个问题可否用严格更低元数的 $\mathrm{TC}_k$（例如 $k\le 4$）定义，还是对应严格元数层级下界？
- **命题 P4（在 `PierreSenellart/descriptive-complexity` 中机械化 R9 复杂性相变）**：
  利用 Senellart–Gnatenko (arXiv:2609.18261) 的 Lean 4 描述复杂性库，形式化：(a) $\mathrm{R9}_{\mathrm{sparse}}(1)\in\mathrm{FO}(\mathrm{TC}_{10})$ 与 $\mathrm{R9}_{\mathrm{word}}\equiv_{\mathrm{fo}}\mathrm{STCON}$；(b) 定理 2 的 $\mathrm{GEN}\le_{\mathrm{fo}}\mathrm{R9}_{\mathrm{tree}}(1)$ 与 $\mathrm{R9}_{\mathrm{tree}}(1)\in\mathrm{FO}(\mathrm{LFP})$；(c) 定理 3 的 $\mathrm{R6}_{\mathrm{det,const}}\in\mathrm{FO}(\mathrm{TC}_9)$。这将使 R9 成为该库中首个同时跨越 $\mathrm{NL}$-complete 与 $\mathrm{P}$-complete 相变的自动机通信问题家族。
- **命题 P5（C9 理想链长 $\rho$ 与次线性预算 $d(n)=\lfloor n^\alpha\rfloor$ 的复杂度）**：
  给定显式 DFA $G$ 与整数 $r$，判定空白幺半群 $H$ 的非单位正则 $\mathcal{J}$-类最长链长 $\rho(G)\ge r$ 的精确复杂度（验证随输入 $r$ 是否 $\mathrm{PSPACE}$-complete，以及对固定常数 $r\ge 1$ 是否属 $\mathrm{NL}$）；并判定对固定有理数 $\alpha\in(0,1)$ 与 $d(n)=\lfloor n^\alpha\rfloor$，线性空间是否可判定。

---

## 8. 相关文献及原创性判断

### 8.1 外部核心文献与技术迁移评估

1. **代数与自动机复杂性边界**：
   - Jones & Laaser (1977), *Complete problems for deterministic polynomial time*, TCS 3(1): 105–117（原群生成 $\mathrm{GEN}$ 的 $\mathrm{P}$-完全性，直接支撑定理 2 的困难性）。
   - Barrington & McKenzie (1991), *Oracle branching programs and Logspace versus P*, Information and Computation 95(1): 96–115（区分结合半群成员性 $\mathrm{NL}$-complete 与非结合原群生成 $\mathrm{P}$-complete 的经典范式，与本文 $\mathrm{R9}_{\mathrm{word}}$ vs $\mathrm{R9}_{\mathrm{tree}}$ 相变直接同源）。
   - Veanes (1997), *On Computational Complexity of Basic Decision Problems of Finite Tree Automata*；Comon et al., *Tree Automata Techniques and Applications (TATA)*（自底向上树自动机非空性 $\mathrm{P}$-完全性）。
   - Gawrychowski, Krieger, Rampersad & Shallit (2010), *Finding the growth rate of a regular or context-free language in polynomial time*, IJFCS 21(4)（NFA 多项式 vs 指数增长率的低复杂度判定，直接排除反例 3）。
   - Weber & Seidl (1991); Allauzen, Mohri & Rastogi (2008)（自动机歧义度 IDA 与乘积 SCC 判定，构成定理 3 必要性的基础工具）。
   - Colcombet (2007), *A combinatorial theorem for trees*, ICALP 2007；Bojańczyk (2009)（树分解森林理论，作为树版 C11 的潜在迁移工具）。
2. **描述复杂性与外部形式化库**：
   - `PierreSenellart/descriptive-complexity` — Senellart & Gnatenko (2026), *Descriptive Complexity in Lean: Completeness by First-Order Reductions* (arXiv:2609.18261)：**具有最高实际技术迁移价值**，其基于一阶解释的 $\mathrm{FO}(\mathrm{TC})$、$\mathrm{FO}(\mathrm{LFP})$ 与无序/有序分离框架可直接承接定理 1、2、3、5 的机械化（命题 P4）。
   - Etessami & Immerman (1995/2000), *Tree Canonization and Transitive Closure*, LICS 1995 / Information and Computation 163(1)（有界度树同构 $\notin \mathrm{FO}(\mathrm{TC}+\mathrm{C})$，直接支撑定理 5(2)）；Lindell (1992)（有序树同构属 $\mathrm{L}$，界定无序分离的严格边界）；Grohe et al. (CSL 2011/2012, $\mathrm{LREC}$)。
   - `openai/math`（提交 `25d68c07`）：重点复核了 *Exact Derandomization of Logarithmic Space* ($\mathrm{L}=\mathrm{RL}=\mathrm{BPL}$ 预印本，尚待同行审定)、F129、F134、F379，确认均无直接可迁移至 $\mathrm{P}$ vs $\mathrm{NL}$ 的定理。
   - `anthropics/formal-math`（`vp-vnp/`、`eth/`、`3sum-apsp/`、`lattices/`）：无直接迁移至 $\mathrm{P}$ vs $\mathrm{NL}$ 的机制。
3. **复杂性障碍与近期时间-空间突破**：
   - 单调分离：Karchmer & Wigderson (1990)；Raz & McKenzie (1999), *Separation of the Monotone NC Hierarchy*, Combinatorica 19(3): 403–435（直接支撑定理 5(1)）。
   - 障碍理论：Ruzzo, Simon & Tompa (1984)；Wilson (1988)；Razborov & Rudich (1997)；Naor & Reingold (1997)；Aaronson & Wigderson (2009)。
   - 时间-空间模拟进展：Cook & Mertz (STOC 2024), *Tree Evaluation is in Space $O(\log n \cdot \log\log n)$*；Ryan Williams (STOC 2025), *Simulating Time With Square-Root Space* ($\mathrm{TIME}[t]\subseteq\mathrm{SPACE}[\sqrt{t\log t}]$)。

### 8.2 逐项原创性判断（沿用 [09_prior_art.md](../09-prior-work/09_prior_art.md) A–D 口径；两阶段统一查新台账见 [09f_r9_complexity.md](../09-prior-work/09f_r9_complexity.md)）

| 本文结果 | 档位 | 原创性与覆盖边界说明 |
|---|---|---|
| 核心 R9 证明独立复核与 $\mathrm{R9}\equiv_{\mathrm{fo}}\mathrm{STCON}$（定理 1） | **B** | 基于仓库 C5/C10/C11 与标准二进制树字母表压缩、一阶串联图技巧的加强与验证。 |
| $\mathrm{R9}_{\mathrm{tree}}(1)$ 脊柱模板二分性与 $\mathrm{P}$-完全性（定理 2） | **C/D** | 树自动机非空性/`GEN` 的 $\mathrm{P}$-完全性及顶树簇划分为 A/B；但“全定义二叉树自动机单标记离线摘要空间的线性阶等价于单洞脊柱模板”之完整逆向证明、$(R_{\mathrm{pair}},R_{\mathrm{mark}})$ 不动点-8 轨分解与 $\mathrm{R9}_{\mathrm{word}}$/$\mathrm{R9}_{\mathrm{tree}}$ 精确 $\mathrm{NL}\to\mathrm{P}$ 相变刻画在本次检索中未见覆盖（暂归 C/D，需进一步对照树变换器通信复杂度文献排重）。 |
| $\mathrm{R6}_{\mathrm{det,const}}$ 的 9 轨刻画与 $\mathrm{NL}$ 完全性（定理 3） | **C/D** | 依托 Weber–Seidl IDA 与 C5 幂等 `anchors` 工具（B），但三倍超级块吸收构造与从 $2^{O(s^2)}$ 确定化降至 9 轨 $\mathrm{NL}$ 完全的结论对 [04_information.md](../01-04-history/04_information.md) 构成实质性指数级改进，未见现成同一定理。 |
| $\mathrm{R6}_{\mathrm{det}}\in\mathrm{PSPACE}$ 及 Rees 矩阵和乐障碍（定理 4） | **C** | 利用配对关系 NFA 全域性与有限半群 Suschkewitsch 核（A/B），指数级改进原双确定化上界并精确定位张量积-和乐缺口。 |
| 单调 $\mathrm{NC}$ 与无序 $\mathrm{FO}(\mathrm{TC}+\mathrm{C})$ 下的非 $\mathrm{P}$-完全性（定理 5） | **B/C** | 核心下界直接引用 Raz–McKenzie (1999) 与 Etessami–Immerman (1995/2000)（A/B）；面向有界度树同构的常数纤维无序子集匹配原群归约与将其嫁接至 $\mathrm{R9}_{\mathrm{word}}$ vs $\mathrm{R9}_{\mathrm{tree}}$ 属具体化构造（C）。 |
