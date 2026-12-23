# 对 Phase 5 与 6A 的电路计费复核

辅助记录 · Companion　[HI · 树历史与预言机深度的计费](../units/HI.md) · [版本与勘误 · Edition notes](../EDITION.md)

2026-12-22。B/C，仅在 [05m §4](https://github.com/Science-Frontier-Organization/scpmath/blob/0a6c1c63e32bfe34e455c78b06892dc4aecf39506a094905ae31c9f3d21d1807/05m_phase4_repair.md)、[05n T5.5](https://github.com/Science-Frontier-Organization/scpmath/blob/0a6c1c63e32bfe34e455c78b06892dc4aecf39506a094905ae31c9f3d21d1807/05n_trichotomy_r6_const.md) 采用的模型下陈述。未改写稳定稿。基线范围见[版本说明](../EDITION.md)。所核对的是旧谱系的上界接口，不宣称重新形式化整个 R9 或随机摘要研究。

## Hi1　模型

令 $A_k$ 为对数空间一致、多项式总规模、按层给定、深度 $O(k)$ 的预言机电路。$1\le k\le\mathrm{poly}(n)$，参数可对数空间构造。门有多项式扇入，每个有向可达性查询按一个深度单位，允许正反输入轨。普通无界 AND、OR 可用一条串行路径或并联边表示。若同时维护每个下层输出与其相反值，NL 与 coNL 的对数空间机器各自的配置图都可用正守卫表示，故可达性和不可达性同层各一份。单次转移只读一位或常量，固定次读可细分，所有电路接线可按位置重算。

注意单层纯正可达性对输入保持单调，不能在只给下层正值的条件下把任意反可达性改成纯正路径。双轨从底层开始。05m 已给出这一步。对不同模型，[Aehlig、Cook、Nguyen，Relativizing Small Complexity Classes and their Theories，pp.1–2](https://www.cs.utoronto.ca/~pnguyen/studies/rel-web.pdf) 对比了 Cook 的扇入对数计费与预言机栈限制。计费不同只建立模型差异和显然的包含，不能仅凭某条线路无法容纳同样多的大门，就声称语言类严格较弱。采用本文自足的 $A_k$，不把某年作者的名称当作全部一致性细节已确认。

## Hi2　三个独立上界

在上述条件下
$$
A_k\subseteq\mathrm{SAC}(O(k\log n))\ \cap\
\mathrm{NSPACE}(O(k\log n))\ \cap\
\mathrm{DSPACE}(O(k\log^2 n)).
$$

1. 每个可达性门以可停留的布尔矩阵平方，AND 扇入二、OR 无界，得 $O(\log n)$ 半无界深度。负轨先由 Hi1 展开为可达性。总规模多项式，深度相加。
2. 逐层非确定检查期望输出极性。在当前门选择该轨的配置图上一条路径，长至多该图点数，可用计数器截断。每读取一条守卫，递归要求其较低层正或负轨成立，成功后再前进。这是存在完整证明的串行合取。可靠性对层数归纳，同一位某一真实极性可被通过，另一极性绝无接受分支。每层保存门号、当前节点、下一步和长度上界，共 $O(\log n)$ 位。总时间可能超多项式，这里只主张空间。
3. 确定性可在一层内二分路径长度，复用每次中点枚举的空间；每层 $O(\log^2 n)$。也可对第 1 项直接深度优先求值，半无界门只需记门号和当前子门索引，短路或顺次扫描，逐层 $O(\log n)$ 位。因此任一这种一致的 $\mathrm{SAC}^2$ 族均在 $\mathrm{DSPACE}(O(\log^3 n))$。6A 称该确定性包含未知，应更正。**第 2 项的非确定性平方对数空间界没有由任意 SAC² 的这项深搜推出。**

取 $k=\lceil\log n\rceil$，若要把第 1 项写成 $\mathrm{AC}^1[\mathrm{LOGCFL}]$，须先明确同样的单位深度与一致性。把 $\mathrm{SAC}^2$ 按每 $O(\log n)$ 层切片，每片每个门的值由 $\mathrm{SAC}^1$ 的通用分层求值门给出，接线只依赖一致电路的层号和门号。可对外部硬件描述用常量，对切片入值用前层输出。反向每个 LOGCFL 门及其补语言，都能用一致 $\mathrm{SAC}^1$ 电路替换，各层同时保留正负轨。不受限 AND 用平衡树花对数深度，NOT 仅在双轨输入交换。每层深度至多 $O(\log n)$，电路规模多项式。依据为 [Venkateswaran](https://www.sciencedirect.com/science/article/pii/0022000091900206) 的刻画和 [Borodin 等](https://www.cs.toronto.edu/~bor/Papers/two-applications-complementation-via-inductive-counting.pdf) 的补封闭。此处的通用电路门限定为带层号、多项式大小和指定常数倍对数深度的规范描述，输入用填充保证深度预算。没有假定一般 CVP 属于 LOGCFL。

[Limaye 等 TR06-009，p.20](https://eccc.weizmann.ac.il/report/2006/009/download/#page=20) 在 Theorem 17 前提及 $\mathrm{AC}^1(\mathrm{LogCFL})=\mathrm{SAC}^2$，该定理本身谈平面单调电路求值，未直接给出此处所有计费细节。05n 第 182 行建议写成两个独立式
$$
\mathrm{NC}^2\subseteq A_{\lceil\log n\rceil}\subseteq
\mathrm{SAC}^2\cap\mathrm{NSPACE}(O(\log^2 n))\cap\mathrm{DSPACE}(O(\log^3 n)),
\qquad
\mathrm{SAC}^2=\mathrm{AC}^1[\mathrm{LOGCFL}].
$$
左侧 NC² 的包含按有界扇入对数深度切片，单片展开成多项式公式，双极性后可用串并联有向可达性。每个局部门编号由长度 $O(\log n)$ 的路径重算，符合一致性。这两式不需要也未证明所有 $\mathrm{SAC}^2$ 语言都有二次对数非确定空间算法。

## Hi3　与 6B 的关系

旧 R9 树的参数化、三分及临界阶定理，保留 Phase 5 的长度编码、固定自动机和预算等前提。 [原断点](https://github.com/Science-Frontier-Organization/scpmath/blob/0a6c1c63e32bfe34e455c78b06892dc4aecf39506a094905ae31c9f3d21d1807/RESEARCH_HANDOFF.md) 本身记录了多次修订。原运行日志未收录。一般 P 与 NL 的区别仍在完整算法。若把闭包表当作输入外提示，索引访问成本不再体现如何生成该表；若只在真实接受路径上限制负位，则 NBP 中其它矛盾路径可影响可否消去否定。任一 R_pair 转换需计完整内联后的符号测试和状态数。旧 6A 的 A_rel 只研究指定参数的转换，不能把 Q 的语义限制强加到所有归约上。
