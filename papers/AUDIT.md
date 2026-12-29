# 公开稿与原始成果核对 · Public manuscripts and source notes

[论文索引 · Index](README.md) · [分批计划 · Plan](PLAN.md) · [成果去向 · Sources](MAP.md) · [有限复算 · Checks](#checks)

**2026-12-29**　第一批 I–VI 和第二批 XI 有公开全文。下文把公开稿与[本次更新前的研究记录](https://github.com/Science-Frontier-Organization/scpmath/tree/2d9c7734fd90)逐篇对照。“新增”只描述两者的差异。复核包括定理对照、关键推导抽查和有限算例。文献优先权、独立同行评议和完整证明复验仍需分别确认。

**29 December 2026**　This comparison covers the seven public texts, selected proof steps and finite checks. Extensions are relative to the linked SCPmath records. Priority, peer review and complete proof verification remain separate questions.

<a id="versions"></a>

## 核对版本 · Versions examined

日期与作者按 PDF 首页记录，页数链接到当日[作者成果页](https://fishelket.com/publications/)提供的文件。I 和 VI 使用 arXiv 登记的主类。其他学科代码见[计划](PLAN.md)，均为建议。<br>
Dates and bylines follow the PDF title pages. Page counts link to the copies on the author's site. Only I and VI have confirmed arXiv categories here.

| 论文 · Paper | 作者 · Authors | 稿件日期 · Dated | 版本 · Version | PDF |
|---|---|---|---|---|
| [I](#p1) | Chengyao Xiao, Leyu Huang | 2026-12-23 | [arXiv:2612.38952v1](https://arxiv.org/abs/2612.38952v1) · cs.CC | [14 pp.](https://fishelket.com/wp-content/uploads/2026/12/2612.38952v1.pdf) |
| [II](#p2) | Chengyao Xiao | 2026-12-29 | Revised manuscript | [7 pp.](https://fishelket.com/wp-content/uploads/2026/12/rational-powers-in-partial-regular-relations.pdf) |
| [III](#p3) | Chengyao Xiao | 2026-12-29 | Working paper | [10 pp.](https://fishelket.com/wp-content/uploads/2026/12/binary-mediation-chains-and-hypercube-domination.pdf) |
| [IV](#p4) | Chengyao Xiao, Leyu Huang | 2026-12-24 | 作者公开稿 · Author copy | [39 pp.](https://fishelket.com/wp-content/uploads/2026/12/ulam-kac.pdf) |
| [V](#p5) | Chengyao Xiao, Leyu Huang | 2026-12-24 | 作者公开稿 · Author copy | [21 pp.](https://fishelket.com/wp-content/uploads/2026/12/minimax-mean-estimation.pdf) |
| [VI](#p6) | Chengyao Xiao | 2026-12-25 | [arXiv:2612.42041v1](https://arxiv.org/abs/2612.42041v1) · cs.CC | [26 pp.](https://fishelket.com/wp-content/uploads/2026/12/2612.42041v1.pdf) |
| [XI](#p11) | Chengyao Xiao, Leyu Huang | 2026-12-28 | Working paper v4.0 | [33 pp.](https://fishelket.com/wp-content/uploads/2026/12/paper-xi-v4-0.pdf) |

<details>
<summary>博客 PDF 校验值 · SHA-256 of the blog PDFs</summary>

下列文件名和校验值同时适用于[仓库原文](pdf/)和本次核对的博客 PDF。若博客日后换稿，请用仓库副本核对本页的定理编号与页码。<br>
The [archived PDFs](pdf/) and the blog copies examined here have identical filenames and checksums. Use the archived copies to check these references if the blog is revised.

```text
550aa0334afdd2fa9b573b78b67a788acd042b9195fa0cf0cd69d099ffb3f00e  2612.38952v1.pdf
4300d7693c0b626167b932b0aa68fcdb6fd00042a8affd783ba8a82507064dee  rational-powers-in-partial-regular-relations.pdf
62c635a69d262dff7f1ef8867e2f89ae21ca4e6ebbff9eb1db3d364fcd65c6e4  binary-mediation-chains-and-hypercube-domination.pdf
5e8553bdaf6693247c89d7a2fcd940a4ca02c1bfd6a6fa849ae014b6572b3547  ulam-kac.pdf
9e6487941370cc3569f9db42f3fe3c1310a689edbc72679c58c3cb6fc2c6a62b  minimax-mean-estimation.pdf
7e309928e55694de25d9e2991418e26f2942aa6582b36e27e2bbeea5a608c972  2612.42041v1.pdf
1a0ab99590cf38261c5b0bdc29db6be36cbce459157e6fa38a2bb8ac01454999  paper-xi-v4-0.pdf
```

</details>

## 逐篇核对 · Results by paper

<a id="p1"></a>

### I　布尔分支程序 · Boolean branching programs

- **原有结论**　[6-C 移位构造](../phase6/source/BOOLEAN_EXPLICIT.md) 已给出定理 3 的覆盖界，也有命题 4 的电路上界和推论 17 的小比例重读论证。公开稿第 4、11、13 页分别列明有限参数、重读条件和形式化范围。
- **复核要点**　固定可靠程序后，计数的是至少有一条合规接受游走的正例。数据位与辅助位的限制不同。推论 17 冻结重读数据位并对记录求并，达到相同覆盖指数时需要更大的长度门槛。该推论与命题 4 均为纸证。
- **Review**　The shift note already includes the linear allowance. Count positives with a compliant witness, allowing other walks and unrestricted auxiliary reads. The Lean endpoints for Theorem 3 appear on p. 13. Proposition 4 and Corollary 17 require written arguments.

<a id="p2"></a>

### II　部分正则关系 · Partial regular relations

- **原有结论**　[07](../notes/06-07-interfaces/07_spectrum.md) 的两种递归构造实现每个有理幂，给出确定性、随机通信和冲突图参数对数的增长阶。
- **新增**　定理 1 与引理 2–3（第 2–5 页）把每个长度的任务与 $\mathrm{INDEX}_{k_n}$ 双向局部归约。对给定形状发送最小割的颜色，反向用边不交路径放入独立比特。$k_n$ 是各形状中最大的最小割，满足 $\lfloor n^{1/q}\rfloor^p\le k_n\le\lfloor n^{p/q}\rfloor$，且 $k_{r^q}=r^p$。对 $p/q=2/3$，$k_6=2$、$k_7=3$，不能直接把上界当作每个长度的答案。
- **推论与边界**　确定性成本恰为 $k_n$，推论 4 的三个图参数均为 $2^{k_n}$。固定逐问错误率 $\varepsilon<1/2$ 时，公币和私币首项均为 $(1-h_2(\varepsilon))k_n$，加性余项为 $O_\varepsilon(\log(k_n+1))$。这里使用[经典随机访问编码](https://arxiv.org/pdf/quant-ph/9804043#page=2)。命题 5 限于非基础构造。给出完整合法域只需一位，要求识别非法输入则需线性位数。[稀疏查询分类](PLAN.md#p14)仍独立。
- **Review**　The new step is the exact local equivalence at each length via cuts and paths. It transfers the classical random access code bounds and determines the graph parameters exactly. Proposition 5 separates the promise, domain disclosure and explicit rejection.

<a id="p3"></a>

### III　二元传导链 · Binary mediation chains

- **原有结论**　[19](../notes/15-19-recovery/19_path.md) 的全路径匹配、[19b](../notes/15-19-recovery/19b_adjacent.md) 的相邻表检验和 [19c](../notes/15-19-recovery/19c_missing.md) 的例外比例极值构成基线。
- **新增**　定理 1（第 3、5–6 页）将极值推广到 $c(0)=0,c(1)=1$ 且各增量在 $[0,1]$ 内的代价，包括最小平均再分离次数。给定全部删一表，若两种处理臂分布的总变差为 $\tau$，最坏代价差为 $\tau\Lambda_d$，其中 $\Lambda_d=1-\gamma(Q_n)/2^n$、$n=\lfloor d/2\rfloor$。对偶势在各切片共用一个随机舍入偏移，保留局部不等式。式 (10) 的同一族分布同时取等。两次比较共用对照分布，取最大值时允许选择该分布。
- **观测条件**　推论 4 将可逆二元线性重编码的影响归结到新的立方体维数。命题 5 表明，若只扣下删末列的那张表，$d\ge2$ 时最坏差增至 $\tau$。命题 6 计算等重有限总体的附加位数。定理 7 在已给精确总体表的前提下把额外样本的极小极大风险归约为伯努利估计，平方风险为 $\Lambda_d^2/[4(1+\sqrt m)^2]$。该等价性针对最坏风险。
- **Review**　The transport argument extends the exception formula to a family of costs with a common extremizer. Check recoding, removal of one specified table and sampling separately. The minimax reduction uses exact public tables and a least-favorable parity family. It does not assert instance-wise sufficiency of parity.

<a id="p4"></a>

### IV　Ulam–Kac 加法过程 · Ulam–Kac adder

- **原有结论**　定理 1.1 的固定抽样次数、过程极限、强律和矩结论见 [CHAINS](../phase6/source/CHAINS.md)。定理 1.2 的首次通过过程和矩结论已见 [CHAIN_REVIEW](../phase6/source/CHAIN_REVIEW.md)。两份原稿合并后只计一篇。
- **证明细化**　重点是命题 5.1 对所有前缀使用同一泊松过程。由正向时钟的 $\sqrt t$ 时间变化，到反演后的 $-uB(u)$，要同时控制越界量、零点附近的时间变化和矩尾。模型固定前驱并均匀有放回抽取历史项。[VII](PLAN.md#p7) 的压缩树抽样律另审。
- **Review**　Both the functional limit and the passage-time law have earlier proofs in the notes. Audit the simultaneous coupling, inverse clock and uniform integrability. Finite tests of the coupling leave the probability limits for independent proof review.

<a id="p5"></a>

### V　观测成本与均值 · Informative observation costs

- **原有结论**　[10l · F13/F13b](../notes/10-observation/10l_retries.md) 已有一般等待时间下的均方根风险、置信区间、半阶矩判据、停止平均的方差界与几何重试主阶。对应定理 2.1–2.2、引理 5.1 和定理 8.1。
- **强化**　第 8.2 节补全几何混合下的双向比较 $A_\nu(b)/(2\sqrt2)\le A_F(b)\le A_\nu(b)$。给定 $q>0$，等待时间至少为 $\lceil1/(2q)\rceil$ 的概率至少为一半，得到反向常数。第 6 节的覆盖与长度联合保证据此迁移。一般模型允许个体上限，第 8 节的几何特例取 $D=\infty$。
- **Review**　The two-sided comparison and interval transfer sharpen the retry discussion. Check the distinction between knowing costs and previewing future trials. The capped geometric mean theorem remains in [F14](RESERVE.md#r11).

<a id="p6"></a>

### VI　重读预算 · Reread budgets

- **原有结论**　[7B 的比例层次](../research/phase7b/RATES.md) 包括常数消去、虚拟长度变换、线性比例饱和、小比例严格分离与实端点夹逼。I 的推论 17 已蕴含小线性预算下的渐近排除。VI 附录 B 进一步用 I 的定理 3 和逐记录缓存，把纸证的线性下端点范围扩大到 $\alpha\le1/(7M)$。最优阈值仍未知。
- **新增**　定理 5.2 的一般尺度饱和独立于下界。定理 6.5 对可在对数空间计算、满足 $h(n)=\omega(\log n)$ 和 $h(n)=o(n)$ 的尺度，在端点 $0\le a<b$ 具备定义 5.1 的缩放对时，得到 $\mathcal R(h,a)\subsetneq\mathcal R(h,b)$。关键是冻结后缀后还能对每个长度应用非一致指数下界。仅知某语言不属于小预算类不足以完成这一步。
- **推论与边界**　推论 6.7–6.8 涵盖有理次幂与整数次幂 $p\ge2$ 的多对数尺度。注 6.9 给出确定性推广。第 21 页的对应表把一般饱和、次线性分层和缩放后的一致电路上界列为纸证。[7B 验证档](../research/phase7b/FORMAL.md) 保持原范围。对数预算的严格分离仍开放。
- **Review**　Check the eventual exact right inverse and both ratio bounds for saturation. Strictness needs the nonuniform lower bound on the frozen graphs. The two scale families and deterministic variant are written extensions. The logarithmic case remains open.

<a id="p11"></a>

### XI　几何混合中的零点质量 · Zero atom in geometric mixtures

- **原有结论与修订**　定理 2.1–2.2 对应 [10o · F16](../notes/10-observation/10o_detect.md) 和 [10p · F17](../notes/10-observation/10p_mass.md)。第 4.0 版按固定的整个包络 $H$ 取常数。注 2.5 用 $D=1$ 解释局部倍增常数为何不够。第 5.2 节的估计下界用两个都含零点质量的分布，共同底座控制似然比。有限深度矩条件见 [10n · F15](../notes/10-observation/10n_arrivals.md)。
- **新增**　定理 2.6（第 9、20–21 页）允许任意已知分布函数包络，满足 $H(0)=0,H(1)=1$。式 (6.2) 对二进深度的存活概率加总。估计风险对所有 $D$ 有 $V_b$ 量级的下界，在 $D\ge M_b$ 时有匹配上界。$M_b$ 是充分深度。一般包络下的最小充分深度仍待确定。
- **新增**　定理 2.7 对 $H(x)=\exp(1-x^{-\alpha})$、$\alpha>0$ 给出有限深度下 $\log(e/U)$ 的阶。恢复无上限检测与估计速率的临界深度量级为 $(\ln b)^{1+1/\alpha}$。$b$ 在均方根误差下为 $B$，在检测和置信半径下为 $B/\ln(1/\delta)$。第 6.5 节用 $\alpha=1$ 说明直接照搬倍增包络公式会低估所需深度。临界常数仍开放。
- **归属**　XI 以首次成功记录识别 $\Pr(q=0)$。第 8.1、8.4 节引用 [F14](RESERVE.md#r11) 的结果和工具。F14 的目标是正成功概率人群的结果均值。有限几何重试的均值定理单列备选，未分配新论文编号。
- **Review**　The fixed-envelope constants and the shared-mass construction are present in v4.0. Theorem 2.6 establishes uncapped estimation for general known envelopes with a sufficient cap. Theorem 2.7 treats a specific rapidly decreasing family and identifies the recovery scale up to constants. General finite-cap detection remains a separate question.

<a id="checks"></a>

## 复算与范围 · Reproduction and limits

从仓库根目录运行，使用 Python 3.12。前两条复算公开稿与原始笔记的有限例子，后续命令核对冻结材料。<br>
Run from the repository root with Python 3.12. The first two commands check finite cases. The remaining commands cover selected Phase 6 tests and inventories.

```sh
python -I -B papers/check_public.py
python -I -B -X utf8 run.py --only spectrum mediation adjacent missingpath retry arrivals capacity tailrisk
python -I -B -X utf8 phase6/check.py --unit C
python -I -B -X utf8 phase6/check.py --unit D
python -I -B -X utf8 run.py --all-phases --quick
```

| 稿件 · Paper | [新增复算](check_public.py) · Finite checks | 范围 · Scope |
|---|---|---|
| II | 216 组指数与长度 · 216 exponent/length pairs | 分母至 7，长度至 12，枚举有序拆分 · Ordered splits for denominators up to 7 and lengths up to 12 |
| III | 57 个非零奇偶掩码 · 57 nonzero parity masks | 在原坐标核对取等分布，$1\le d\le5$ · Attaining distributions in original coordinates |
| VI | 4,221 组精确右逆 · 4,221 inverse evaluations | 推论 6.8 的整数幂与根，$0\le n\le200$ · Integer powers and roots in Corollary 6.8 |
| XI | 360 组离散包络与预算 · 360 envelope/budget pairs | 浮点核算充分深度及 36 组实际分配的向上取整成本 · Floating-point depth and rounding checks for 36 nontrivial allocations |

复算通过只说明表中算例和原档记录相符。此次未重新编译 Lean。完整形式化复验步骤见[复核指南](../REVIEW.md)。<br>
The finite checks validate the listed cases. The frozen results retain their existing evidence grades. This audit did not rerun Lean. See the [review guide](../REVIEW.md) for full proof replay.

[返回论文索引 · Back to the index](README.md)
