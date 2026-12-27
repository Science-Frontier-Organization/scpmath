# 论文与研究材料 · Papers and supporting work

[主页 · Home](../README.md) · [完整目录 · Catalogue](../CATALOG.md) · [复核指南 · Review](../REVIEW.md) · [研究者声明 · Researcher’s statement](../RESEARCHER_STATEMENT.md)

罗马数字标识论文，文稿编号和阶段代号定位原始研究材料。证明范围请查阅各项复核材料。<br>
Roman numerals identify papers. Note IDs and phase labels locate the underlying work. Follow the evidence links for the scope of verification.

**作者公开稿**指已在[作者博客](https://fishelket.com/publications/)公开全文的手稿。另有预印本平台记录时，表中优先标为**预印本**。这两种标记只说明公开渠道，不代表同行评审或录用。<br>
An **author-posted manuscript** is available in full on the [author’s blog](https://fishelket.com/publications/). When a preprint server also hosts the paper, we list it as a **preprint**. Neither label indicates peer review or acceptance.

| 论文 · Paper | 课题 · Topic | 状态与全文 · Status and full text | 原始材料 · Sources | 复核 · Checks |
|---|---|---|---|---|
| I | 布尔语义只读一次非确定性分支程序的指数下界<br>An Explicit Exponential Lower Bound for Boolean Semantic Read-Once Nondeterministic Branching Programs | 预印本 · Preprint<br>[arXiv:2612.38952](https://arxiv.org/abs/2612.38952) · [博客 · Blog](https://fishelket.com/an-explicit-exponential-lower-bound-for-boolean-semantic-read-once-nondeterministic-branching-programs/) | [6-C](../phase6/units/C.md) · [移位构造 · Shift construction](../phase6/source/BOOLEAN_EXPLICIT.md) | [组合证明 · Counting](../phase6/source/BOOLEAN_ONCE_PAPER.md) · [Lean](../phase6/source/lean/Ports.lean) |
| II | 部分正则接口的有理幂空间谱<br>Rational powers in partial regular relations | 计划中 · Planned | [07](../notes/06-07-interfaces/07_spectrum.md) | [程序 · Code](../src/spectrum.py) · [数据 · Data](../data/spectrum.json) |
| III | 二元传导链与超立方体支配数<br>Binary mediation chains and hypercube domination | 计划中 · Planned | [19](../notes/15-19-recovery/19_path.md) · [19b](../notes/15-19-recovery/19b_adjacent.md) · [19c](../notes/15-19-recovery/19c_missing.md) | [程序 · Code](../src/missingpath.py) · [数据 · Data](../data/missingpath.json) |
| IV | Ulam–Kac 加法过程的对数不变原理<br>A Logarithmic Invariance Principle for the Ulam–Kac Adder | 作者公开稿 · Author-posted manuscript<br>[博客 · Blog](https://fishelket.com/work/a-logarithmic-invariance-principle-for-the-ulam-kac-adder/) · [PDF](https://fishelket.com/wp-content/uploads/2026/12/ulam-kac.pdf) | [6-D](../phase6/units/D.md) · [过程极限 · Process limit](../phase6/source/CHAINS.md) | [证明复核 · Review](../phase6/source/CHAIN_REVIEW.md) · [耦合 · Coupling](../phase6/source/scripts/audit_coupling.py) |
| V | 观测成本未知且与结果相关时的极小极大均值估计<br>Minimax Mean Estimation under Unknown and Informative Observation Costs | 作者公开稿 · Author-posted manuscript<br>[博客 · Blog](https://fishelket.com/work/minimax-mean-estimation-under-unknown-and-informative-observation-costs/) · [PDF](https://fishelket.com/wp-content/uploads/2026/12/minimax-mean-estimation.pdf) | [10k](../notes/10-observation/10k_tails.md) · [10l](../notes/10-observation/10l_retries.md) | [程序 · Code](../src/retry.py) · [数据 · Data](../data/retry.json) |
| VI | 非确定性对数空间中重读预算的严格常数因子层次<br>Strict Constant-Factor Hierarchies for Reread Budgets in Nondeterministic Logspace | 作者公开稿 · Author-posted manuscript<br>[博客 · Blog](https://fishelket.com/work/strict-constant-factor-hierarchies-for-reread-budgets-in-nondeterministic-logspace/) · [PDF](https://fishelket.com/wp-content/uploads/2026/12/strict-reread-hierarchies.pdf) | [7B](../research/phase7b/README.md) · [比例层次 · Rates](../research/phase7b/RATES.md) | [成果清单 · Register](../research/phase7b/REGISTRY.md) · [形式化范围 · Formal scope](../research/phase7b/FORMAL.md) |

## 复核提示 · Notes for reviewers

- **I 与 VI**　两项共享布尔函数下界。可单独核查 [7B 的饱和判据](../research/phase7b/RATES.md#L43-L73)，再核对[严格分层对下界的依赖](../research/phase7b/DEPENDENCIES.md)。<br>
  **I and VI** share a Boolean lower bound. The [saturation criterion](../research/phase7b/RATES.md#L43-L73) can be reviewed independently. The [dependency guide](../research/phase7b/DEPENDENCIES.md) traces the lower bound used for strict separations.
- **IV、V 与 VI**　博客页面提供引用信息。引用具体结论时，请注明所读版本，未标版本时请注明访问日期。<br>
  **IV, V and VI** have citation details on their blog pages. Cite the version you consulted or, if no version is given, the date you accessed it.
