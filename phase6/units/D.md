# D　随机历史加法的对数极限

**Logarithmic limits for random addition chains**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　C / F / G

## 研究问题 · Question

从一开始，每一步加上随机选中的历史数。少数极大样本会拉高普通平均数。候选证明说，取对数再扣掉增长趋势、按合适比例调整，结果会接近钟形分布。它还估计了第一次越过一个大门槛的时间。原数本身的精确分布仍未知。

## 待核命题 · Claim for review

从 $X_0=1$ 出发，每一步加上独立均匀有放回抽取的 $b$ 个历史项，$b\ge1$ 固定。对 $0\le t\le1$，候选过程极限（Skorokhod 拓扑）为 $(\ln X_{\lfloor nt\rfloor}-2\lambda\sqrt{bnt})/((2v\sqrt b)^{1/2}n^{1/4})\Rightarrow B(\sqrt t)$，其中 $0<\lambda<1$、$v>0$，$B$ 为标准布朗运动。$b=t=1$ 对应期刊版猜想。

With $X_0=1$ and $b\ge1$ fixed independent uniform historical additions with replacement at each step, the natural log at $\lfloor nt\rfloor$, centered by $2\lambda\sqrt{bnt}$ and divided by $(2v\sqrt b)^{1/2}n^{1/4}$, converges in the Skorokhod topology on $0\le t\le1$ to $B(\sqrt t)$ for $0<\lambda<1$, $v>0$. The scalar $b=t=1$ consequence targets the journal conjecture. See the companion for the first-passage scaling.

## 证明与材料 · Proofs and supporting text

- [A logarithmic invariance principle for random chain decompression](../source/CHAINS.md)
- [Independent checks on the chain limit and a first-passage corollary](../source/CHAIN_REVIEW.md)

### 补充材料 · Companion notes

- [独立档案 D　Ulam–Kac 随机递推的对数极限](../source/D_CHAINS.md)

## 反驳入口与适用边界 · Where to challenge the proof

核对泊松过程补足强度的方向、双端点落入同一单元的情形、方差严格为正和所有前缀的联合控制。单点收敛不足以推出过程收敛或首达时间结论。注意预印本与期刊版右端不同。

Reconstruct the interval representation, derive the cut error with fixed-order norms, and check the positive linear variance independently. Recompute the joint coupling for all prefixes, including both endpoints in one cell and the direction of Poisson supplementation. A fixed-time estimate alone cannot justify process convergence or inversion.

No local limit for $X_n$, exact hit probability, arbitrary historical law or varying $b$ is claimed. The preprint's positive-mean Gaussian on the right of the already centered expression is incompatible with the journal version.

## 形式化范围 · Formal scope

概率定理尚无 Lean 证明。区间与耦合枚举只验证有限情形。没有给出局部极限或精确命中概率。

No probability theorem has been formalized. The interval and coupling enumerations are finite checks, including the documented correction from expected thinning to supplementation.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit D
~~~

- [chains](../source/scripts/audit_chains.py) · [结果 · Reference](../source/audit/chains_results.json)
- [coupling](../source/scripts/audit_coupling.py) · [结果 · Reference](../source/audit/coupling_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Bonner, Journal of Applied Probability, Conjecture 1.2](https://doi.org/10.1017/jpr.2026.10136) differs from [v2, (1.6)](https://arxiv.org/pdf/2303.03606v2#page=2). Numerical and raw-moment precursors are distinguished in the dossier.
