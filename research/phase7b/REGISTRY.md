# Phase 7B 成果清单 · Register of claims

[本阶段 · Overview](README.md) · [依赖 · Dependencies](DEPENDENCIES.md) · [精确类型 · Exact types](evidence/statements.txt) · [审计 · Audit](AUDIT.md)

“主定理”用于区分论证与直接推论，不作原创性排序。沿用[全库证据等级](../../REVIEW.md)。A 为文献直接陈述，B 为直接推论，C 为完整纸证待审，D 为有缺口的论证，E 为条件句，F 为有限核对，G 为已驳命题，H 只指列明的 Lean 类型。章节中出现的 H 也可表示见证语言，以下等级只看证据列。<br>
“Principal” identifies an argument with its own proof, without implying priority. A denotes a statement in the literature, B a direct consequence, C a written proof awaiting review, D a gap, E a conditional, F finite checks, G a refuted statement and H a specified Lean type. The witness language is also named H.

## 1　有独立论证的主项 · Principal arguments

| 编号 | 成果与范围 · Claim and scope | 证据及入口 · Evidence |
|---|---|---|
| 7B-M1 | 每个正例只要求一条低重读成功计算。对最终预算 $k(n)\le\lfloor n/B\rfloor$，同一 $H\in\mathrm L$ 排除非一致多项式状态程序，给出两项严格包含。<br>One explicit logspace language excludes polynomial-state families under the eventual bound, separating the restricted classes from NL and P. | C 通常机器，H 固定语法与表模型 · C for standard machines, H for the encoded models. [主证明](PROOFS.md) · [Results.main](lean/Phase7B.lean) |
| 7B-M2 | 任意可靠图的只读一次覆盖界可转给重读支持预算 $k$，损失至多 $2^k\sum_{j\le k}\binom nj$，每个记录只加至多 k 个状态。<br>A function-independent transfer bounds coverage under rereading. Each verified record costs at most k states. | C/H [转移](TRANSFER.md) · [transfer](lean/Coverage.lean) |
| 7B-M3 | 固定程序的常数缓存、变长模拟及有理比例判据。两档相等当且仅当较小档已达 NL。限制在 L 内有对应版本。<br>Uniform caching and length simulation give a criterion for equality of two rational rates and a version inside L. | C/H [预算](RATES.md) · [add_constant](lean/Allowance.lean) · [plateau](lean/Plateau.lean) |
| 7B-M4 | 每个 NL 语言都有有序见证语言的显式复制投影表示。在每个预算下，受限类包含于 L 当且仅当 L 等于 NL。<br>Copy projections represent all NL languages via an ordered class. Containment of any budget class in L is equivalent to L = NL. | C/H [投影](ORDER.md) · [representation](lean/CopyProjection.lean) · [limited_vs_L](lean/PullL.lean) |
| 7B-M5 | 配置转图、定长表机转字程序、单探针正规形均保留全部成功查询串。同步表迭代判定可达性。<br>Configuration graphs, the fixed-table simulation and single-probe compilation preserve accepting traces. A deterministic table computes reachability. | C/H [模型边界](MACHINES.md) · [机械范围](FORMAL.md) |

M1 使用 M2 和继承的 6-C。M3 的一般平台判据与 M4 的反向包含判据不调用移位困难下界。M5 包含标准技术，单列便于复核模型。<br>
M1 uses M2 and 6-C. The general equivalences in M3 and M4 do not invoke the shift lower bound. M5 lists the model bridges separately, including standard techniques.

## 2　特化及推论 · Specializations and consequences

| 编号 | 范围 · Scope | 证据 · Evidence |
|---|---|---|
| 7B-C1 | 零预算、$\delta=1/B$、每个次线性预算均适用 M1。<br>Zero, the explicit positive linear fraction and every sublinear budget satisfy M1. | B/C，H 见 [requested](lean/Phase7B.lean) 及 main 的最终上界假设 |
| 7B-C2 | $n\ge B$ 且 $s+g\le 2^{\lfloor n/M\rfloor}$ 时，均匀全部正例中有合规见证的比例至多 $2^{-509g}$，其中 $g=\lfloor n/B\rfloor$。另得每正例有一条少于或等于 $n+g$ 次测试的成功路径时的规模下界。<br>The common uniform-positive coverage bound also yields a state bound for short accepting witnesses of this sensitive language. | C/H [binary_coverage](lean/Flat.lean) · [time_lower](lean/Tests.lean) |
| 7B-C3 | $0\le\alpha<\beta\le1$ 且 $\alpha\le1/B$ 时两档严格不同，差集中有 L 语言。有理端点已编码，实数夹逼为纸证。<br>The small-rate hierarchy has witnesses in L. Rational endpoints are formalized and the real extension is on paper. | C/H [hierarchy](lean/Hierarchy.lean) · [examples](lean/Plateau.lean) · [sublinear_gap](lean/ExplicitPad.lean) |
| 7B-C4 | 递增见证严格弱于任意顺序只读一次，前后半相等给出分离。传统单向输入机与递增见证的包含另用纸证。<br>Equality of the two halves separates increasing witnesses from random order. The comparison with one-way input machines is a written argument. | C/H [Order.proper](lean/Ordered.lean) · [说明](ORDER.md) |

## 3　继承、反例与候选 · Prior work, counterexamples and pending claims

| 编号 | 类别 · Category | 内容 · Finding |
|---|---|---|
| 7B-A1 | A，文献 · Prior art | 1998 年 Jukna–Razborov §4 定义 16 后已有 ordinary strong 存在配额。统一类的标准命名与历史优先权未确认。<br>The ordinary strong existential quota predates this work. Uniform terminology and priority are unconfirmed. [出处](LITERATURE.md) |
| 7B-A2 | 项目继承 · Project dependency | [6-C](../../phase6/units/C.md) 的移位构造与 [Ports.all_lengths](../../phase6/source/lean/Ports.lean) 为 C/H。旧稿另含线性数据重读纸证。once 与 shift 的样例为 F。<br>The shift construction and its formal endpoint are inherited. The earlier text already discusses a linear data allowance. The two finite audits have grade F. |
| 7B-G1 | G/H，非封闭 · Failure of closure | “允许多项式复制的统一投影逆像保持小预算”已由 [failure_of_closure](lean/CopyProjection.lean) 驳回。适用条件见 [ORDER](ORDER.md)。<br>Copying coordinates can destroy the budget under inverse images. |
| 7B-G2 | G，程序谓词 · Program predicates | 并联首位程序反驳“一个合规接受见证意味着所有接受路径合规”。去掉记录前缀验证可能误收负例。<br>Parallel tests refute a universal-path inference. Omitting validation can introduce false positives. [定义](DEFINITIONS.md) · [转移](TRANSFER.md) |
| 7B-R1 | C，待外审 · Pending review | 教科书机器解释、统一性对应、实际复杂度类措辞由[机模型纸证](MACHINES.md)衔接。所有优先权判断保留。<br>The standard-model interpretation needs external review. No priority finding is asserted. |
| 7B-U1 | 未完成 · Unfinished | [冻结清单](PHASE7B_HANDOFF.md)所列逆向形式化、一般比较和未定位阈值未解决。<br>Reverse compilation, general class comparisons and the precise threshold are outside the completed record. |

本表各行有交叉，不能相加为独立发现数量。所有 H 均以实际类型、库版本及明确的前提为限。<br>
The rows overlap. Counts must not be added as independent discoveries. Every H label is confined to its actual type, library version and hypotheses.
