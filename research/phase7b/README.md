# Phase 7B　存在低重读接受计算的对数空间类
**Logarithmic space with an accepting computation of bounded reread support**

[全库目录 · Catalogue](../../CATALOG.md) · [成果清单 · Register](REGISTRY.md) · [学术审计 · Audit](AUDIT.md) · [形式化 · Lean](FORMAL.md) · [交接 · Handoff](PHASE7B_HANDOFF.md)

**2026-12-23 冻结。** 本目录供独立复核。Phase 7A 暂缓。中英文如有差异，以中文为准。技术正文保留原始写作语言。本阶段没有撰写或投稿论文。<br>
**Frozen on 23 December 2026.** These are materials for independent audit. Phase 7A remains paused. Chinese governs any discrepancy. Technical documents retain their original languages. No Phase 7B paper was prepared or submitted.

## 问题与结论 · Question and findings

一台记忆很小的机器可以自己决定下一次读输入的哪一位。一条路线把同一个位置读十次，算一个重读位置。对每个应该接受的输入，只要有一条接受路线符合预算即可。对应该拒绝的输入，任何路线都不能接受。机器没有免费的已读位置表，输入地址也占存储空间。

A machine with little memory chooses which input bit to query next. Reading the same bit ten times contributes one reread coordinate. Each positive input needs one accepting computation within budget. No computation may accept a negative input. The address counts toward space and no list of past reads is available for free.

将预算类记作 $\mathcal R(k)$，二进制输入长度为 $n$。存在同一个可由确定性对数空间判定的语言 $H$，当 $k(n)\le\lfloor n/B\rfloor$ 对充分大的 $n$ 成立时，有
$$
 H\in\mathrm L\setminus\mathcal R(k),\qquad
 \mathcal R(k)\subsetneq\mathrm{NL},\qquad
 \mathcal R(k)\subsetneq\mathrm P .
$$
$B$ 是[证明 §1](PROOFS.md)中的固定整数，$2^{503}<B<2^{504}$。取零预算或线性预算 $\lfloor n/B\rfloor$ 均可。容许比例 $1/B$ 很小，结论描述渐近行为。通常机器模型的解释含纸笔论证。**一般 L 与 NL、NL 与 P 的关系均未由本阶段解决。**

Here $\mathcal R(k)$ is the class with budget $k$ on binary inputs. One fixed language in deterministic logspace witnesses all three claims above whenever the budget is eventually at most $\lfloor n/B\rfloor$. This includes zero and a small positive linear allowance. The explicit constant is asymptotic. The identification with textbook models uses a written argument. **Both L versus NL and NL versus P remain unresolved here.**

## 复核顺序 · Review path

| 关注点 · Focus | 材料 · Material |
|---|---|
| 定义和先例 · Quantifiers and prior models | [模型 · Definitions](DEFINITIONS.md) · [文献 · Literature](LITERATURE.md) |
| 继承的下界和本阶段转移 · Inherited bound and transfer | [Phase 6 C](../../phase6/units/C.md) · [缓存计数 · Counting](TRANSFER.md) · [主证明 · Proofs](PROOFS.md) |
| 统一性和轨迹 · Uniformity and traces | [机器对应 · Machine models](MACHINES.md) · [Lean 入口 · Lean entry](lean/Phase7B.lean) |
| 结构定理与边界 · Structural results and limits | [比例 · Rates](RATES.md) · [顺序和编码 · Order and encoding](ORDER.md) |
| 独立检查 · Independent checks | [依赖清单 · Dependencies](DEPENDENCIES.md) · [实际类型 · Statements](evidence/statements.txt) · [复现记录 · Replay](REPLAY.md) |

存在量词与配额有直接先例，见 [Jukna–Razborov 1998，§4，定义 16 后](https://web.vu.lt/mif/s.jukna/ftp/few.pdf#page=14)。不主张首创、同行评审通过或已解决相近而定义不同的所有问题。<br>
The existential quota has a direct antecedent in the paragraph following Definition 16 in [Jukna and Razborov (1998)](https://web.vu.lt/mif/s.jukna/ftp/few.pdf#page=14). This archive claims neither priority nor peer review. Nearby models require separate checks.

## 离线验收 · Offline checks

从仓库根目录运行。第一条核对清单，第二条重新编译并重放声明。需要 Python 3.12 和 Lean 4.19.0 自带的 Std。<br>
Run from the repository root. The first command verifies the inventory. The second rebuilds the proofs and replays declarations using Python 3.12 and Lean 4.19.0 with its bundled Std.

~~~sh
python -I -B -X utf8 research/phase7b/check.py --quick
python -I -B -X utf8 research/phase7b/check.py --lean lean
~~~

[研究者声明 · Researcher’s statement](../../RESEARCHER_STATEMENT.md) · [授权 · Licensing](../../README.md#licensing)
