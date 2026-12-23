# F　匹配与奇割的单调压缩

**Matching versus odd cuts after monotone preprocessing**

[总目录 · Index](../INDEX.md) · [证据等级 · Grades](../EVIDENCE.md) · [勘误 · Corrections](../EDITION.md)

纸证待审 · Written argument for review。分项证据 · Evidence across components　A / C / F / G

## 研究问题 · Question

把图中每条可能的边看成一个开关。如果先用受限规模的“且、或”电路重编这些开关，再用任意单调判断来区分完美配对和奇割，大图上一个开关都省不掉。恰好用原数目时，大多数配对还会留下规定的图案。四个点上可以把六位压成四位，所以必须保留大图条件。

## 待核命题 · Claim for review

在 $K_{h,h}$ 或 $K_{2h}$ 上记边数为 $m$，$h$ 充分大。令 $w=\lfloor\alpha(h/\log_2^2 h)^{1/3}\rfloor$，$\alpha>0$ 足够小。若 $g$ 的每一位可由规模至多 $2^w$ 的扇入二单调电路计算，且每个完美匹配 $P$ 与奇割同色边图 $Y$ 均满足 $g(P)\not\le g(Y)$，则至少需要 $m$ 位。等号时，在均匀匹配上，除 $2^{-\Omega(w)}$ 的概率，整个输出与边的置换或普通图允许的三角形替换相符。

For $K_{h,h}$ or $K_{2h}$ with $m$ edges and all large $h$, let $w=\lfloor\alpha(h/\log_2^2 h)^{1/3}\rfloor$ for small fixed $\alpha>0$. If each coordinate of $g$ has a fan-in-two monotone circuit of size at most $2^w$ and $g(P)\not\le g(Y)$ for every perfect matching and every odd-cut monochromatic graph, at least $m$ coordinates are needed. At equality the joint output agrees on uniform matchings, up to probability $2^{-\Omega(w)}$, with permuted edges or the ordinary-graph triangle replacements.

## 证明与材料 · Proofs and supporting text

- [An exact lower bound on the number of monotone coordinates needed to encode matching versus odd cuts](../source/MATCHING_WIRES.md)

### 补充材料 · Companion notes

- [第六项独立档案 F　单调计算能否先压缩匹配与奇割](../source/F_MATCHING.md)

## 反驳入口与适用边界 · Where to challenge the proof

等号分类仅在规定分布上近似成立。负侧只有单向限制。三角形可共顶点但不能共边。检查四点完全图的小规模例外，以及单坐标规模上限是否一直保留。

Check both marginals of the single-error test, the ordinary-graph sunflower transfer, and every loss in the second approximation. At equality test disjoint pairs and four-cycles for collisions. Verify the recovery of an exponential error after coarse stability. Check the four-star map on $K_4$ directly.

Triangle families are edge-disjoint and can share vertices. Agreement is distributional on positives. There is only a one-sided joint restriction on negatives. The small-star computation for $h=2,3$ invalidates a length-free estimate. The lower bound concerns a specified monotone reduction with an arbitrary monotone final decision.

## 形式化范围 · Formal scope

无 Lean 证明。小图枚举检查了指定项族，未穷尽全部预处理电路。

No Lean proof. Exhaustive single-term checks cover $h=2,3$ and at most four edges for $h=4$. They do not exhaust preprocessing circuits.

[中文边界](../FORMAL.md) · [English scope](../FORMAL_SCOPE_EN.md) · [Lean 索引 · Source index](../LEAN_INDEX.md)

## 有限复算 · Finite checks

从仓库根目录运行。下列命令核对所选有限检验及已存的依赖图。编译全部证明请另按[指南](../REVIEW.md)执行。相关实验可能只涉及前置引理。

Run from the repository root. This checks selected finite cases and the recorded dependency graph. For a full Lean build follow the [guide](../REVIEW.md). A test may concern only a prerequisite.

~~~sh
python -I -B -X utf8 phase6/check.py --unit F
~~~

- [wires](../source/scripts/audit_wires.py) · [结果 · Reference](../source/audit/wires_results.json)

## 先例与归属 · Prior work and attribution

[中文文献笔记](../source/LITERATURE.md) · [English literature comparison](../LITERATURE_AUDIT.md) · [研究者声明 · Statement](../../RESEARCHER_STATEMENT.md)

[Cavalar et al., v2, Lemmas 1–2](https://arxiv.org/pdf/2507.16105v2#page=3) give the sunflower input for the bipartite setting. Circuit size, monotone polynomial projection and the dimension of this multi-output Boolean interface are distinct questions.
