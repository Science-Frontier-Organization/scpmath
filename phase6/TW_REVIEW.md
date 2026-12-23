# Adversarial review of TW1–4

辅助记录 · Companion　[TW · 双向无歧义自动机的 Hankel 秩](units/TW.md) · [版本与勘误 · Edition notes](EDITION.md)

Internal check by the same AI system in a distinct pass. No independent human reviewer has signed off. [First proof](papers/TW_HANKEL.md) and [fixed-window extension](papers/TW_WINDOW.md).

## Where a counterexample would matter

| Vulnerable point | Attempted failure and resolution |
|---|---|
| Distinct computations versus paths of labels | A full computation determines its crossing list. At a central cell use the beginnings of the alternating runs of departure directions. For a window use the first visit to the chosen level in each through segment. Choosing any visit would overcount. |
| Spare port reused as an ordinary entry | The extra port supplies the same outgoing edge as the start. A tested partial bijection already contains the start and cannot duplicate its destination. The binary realization has a dedicated initial channel. |
| Arbitrarily many returns separate through segments | The graph of first exits includes every return edge. Only the endpoints of through segments are selected. An extra edge to the end of a different through segment skips an exterior visit or gives a productive repetition. |
| A high-degree partner may have been removed | The earliest selected vertex of excessive degree is taken across both pools. Only nonchosen vertices are deleted. A matching fitting the outcome has both named vertices and therefore their edge. Deleted earlier competitors are absent. This proves the converse required for transcript uniqueness. |
| Requiring recorded vertices is a global condition | Inclusion-exclusion is over through endpoints only. In a summand a forbidden endpoint may still occur in a returning visit. |
| Unique through paths may cease to be unique under rerouting | No maximum-flow routing assertion is needed. Each candidate has a unique first-exit path. If two opposite paths share first marks at two levels they give a nonempty internal loop. Unit moves force opposite first-visit orders. Later revisits are irrelevant. |
| Local reassembly could glue incompatible halves | The continuation stays inside the window until its specified opposite exit. The entrance prefix stops at first attainment before any exit. Their meeting configuration is identical. No memory outside a configuration constrains the future. |
| Alphabet size hidden in a state | The binary witness has m real forward states, 3 auxiliaries, m−1 reverse states and one start, exactly $2m+3$. In particular, the auxiliary orbit of A is disjoint from the real orbit. |
| Field characteristic changes a path count | The successful record count is zero or one over the integers and inclusion-exclusion is integral. Only the characteristic-zero lower bound uses the central binomial rank evaluation. |
| Bases 3 and 9 appear incompatible | The table alphabet of TW1 grows. The window argument pays a factor $a^w$ and treats a as fixed. No exact finite-n formula for fixed alphabets is claimed. |

## Finite checks and Lean boundary

[Checks](tools/check_tw.py) and [record](evidence/tw.json) supply evidence F. They enumerate all simple bipartite terminal graphs with side lengths 2 and 3 for every threshold from 1 through the side length. In 10,294 matching-set and threshold cases, exactly one transcript fits and inclusion-exclusion gives one. The traversal checks cover all 64 one-state windows of length 3 and 65,536 two-state windows of length 2, plus 5,000 sampled larger windows with seed 202612222341. Saturated path counts distinguish zero, one and at least two realizations. All 18,432 candidate opposite pairs shared at most one first mark. Whole-alphabet ranks for n through four agree with the block formula over three prime fields. With $m=4$ the two binary generators realize all 209 partial injections. The 136 by 136 selected matrix has ranks 96, 132 and 132 modulo 2, 3 and 101. No exhaustive check of automata on all words or proof of asymptotics follows.

[Lean source](formal/TWWindow.lean) adds exactly two statements. Given a strict reachability relation, order of first marks in the two orientations, uniqueness of a forward mark for the same terminal pair at a fixed level, and absence of internal cycles at forward marks, no_two proves that one opposite pair cannot share two distinct marks. Given lists of allowed neighbors of length at most d, the start pool size at most $2n$, and the incidence consequences of a common mark, shared_bound proves the $2nd^3$ estimate for a list of distinct common marks. It uses counting utilities of the unchanged [Semantic.lean](source/lean/Semantic.lean). The automata interpretation, transcript construction, inclusion-exclusion, matrix rank, permutation generators and asymptotics remain on paper. Neither TW1 nor TW2 is a Lean theorem here. [Fresh replay](evidence/tw_clean.json) used Lean 4.19.0 with no local project cache and repeated the finite audit in a fresh Python environment.

~~~text
python -I -B -X utf8 phase6/tools/review_tw.py lean
~~~

## Prior work and attribution still to check

The accessible introduction to [Petrov and Okhotin, Information and Computation 295, article 104956](https://www.sciencedirect.com/science/article/pii/S0890540122001110) discusses the one-way UFA simulation of both source types and separately the rank optimality for the deterministic witness in §§4–5. [Petrov, Petrov and Okhotin, arXiv:2312.05909](https://arxiv.org/pdf/2312.05909#page=11) compute the block rank and the base-9 estimate. [Petrov and Okhotin, arXiv:2412.06283](https://arxiv.org/pdf/2412.06283#page=3) give the precise endmarker conventions and study general nondeterministic sources. [Geffert and Okhotin, CIAA 2025](https://doi.org/10.1007/978-3-032-02602-6_13) have a base-3 state cost for translation to nondeterministic one-way machines over small alphabets. Only the institutional abstract of the latter and relevant publisher excerpts of the 2023 article were accessible here. An existing bound on a nondeterministic state count alone does not calculate ordinary rank. Check the full constructions before assessing priority. No originality assessment is made.

**摘要。** 这次审查检验了重复记账、误把回头访问当成穿越，以及把字母表大小藏进状态的风险。该推广已形成完整纸证候选。Lean 只确认了两个关于相遇次数的有限结论。没有把数值测试或本轮自审称为同行评审。
