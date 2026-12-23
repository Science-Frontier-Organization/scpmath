# Crossing records and the Hankel rank of two-way unambiguous automata

审查稿 · Working paper　[TW · 双向无歧义自动机的 Hankel 秩](../units/TW.md) · [版本与勘误 · Edition notes](../EDITION.md)

**TW. Draft for mathematical review.** Based on the derivation of 22 December 2026. Status C for the extension to unambiguous machines and the centered-cut bounds. Status A for the deterministic antecedent and characteristic-zero block calculation. No priority claim. No Lean coverage of this paper.

## Abstract

For every field the maximum Hankel rank of an n-state two-way unambiguous automaton, with the alphabet allowed to vary, is the same as the maximum for deterministic machines of the same state count. We give a factorization over the integers and a deterministic witness. With the last letter of a nonempty prefix fixed, an alternative factorization puts the opposite departure records in disjoint subsets. It gives a rank bound $5^n$ per letter in the unambiguous case and $3^n$ per letter in the deterministic case. The exact extrema for a fixed binary alphabet are left open.

## 1. Model and precedents

Use [Petrov and Okhotin, arXiv:2412.06283, Definition 2, pp.3–4](https://arxiv.org/pdf/2412.06283#page=3). An input is endmarked. A computation starts on the left marker in an initial state. Each transition moves one position either way and cannot cross a marker. Accepting configurations are at the right marker in a final state, with no outgoing transitions there. A deterministic machine has one initial state and partial deterministic transitions. An unambiguous machine has at most one accepting computation per input. Under these conventions a successful computation cannot repeat a configuration, since inserting further traversals of the intervening loop would give other accepting computations.

For a language L put $H_L(x,y)=1_{xy\in L}$. Rank is the supremum of ranks of finite submatrices. In particular a factorization whose middle matrix is finite bounds the rank. For $k\ge1$ let $P_k$ have its two indices in the symmetric group on k symbols, with a one if composing the two permutations gives one cycle of length k, including the fixed point convention at $k=1$. Inverting one index or changing the names of the two sets does not change rank. Denote its rank over K by $r_k(K)$.

The deterministic block formula is an established result. See [S. Petrov, F. Petrov and A. Okhotin, arXiv:2312.05909, Theorem B, p.5, Theorems 1–3, p.11](https://arxiv.org/pdf/2312.05909#page=5) and [the earlier transformation paper](https://www.sciencedirect.com/science/article/pii/S0890540122001110). We use the explicit characteristic-zero computation and asymptotics from the former. The all-field comparison below does not require the characteristic-zero calculation.

## 2. A common block matrix

**TW1.** With arbitrary finite alphabets, for $n\ge1$ and every field K, both maxima are
$$
 R_n(K)=\sum_{k=1}^n\binom nk\binom n{k-1}r_k(K).
$$
More precisely every finite submatrix for an unambiguous machine is an integral left and right product of the indicated block diagonal matrix. A deterministic witness on a finite set of prefix and suffix words gives this block diagonal matrix up to integral unitriangular changes of bases.

**Proof.** Cut between the prefix (including the left marker) and suffix (including the right marker). Use separate copies R and L of the states for arriving on the right and on the left. Add s for the initial condition and t for acceptance. For each prefix x make a relation $A_x$ from $\{s\}\cup L$ to R. Starting initially or on arrival on the left, a finite traversal of just the left part must first cross to the right in the stated output state. Define $B_y$ from R to $L\cup\{t\}$ on the right, allowing a final success wholly in that part. These definitions work for an empty prefix or suffix. All traversals record existence, even when there are many ways to realize the traversal locally.

Every alternating walk from s to t can be expanded by independently choosing its successive local witnesses. A full computation has a unique list of crossings. Thus at most one alternating successful walk exists on any input. Such a walk is simple, since repeating a directed boundary label would permit pumping. Conversely if the machine accepts there is one such simple path.

Use $U\subseteq R$, $V\subseteq L$ with $|U|=k$, $|V|=k-1$. A path with exactly these visited labels contains the edges of two bijections
$$
 \alpha:\{s\}\cup V\to U,\qquad \beta:U\to V\cup\{t\}.
$$
They form one path precisely if $\beta\circ\alpha$ with t renamed s is a single cycle. Otherwise there is a component disjoint from the s-to-t path. Let the row factor indicate $\alpha\subseteq A_x$ and the column factor indicate $\beta\subseteq B_y$. For each pair U,V their product through $P_k$ counts paths on those sets. Summing gives the zero-one Hankel matrix over the integers because there is at most one. This proves the upper bound after any base change. It would be incorrect to reduce an arbitrary count of paths to a zero-one entry over an arbitrary field.

For equality give a deterministic machine one row word for each $\alpha$ and one column word for each $\beta$, with distinct roles for letters. The left marker sends its unique initial state to a fixed state moving right. The first prefix letter sends this state right to a chosen state $l_0\notin V$. The second prefix letter sends $l_0$ right to $\alpha(s)$, sends $v\in V$ right to $\alpha(v)$, and has no other transition. Such an $l_0$ exists even for $k=n$. The one suffix letter sends members of U to the left according to $\beta$, except that the preimage of t moves right into a fixed accepting state. Other states have no move. There are no extra states. These letters and partial rules define a deterministic machine on every word regardless of the format of that word.

In the left containment matrix the only additional available edge is $l_0\to\alpha(s)$. It cannot occur in a tested bijection because that bijection must include $s\to\alpha(s)$ and is injective. Thus precisely the restrictions containing s occur. On the right the restrictions are exactly the tested subbijections containing a preimage of t. Ordering by size yields square triangular containment matrices with diagonal ones, possibly after reversing the order of one of the two factors. Both have integral inverses. This proves the assertion. $\square$

In characteristic zero the cited paper gives $r_k=\binom{2k-2}{k-1}$ and
$$
 R_n=(1+o(1))\,\frac{3\sqrt3}{8\pi n}\,9^n.
$$
Every rank over a field of positive characteristic is at most its characteristic-zero counterpart by the integer minors criterion. No formula in positive characteristic beyond the block expression is assumed.

## 3. Fixing the letter next to the cut

**TW2.** Fix a symbol a and restrict to rows ending in a. Then the rank for an unambiguous machine is at most
$$
 \sum_{2k-1\le n,\ k\ge1}\binom nk\binom{n-k}{k-1} r_k(K) \le 5^n.
$$
For a deterministic machine let r and l be the numbers of states with a right and a left transition on a, respectively. The bound becomes
$$
 \sum_{k\ge1}\binom rk\binom l{k-1} r_k(K) \le 3^n,\qquad r+l\le n .
$$
Consequently the whole Hankel matrix has rank at most one plus the corresponding exponential bound times the alphabet size. Use the lesser of this bound and TW1.

**Proof.** For $xay$ take the indicated copy of a as the central cell. Both sides know a. Record the state at this cell **just before** the first right departure, then before the next left departure, then before the next right departure, and so on, ending on the right side. A chunk that starts at a recorded departure must make the prescribed move as its first step. It may use the central cell again in further excursions to this same side and must stop at the center before the next opposite departure, or at right-marker success. The initial left chunk starts at the left marker and contains no right departure from the center. Thus all left relations use only x and a, and all right relations use only a and y. A left chunk may offer a stopping state without knowing whether the right side can continue. The following chunk enforces its first departure.

The record is unique on a successful path. Indeed the directional runs of its departures from the central cell have unique beginnings. Conversely the specified chunks concatenate to an actual computation, so at most one complete record is feasible. Now the two sets of recorded states U and V are disjoint. A repeated state even with differing departures would repeat a configuration of the same accepting computation at that cell. Apply the previous counting argument with just disjoint pairs U,V. In the deterministic case the departing direction, if present, is already fixed by a and the state. Thus U and V belong to fixed respective pools. For the estimates use $r_k(K)\le 4^{k-1}\le 2^{|U|+|V|}$. Summing over all disjoint pairs without cardinality conditions gives $(1+2+2)^n$, or $(1+2)^{r+l}$ for the two fixed pools. An empty prefix adds at most one row. $\square$

**Check on a fixed central cell.** With arbitrary surrounding letters the disjoint-pair formula can be realized with n working states and a constant number of additional format states. Use a deterministic preliminary scan checking exactly a left-table letter, the center letter a and a right-table letter. Return to the left marker in a fresh mode. A special start enters the left-table letter, which sends it right into $\alpha(s)$. On an ordinary input state the left letter uses only $\alpha|_V$ and sends the result to the center. At a a working state may move either way unchanged. The right letter sends a state in its own U to the center according to $\beta$ or right to acceptance. All unspecified moves stop without acceptance. Each table separately has disjoint U and V. An arrival at the center from the left is in the left table's U and cannot successfully return to that table, whose ordinary domain is V. The reverse statement holds on arrival from the right. Hence every formatted word has at most one accepting trajectory, also when the two tables use different sets. Invalid words fail the preliminary scan. The two restriction matrices are triangular exactly as in TW1, now indexed by disjoint pairs, giving the stated block sum for the selected rows and columns. This argument uses a growing table alphabet and a constant overhead in states. It does not establish the optimum for a fixed alphabet.

## 4. Audit boundary

The paper does not construct a one-way unambiguous automaton of the indicated rank. An upper bound on ordinary rank need not upper-bound the number of states of a one-way UFA. Nor can a machine with two successful computations be substituted into the count without accounting for multiplicity. The stronger general 2NFA lower bounds in [Petrov and Okhotin, Theorems 3–5, pp.21–23](https://arxiv.org/pdf/2412.06283#page=22) concern another source model. We make no claim of an improved general 2NFA state bound here.

A reviewer can try to refute the proof by constructing two distinct successful records inducing the same full list, by finding a tested subbijection using the spare left state, or by exhibiting a word with two successful format-check computations in the last witness. The fixed-window suggestion in the raw notes was excluded from this first proof. The [closure addendum](TW_WINDOW.md) treats the leading exponential base separately.

**中文说明。** 把一份输入在某处切开，记录机器每次从一边走到另一边时的状态。只要每份输入至多有一条成功路线，这些记录就能按使用过的状态分组精确计数。所得矩阵的最大秩与确定性机器相同。固定切口旁边的字符后，还能用同一位置不能重复成功经过的事实降低上界。矩阵秩只是一种测量方法，不能因此断言两种机器所需的状态数总是相同。

## 5. Review status

The original proof ends above. The separate [fixed-window proof](TW_WINDOW.md) is kept in a different note. See the [adversarial review](../TW_REVIEW.md) for finite and mechanical coverage.
