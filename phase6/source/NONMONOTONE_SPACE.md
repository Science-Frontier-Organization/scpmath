# Uniform machines obtained from two-way state bounds

审查稿 · Working paper　[UF · 特殊空间界下的一致机器](../units/UF.md) · [版本与勘误 · Edition notes](../EDITION.md)

Draft Uf1–7, 22 December 2026 UTC. Evidence C for the proofs here. The transfer uses [Fr2](FINITE_RUNS.md), [Fr8](FINITE_RUNS_REVIEW.md) and the imported [OpenAI order-reversing image theorem, 25 September 2026, p.4, Theorem 2.1](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/An-exponential-state-lower-bound-for-two-way-nondeterministic-complementation-September-25-2026/paper.pdf#page=4). Direct predecessors for the first two finite-state tests are Theorem 1.1 of that paper and [D'Ambrosio v1, Theorem 1](https://hexagonmath.org/pdf/2612.05464v1#page=3). No claim that these external proofs are our work. All logarithms below have base 2.

**通俗说明。** 同一台机器用很少的工作纸，可以沿着只读纸带来回走。只要有一条路线到达成功状态，就接受。我们挑选一种随纸带长度变化的用纸上限。对这种上限，允许更多成功路线确实能算出更多语言，甚至只要求每份纸带上的成功路线总数有限，也会失掉一些语言。还有一个所有路线都会停机的程序，把它的答案反过来，却无法始终在同样的空间尺度内完成。第一种上限会时高时低。第二种上限只升不降，但只要求正例上至少有一条省纸的成功路线。两者都没有回答通常的双对数空间问题，也没有回答 P 与 NL 是否相等。

## Uf1. Exact conventions and results

One uniform Turing machine has one two-way read-only input head on an endmarked binary word, fixed finite control, and a fixed finite number of ordinary work tapes with unit head motions. No separate length advice, random addressing, free clock, auxiliary input head or preallocated work boundary is supplied. Start at the left marker. Measure work by the total distinct work cells visited, including the origins. Acceptance is by a finite list of configurations up through the first final state. Distinct lists count separately. Infinite branches without a final state are allowed unless a halting condition is explicit.

For a bound $s(n)\ge1$ write $\mathcal N_s$ for languages recognized with $O(s(n))$ work on **all** computations and inputs. Write $\mathcal N^w_s$ if only **some** first-final list on each accepted input must use this much space. In either case there must be no successful computation, of any space, on a rejected input. Within each model write $\mathcal F$ for the restriction that there are only finitely many accepting lists per word. Write $\mathcal A$ for the restriction that for some fixed $\delta>0$ the number is at most $2^{n^{1-\delta}}$ on all sufficiently long inputs and finite on all inputs. These are local symbols. The ambiguity bound concerns **all** successful computations of the machine, including any expensive ones. Deterministic, unambiguous and polynomially ambiguous machines all meet this last condition. No converse is asserted.

For $n\ge1$ put
$$
 h(n)=\min\{j\ge2:j\nmid n\},\qquad s_0(n)=\lceil\log(h(n)+1)\rceil .
$$
Use $h(0)=2$. Let $g(n)\ge1$ be **any** function with $g(n)=o(\log\log(n+4))$, and put $s_g(n)=\max\{s_0(n),g(n)\}$. In particular these bounds can tend to infinity. All these upper bounds are $O(\log\log(n+4))$.

**Theorem U.** For each $s=s_0$ or $s_g$,
$$
 \mathcal A_s\ \subsetneq\ \mathcal F_s\ \subsetneq\ \mathcal N_s ,
 \qquad
 \mathcal A^w_s\ \subsetneq\ \mathcal F^w_s\ \subsetneq\ \mathcal N^w_s .
$$
One fixed language V, recognized with strong space $O(s_0)$ by a machine halting on every branch, is outside $\mathcal A^w_s$ and has complement outside $\mathcal N^w_s$. Another single language U in $\mathcal N_{s_0}$ is outside $\mathcal F^w_s$. On $s_0$ the exclusion for V also holds for ambiguity $2^{o(n)}$ with finite counts on every input. In particular these strong and weak nondeterministic classes are not closed under complement, and for these bounds deterministic space is strictly contained in nondeterministic space. Membership of a deterministic language in the latter class is immediate under the same space convention.

**Theorem W.** Let $H_1=16$, $H_{i+1}=2^{H_i}$ and set
$$
 t(n)=\log H_i\quad(2^{H_i}\le n<2^{H_{i+1}}),\qquad
 t(n)=4\quad(n<2^{16}).
$$
This is a nondecreasing integer-valued unbounded function. Then
$$
 \mathcal A^w_t\ \subsetneq\ \mathcal F^w_t\ \subsetneq\ \mathcal N^w_t ,
 \qquad \mathcal N^w_t\ne \operatorname{co}\mathcal N^w_t .
$$
For this t the strong class $\mathcal N_t$ is exactly the regular languages. The proofs give explicit binary languages. Neither assertion says that $\mathcal N_{\log\log n}$ fails to be closed under complement.

## Uf2. What the transfer must preserve

Fix a target machine M and an integer r. Truncate each of its work tapes to the interval $[-r,r]$ relative to its origin (intersect with the legal tape for a one-sided tape). Suppress moves leaving these intervals. Any accepting computation using at most r total distinct work cells survives. Every accepting list in the truncated machine is a genuine accepting list in M, even if it has used more than r cells in total. Including control, work contents and head locations in a single state gives a 2NFA with at most $2^{a_M(r+1)}$ states, for a constant $a_M$. The input position is represented by the single input head. A fixed-width work band may also be padded by unused blanks without introducing different initial configurations.

For any finite logical alphabet $\Sigma$, choose **nonempty** physical binary words $d(\sigma)$ for its letters and an arbitrary fixed binary prefix p. There is a 2NFA on logical strings z, of at most a constant times the truncated state count plus a constant, recognizing the behavior on $p\,d(z)$, with an **injection**
$$
 \{\text{successful lists of the compressed 2NFA on }z\}
 \hookrightarrow
 \{\text{successful lists of M on }p\,d(z)\}.
 \tag{U1}
$$
State cost is independent of the lengths of p and of the code words. This is an existence statement for a different finite table for each fixed coding and r. No such table is advice to the original uniform machine.

To see this, fuse the left marker with p as one segment. Use each letter code as a segment and the right marker as one segment, including when z is empty. The logical automaton stores at a segment entry the state and the side of entry. Its initial entry is the start of the fused left marker. On that segment's logical symbol include one transition for every attainable first exit before acceptance, moving to the adjoining logical cell and remembering the entering side and the new state. If a final state can instead first be reached inside the segment, including at its entry, allow a stay to a single accepting state. Never allow an exit beyond the two physical markers. This is an ordinary 2NFA transition table. An accepting list decomposes at crossings and therefore gives a logical list. Conversely, realize each logical step by a fixed representative finite segment computation for the chosen entry and outcome. A physical input-head trajectory and the fixed boundaries uniquely determine its logical boundary trace, including the last within-segment acceptance. Thus the chosen expansions of different logical lists are different. No assumption about determinism or absence of within-segment loops is needed. Discarding distinct within-segment realizations only decreases the count.

In particular no ambiguity is obtained for free from a long prefix, two visits on opposite sides of a one-symbol segment, or zero-cost loops in empty segments. Segments are nonempty, the arriving side is fixed by the previous move, and the initial side is fixed. Allowing a false negative because all short computations failed is precisely the lower-bound event below.

## Uf3. Three bounded tests

Let $V_h$ over the alphabet of all relations on h points accept a list of relations iff its product is nonempty, with the empty product equal to identity. Let $U_h=L_h$ be the binary source of [Fr1–3](FINITE_RUNS.md). There is an absolute $\alpha>0$ such that for all large h and every 2NFA of $S\le 2^{\alpha h}$ states the following tests apply. It is convenient to use
$$
 B_h=2^{\,2^{\lfloor h/4\rfloor}} .
$$
For example $\alpha=1/1024$ suffices.

1. Correctness on all words of at most $B_h$ letters for $\overline{V_h}$ is impossible.
2. Correctness for $V_h$ on all words of at most $k B_h$ letters implies at least $2^k$ first-final lists on some such word, for every integer $k\ge1$.
3. Correctness for $U_h$ up to $B_h$ bits implies infinitely many first-final lists on some such word.

For 1, let $P=2(S+1)$, $Q=2^{P^2}$. Apply the short comparison of [Fr8](FINITE_RUNS_REVIEW.md) using the single relation letters as generators. The numerical hypothesis of Fr2 fails for the small automaton in the sense that $P<2^{\lfloor(h-2)/127\rfloor}$. Thus there are words u and v of at most Q letters with nested target diagrams $\tau(u)\subseteq\tau(v)$ and a pair $(a,b)$ in the product for v only. Prepend the singleton relation $\{(1,a)\}$ and append $\{(b,1)\}$. Correctness for the complement requires acceptance on the u test and rejection on the v test, impossible by diagram inclusion. The lengths are at most $Q+2$.

For 2, reserve a point z. Apply the same argument on $h-1$ points with each relation letter extended by the isolated loop at z as the actual input symbol. The empty word acts as identity also on z. Append a mandatory full identity letter to both slots to guarantee nonempty physical segments, preserving both comparison and products. Use the following three bracket letters around two slots:
$$
 \{(1,a),(1,z)\},\qquad \{(b,z),(z,a)\},\qquad \{(b,1),(z,1)\}.
$$
All of $1,a,b$ are ordinary points different from z, and need not be distinct from each other. A bracketed pair has product $\{(1,1)\}$ if at least one slot contains $(a,b)$ in its ordinary product, and empty product relation otherwise. In k consecutive pairs, choose in each pair independently one slot v and the other u. The $2^k$ words are accepted. Take one successful traversal on each, normalizing first success by the forced sweep in Fr2. Keep the sequence of entries and exits for the fixed list of bracket and slot segments, including the markers. They are all realizable with all slots v. If two traces coincide, there is a pair in which the two choices differed. The common trace would work with both slots u there and every other slot v, since each of those two u slots was used in one of the traces. This would accept a rejected word. Thus all traces differ, and the all-v word has at least $2^k$ different accepting lists. A full run determines the trace with these fixed boundaries. This adapts the two-slot argument of D'Ambrosio to ordinary product liveness. Test lengths are at most $k(2Q+5)$.

For 3 use Fr8. Both numerical alternatives there fail for all large h by the choice of $\alpha$. Its bound $C_0 h^4 P^4 Q^2$, as well as $2Q+5$, is at most $B_h$ for all sufficiently large h, since $P^2=O(2^{2\alpha h})$. This is why a fixed finite range of lengths will suffice.

## Uf4. Strong uniform sources

For positive n the selector $h=h(n)$ can be computed by scanning to measure n modulo successive candidate integers starting at 2. Store just a candidate and a residue, returning to the left marker after each test. Stop at the first nonzero residue. Test emptiness first. This is deterministic strong $O(\log(h+1))$ work with halting on every input. To bound h, put $m=h-1$. Then $\mathrm{lcm}(1,\ldots,m)$ divides n. Every binomial coefficient $\binom mj$ divides this least common multiple. For each prime p its valuation is the sum over powers $p^e\le m$ of
$$
 \lfloor m/p^e\rfloor-\lfloor j/p^e\rfloor-\lfloor(m-j)/p^e\rfloor,
$$
each term 0 or 1, and this number of powers is the valuation of the least common multiple. Consequently $n\ge2^{h-1}/h$. This gives the claimed upper bound on $s_0$. This selector is classical, see Uf7.

Use two-bit tokens $00,01,10$ for a logical 0, a logical 1, and a blank. Reject an odd physical length or a token 11. After computing h, validate all tokens. Ignore blanks to give a binary string y. Define U by $y\in U_h$. Define V by taking y in successive $h^2$-bit row-major tables of relations on h points and testing $V_h$ on that list. For V reject incomplete tables. Empty y has the specified empty-product behavior in V. The complement of V includes malformed strings. All lower-bound tests have valid syntax.

The source for U stores the bounded index and mode of Fr3 in $O(\log(h+1))$ space. Moving to a neighboring logical bit skips blank tokens deterministically to the appropriate next nonblank token or endmarker. The finite control in Fr3 is uniform in h, using increments, decrements, bounded comparisons, rotations by one and four fixed register operations. On malformed logical entries it rejects the affected branch according to the same fixed implementation. It never has to generate a switch or fill a long table. All branches stay within the strong bound. For V, guess an initial point, then one new point per table and check the specified bit with two bounded counters, advancing through the table. Equivalently select a successor along the scan of the row. Verify the end of the last table. All branches halt and use strong $O(\log(h+1))$ work. There is an accepting branch exactly when the product is nonempty.

## Uf5. Restriction to fixed lengths of the selector

Fix any large odd prime h, $R=(h-1)!$ and $J=h!$. For every $n\equiv R\pmod J$, $h(n)=h$, because all smaller positive integers divide R and J but h does not divide R. Use $R+\ell J$ blank **bits** as a prefix, grouped into tokens 10, for any integer $\ell\ge0$. Each bit of $U_h$ or each relation letter of $V_h$ is coded in exactly J physical bits, with its required logical data first, then blank tokens. These numbers are even and J eventually exceeds $2h^2$. Thus on **every** coded word we obtain exactly the appropriate slice of U or V, including the empty logical word.

Fix a proposed target M for U, V or $\overline V$. By Uf2 choose $c_M>0$ small enough that truncating at $r=\lfloor c_M h\rfloor$ and compressing produces a 2NFA of at most $2^{\alpha h}$ states for all sufficiently large h. On every coded negative for the target this 2NFA is correct. It is correct on the positive tests if each has some accepting path using at most r total work. Apply Uf3.

* For U with finite successful counts, or for $\overline V$ with no count restriction, **for every sufficiently large prime h and every $\ell\ge0$** some positive coded input of length at most $R+\ell J+J B_h$ requires more than r work on **every** accepting computation. Indeed otherwise the compressed machine is correct over the tested range and contradicts Uf3 and (U1). This also shows why taking an arbitrarily long fixed prefix is legitimate. For $s_0$ there are such witnesses beyond every length threshold at each of those h.
* For V and each k one has a positive with this work obstruction or a positive with at least $2^k$ accepting lists, at lengths at most $R+\ell J+J k B_h$. For $s_0$, if a weak target existed, fix h large enough for its bound to be below r throughout the progression. As $k\to\infty$ the all-v test grows linearly in k, with a factor depending on the fixed h and machine. By (U1) this rules out finite counts of growth $2^{o(n)}$.

For $s_g$ take $\ell=0$ and $k=K_h=2^{2^{\lfloor h/2\rfloor}}$. Throughout the test range
$$
 R\le n\le R+J K_h B_h,\qquad
 \log\log(n+4)=O(h),\qquad s_g(n)=o(h)
$$
uniformly along these coded lengths. Indeed R tends to infinity, $\log J=O(h\log h)$ and $g(n)/\log\log(n+4)$ tends to zero. Furthermore $\log n\le (1+o(1))\log K_h$ since $\log B_h=o(\log K_h)$. Thus $K_h> n^{1-\delta}$ throughout this range for every fixed $\delta>0$ and all sufficiently large h. All three weak targets asserted impossible in Theorem U contradict the tests. These arguments also cover every stronger restriction listed there. Prime h need only be arbitrarily large. No prime density estimate is used.

## Uf6. Nondecreasing bound under the weak convention

Here h ranges over the sequence $H_i$. Put the parameter in an input prefix rather than deriving it from the length. Use a constant four-token alphabet, encoded in equal two-bit tokens. Two are binary digits, one a separator and one an end-of-header token. The header consists of $1^h$, a separator, then the complete list of h-bit binary integers from zero to $2^h-1$ in order, separated by single separators, followed by the end token. Each integer has exactly h digits, most significant first. Arbitrary binary digits follow the header. A legal header is unique for h and has physical length between $2^h$ and $O(h2^h)$. Reject illegal encodings.

The header has a deterministic halting verifier using $O(\log(h+1))$ work on valid headers. Count the initial digits, keeping h. Test membership in the sequence by replacing a power of two larger than 16 by its exact binary logarithm until reaching 16 or failing the test. Check each field width, the all-zero initial field, the all-one final field and the absence of any earlier all-one field. For adjacent fields compare each bit of the second with the corresponding bit of the first flipped exactly when the less significant suffix of the first is all ones. A constant number of indices bounded by h suffice, returning to the left separator of the pair between bit comparisons and then advancing by one field. No field index is needed. Reject overflow and missing separators. This is a finite, halting procedure, also on malformed inputs, though the work used before rejection there can exceed the prescribed bound.

Define $U'$ and $V'$ on the remaining digits by $U_h$ and the row-major $V_h$ convention of Uf4. Use the end-of-header token as the left marker of the data. The two machines use weak $O(t(n))$ space since an accepted input has $n\ge2^h$. The machine for $V'$ halts on every branch. The fixed header can now be fused into the compressed left marker. Code each logical bit by its digit and each relation by $h^2$ digits. For all $h=H_i$ large, all the Uf3 tests with $k=K_h$ lie inside
$$
 2^h\ \le\ n\ \le\ C(h2^h+h^2 K_h B_h)\ <\ 2^{2^h}.
$$
Hence $t(n)=\log h$ throughout. As in Uf5, $K_h>n^{1-\delta}$ for every fixed $\delta>0$ eventually, throughout the tests. The truncation and injection prove Theorem W's weak statements.

To see why no corresponding strong claim holds for this t, suppose a machine used at most $C t(n)$ work on every computation, increasing C to cover small inputs. If its total work over all inputs were unbounded, for each integer r some computation would reach work r. A 2NFA with $2^{O_M(r)}$ states can recognize whether such a prefix exists on a given input. Keep the contents and positions in the r bands, and leftmost and rightmost visited positions on each work tape to declare success upon first reaching r. Remove ordinary accepting continuations that are not legitimate machine steps. For a nonempty 2NFA language with q states a shortest accepted word has length at most $2^{4(q+1)^2}$. Otherwise two prefixes have the same normalized diagram and the intervening letters can be deleted, preserving the full diagram and acceptance. Thus some input of length at most $2^{2^{O_M(r)}}$ reaches r. Taking $r=\lfloor C\log H_i\rfloor+1$, this length is less than $2^{2^{H_i}}$ for large i, and the allowed work is at most $C\log H_i$. Contradiction. Constant total work gives a fixed 2NFA, whose finitely many diagrams yield a one-way DFA by accumulating its prefix diagram, proving regularity. Regular languages clearly satisfy the bound.

## Uf7. Audit, precedents and limits

* The least-nondivisor selector is classical. See [Kozen, Theory of Computation, Lecture 3, p.20](https://hep.tsinghua.edu.cn/~liwj/Kozen.pdf#page=30). The elementary valuation estimate in Uf4 avoids an asymptotic prime theorem. [Geffert, SIAM J. Comput. 1991](https://epubs.siam.org/doi/10.1137/0220031) treats the obstruction to unbounded monotone nondeterministic space constructibility at these small scales. Here t is used as a mathematical upper bound, never as a number handed to a machine.
* [Liśkiewicz and Reischuk, ECCC TR95-005, pp.2–5, Theorems 1 and 3](https://eccc.weizmann.ac.il/report/1995/005/download/#page=4) explicitly single out the first level when treating sublogarithmic alternation and closure. See also the [journal version](https://epubs.siam.org/doi/10.1137/S0097539793252444). The present $s_g$ can have arbitrarily large dips below every fixed positive multiple of double logarithm, and t has the same issue. Neither theorem covers the usual range $\Omega(\log\log n)\cap o(\log n)$. No identification of complementation with a universal acceptance convention in the presence of infinite branches is being made.
* The local nonclosure for V needs only the order bound of Fr2 or, for $s_0$ alone, the language lower bound of [OpenAI Theorem 1.1](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/An-exponential-state-lower-bound-for-two-way-nondeterministic-complementation-September-25-2026/paper.pdf#page=1) after compression. The two-slot mechanism for the smaller ambiguity class comes from [D'Ambrosio](https://hexagonmath.org/2612.05464v1). The exclusion of finite counts per word uses the separate productive-loop theorem Fr. An exponentially growing but finite number of runs on each word would not prove this last exclusion.
* The same argument still excludes a weak target whose number of **low-band** accepting lists alone meets the respective bound. More precisely, for each sufficiently large tested h it suffices to bound lists remaining inside the work intervals of Uf2, which use at most $O_M(c_M h+1)$ total cells. If only a single distinguished witness were counted, the injection could give no such contradiction.
* The length cost is substantive. The present abstract ceiling has $\log\log D(h,S)=O(\log S+\log\log(h+4))$. With an unknown constant multiplying the allowed $\log\log n$ work, a truncation to $\log S$ work need not be correct on all those tests. An estimate of the form $\log\log D=o(\log S)$ along suitable parameters, controlling all substitutions, would remove this particular circularity for U and the complement test. The trivial polynomial-length clock bounds how far this line can go for loop elimination.
* Higher than constant input-alphabet costs, multiple independently moving input heads, charged versus uncharged certificates, or a free position counter would change Uf2. The upper simulations use only a fixed binary tape. There is no ordinary logspace separation here and no conclusion about P versus NL. These are restricted **uniform space** conclusions under the explicitly stated bounds. The corresponding general branching-program time expansion remains available.
* No global originality or external verification is implied. The source and target quantifiers, including their asymmetry on negative inputs, are essential. A direct independent audit should try to break (U1), the two-slot bracket test, or the simultaneous length estimates in Uf5 and Uf6 first.
