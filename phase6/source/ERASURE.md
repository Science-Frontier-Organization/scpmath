# Can high entropy of the inputs make the exterior records dense?

审查稿 · Working paper　[AD · 自适应重数与编码障碍](../units/AD.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. A combinatorial obstruction to a proposed strengthening of [Sm](STEMS.md). Evidence B and C, following the fixed-composition capacity argument in [Ca1–3](CUT_CAPACITY.md). No branching program is constructed.

## Er1. An exact rate for adaptive deletion

Fix an alphabet T of nonempty subsets of a finite set of pieces $[p]$ and a rational distribution $\lambda$ on T. Each binary string x of a collection has an associated sequence $e_x(i)\in T$ of length n with relative frequencies $\lambda$. Interpret $e_x(i)$ as all pieces touching coordinate i. For each allowed erasure $A\subseteq[p]$, set
$$
 U_x(A)=\{i:e_x(i)\subseteq A\},\qquad u(A)=\sum_{E\subseteq A}\lambda_E .
$$
Require that for every ordered pair of distinct words x,y and each such A there is a coordinate outside $U_x(A)$ on which the words differ. In other words no other word of the collection can be obtained by arbitrary changes confined to the erased coordinates of x. For a nonempty family of allowed erasures, put $a=\max_A u(A)$. Then the asymptotic base-two logarithmic rate of the largest collection, along admissible lengths, is
$$
 R(a)=
 \begin{cases}
 1,& a\le 1/2,\\
 H_2(a),&a>1/2.
 \end{cases}
$$
The maps are allowed to depend on the entire word. No assumption about reading order is needed.

**Upper bound.** For a maximizing A the literal indicator of the word outside its erased set is a multilinear polynomial of degree $(1-a)n$ that is one at that word and zero at the other words. The functions are independent on the collection. For $1-a<1/2$ use the number of squarefree monomials up to that degree and the binary entropy estimate. For the remaining range count all words.

**One erasure, at a common type.** For each E require both pairs $(0,E),(1,E)$ to occur $\lambda_E n/2$ times. Take n through multiples large enough to respect the integer counts below. Split the positions in two equal halves.

1. When $u=u(A)\le1/2$, take all words of weight $n/4$ in each half. In the first half assign all E contained in A to $un/2$ one positions, and in the second to $un/2$ zero positions. Each such E gets $\lambda_E n/2$ of the indicated positions in each half. The remaining positions can be filled with the other E's to attain the joint type since precisely $(1-u)n/2$ of each bit remain. A change only in erased positions can only decrease weight in the first half and increase it in the second. At constant weights it is trivial. The rate is one.
2. When $u>1/2$, take words with $(1-u)n/2$ ones in the first half and as many zeros in the second. Use exactly these positions for all E **not** contained in A and their complements for all E contained in A, distributing proportionally within each class. Again the joint type is the same. An alteration confined to erasures has a single direction in each half. The rate is $H_2(1-u)$. The case $u=1$ gives a single word.

**Joining all erasures.** On the common type class act by permuting coordinates. The required relation for an ordered pair is witnessed by one index, and survives concatenation in any block where the two block words exhibit the relation. To join two families of requirements, cover the type class of size V separately by translates of the two codes, each of size at least K. A greedy cover uses at most $L=\lceil(V/K)(1+\ln V)\rceil$ groups per family, assigning each word to just one group. Treat each typed word as an edge from its first group to its second. For t blocks, independently insert a random permutation of L between successive layers. The expected number of permitted sequences is $V^t/L^{t-1}$. Fix permutations attaining this, and the first and last group, keeping at least $V^t/L^{t+1}$ sequences. The first block of disagreement witnesses the first family in both directions and the last witnesses the second. Distinct typed sequences therefore also have distinct bit sequences. The logarithmic rate tends to at least the smaller one as the block length and t grow, with logarithmic covering overhead per block. Iterate a fixed finite number of times. To fill all sufficiently large admissible lengths repeat a fixed long code and use a common typed suffix of bounded length for the remaining frequencies. The common joint type was needed only in the block construction. This proves the formula.

## Er2. Consequences and limitations

For any fixed k and $p\ge k$, take T to be the k-subsets of $[p]$, all equally likely. Each piece touches $kn/p$ positions and every coordinate occurs in exactly k pieces. The rate stays one for all erasures of at most b pieces simultaneously whenever $\binom{b}{k}\le\binom pk/2$. This includes the choice $b=\lfloor p/2\rfloor$. In a rate-one collection every exterior word on any of those cuts identifies the whole member uniquely. If $\binom bk>0$, take a fixed A with b pieces. The exterior subcubes have size $2^{u(A)n}$ while intersecting the collection in just one point each. Their mean multiplicity on the entire cube is $2^{(u(A)-o(1))n}$. The subgroup can even be placed in an arbitrary large positive set by translating all binary words by one common XOR mask and averaging. For a positive set of density $2^{-o(n)}$ this retains rate one. The statement about intersection then refers to the retained collection.

Hence high entropy plus exact equal visit counts and all choices of small deletions do **not** suffice to supply the global partition of exterior cylinders from the deterministic proof. This is a limitation of that proposed step. For k equal to one the actual program result [C](C_BOOLEAN.md) already beats this obstruction by using local replacement and private labels. The adaptive maps above do not necessarily give privacy of small individual pieces, let alone soundness under simultaneous replacement of several different pieces. Exponentially many words of high rate may still be an exponentially small fraction of a fixed support if the loss is linear. Here rate one means only a sublinear loss in the exponent. This is not a subexponential state upper bound.
