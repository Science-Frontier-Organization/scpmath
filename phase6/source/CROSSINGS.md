# Long intervals and treewidth in accepting computations

审查稿 · Working paper　[CR · 读取次序、出现图与树宽](../units/CR.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. Evidence C. This is an extension of [the Boolean manuscript](BOOLEAN_ONCE_PAPER.md), with the same directed signed program model and the same explicit family. The estimates are for every sufficiently large length. No limit on the length of the walk, number of guesses, number of cycles or ambiguity is assumed. Subscripted measures here concern the $m$ data coordinates $x$, a constant fraction of the full $N$. Even the visits to every other coordinate can be ignored in the structural conclusion.

## Cr1. A multipart criterion

Fix $\gamma=2^{-40},d=2^{-84},\eta=2^{-28},\kappa=2^{-100},\lambda=d/4$ as in the manuscript. Set
$$
 q=\lceil(1/4+4\kappa)m\rceil,\quad g=\lceil\gamma m\rceil,\quad h=2q-g,\qquad
 p=\left\lfloor\frac{dm}{16\log_2(16(S+2))}\right\rfloor .
$$
First consider a sound $S$-vertex program for any sensitive $m$-bit function admitting no rectangle of side $r$ (fixed). Additional fixed input bits are allowed. Assume $p\ge8$.

An accepting walk has the following property if there is some way to do all three operations.

1. Exempt at most $\kappa m$ data coordinates, chosen on that walk.
2. Cut the walk into at most p consecutive intervals, each given one of eight colors. Intervals can be empty, and need not be equal. Each data coordinate left over is tested only in intervals of a single color.
3. The eight numbers of **distinct** nonexempt coordinates per color are at most $g,q-g,g,q-g,g,q-g,g,q-g$, respectively.

Then the number of inputs admitting even one such walk is at most
$$
 2^{(1-\lambda)m}.
 \tag{Cr}
$$
Equivalently, a small recorded list of endpoints cannot allow the nonexempt coordinates to be separated into eight groups at these capacities on more than this number of inputs.

**Proof.** Choose witnesses separately for each input. Record the exempt positions and their values at a cost of at most $(H_2(\kappa)+\kappa)m<dm/8$ bits in log counting. If there are fewer than p intervals append empty intervals at the target, in the first color. Record the colors and the internal vertices, costing at most $p\log_2(8(S+2))\le dm/16$ more. No time indices or interval lengths need be communicated. Fix the record. The restriction to $n=m-|R|$ free data bits is still sensitive at its positives and avoids the same rectangles. All of those n bits appear by sensitivity. Their set is partitioned according to colors. Any set of colors on one input and complementary colors on another can be spliced in their original time order, provided their literals agree wherever both are read. Endpoints are the same. The fixed bits keep their common values. One could equivalently concatenate the interval programs of each color on disjoint copies, since choosing one walk between each pair of recorded endpoints in any order gives the same conjunction of requirements.

Here are the two changes to Lemma 3 of the manuscript for unequal support sizes and internal repeats. Let $U(z)$ be the union for any fixed set of colors. If $z'$ agrees with z on $U(z)$, splice those intervals of z into the walk of $z'$. This valid accepting walk has to cover all free coordinates. Thus $U(z')\subseteq U(z)$. Now z agrees with $z'$ on $U(z')$, so the reverse splice gives the reverse inclusion. The support and values label is private even if the number of actual test occurrences varies without bound. For fixed U, the two complementary sets of values still give a full product of positive words. This only invokes the original program on the restricted inputs.

Next, $q/n\le1/4+6\kappa$ for large m, $g/n\in[\gamma,2\gamma]$, and $2h/n\le 1+24\kappa-2\gamma$. Use Lemma 2 with $\tau=\gamma$ at costs q (two quarters) and h (six shortened pairs). A surviving quarter label has more than $2^{n-2q-\gamma n}$ occurrences. The number of its possible supports is at most $2^{(1/2+12\kappa+\gamma)n}$. Every surviving shortened label has more than $2^{n-2h-\gamma n}\ge2^{(\gamma-24\kappa)n}$ occurrences, eventually at least r. These counts refer to the unfiltered family. An actual half support now has multiplicity at most
$$
 B=\left(\sum_{j=0}^{g}\binom nj\,2^g r\right)^2\le2^{\eta n}
$$
by specifying the removed positions and their values in each half and invoking the product argument. The exponent estimate follows from $2(H_2(2\gamma)+2\gamma)<\eta$ and fixed r. The two-list density proof of Lemma 4 starts at $Q\ge2^{-(d+24\kappa+2\gamma)n}$, and $d+24\kappa+2\gamma+\eta<2^{-23}$. All other constants are unchanged. Hence a single record contains fewer than $2^{(1-d/2)n}$ words for large m. Using $n\le m$ and the two record costs gives (Cr). $\square$

This uses exactly the mixed support argument of [the finite Lean theorem](ONCE_REVIEW.md) after grouping by colors. Grouping and the rate estimates above are paper arguments.

## Cr2. Uniform positive distribution

Use the explicit $f_N$ from §6 of the manuscript. Let $C_0=4(r^2+1)$, so $N\le C_0m$, and choose $a'=d/(1024C_0)$. For $S\le 2^{a'N}$ we have $p\ge8$ for large m. For each fixed good coefficient tuple, padding and parity bit apply Cr1. Under the uniform unconditioned input the bad tuple probability is at most $2^{-3m}$. Division by $2^{-\lceil\lambda m/8\rceil-1}$ proves that except on a fraction at most $2^{-\lambda m/2}$ of **uniform positive** inputs, **every** accepting walk fails the property of Cr1. This is a simultaneous assertion over all choices of exempt positions, endpoints, reorderings of colors and interval lengths for that walk. As always, a sound program accepting nothing is allowed. The explicit total function has polynomial-state correct programs, which must accept each positive.

## Cr3. Long-lived coordinates along a single walk

At a cut after a test call a data coordinate live if it has already appeared and will appear again. Order the m data bits by their first occurrences. Split this order into four consecutive quarters differing in size by at most one and detach the first g new occurrences from each. Make cuts immediately after the corresponding new occurrences in the actual walk, absorbing the terminal part into the eighth piece. These eight pieces introduce at most the respective capacities in Cr1. Exempt coordinates belonging to at least two pieces. If there were at most $\kappa m$ such coordinates this would satisfy Cr1. Thus on the typical inputs of Cr2 some one of the seven cuts has more than $\kappa m/7$ live coordinates.

Let $L=\lfloor\kappa m/14\rfloor$. Ignore the last L distinct first appearances up to that cut. At least L coordinates are still live whose first appearances precede those L. They are all live throughout a **common interval containing L other first appearances**. In particular, if $\ell_i$ counts the number of other data coordinates first seen strictly between the first and last tests of i (zero for a single test), then $\sum_i\ell_i\ge L^2$. The analogous sum of distances in time is at least as large. This is a property of the read schedule. A machine may forget a bit immediately and reread it from the input, so liveness here by itself gives no work-space lower bound.

## Cr4. The occurrence graph

Make an undirected graph from the data-query sequence of the walk. Each occurrence is a separate vertex. Join successive occurrences in time, and also successive occurrences of the same coordinate, ignoring loops and duplicate edges. The degree is at most four. Give each first occurrence weight one and each other vertex weight zero. Its total weight is m. There is no assumption on the number of zero-weight vertices.

For the inputs of Cr2, every accepting walk has
$$
 (\operatorname{tw}(G)+1)\log_2(16(S+2))=\Omega(m).
 \tag{T}
$$
Here the treewidth is of the actual **occurrence graph**, not of the program or its set of accepting runs.

**Proof.** There is an absolute integer $K_0$ such that in any graph of treewidth w and the displayed vertex weights one can delete at most $K_0(w+1)$ vertices so all remaining components have weight at most $\kappa m$. Indeed, use a finite tree decomposition with bags of size at most $w+1$. Assign each weighted vertex to a bag containing it. Take a weighted centroid of the tree by moving across any edge with more than half the weight on its far side until there is none. Deleting its bag leaves graph components of at most half the previous weight, by the connected-bags condition and edge coverage. Apply to the induced remaining components with weight above $\kappa m$, using restricted decompositions. There are at most $\lceil1/\kappa\rceil$ active components per round and at most $\lceil\log_2(1/\kappa)\rceil+1$ rounds. Their product suffices for $K_0$.

Suppose the deleted set Z has size at most $\min(\kappa m,(p-1)/2)$. Exempt the coordinates of all its vertices. The consecutive-occurrence edges put all visits of each nonexempt coordinate in one component of $G-Z$. Each component contains at most $\kappa m$ such distinct data bits, since their first occurrences survive. Color whole components using the eight capacities. In any order keep adding them to the current bin until the next does not fit, then start that component in the next bin. Each capacity exceeds $\kappa m$ for large m. Overflowing all eight would waste less than $8\kappa m$, impossible since their total capacity is $4q\ge m+16\kappa m$. Components of weight zero can be assigned freely.

The time path minus Z has at most $|Z|+1$ runs, each within a component. Make one interval for each run and one for each deleted occurrence, extending over ignored tests as necessary. Deleted occurrences are exempt. Thus at most $2|Z|+1\le p$ intervals suffice, contradicting Cr2. It follows that $K_0(w+1)>\min(\kappa m,(p-1)/2)$, giving (T) since $p\ge8$. $\square$

A related bound holds with **one vertex per coordinate** and edges for consecutive tests. In that graph a deletion costing the *total number of occurrences* of the deleted coordinates in place of $|Z|$ has the same implication. In particular for at most k visits per coordinate, $(\operatorname{tw}+1)k\log_2(16(S+2))=\Omega(m)$ there. One cannot silently drop k when working with that graph.

## Cr5. Limits and witnesses

A forward scan followed by the same scan in reverse has linearly many simultaneously live coordinates, yet the occurrence graph is a ladder with bounded treewidth. For example pair up the matching positions of the two scans and make bags from successive pairs. Thus Cr4 detects a limitation not detected by Cr3. Conversely repeated scans in arbitrary unrelated orders can have large treewidth. Neither the graph assertion nor the quadratic aggregate span gives a quadratic time lower bound. Padding a computation by useless scans can create large graph width, but a single low-width accepting witness would still be excluded on the typical inputs. The explicit function stays in L.
