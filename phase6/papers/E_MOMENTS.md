# Exact moments of the leaf profile of an expanded ordered DAG

审查稿 · Working paper　[E · 均匀压缩树的解压规模](../units/E.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Review draft E, computational companion to [the asymptotic paper](../source/DECOMPRESSION.md). Proof source [Mt1–4](../source/MOMENTS.md).*

## 1. Statement

Fix an arity $k\ge2$ and an integer $p\ge0$. The reachable rooted ordered DAG has $n$ internal vertices, $k$ ordered children per internal vertex, and one shared leaf. In the relaxed model child tuples may coincide. In the compacted model distinct vertices must expand to distinct trees. This amounts to forbidding repeated ordered child tuples, inductively in completion order. Objects are counted up to rooted order-preserving isomorphism. Let
$$
 L_q(T)=\sum_{\ell\text{ leaf}} q^{\operatorname{depth}(\ell)}
$$
where depth counts edges, $q$ is a nonnegative integer and zeroth powers equal one. For either model we can compute all totals
$$
 \sum_{G:\,|G|=n} L_q(\operatorname{expand}G)^j,\qquad 0\le j\le p
$$
using $O_{k,p}(n^3)$ integer arithmetic operations on integers of $O_{k,p}(n\log(n+2)+n\log(q+2))$ bits for $n\ge1$. The zeroth total counts objects. At $q=1$, divide by this count for moments under the uniform law. Internal counts follow by $(L_1-1)/(k-1)$. With formal $q$ the degree is at most $np$, so $np+1$ evaluations also suffice for interpolation at additional cost.

## 2. Closing the recursion

Run the canonical depth-first traversal, keeping a library of vertices completed so far. The shared leaf, of value 1, is present initially. On a first visit to an internal vertex, traverse its children in order before inserting it. Later visits become pointers. A repeat of a pending ancestor would be a cycle. Conversely every ordered series of such library choices describes a unique object because first visits and completion order can be recovered. This is the postorder encoding of §2 of the asymptotic paper. Sampling topological numberings uniformly would give different weights.

Let $c$ be the current library size, including the leaf. It is closed under taking children. Let $P_a$ be the sum of the $a$th powers of the library values, $P_0=c$, and $P_\pi$ the product indexed by a nondecreasing list $\pi$ of positive integers of weight $|\pi|$ equal to their sum. Empty products equal one. Primes refer to the library at the end of the extension. Use polynomials in the initial power sums for two totals.

* $D(i,c,j,\pi)$ sums $z^jP'_\pi$ over extensions by one subtree with $i$ new internal vertices and root value $z$.
* $E(h,t,c,u,\pi)$ sums the $u$th power of the sum of $h$ successive root values times $P'_\pi$ for ordered forests with $t$ new internal vertices in total. A later tree may use an earlier root.

Only $1\le h\le k$ and $j+|\pi|,u+|\pi|\le p$ are needed. The polynomial weight is bounded by the corresponding sum. A pointer may choose any member, hence $D(0,c,j,\pi)=P_jP_\pi$. Also $E(1,t,c,u,\pi)=D(t,c,u,\pi)$.

For $h>1$ choose $a$ of the $t$ new vertices in the first $h-1$ subtrees. Expand the power of the sum binomially, assigning exponent $j$ to the last. Write $D(t-a,c+a,j,\pi)=\sum_\nu d_\nu P_\nu$ in the library just before that tree. Its contribution, summed over $a=0,\ldots,t$ and $j=0,\ldots,u$, is
$$
 \binom uj\sum_\nu d_\nu E(h-1,a,c,u-j,\nu).
$$
The bound $|\nu|\le j+|\pi|$ ensures closure.

For $D(i,c,j,\pi)$ with $i>0$, let $\widetilde P$ denote the sums just before the last root is inserted. In $P'_a=\widetilde P_a+z^a$ choose a term at each **position** of $\pi$, preserving multiplicities even for equal indices. If $\rho$ lists the retained sums and $u=j+|\pi|-|\rho|$, the term contributes
$$
                  q^u E(k,i-1,c,u,\rho).
$$
In the compacted model there is one correction, when $i=1$. All children are then pointers, and the $c-1$ previous non-leaf tuples must be excluded. For each excluded tuple the child sum multiplied by $q$ is already its library vertex's value. Subtract from each term
$$
 P_\rho\begin{cases}
 c-1,&u=0,\\
 P_u-1,&u>0 .
 \end{cases}
$$
There is no extra factor of $q^u$ on this correction. When $i>1$, the last newly completed internal child cannot have appeared in any earlier tuple. Remaining children after it are pointers, which create no tuples. Hence the new root tuple is fresh. Restrictions inside the subtrees were already enforced.

## 3. Size and checks

A call from a root to a forest decreases the number of new internal vertices. In forest splitting that number can stay unchanged but the number of trees decreases or a root call is reached. Start at $D(n,1,j,\varnothing)$ with all $P_a=1$. At fixed $k,p$ there are constantly many index types and monomials, $O(n^2)$ pairs of library size and new count, and at most linearly many splits per state. To control the intermediate bit lengths even with cancellation, expand the recurrence and replace signs by absolute values. Each local expansion has $O_{k,p}(n+1)$ choices and factors bounded by $O_{k,p}((n+1)(q+1)^p)$. Each term has $O_k(n+1)$ local steps because the new counts split additively and each new vertex produces at most $k-1$ forest splits and $k$ child slots. The correction can end a term early. This proves the asserted bit bound.

For binary $n=6$ the counts and first leaf totals are $(18628,264262)$ relaxed and $(14487,217062)$ compacted. The [finite enumeration](../source/scripts/audit_moments.py) checks several arities at $q=0,1,2,3$. The [independent topology check](../source/scripts/audit_topology.py) deduplicates topological labels. These checks test the implementation. The concentration theorem and its analytic proof do not depend on fitting the computed moments.
