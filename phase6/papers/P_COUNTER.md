# Linear negative cost for a monotone language in deterministic logspace

审查稿 · Working paper　[P · 低空间语言中的负测试反例](../units/P.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Review draft P. Sources [original linear proof](../source/LINEAR.md) and [earlier balanced-cut construction](../source/DUAL_CUT.md). The inputs below are deletion bits. A negative query sees an edge that was retained.*

## 1. Claims

There is an explicit total monotone family $U_M^*$ in uniform $\mathsf L\cap\mathsf{mNC}^2$ and a common efficiently sampled distribution on minimal positives. For all large $M$, any sound signed directed program of size $S\le2^{c\log^2 M}$ satisfies
$$
          \Pr[\exists\text{ accepting walk of cost at most }c'M]\le2^{-c''M}.
$$
Cost counts distinct tested zeros. Here size counts states and edges. The conclusion at polynomial size also holds with states alone by deduplication. Correct polynomial programs do exist, hence their worst positive minimum cost is $\Theta(M)$, even for deterministic programs. Neither a general state lower bound nor a large monotone depth lower bound is claimed.

A related embedding gives cost $\Omega(N^3)$ with exception $2^{-\Omega(\sqrt N)}$ on positive relations with $O(N)$ ones, for $\log S\le c\log^2 N$. Correctness on a restriction in L suffices for that application. See [M](M_RELGEN.md) for the later minimal-positive construction.

## 2. Shattering and a sparse host

If $\mathcal F\subseteq[K]^m$ fails to realize all patterns on any $d$-set, then
$$
              |\mathcal F|\le\sum_{i=0}^{d-1}\binom mi(K-1)^{m-i}.
$$
This is the Karpovsky–Milman form of shattering. Split by the last coordinate. Each prefix contributes at most $(K-1)$ times the indicator of the union of the sections plus the indicator of their intersection. The union cannot shatter $d$ and the intersection cannot shatter $d-1$. Use induction and Pascal, with the empty family for $d=0$ and the full bound for $d>m$. Dividing by $K^m$ gives a binomial lower tail at success probability $1/K$. For $d=\lceil m/(2K)\rceil$ this is at most $\exp(-m/(8K))$ by the half-mean bound.

For any fixed $0<\beta\le1$ and all large square $m=l^2$ we need a bounded-degree simple graph $H_m$ in which every induced subset of size at least $\beta m$ has a clique minor of order $h=\lfloor m^{1/4}\rfloor$. On $\mathbb Z_l^2$ use the eight moves
$$
 (x,y)\mapsto(x+2y+i,y),\quad(x,y)\mapsto(x,y+2x+i),\qquad i=0,1,
$$
and their inverses counted with multiplicity. By [Hoory, Linial and Wigderson, Construction 8.1 and Theorem 8.2](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf#page=69) the second eigenvalue of the unnormalized graph is at most $5\sqrt2$. For normalized transition $P$, the lazy $T=(I+P)/2$ has norm off constants at most $\lambda=(1+5\sqrt2/8)/2<1$. Choose fixed $p$ with $\lambda^p<\beta/5$. Keep positive support of $T^p$ on distinct vertices. Degree is at most $D_0=9^p$ and adjacency is logspace decidable by enumeration of constant-length walks. For disjoint $A,B$ of size at least $\beta m/5$ the mass between them is at least $|A||B|/m-\lambda^p\sqrt{|A||B|}>0$.

Were the minor absent on $n\ge\beta m$ vertices, the [Alon–Seymour–Thomas separator theorem (1.2)](https://thomas.math.gatech.edu/PAP/nonplsep.pdf#page=2) with unit weights would delete at most $h^{3/2}\sqrt n=O(m^{7/8})$ vertices, leaving two parts of size at most $2n/3$ and no edge between them. Both have size at least $n/3-o(n)\ge\beta m/5$, a contradiction. We use existence of the minor, without needing an algorithm to find it.

## 3. A monotone program covering many cuts solves full disconnection on a minor

Take $\beta=1/4$. Add terminals $s,t$ adjacent to one another and to all core vertices. There are $2m+1\le b\le Cm$ edges for $C=D_0+3$. One bit per edge indicates deletion. Output one if $s$ and $t$ are disconnected. Give the terminals colors zero and one, color the other vertices by independent fair bits, and delete exactly the bichromatic edges. Each color class is internally connected through its terminal, so restoring even one deleted edge destroys positivity. The $s$-star recovers all bits.

Suppose a sound directed monotone program covers more than $2^{-\delta m}$ of these cuts for sufficiently small $\delta$, e.g. $1/32$. The accepted labels shatter some $W$ of at least $m/4$ core vertices by §2. Delete every edge incident to the remaining core vertices. Any cut of the smaller graph has an accepted extension, and this deletion only increases its deletion vector. Every positive of the smaller graph contains a separating cut, so the restriction computes its entire disconnection function, with soundness because the removed vertices are isolated. Inside the clique minor on $W$ fix one spanning tree per branch set present. Keep one variable per branch pair and per required pair involving the terminals. Delete all other edges. Contracting the trees gives exactly the complete-graph disconnection problem on $h+2$ vertices.

[Grigni and Sipser, Corollary 3.4](https://www.cs.emory.edu/~mic/papers/4.pdf#page=12) give a directed monotone branching-program lower bound $2^{\Omega(\log^2(h+2))}$ for the dual problem. Equivalently use their Theorem 3.2. Merge parallel edges by unbounded ORs and use repeated squaring with binary AND and unbounded OR in depth $O(\log(S+2))$. Dualize gates and constants to compute ordinary connectivity with binary OR. In our size range the AND fan-in is below the theorem's allowance. This contradicts its depth requirement for $S\le2^{\gamma\log^2 m}$ with sufficiently small $\gamma$. Cycles may alternatively be unfolded to the number of states. No directed program is treated as an undirected one.

## 4. Transfer without enlarging the program

Assume a monotone target on $b\le Cm$ coordinates has a positive distribution with coverage at most $2^{-\delta m}$ by sound monotone programs of size at most $S$. Lift each active block to a single uniform slot among $D$. As in [L §§2–3](L_PROJECT.md), fix one cheap accepting walk before revealing hidden inactive slots. With budget $D(q+1)/2$ for distinct negatives in all-zero blocks, with probability at least half at most $q$ hidden slots are hit. After fixing all slots each individual zeroing of at most $q$ blocks gives a sound monotone program of size at most $S$. Union bound their probabilities **without assembling them into one program**. The lifted probability is at most
$$
                   2\sum_{j\le q}\binom bj\,2^{-\delta m}.
$$
Choose $\epsilon>0$ below $1/2$ with $C h_2(\epsilon)<\delta/2$, $q=\lfloor\epsilon b\rfloor$. The binomial sum is at most $2^{b h_2(\epsilon)}$, so the probability is at most $2^{1-\delta m/2}$ at cost at least $\epsilon bD/2$. For $D=1$ directly zero all negative coordinates of a chosen walk with at most $q$ distinct negatives.

For length $M$ take $l=\lfloor\sqrt{M/C}\rfloor$, $m=l^2$, order edges lexicographically and ignore unused trailing bits, setting them to zero in the measure. Small exceptional lengths can be constant. Then $m,b=\Theta(M)$. If relevant padding is desired interpret extra coordinates as parallel $st$ edges deleted in the measure. By [Reingold, Theorem 4.1](https://omereingold.wordpress.com/wp-content/uploads/2014/10/sl.pdf#page=12) and output complementation the function is in L. Dualizing balanced matrix squaring supplies the uniform monotone circuit of depth $O(\log^2 M)$. Apply the $D=1$ result. The order of the tail exponent cannot be improved for all sound programs, since an atom has mass at least $2^{-M}$ and a positive certificate can be checked without negatives and appended to a correct small program.

## 5. Relational application and the earlier balanced-cut limit

Use $V=m+2$ graph vertices. Let $P_0(t)=0$ and $P_0(v)=1$ elsewhere, and use
$$
 P_{i+1}(v)=P_i(v)\wedge\bigwedge_{u\sim v}(x_{uv}\vee P_i(u)).
$$
Induction gives absence of a remaining path of length at most $i+1$ to $t$. At $V-1$ steps the output at $s$ suffices, with at most $4b(m+1)$ binary gates. Take $l=\lfloor(N/(64C))^{1/4}\rfloor$. For large $N$, §5 of L packs this circuit with $bD\ge N^3/4096$ by rounding the pool sizes down to powers of two. This gives the stated bound, with fixed true rules numbering $O(N)$. The sampler uses fair bits for colors and slot indices. The restriction is in L by scanning a block to answer one graph query. The [implementation](../source/scripts/samplers.py) instead doubles $l$ while the actual deduplicated size fits. Neighboring square scales differ by a factor four, and the upper and lower edge bounds give the same orders. For this particular layout a fixed color vector has probability $2^{-m}$ and a monotone checker for its fixed rules and nonempty required blocks accepts every corresponding lift. This limits the tail exponent for this layout alone.

An earlier approach used the complete graph and uniform balanced cuts. Deleting incident edges of half the vertices allows extension of any smaller separating cut to a balanced cut, so the orbit argument of L and the same Grigni–Sipser theorem give $2^{-\Omega(\log^2 m)}$ coverage below size $2^{o(\log^2 m)}$. Taking $k=\lceil\sqrt{\lceil\log(M+2)\rceil}\rceil\lceil\log(\lceil\log(M+2)\rceil+2)\rceil$, $m=2^k$, $D=\lfloor M/\binom m2\rfloor$ yields $M^{1-o(1)}$ cost. If instead $\log m=O(\sqrt{\log M})$, unfolding the $O(\log^2 m)$-depth monotone circuit gives a polynomial-size monotone formula even after OR substitution. Cost may then be zero. Enlarging those blocks alone is insufficient. The sparse graph argument above avoids that particular limitation.
