# Restricting selected diagonal addresses in generation

审查稿 · Working paper　[K · 指定对角地址上的局部约束](../units/K.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Review paper K. This is the argument of [Di1–6](../source/DIAGONAL.md) using [J, §§1–6](J_HONEST.md).*

## 1. Model and result

A total GEN table has one answer per ordered pair. RELGEN has independent bits indexed by triples. Both ask whether the target $T$ lies in the least set $A$ containing the source $r$ and closed under all enabled productions. Programs have $S$ states, arbitrary directed edges testing single answers or literals, and possibly silent transitions, cycles and parallel edges. Use the closure of the **input**, even if a particular path has not established it.

For any specified $k$ distinct internal names, $k$ sufficiently large and $k\le N-2$, suppose each positive input has at least one accepting walk on which any test at one of the specified diagonal pairs $(i,i)$ has $i\in A$. All other walks and all other pairs are unrestricted. In the relational version it suffices to impose this requirement at the two designated output indices of each used pair, on both signs. For a correct program,
$$
                 \log_2(S+2)\ge c\sqrt k/\log^6 k .
$$
At $k=\lceil\log^{2+\epsilon}N\rceil$ this already excludes polynomial size for fixed $\epsilon>0$. Verifying a full guessed derivation shows nonemptiness. The assertion also holds on pairwise name-disjoint internal pairs, with just one of the two arguments required to be in $A$.

## 2. A typed address layout

Take the graph of J with $m=\Theta(k)$ Boolean gates and at most $4m$ table cells. Each cell $e=(v,a)$ is a gate with one candidate tuple of parent values. Give each gate value two names $L_{v,0},L_{v,1}$. Generate distinct public constants on a chain from $(r,r)$, continuing at (constant,$r$). A cell marker $p_e$ is generated as follows.

* For a source use $(r,c_e)$. For one parent use $(L_{u,a_1},c_e)$.
* For two parents this last pair instead produces a private $w_e$, and $(w_e,L_{u',a_2})$ produces $p_e$.
* Release $d_e$ at $(p_e,c'_e)$ and use $(d_e,d_e)$ as the data address. For a distinct pair, release both names with different constants.
* The data result is $L_{v,D_v(a)}$. For a relation activate only the corresponding one of two candidate bits. Give $(L_{t,1},c_*)$ result $T$. Default entries return $r$ in a table and are absent in a relation.

Types and private constants prevent collisions even for identical parent lists. By induction each gate has one reachable value name, and a marker and both its released arguments are reachable exactly for the actual tuple. No other rules produce these names. This holds on all logical tables. The number of names is at most $Cm+2$. Choose the constant in $m$ small enough, put the used data names first in their prescribed positions, and use remaining names for auxiliaries. Extra restrictions can only reduce the set of qualifying walks.

Substitution of the template sends a physical edge to a constant or one literal on the logical input without changing states. The designated-address hypothesis produces a walk using only actual logical cells. By J the claimed rate follows, with fraction of covered positive inputs at most $2^{-\Omega(k/\log^{12}k)}$ below a sufficiently small multiple of the threshold on the pushforward of uniform positive logical tables. In the relational construction the two bits are complementary on these inputs. It is a projection, with no assertion of independent remaining bits.

If the specified pairs have distinct first arguments and **the first argument** must be reachable, take diagonals if at least half are diagonal. Otherwise a red-blue coloring keeps in expectation a quarter of the nondiagonal pairs directed from red to blue. Fix a suitable subset of constant relative size. Generate the shared blue endpoints by the public chain and release distinct red starts from their markers. Reserve separate working names. The same proof applies. It would fail if either endpoint sufficed because the blue ends are already available.

## 3. Charges without any address hypothesis

For sufficiently large $s$, $N\ge C_0s$, put $R=s/\log^{12}s$. For a sound program with $\log(S+2)\le c\sqrt R$, the event that **some** accepting walk has less than the indicated cost has probability at most $2^{-\Omega(R)}$. Each row may use a different positive distribution independent of the program. Count distinct positions.

|Model|Positions charged|Cost|
|---|---|---|
|GEN|Distinct outside arguments, answer $r$|$\Omega((N/s)^2)$|
|GEN|First outside, second inside, answer $r$|$\Omega(N^2/s)$|
|RELGEN|Three distinct outside names, negative test|$\Omega((N/s)^3)$|
|RELGEN|First and result outside, second inside, negative test|$\Omega(N^3/s^2)$|

Use $\Theta(s)$ gates. For each marker release two private groups of $u=\lfloor N/(C_1s)\rfloor$ names. For the second and fourth rows replace the second group by a common already generated pool of $v=\lfloor N/C_1\rfloor$ names. Types are disjoint. For a table choose one representative $J_e$ of each group product of size $D=u^2$ or $uv$. When active, only that cell returns a value name. For a relation give each cell, answer bit and index $j\in[u]$ a private result name $B_{e,b,j}$ with fixed diagonal implication to $L_{v,b}$. The index joins the representative, so $D=u^3$ or $u^2v$. Activate one triple of the correct bit. Inactive blocks have only defaults. There are $O(su+v+s)$ names, including release constants. Every inactive nonactual result lies outside the closure.

Choose a uniform labeling $x$ with $x_t=1$, and independent uniform representatives in all blocks. Activate only the actual blocks with answer $x_v$. These positives are already determined by $x$ and the representatives of the actual blocks. If a walk costs at most $D/2$, select one by a fixed rule, erasing loops if necessary. This selection cannot depend on inactive representatives. Every tested index of an inactive block is charged, and tests of both possible outputs at one index need only be counted once for avoidance. By a union bound the walk misses all hidden representatives with conditional probability at least $1/2$.

Now fix **all** representatives before averaging over labels. For an arbitrary ordinary logical input activate all blocks, each at its fixed representative with that input's answer. The closure still computes ordinary evaluation. The induced logical program is sound. On the avoidance event the chosen walk survives for every logical completion of $x$, and its only nonconstant queries are at actual addresses. By (1) of J the fraction of labels for this fixed representative vector is at most $2^{-\Omega(R)}$. Average over vectors and multiply by two. The proof never conditions the label distribution on successful avoidance. This proves the table.

## 4. Boundary of the argument

The preceding proof uses only the full-block negatives arising from Bob's translated reference tables in J. On this promise alone a deterministic $O(D)$-state program checks the at most four blocks of one nonsource gate for an empty block, scanning at most two candidate triples per index in a relation. Some block is empty on each sparse positive, and none is empty on a full-block negative. This establishes actual low-state examples paying the probe cost. It is not a small algorithm for the full generation problem. No inference from the number of distinct probes to a superpolynomial state count is justified here.

The [finite comparison](../source/scripts/audit_diagonal.py) checks template closures and hidden-representative avoidance on small layouts. It does not verify the large hard graph, the reference-search degree or the asymptotic constants.
