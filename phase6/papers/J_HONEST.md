# One actual-address witness for Boolean DAG evaluation

审查稿 · Working paper　[J · 布尔 DAG 上的一条全程真实地址见证](../units/J.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Independent review draft J, using the [finite XOR rank lemma](X_LIFT.md). This is the existing proof of [Os1–8](../source/ONESIDE.md) with the marked subsequence argument [An](../source/ANCHORS.md) and the cost corollaries [Oc](../source/ONESIDE_COST.md).*

## 1. Result

A fixed connected acyclic graph with a single output $t$ has at most two distinct predecessors $P(v)$ per gate. Each local truth table consists of independent input bits, including one bit at a source. A directed nondeterministic branching program may have cycles, parallel edges, silent transitions, both signs and arbitrary rereads. It is sound if it accepts no table evaluating to zero. A genuine accepting walk is honest if all tests, of either answer, address the actual predecessor tuple. Other walks can be arbitrary.

For every sufficiently large gate budget $n$ there exists such a graph with $n_0=\Theta(n)$ gates, $n_0\le n$, on which a sound $S$-state program with
$$
 \log_2(S+2)\le c_0\sqrt n/\log_2^6 n
$$
has an honest accepting walk on at most a $2^{-c_1 n/\log_2^{12} n}$ fraction of **uniform full positive tables**. Constants are absolute and positive. Hence even one honest accepting walk per positive requires $\log(S+2)=\Omega(\sqrt n/\log^6 n)$. The graph is chosen by existence. Reading actual gates in topological order while storing all values witnesses nonemptiness of the model. The earlier [all-walk result](../source/BOOLEAN_DAG_PAPER.md) uses a different graph and quantifier.

## 2. From actual cells to a search problem

Choose zero-preserving reference functions $f_v$ on the graph. They do not constrain input tables. For $s_t=1$ the equations $s_v=f_v(s_{P(v)})$ are inconsistent by induction. Take each complete violating local pattern as one subcube on $n_0-1$ variables, and let $d$ be the identity degree of §1 of X.

A positive value labeling $x$ with $x_t=1$ fixes the actual entry at every gate. If one completion has an honest successful walk, every completion has that walk. Call the set of these labels $U$. All labels have the same number of completions. Bob's label $y$ has $y_t=0$ and determines the full negative table
$$
 D^y_v(a)=y_v\oplus f_v(a\oplus y_{P(v)}).
$$
Alice chooses a simple honest path by loop erasure. Bob uses the reachable cut of this actual table. Binary search on the path states finds a real edge leaving the cut, as in X §3. Its letter fixes the gate, $x$'s parent pattern and $x_v$. It cannot pass on Bob's input. Bob sends his at most three corresponding bits, exposing a fixed local violation for $s=x\oplus y$. The protocol has depth $D=O(\log^2(S+2)+\log(n+2))$. Therefore
$$
             |U|/2^{n_0-1}\le 2^{D+1}\exp(-d^2/(2(n_0-1))). \tag{1}
$$
We exhibit $H=2^L$ with $n_0\le C_0HL^4$ and $d=\Omega(H/L^2)$. Choose the largest fitting scale and pad as below. Then $H=\Theta(n/\log^4 n)$ and $d^2/n_0=\Omega(n/\log^{12} n)$, proving the rate for small $c_0$.

## 3. Ternary systems and sparse residuals

A single-output DAG $J$ has coefficients $c_{uv}\ne0$ over $\mathbb F_3$ on its edges. Its equations are
$$
 z_v=\sum_{u\to v} c_{uv}z_u,\qquad z_\star=1,
 \qquad m_v=e_v-\sum_{u\to v}c_{uv}e_u,\quad M=(m_v)_v .
$$
Here $\star$ is the output. The triangular matrix $M$ is invertible. Consider paths from zero to $M^{-1}e_\star$ changing at most one coefficient at a time. Price is the maximum Hamming weight of $M\alpha$ along a path.

Suppose every path costs at least $H$. In an identity summing to one over $\mathbb F_2$ on all ternary assignments, suppose each term depends on at most $q$ ternary coordinates, includes its specified equation's coordinates in this budget, and vanishes whenever that equation holds. Then $q\ge H-1$ for $q\ge1$.

Indeed take a primitive cube root $\omega$ in $\mathbb F_4$. The functions $\chi_a(z)=\omega^{\langle a,z\rangle}$ form a basis by the one-coordinate Vandermonde matrix and tensor products. A local function uses only frequencies supported on its own coordinates. Suppose $q+1<H$. On frequencies of weight at most $q$, allow all moves by $\lambda m_v$ and $\lambda e_\star$ with endpoints of that weight. Record increment zero on ordinary moves and $\lambda$ on output moves. A closed walk from zero has total increment zero. Otherwise subtract the running increment times $e_\star$ from each visited frequency. This gives an ordinary-column walk with weights at most $q+1$ ending at a nonzero multiple of $e_\star$. Rescale and apply $M^{-1}$, a contradiction.

On the component of zero define $\Lambda(\chi_a)=\omega^{b(a)}$ using the well-defined total increment from zero. Set it to zero elsewhere and extend linearly on the low-weight span. Then $\Lambda(1)=1$. If $g$ is a term for $m\cdot z=c$, the product
$$
                 g(1+\omega^{-c}\chi_m+\omega^{-2c}\chi_{2m})
$$
vanishes because the parentheses indicate satisfaction in characteristic two. All shifted frequencies still have weight at most $q$, since all equation coordinates are included. Thus $\Lambda(g\chi_{\lambda m})=\omega^{\lambda c}\Lambda(g)$ and the functional of the vanishing product is $3\Lambda(g)=\Lambda(g)$. Every term is killed, a contradiction.

## 4. The wiring and its existence

Use a complete ordered binary recursion of root weight $H$ with equal children down to one. Node $D$ of weight $w$ has disjoint lists $I_D,O_D$ of sizes $CwL,wL$, $C=1024$. Its full set $J_D$ is ordered by $I_D$, left subtree $J_A$, right subtree $J_B$, $O_D$, with subtrees absent at a leaf. Write $K_D=J_D\setminus I_D$. Include a matrix $A_D$ from $I_D$ to **all** $K_D$, with rows as predecessors. At an internal node include $B_D$ from $O_A$ to $I_B$ and $E_D$ from $O_B$ to $O_D$. Above the root outputs put a binary addition tree with unit coefficients. The listed blocks use disjoint ordered pairs. For a coefficient vector $\alpha$, let $p_D$ count nonzero residual rows in $J_D\setminus O_D$. It is local to $J_D$ as residual rows depend on successors. In particular
$$
 (M\alpha)_{I_D}=\alpha_{I_D}-A_D\alpha_{K_D},\quad
 (M\alpha)_{O_A}=\alpha_{O_A}-B_D\alpha_{I_B},\quad
 (M\alpha)_{O_B}=\alpha_{O_B}-E_D\alpha_{O_D},\quad
 p_D\ge p_A+p_B .
$$
Let $N_D$ be the residual rows on $K_D\setminus O_D$ restricted to $K_D$. It is independent of choices at $A_D$. The pair $u_{O_D},N_Du$ determines $u$ on $K_D$ by reverse substitution. Require

* for $\operatorname{wt}(N_Du)\le6w$ and $\operatorname{wt}(u)\ge w$, the weight of $A_Du$ is at least $1000w$,
* for $w=2h$, both $B_D$ and $E_D$ send every vector in their own domain of weight from $40h$ through $42h$ to weight at least $100h$.

Choose one set of matrices per height, reusing the identical subtree numbering. Sample children first, then $B_D,E_D$, finally $A_D$. Each entry of the last matrix is independently marked with probability $1/w$ and each marked entry given an independent uniform ternary value, including zero. Unmarked entries are zero. The other matrices use $1/h$. A fixed support of size at least $w$ in the first case yields per-row nonzero probability at least $(2/3)(1-e^{-1})>2/5$, independently across rows. Conditional on $N_D$, the candidate count is at most
$$
 3^{wL}\sum_{i\le6w}\binom{(C+1)wL(L+1)}i2^i
 \le3^{wL}\exp(O(w\log L)).
$$
The mean is at least $2CwL/5$. For large $L$, half the mean exceeds $1000w$. The multiplicative half-mean tail costs at most $\exp(-CwL/20)$ per candidate. Failure per height is at most $\exp(-4wL)$. In the second case the length is at most $(C+2)hL$ and the number of candidate vectors $\exp(O(h\log L))$. Mean at least $2hL/5$ and the same estimate give joint failure at most $2\exp(-hL/40)$ per height for large $L$. Only $L+1$ heights are needed. Union bounding this second estimate over all individual copies would be unwarranted at small $h$.

Each column has expected mark count at most $CL$. The chance of more than $100CL$ marks is at most $(e/100)^{100CL}$. There are $O(HL^3)$ columns even counting copies. Each vertex receives at most one column per ancestor and constantly many other contributions. The indegree is $O(L^2)$, the number of vertices $O(HL^2)$, hence the wire count $O(HL^4)$. The joint failure probability tends to zero. This argument supplies no efficient algorithm for checking all candidate vectors.

## 5. Net displacement on marked times

For any coordinate list $X$ use the Hamming distance of endpoint coefficient vectors, denoted $d_X$. It measures net change. Counting all touched coordinates in its place would be invalid.

Consider any increasing list of marked times at node $D$, with adjacent $I_D$ changes at most $2w$, endpoint prices at most $3w$ and $O_D$ displacement at least $40w$. Some closed sublist has price at least $w$ at every one of its marks and $I_D$ displacement at least $200w$.

Induct on height. Circle the two ends and every mark of price strictly below $w$. If two consecutive circled marks have $K_D$ displacement at least $w$, their difference $u$ there has $\operatorname{wt}(N_Du)\le6w$. By §4 and the residual on $I_D$, their $I_D$ displacement is at least $994w$. Trim one original mark from each end at loss at most $4w$. The resulting nonempty sublist consists only of high marks and proves the claim.

Otherwise every consecutive circled jump in $K_D$ is below $w$. At $w=1$ integrality makes the total $O_D$ change zero, impossible. For $w=2h$, keep only strictly low marks, losing at most two such jumps. The remaining $O_D$ displacement is at least $38w$. From the first retained mark stop at the first displacement reaching $40h$. The endpoint displacement is in $[40h,42h)$. The transfer via $E_D$ gives $O_B$ displacement at least $100h-2w\ge40h$. On this new list, adjacent changes in $I_B,I_A$ are each below $w=2h$ and each child's endpoint price is below $2h$. Induct first on $B$. Its high sublist has $I_B$ displacement at least $200h$. Within it stop at the first $I_B$ displacement reaching $40h$ from its first mark. Again it is below $42h$, so $B_D$ transmits at least $40h$ to $O_A$. Induct on $A$ within this same sublist. At a resulting high mark both prices are at least $h$, contradicting strict lowness at $D$. This proves the induction using actual marks only.

Mark all times in a proposed residual walk. Root endpoint prices vanish. Reverse solution through the addition tree sets every root output coefficient to one at the end, hence displacement $HL\ge40H$ for large $L$. We obtain price at least $H$. Remove vertices outside the ancestors of $\star$. A cheaper path on the remaining graph would extend by zeros, since no removed vertex precedes a retained one. This yields the required connected single-output graph. [Displace.rootCharge](../source/lean/Displace.lean) verifies the abstract marked-time inference under explicit hypotheses, including a zero-threshold version used in the affine construction. The matrices and the characteristic argument are additional paper premises.

## 6. Boolean compilation

Represent ternary values by $00,01,10$. Each vertex has two designated output bits, with constant-zero references for sources and final unary copies of the locally computed sum otherwise. A non-source uses Boolean circuits for weighted addition of its immediate predecessors. Decode unused codes to zero. A last test recognizes ternary output one. All reference gates can be zero preserving because fixed-arity zero-preserving tables have multilinear XOR and AND expressions with no constant. Use unary copies to avoid duplicate predecessors. Collect unused wires as second arguments of projections along a chain keeping zero, and use a last projection preserving the test bit. The same device permits linear-size padding while preserving locality. All physical table entries remain independent inputs. Cost is $O(|J|+|E(J)|)$ before padding.

Take a degree-$d$ identity on the local violation cubes with final output fixed to one. Substitute on arbitrary ternary assignments. Each designated pair is the given vertex's code, even if its equation is violated. Each local auxiliary bit is evaluated from the immediate predecessor codes, without further unfolding. Zero projections keep zero and the final output is forced to one. Thus violations of internal computations vanish. A designated bit can violate its equation only where its ternary equation fails. The final violation requires $z_\star\ne1$. Each of at most $d+1$ involved bits depends on at most $\Delta+2$ ternary coordinates, with $\Delta=O(L^2)$ the ternary indegree. Include also the relevant equation's entire set of at most $\Delta+1$ coordinates. The substituted identity still sums to one, so §3 implies
$$
                       (d+2)(\Delta+2)\ge H-1 .
$$
Together with (1) this proves the result. Actual wiring counts all argument positions even if a reference projection ignores one of them.

## 7. Separate cost bounds for paths and cuts

Let $a_x,b_y$ be the completion cover degrees in X §3, using infinity for an uncovered completion. Write $R=n/\log^{12}n$, $k=\lfloor cR/\log\log n\rfloor$. Under $\log(S+2)\le c_0\sqrt R$, both $\Pr[a_x\le k]$ and $\Pr[b_y\le k]$ are at most $2^{-\Omega(R)}$ for small constants. The former needs rejection of all negatives, the latter acceptance of all positives.

For the former, fix Bob's table $D^y$ of §2 and a reachable cut. Fill Alice's free entries from $D^y$. For each transcript rectangle $P\times Q$ on unrestricted path and cut pairs, including Bob's local bits, use the matrix
$$
 [(y,C_y)\in Q]\sum_{\pi:(x,\pi)\in P} A_{x,\pi}(D^y|_{\overline I_x}).
$$
These sum to one and each has rank at most $L_M(k)$ by expanding in the shared $M$ column features. A nonzero entry has an enabled path and a closed cut. Their tables differ only at Alice's actual entries, so the crossing gives the fixed violation rectangle of §2. Multiply by $W$ as in X, now retaining every column. This bounds the fraction by $2^{D+1}L_M(k)\exp[-d^2/(2(n_0-1))]$. For the latter fix the full positive table $D^x$ by the same reference translation and choose one simple path. Fill Bob's free entries from that table, use the cut polynomials and let Alice send the local bits. The crossing now occurs on Bob's actual cell. All rows are retained and the same estimate applies. Since $\log L_M(k)\le k\log(eM/k)=O(cR)$ for sufficiently large $n$ at fixed $c$, the assertion follows.

Consequently the negative-side transversal of X §3 is rarely small for a correct small program. On the path side an odd cover by width-$k$ walks suffices for degree $k$. When a fixed candidate family covers all completions with overlap at most $b$, expand $1-\prod_\pi(1-\chi_\pi)$ in passing indicators. Products beyond $b$ vanish and the others may be assigned to one participating path, giving degree at most $bk$. One cheap walk per completion alone gives no such parity guarantee.

## 8. Many copies and the last address restriction

For large $s\le n$ take $r=\lfloor(n+1)/(s+1)\rfloor$ disjoint $s$-gate copies and combine by AND and identity padding. In the distribution fix the collector functions and draw independent uniform positive tables per copy. Conditional on all copies except a specified one, restriction gives a sound program with the same states. A walk with no wrong query in this copy is honest on the restriction. Union bounding over specified copies, the probability that some accepting walk errs on fewer than $r$ gates is at most $r2^{-\Omega(s/\log^{12}s)}$ under $\log(S+2)\le c_0\sqrt s/\log^6s$. At $s=\lceil\log^{2+\epsilon} n\rceil$, $\epsilon>0$ fixed, this bounds the exception by $2^{-\Omega(\log^{2+\epsilon}n/(\log\log n)^{12})}$ when $\log(S+2)\le\log^{1+\epsilon/4} n$. For OR on negative copies apply the zero-cut-degree case to a restricted closed cut, charging the outgoing literals. This uses the universal soundness or completeness premise appropriate to the side.

Alternatively give all copies the same label $x$. For any completion with a path using at most $a$ distinct nonactual cells and leaving one whole copy clean, Alice can send these cells and their answers. Bob starts with repeated $D^y$, overwrites those cells, and still has a negative by the untouched copy. A crossing between the path and this cut cannot be at a reported cell or the fixed collector. The unchanged local entry yields the same violation as before, whether or not the modified run would address that entry. The fraction of such labels is at most $2^{O(\log^2(S+2)+(a+1)\log(n+2))-\Omega(s/\log^{12}s)}$. This argument does not cover modifications in every copy.

The address requirement in §2 is essential to that derivation. If both players independently use translated reference tables, take reference AND, parent strings $00,10$ and both current labels zero. Their difference satisfies the reference equation, yet at address $01$ the translated answers differ. Thus a differing **arbitrary** cell need not expose a local violation. The result does not imply a state lower bound for unrestricted signed programs.
