# A shift-based Boolean function for semantic read-once lower bounds

审查稿 · Working paper　[C · 布尔语义只读一次的覆盖下界](../units/C.md) · [版本与勘误 · Edition notes](../EDITION.md)

Independent companion to [the eight-segment paper](BOOLEAN_ONCE_PAPER.md). 22 December 2026. This replaces the finite field in its §6 by a shift operator, retaining the finite combinatorial argument. The two explicit families are different. All logs in exponents are binary.

## 1. The finite theorem

Set
$$
 P=2^{42},\quad C=(2P-1)8P,\quad r=2^{100},\quad D=r^2,\qquad
 M=D(4+64DC)+64C.
$$
For every $N\ge2M+1$, put $u=\lfloor(N-1)/M\rfloor$, $p=(N-1)\bmod M$, $m=64Cu$, and $\ell=4u$. A Boolean input consists of
* a word $x\in\{0,1\}^m$,
* D independent input rows $a_0,\ldots,a_{D-1}$, each having $\ell+Dm$ bits,
* p padding bits and one check bit.

The total is $D(\ell+Dm)+m+1+p=N$. For a Boolean stream s indexed starting at zero write
$$
 (A_x s)(t)=\bigoplus_{i=0}^{m-1} x_i s(t+i).
$$
Extend a finite row by zero. Define the explicit total function f by requiring even parity of all N input bits and requiring the first $\ell$ bits of
$$
 a_0+A_x a_1+\cdots+A_x^{D-1} a_{D-1}
 \tag{C1}
$$
to vanish. All operations in (C1) are over the binary field. For the finitely many smaller N take even parity.

**Theorem C.** Fix N in the large range. Consider a directed nondeterministic branching program, with any cycles, free edges, and edges testing one Boolean literal, that rejects every negative input. For each positive input test for existence of *any* accepting walk that reads no coordinate of x twice. There is no bound on reads of the other input bits or on distinct accepting walks. If $S\le 2^{4u}$ is the number of states, the uniform probability of this event over all positives is at most $2^{-16u}$. In particular a program that computes f correctly and gives each positive even one read-once accepting walk must have more than $2^{\lfloor N/M\rfloor}$ states. Multiplicities of identical parallel edges do not matter to existence.

**Connection to the original question.** [Jukna, Boolean Function Complexity, p.464, Research Problem 16.12](https://web.vu.lt/mif/s.jukna/boolean/probl16-12.pdf#page=1) asks for exponential size in the weakly read-once nondeterministic model. The [author's update, first three paragraphs](https://web.vu.lt/mif/s.jukna/boolean/1NBPa.html) specifies the Boolean domain, DAG program, node count and consistent source-to-target paths. An input accepted by such a program supplies a read-once walk in the theorem. A contradictory graph path places no constraint at all. The theorem supplies an explicit exponential lower bound under precisely this implication. Nothing in the formulation requires the witness function to be exact perfect matching, for which Proposition 16.13 on that same page gives a small weakly read-once program.

**Complexity of f.** In a summand with index j, the output bit at t is the parity over all $m^j$ tuples of indices of the product of their j data bits and $a_j(t+\sum i_k)$. This address is less than $\ell+Dm$. There are only constantly many different j, although the constant is extremely large. Tuple enumeration, address summation and XOR accumulation use $O(\log N)$ workspace, with a constant depending on D. With one AND per tuple and parity gates for the sums, followed by zero checks and the parity test, we get logspace-uniform polynomial-size constant-depth circuits with parity gates. The generation of these circuits and the space analysis are paper arguments. They are not statements about the efficiency of running Lean on large instances.

## 2. Exact finite interpolation

Operators $A_x$ commute by exchanging the two finite summations. For distinct x,y the operator $A_x+A_y$ is onto the space of infinite streams. Take the largest differing position k. After setting the first k bits of a preimage arbitrarily, the required output at time t uniquely fixes bit $t+k$, since the coefficient at k is one and every other used position is smaller. This works also for $k=0$.

For any list of d distinct points and any d target streams, some list of d coefficient streams gives those values in (C1) with D replaced by d. For $d=0$ take the empty list. At the first point z prescribe the constant output stream s. For each other point x solve $(A_x+A_z)v_x=y_x+s$ by surjectivity. Interpolate those $v_x$ by induction with a polynomial Q of degree at most $d-2$. The stream-coefficient polynomial $s+(X+A_z)Q(X)$ has the desired values since $A_z$ commutes with each $A_x$. If $d=1$ this simply gives s. Truncating every coefficient at length $\ell+dm$ leaves the first $\ell$ output bits unchanged by inspection of the iterates. All $\ell d$ target bits can therefore be prescribed independently.

The finite map from d rows to these outputs is linear. Translation by any preimage of the desired outputs gives a bijection of its zero fiber with the desired fiber. The probability of all outputs zero is exactly $2^{-\ell d}$. For just one point and any $D\ge1$ the probability is $2^{-\ell}$, by varying the first row. The parity check then cuts the number of full inputs in half. The uniform positive sampler draws every bit except the first $\ell$ bits of $a_0$ and the check bit, solves for the missing bits of $a_0$ and finally sets the check bit. Each admissible input has one such preimage.

## 3. Rectangles and the eight pieces

Call rows bad if the zero test in (C1) accepts an entire grid of side r. A grid consists of r distinct values on a mask, r distinct values on its complement, and all their unions. Fixed extra coordinates can be included on either side. Every grid gives $r^2=D$ distinct points. There are at most $2^{m+2mr}$ choices by listing the mask and two vectors of r whole words. Thus
$$
 |\mathrm{bad}|\,2^{\ell r^2}\le 2^{m+2mr}|\mathrm{all\ rows}|,\qquad
 |\mathrm{bad}|\,2^{64u}\le |\mathrm{all\ rows}|. \tag{C2}
$$
The last inequality is just $m+2mr+64u\le4ur^2$ with the displayed constants.

Fix all bits except x. Keep or delete each fixed test edge according to its truth value, retaining a passing test as a free edge. This preserves soundness on the slice and never changes the state count. Every full walk that avoids repetitions among x becomes a read-once walk there. The slice is sensitive since its required parity on x is fixed. Good rows imply that it is rectangle-free. Every accepting walk on this slice reads every bit of x, by flipping a missed bit.

Here is the finite bound used for an arbitrary sensitive grid-free slice of length $n=Cb$, $b\ge100$, $r\le 2^{16Pb}$. With $S$ states the number of inputs having a read-once accepting walk is at most
$$
 S^7 2^{n-b+4}. \tag{C3}
$$
Full details of the eight-piece argument are in [§§2–4 of the main paper](BOOLEAN_ONCE_PAPER.md), with the finite triangular variant in [the companion review §§1, 5–6](ONCE_REVIEW.md). For clarity the following is the integer parameter check for that variant. Split the visits in alternating lengths $g,q-g$, four times, and record the seven internal endpoints. The walk can be cut at test counts, allowing all free edges at either adjacent cut. Each variable occurs in a unique piece. The finite bound for one endpoint record is $8s+4096^t M_0$ under Signature.Arithmetic. Set
$$
 L=8Pb,\quad n=(2P-1)L,\quad q=n/4,\quad
 g=f=2L,\quad h=e=n/2-g,\quad k=j=(P-1)L,
$$
$$s=2^{n-b},\qquad t=n/65536,\qquad M_0=2^{n-b-12t}.$$
All quantities are integral.

Write $V(n,k)=\sum_{i=0}^k\binom ni$. For $0<a\le c$ the binomial identity gives $V(n,k)a^k c^{n-k}\le(a+c)^n$ when $k\le n$. If $n=2k+j$, $k\le(p'-1)j$ and $4p'z\le j$ for integer $p'\ge1$, then
$$V(n,k)2^z\le2^n.$$
Indeed put $a=2p'-1,\ c=2p'+1$. The factor above $(2p')^n$ in the weights is
$(1-1/(4p'^2))^k(1+1/(2p'))^j$. Bernoulli's inequality bounds it below by
$[(1-(p'-1)/(4p'^2))(1+1/(2p'))]^j\ge(1+1/(4p'))^j\ge2^z$.
Use $p'=P,\ z=2b$ for the private classes. Both $2q+e$ and $2h+f$ equal $n-2L$, leaving $L+2$ below $2(k+1)$. Since $2(k+1)\le L2^b$, the strict inequalities of TailOK follow. Use $p'=7,\ z=n/2048$ at length $a'\ge n/3$ and cutoff $\lfloor11a'/24\rfloor$ to bound the margin volume.

For the small ball choose $a=1,c=P$ and use $(1+1/P)^n\le4^g$ since $n\le Pg$ and $(1+1/P)^{P/2}\le2$. It follows that $V(n,g)\le2^{44g}$. Then $B=(V(n,g)r2^g)^2\le2^{92g}$, and $U=\lfloor2^n/2^e\rfloor\le2^{n/2+g}$. The margin bound follows from $n/2048\ge12t+92g+b+4$ and $11<16$. The strict final inequality follows from $(513/512)^t\ge2^{t/512}$ and $t/512>94g+b$. Thus $8s+4096^tM_0=9\cdot2^{n-b}\le2^{n-b+4}$. This proves (C3). The formal finite proof includes the construction of the seven cuts, the state records, the compatible replays and the complete grid argument.

## 4. Conditioning and scope

Take $b=64u$ in (C3). Let A be the number of row arrays, B the number of bad arrays, X the number of full inputs with at least one eligible walk, and Y the number of positives. Summing over arrays and the $2^{p+1}$ choices of padding and check bit yields
$$
 X\le B\,2^{p+1}2^m + A\,2^{p+1} S^7 2^{m-64u+4},\qquad
 2^\ell Y=A\,2^p2^m .
$$
By (C2) and $S\le2^{4u}$, $X/Y\le2^{1-60u}+2^{5-32u}\le2^{-16u}$ for $u\ge2$. For every allowed N, $N=Mu+1+p$ gives $\lfloor N/M\rfloor\le4u$. This proves Theorem C. There is no requirement that every walk be cheap.

The same family tolerates a sufficiently small linear fraction of reread data positions by the restriction argument of the main paper §5. To check the rates directly, record those positions and their values, and freeze fewer than C further data positions so the remaining length is a multiple of C. For a fixed small $\kappa>0$ with $H_2(\kappa)+\kappa<1/(8C)$ and $R\le\kappa m$, the number of these records is at most $2^{m/(8C)+C}$. The remaining number of blocks is at least $(1-\kappa)64u-1$. Apply (C3) on each restricted slice, using that the rectangle property is hereditary and sensitivity remains on free bits. With $S\le2^{4u}$ the normalized good-row contribution is at most $2^{5+4u+28u+8u+C-(1-\kappa)64u+1}$, exponentially small for all large u. Bad rows are unchanged. This last paragraph is a paper corollary separate from the original read-once mechanical theorem.

**Verification.** [Ports.all_lengths](lean/Ports.lean) counts all input coordinates, proves complete positive enumeration and nonemptiness, sensitivity, a uniform bound with exponent $\lfloor N/M\rfloor$ and the existential semantic read-once state lower bound. [Boolean.exponential](lean/Boolean.lean) has the stronger finite rates $4u,16u$. The [compiled dependency map](audit/ports_dependencies.json) traces the theorem through 230 named results including itself, out of 266 across 17 modules, using only the standard Lean axioms. This claim does not mechanize the descriptive identification with a book, the compilation to complexity classes, or the paper-only linear-reread corollary. The coordinate sets in Lean have explicit labels and a duplicate-free exhaustive list of length N. Renaming that list to the standard N positions leaves the graph and all literal tests unchanged up to the names.
