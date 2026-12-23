# A triangular affine consistency problem with small monotone circuits and large monotone depth

审查稿 · Working paper　[Q · 同时属于 L 和单调 P 的一个全函数](../units/Q.md) · [版本与勘误 · Edition notes](../EDITION.md)

*Review draft Q. English version of [Af1–8](../source/AFFINE.md) with the marked-time argument of [J, §§3–5](J_HONEST.md). These statements have undergone internal checks only. All logarithms in the parameters are binary.*

## 1. Definition and statements

Let $m=2^\ell$, $\ell\ge1$. The first $4m\ell$ bits specify two predecessor indices at each station $v\in[m]$, each by $\ell$ binary digits with separate zero and one rails. Both rails on for **any** digit immediately gives one. Otherwise any missing digit gives zero. In the remaining case decode as numbers in $0,\ldots,m-1$, replacing values at least $v$ by zero. Call these $i_v,j_v$. Put $Y_0=0$ and $Y_v\in V=\mathbb F_3^2$. At each station there is one switch per choice of matrices $A,B\in\mathbb F_3^{2\times2}$ and vector $a\in V$ for the row
$$
                    Y_v=A Y_{i_v}+B Y_{j_v}+a .
$$
There are also 24 terminal rows $\lambda Y_m=\beta$ with $\lambda\in\mathbb F_3^{1\times2}$ nonzero and $\beta\in\mathbb F_3$. The $b=3^{10}m+24$ switches are ORs of disjoint blocks of $D$ data bits. Use station order and row-major, then lexicographic order with $0,1,2$. Require at least one active row at every station and at the terminal. With valid addresses output one exactly when this coverage holds and **no simultaneous solution of all active rows** exists. Denote the resulting total monotone function by $F_{m,D}$. Beyond a valid address increasing an address bit makes a double rail, and adding constraints preserves inconsistency.

For $D=1$ the function has logspace-uniform polynomial-size monotone circuits and ordinary uniform $\mathsf{NC}^2$ circuits. Yet its fan-in-two monotone depth is $\Omega(m/\ell^{12})$ at arbitrary size. Monotone formula leaf count and monotone span-program row count over any characteristic-two field are $2^{\Omega(m/\ell^{12})}$ or larger. There are polynomial-row monotone span programs in characteristic three.

For total length $N$ take
$$
 \ell=\lfloor\sqrt{\lfloor\log N\rfloor}\rfloor,\qquad
 m=2^\ell,\qquad D=\lfloor (N-4m\ell)/b\rfloor ,
$$
using unused trailing bits and constant zero at infeasible small lengths. This single family is in uniform $\mathsf L\cap\mathsf{mP}$, but has monotone depth $2^{\Omega(\sqrt{\log N})}$, ruling out nonuniform $\mathsf{mNC}$ under the bounded-fan-in definition. With $R=m/\ell^{12}$ there is a program-independent distribution of minimal positives, samplable in worst-case polynomial time, such that every sound signed nondeterministic branching program with $\log(S+2)\le c\sqrt R$ satisfies
$$
 \Pr[\text{some accepting walk tests at most }
 c'N/(\ell^{12}\log(\ell+2))\text{ distinct zero positions}]
 \le2^{-c''R}.
$$
Constants are positive and the program may miss positives. The family has ordinary polynomial-size deterministic programs. Padding is used for the L upper bound and is part of the stated result.

## 2. Upper bounds

At valid addresses propagate all derivable values forward from the singleton at station zero. Use each active row and every pair of values already derived at its parents. Under coverage every set is nonempty. In the presence of a common solution induction forces singletons equal to it, also with a repeated parent. In the absence of two distinct derived values at any station and of a violation of an active terminal row, those singletons satisfy every active row. Hence the union of these two witnesses of contradiction, gated by coverage and valid digit presence and disjoined with double rails, computes the answer. Route candidate indices by positive conjunctions of the chosen digit rails. The domain has nine values and all gate and wire indices can be enumerated in logspace.

For ordinary computation check the address and coverage rules and select the first active row at each station. With repeated parent coefficients added the system is $Y=TY+a$, $T^m=0$. Obtain the only candidate solution from
$$
 \begin{pmatrix}T&a\\0&1\end{pmatrix}^m\binom{0}{1}
 =\binom{\sum_{h=0}^{m-1}T^h a}{1}
$$
and verify all active rows. Repeated squaring uses $\ell$ stages of depth $O(\log m)$ by balanced arithmetic, plus $O(\log(D+1))$ for blocks. For the padded family recompute one matrix entry recursively. Each frame stores a constant number of station indices, ternary values and control bits. Only the bottom scan needs full input-position counters. Thus work space is $O(\ell^2+\log N)=O(\log N)$ and time $m^{O(\ell)}N^{O(1)}=N^{O(1)}$. The hard layout is input data.

For a characteristic-three monotone span program put each scalar constraint $uY=d$ into a row $(u,d)$ with target $(0,1)$. Split vector constraints into two scalar rows. Elimination shows this target is spanned exactly for inconsistency. Scalar ranks are unchanged over a field extension. Route by enumerating addresses and guard rows by the corresponding digit conjunction and switch. An OR uses repeated rows. For a conjunction of $s>1$ bits use $s-1$ private coordinates and the chain $r+e_1,e_2-e_1,\ldots,-e_{s-1}$ for row $r$. Cancellation forces all coefficients equal. Combine coverage and digit presence by direct sums with concatenated targets, and combine alternatives by identifying the target lines with independent complements. The number of rows remains polynomial.

## 3. Local rank bound on a group of order eight

Write $G=\mathbb Z/8$. For a cover of $G^m$ by cylinders $Q$ fixing $k_Q$ whole symbols, let $d$ be the minimum width expressing one as a sum over $\mathbb F_2$ of terms $1_Q(s)u(s_E)$ depending on at most $d$ whole symbols including the fixed ones. The extra set $E$ is disjoint from the fixed positions. A valid rectangle of pairs $(x,y)$ specifies one such $Q$ containing $x+y$. If $P$ rectangles cover $U\times V'$ with odd multiplicity, then
$$
             |U|+|V'|-8^m\le 2P\,8^m\exp(-d^2/(98m)). \tag{1}
$$
The case $d=0$ is trivial. Otherwise choose a binary function $w$ summing to one and orthogonal to all terms of width below $d$. After negating column indices, $W_{xy}=w(x+y)$ is a sum of commuting translation matrices with coefficients $w(s)$. Its eighth power after that permutation equals the identity by characteristic two. Hence $W$ has full rank, and the left side bounds the restricted rank from below.

In a valid nonempty rectangle each side is constant at the fixed positions. On the remaining positions expand the restriction $g=w|_Q$ in the tensor basis $b_a(s)=\binom{s}{a}\bmod 2$ for $0\le a,s\le7$. The Pascal matrix is self-inverse modulo two since $\sum_t\binom at\binom tj=\binom aj2^{a-j}$. The coefficient at $\boldsymbol a$ is therefore $\sum_s g(s)\prod_i\binom{a_i}{s_i}$. A factor with $a_i=7$ is constant one. Fewer than $d-k_Q$ other factors would make this coefficient zero by orthogonality. Thus a nonzero coefficient has total index at most $7(m-k_Q)-(d-k_Q)\le7m-d$.

Modulo $T^8$ in characteristic two, $(1+T)^8=1$. Coefficient comparison gives $b_a(x+y)=\sum_{j=0}^a b_j(x)b_{a-j}(y)$ even with modular carry. Group terms on the lower-total-index side, which has sum at most $(7m-d)/2$. Padding missing positions by zero, there are at most twice $8^m$ times the lower-tail probability of a sum of $m$ uniform symbols dropping $d/2$ below its mean. Hoeffding's inequality gives the exponential factor in (1). Add the restricted matrices extended by zero. The same proof works for characteristic-two weights separated into a row factor and column factor per rectangle, whose sum is one per input pair. Multiplication by diagonal matrices cannot increase rank.

## 4. High width from a ternary system

J §§3–5 gives for $H=2^L$ a triangular ternary system with $O(HL^2)$ coordinates, maximum indegree $\Delta=O(L^2)$ and $O(HL^4)$ wires. It has homogeneous local equations and terminal $z_\star=1$. An identity over $\mathbb F_2$ summing to one on ternary assignments, each term supported on one equation's violations and charged all coordinates of that equation, must use at least $H-1$ coordinates in some term. Unused vertices may be kept before the terminal.

Split each sum into a chain of binary partial sums, keeping the old coordinate for the last output. Substitute each auxiliary by its sum of at most $\Delta$ original coordinates on any assignment. The old coordinates remain independent. Add dummy zero sources to obtain exactly $m$ coordinates, terminal last. Choose the largest $L$ with $C_0 2^L L^4\le m$. Then $L=\Theta(\ell)$ and $H=\Theta(m/\ell^4)$. Write each binary equation as $z_v=c_v z_i+d_v z_j$ using zero coefficients for absent parents.

In $\mathbb F_9=\mathbb F_3[t]/(t^2+1)$ put $g=1+t$. Then $g^2=2t,g^4=2,g^8=1$, so $U(s)=g^s$ traverses all nonzero vectors of $V$ in the basis $1,t$. Let $P$ take first coordinate, $e=(1,0)^\top$, $b_0=(0,1)^\top$. Require
$$
 U(s_v)=e(c_v P U(s_i)+d_v P U(s_j))+b_0,\qquad P U(s_m)=1. \tag{2}
$$
Omit terms of absent parents. Complete local violating patterns form a cylinder cover because the recurrence forces all first coordinates zero. Restrict every symbol to $U(s_v)=(z_v,1)^\top$. This is a three-point restriction, with no subgroup assumption. Substitute partial sums and padding. Each nonzero term in a width-$d_8$ identity is supported on an old equation's violation or the terminal violation. Including the whole equation costs at most $(d_8+2)(\Delta+2)$ coordinates. Consequently
$$
              (d_8+2)(\Delta+2)\ge H-1,\qquad
              d_8=\Omega(m/\ell^6),\qquad d_8^2/m=\Omega(R).
$$

## 5. From search to a total function

Fix these predecessors and take $D=1$. For $a\in G$ let $T_a$ be multiplication by $g^a$ as a two-dimensional ternary linear map. For $x\in G^m$ activate just
$$
 T_{x_v}Y_v=e(c_v P T_{x_i}Y_i+d_v P T_{x_j}Y_j)+b_0,\qquad P T_{x_m}Y_m=1 .
$$
Missing parents contribute zero. Invert the left map for a row of the required form. Induction forces every transformed value to be $b_0$ and hence contradicts the terminal. Removing any active switch loses coverage, and removing an address rail loses completeness, so this is a minimal positive $a(x)$. For $y\in G^m$ set $Y_v=U(y_v)$ and activate every row it satisfies, giving a negative $b(y)$ with coverage. Each positive difference identifies an equation of (2) violated at $x+y$, since $T_a U(b)=U(a+b)$. Communicating the at most three local symbols per side costs at most 18 bits and fixes the full cylinder.

On a monotone circuit accepting some $a(x)$ and rejecting all $b(y)$, the positive player selects a true child at OR and the negative player selects a false child at AND. With fan-in two and depth $h$ this yields at most $2^{h+18}$ rectangles after refinement. By (1), with $\kappa>0$,
$$
                 \Pr_x[C(a(x))=1]\le2^{h+19-\kappa R}. \tag{3}
$$
Here $x$ is uniform, with no injectivity requirement on $a$. For a formula the rectangle count is at most its leaf count times $2^{18}$. Fixing all but one slot in every block to zero preserves these lower bounds for $D>1$.

For a characteristic-two monotone span program choose on each positive a representation $\sum_j u_j(x)r_j=\tau$ of the target by available rows. On each negative choose a functional $v_y$ killing every available row and taking value one on the target. Thus $\sum_j u_j(x)v_y(r_j)=1$. Each nonzero product is supported on a correct difference rectangle. Refine by the same 18 bits and keep separated weights. The weighted version of (1) gives the row bound. Different-characteristic separations themselves have prior examples, e.g. [Pitassi and Robere, §7](https://www.cs.toronto.edu/~toni/Papers/pr-stoc18.pdf#page=12).

## 6. Projection and a common measure

Fix a good graph, choose $x$ uniformly and give each active data block one uniformly random active slot, independently. Set unused positions to zero. These are minimal positives. Equivalently preselect one slot $J_i$ per block and first reveal only the slots in active blocks. Select a cheap accepting walk by a fixed rule if one exists. For a budget $D(q+1)/2$ of distinct negative slots in all-zero blocks, the number of hidden representatives tested has conditional mean at most $(q+1)/2$. Hence with probability at least $1/2$ it is at most $q$. The walk cannot use the unexposed randomness in its selection.

For each fixed vector $J$, enumerate sets $Z$ of at most $q$ blocks. Zero these blocks and all nonrepresentative slots, evaluate constant tests, and delete negative tests of remaining representatives. Take the OR of the resulting monotone programs. Acceptance on $z$ implies original acceptance on the sparse encoding of $z\setminus Z$. By soundness and monotonicity every $b(y)$ is rejected. When the selected walk hits at most $q$ hidden representatives it survives for their set $Z$. Removing duplicate parallel tests and squaring Boolean reachability matrices gives total fan-in-two depth at most
$$
 O(\log^2(S+2)+\log(b+2))+\left\lceil\log\sum_{j\le q}\binom bj\right\rceil.
$$
See also [the general projection argument](L_PROJECT.md). Set $q=\lfloor\epsilon R/\log(\ell+2)\rfloor$. The last term is $O(\epsilon R)$ for sufficiently large $\ell$ at fixed $\epsilon$ by the binomial estimate. Choose $\epsilon$ and then $c$ small so the total is at most $\kappa R/2$. Apply (3) for each fixed $J$, average and multiply by two for retention. As $D=\Theta(N/m)$, the budget is at least the claimed threshold. Counting all tested zero bits can only make the cheap event smaller.

## 7. Sampling without a graph oracle

Existence with probability tending to one does not give the required exponential tail. Use the following variant of J §4, with $C=1024$. Increase $I_D$ at a weight-$w$ node to $(C+6)wL$ entries. Give each output six private predecessor rows of coefficient one with no other successors in $K_D$. Retain $CwL$ random rows, adjusting column sets to the new sizes. Sample **all nodes separately**. Call a node good if its own random matrices pass both requirements in J §4 as applicable. It need not have good descendants. Give a good leaf threshold 1, a good internal node the sum of its children's thresholds, and a bad node threshold zero. The root threshold is at least $H$ minus the sum of weights of all bad nodes.

For the marked-time statement of J §5 replace the price threshold $w$ by $t_D\le w$, leaving the endpoint condition $3w$ and displacement thresholds unchanged. At $t_D=0$ use the whole interval. The private rows give input displacement at least $6\cdot40w-6w=234w$. Otherwise use the same large-jump test and retain the marks with $p_D<t_D$. Their child endpoint prices are still below $2h$ when $w=2h$. The two nested high sublists would give at one low mark $p_D\ge t_A+t_B=t_D$. This proves the modified statement. The root price lower bound is now the root threshold.

Sample bottom up, the two cross-links before the ancestor matrix at a given node. For each matrix separately condition on each column having at most $100CL$ marks. For large $L$ this event has probability at least $1/2$ by the column tail and $O(2^L L^2)$ columns per matrix. Perform the independent-row analysis of J **before** conditioning, then divide by this probability. With every possible earlier history, including failed descendants, the candidate count for $A_D$ remains valid because $N_D$ is fixed. Thus for some $\gamma>0$ the conditional probability of a bad node is at most $\exp(-\gamma w L)$. No independence of node failures is needed. For $Z$ the total bad weight and $\theta=\gamma L/2$, each conditional exponential moment is at most $\exp(e^{-\gamma w L/2})$. Iteration over fewer than $2H$ nodes yields
$$
       \Pr[Z>H/2]\le\exp(-\gamma HL/4+2H e^{-\gamma L/2})
                     =\exp(-\Omega(HL)).
$$
Except on this event use $\lfloor H/2\rfloor$ in the ternary lemma. All rates persist.

For size accounting the original vertices including the output tree number at most $2100HL^2$, indegree at most $(L+2)100CL+8\le400000L^2$, and binary conversion adds at most the wire count. Thus $C_0=2^{31}$ suffices. Repeatedly generate each matrix until the column cap holds. Generate exact ternary samples and block indices by rejection from fair bits. Mark probabilities have dyadic denominators. Truncate each rejection loop after $H^2$ attempts and on timeout use a valid fixed all-zero address layout, zero predecessor coefficients and the positive of §5 with $x=0$ and first slots. This fallback is still minimal. The total variation cost by coupling is at most $\operatorname{poly}(m)2^{-H^2}$, since each ideal trial fails with probability at most half for large sizes and the number of bounded calls is polynomial. At small sizes use the fixed positive when applicable. Writing the input costs an additional $O(N)$ bit outputs. No vector test for goodness is run. Since $HL=\Omega(m/\ell^3)$ the graph and truncation losses preserve the claimed exponential tail. The mixed measure is uniform-algorithm samplable. It need not be uniform over all minimal positives.

The result addresses monotone depth and negative probes on the same padded function. The L algorithm explicitly prevents using it as an unrestricted state lower bound.
