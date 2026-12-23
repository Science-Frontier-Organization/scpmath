# A logarithmic invariance principle for random chain decompression

审查稿 · Working paper　[D · 随机历史加法的对数极限](../units/D.md) · [版本与勘误 · Edition notes](../EDITION.md)

Independent research draft, 22 December 2026. Grade C, pending adversarial review. The graph model here is a chain proof with shared references. The probability space differs from that of [unrestricted compacted trees](DECOMPRESSION.md).

## 1. The recurrence and the claim

Fix an integer $b\ge1$. Let the variables $U_{ij}$, $i\ge1$, $1\le j\le b$, be mutually independent, each uniform on $\{0,\ldots,i-1\}$. Put
$$
 X_0=1,\qquad X_i=X_{i-1}+\sum_{j=1}^b X_{U_{ij}}. \tag{1}
$$
For $b=1$ this is exactly the Ulam–Kac adder of [Bonner, Journal of Applied Probability (2026), (1.1) and Conjecture 1.2, pp.1–2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7966B8510069EBDCC2A55A22AC10C3E9/S0021900226101363a.pdf/on_the_moments_of_the_ulamkac_adder.pdf#page=2). Bonner's Theorem 1.1 concerns the exponential growth rates of positive integer moments. In [Wallner, Annals of Combinatorics (2026), §3](https://link.springer.com/article/10.1007/s00026-026-00816-y), the uniform $(b+1)$-ary chain has a fixed first child at the previous vertex and $b$ independent pointers. Its decompressed leaf count is $X_n$ and its internal size is $(X_n-1)/b$. Thus (1) is directly about unfolding a chain of shared subproofs. We will prove the following assertion, which in particular would resolve Conjecture 1.2 as formulated in Bonner's paper.

**Theorem 1.** There are absolute constants $0<\lambda<1$ and $0<v<\infty$, independent of $b$, such that, with
$$
 \mu_b=2\sqrt b\,\lambda,\qquad \sigma_b^2=2\sqrt b\,v ,
$$
one has
$$
 \left(\frac{\ln X_{\lfloor nt\rfloor}-\mu_b\sqrt{nt}}{\sigma_b n^{1/4}}\right)_{0\le t\le1}
 \ \Longrightarrow\ (B(\sqrt t))_{0\le t\le1}. \tag{2}
$$
Here $B$ is standard Brownian motion, with the usual Skorokhod topology, or continuous interpolation of the left side with uniform topology. At time one all fixed absolute moments converge to the corresponding normal moments, as do signed integer moments. Moreover $\ln X_n/\sqrt n\to\mu_b$ almost surely. In particular
$$\mathbb E\ln X_n=\mu_b\sqrt n+O_b(\log^{C}(n+2)),\qquad
 \operatorname{Var}(\ln X_n)\sim\sigma_b^2\sqrt n$$
for an absolute finite $C$. The same limit at time one holds for the log internal size. By [Wallner, Theorem 3.1](https://link.springer.com/article/10.1007/s00026-026-00816-y), $\ln\mathbb E X_n=2\sqrt{bn}+O_b(\log(n+2))$, giving a strict difference between the typical exponent and the mean exponent.

All probabilities below use natural logarithms. Constants may depend on a fixed moment order or $b$ when indicated. We give the proof in detail because replacing the discrete history by a continuous point process without control of shared endpoints can change the count.

## 2. An interval representation

For each pointer put an interval $(U_{ij},i]$ with its own identity. Write $Z$ for the number of subcollections of pairwise disjoint intervals, including the empty subcollection. Repeated intervals are distinct alternatives. In a disjoint collection on the first $m$ positions, either no interval ends at $m$ or exactly one such interval is used. In the latter case its chosen left endpoint is the largest permissible right endpoint of any earlier interval. This is recurrence (1), including the initial one. Thus $X_m=Z$ for the restriction to right endpoints at most $m$.

Two simple comparisons will be used. Deleting one interval changes $\ln Z$ by at most $\ln 2$ by the injection dropping that interval. If an interval contains $h$ available, mutually disjoint, strictly interior alternative intervals, the change is at most $2^{-h}$. In fact, each collection using it gives $2^h$ different collections without it by replacing it with any subset of the alternatives. This map from a collection and a subset is injective since the rest of the collection avoids the entire interval. Apply the second bound only when the alternatives are retained.

## 3. A homogeneous Poisson model

Take a unit intensity Poisson point process on $0\le x<y<\infty$. Each point represents $(x,y]$. Write $F(s,t)$ for $\ln Z$ of intervals contained in $[s,t]$, and $F(t)=F(0,t)$. Disjoint windows use independent point sets and the law is stationary under translation of the window. Endpoints almost surely have no ties. We need only elementary properties of a Poisson process, which on a bounded domain can equivalently be sampled by a Poisson count and independent uniform positions.

**Lemma 2 (cut estimate).** For each fixed $p\ge1$,
$$
 D=F(s,t)-F(s,u)-F(u,t)\ge0,\qquad \|D\|_p\le C_p \quad(s\le u\le t).
 \tag{3}
$$
The same estimate holds if the intensity lies between one and two, including a nonconstant density.

At most one interval crossing $u$ can be chosen. Hence the excess factor before taking logarithms is a sum over crossing intervals $(x,y]$ of
$$
 \frac{Z(s,x)Z(y,t)}{Z(s,u)Z(u,t)} .
$$
The denominator is at least the numerator times $Z(x,u)Z(u,y)$. Group the crossing points by $i=\lfloor u-x\rfloor$ and $j=\lfloor y-u\rfloor$. Use the $i$ whole unit windows immediately left of $u$ and the $j$ immediately right. For every nonempty window (one that contains an entire interval), selecting or skipping a representative gives a factor two. If $N_{ij}$ is the number of crossing points in the box and $A_{ij}$ is the number of these occupied windows, the total excess in this box is at most $N_{ij}2^{-A_{ij}}$. Boxes outside the domain are omitted. $N_{ij}$ is Poisson with mean at most two and independent of all those within-window events. The latter are independent, each with probability at least $1-e^{-1/2}$. Therefore $\|N_{ij}2^{-A_{ij}}\|_p\le C_p e^{-c_p(i+j)}$. Use $\ln(1+x)\le x$ and the triangle inequality in $L^p$ to sum over $i,j$. This proves (3).

**Lemma 3 (mean, variance and higher centered moments).** For the homogeneous process, uniformly for $t\ge1$,
$$
 m(t)=\mathbb E F(t)=\lambda t+O(1),\quad
 V(t)=\operatorname{Var}F(t)=vt+O(\sqrt t),\quad
 \mathbb E|F(t)-m(t)|^{2p}=O_p(t^p)\quad(p\in\mathbb N,\ p\ge1).
 \tag{4}
$$

Indeed the defect of additivity of $m$ is bounded. The limits of $2^{-j}m(2^j t)$ exist by summing the errors, differ from $m(t)$ by $O(1)$, and give a locally bounded additive function, hence $\lambda t$. A positive lower bound for $\lambda$ follows by retaining a representative in each occupied unit window. Local boundedness follows from $\ln2$ times the number of points.

For the variance, independence and (3) give $\sqrt{V(t)}\le\sqrt{2V(t/2)}+C$. Iteration down to lengths in $[1,2]$ gives $V(t)=O(t)$, also bounded for $t\le1$. An arbitrary split now has variance defect at most $C\sqrt{t+1}$ by Cauchy–Schwarz applied to the centered cut error. Again use $2^{-j}V(2^jt)$. The summable differences are bounded in total by $O(\sqrt{t+1})$, and additivity of the limit gives $v t$ with $v\ge0$.

For the $2p$th moment, $p>1$, assume the result up to $2p-2$. The independent centered half sums have even moment at most $2M_{2p}(t/2)+C_p t^p$, where $M$ denotes the centered moment. Terms with one factor of exponent one vanish, and all other mixed terms have both exponents at most $2p-2$. Add the centered cut error using $(|x|+|y|)^{2p}\le(1+\varepsilon)|x|^{2p}+C_{\varepsilon,p}|y|^{2p}$. Taking $2(1+\varepsilon)<2^p$ and iterating proves (4).

**Lemma 4 (strict constants).** One has $v>0$ and $\lambda<1$.

Adding a fixed interval of length at most one changes $F(T)$ by
$$
 g(Q)=\ln(1+e^{-Q}),\qquad Q=F(T)-F(0,x)-F(y,T)\ge0.
$$
Two cuts and the expected count in the middle window give $\mathbb E Q\le C$ uniformly even for densities between one and two. Hence the expected gain is at least a constant $d>0$ by Jensen's inequality for the decreasing convex $g$. Write $A_T=\{0<x<y<T,\ y-x\le1\}$ and $M_T$ for its count. For $T\ge1$, $|A_T|=T-1/2$. Conditioning on the count and summing the Poisson probabilities gives
$$
 \operatorname{Cov}(F(T),M_T)
 =\int_{A_T}\mathbb E[\Delta_{x,y}F(T)]\,dx\,dy\ge d|A_T|.
$$
Here $\Delta$ denotes the gain on adding a point. Cauchy–Schwarz and $\operatorname{Var}M_T=|A_T|$ imply $v\ge d^2$.

For the strict upper bound on $\lambda$, $\mathbb E e^{F(T)}=\cosh T$. Indeed the mean number of disjoint collections of $j$ intervals is the volume of $2j$ ordered endpoints, $T^{2j}/(2j)!$, obtained by sorting the chosen intervals in time order. Now raise the intensity on $A_T$ from one to $1+\varepsilon$, $0<\varepsilon\le1$. The derivative of the tilted expectation of $F(T)$ with respect to this increase is the integral of the mean gain on $A_T$, by differentiating the Poisson count series. The interchange is justified on this compact range by the linear bound on $F$ in the count. Thus the mean increases by at least $d\varepsilon|A_T|$. The log density of the tilted process relative to the original is $M_T\ln(1+\varepsilon)-\varepsilon|A_T|$. Applying Jensen under the tilted law to the original expectation yields
$$
 \ln\cosh T\ \ge\ m(T)+[d\varepsilon-(1+\varepsilon)\ln(1+\varepsilon)+\varepsilon]|A_T|.
$$
For small fixed $\varepsilon$ the bracket is strictly positive. Divide by $T$ and take the limit.

## 4. The Poisson limit process

First divide $[0,T]$ into $j=\lfloor T^{1/3}\rfloor$ equal windows. The sum of the $j$ independent log counts differs from $F(T)$ by $O(j)$ in $L^1$ by (3), which is $o(\sqrt T)$. Their total variance is asymptotic to $vT$ by (4), and the sum of fourth centered moments divided by $T^2$ is $O(1/j)$. The Lyapunov central limit theorem proves the scalar limit. The centering difference from $\lambda T$ is $O(j)$.

For a fixed list of disjoint successive windows with endpoints at deterministic fractions of $T$, increments of $F$ differ from the within-window log counts by $O(1)$ in $L^p$ by (3). These counts are independent. Applying the scalar result on each positive-length window proves finite-dimensional convergence of $(F(Tt)-\lambda Tt)/\sqrt{vT}$ to standard Brownian motion. For integer grid increments of length $h\ge1$, (3) and (4) bound their fourth moments after subtraction of $\lambda h$ by $C h^2$. Linear interpolation on the integer grid therefore gives a fourth-moment bound $C|t-s|^2$ in rescaled time. On subintervals shorter than a mesh step use the linear factor, splitting at the intervening grid point if needed. This proves tightness by the Kolmogorov criterion. Monotonicity and the bounded fourth moments of unit increments make the supremum discrepancy of the original and interpolated processes $o_{\Pr}(\sqrt T)$ before normalization by a union bound. This proves the functional assertion for the homogeneous process.

## 5. Coupling all discrete prefixes to the same Poisson process

**Lemma 5.** For each $n$ couple the discrete process to a unit intensity Poisson process. Write $t_i=2\sqrt{b i}$, $C_i=[t_i,t_{i+1})$, $\Delta_i=t_{i+1}-t_i$ for $0\le i\le n$. For every fixed finite $p\ge1$,
$$
 \left\|\max_{0\le m\le n}|\ln X_m-F(t_{m+1})|\right\|_p
 \le C_{p,b}\,(1+\ln(n+2))^{C_p}. \tag{5}
$$
The coupling can be chosen independently of $p$. Constants in estimates below may depend on $b$.

**Long intervals.** Put $R=(\ln(n+2))^2$. A discrete pointer from $i$ to $j<i$ has cell pair $(j,i)$. A continuous interval uses the cells of its two endpoints, in the same order. First omit all intervals with cell distance $t_i-t_j>R$ in the two models. In either model the total cost of this step has $L^p$ norm tending to zero faster than every inverse power of $n$.

Here are details for that assertion. Fix a constant $h$ sufficiently large in terms of $b$. Use windows $[rh,(r+1)h)$ on the rescaled axis, for integers $r\ge1$. For the discrete model call a window occupied when some pointer has both point coordinates $t_j,t_i$ in it. The probability is bounded below uniformly in $r$. Indeed both halves contain at least $c_b r h^2$ grid points, by inverting $t_i=2\sqrt{bi}$ and allowing for rounding. Each later-half index $i\le C_b r^2h^2$ has probability at least $c_b'/r$ of choosing an earlier-half index even in its first slot. The trials over different $i$ are independent. Only full windows in the domain are used. For the Poisson model require an interval with both actual endpoints in the window, of probability $1-e^{-h^2/2}$. In either case the window indicators are independent for disjoint windows.

A long interval encloses at least $c_h R$ consecutive full windows for large $n$, allowing for both endpoint cells, of widths at most $2\sqrt b$, and discarding the initial window. A union bound over consecutive runs and a binomial tail show, except with probability at most $C n^2e^{-cR}$, that every such run has at least $c'R$ occupied windows. The witnesses in those windows are retained short intervals. By §2 their availability bounds the total deletion cost by the original count of intervals times $2^{-c'R}$. This holds simultaneously in every prefix, since all witnesses lie strictly inside the deleted interval. On failure use the count times $\ln 2$. The count is $bn$ in the discrete model and Poisson of mean $t_{n+1}^2/2$ in the continuous one. Cauchy–Schwarz gives the asserted $L^p$ bound. Continuous intervals within a single cell may now be deleted separately. Their number is Poisson of mean $\sum_i\Delta_i^2/2=O_b(\ln(n+2))$.

**Cell counts.** Keep $j<i$ with $t_i-t_j\le R$, and call these pairs admissible. For a slot at $i$, let $q_i$ be the number of admissible $j$ divided by $i$. The short process in this slot is a Bernoulli occurrence of probability $q_i$, followed by a uniform choice of such $j$ on occurrence. Couple this to a Poisson count of mean $q_i$. Use a single retained item when the Poisson count is positive. When it is zero, add one item to the Bernoulli side with conditional probability $(q_i-1+e^{-q_i})/e^{-q_i}$. This lies in $[0,1]$. Give common items the same uniform cell choice, and use fresh uniform choices otherwise. A missing Bernoulli occurrence can be completed by an independent uniform choice among the nonadmissible cells when reconstructing the full discrete sample.

For each positive integer $a$ the $a$th moment of the number of unequal items per slot is $O_a(q_i^2)$, by the Poisson probabilities for counts at least two and the probability of adding an item at zero. Slots are independent. Since $q_i\le\min(1,C_b(R+1)/\sqrt i)$, the sum of their second-order parameters is $O_b((R+1)^2\ln(n+2))$. Expanding an integer moment of the sum of independent discrepancies, grouping equal indices, thus bounds every fixed norm by a polynomial in $\ln(n+2)$. Noninteger orders follow from larger integer orders.

The Poisson items now have independent cell counts of means $b/i$ per admissible pair. The desired means are $\Delta_j\Delta_i$. We have
$$
 \sum_{(j,i)\ {\rm admissible}}|\Delta_j\Delta_i-b/i|
 = O_b((R+1)^2\ln(n+2)). \tag{6}
$$
For $i\le C_b(R+1)^2$ sum the two masses separately, both $O_b((R+1)^2)$. For larger $i$, $i-j=O_b((R+1)\sqrt i)$ and $j\ge i/2$ by taking $C_b$ large. The formula $\Delta_i=2\sqrt b/(\sqrt{i+1}+\sqrt i)$ gives a relative error $O_b((R+1)/\sqrt i)$ per pair. There are $O_b((R+1)\sqrt i)$ choices of $j$ per such $i$, proving (6). Independent thinning or addition to match the smaller and larger means leaves a Poisson number of extra discrepancies of mean (6). Give the retained continuous intervals independent uniform endpoint positions in their rectangles. This constructs the correct continuous Poisson process there. Fill the rest independently.

**Endpoint ties.** Having paired items by cell counts does not yet preserve disjointness. Among all continuous admissible items let $D_i$ count the number incident to cell $i$. Delete every paired item having either cell with $D_i\ge2$ from both sides, as well as all unmatched items. The number of affected paired items is at most $2J$, where $J=\sum_i\binom{D_i}{2}$. On what remains, the entire order of endpoints is preserved and so are the subcollection counts at every prefix. We claim $\|J\|_p$ is polylogarithmic even though the $D_i$ need not be independent.

Independently color the Poisson items red or blue with equal probabilities. Given the items, the expected number of red-blue pairs counted with their common cells is $J/2$. By conditional Jensen it suffices to bound the norm of this colored count. Split it into four sums according to whether the red and the blue endpoint in the cell are left or right endpoints. For any fixed type the sum is $\sum_i R_i B_i$, products of independent Poisson counts, independent across $i$. The colors are independent by splitting, and within a color the chosen endpoint belongs to only one cell. Each mean is at most
$$w_i=C_b(R+1)/\sqrt{i+1}$$
by the area of admissible rectangles incident to that cell. For each integer $a\ge1$, $\mathbb E[(R_i B_i)^a]\le C_a w_i^2(1+w_i)^{2a-2}$. Summing over cells is polylogarithmic. Expansion of integer moments as before proves the claim. All these removals cost at most $\ln 2$ per item by §2. We may use the full-window discrepancy count for the supremum over prefixes. This proves (5).

## 6. Transfer and interpretation

Apply §4 with $T=t_{n+1}$. At prefix $m=\lfloor nt\rfloor$ the continuous time ratio $t_{m+1}/T=\sqrt{(m+1)/(n+1)}$ converges uniformly to $\sqrt t$. The discrepancy between $\lambda t_{m+1}$ and $2\lambda\sqrt{bnt}$ is uniformly bounded. By (5) the discrepancy between the coupled log processes is negligible on scale $n^{1/4}$. The continuous limit and deterministic time change give (2). Centered moments of every even order are bounded on this scale by (4) and (5). Uniform integrability yields convergence of all fixed absolute and signed integer moments at time one. Equation (5) gives the stated expectation error. For the almost sure conclusion the sixth moment gives
$$
 \Pr(|\ln X_n-\mu_b\sqrt n|>\varepsilon\sqrt n)
 =O_{b,\varepsilon}(n^{-3/2}).
$$
Use the first Borel–Cantelli lemma on the original discrete process. There is no requirement of joint couplings in $n$ for this argument. Finally $X_n\ge1+bn$ so passage from $\ln X_n$ to $\ln((X_n-1)/b)$ for $n\ge1$ changes the result by a bounded term. This finishes the proof.

[Ben-Naim and Krapivsky, 2002, Eq. (6) and Fig. 2](https://arxiv.org/pdf/cond-mat/0208072#page=2) report simulations for the binary model. No fitted parameter was used to obtain (2). The new constants here are defined by limits in the unit Poisson model. We have not evaluated them in closed form. The statement concerns chain unfoldings in (1). A general acyclic shared proof need not have this recurrence. No implication about unrestricted branching-program size is asserted.
