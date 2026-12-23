# Independent checks on the chain limit and a first-passage corollary

审查稿 · Working paper　[D · 随机历史加法的对数极限](../units/D.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. This addendum belongs to [D](D_CHAINS.md). All conclusions depending on [Theorem 1](CHAINS.md) retain its status as local paper proofs pending independent review.

## 1. Which statement is being answered?

The [2026 journal article by Bonner, p.2, Conjecture 1.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7966B8510069EBDCC2A55A22AC10C3E9/S0021900226101363a.pdf/on_the_moments_of_the_ulamkac_adder.pdf#page=2) has standard normal limit after subtracting $\mu\sqrt n$ and dividing by $\sigma n^{1/4}$. The [arXiv v2, 30 March 2023, p.2, (1.6)](https://arxiv.org/pdf/2303.03606v2#page=2) prints $\mathcal N(\mu,\sigma^2)$ instead. The difference matters. With the positive constants of our theorem, tightness forces any candidate centering constant to equal the almost sure limit $\mu_b$. For this centering, division by any fixed positive multiple of $n^{1/4}$ gives a centered Gaussian. It cannot give a Gaussian of strictly positive mean. Thus the earlier display, if read literally, is contradicted by the proposed theorem. Our correspondence is exclusively with the journal formulation. The journal p.19 also singles out first-passage behavior without a specific proposed limiting law. Section 3 below gives one such result.

## 2. Potential failure modes in the proof

1. **Shared indices.** Treat intervals as distinct occurrences. The exact count of admissible collections splits at the last right endpoint. With two coincident copies at $(0,1]$ there are three collections, not four. For $(0,1]$ followed by $(1,2]$ both can be chosen, whereas jittering their common endpoint can invalidate that choice. The same-cell deletions and the paired-item deletions in Lemma 5 are both necessary for the order argument.
2. **Independence.** Short Bernoulli occurrences are coupled to Poisson totals separately for each row and pointer slot. Conditional on an occurrence, the common mark is uniform on admissible earlier columns. Conditional on a Poisson count, the marks of all its items are independent uniforms. Counts are independent across cell rectangles after Poisson splitting. They are not independent of the matched discrete counts. No later estimate multiplies the probabilities of a discrete event and a continuous event. The errors are combined by triangle and union bounds.
3. **Dependence in the collision sum.** The endpoint incidences at adjacent cells are dependent. For the comparison by red and blue marks, the two colors form independent Poisson processes. Fixing one type of endpoint in each color partitions each process into disjoint cell classes, so only this type-specific sum has independent summands. Conditional on the original points, a pair contributes half its number of shared cells in expectation. Jensen thus gives $\|J\|_p\le2\|\sum_{a,b}J_{a,b}^{\rm red,blue}\|_p$. Bounds for the four separate sums suffice.
4. **Long intervals and prefixes.** Count only whole windows strictly between the *endpoint cells*. There are at least $R/h-O_b(1)$ for the fixed window width h. Any internal witness in such a window has cell distance at most $h+4\sqrt b<R$ for sufficiently large n. When deleting multiple long intervals all witnesses remain. Later unmatched or tied witnesses may be removed in the next comparison, charged separately. This order prevents double use of a deleted witness. Every used witness precedes the right endpoint of its long interval, so the argument is simultaneous over all prefixes.
5. **Tightness and centering.** A Poisson cut has an independent left and right interior, while the defect can depend on both. Its bounded centered $L^2$ norm is all that the variance argument uses. An integer increment of length d has centered fourth moment $O(d^2)$ for $d\ge1$ by adding one cut defect. Intervals intersecting one or two interpolation cells at scale $1/T$ have the same bound after rescaling because $(T|t-s|)^4/T^2\le |t-s|^2$ for $T|t-s|\le1$. The full process can jump. The maximum of the unit increments divided by $\sqrt T$ vanishes in probability by a fourth-moment union bound. In discrete time the maximum single increment is at most $\ln(1+b)$. These checks justify using a continuous-limit time change.
6. **Nondegeneracy.** The lower bound on the first difference of log count is an expectation integrated over added short points, not a deterministic lower bound on every instance. It uses two cuts and the small middle-window mean uniformly for each fixed added point and intensity in $[1,2]$. The conditional Poisson sum for the covariance applies at intensity one. Differentiation of the mean applies to a density tilt confined to the short strip. The linear mean gain dominates the quadratic relative entropy cost when the tilt is small. This proves both $v>0$ and $\lambda<1$ without assuming Gaussian tails for the original counts.
7. **Limits of interpretation.** The log CLT and convergence of polynomial moments of the normalized logarithm do not imply a Gaussian formula for $\mathbb E X_n^j$. Exponential weights can amplify rare samples. The claim $\ln\mathbb E X_n\sim2\sqrt{bn}$ is separately supported by the exact first moment. The process with two independent past summands and no deterministic predecessor is outside the argument.

## 3. First passage

Let $L_i=\ln X_i$, $\mu=\mu_b>0$, $\sigma=\sigma_b>0$, and $\tau(y)=\min\{i:L_i>y\}$ for $y\ge0$. The strict sign makes the function right-continuous. Using the first index with $L_i\ge y$ changes it by at most one. Then
$$
 \frac{\tau(y)}{y^2}\ \longrightarrow\ \mu^{-2}\quad\text{almost surely},
 \qquad
 \left(\frac{\tau(yu)-(yu/\mu)^2}{2\sigma\mu^{-5/2}y^{3/2}}\right)_{0\le u\le1}
 \ \Rightarrow\ (-u B(u))_{0\le u\le1}.
$$
At $u=1$ every fixed absolute moment of the normalized variable converges as well. In particular $\mathbb E\tau(y)=(y/\mu)^2+o(y^{3/2})$ and $\operatorname{Var}(\tau(y))\sim4\sigma^2\mu^{-5}y^3$.

*Proof.* Strict growth and $0<L_{\tau(y)}-y\le\ln(1+b)$ follow from (1). The strong law for $L_i/\sqrt i$ gives the almost sure assertion. Put $a=y/\mu$ and $r_y(u)=\sqrt{\tau(yu)}/a$. Monotonicity and the scalar law on a rational grid, then a grid refinement, give uniform almost sure convergence of $r_y$ to the identity including at zero. On $[0,2]$ the process
$$
 W_a(s)=\frac{L_{\lfloor a^2s^2\rfloor}-\mu a s}{\sigma\sqrt a}
$$
converges to standard Brownian motion by Theorem 1 at length $\lceil4a^2\rceil$ and deterministic rescaling. Equivalently replace the scale by that exact integer and change time by $a^2s^2/\lceil4a^2\rceil$. Since the limit is continuous and the time changes converge uniformly to a deterministic map, simultaneous convergence holds for the composition (truncate $r_y$ at 2 on a vanishing event). By construction, $a^2 r_y(u)^2=\tau(yu)$ exactly. The overshoot estimate implies uniformly
$$
 \frac{\mu\sqrt a}{\sigma}(r_y(u)-u)=-W_a(r_y(u))+O_b(a^{-1/2}).
$$
Multiply by $(r_y(u)+u)/2$ and use the continuous limit. This yields the asserted process.

For the moment assertion it suffices to use scale $a^{3/2}$ with $a\ge2$. For $x\ge1$ let $n=\lfloor a^2+x a^{3/2}\rfloor$. A delayed crossing requires $L_n\le\mu a$. The centered $2p$ moment bound from the chain theorem gives a tail at most
$$
 C_{p,b}\left(\frac{n^{1/4}}{\sqrt n-a}\right)^{2p}.
$$
For $1\le x\le\sqrt a$ the ratio is $O(1/x)$ by rationalization. For $x\ge\sqrt a$ the ratio is $O(n^{-1/4})=O(x^{-1/4})$, since n is at least a fixed factor larger than $a^2$ and $n\ge x/2$. For an early crossing take $n=\lceil a^2-x a^{3/2}\rceil$ when the threshold is positive. It requires $L_n>\mu a$ for a strict lower-tail event; the analogous ratio $n^{1/4}/(a-\sqrt n)$ is $O(1/x)$. If the threshold is nonpositive the event is empty. These bounds are uniform for $a\ge2$. Taking p arbitrarily large gives uniform integrability of every fixed power. ∎

This corollary concerns growth past a threshold. It gives no probability of landing on a particular integer and no claim about the complete first-passage distribution at fixed size.

## 4. A directed coupling and a failed experimental expectation

The first joint simulation was set to require both thinning and addition of short Poisson items. It failed because no item was thinned. In fact for every $j<i$ one has $\Delta_j\Delta_i>b/i$. Put $r=\sqrt i$. By strict concavity of the square root,
$$
 (r+\sqrt{i-1})(r+\sqrt{i+1})
 = i + r(\sqrt{i-1}+\sqrt{i+1})+\sqrt{i^2-1} <4i.
$$
Now $\Delta_j\ge\Delta_{i-1}$ and the formula in Lemma 5 gives the claim. Consequently the paired Poisson mass in all admissible rectangles can be retained before collision handling. Only independent additions are needed to reach the continuous model. The original absolute-difference estimate remains valid. The amended [test](scripts/audit_coupling.py) asserts the direction, orders actual continuous endpoints, handles accidental ties across cells, and verifies every prefix by two separate interval dynamic programs. It does not test a Gaussian tail by fitting a curve. The [replay](audit/coupling_results.json) has 324 samples and 11,124 prefix comparisons, seed 202612221734. It uses short horizons and deliberately varied fixed cutoffs, not a claim of fast convergence.
