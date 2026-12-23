# A monotone Boolean function forcing linearly many reread coordinates

审查稿 · Working paper　[MO · 单调函数的重复读取障碍](../units/MO.md) · [版本与勘误 · Edition notes](../EDITION.md)

22 December 2026. Evidence C. We use [the Boolean manuscript](BOOLEAN_ONCE_PAPER.md), in particular its dimension and partition lemmas. This result keeps the function monotone and still in deterministic logspace with polynomial-size monotone circuits of polylogarithmic depth. The lower bound concerns actual accepting walks of ordinary signed programs.

## Mo1. Statement

There is an explicit monotone Boolean family $F_N\in\mathsf L\cap\mathsf{mNC}^2$, constants $a,b,c>0$, and a polynomial-time samplable distribution on minimum-weight positives such that, for every sufficiently large N and every sound signed nondeterministic branching program with $S\le2^{aN}$ states,
$$
 \Pr[\exists\text{ accepting walk testing at most }cN
        \text{ distinct coordinates more than once}]\le 2^{-bN}.
 \tag{1}
$$
The same holds on the uniform distribution over all minimum-weight positives. The two distributions need not coincide. Thus even **existential** semantic read-once correctness costs exponentially many states on a monotone problem. We do not require read constraints on other accepting walks, on failed computations or on inconsistent graph paths. Every vertex, free edge, repeated test and guess has the same interpretation as in the manuscript.

There is a second conclusion. On either distribution, outside an exponentially small exceptional set, **each** accepting walk either rereads a linear number of distinct 1-bits or probes almost every 0-bit. The allowed fraction of unprobed 0-bits can be chosen arbitrarily small in advance, with constants and family adjusted. These statements separate repeated positive tests from the cost of testing distinct zeroes.

## Mo2. The slice lemma on omissions

Consider a Boolean function on m bits that rejects every input of weight below k and whose set D of positive words of weight k contains no embedded $r\times r$ rectangle in the sense of §3 of the manuscript. The function can be arbitrary above this layer. Fixed extra bits are allowed. On a word of D every accepting computation tests every positive bit. Indeed, clearing every untested bit preserves that computation. Its positive support must therefore have size k.

Fix a sound program with S states. Choose integer $t\ge2$ and $0<\rho,\delta<1/2$. Write $V(m,u)=\sum_{i=0}^{\min(m,\lfloor u\rfloor)}\binom mi$. The number of words in D having even one accepting walk that omits at least $\delta m$ coordinates and rereads at most $\rho m$ distinct positive coordinates is bounded by
$$
 V(m,\rho m)\, S^{t-1}\, r^t\, V(m,\lceil m/t\rceil)\,2^{(1-\delta)m}.
 \tag{2}
$$
There is no restriction on repetition of negative tests.

**Proof.** Choose a witness for each word counted. Record its set R of repeated positive coordinates and fix them to 1. Put $h=k-|R|$, so every witness on the remaining free coordinates has h positive tests, all distinct. Cut it into t pieces with prescribed numbers of positive tests as equal as possible, assigning the negatives and guesses arbitrarily to maintain consecutive intervals. When $h<t$ empty pieces are possible. Record the $t-1$ internal endpoint states. These are the first two factors in (2). Fix this record.

Take any free input y, with no restriction on its weight. Consider witnesses in this group whose tests all pass on y. For piece i, let $\mathcal P_i$ be the family of positive supports on the free coordinates obtained in that piece among these witnesses. If there is no such witness the count is zero. Otherwise **every** independent choice from these families can be spliced on y. There are h positive tests outside R. Their union must contain at least h positions, because setting exactly this union and R to 1 and all other bits to 0 still satisfies that spliced walk. Soundness would fail below weight k. Therefore any support from one family is disjoint from any support of a different family, and all unions with R give positive words of weight k.

If two families each contain at least r distinct supports, hold the others fixed and vary those two. Their coordinate domains, the unions within the two families, are disjoint. This gives a forbidden rectangle in D. Thus at most one family has size at least r, and even that one has size at most $V(m,\lceil m/t\rceil)$. A witness's positive supports and R determine the original word. Consequently at most $r^t V(m,\lceil m/t\rceil)$ distinct witnesses in this group can be true on the same y. This bound holds locally within a record even if the program itself has unlimited ambiguity.

Average over uniform y on the free cube. Each chosen walk, including its repeated negatives, is true with probability at least $2^{-(m-|R|-\delta m)}$ since the omitted positions are outside R. Summing over records, and weakening $m-|R|$ to m, gives (2). $\square$

## Mo3. Recovering private labels without sensitivity

Keep $d=2^{-84}$, $\gamma=2^{-40}$ from the manuscript. For definiteness take
$$
 \delta=2^{-120},\quad \rho=2^{-140},\quad t=2^{140},\quad
 a_0=\delta/(32t),\quad \lambda_0=\delta/4 .
$$
Choose any fixed $r\ge 2$ before taking m sufficiently large. For $S\le2^{a_0m}$, (2) is at most $2^{(1-\delta/2)m}$ since
$H_2(\rho)+H_2(2/t)+ta_0<\delta/4$ and $r^t$ is constant. Discard **all** words counted by (2).

Consider the remaining words having an accepting walk that rereads at most $\rho m$ distinct coordinates of either value. Select such a walk separately per word. Record all repeated coordinates and their bits, and all omitted coordinates (zeroes). The latter number is less than $\delta m$. Also fix at most three more coordinates by a deterministic rule and record their values to make the number n of remaining free coordinates divisible by four. Thus $n\ge(1-\rho-\delta)m-3$. These recordings have at most
$$
 8\cdot 2^{(H_2(\rho)+\rho+H_2(\delta))m}
$$
possibilities. Fixed tests can still occur at their original positions.

Each selected walk reads every free bit exactly once. Cut by free tests into eight pieces just as in Lemma 3 of the manuscript, using $g=\lceil\gamma n\rceil$. Record the seven endpoints and the number of free positive tests in each piece. The latter record has at most $(m+1)^8$ options. For the following eight unions I also record a color of its free support $U_I$ on that walk. The unions are quarters A and B and the six shortened pairs of §3 of the manuscript. Color all subsets of the free coordinates so distinct sets of symmetric difference at most $\lceil2\delta m\rceil$ have different colors. Greedy coloring uses at most $V(n,\lceil2\delta m\rceil)\le2^{H_2(3\delta)m}$ colors, since the degree is at most the ball volume minus one.

Fix all records. Suppose another chosen word $z'$ agrees with z on $U_I(z)$. Replace the I pieces for $z'$ by those for z. This is a valid accepting walk on $z'$. The number of free positive tests is exactly the minimum possible, k minus the number of fixed 1-bits. Hence it cannot repeat a free positive position, since all 1-bits must be probed on that word. Among fixed coordinates only the originally repeated ones can be repeated positives. For the at most three additional coordinates this assertion requires care. **Before** doing the eight cuts include their single visit's piece index in the record (at most $8^3$ more choices). They are then read exactly once in the splice. Equivalently they may be taken from an additional fixed allowance if one decreases the initial repetition budget. We use the extra record here.

The entire new walk therefore rereads at most $\rho m$ positive coordinates. By the first discard, it omits less than $\delta m$ coordinates in total, even if it now repeats many negative tests. Every member of $U_I(z')\setminus U_I(z)$ is omitted. The two supports have the same size, so their symmetric difference is less than $2\delta m$. The common color forces equality. This proves the private-label property for exactly the eight unions required by Lemma 3. The argument did not assume that the spliced walk belongs to the selected list.

For a fixed support U of one of these unions, its assignment set and the complementary assignment set again give a product. Piece counts keep all these products at weight k and the fixed coordinates retain their values. The no-rectangle hypothesis on D therefore applies. These two properties are the only uses of sensitivity and rectangle avoidance in the counting part of Lemma 3. Its proof from the eight applications of (3) onward gives fewer than $2^{(1-d/2)n}$ words per record. The combined cost in bits is at most
$$
 \big(H_2(\rho)+\rho+H_2(\delta)+7a_0+8H_2(3\delta)\big)m+O(\log m)
 <dm/4
$$
for sufficiently large m. Adding back the discarded set proves
$$
 \#\{z\in D:\exists\text{ accepting walk rereading at most }\rho m
            \text{ coordinates}\}\le2^{(1-\lambda_0)m}.
 \tag{3}
$$
The explicit recording of the extra pieces closes a possible boundary error when a repeated-positive budget is used with no margin.

## Mo4. A total monotone construction

Set $\beta=\lambda_0/16$, choose integer $r\ge10/\beta$, and $D_0=r^2$. Let m be the largest number $2\cdot 3^j$ fitting $(D_0+1)m+2\lceil\beta m\rceil\le N$. Put $\ell=\lceil\beta m\rceil$, $G=\lfloor(N-2\ell)/m\rfloor$. We have $D_0+1\le G\le C$ and $N\le Cm$ for a fixed $C=4(D_0+2)$ and all large N. Use G data blocks of m bits each, two strings of $\ell$ bits and fewer than m padding bits. For lengths too small to fit the construction take majority. Use the field from §6 of the manuscript, with each data block one element, and form
$$
 P(x)=\sum_{i\in\mathbb Z/G}\sum_{j=0}^{D_0-1}x_{i+j+1}x_i^j .
$$
Set $K=\lfloor N/2\rfloor$. Accept above weight K, reject below K, and at weight K require the low $\ell$ bits of P to equal the first $\ell$-bit string. This is monotone. It lies in L by ordinary counting and the field computation of §6. To see monotone circuit membership, compute the equality test by a polynomial-size fan-in-two circuit of depth $O(\log N)$ using parity trees, and carry both polarities by De Morgan's rules. On the K layer, the complement of bit i is the monotone threshold that at least K **other** bits are 1. Each threshold has polynomial-size fan-in-two monotone circuits of depth $O(\log^2 N)$, for example using divide and conquer on the two halves and balanced disjunction over all ways to split the threshold, sharing all thresholds at a subproblem. This construction is logspace uniform. Accept if the total is above K or at least K and the resulting monotone test succeeds. This establishes the claimed full-function circuit bound.

Fix any one block i. When all other data blocks are uniformly independent, its contribution with i as the base is a uniformly random polynomial of degree below $D_0$ in $x_i$, since its $D_0$ coefficient blocks are distinct and external. The remaining terms contribute $u x_i+v$ where $u,v$ may depend on the same random coefficients. The probability that there exist **any** $u,v$ for which the low $\ell$ zero condition admits a forbidden rectangle is at most
$$
 2^{2m}3^m 2^{(r+1)m-\ell r^2}\le2^{-3m}.
$$
Indeed use the Vandermonde independence and rectangle count of the manuscript separately for each fixed pair, then a union bound. The required right hand side is absorbed in v, so there is no independence assumption about it. For a good choice of the other blocks, fixing every external bit leaves a problem of the form used in Mo2 on the weight $k=K-\text{(external weight)}$ layer of i. If k falls outside $[0,m]$ there is no target word.

## Mo5. Distributions, simultaneous per-block conclusion and limits

Under a uniform N-bit string, for any given block, the probability of being a positive of weight K and having either exceptional kind of walk in (2) or (3) for this block is at most
$2^{-3m}+2^{-(\delta/2)m}+2^{-\lambda_0m}$, for $S\le2^{a_0N/C}$. Outside coordinates can be queried arbitrarily in this application. Take the union bound over all G blocks.

For a simple sampler, choose a uniform weight $\lfloor(N-2\ell)/2\rfloor$ string on the data and padding together. Set the first auxiliary string to the low bits of P and the other to its bitwise complement. The result is a uniform sample on a subset of the weight K positives, of relative size at least $2^{-2\ell}/(N+1)$ in the entire cube. One may use uniform integer unranking, with expected polynomial time with fair random bits. The full weight K positive layer has at least this much mass as well. Each of the two conditional distributions therefore gives a probability at most $2^{-\lambda_0m/2}$ to the union of exceptions for large m.

Thus simultaneously on **each** data block every accepting walk rereads more than $\rho m$ distinct coordinates on that block. On a block with at most $\rho m$ repeated positive coordinates it also omits fewer than $\delta m$ zeroes. This proves (1), for instance with $a=a_0/C,\ b=\lambda_0/(2C),\ c=\rho/C$. Outside all data blocks there are at most $m+2\ell$ coordinates, so the second conclusion of Mo1 follows from the same constants and $G\ge r^2+1$. $\delta$ can be decreased as needed, with $\rho$ decreased and t, r increased to maintain the inequalities. The second distribution is uniform on exactly the lowest positive layer, which need not be all minimal positives under inclusion. We do not claim an efficient sampler for that full layer.

**Scope.** Mo2 does not bound the number of omitted zeros when many different 1-bits are reread. Thus (1) for this monotone function does not on its own give a total-time lower bound of $(1+c)N$. The nonmonotone theorem does give that time lower bound, by full sensitivity. Neither result rules out ordinary small branching programs. In particular this monotone function has small monotone circuits of polylogarithmic depth and is not the requested high-monotone-depth example.

## Mo6. One polarity can always be protected

**Proposition.** Every signed program on N Boolean inputs has a polynomial-overhead equivalent signed program on which every real accepting walk tests each positive coordinate at most once. Equally one can protect the negative coordinates instead. There is no monotonicity assumption.

Guess the weight w. In increasing order guess w distinct positions and test them positively, then in a second increasing scan guess $N-w$ distinct positions and test them negatively. Both succeed only at the true weight, and then they partition the coordinates. Simulate the original program with direct negative tests. Replace a positive test of i by the requirement that $N-w$ distinct positions *other* than i can be chosen and tested negatively. This is equivalent to the original test at that weight. Each successful walk now has only the initial positive scan. The gadgets use polynomially many states by counting positions and previous index, and can be generated in logspace. Flipping the roles gives the other version. These two programs need not be the same.

Thus no ordinary branching program lower bound can simply forbid repeating one polarity while allowing unrestricted tests of the other. (1) is a joint obstruction. In particular the alternatives in Mo1 cannot be converted into two simultaneous conclusions about the number of repeated bits of each sign. On the example one can choose a program with **no positive rereads at all**, but it has to test nearly every zero and reread many different ones among those zero positions.

## Mo7. Finite adversarial checks

[Reproduction](scripts/audit_monotone_once.py), [output](audit/monotone_once_results.json), seed 6221536, evidence F. The two-piece common-input argument checked 24,888 sound four-bit systems, 6,432 with more than one witness word, and 398,208 possible common inputs. For nine-bit systems there were 3,349 matched patterns after the soundness and rectangle tests. Among them **2,791 needed the repair** since they did not have equal supports. In each such case the splice supplied at least half the symmetric difference in omissions. With the original six-bit weight-three sampling, no matched pair could have two different omitted positions on one side and two on the other since there were only three zeroes. This caused the nonvacuity assertion for the second distance range to catch the inadequate test. The final version uses nine bits. An independent four-element field check verified all 5,120 one-variable affine remainders, all 4,096 inputs to a toy circuit and 252 sampled words on its weight-six layer. None of these small models is claimed to have asymptotic parameters.
