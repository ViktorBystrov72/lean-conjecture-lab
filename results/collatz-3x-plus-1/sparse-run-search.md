# Exact clocks and a finite cycle search with a run budget

Let $T(2z)=z$ and $T(2z+1)=3z+2$ for positive integers. Each odd input costs two steps on the ordinary clock. A shortcut segment of length $t$ with $d$ odd inputs thus has ordinary length $t+d$. We consider two problems.

* Given the full binary expansion of $x>0$ and a nonnegative integer $k$, return its exact first-visit time if it first reaches 1 using at most $k$ runs of odd inputs. Otherwise return a failure indicator.
* Given $k$, decide whether a nonempty positive closed walk avoiding 1 has at most $k$ cyclic runs of odd inputs. The walk may repeat a shorter period.

Both algorithms jump over whole pairs of runs. Their bit costs are respectively
$$
 O\big((k+1)B(n,k)\log(2+B(n,k))\big),\qquad
 O\big((k+1)P(k)^{17}\log(2+P(k))\big)
$$
for the bounds below and $0<x<2^n$. Here $B(n,k)/n$ and $P(k)$ are $2^{O(k/\log k)}$ as $k\to\infty$. In particular, the first cost is $n^{1+o(1)}$ if $k=o(\log n\,\log\log n)$. The second cost is subexponential in the **value** of $k$. The cutoffs are extremely large. We give no numerical exclusion range.

The bounds use the [positive expansion and its proof](sparse-positive-runs.md) based on J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), *Annals of Mathematics* **177** (2013), 513–590, Theorem 1.2 and Lemma 15.3. The cycle bound also uses the [certified two-logarithm estimate](approximations.md). The [Lean guide](sparse-positive-roots.md) distinguishes the results using an explicit interval theorem premise from the elementary correctness statements. The bit-complexity analysis below is a paper proof.

## 1. An integer bound for all prefixes

Logs in the definitions below have base two. Set $\lfloor\log_2 0\rfloor=\lceil\log_2 0\rceil=0$ for these integer definitions only. For $k\ge0$ put
$$
 N=\lfloor\log_2 k\rfloor,\quad r=[N-57-20\lceil\log_2 N\rceil]_+,\qquad
 b(k)=
 \begin{cases}
 k & r=0,\\[2pt]
 \min\{k,\lceil 71k/(10r)\rceil\} & r>0 .
 \end{cases}
$$
Define
$$
 B(n,k)=2^{b(k)}n,\qquad \operatorname{cap}(n,k)=B(n,k)-n .
 \tag{1}
$$
These definitions use integer operations only. In particular no location of an exceptional interval is an input. As $k\to\infty$,
$$
 b(k)\le (71/10+o(1))\,k/\log_2 k.
$$

**Proposition 1.** Suppose $0<x<2^n$. If the word of the first $t$ shortcut inputs can be split into at most $k$ pairs $1^{a_i}0^{c_i}$, with every nonfinal $c_i$ positive, then
$$
 d+n\le B(n,k),\quad t+n<2B(n,k),\quad t+d+2n<3B(n,k),\quad
 T^s x<2^{B(n,k)}\quad(0\le s\le t).
 \tag{2}
$$
The first run of ones and the last run of zeros may be empty. Equivalently the smallest pair count for a nonempty word is one plus the number of internal $0\to1$ edges. The empty word takes zero pairs.

*Proof.* Write $h(x)=\log_2(x+1)\le n$. The start $v$ of a pair satisfies $2^{a_i}\mid v+1$. After $D$ previous odd inputs one has $h(v)\le h(x)+D$, since an odd step increases $h$ by $\log_2(3/2)<1$ and an even step decreases it. Hence $a_i\le n+D$ and $n+D+a_i\le 2(n+D)$. This proves $d+n\le 2^k n$.

If $r>0$, apply [(4) of the run estimate](sparse-positive-runs.md#results) with the supplied upper bound $K=k$ and scale $N$. For $U=\log_2(1+t/h(x))$ it gives
$$
 rU\le \log_2(440)\log_2(7/4)\,k\le71k/10.
$$
The last step uses $440^{14}\le2^{123}$ and $(7/4)^{26}\le2^{21}$. Consequently
$$
 d+n\le t+n\le 2^{\lceil 71k/(10r)\rceil}n .
$$
Taking the smaller bound proves the first assertion. We used the supplied $k$ throughout, so monotonicity of $b(k)$ is unnecessary.

An odd input $v\ge1$ obeys $2Tv=3v+1\le4v$, and $2Tv=v$ for even inputs. Multiplying over the word gives
$$
 2^t\le2^tT^t x\le2^{2d}x<2^{2d+n}.
 \tag{3}
$$
Thus $t<2d+n$, which proves both length inequalities. If $d_s$ counts the odd inputs among the first $s$ steps, then $T^s x\le2^{d_s}x<2^{d_s+n}\le2^{B(n,k)}$. This proves (2). $\square$

## 2. Reading whole runs from the binary input

Strip $u=\nu_2(x)$ initial zeros, leaving the odd integer $z=x/2^u$. Initialize $(t,d)=(u,0)$. Return $(t,d)$ if $z=1$. If $z>1$ and there is no remaining run, report failure. Otherwise compute
$$
 a=\nu_2(z+1),\qquad q=(z+1)/2^a,\qquad
 w=3^a q-1,\qquad c=\nu_2(w),\qquad y=w/2^c.
 \tag{4}
$$
Replace $z$ by $y$, add $(a+c,a)$ to $(t,d)$, consume one run and repeat. The initial and final tests of $z=1$ include the case of zero remaining runs.

For any positive $v$ the trailing-zero count is
$$
 \nu_2(v)=\lfloor\log_2((v\mathbin{\mathrm{xor}}(v-1))+1)\rfloor-1.
$$
Indeed subtracting one changes exactly the low $\nu_2(v)+1$ bits. All divisions in (4) are binary shifts. For $3^a$, compute $3^{\lfloor a/2\rfloor}$ once, square it and multiply by 3 if $a$ is odd.

**Proposition 2.** The algorithm returns $(t,d)$ exactly when $t$ is the shortcut first visit to 1 with $d$ odd inputs and at most $k$ maximal runs of odd inputs. The ordinary first visit is then $t+d$. The specification, including the failure case, holds without any Diophantine input.

*Proof.* While $v$ is odd we have $2(Tv+1)=3(v+1)$. From $z+1=2^a q$ with $q$ odd, the first $a$ inputs are odd and $T^a z=3^a q-1=w$ is positive and even. Exactly $c$ halvings lead to the next odd value $y$. The strictly increasing and then strictly decreasing parts of this pair cannot visit 1 internally. Conversely any complete pair with odd endpoint has the unique parameters in (4). The initial halvings have the same uniqueness and reach 1 only at their endpoint if at all. Induction on the number of allowed pairs proves both implications. Only an odd input could insert a hidden intermediate ordinary step, and its value $3v+1$ is greater than 1. $\square$

Thus increasing the budget eventually gives the first-visit time exactly when the start reaches 1. A failure for one $k$ makes no assertion about larger budgets.

**Size and bit cost.** At each call, including the last call on failure, the processed word after removing the initial $u$ zeros is a path of at most $k$ pairs starting below $2^n$. By (2) the current state has at most $B=B(n,k)$ bits and $d+n\le B$. Since $u<n$, the clocks including $u$ obey $t<2B$ and $t+d<3B$. Whenever another jump is allowed, (2) applied through the end of that jump also bounds its peak $w<2^B$ and the temporary product $3^a q=w+1\le2^B$. All its intermediate powers are at most the product.

Use the multiplication bound of D. Harvey and J. van der Hoeven, [*Integer multiplication in time $O(n\log n)$*](https://doi.org/10.4007/annals.2021.193.2.4), *Annals of Mathematics* **193** (2021), 563–617. Binary powering here costs $O(B\log(2+B))$ bit operations. The successive exponent sizes down the recursion are at most $a/2^j$, and the corresponding operand lengths are $O(1+a/2^j)$, so the multiplication costs sum geometrically. The last product has comparable cost. Shifts, bit lengths, XOR and the updates use linear time in their operand lengths. A binary counter for the remaining budget also fits this bound since $\log(2+k)=O(B)$ by (1). This proves the first stated cost for a suitable binary implementation. No timing assertion about a particular Lean runtime is needed.

For the near-linear regime, if $k\le\sqrt{\log n}$ then $b(k)\le k=o(\log n)$. For larger $k$ we have $\log k\ge\frac12\log\log n$, and $k=o(\log n\,\log\log n)$ again gives $b(k)=o(\log n)$. The remaining factors are $n^{o(1)}$.

## 3. Application to the leading-bit decoder

The [leading-bit method](prefix-clocks.md) assumes a first visit with at most $k$ maximal odd runs and has access to a prefix of the input only. With this promise, strip the initial zeros **in the proof**. The odd part has the same odd count $d$ and uses at most $k$ pairs. Applying (2) to the odd part and (3) to the original start gives
$$
 d\le\operatorname{cap}(n,k),\qquad t+n<2B(n,k).
$$
This replaces $2^k n$ in [the tail budget](prefix-clocks.md#1-input-conventions-and-a-finite-list-of-tails). In the candidate search the odd-prefix count can be capped at $B(n,k)-n$. Keep $2B(n,k)$ for the time test. For example when $k=0$ a power of two can have a positive shortcut time with zero odd inputs.

When the available bands satisfy the separation, cardinality and precision assumptions in [the panel argument](prefix-clocks.md), their answer with this cap is equivalent to the true pair of clocks. The same reduction holds for the panel using the extra odd-start promise. The Lean theorems for this step are `Positive.panel`, `Positive.panel_odd` and `Positive.exact_time`. Their separation assumptions refer to the reduced range. Shaving the odd count does not remove the need for the promise or for the band hypotheses.

For example, a complete auxiliary list for odd starts with $r$ bits or fewer and at most $j$ runs can be generated in
$$
 \big(B(r,j)+1\big)^{O(j+1)}
 \tag{5}
$$
bit operations for $r\ge1$. Include 1. Enumerate the $2l$ positive lengths in at most $l\le j$ pairs with total at most $2B(r,j)$. Starting at $y=1$, work backwards using $q=(2^c y+1)/3^a$ and $z=2^a q-1$. Require an exact positive quotient, $z>1$ and an odd endpoint for each application of (4), and check $z<2^r$ at the start of the whole word. The numerator is odd, so every exact $q$ is odd. Each reverse step increases bit length by at most $a+c+1$, which gives polynomial cost in $B(r,j)+1$ per word. Completeness follows from (2) and uniqueness from Proposition 2. This is one way to use the new bound even when a recursive tail-list construction would repeatedly double the bit length.

## 4. Length and minimum of a closed walk

Write $V(p,x)$ for the number of $0\to1$ edges of $x,Tx,\ldots,T^p x$, including the final edge. For $p>0$ and $T^p x=x$ this is the cyclic number of odd runs. Put $b=b(k)$ and
$$
 P(k)=(296+64b)2^b,\qquad Z(k)=16P(k)^{16},\qquad n_*(k)=148+32b.
 \tag{6}
$$

**Proposition 3.** If $x>0$, $p>0$, $T^p x=x$ and $V(p,x)\le k$, then
$$
 p<P(k),\qquad z=\min_{0\le i<p}T^i x<Z(k).
$$
The result holds for every positive return time with the stated valley count.

*Proof.* Rotate the closed walk to $z$, preserving $V$. Its first input is odd since a positive even input strictly decreases. Its predecessor is even since a positive odd input strictly increases. Thus the final edge of the rotated segment is $0\to1$ and its ordinary pair count, one plus the number of internal $0\to1$ edges, is exactly $V$.

With $d$ odd inputs, multiplying the step ratios and taking natural logs gives
$$
 0<p\log 2-d\log 3=
 \sum_{v\ {\rm odd\ input}}\log(1+1/(3v))
 \le d/(3z)\le p/(3z) .
$$
There is at least one odd input. By the [two-logarithm bound](approximations.md), the left side is at least $1/(16p^{15})$, so in particular $z<16p^{16}$. Also $h(z)\le5+16\log_2 p$. Applying the forward estimate at $z$ proves the sharpened closed-walk version of [(3) in the run bounds](sparse-positive-runs.md#results),
$$
 \log_2\left(1+\frac{p}{5+16\log_2 p}\right)
 \le 12+\lceil k/m\rceil\log_2(7/4)+2^{100}m^{18}440^m\qquad(m\ge1).
$$

To get an integer cutoff put $q=\lfloor\log_2 p\rfloor$ and $n=20+16q$. Then $z<2^n$, since $p<2^{q+1}$. Proposition 1 implies
$$
 2^q\le p<2^{b+1}(20+16q).
$$
If $q\ge2b+9$, write $q=b+9+j$ with $j\ge b$. Cancelling $2^{b+1}$ gives
$$
 256(j+1)\le2^{8+j}<164+16b+16j\le164+32j,
$$
which is impossible. Hence $q\le2b+8$, so $n\le n_*(k)$ and $p<2^{b+1}n_*(k)=P(k)$. The minimum bound follows. $\square$

## 5. The finite search

For each candidate $0\le z<Z(k)$, discard it unless $z>1$ and $z$ is odd. Start at $v=z$. Make up to $k$ jumps (4), stopping on a return to $z$ or on a drop below $z$. Accept only on a positive-time return. This is `Positive.probe k z`. The function `Positive.findCycle k` tries the candidates in decreasing order and returns a successful minimum or the failure indicator.

**Proposition 4.** An individual probe accepts exactly when $z>1$ and some positive-time return to $z$ uses at most $k$ valleys and never goes below $z$. The whole search reports failure exactly when every positive closed walk avoiding 1 has more than $k$ valleys.

*Proof.* Each complete pair between odd boundaries has exactly one $0\to1$ edge, its last edge. On any path from a state $\ge z$ to the odd value $z$, staying at least $z$ throughout, the last incoming edge must be $0\to1$. An odd predecessor would be smaller than $z$. Therefore such a return cannot occur strictly inside a pair. Also the minimum of a pair is one of its endpoints. If both endpoints are at least $z$, so is the whole pair. These observations prove the probe specification by removing the first pair and decreasing the remaining valley budget by one. When no valleys remain no such return is possible. The probe statement and soundness of a reported minimum are elementary.

If any walk in the second assertion exists with at most $k$ valleys, rotate it to a minimum. Proposition 3 places that minimum in the searched range and the probe accepts it. Conversely an accepted probe supplies a closed walk avoiding 1. This proves the failure equivalence. $\square$

**Cost including failed probes.** Since $b+1\le2^b$, we have $P(k)\le2^{9+2b}$ and $Z(k)\le2^{n_*(k)}$. For any tested odd $z$ all calls up to a drop or a return are initial calls of the arithmetic decoder with at most $k$ runs. The decoder itself need not reach 1. Its bit bound for this start is
$$
 B(n_*(k),k)=P(k)/2 .
$$
Thus every candidate, including every unsuccessful candidate, takes $O((k+1)P(k)\log(2+P(k)))$ bit operations. The counter over $Z(k)$ candidates has $O(\log(2+P(k)))$ bits. Computing the integer cutoff (6) and decrementing this counter fit within the stated total time. Multiplying by $Z(k)$ gives the second bound in the introduction.

The finite search can also list all admissible minima by retaining every successful probe. No computation of this search is used in the proof. It gives neither a uniform bound on the number of valleys in a hypothetical cycle nor a test for divergence of an arbitrary start.
