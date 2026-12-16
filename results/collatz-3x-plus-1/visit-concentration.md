# How many visits reveal the proportion of exact Collatz cuts?

## 1. A uniform estimate and the sharp scale

Use the shortcut $T(2k)=k$, $T(2k+1)=3k+2$. Write $B_i=T^i x\bmod2$,
$u_i=\sum_{j<i}B_j$,
$$
          S_i=2u_i-i,\qquad Z_i=T^ix-x3^{u_i}2^{-i}.
$$
Take the paths of [Window comparison](window-comparison.md), WC (1).
Thus the first global minimum $a$ is fixed, prime to three,
the shortcut length $s$ and odd count $d$ are specified,
$|s-2d|\le C\sqrt d$, and $d\to\infty$. One may restrict the final
correction to a fixed interval of positive limiting mass and
the start to one class modulo any odd $Q\le e^{\kappa d}$ in
the range of WC. Give the starts equal probability. The main case
$a=1$, $s=2d$, $Z_s<1/4$ uses the entire layer
$\mathcal D_d$ of [Full clock law](full-clock-law.md), FCL.

For an integer interval $J\subset[0,s)$ put
$$
 C_J(h)=\#\{i\in J:S_i=h\},\qquad
 C_J(h,v)=\#\{i\in J:S_i=h,\ Z_i<v\}.
$$
Use the stationary correction distribution $F(v)=\Pr(Z^\infty<v)$
of [Local time and exact cuts](local-time.md), LT (6). At $h=0$,
$v=1$ the second count is the number of exact cuts in $J$, since
then $i=2j$, $u_i=j$, $T^ix=\lceil x(3/4)^j\rceil$. Write $p=F(1)$,
so $0<p<1$.

**Theorem.** With probability tending to one, simultaneously over
all $J$, all integer $h$ and all real $v$,
$$
 \left|C_J(h,v)-F(v)C_J(h)\right|
           \le C_1\big(\sqrt{C_J(h)\log s}+\log s\big).
 \tag{1}
$$
The constant is fixed. In particular by LT (15) or
[Exact dates, paths and local times](minimum-local-time.md), ML §3,
the supremum of the left side is
$O_{\mathbb P}(s^{1/4}\sqrt{\log s})$.

For any deterministic positive integers $m_s$, with the empty
supremum taken as zero,
$$
 \sup_{J:C_J(0)\ge m_s}
       \left|\frac{C_J(0,1)}{C_J(0)}-p\right|
             \ \xrightarrow{\mathbb P}\ 0
 \quad\Longleftrightarrow\quad
                    \frac{m_s}{\log s}\longrightarrow\infty .
 \tag{2}
$$
In the forward implication it suffices to consider the single
level and mark displayed. In the reverse implication the conclusion
holds for every level and threshold at once, with the corresponding
denominator and $F(v)$. The scale concerns the number of visits,
which can be much smaller than the length of the interval.
In fact if $m_s\le K\log s$ the left side exceeds a constant
depending only on $K,p$ with probability tending to one.

For $m_s/\log s\to c\in(0,\infty)$ see
[Extreme fractions](extreme-fractions.md) for the limiting
maximum and minimum fractions and the leading constants of
the longest runs in the number of visits.

The upper bound uses two facts. At visits to a fixed level, fair
bits give an affine recursion contracting by at least the factor
$3/4$ per return. A maximal estimate for this recursion works
even with a random number of visits. The comparison in WC transfers
the estimate simultaneously on well separated intervals, with
their actual positions relative to the level retained. Section 6
gives further populations, including fixed numbers of prime factors.

## 2. The stationary sequence observed at visits

For independent fair bits read from right to left, the correction is
$$
 Z^\infty=\sum_{j\ge1}\frac{B_j}{2}
                        \prod_{r<j}\frac{3^{B_r}}2 .
$$
Here the indices denote order of reading. We use LT (7)–(9),
in particular for the truncation to $k$ bits
$$
 \mathbb E\sqrt{Z^\infty}<\infty,\quad
 \mathbb E\sqrt{Z^\infty-Z^{[k]}}\ll\rho^k,\quad
 \sup_v |F(v+\delta)-F(v)|\ll\delta^\alpha
 \tag{3}
$$
for some $\rho<1$ and $\alpha>0$. The exponent
$\log(4/3)/\log16$ suffices.

Consider a two-sided fair sequence and the walk given by its signs
$2B_i-1$. For a position $i$ the stationary mark uses
$B_{i-1},B_{i-2},\ldots$ in this order. Read the walk backwards
from a fixed right endpoint. Before reading $B_{i-1}$ the position
relative to the right endpoint is already known. At the first hit
of a specified integer level the unused bits are fresh. The successive
returns to that level cut the unused bits into independent excursions
with the first-return law of the simple symmetric walk. These times
are finite almost surely by recurrence, for example by the ruin
probabilities on increasing finite intervals.

For one such excursion of length $r$ take its correction $D$ in
the order of reading as in (3), and its multiplier $A$. Then
$$
     D\ge0,\qquad A=3^{r/2}2^{-r}=(3/4)^{r/2}\le3/4,\qquad
                        \mathbb E\sqrt D<\infty .
$$
Indeed $D$ is bounded by the stationary sum using this same
excursion followed by fresh independent bits. If the marks at
successive visits in the order of reading are $Y_1,Y_2,\ldots$,
then $Y_j=D_j+A_jY_{j+1}$. The excursion pairs are independent
and identically distributed, with $(A_j,D_j)$ independent of
the subsequent marks. Consequently each finite list of marks
in reverse order has the law of a stationary Markov chain with
transition
$$
             X_{n+1}=D_{n+1}+A_{n+1}X_n ,
 \tag{4}
$$
where the new pair is independent of the past. Its initial law
is $F$, invariant because cutting the infinite series at a return
leaves an independent series of the same law. This argument
concerns successive visits in an infinite fair extension. It
does not condition on their number in a finite interval.

## 3. Exponential control of partial sums at visits

Put $f_v(x)=\mathbf1_{\{x<v\}}-F(v)$ and let $P$ denote transition
(4). Uniformly in $v$, positive integers $n$ and $u>0$,
$$
 \Pr\left(\max_{m\le n}\left|\sum_{j=0}^{m-1}f_v(X_j)\right|>u\right)
                 \le C_2\exp\big(-c_2\min(u^2/n,u)\big).
 \tag{5}
$$
We prove this without a total variation mixing assumption on
the chain.

### 3.1. A bounded region for the recursion

With $V(x)=1+\sqrt x$ there exist $R<\infty$ and $r_0<1$
such that
$$
          PV(x)\le r_0 V(x)\quad(x>R),\qquad
                         \sup_{x\le R}PV(x)<\infty
$$
on the nonnegative half-line. This follows by subadditivity and
$\sqrt A\le\sqrt{3/4}$. Start from $x$ and couple to a stationary
copy with the same driving pairs. After $n$ steps their distance
is at most $(3/4)^n |x-X_0^*|$, where $X_0^*$ is the stationary
initial point. By (3), comparing each threshold with the stationary
copy within distance $(3/4)^{n/2}$ and using Markov on the square
root of the distance gives
$$
                |P^n f_v(x)|\le C_3 r_1^n V(x)
$$
for some $r_1<1$. Thus $g_v=\sum_{n\ge0}P^n f_v$ is defined,
$|g_v|\le C_4 V$, $g_v-Pg_v=f_v$, with constants independent
of $v$. The series can be integrated after one step since
$PV(x)<\infty$.

From $x\in[0,R]$ let $\tau$ be the first return to $[0,R]$
at a positive time. Then
$$
               \mathbb E_x[V(X_n)\mathbf1_{\{\tau>n\}}]
                     \le C_5 r_0^{n-1}\qquad(n\ge1).
$$
This follows by bounding the first step and iterating the drift
bound on the outside. In particular the return time has a
uniform exponential tail. The initial waiting time until the
first visit, allowing time zero under the stationary law, also
has such a tail since $\mathbb E V(X_0)<\infty$.

The variables
$$
        W=\sum_{j=0}^{\tau-1} f_v(X_j)+g_v(X_\tau)-g_v(X_0)
$$
have conditional mean zero at each start in the region. Indeed
the expression at any deterministic terminal time is a martingale
by the equation for $g_v$. Stop first at $\tau\wedge n$.
The outside estimate just given sends the residual $g_v$ term
there to zero in expectation, and $\mathbb E\tau$ is finite.
Both boundary values of $g_v$ are bounded by $C_4(1+\sqrt R)$.
It follows that $|W|\le\tau+C_6$ and, for some $\lambda_0>0$,
$$
             \mathbb E_x e^{\lambda W}\le e^{C_7\lambda^2}
                 \qquad (|\lambda|\le\lambda_0,\ 0\le x\le R).
$$
Use the exponential tail and the second-order Taylor remainder
after the zero first moment.

Apply this bound at successive returns by the Markov property.
The exponential supermartingale for sums of the $W$ gives, for
the maximum absolute sum over at most $n$ completed returns,
the right side of (5) with suitable constants. Indeed the
one-sided bound is $\exp(-\lambda u+C_7 n\lambda^2)$, optimized
over $0<\lambda\le\lambda_0$, and we also use $-\lambda$.
Boundary terms telescope. There remain the initial waiting time,
a bounded boundary term, and at most one incomplete return per
partial sum. The probability that the initial delay or any of
the first $n+1$ return lengths exceeds $u/4$ is
$O((n+2)e^{-c u})$. For $u\ge\sqrt n$ the polynomial factor is
absorbed by decreasing $c$, since then $n\le u^2$.
For $u<\sqrt n$ the trivial bound one suffices. Adjust constants
for bounded $u$ and divide the threshold among these terms.
This proves (5).

### 3.2. A random number of visits

For $U_m=\sum_{j=1}^m f_v(Y_j)$ the same bound (5) holds.
For fixed $n$ reversing the stationary chain turns each prefix
into a difference of two prefixes and costs at most a factor
two in the threshold. For $0<\theta\le1$ and $z\ge1$ we get
$$
       \Pr\left(\sup_{m\ge0}
                 \{\theta|U_m|-\theta^2 m\}>z\right)
                       \le C_8 e^{-c_8 z}.
 \tag{6}
$$
In fact for $m\le n_0=\lceil z/\theta^2\rceil$ use (5) with
threshold $z/\theta$. For $2^{j-1}n_0<m\le2^j n_0$, $j\ge1$,
use threshold $2^{j-1}z/\theta$ and terminal index $2^j n_0$.
The exponent in (5) is at least a constant times $2^j z$.
Summation proves (6). In particular there are absolute constants
$c_9,C_9>0$ with
$$
           \mathbb E\exp\big(c_9\theta |U_M|
                                -c_9\theta^2 M\big)\le C_9
 \tag{7}
$$
for **any** finite random number $M$ of consecutive visits
starting with the first one found. The left side is bounded
using the supremum in (6). No stopping-time or independence
condition on $M$ is required.

## 4. Transfer to all intervals at the two specified clocks

Let $k=\lceil C_{10}\log(s+2)\rceil$ with a sufficiently large
fixed $C_{10}$. For $i\ge k$ put $Z_i^{[k]}$ equal to the affine
correction read from just $B_{i-1},\ldots,B_{i-k}$.
We first prove (1) for this truncated correction, counting
only positions $i\ge k$.

### 4.1. Deterministic lists

Let $\epsilon$ be as in WC (2), decreasing it below $1/4$.
Take $M_0=\lceil 10k/\epsilon\rceil$. In the reverse position
variable $r=s-i$, partition
$$
                    M_0\le r\le s-k
$$
into octaves $[2^j M_0,2^{j+1} M_0)$, truncating at the right
as needed. Split each full octave into the same fixed number
$P_0>10/\epsilon$ of subintervals of lengths differing by at
most one, then intersect them with the displayed range.
Group the nonempty subintervals by their index within the
octave and by $j\bmod 5$. Each group has $O(\log s)$ pieces.
Extend each piece on its right in reverse time by $k$ positions.
The extended intervals within each group satisfy WC (2) for
large $s$. Indeed their lengths are at most $\epsilon$ times
their left endpoints, and a following octave in the group
starts at least $32$ times the previous octave's lower edge
while the extended end is within three times that edge.
This also makes the extensions disjoint within the group.

The observed bits and heights on the extended intervals
determine the truncated marks and level tests on the original
pieces. For each group it suffices to prove the estimate on its
intersection with every $J$, in the reference law. The WC
comparison then applies to the whole exceptional event for
that group. There are only $5P_0$ groups, a fixed number.
When joining their estimates, the square roots of the visit
counts sum to at most $\sqrt{5P_0}$ times the square root of
the total count. At most $M_0+k=O(\log s)$ positions at the
ends have been omitted.

### 4.2. The probability in one group

First use independent fair bits on $[0,s)$. For the walk read
from right to left put $R_i=S_s-S_i$. Fix a reverse level $g$,
one group and an interval $J$. Intersections of $J$ with the
group pieces are deterministic intervals $[a',b')$ in forward
time. The bits on $[a'-k,b')$ of these intervals are disjoint.
Reveal the intervals in order from right to left, also revealing
any gaps when they are passed. At the right end $R_{b'}$ is
known. Use the actual bits through $a'-k$ and then a fresh
independent infinite fair extension to the left, separately
for each interval. Thus the marks $Z_i^*$ on $[a',b')$ in
this auxiliary model have their full stationary past and agree
in the last $k$ input bits with the actual truncated marks.

Given all previous reveals, this interval has the model of
§2 from a specified right endpoint. In particular the bits
after the first visit to $g$ in the backward reading are
fresh, even if the search has to use the extension. Start the
search at $b'-1$, so a visit at $b'$ is excluded. If there
are $M_j$ visits in the interval, they are precisely the
first $M_j$ found. This includes $M_j=0$. For
$$
          U^{(j)}=\sum_{\substack{a'\le i<b'\\R_i=g}}
                     (\mathbf1_{\{Z_i^*<v\}}-F(v))
$$
inequality (7) holds conditionally with $M=M_j$. Auxiliary
extensions already used are independent of the unexposed
actual bits. If there are $r$ pieces, iteration gives
$$
 \mathbb E\exp\left(c_9\theta\sum_j|U^{(j)}|
                      -c_9\theta^2 \sum_j M_j\right)\le C_9^r .
 \tag{8}
$$
One may fix the extensions for the original whole pieces before
choosing $J$. When a piece is shortened, keep those actual bits
of the extension that still belong to the whole extended piece.
They form a fresh fair sequence to the left of the shortened
piece before its separate infinite extension. This realizes all
interval tests in the same enlarged probability space.

As $r=O(\log s)$, the right side of (8) is polynomial in $s$.
Putting $M=\sum_j M_j$, for any $A_0>0$ we obtain
$$
                \sum_j|U^{(j)}|
                  \le C_{A_0}\big(\sqrt{M\log s}+\log s\big)
 \tag{9}
$$
outside probability $O_{A_0}(s^{-A_0})$, simultaneously over
groups, intervals, reverse levels and thresholds.
For details, on the event $M=m\ge1$ use
$\theta=\min(1,\sqrt{\log s/m})$ in (8) and Markov's inequality.
Then $\theta^2 m\le\log s$ and
$\theta(\sqrt{m\log s}+\log s)\ge\log s$.
Sum over $m\le s$, the $O(s^2)$ intervals, $|g|\le s$ and
a grid of at most $s^2+2$ thresholds with successive $F$
values differing by at most $s^{-2}$, including both infinite
endpoints. This grid exists by continuity. For other thresholds
bracket the **signed** sum on each piece by its neighboring
grid values. For the sum of absolute values the upper bound
uses the sums of absolute values at both neighbors, plus
$Ms^{-2}$. This only changes the constant. At $m=0$ the sums
vanish.

Take $\delta=s^{-B}$ with $B\alpha>3$ in (3). On all the pieces
simultaneously, $0\le Z_i^*-Z_i^{[k]}\le\delta$ except for
probability $O(s\rho^k\delta^{-1/2})$ by (3). We can make it
$O(s^{-3})$ by fixing $C_{10}$ sufficiently large.
Bracketing the truncated tests between the stationary tests at
$v$ and $v+\delta$, and using (3) for the change in $F$, proves
the signed version of (9) for the truncated marks.
The resulting event involves just the original bits. Since the
bound holds simultaneously for all reverse levels, we may use
$g=S_s-h$ for every $h$. This choice of level is made **after**
the simultaneous estimate.

Conditioning on $u_s=d$ costs at most $O_C(\sqrt s)$ in exceptional
probability, by the central binomial bound. Take $A_0=3$.
This proves the claim in the reference law. The event with
$S_i=h$ depends only on the observed bits and heights within the
group, so §4.1 and WC give the truncated estimate on (1) of WC.

### 4.3. The actual corrections

By FCL (4) or ML §3.3, with probability tending to one all
multiplier ratios satisfy
$$
  3^{u_i-u_j}2^{j-i}\le s^{C_{11}}e^{-c_{11}(i-j)}
                    \quad(0\le j\le i\le s).
$$
Indeed their logarithms have negative drift plus a fixed
multiple of $S_i-S_j$, as in LT (17). The affine expansion
then gives $\max_i Z_i\ll s^{C_{11}}$. Hence
$$
 0\le Z_i-Z_i^{[k]}=3^{u_i-u_{i-k}}2^{-k}Z_{i-k}
                    \le s^{-B}\qquad(i\ge k)
$$
by increasing $C_{10}$ once at the start. This change is
permitted throughout §§4.1–4.2. Bracketing at thresholds
$v-s^{-B},v$ and using (3) again gives (1), with the first
$k$ and last $M_0$ positions absorbed in the logarithmic error.

## 5. Sharpness already at height zero

Fix a small constant $\delta_0>0$ and let $P=\lfloor\delta_0 s\rfloor$.
Take it small enough that the first $P$ bits in forward order are
one window allowed by WC (2). The law there is within $o(1)$ in
total variation of the corresponding part of the uniform binary
bridge. Under the latter, the probability of any event on these
bits is at most a constant times its fair probability, by bounding
the remaining binomial mass by $O(s^{-1/2})$ and using the central
lower bound for the prescribed total. Therefore any event on this
prefix of fair probability tending to one also holds with probability
tending to one on our layer.

In a fair walk the first $r=\lfloor s^{1/3}\rfloor$ excursions
from zero end by time $P$ with probability tending to one.
Indeed their independent lengths $\tau_j$ satisfy
$\Pr(\tau_j>n)\ll(n+1)^{-1/2}$. After the first step the
probability of avoiding zero is the probability that a walk
from zero stays nonnegative for $n-1$ steps, given by the
central binomial probability by reflection. Thus
$\mathbb E\min(\tau_j,P)=O(\sqrt P)$, and
$\Pr(\sum_{j=1}^r\tau_j>P)\ll r/\sqrt P$.

For any fixed $0<c_0<1/(3\log4)$ set $k_0=\lfloor c_0\log s\rfloor$.
In the first half of these excursions use disjoint groups of
$k_0$. Each group consists entirely of two-step excursions
with signs $(+1,-1)$ with probability $4^{-k_0}$, independently
across groups. The number of groups times this probability
tends to infinity. With probability tending to one there is
such a run followed by at least $\lfloor r/2\rfloor$ more
completed excursions within the prefix. This last property
is a prefix event, so it transfers by the preceding paragraph.

On this run the affine update at consecutive returns to zero is
$$
                    Z\longmapsto (3Z+1)/4 .
$$
It preserves both $Z<1$ and $Z\ge1$. Thus the half-open time
interval of this run has $k_0$ visits to zero and either all
or none of them are exact. Its centered count has absolute
value at least $k_0\min(p,1-p)$. To test any $m_s\le K\log s$,
append the next $m_s$ excursions. The appended interval and
the combined interval have $m_s$ and $m_s+k_0$ visits to zero.
Their centered counts differ by the centered count of the run.
Consequently at least one has absolute relative error at least
$$
                    \frac{k_0\min(p,1-p)}{2m_s+k_0}.
 \tag{10}
$$
This gives the asserted positive lower bound. Apply it on any
subsequence with bounded $m_s/\log s$ for the necessity in (2).
The sufficiency follows directly from (1).

The deterministic preservation of exactness on the run is
formalized in [CollatzRecordGaps.lean](../../ConjectureLab/CollatzRecordGaps.lean),
namespace `ConjectureLab.Collatz.Balanced.RecordGaps`, in
`pair_iff` and `Alternates.exact_iff`. These assertions hold at
every positive starting value without any sampling hypothesis.

## 6. Other populations

On the layer $\mathcal D_d(b_0)$ of FCL with $0<b_0\le1/4$,
(1) and (2) still hold under the separate arithmetic restriction
$\Omega(x)=j$ for any fixed $j\ge2$, optionally also requiring
squarefreeness and coprimality to six. For $j=1$ this assertion
uses the Riemann hypothesis as in FCL §8. It does not require
a total variation comparison of the individual early bits on
prime starts.

In detail use the truncated estimate of §4 with all intervals
restricted to $i\ge k$, keeping the $O(\log s)$ term.
As in LT §§5.2, 7 use $p_1=\lfloor c_1d\rfloor$ and
$r=\lfloor c_1d/5\rfloor$ for small fixed $c_1$. The failure
of the estimate on the first $p_1$ bits and the event of too
few odd inputs there are binary prefix events of probability
$o(1)$ on the full layer. In the remaining part, beginning at
the $(r+1)$st odd departure, test all intervals whose $k$ preceding
bits at each tested position also belong to this part.
Failure has probability $o(1)$ since it is included in failure
on the whole layer. This is an event on the first $d-r$ reverse
letters, because all levels are allowed, so the level origin may
be translated. The upper sieve FCL (21), divided by FCL (20),
makes both exceptional probabilities $o(1)$ under the arithmetic
restriction. The two parts overlap or touch, and skipping up to
$k$ terms at their join is allowed by (1). Use FCL §8 for the
multiplier control in §4.3. The exceptional event in §5 depends
only on the first $P$ bits. Take $\delta_0$ small enough that
$P\le p_1$ to apply the same upper sieve. This proves the result.

The bounds also extend to a fixed central date of either clock
in ML (3) and to unrestricted uniform starts up to $X$ or on
$(X/2,X]$, with the path stopped at its first global minimum
and $s$ its actual length. The same holds for the corresponding
subsets of convergent starts. In these statements (1) holds
with probability tending to one and (10) applies for each fixed
$K$ when $m_s\le K\log s$. In the other direction
$m_s/\log s\to\infty$ suffices. We make no necessity assertion
for a sequence of isolated lengths that is rarely sampled under
a random $s$.

To verify the transfer use ML (25) and (28). At arbitrarily small
cost first keep finitely many minima, a compact set of scaled dates
and bounded offsets of the odd count from the first possible one.
At these pairs use the exceptional counts on the *uncut* pair as
upper bounds for the counts after imposing $x\le X$. The resulting
normalized errors tend to zero uniformly on the retained parameters
by the proofs above. The constants in (1) can be chosen independent
of the compact set and fixed minimum. In fact the comparison
constants and the positive central binomial lower bound affect
only the vanishing exceptional probabilities. The discrepancy
constant for §4.3 is absolute by FCL (4) and its transfer in ML.
For a specified central date divide by the positive lower bound
on the profile there. On a compact set of dates sum the errors
with the factor $1/\sqrt{\pi D_0}$ of ML §5. Finally let the
discarded mass go to zero. The octave statement follows by
positivity. As $s\to\infty$ in probability by ML, bounded lengths
can be ignored. No assumption of universal convergence is used.

The argument depends on [WC](window-comparison.md), [LT](local-time.md)
and the estimates linked in their proofs. The published first-passage
and mixing inputs are from [T. Tao, *Almost all orbits of the Collatz
map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12. The concentration
argument at returns, its transfer and the necessity argument in
§5 are paper proofs.
