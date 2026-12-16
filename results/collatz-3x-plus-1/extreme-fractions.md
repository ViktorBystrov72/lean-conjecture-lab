# Extreme fractions of exact Collatz cuts on consecutive visits

## 1. An Erdős–Rényi law in the number of visits

Use the population of [Window comparison](window-comparison.md),
WC (1). More explicitly, $T(2k)=k$, $T(2k+1)=3k+2$, and $a$ is
fixed, positive, prime to three, with $T^i a\ge a$ for every
$i\ge0$. Use equal probabilities among starts $x$ for which
$$
 T^s x=a,\qquad T^i x>a\quad (0\le i<s),\qquad
                  u_s=d,\qquad |s-2d|\le C\sqrt d ,
$$
where $u_i$ counts the odd inputs before step $i$ and $d\to\infty$.
One may impose a fixed interval of the final correction retaining
positive limiting mass, and a starting class modulo an odd
$Q\le\exp(\kappa d)$ with the absolute $\kappa>0$ of WC. The
principal example is $\mathcal D_d$ of
[Full clock law](full-clock-law.md), FCL, at $a=1$, $s=2d$ and
final correction below $1/4$.

Write
$$
       S_i=2u_i-i,\qquad Z_i=T^ix-x3^{u_i}2^{-i}.
$$
At each visit $S_i=0$, $0\le i<s$, put a mark
$\mathbf1_{\{Z_i<1\}}$. A mark of 1 is exactly a cut satisfying
$i=2j$, $u_i=j$ and $T^{2j}x=\lceil x(3/4)^j\rceil$.
A mark of 0 indicates a missed cut at an eligible time.
Consider all nonempty consecutive lists of visits in time order.
Equivalently take the visits in an arbitrary time interval.

Fix $e\in\{0,1\}$. For $\alpha\in[0,1]$ write $R_s(e,\alpha)$
for the largest number of visits in a list having fraction
at least $\alpha$ of marks equal to $e$. Use zero if none
qualifies. In particular $R_s(e,1)$ is the longest run of marks
$e$. These lengths count **visits**, regardless of the number of
shortcut steps between them. Put $p_1=p=\Pr(Z^\infty<1)$
from [Local time and exact cuts](local-time.md), LT (6), and
$p_0=1-p$, with $0<p<1$. All logs below are natural.

**Theorem.** There are deterministic rates $I_e(\alpha)$ given
by (4) below, positive and finite for $p_e<\alpha\le1$. For
every such $\alpha$,
$$
         \frac{R_s(e,\alpha)}{\log s}
              \ \xrightarrow{\mathbb P}\ \frac{1}{2 I_e(\alpha)}.
 \tag{1}
$$
For pure runs the constants satisfy
$$
      I_e(1)\le -\log\!\left(\frac{1+3p_e}{4}\right)<-\log p_e .
 \tag{2}
$$
Thus the leading length for **each** mark is strictly larger
than the value $1/(-2\log p_e)$ for independent marks of the
same marginal frequency in a list of $s^{1/2+o(1)}$ trials.

For $m_s/\log s\to c\in(0,\infty)$ take the maximum fraction
of marks $e$ on lists with exactly $m_s$ visits, or on lists
with at least $m_s$ visits. Each maximum converges in
probability to
$$
     b_e(c)=\sup\{\alpha\in[p_e,1]: I_e(\alpha)<1/(2c)\}.
 \tag{3}
$$
One can set the maximum to zero if no list is available.
The corresponding minimum for mark 1 tends to $1-b_0(c)$.
In particular this identifies both extreme fractions throughout
the logarithmic range of [Concentration of visits](visit-concentration.md),
VC (2). The factor $1/2$ in (1) and (3) comes from the number
of visits available on a time interval of length $s$.

## 2. The stationary rate

Use the stationary Markov chain of VC §2,
$$
                X_{j+1}=D_{j+1}+A_{j+1}X_j .
$$
Here the driving pairs are independent with the law of the
affine update across one first-return excursion of a fair
sign walk. For a bit $B$ the update is
$x\mapsto 3^B x/2+B/2$. If the excursion has length $r$,
$A=(3/4)^{r/2}\le3/4$. The invariant law of $X_j$ is the law
$F$ of $Z^\infty$, with finite square-root moment and
$\sup_v \Pr(|X_j-v|\le t)\ll t^\gamma$ for some $\gamma>0$
by LT (7), (8). The excursion word has the same law when
its bits are reversed. Thus one may observe the chain from
successive returns in forward order. Starting with a fair
infinite past at a deterministic time and reading from right to
left gives the reversed stationary lists, as in VC §2.

Let $f_e(x)=\mathbf1_{\{\mathbf1_{\{x<1\}}=e\}}$ and define
$$
 \begin{split}
  q_{e,n}(\alpha)&=\Pr\left(\sum_{j=1}^n f_e(X_j)\ge n\alpha\right),\\
  I_e(\alpha)&=\lim_{n\to\infty}
              -\frac{1}{n}\log q_{e,n}(\alpha)
              =\inf_{n\ge1}-\frac{1}{n}\log q_{e,n}(\alpha).
 \end{split}
 \tag{4}
$$
The same rates appear for lists read in either direction.
We justify the limits and the properties needed below.

Every finite vector of chain values is associated. This means
that the covariance of any two bounded coordinatewise
nondecreasing functions of it is nonnegative. A single variable
has this property by subtracting the values of both functions
at an independent copy. For the induction step condition on
all states up to the penultimate one. The conditional covariance
is nonnegative by the one-variable assertion. The two conditional
expectations are nondecreasing in all the states conditioned
upon, since the last update uses an independent pair and has
positive slope. The induction hypothesis applies to their
covariance. The same conclusion holds for two nonincreasing
functions by negating both.

For either $e$, intersecting two successive block events at
thresholds $\alpha,\beta$ therefore yields
$$
 q_{e,n+m}\left(\frac{n\alpha+m\beta}{n+m}\right)
                    \ge q_{e,n}(\alpha)q_{e,m}(\beta).
 \tag{5}
$$
In particular $q_{e,n}(1)\ge p_e^n$. Subadditivity of the
negative logs at a common threshold gives (4), so also
$q_{e,n}(\alpha)\le\exp(-n I_e(\alpha))$ for every $n$.
All rates lie in $[0,-\log p_e]$. They are nondecreasing.
For rational mixing fractions take proportional lengths
in (5) and pass to the limit to get convexity for those
fractions. Approximating a real mixture from the side of the
larger threshold then gives convexity for all fractions by
monotonicity. Thus $I_e$ is continuous on $(0,1)$.
By VC (5) it vanishes below $p_e$ and is strictly positive
above $p_e$, including at 1. Hence $I_e(p_e)=0$. It is
strictly increasing on $[p_e,1]$, by convexity and positivity
to the right of $p_e$. In particular (3) uses no continuity
assumption at 1.

For (2) use the event that the next excursion consists of
the two signs $(+1,-1)$. It has probability $1/4$, independent
of the previous states, and sends $x$ to $(3x+1)/4$.
It preserves the mark exactly, including at equality. Thus
on its complement the probability of the next mark $e$,
averaged against the stationary initial state, is also $p_e$.
As a function of the current state this conditional probability
is monotone in the same direction as $f_e$. Association with
the event of $n$ preceding marks $e$ gives
$$
                q_{e,n+1}(1)\ge
                   \left(\tfrac14+\tfrac34 p_e\right)q_{e,n}(1).
$$
Iteration gives (2). The preservation at two consecutive
visits here is the deterministic fact in VC §5.

## 3. Enough independent trials in a forward prefix

Suppose $m_s/\log s\to c\in(0,\infty)$ and $c I_e(\alpha)<1/2$.
We claim that with probability tending to one there is a list
of **exactly** $m_s$ visits with at least the indicated fraction.
It can be found within the first $P=\lfloor\delta s\rfloor$
steps for any sufficiently small fixed $\delta>0$.

Start with independent fair bits, the walk from zero and
correction initially zero. Choose $\eta>0$ with
$cI_e(\alpha)<1/2-\eta$ and take $N=\lfloor s^{1/2-\eta}\rfloor$
successive excursions. All finish by $P$ with probability
tending to one by the return tail and truncated expectation
estimate in VC §5. We may require them to finish strictly
before $P$ by using $P-1$ there.

Partition the $N$ excursions into disjoint groups of
$k+m_s$ excursions, discarding the final incomplete group.
Here $k=\lceil C_0\log s\rceil$ is a sufficiently long burn-in.
In each group start an auxiliary chain at an independent $F$
value, apply the updates of that group, and use the last
$m_s$ marks at the return times. These auxiliary trials are
independent, each of probability
$$
                q_{e,m_s}(\alpha)=s^{-c I_e(\alpha)+o(1)}
$$
by (4). The number of trials times this probability tends to
infinity, so at least one succeeds with probability tending
to one.

The true and auxiliary marks agree on all tested returns with
probability tending to one. Indeed the square-root moments
of the actual corrections at returns are uniformly bounded by
contraction and $\mathbb E\sqrt D<\infty$. At a tested return
the two values differ by at most $(3/4)^k$ times the sum of
the two initial corrections for that group. Use Markov's
inequality on their square roots and the concentration of
the stationary auxiliary value at 1 with radius $(3/4)^{k/2}$.
This bounds the probability of disagreement by an exponentially
small function of $k$. Take $C_0$ large and sum over the
at most $N$ returns. No conditioning on the finishing time
was used. Success within the prescribed prefix is now an event
of the bits in that prefix alone.

The reference bridge, uniform on strings of length $s$ and
total $d$, has bounded density on this prefix relative to
fair bits. This follows by dividing the maximal remaining
binomial mass by the prescribed central mass. Therefore
the high probability event persists on the reference bridge.
Finally take $\delta$ small enough for this prefix to be one
window in WC (2). The comparison in total variation gives
the claim on the integer sample.

## 4. A deterministic partition and observable marks

Hereafter test upper bounds. Put $k=\lceil C_1\log s\rceil$
and write $Z_i^{[k]}$ for the correction generated from zero by
the preceding $k$ bits, when $i\ge k$. Take two constants
$P_0,C_2$ sufficiently large relative to the $\epsilon$ in
WC (2), and $M=\lceil C_2 k\rceil$ with $C_2\ge4$.

Partition the middle positions $M\le i<s-M$ into consecutive
cells $[a',b')$ of lengths $l$ comparable, with fixed
constants, to $\min(a',s-b')$. Choose these lengths small
enough that
$$
        l+k\le\epsilon(s-b'+1),\qquad a'\ge 2k .
 \tag{6}
$$
They can be arranged with a bounded number of cells per
dyadic length range, and in a bounded number of WC lists
after extending each cell by $k$ preceding bits.

Here are details of a construction. From each end separately
split the integer distances from $M$ to $\lfloor s/2\rfloor$
into consecutive octaves $[2^jM,2^{j+1}M)$. Use $i$ for distance
on the left and $s-1-i$ on the right, adjusting the midpoint
by one so the two halves partition the range. Merge the
possibly shortened final octave of each half with the previous
one. Each resulting group has length comparable to its
lower distance $u$, at most $3u+2$. Subdivide each group into
$P_0>20/\epsilon$ consecutive cells with lengths differing by
at most one. Then (6) holds for large $s$ and sufficiently
large $C_2$, and the length and count assertions follow.
On the right, group extended cells by their index in the
subdivision and octave index modulo 6. The distances in the
next octave of that list grow by a factor of 64 and the
extended end is within five times the lower distance of
its own octave. This is sufficient for WC (2). On the left
all cells close to the initial end are covered together
by **one** admissible forward prefix $[0,\lfloor\delta s\rfloor)$
for a small fixed $\delta$ as in §3. The remaining cells
there, including any straddling that boundary, are bounded
in number and each extended cell forms a list by itself.
We can therefore apply WC to any union of exceptional events
each observed on one extended cell, by using a fixed number
of lists.

Use marks from $Z_i^{[k]}$ throughout these cells. For large
enough $C_1$ they agree with the actual threshold tests
simultaneously with probability tending to one. Indeed on the
integer sample VC §4.3 gives
$$
                0\le Z_i-Z_i^{[k]}\le s^{-B}\qquad (i\ge k)
$$
with probability tending to one for any prescribed $B$,
on choosing $C_1$ sufficiently large. In a fair past the
probability of a truncated mark within $s^{-B}$ of 1 is
$O(s^{-B\gamma}+\rho^k s^{B/2})$ with some $\rho<1$, by
VC (3). The same bound applies to disagreement between
the stationary and truncated tests. Choose $B,C_1$ so that
these probabilities are $O(s^{-10})$ at a fixed position.
Conditioning on the total of the full string costs at most
$O(\sqrt s)$. Sum over positions and use the WC lists to
transfer absence of the near-threshold event. This proves
the assertion, as in [Cut fluctuations](cut-fluctuations.md),
CF §6.

There are $o_{\mathbb P}(\log s)$ visits in the two omitted
ends combined. On the first $M$ bits use WC, the complementary
binomial bound and the fair expectation $O(\sqrt M)$ of
the count. For the last $M$ omit the final
$\lceil\sqrt M\rceil$ positions trivially. Subdivide the
remaining distances from the right into octaves and fixed
subdivisions as above, starting at $\lceil\sqrt M\rceil$
and using no extension. These too form a bounded number of
WC lists. Under the reference bridge the expected total number
of zero visits in the last $M$ positions is $O(\sqrt M)$.
Indeed read from the prescribed endpoint, compare the last
$M$ bits to fair bits by the remaining binomial bound, and
sum the maximal atom $O((j+1)^{-1/2})$ for each distance $j$.
Markov on each list and WC give $O_{\mathbb P}(\sqrt M)$
including the omitted positions, as claimed.

## 5. A visit fixed inside one cell

Work in the reference bridge on a cell $[a',b')$ as above.
For any $i$ in that cell, an event $E$ of the bits in
$[a'-k,b')$ alone satisfies
$$
       \Pr_*(S_i=0,E)
           \le C\,\frac{\sqrt s}{\sqrt{a'(s-b')}}
                                             \Pr_{\rm fair}(E)
           \le \frac{C'}{\sqrt l}\Pr_{\rm fair}(E).
 \tag{7}
$$
The star denotes the reference bridge. Indeed, given these bits,
$S_i=0$ fixes the total on $[0,a'-k)$, and the prescribed total
$d$ fixes that on $[b',s)$. Use the two maximal binomial masses,
$a'-k\ge a'/2$, and the central denominator. The last inequality
uses $l\ll\min(a',s-b')$ and $\max(a',s-b')\gg s$.
Parity incompatibility simply gives zero. In using (7) the
level at $i$ is now anchored at zero, and all other level tests
inside the cell are relative to it. This makes them events of
the indicated bits.

Take $p_e<\alpha\le1$ and $n\ge1$. Starting at $i$ with a
visit, ask for $n$ consecutive visits in the cell including
that one, in the forward direction, with fraction of marks $e$
at least $\alpha$. Use truncated marks. In the independent law
of (7) this has probability at most
$$
                q_{e,n}(\alpha)+O(s^{-9}).
 \tag{8}
$$
For the proof extend the bits independently on both sides.
At the deterministic time $i$ a stationary correction from
the entire preceding past has law $F$ and is independent of
the subsequent excursions. Follow the chain for $n$ visits,
dropping the condition that the visits fit within the cell.
The stationary and truncated tests agree on the whole cell
apart from probability $O(s^{-9})$ by §4. The same bound
holds if we ask for $n$ visits in the backward direction,
including the one at $i$. Indeed reading backwards from $i$
gives the reversed stationary list by VC §2. Reversing a
list preserves its fraction.

Consequently if $n_0\ge1$, the probability somewhere in this
cell of any list of length at least $n_0$ at the indicated
fraction is bounded by
$$
       C_\alpha\sqrt l\,\big(e^{-n_0 I_e(\alpha)}+s^{-8}\big).
 \tag{9}
$$
Sum (7), (8) over $i$ and $n_0\le n\le l$, using the geometric
sum from (4).

### 5.1. Lists reaching a boundary

A prefix or suffix of the visits in a cell must use the first
or the last visit there. The bound in (9) improves to
$$
        C_\alpha(k+1)\big(e^{-n_0 I_e(\alpha)}+s^{-8}\big)
 \tag{10}
$$
for the event of any such prefix or suffix with the same
requirements.

To see this, first anchor the **first** visit at $i$. In the
independent law, the forward truncated event (8) involves only
bits from $i-k$ onwards. Conditional on these, the absence
of any preceding visit since $a'$ has probability at most
$$
                     \frac{C(k+1)}{\sqrt{i-a'+1}}.
$$
For $i-a'\ge 2k$ the walk after the first $k$ backward
steps is at distance at most $k$ from zero. If these steps
have already returned the absence event is impossible.
Otherwise use the fair probability of avoiding zero for
$i-a'-k$ further steps, starting at nonzero height $y$,
bounded by $C(|y|+1)/\sqrt{i-a'-k+1}$. This bound follows
by reflection, canceling the endpoint masses of paths
starting at $y$ and at $-y$ on the same side of the origin
and retaining at most $2|y|+1$ atoms. For shorter distances
use the trivial bound. Thus the displayed factor multiplies
(8). This reasoning uses the truncated event before moving
to stationary marks, so the fresh earlier bits are available.

If instead $i$ is the **last** visit in the cell, use (8)
backwards. The absence of any later return before $b'$ is
independent of this event under fair bits, with probability
at most $C/\sqrt{b'-i}$ by the first-return tail. Sum both
bounds with (7) over $i$ and $n$. Since
$\sum_{j=1}^l j^{-1/2}\ll\sqrt l$, the factor $\sqrt l$
in (9) is replaced by $O(k+1)$. This proves (10).

### 5.2. Cells with few positive visits

If $V$ denotes the total number of visits in the cell, then
for each positive integer $m$,
$$
                         \Pr_*(1\le V\le m)\ll m/\sqrt l .
 \tag{11}
$$
Again fix the first visit at $i$ in (7). In fair bits the
absence of earlier visits in the cell has probability at
most $C/\sqrt{i-a'+1}$. Independently the probability of
at most $m-1$ more visits before $b'$ is bounded by
$Cm/\sqrt{b'-i}$. Indeed the sum of the next $m$ return
durations must be at least $b'-i$. Truncate each at this
length and use Markov and the first-return tail as in §3.
Sum their product over $i$ using
$\sum_{j=1}^l (j(l+1-j))^{-1/2}\ll1$. This proves (11).

## 6. Joining the cells

For any fixed tolerance $\epsilon_0>0$, every prefix and suffix
of visits in any cell with at least
$m_0=\lceil C_3\log\log s\rceil$ visits has fraction of marks
$e$ within $\epsilon_0$ of $p_e$, with probability tending
to one. Use (10) at $p_e+\epsilon_0$ and the corresponding
threshold for $1-e$, omitting any impossible threshold.
Choose $C_3$ sufficiently large to sum over $O(\log s)$ cells
and the $O(\log s)$ factor in (10). Moreover with probability
tending to one each cell has either no visits or more than
$m_0$ visits, by (11) and
$$
                 \sum_{\rm cells} l^{-1/2}\ll M^{-1/2}.
$$
This follows from the geometric construction in §4. Both
conclusions transfer to the actual marks and visits by §4
and WC.

A list meeting more than one cell has at most two partial
cells, each a prefix or suffix of visits. A list also meeting
an omitted end has this same property in the middle, even
if it meets only one cell there. Every whole cell contributing
visits has more than $m_0$ of them. Hence, simultaneously for
all lists of length at least $c_0\log s$ for any fixed $c_0>0$
that are not contained in a single middle cell, the fraction
of $e$ differs from $p_e$ by at most
$$
                    \epsilon_0+
                   \frac{2m_0+o_{\mathbb P}(\log s)}{c_0\log s}
$$
with probability tending to one. This uses the bound on the
omitted ends in §4. The statement concerns containment of the
selected **visits**. An interval can of course be extended
through empty positions without changing its list.

Now fix $\alpha>p_e$ and $c_0>1/(2 I_e(\alpha))$.
Choose $\epsilon_0<(\alpha-p_e)/2$ above. The only remaining
lists lie in single cells. For them use (9) in the reference
law with $n_0=\lceil c_0\log s\rceil$. The sum tends to zero,
since $\sum_{\rm cells}\sqrt l\ll\sqrt s$. This event too is
observable in the fixed number of WC lists, so §4 transfers
the upper bound. For the reverse bound take
$0<c_0<1/(2 I_e(\alpha))$ and $m_s=\lceil c_0\log s\rceil$
in §3. This proves (1).

For (3) every threshold strictly above $b_e(c)$, if available,
has $I_e(\alpha)>1/(2c)$ by strict increase. Apply (1) to
exclude such a fraction on lists with at least $m_s$ visits.
Every threshold strictly between $p_e$ and $b_e(c)$ has
$I_e(\alpha)<1/(2c)$ and is attained or exceeded on a list
of exactly $m_s$ visits by §3. Continuity at $p_e$ ensures
$b_e(c)>p_e$. This proves the two assertions, also when
$b_e(c)=1$. Taking the complement of the fraction gives the
minimum assertion.

## 7. Further populations

The statements (1)–(3) remain valid in the following settings.

* A central date of either clock in
  [Exact dates, paths and local times](minimum-local-time.md), ML (3),
  or uniformly chosen starts up to $X$ or on $(X/2,X]$ with
  the path taken to its first global minimum. These include the
  corresponding populations of convergent starts. For an odd
  starting modulus one can take $Q\le X^{\kappa'}$ with a
  sufficiently small absolute $\kappa'>0$. Use the actual $s$
  in the normalization and any convention at bounded lengths.
* The finite test in [Local descent](local-descent.md), LD,
  under the normalized reciprocal weights, in its upper regime
  or in the bounded transition band of
  [Critical descent](critical-descent.md) (20). In the latter
  take $\log Q=o(d)$. In the former take the common exponential
  range of WC and LD. A fixed set of terminal values of positive
  $\xi$ mass may be imposed.
* The separate condition $\Omega(x)=j$ on $\mathcal D_d(b_0)$
  for $0<b_0\le1/4$, $Q=1$ and fixed $j\ge2$, optionally with
  squarefreeness and coprimality to six. The case $j=1$ uses
  the Riemann hypothesis as in FCL §8.

For the first assertion apply the positive exceptional-count
argument in VC §6. Truncate to finitely many minima and bounded
scaled clock parameters as in ML (25), (28). On the retained
pairs the probability of any fixed violation tends to zero
uniformly by the preceding proof, with $d\gg\log X$ and the
constants in the limits independent of the pair. Use the
whole-pair count for the exceptions before cutting by $x\le X$,
then remove the truncation. For the second assertion truncate
the terminal values by LD (9). At each fixed admissible
minimum the test takes a subset of the full central pair with
a bounded weight up to a common factor by ML (14).
The limiting normalizing mass stays bounded away from zero
in both regimes by LD (5) and Critical descent (20).
No independence from the finite test is needed.

Here is the transfer for the arithmetic restriction. Use the
binary prefix of length $p'=\lfloor c_1 d\rfloor$ and the
first $d-r$ reverse letters with $r=\lfloor c_1d/5\rfloor$
as in VC §6 and FCL §§5, 8. With probability tending to one
the reverse letters cover the entire interval starting at
time $\lfloor 3p'/4\rfloor$. Indeed it suffices to have at
least $r+1$ odd inputs before this time so that the
$(r+1)$st odd departure occurs by then. The exception is
a binary prefix event of vanishing full-layer probability
by FCL (4). The upper sieve FCL (21) divided by FCL (20)
therefore makes its probability tend to zero in the
arithmetic sample. The same sieve applies to any exceptional
event observed on that prefix or on the specified reverse
letters, if its full-layer probability tends to zero.

Take $\delta$ in §3 sufficiently small that $P\le p'$.
Thus the lower bound transfers directly. For the upper
bound make the largest cell length plus its $k$ extension
less than $p'/8$ by increasing $P_0$ in §4 if needed.
Every extended cell then fits in the binary prefix or in
the reverse part on the stated coverage event. The heights
in the reverse part are known from $S_s=0$ and its bits.
For cells not fitting in the prefix, count exceptions on the
reverse part only when the coverage is sufficient, an event
determined by its length. Each resulting union of exceptions
is observed in the required data and is contained in the
exceptional event on the full layer. The same applies to
the two omitted-end counts and to the near-threshold
tests of §4. For the actual corrections use the multiplier
control of FCL §8. This proves all the required high probability
bounds after the arithmetic restriction, with the same rates.

## 8. Sources and scope

For the classical independent law see
[P. Erdős and A. Rényi, *On a new law of large numbers*](https://doi.org/10.1007/BF02795493),
*Journal d'Analyse Mathématique* **23** (1970), 103–111.
The rate here is that of a dependent stationary sequence of
visit marks, and the conclusion is convergence in probability
under specified integer clocks. The argument uses the
stationary estimates in [LT](local-time.md), [VC](visit-concentration.md)
and [CF](cut-fluctuations.md), together with the observation
theorem [WC](window-comparison.md). The published mixing input
in the companion arguments is
[T. Tao, *Almost all orbits of the Collatz map attain almost
bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12.
No numerical evaluation of (4) or claim of bibliographic priority
is needed. The theorem gives no upper bound on the longest
elapsed time between exact cuts measured in shortcut steps.
