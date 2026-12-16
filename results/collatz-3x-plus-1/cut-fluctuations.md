# Fluctuations of exact Collatz cuts at the fourth-root scale

## 1. Statement

Use $T(2k)=k$, $T(2k+1)=3k+2$. Put $B_i=T^i x\bmod 2$,
$u_i=\sum_{j<i} B_j$, $S_i=2u_i-i$, $Z_i=T^i x-x3^{u_i}2^{-i}$.
The main example is the full layer
$$
 \mathcal D_d=\{(3/4)(4/3)^d<x<(4/3)^d:
       T^{2d}x=1,\ T^ix\ne1\ (0\le i<2d),\ u_{2d}=d\}.
$$
More generally fix $a\ge1$ prime to three such that $T^i a\ge a$
for every $i\ge0$. Consider the paths
$$
       T^s x=a,\qquad T^ix>a\ (0\le i<s),\qquad u_s=d,
       \qquad \frac{2d-s}{\sqrt s}\longrightarrow z\in\mathbb R
 \tag{1}
$$
as $s\to\infty$. One may cut by any fixed interval of $Z_s$ of
positive limiting mass, and take any single class of $x$ modulo
any odd $Q$ with $\log Q=o(d)$. Choose uniformly from these
starts. For $\mathcal D_d$ take $s=2d$, $a=1$, $Z_s<1/4$.

Use $A_s(i/s)=S_i/\sqrt s$ and the local times
$$
 L_s(j/s,h/\sqrt s)=s^{-1/2}\#\{0\le i<j:S_i=h\}
$$
with continuous linear interpolation in each variable. Write
$p=\Pr(Z^\infty<1)$ with the stationary correction of
[Local time and exact cuts](local-time.md), LT (6), so $0<p<1$.
Define a continuously interpolated centered process by
$$
 H_s(j/s)=s^{-1/4}\sum_{i<j}\mathbf1_{\{S_i=0\}}
                              (\mathbf1_{\{Z_i<1\}}-p).
 \tag{2}
$$
At $S_i=0$ the test is precisely $i=2k$, $u_{2k}=k$,
$T^{2k}x=\lceil x(3/4)^k\rceil$. Thus (2) uses the actual
number of visits to zero for the centering.

**Theorem.** There is an absolute $\sigma>0$, given by (6)
below, such that jointly in the uniform topology
$$
      (A_s,L_s,H_s)\ \Longrightarrow\
       \big(\mathbb B_z,L^{(z)},
              \sigma\widetilde W(L^{(z),0}_\cdot)\big).
 \tag{3}
$$
Here $\mathbb B_z(t)=\mathbb B(t)+tz$ with $\mathbb B$ a
standard Brownian bridge, $L^{(z)}$ its continuous occupation
density, and $\widetilde W$ standard Brownian motion independent
of the bridge. For the field the topology covers all real levels.
In particular, writing $V_s$ for the number of visits to zero
before $s$ and $M_s$ for the number of exact cuts there, we have
$$
                 \frac{M_s-pV_s}{\sqrt{V_s}}
                   \ \Longrightarrow\ N(0,\sigma^2).
 \tag{4}
$$
The limiting normal is independent of the limiting path and
local times. On $\mathcal D_d$ this includes joint convergence
with the longest normalized gap of the exact cuts, by
[Cut gaps](cut-gaps.md). Adding or removing either endpoint
makes no difference in the limits.

The proof has two parts. For independent bits, the visits to zero
give a sequence of rewards driven by the independent excursions.
Large excursions determine the macroscopic walk but can be replaced
in the rewards at negligible cost. Conditioning on the endpoint
gives the corresponding reference bridge. For integer starts,
[Window comparison](window-comparison.md), WC, gives the law on
a prescribed number of sufficiently small intervals. We use this
to identify moments **of a subsequential limit**, without assuming
convergence of discrete moments. The number of intervals needed
in any one comparison is fixed, but may grow with the degree of
the moment. This explains the restriction on $Q$ in this proof.
Further populations are discussed in §8.
[Prefix projection](prefix-projection.md), §5, gives (3)–(4)
for odd $Q\le e^{\kappa d}$ with a single absolute $\kappa>0$
and also extends §§8.1 and 8.3 to their corresponding
exponential ranges. For the behavior of discrete moments at
this scale see [Fourth-root moments](fourth-root-moments.md).
For the simultaneous limit of the largest prediction errors
see [Large corrections](large-corrections.md), Theorem 2.

## 2. A limit theorem in the number of returns

Start with independent fair bits in forward time, $S_0=0$,
and the same discrepancy walk. The affine update is
$Z_{i+1}=3^{B_i}Z_i/2+B_i/2$. The successive returns to zero
occur at $0=\tau_0<\tau_1<\cdots$. Let $E_j$ denote the entire
$j$th excursion, from $\tau_{j-1}$ to $\tau_j$. The excursions
are independent and identically distributed. The update across
one excursion of length $r$ is $x\mapsto D+Ax$ with
$A=(3/4)^{r/2}\le3/4$. The excursion word is invariant in law
under reversal of its bits. Indeed reversal of a first-return
word is another first-return word of the same probability.
Thus the pair $(A,D)$ has the law in
[Concentration of visits](visit-concentration.md), VC §2.
In particular $\mathbb E\sqrt D<\infty$, and the law $F$ of
$Z^\infty$ is stationary for this recursion.

Extend the independent excursions to indices in $\mathbb Z$.
Use the stationary chain $X_j$ at the returns, with $X_j$ the
limit of the affine maps of excursions up to and including $E_j$
started from zero in the remote past. This limit exists almost
surely by the summable geometric bound on the expectations of
square roots of the terms. It has law $F$ by the same contraction
starting with an independent $F$ value in the past. Write
$$
        f(x)=\mathbf1_{\{x<1\}}-p,\qquad R_j=f(X_j).
$$
For $r\ge1$ form $X_j^{[r]}$ using just the last $r$ excursions,
starting at zero. Then
$$
 0\le X_j-X_j^{[r]}\le(3/4)^r X_{j-r},\qquad
 \Pr(f(X_j)\ne f(X_j^{[r]}))\le C\rho_1^r
 \tag{5}
$$
for some $\rho_1<1$. Use the concentration estimate LT (8)
at radius $(3/4)^{r/2}$ and Markov on the square root of the
last upper bound. The same estimate applies at the $j$th return
for the process started from $Z_0=0$, taking $r=j$. Thus the
total number of discrepancies between its rewards and $R_j$,
including the initial position, has bounded expectation.

Set
$$
 \sigma^2=\mathbb E R_0^2+
                   2\sum_{j\ge1}\mathbb E R_0R_j .
 \tag{6}
$$
The series converges absolutely by (5), since $X_j^{[j]}$ is
independent of $X_0$. Each covariance is nonnegative. Indeed
both $f(x)$ and $\mathbb E(f(X_j)\mid X_0=x)$ are nonincreasing
in $x$, as all multipliers are positive. Subtract their values
at an independent copy of $X_0$ and take the expected product
to see this. In particular $\sigma^2\ge p(1-p)>0$.

On any compact time interval, with the processes interpolated,
$$
  G_s(v)=s^{-1/4}\sum_{0\le j<\lfloor v\sqrt s\rfloor}R_j
                         \ \Longrightarrow\ \sigma\widetilde W(v).
 \tag{7}
$$
Here and below a sum with an integer part specifies the values
on its mesh. We give details of the approximation argument.
The centered versions $R_j^{[r]}$ of $f(X_j^{[r]})$ depend
on $r$ consecutive independent excursions. For fixed $r$
their normalized partial sums converge to Brownian motion
with variance given by their finite covariance sum. For example
divide the first $m$ indices into blocks of length
$\lfloor m^{1/3}\rfloor$ separated by gaps of $r$ indices.
The complete retained blocks are independent, identically
distributed, and their variances divided by block length tend
to that sum by finite dependence. The centered gaps have
negligible normalized total in $L^2$ by the same finite
dependence. The maximum contribution of one incomplete block
is $O(m^{1/3}/\sqrt m)$. The independent array central limit
theorem, also applied to linear combinations on disjoint
macroscopic intervals, gives the finite-dimensional limits
since the individual block contributions are uniformly small.
For tightness, the fourth moment of any sum of $l$ consecutive
centered terms is $O_r(l^2)$ by splitting into $r$ classes
of independent terms and using the independent fourth-moment
expansion. Linear interpolation gives the usual fourth-moment
tightness bound in time.

For a centered sequence $D_j$ depending on $r+1$ consecutive
excursions in the same way at each time, Doob's inequality on
$r+1$ independent-within-class sequences gives
$$
 \left\|\max_{l\le m}\left|\sum_{0\le j<l}D_j\right|\right\|_2
              \le 2\sqrt{(r+1)m}\,\|D_0\|_2 .
$$
Apply this to $R_j^{[r+1]}-R_j^{[r]}$, whose $L^2$ norm is
$O(\rho_1^{r/2})$ by (5). Summing the convergent series bounds
the cost of the entire approximation in the normalized maximum
by a quantity tending to zero. The finite covariance sums tend
to (6), either by the same bound on normalized variances or
by (5) and geometric decay. This proves (7).

## 3. The return rewards and the walk become independent

We now show joint convergence of $(A_s,G_s)$ to independent
Brownian motions, the second with variance parameter $\sigma^2$.
The convergence of $A_s$ alone is the ordinary invariance
principle. Its tightness also holds on $[0,2]$ with the same
scaling. Fix a compact interval $[0,K_0]$ for the second process,
a number $K>K_0+2$ and $0<\epsilon<1$. Among the first
$m=\lceil K\sqrt s\rceil$ excursions call those longer than
$\epsilon s$ long. Their expected number is $O(K/\sqrt\epsilon)$,
by the return tail in VC §5. The total duration of the others
has expectation $O(K\sqrt\epsilon\,s)$ by summing that tail.

Generate each excursion by a long-or-short indicator and two
independent words drawn from the respective conditional laws,
all these choices independent across excursions. Let $G_s'$
use only the short draws, replacing every long excursion,
with the same initial stationary $X_0$. Let $A_s'$ be the
walk made of the long excursions concatenated from zero,
with the same space and time scaling, continued at zero after
its last return if necessary and restricted to $[0,1]$.
Then $G_s'$ on $[0,K_0]$ and $A_s'$ are independent.

For fixed $\epsilon,K$,
$$
                 \|G_s-G_s'\|_{[0,K_0]}
                             \xrightarrow{\mathbb P}0 .
 \tag{8}
$$
In fact $\mathbb E\sqrt D$ for the short draws is uniformly
bounded for large $s$, since the probability of a short draw
in the original law tends to one. Thus the modified chain has
a uniformly bounded square-root moment by contraction. Except
on a set of probability tending to zero, both chains through
$m$ are at most $s^4$, by a union bound. After $r_s=\lceil
C\log s\rceil$ unchanged excursions their difference is at
most $2s^4(3/4)^{r_s}$. By LT (8) and stationarity of the
original chain, choose $C$ so large that with probability tending
to one no original mark among the first $m+1$ is this close
to 1. Apart from at most $r_s+1$ terms per long excursion the
rewards now agree. This proves (8).

For the walk the approximation can be made arbitrarily good
in probability by taking $K$ large, then $\epsilon$ small.
Indeed the probability that $m$ excursions finish by time $s$
is $O(1/K)$ from the expected $O(\sqrt s)$ visits to zero.
The probability that the short excursions have total duration
more than $\delta s$, $0<\delta<1$, is $O(K\sqrt\epsilon/\delta)$.
Otherwise, when the original excursions cover $[0,s]$, each
value of the concatenated walk comes from an original time
at distance at most $\delta s$ from its new time. If the
concatenation ends early, its last zero also comes from a
time in $[s,(1+\delta)s]$ at distance at most $\delta s$
from every point of the final constant segment. These claims
follow by adding back the deleted durations. Thus the sup
distance is bounded by the modulus of continuity at $\delta$
of the original rescaled walk on $[0,2]$. This modulus tends
to zero in probability as $\delta\downarrow0$, uniformly in
the limiting sense. Given any error tolerance, choose first
$K$, then $\delta$, then $\epsilon$.

For bounded Lipschitz tests of each process, the covariance
therefore tends to zero by comparison with the independent
pair, using (8) for each fixed choice. This proves the asserted
joint convergence on every compact $[0,K_0]$.

In the fair law $(A_s,L_s)$ converges to Brownian motion and
its occupation density by LT (10) and the argument in LT §6,
using the ordinary invariance principle for the first coordinate.
The limiting local times are measurable functions of the path,
so the joint convergence including $G_s$ follows by tightness
and uniqueness. The number of returns including time zero
before a mesh time $j$ is exactly $\sqrt s\,L_s(j/s,0)$.
By (5) the sum of the actual rewards differs from the stationary
one by $O_{\mathbb P}(1)$ uniformly in the end time. Evaluation
of (7) at this random clock is continuous at the limiting
continuous paths, first on bounded clock intervals and then
by tightness of $L_s(1,0)$. This gives (3) in the fair law with
standard Brownian motion in place of the bridge. The same
conclusion follows with either convention at a visit by the
boundedness of a single reward.

## 4. Conditioning the reference walk on its endpoint

Let $\mathbb P_*$ denote the uniform binary string in WC with
$d$ ones in $s$ places. Thus $S_s=b_s=2d-s$ under this model.
On the first $j=\lfloor st\rfloor$ steps, $0<t<1$, the
density relative to fair bits is
$$
                     \frac{p_{s-j}(b_s-S_j)}{p_s(b_s)}
$$
where $p_m(b)$ is the fair walk mass at time $m$ and position $b$.
Both numerator and denominator use the correct parity. The
ratio is bounded for each fixed $t$ along (1), and uniformly
on compact sets of $S_j/\sqrt s$ tends to
$q_{1-t}(z-S_j/\sqrt s)/q_1(z)$ in the sense of vanishing
difference, where $q_v$ is the centered Gaussian density of
variance $v$. This follows from the binomial formula and Stirling,
the two lattice factors cancelling. The limit is the Gaussian
bridge weighting of the path up to time $t$. The reward noise
$\widetilde W$ remains independent of that path. This proves
the reference version of (3) on every compact subinterval of
$[0,1)$, using the mesh endpoint or a slightly larger $t$.

For the path and local times, tightness on the whole interval
follows by the same bounded comparison on the first two thirds
and its reversed version on the last two thirds. The reversed
walk uses $S_s-S_{s-i}$ with fixed $S_s=b_s$, so reversal just
reflects and translates levels, up to one endpoint per count.
These path limits and the occupation identity in LT §6
identify the field on the closed interval. We give more detail
for the centered counts since simple reversal changes the marks.

### 4.1. Truncating the past

Fix $k=\lceil C_0\log(s+2)\rceil$ with sufficiently large
$C_0$. Write $\widehat H_s$ for (2) omitting $i<k$ and
using $Z_i^{[k]}$ from the preceding $k$ bits, with zero
initial correction for those bits alone. We have
$$
               \|H_s-\widehat H_s\|_\infty=o_{\mathbb P}(1)
 \tag{9}
$$
under the reference model. In fact extend fair bits infinitely
to the left of zero, with stationary marks $Z_i^*$. For
$i\ge k$ both the actual and truncated corrections are between
$Z_i^{[k]}$ and $Z_i^*$. By LT (7), (8), for $\delta=s^{-B}$
the probability of differing at threshold 1 is at most
$C(\delta^\alpha+\rho^k\delta^{-1/2})$, where
$\alpha>0$ and $\rho<1$ are as in VC (3). Take $B\alpha>4$
and then $C_0$ sufficiently large. Sum over $s$ positions
and allow the $O(\sqrt s)$ cost of conditioning. With probability
tending to one all these threshold tests agree. The excluded
$k$ initial terms are negligible. The same coupling works for
an independent extension at the left of any interval containing
the $k$ past bits for each tested position.

### 4.2. A terminal maximal bound

In a backward fair reading from any given right-end height,
test the visits to zero over $l\ge1$ steps with the stationary
extension from §4.1. Equivalently test visits to the given
height for the reversed walk from zero. Uniformly in that
height, if $M$ is the number of these visits and $U_r$ the
sum of the first $r$ stationary rewards in order of reading,
then
$$
                  \mathbb E\max_{r\le M}|U_r|\ll l^{1/4}.
 \tag{10}
$$
Indeed $\mathbb E M^2\ll l$ by LT (11), allowing the choice of
endpoint, and $\mathbb E\max_{r\le m}|U_r|^2\ll m$ by VC (5)
and its reversed version §3.2, integrating the tail.
For $M\le m_0=\lceil\sqrt l\rceil$ the latter estimate suffices.
On $2^{j-1}m_0<M\le2^jm_0$, Cauchy–Schwarz bounds the contribution
by $O(\sqrt{2^jm_0}\,2^{-j})$. Summation proves (10).
The same bound holds for a forward maximum of sums within the
interval by subtraction of two reversed sums.

On the last half of the reference bridge we may generate all
backward stationary marks using the actual last half plus $k$
bits and an independent extension. Levels are read relative
to the fixed endpoint $b_s$. The law of those bits is bounded
by a constant times their fair law, by the complementary binomial
bound. Under the fair law (10) holds for **any** interval of
length $l$ in this half. Condition first on the bits to its
right, which fixes the level for the backward test. The unused
bits and the extension are fresh. Hence the same expectation
bound up to a constant holds in the reference model with these
auxiliary marks. Their threshold tests and the truncated tests
on this half agree simultaneously with probability tending to
one by §4.1. Thus (10) and Markov show
$$
 \lim_{\delta\downarrow0}\limsup_{s\to\infty}
  \mathbb P_*\left(\sup_{1-\delta\le t\le1}
              |\widehat H_s(t)-\widehat H_s(1)|>\varepsilon\right)=0
                        \qquad(\varepsilon>0).
 \tag{11}
$$
Together with (9) and prefix convergence this proves the full
reference assertion (3).

## 5. The window comparison for any fixed number of pieces

Here we give a variation of WC for use in identifying joint
laws. Fix an integer $r\ge1$. For some $\epsilon_r>0$ one may
take **any** at most $r$ windows in WC (2) without the
separation assumption, retaining the other hypotheses with
$\epsilon_r$ in place of $\epsilon$. In this assertion
$\log Q=o(d)$ suffices. Equivalently one can take
$Q\le e^{\kappa_r d}$ for sufficiently small $\kappa_r>0$.
The constants may decrease with $r$.

Here is a proof with the details of the spatial lift.
At the letter level use at most $r$ intervals
$[A_j,B_j']$ of lengths at most $\eta_r A_j$ with no
separation required. Keep their anchor sums as in WC §2.
In WC §3.1 use at most $2r+6$ blocks and $D=10$, and let
$0<c<1/4$ be the resulting allowable fraction of disclosed
letters in a free group. In each lift of WC §3.2 with depth
$q$ and restricted prefix length $m$, take
$$
   \delta_j=\frac1{32}(c/8)^j,\quad
   N_j=\lfloor\delta_j q\rfloor,\quad t_j=\lfloor c N_j/2\rfloor,
                      \qquad 0\le j\le r .
$$
The $r+1$ integer intervals
$$
                    [q-N_j+1,q-t_j]
$$
are disjoint, with intervening gaps bounded below by a
positive constant depending on $r,c$ times $q$, for all
large $q$. They all follow $m$ since $q-m\ge q/20$.
Each observed interval meeting them has length at most
$\eta_r q$. Choose $\eta_r$ small enough that one observed
interval cannot meet two of them. At least one displayed
interval is then free of observed letters. Use $e=q-N_j$
for this choice and disclose the last $t_j$ letters of the
free group. Its length $N_j$ is at least a fixed positive
fraction of $q$, its anchor cuts are covered by the block
bound, and all its individually observed letters have been
disclosed. At the last lift $\log Q\le cN_j$ is available
by decreasing $\kappa_r$.

All transfer estimates WC (8)–(10) now hold with constants
depending on $r$. Their sum is still finite. The fixed starting
depth argument WC (12) only needs that all observations and
anchor sums begin at indices tending to infinity. The conversion
to bit windows in WC §5 applies to the at most $r$ windows
separately, even if their enlarged intervals overlap, choosing
$\epsilon_r$ sufficiently small. This proves the variation.
For any sequence with $\log Q=o(d)$ it applies to every
fixed $r$ eventually. No uniform estimate in $r$ is needed.

## 6. Tightness on the integer paths

We return to (1). The path and occupation fields have the
desired joint limit by LT for $\mathcal D_d$ and ML (15)
in general. We check (9) also for the integer trajectories.
By the multiplier control VC §4.3, after increasing $C_0$,
with probability tending to one
$$
           0\le Z_i-Z_i^{[k]}\le s^{-B}\quad(i\ge k).
$$
On the reference word the probability of even one truncated
mark within $s^{-B}$ of 1 among those positions is $o(1)$.
Use the bound of §4.1 for the distance to the stationary
value, LT (8) at radius $2s^{-B}$, the union bound and the
conditioning cost. Apply WC to each of the finitely many
groups of extended intervals of VC §4.1. On the intervals
without their extensions these truncated marks are observed
exactly, so the exceptional probability remains $o(1)$.
At most $O(\log s)$ positions are missed. Their total possible
contribution to the normalized sum tends to zero. This proves
(9) under (1).

On each $[0,1-\delta]$ with fixed $\delta>0$, tightness of
$\widehat H_s$ follows by using a fixed finite partition into
intervals short enough to be individual windows of WC after
extending by $k$ bits to the left where available. The
increments relative to the beginning of each piece are then
observed processes, including the level at each position.
By the single-window comparison and §4 they are tight.
Joining the finitely many pieces gives tightness on this
compact interval. Rounding endpoints by one step costs at
most $s^{-1/4}$ per rounding.

For the analogue of (11) take $0<\delta<1/4$ and use the
same groups as above. Within each group intersect the original
pieces with the last $\lceil\delta s\rceil$ positions. Consider
the sum over its resulting intervals of the maximum absolute
**unscaled** truncated reward sum on a subinterval. This
quantity is observable on that group. Under the reference law
replace the truncated tests simultaneously by the stationary
ones of §4.2 at exceptional probability $o(1)$. Its expected
value with stationary tests is, by (10), at most a constant
times
$$
                       \sum_j l_j^{1/4}\ll (\delta s+1)^{1/4}
$$
where $l_j$ are the resulting lengths. The last bound uses
the geometric octaves and bounded number of pieces per octave.
Thus Markov, WC and a union bound over the fixed number of
groups prove (11) on the integer paths, allowing also the
$O(\log s)$ missed positions. This proves tightness jointly
with the path and the field.

## 7. Identifying the joint law without discrete moment bounds

Take any subsequential limit in the uniform topology of
$(A_s,L_s,\widehat H_s)$ on (1), denoting it by $(A,L,H)$.
It has continuous coordinates. Fix finitely many times
$t_1,\ldots,t_j<1$. We show that every joint polynomial
moment of the values of $A,H$ at these times equals the
corresponding moment of the reference limit in (3).

Fix a total degree $r\ge1$. Partition $[0,\max_i t_i]$
into a finite number of intervals, including all the indicated
times as boundaries. Take the mesh sufficiently small, depending
on the last time and $\epsilon_r$ of §5. Each increment of
$\widehat H_s$ across a partition cell, using endpoints rounded
down to the time grid, depends only on that cell and the
preceding $k$ bits where available, with heights on the cell.
These enlarged windows satisfy the length and distance
conditions of §5 because the last time is strictly less than
one. A value of $A_s$ at a rounded time is observed in one
singleton window, or is the deterministic zero. Thus the
joint law of **any at most $r$** of these increments and
path values is within vanishing total variation of its
reference law. By §4, their limiting joint law is exactly
that of the corresponding coordinates of (3).

Each of these limiting variables has moments of all orders.
Indeed $L_1^{(z),0}$ has tail
$\exp(-l^2/2-|z|l)$ for $l\ge0$ by ML (29), and the new
noise is conditionally Gaussian with variance bounded by
$\sigma^2 L_1^{(z),0}$. In particular the reference vector
has finite exponential moments of every real linear combination,
also by Hölder with the ordinary Gaussian path values.
For the subsequential limit all necessary products of at
most $r$ coordinates are integrable by equality of these
small joint laws. Now expand each $H(t_i)$ as the finite sum
of its increments on the partition. Every monomial of total
degree at most $r$ becomes a finite sum of products involving
at most $r$ observed coordinates. Equality of their laws
proves equality of those moments.

The argument applies for each fixed $r$ to the *same* limit,
although the partition may change. The reference moments
determine the joint law by the exponential moment bound,
or one may apply the scalar moment criterion to each linear
combination. Continuity extends the result to the closed
time interval. The occupation field $L$ is determined by
$A$ as in LT §6, so the full joint law is unique. This proves
(3) by (9). In particular this reasoning never replaces
total variation convergence by convergence of unbounded
moments of the approximating strings.

Since $L_1^{(z),0}>0$ almost surely, (4) follows by division
in (3). Given the limiting path,
$\widetilde W(L_1^{(z),0})/\sqrt{L_1^{(z),0}}$ has the same
standard normal law, proving the independence. The Hausdorff
convergence argument in [Cut gaps](cut-gaps.md), §§2–3,
is valid on a joint almost surely convergent representation
of (3) for $\mathcal D_d$. It identifies the largest gap as
a function of the same limiting path and hence gives the
claimed joint version.

## 8. Further consequences

### 8.1. Exact dates and typical starts

The limits (3), (4) hold in the following settings of ML,
with $\log Q=o(\log X)$ if an odd starting class is used.

* On a single central date of either clock in ML (3) along
  $z_j\to z$, conditional on one fixed allowed minimum or
  without that restriction, use $\mathbb B_z$ as in (3).
* On uniform starts up to $X$ or on $(X/2,X]$, with the
  actual first minimum used as endpoint, replace the bridge
  by standard Brownian motion and use its local times.
  This holds also on the convergent starts alone and, more
  generally, conditional on a fixed allowed minimum.
  Use zero processes and a zero ratio when $s=0$.

In both cases the driving motion $\widetilde W$ is independent
of the limiting path, and the normal in (4) is independent
of the path and occupation field. In the second case the
limiting minimum and terminal coordinate of ML (26) remain
independent of all three limiting processes.

We detail the passage to these laws. For a bounded continuous
test of the three processes, (3) on a fixed pair also gives
the unnormalized statement ML (15) with this test and with
any interval of the terminal coordinate. Indeed multiply
by the scalar estimate there for each fixed interval with
positive mass. Vanishing-mass intervals cost at most the
test bound times their scalar count. A finite grid of small
limiting masses gives uniformity in the cut, as in WC (5).
The limiting expectation is continuous in the end height
$z$. To verify this without assuming joint continuity of
sample local times in $z$, take any $z_i\to z$. Approximate
each expectation to within $1/i$ by a large pair at $a=1$,
$Q=1$, $d\ge i$ with normalized end height within $1/i$
of $z_i$, using (3) at fixed $z_i$. Applying (3) to the
resulting single sequence proves the assertion.

Now apply ML §§4–5. Truncate to finitely many minima, a
compact set of scaled dates and bounded offsets of the odd
count as in ML (23)–(25). All discarded contributions are
bounded using the scalar estimates because the tests are
bounded. The retained pairs have $d\gg\log X$ so the
subexponential modulus range applies uniformly. Division
by the positive profile at a central date proves that case.
For unrestricted dates, the mixture in ML (28) gives a
standard Brownian motion with its own occupation field,
and the independent $\widetilde W$ can be chosen the same
way at every end height. The bounded-test argument also
retains the terminal coordinate. The octave result follows
by subtraction. Since the limiting local time at zero is
positive almost surely for all these models by ML §6, the
division giving (4) is valid.

### 8.2. A fixed number of prime factors

On $\mathcal D_d(b_0)$ of FCL with $0<b_0\le1/4$ and $Q=1$
one may impose the separate condition $\Omega(x)=j$ at fixed
$j\ge2$, optionally together with squarefreeness and coprimality
to six. The same result for $j=1$ uses the Riemann hypothesis
as in FCL §8. We justify the transfer since a set of exceptional
probability $o(1)$ need not stay exceptional under this restriction.

First keep (9) on these starts. The event that some truncated
mark through the path is within $s^{-B}$ of 1 has probability
$o(1)$ on the unrestricted layer, apart from the first $k$
and the last $M_0=O(\log s)$ positions, as proved in §6.
As in VC §6, test this on the initial binary prefix of length
$p_1$ and on the part of $d-r$ remaining reverse letters,
in both cases with the $k$ preceding bits inside the tested
part. Take these parameters as in FCL §§5, 8.1. The two
failures are subsets of the unrestricted exceptional event
and are respectively binary and reverse-prefix tests.
Omitting at most $k$ terms at the join and keeping the
stated omissions at the ends suffices. The upper sieve
FCL (21) divided by FCL (20) makes these failures, and the
failure of coverage, negligible under the arithmetic condition.
The multiplier control is already in FCL §8. Thus the
additional omitted terms cost $O((\log s)s^{-1/4})$ and
(9) follows also with this restriction.

Put $L=\lfloor d/\log^2(d+2)\rfloor$ as in FCL §8.2.
Define $A_s',\widehat H_s'$ on the same time grid by making
the paths agree with $A_s,\widehat H_s$ in their respective
increments after time $L+k$, starting the modified reward
path at zero there. More precisely, let $A_s'$ be the original
path from time $(L+k)/s$ on, linearly interpolated from zero
to that value beforehand. Let $\widehat H_s'$ be zero up to
that time and subtract $\widehat H_s((L+k)/s)$ from the later
truncated process. On the unrestricted layer the two changes
have sup norm $o_{\mathbb P}(1)$ by tightness just proved.
The changes depend only on the first $L+k$ bits. Hence each
exceptional set at any fixed tolerance is also negligible
under the arithmetic condition, by FCL (21).

If two starts in the layer have the same $u_L,T^L$,
then their modified paths agree identically. Indeed the later
bits and walk heights are equal, and all marks used in the
modified reward path have their $k$ required bits after or
at time $L$. Thus FCL (22) holds for every uniformly bounded
test of $(A_s',\widehat H_s')$. Its proof uses only this
invariance, the small boundary strips and the upper sieve for
failed mergers. The averaging over shifts and the factor
window estimate of FCL §8.2 apply unchanged. Dividing by
FCL (20) gives the same limiting expectations for bounded
Lipschitz tests as on the unrestricted layer. The small changes
and (9) recover $(A_s,H_s)$. Finally LT §7 already gives
tightness and pathwise identification of $L_s$ with this
restriction. This proves (3) and hence (4).

### 8.3. A finite descent test

Use [Local descent](local-descent.md) (1)–(5) in its upper
regime $L-l_d\to+\infty$ with $\log Q=o(d)$. In the weighted
law there at $s=2d$, normalized to probability, the same
limits (3), (4) hold with $z=0$, even when the candidate
terminal value is restricted to any fixed set of positive
$\xi$ mass. Indeed for each fixed true minimum the weight
apart from a constant is the bounded continuous function
$1/v(x)$ of ML (14), independent of the limiting processes
by the interval argument in §8.1. The discarded probability
on this layer tends to zero by Local descent (6). The
weighted tail in its (9) then handles all larger candidates.
If a further sparse check there uses a band of fixed scaled
width $K>0$, condition the limiting bridge on
$\sup|\mathbb B|\le K$ by its §5. This boundary has zero
probability. The independent driving motion and the normal
law in (4) are unchanged.

## 9. Sources and scope

The occupation estimates and notation are from [LT](local-time.md)
and [ML](minimum-local-time.md). The spatial projections used
here are proved in [WC](window-comparison.md) using
[Mixed moduli](mixed-moduli.md) beyond natural depth.
[VC](visit-concentration.md) establishes the visit-chain
maximal bound. For the arithmetic condition see also
[Arithmetic clocks](arithmetic-clocks.md) and
[Factor windows](factor-windows.md). The published
first-passage and mixing input is [T. Tao, *Almost all orbits
of the Collatz map attain almost bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12.
A classical context for the occupation convergence is
[A. N. Borodin, *On the Asymptotic Behavior of Local Times of
Recurrent Random Walks with Finite Variance*](https://doi.org/10.1137/1126082).

The normalizations $s^{1/2}$ for visits and $s^{1/4}$ for the
centered count concern one level. No simultaneous central limit
theorem in the level variable is asserted. The variance formula
uses a stationary series and does not require a numerical value
of $p$ or $\sigma$. These are paper arguments, without a claim
of bibliographic priority or of resolving the orbit problem.
