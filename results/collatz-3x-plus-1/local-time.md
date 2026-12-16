# Local time and exact cuts on a Collatz first-arrival layer

## 1. Result

Use the shortcut map $T(x)=x/2$ for even $x$ and
$T(x)=(3x+1)/2$ for odd $x$. Let $u_i$ count odd inputs before
time $i$. Write $N=2d$, $X=(4/3)^d$, and give equal probability
to all starts in the full layer
$$
 \mathcal D_d(b)=\{x\in\mathbb N:(1-b)X<x<X,\quad
               T^N x=1,\quad T^i x\ne1\ (i<N),\quad u_N=d\}
$$
for fixed $0<b\le1$. The main case $b=1/4$ uses all starts
with $\lceil\log_{4/3}x\rceil=d$ having these first-arrival clocks.
Put
$$
 S_i=2u_i-i,\qquad W_i=3^{u_i}2^{-i},\qquad Z_i=T^i x-W_i x .
$$
The path $A_N$ linearly interpolates $S_i/\sqrt N$ at times
$i/N$. For an integer interval $J\subset[0,N)$, an integer $h$
and a real $v$, set
$$
 C_J(h)=\#\{i\in J:S_i=h\},\qquad
 C_J(h,v)=\#\{i\in J:S_i=h,\ Z_i<v\}.
$$
Define $L_N(t,a)$ on grid points $t=j/N$, $a=h/\sqrt N$ by
$N^{-1/2} C_{[0,j)}(h)$ and interpolate linearly in each variable.
Define $L_N(t,a,v)$ using the marked count $C_{[0,j)}(h,v)$.

There is a continuous distribution function $F$ on the positive
half-line, defined by (6) below and extended by zero on the negative
half-line, such that
$$
 \sup_{J,h,v}\left|C_J(h,v)-F(v)C_J(h)\right|
                           =O_{\mathbb P}(N^{1/4}\log N).
 \tag{1}
$$
The supremum covers all the intervals, levels and thresholds at
once. Moreover, jointly in the uniform topology,
$$
       (A_N,L_N)\ \Longrightarrow\ (\mathbb B,L),
 \tag{2}
$$
where $\mathbb B$ is a standard Brownian bridge and $L_t^a$ is its
continuous local time with occupation normalization
$$
          \int_{\mathbb R} f(a)L_t^a\,da
             =\int_0^t f(\mathbb B(s))\,ds .
 \tag{3}
$$
For the field in (2) the uniform norm covers $[0,1]\times\mathbb R$.
In particular $L_N(t,a,v)$ differs from $F(v)L_N(t,a)$ by
$O_{\mathbb P}(N^{-1/4}\log N)$ uniformly in all three arguments.

Consider the cuts for the [independent endpoint test](balanced-clock.md).
At an integer $0\le j\le d$ the cut is exact when
$$
        u_{2j}=j,\qquad T^{2j}x=\lceil x(3/4)^j\rceil .
$$
Equivalently $S_{2j}=0$ and $Z_{2j}<1$. This equivalence includes
the case that the number inside the ceiling is integral. Set $p=F(1)$.
Then $0<p<1$ and the random finite measures satisfy
$$
 \frac1{\sqrt{2d}}\sum_{j\ {\rm exact}}\delta_{j/d}
                \ \Longrightarrow\ p\,dL_t^0 .
 \tag{4}
$$
The convergence holds jointly with (2), with the weak topology
on measures. In particular, if $M_d$ is the number of exact cuts,
$$
 \frac{M_d}{\sqrt{2d}}\Longrightarrow p\,\mathcal R,
       \qquad \Pr(\mathcal R>z)=e^{-z^2/2}\quad(z\ge0).
 \tag{5}
$$
Every zero of $S_i$ occurs at even time. Thus there is no
additional parity factor in (4). At the $\sqrt d$ normalization
the multiplier in (5) is $\sqrt2\,p$.

The proof uses the full-layer transfer and path convergence of
[A Brownian bridge at an exact first-arrival clock](full-clock-law.md),
abbreviated FCL. Path convergence alone would not imply (2) or give
the factor $p$. Sections 2–4 give the additional estimates for fair
bits and §5 transfers them to the entire conditioned path. In
particular, no independence of different Collatz steps on the
conditioned layer is assumed.

## 2. The real correction in the stationary law

Let $B_1,B_2,\ldots$ be independent fair bits, read backwards
from an observation time, and put $A_j=3^{B_j}/2$. Define
$$
 Z^{[k]}=\sum_{j=1}^k \frac{B_j}{2}\prod_{l<j}A_l,\qquad
 Z^\infty=\sum_{j\ge1} \frac{B_j}{2}\prod_{l<j}A_l,\qquad
 F(v)=\Pr(Z^\infty<v).
 \tag{6}
$$
The affine update in forward time is $Z\mapsto AZ+B/2$.
Thus $Z^{[k]}$ gives the correction built from the last $k$ bits
starting from zero. With $\rho=\mathbb E\sqrt{A_1}<1$,
subadditivity of the square root gives
$$
 \mathbb E\sqrt{Z^\infty}<\infty,\qquad
 \mathbb E\sqrt{Z^\infty-Z^{[k]}}\ll\rho^k .
 \tag{7}
$$
In particular the series is finite almost surely. Its law is
stationary for the update by independence of the first bit and
the remaining bits. A sufficiently long initial string of zeros
gives a positive probability of a value below 1, by finiteness
of the independent remaining series. Two initial ones already
give a value at least $5/4$, so $0<p\le3/4$.

### 2.1. A power bound for concentration

For all intervals of length $\delta>0$ we have
$$
 \sup_v\Pr(v\le Z^\infty\le v+\delta)\ll\delta^\eta,
                  \qquad \eta=\frac{\log(4/3)}{\log16}>0 .
 \tag{8}
$$
Here is an elementary argument for this particular random series.
Group the bits into consecutive pairs. Put
$b_j=B_{2j-1}+B_{2j}$ and
$P_j=\prod_{l\le2j} A_l$, $P_0=1$. The multiplier
$P_j/P_{j-1}=3^{b_j}/4$ is always at least $1/4$.
When $b_j=1$, the additive term of that pair in (6) is either
$P_{j-1}/4$ or $P_{j-1}/2$ with equal probabilities. Conditional
on the entire sequence of pair sums, all these choices are
independent. One may generate the sums first and then use an
independent sequence of fair bits for the splits.

For $l=1,\ldots,m$ let
$\tau_l=\min\{j:P_j\le16^{-l}\}$. These times are finite almost
surely by the negative mean of $\log A_1$. The overshoot obeys
$$
            16^{-l}/4<P_{\tau_l}\le16^{-l}.
$$
In particular the times increase strictly and successive observed
products have ratio less than $1/4$. Mark the pair $\tau_l+1$
if its sum is 1. The $m$ mark indicators are independent of
one another and have probability $1/2$. Indeed each is a test of
one fresh pair sum after a stopping time, and all previous tests
are determined by the sums through that stopping time.

Fix the sums and the splits of every pair except the marked ones.
If there are $K$ marks the remaining random variation is a subset
sum of the coefficients $P_{\tau_l}/4$ over the marks. Two distinct
assignments are separated by at least two thirds of the coefficient
at their first difference, since later coefficients sum to at most
one third of it. This separation exceeds $16^{-m}/24$.
Thus for $\delta<16^{-m}/24$ at most one assignment can contribute
and the conditional probability is at most $2^{-K}$. Averaging
gives $(3/4)^m$. Taking $m=\lfloor\log_{16}(1/(48\delta))\rfloor$
for small $\delta$ proves (8). In particular $F$ is continuous.

Write $F_k(v)=\Pr(Z^{[k]}<v)$. By (7), (8) and Markov,
uniformly in $v$ and for every $\delta>0$,
$$
       0\le F_k(v)-F(v)
             \ll\delta^\eta+\rho^k\delta^{-1/2}.
 \tag{9}
$$
This follows by allowing a displacement of $\delta$ in the
threshold when the omitted tail is at most $\delta$.

## 3. Uniform local times of a fair walk

In this section $S_j$ is a simple symmetric walk of length $n$
starting at zero. Counts refer to positions **before** taking the
corresponding steps. Fix $0<\alpha<1/2$. For every $p_0>0$
there are constants such that, for $H\ge1$, except with probability
$O_{\alpha,p_0}(H^{-p_0})$, for all intervals $J\subset[0,n)$
and integer levels $h,h'$,
$$
 \begin{aligned}
 C_J(h)&\le C_\alpha H\sqrt n,\\
 |C_J(h)-C_J(h')|&\le C_\alpha H\sqrt n
                       (|h-h'|/\sqrt n)^\alpha .
 \end{aligned}
 \tag{10}
$$
We supply the estimates including the uniformity over time
intervals.

For an interval of $a\ge1$ integer levels, let $U$ be the
number of visits to that set in $[0,n)$. For every positive
integer $r$,
$$
                   \mathbb E U^r\le C_r(a\sqrt n)^r .
 \tag{11}
$$
In the expansion order the $r$ times, allowing repetitions.
For each successive gap $l$ the conditional probability of a
visit is at most $Ca/\sqrt{l+1}$ by independence of increments
and the binomial maximum, also at gap zero. Sum over all gaps
from 0 to $n$, with at most $r!$ permutations.

Write $\epsilon_{j+1}=S_{j+1}-S_j$ and $\operatorname{sgn}(0)=0$.
The exact identity
$$
 C_{[0,j)}(h)=|S_j-h|-|S_0-h|-
       \sum_{i<j}\operatorname{sgn}(S_i-h)\epsilon_{i+1}
 \tag{12}
$$
follows by differencing absolute values at successive integers.
At levels a distance $a=|h-h'|\ge1$ apart the difference of the
first two terms costs at most $2a$. The difference of the sums is
a martingale $\sum_{i<j}c_i\epsilon_{i+1}$ with predictable
$|c_i|\le2$, supported on visits to the $a+1$ levels between
$h,h'$ inclusive. For any integer $r\ge1$ its running absolute
maximum $M^*$ satisfies
$$
               \mathbb E (M^*)^{2r}
                  \le C_r\mathbb E\left(\sum_{i<n}c_i^2\right)^r .
$$
For example expand the conditional increment of the $2r$th power.
Only even powers of the fresh sign survive. After summing, each
term is bounded by a constant times
$\mathbb E[(M^*)^{2r-2l}(\sum c_i^2)^l]$ for some $1\le l\le r$.
Doob's maximal inequality bounds the left side by a constant times
the terminal moment. Hölder's inequality in the displayed terms
then gives the claim by dividing by the highest moment, with the
zero case immediate.

Consequently for $a\le\sqrt n$,
$$
 \mathbb E\max_{j\le n}
       |C_{[0,j)}(h)-C_{[0,j)}(h')|^{2r}
                    \ll_r a^r n^{r/2}
 \tag{13}
$$
by (11). For larger $a$ use (11) at the two individual levels.
After division by $(\sqrt n)^{2r}$ and linear interpolation in
$h/\sqrt n$, (13) gives a bound $C_r |v-v'|^r$ for the
$2r$th moment of the difference at real levels $v,v'$ with
the time supremum. Within a single lattice spacing this follows
by the $2r$th power of the interpolation fraction. For a pair
straddling a lattice point split the interval there, using the
lattice estimate on its full interior.

On each unit interval of levels use dyadic grids. By Markov and
the union bound the probability of any adjacent increment at
scale $2^{-j}$ exceeding $H2^{-\alpha j}$ in the normalized
field is $O_r(H^{-2r}2^{-j(r-1-2r\alpha)})$. The value at the
left endpoint has $2r$th moment bounded by (11). Take $r$ large.
Summing over scales and joining the adjacent increments gives a
bound $C_\alpha H$ on the supremum and spatial Hölder constant
over that unit interval, except for probability $O_r(H^{-2r})$.
Indeed each real position is the limit of its lower dyadic
approximations and the accumulated fine increments form a
geometric series starting at the separation scale.
The range of the normalized walk is in $[-H,H]$ outside
probability $O(e^{-H^2/2})$, by the maximal exponential sign
bound. Apply the unit-interval estimate from $-\lceil H\rceil-1$
to $\lceil H\rceil+1$ and use zero outside. This proves the
prefix estimates with any required power of $H$ after increasing
$r$. A difference of two prefixes proves (10).

## 4. Marks at a fixed level, reading the walk backwards

Take a fair walk with $n$ input bits $B_0,\ldots,B_{n-1}$,
$S_i=\sum_{l<i}(2B_l-1)$. For $i\ge k$ use the correction
$Z_i^{[k]}$ formed from the $k$ bits $B_{i-k},\ldots,B_{i-1}$
starting from zero. Its unconditional distribution is $F_k$.
Let $N$ be an external integer with $n\le C_0 N$ and
$1\le k\le C_0\log(N+2)$ for any fixed $C_0$. For any fixed
$A>0$ there is a constant such that, outside probability $O_A(N^{-A})$,
simultaneously for all integer intervals $J\subset[k,n)$,
levels $h$ and real $v$,
$$
 \left|\sum_{i\in J}\mathbf1_{\{S_i=h\}}
                \left(\mathbf1_{\{Z_i^{[k]}<v\}}-F_k(v)\right)\right|
        \le C_{A,C_0}\sqrt{k\, C_J(h)\log(N+2)} .
 \tag{14}
$$

To prove (14) write $R_i=S_n-S_i$. When the input bits are read
from the right, $R_i$ is known before the $k$ bits determining
$Z_i^{[k]}$ have been seen. Work first at a fixed reverse level
$R_i=g$, within one residue class of $i\bmod k$, in decreasing
order of $i$. The selected $k$-bit windows are disjoint. At each
step the indicator of the level is known before drawing the
window. The centered mark has conditional mean zero, lies in
$[-1,1]$, and the level test is predictable. If $U$ is the sum
of these marked differences on the residue class and $M$ the
number of selected visits, then for real $\lambda$
$$
              \mathbb E\exp(\lambda U-\lambda^2M/2)\le1
$$
by the exponential bound for a centered variable in $[-1,1]$
applied successively. Bits not needed for the marks may be
revealed as they are passed. For each positive integer $j$,
$$
        \Pr(|U|>v_0,\ M=j)\le2\exp(-v_0^2/(2j))
$$
by choosing $\lambda=\pm v_0/j$. At $j=0$ the sum vanishes.
This estimate does not condition the walk on a specified visit
count.

Use $v_0=C\sqrt{j\log(N+2)}$ and sum over $j$, intervals, reverse
levels in $[-n,n]$, residue classes, and all possible threshold
tests. There are at most $2^k+1$ different tests since the mark
is a function of $k$ bits, so the total number is polynomial in
$N$ for fixed $C_0$. The union bound gives any inverse power with
suitable $C$. Sum over the residue classes by Cauchy–Schwarz.
We may now take $g=S_n-h$ for every $h$, because the bounds hold
at once for all reverse levels. This proves (14). This last
choice would not have been predictable before the union bound.

## 5. Transfer at the prescribed clocks

We explain the passage through logarithmic density because
an exceptional set of density zero among unrestricted starts can
contain the entire layer. For $J=[l,r)$ let $J_k=[l+k,r)$,
interpreted as empty when $l+k\ge r$. The marks tested at
$i\in J_k$ use only bits in $J$. Set
$$
 D_J(h,v)=\sum_{i\in J_k}\mathbf1_{\{S_i=h\}}
             \left(\mathbf1_{\{Z_i^{[k]}<v\}}-F_k(v)\right).
$$
Take $k=\lceil C_0\log(N+2)\rceil$ for any fixed $C_0>0$.
For each $0<\alpha<1/2$, the following quantities are bounded
in probability on $\mathcal D_d(b)$:
$$
 \sup_{J,h}\frac{C_J(h)}{\sqrt N},\qquad
 \sup_{J,h\ne h'}\frac{|C_J(h)-C_J(h')|}
                     {N^{(1-\alpha)/2}|h-h'|^\alpha},\qquad
 \sup_{J,h,v}\frac{|D_J(h,v)|}{N^{1/4}\log(N+2)} .
 \tag{15}
$$

### 5.1. An event on the last $N$ steps

First take odd starts reaching 1, with arbitrary first-arrival
time. Test (15) with right side $C H$ for $H\ge1$ on all
intervals in their last $N$ steps, or the whole path if shorter.
The event of a violation persists under extension on the source
side at this fixed external $N$. All levels are tested, so a
translation of the level coordinates by an integer is harmless.
The first $k$ positions of the tested interval are omitted for
the marks, so no dependence on external initial conditions
remains. Write $E_N(H)$ for a violation. For suitable $C$,
$$
 \limsup_{N\to\infty}\overline\lambda(E_N(H))\ll H^{-2},
 \tag{16}
$$
with the upper logarithmic density of FCL §2.
The exponent 2 can be replaced by any fixed positive power
by adjusting constants.

Use the passage segments of FCL §2.1. We recall exactly the
properties needed for the transfer. At geometric scales
$m_j=(1.001)^j m_0$, $X_j=2^{m_j}$, let $b_j$ be the first
shortcut time at an odd value at most $X_j$. Starting from
a logarithmically weighted odd integer in
$[X_{J+1},X_{J+2}]$, compare each full segment $[b_j,b_{j-1})$
to the one obtained from the local source on
$[X_{j+1},X_{j+2}]$, using FCL (6). Its tests are functions of
the landing at $b_j$ alone. They use the segment's own relative
levels. The initial segment $[0,b_J)$ is tested in its own model.
Up to total exceptional probability $O(m_0^{-c})$ these segments
have lengths comparable to $m_j$, and the local segments are
covered by the first $n_j=\lceil m_j/8\rceil$ bits of their local
sources. The latter bits may be treated as independent fair bits
with the first bit fixed odd, at the same total error. This fixed
bit costs at most a factor two for any exceptional probability.
All tests on a stopped subinterval can be bounded by testing all
subintervals of the original $n_j$ bits. The remaining terminal
piece after $b_0$ has length at most a constant $C(m_0)$ on paths
reaching 1. Only scales $m_j\le C_1 N$ can intersect the last
$N$ steps, by the lower bound on the values at the far ends
of those segments. These comparisons all follow before any limit
in the external horizon $N$.

Choose a constant $C_2$ so that $n_j\le C_2 N$ at the relevant
scales, and put $H_j=H(C_2N/n_j)^{1/8}$.
Apply (10) with $H_j$ and $p_0=2$, and (14) with $A=3$, in
each such model. The constants in (14) can accommodate the
rounding in $k$ and the value of $C_2$. The total cost beyond
the comparison errors is
$$
           \ll\sum_{m_j\le C_1N}(H_j^{-2}+N^{-3})
                     \ll H^{-2}+o(1).
$$
A possible extra initial segment repeats just one scale.

To join any tested interval, split it at the segment boundaries.
For the two unmarked bounds, the sum over intersected segments
of $H_j\sqrt{n_j}$ is $O(H\sqrt N)$, and that of
$H_j n_j^{(1-\alpha)/2}$ is $O(H N^{(1-\alpha)/2})$.
Both follow by geometric summation, even for partial segments.
For the marks, discard at most $k$ terms per piece at the joins.
These contribute $O(k\log(N+2))$, negligible compared with the
last denominator of (15). The remaining error by (10), (14)
is bounded by
$$
 C\sqrt{k\log(N+2)}
       \sum_{m_j\le C_1N}\sqrt{H_j}\,n_j^{1/4}
       \ll \sqrt H\,N^{1/4}\log(N+2).
$$
Each application of (14) can use any interval whose preceding
$k$ bits lie in the same model. In particular this includes the
interval left after skipping $k$ positions in each piece.
The last piece of length $C(m_0)$ contributes at most that
fixed constant to every bound. All estimates are uniform over
the chosen interval, levels and threshold. Pass from the
logarithmic windows to the upper logarithmic density as in FCL
§2.2, then let $N\to\infty$ and finally $m_0\to\infty$.
This proves (16).

### 5.2. Covering both ends of the clock layer

Take $p_1=\lfloor c_1 d\rfloor$,
$r=\lfloor c_1d/5\rfloor$ and $m=d-r$ with $c_1>0$ small as
in FCL §5. By FCL (1), (12) the probability of any event on the
first $p_1$ bits of the layer is bounded by a constant times
the probability for fair bits. Apply (10), (14) there, and
use the sign tail to see that more than $r$ inputs are odd
by time $p_1$, except at exponentially small cost. The part
from the $(r+1)$st odd departure to the end overlaps the first
$p_1$ steps. It consists of the first $m$ letters in reverse
order and has at most $N$ shortcuts.

Test this part for a witness to $E_N(H)$. The witness is a
condition on those $m$ letters. More precisely, at any fixed
initial even length $j\le d/10$, apply FCL (9) to the odd start
at remaining clocks $2d-j,d$. The first $m$ reverse letters
already contain the witness, so FCL (8) bounds the weight at
the intermediate depth by $O(\overline\lambda(E_N(H)))$.
One can drop the last inverse letter there to make the endpoint
a unit modulo three without removing the witness. The estimates
sum with weights $2^{-j}$ and larger $j$ are negligible by
divisibility. FCL (1) and (16) now give a limiting upper bound
$O_b(H^{-2})$ for this part. A final split at time $p_1$ costs
at most $k$ extra marks. This proves (15).

### 5.3. Recovering the actual affine mark

By FCL (4), outside a set of probability tending to zero,
for every interval $[s,i)$ the multiplier satisfies
$$
          W_i/W_s\le N^{C_3}e^{-c(i-s)}
 \tag{17}
$$
for suitable absolute constants. Indeed its log is
$-(\log2-(\log3)/2)(i-s)+\tfrac12(\log3)(S_i-S_s)$.
The discrepancy bound and the inequality
$C\sqrt{l\log N}\le c' l+C'\log N$ give (17).
The additive expansion for the correction bounds
$\max_i Z_i\le C N^{C_3}$. Thus, for any fixed large $B$,
taking $C_0$ sufficiently large in $k$ gives
$$
       0\le Z_i-Z_i^{[k]}=(W_i/W_{i-k})Z_{i-k}\le N^{-B}
                       \qquad(k\le i\le N).
$$
Take $B$ so large that $B\eta>2$, and increase $C_0$ to make
$\rho^kN^{B/2}\le N^{-2}$. By (8) and (9),
$F_k(v)$ and $F_k(v-N^{-B})$ both differ from $F(v)$ by
$O(N^{-2})$ uniformly in $v$. On each $J_k$ the tests at these
two thresholds bracket the actual test $Z_i<v$. The omitted
positions contribute at most $k$ and the total error from
replacing the two distribution functions is $O(N^{-1})$
even using the trivial visit bound $N$. The third bound in (15)
now proves (1).

## 6. Identification of local time and the cut measure

By the first two bounds in (15), the sup norm and the spatial
$\alpha$-Hölder constant of $L_N$ are bounded in probability,
uniformly in time. This extends from grid points to the interpolant
by linearity in time and the interpolation argument after (13).
The spatial support lies in
$[-\|A_N\|_\infty-1,\|A_N\|_\infty+1]$, which is bounded in
probability by FCL (2).

For $0\le s<t\le1$ put $U(a)=L_N(t,a)-L_N(s,a)$. Then $U\ge0$
and, exactly,
$$
                       \int_{\mathbb R}U(a)\,da=t-s .
$$
Each visit contributes a triangle of height $1/\sqrt N$ and base
$2/\sqrt N$, hence area $1/N$, and a fractional time step takes
the corresponding fraction of this area. If the spatial Hölder
constant of $L_N$ is at most $K\ge1$ and $M=\max U>0$, then $U$
is at least $M/2$ within distance $(M/(4K))^{1/\alpha}$ of a
maximizer. Consequently
$$
       M\le (4K)^{1/(1+\alpha)}(t-s)^{\alpha/(1+\alpha)} .
$$
These bounds give tightness by Arzelà–Ascoli, jointly with $A_N$,
in $C[0,1]\times C_0([0,1]\times\mathbb R)$.

For every compactly supported continuous $f$, the difference
$$
       \int f(a)L_N(t,a)\,da - \int_0^t f(A_N(s))\,ds
$$
is bounded uniformly in $t$ by twice the modulus of continuity
of $f$ at $1/\sqrt N$. Indeed on each time step both integrals
can use the value of $f$ at the left grid position with this
error per unit time. Thus any subsequential limit satisfies (3)
almost surely, first for rational times and a countable dense
system of tests on compact intervals, then for every time and
test by continuity. Its first coordinate is the bridge by FCL (2).
For a given continuous path the continuous occupation density
is unique if it exists. Its values on a countable dense set are
measurable functions of the path, by convolving the occupation
measure with continuous approximate identities and taking the limit.
This proves uniqueness of the joint law and (2), and also gives
existence of the continuous version in (3). The density is
nonnegative and nondecreasing in time at each fixed level.

The estimate following (3) is immediate by interpolating (1).
At level zero the marked field for $v=1$ and the cumulative mass
of the discrete measure in (4) differ uniformly by at most
$2/\sqrt N$, allowing for the convention at the moving endpoint
and the possible cut at the final time. All visits to zero have
even time because $S_i\equiv i\bmod2$. Uniform convergence of
nondecreasing cumulative functions to a continuous limit implies
weak convergence of their finite measures. This gives (4) jointly
with (2).

### 6.1. Total mass

For completeness let $\phi_\delta$ be nonnegative continuous
functions with integral one supported on $[-\delta,\delta]$.
By (3),
$$
        Y_\delta=\int_0^1\phi_\delta(\mathbb B(t))\,dt
                  \longrightarrow L_1^0\quad\text{almost surely}.
$$
For an integer $r\ge1$ integrate the $r$th power over ordered
times $0<t_1<\cdots<t_r<1$ and multiply by $r!$.
Write $t_0=0$, $t_{r+1}=1$, $x_0=x_{r+1}=0$ and
$q_t(x)=(2\pi t)^{-1/2}e^{-x^2/(2t)}$. The joint density of
the bridge values is
$$
       \frac{\prod_{i=1}^{r+1}q_{t_i-t_{i-1}}(x_i-x_{i-1})}
            {q_1(0)} .
$$
This follows by conditioning independent Gaussian increments
on total zero. Integrating against $\prod_{i=1}^r\phi_\delta(x_i)$
gives a quantity converging to the value of that density at zero
and bounded by the same value. The bound is integrable over the
time simplex. Applying it also at $r+1$ gives uniform integrability
of $Y_\delta^r$. The Dirichlet integral and the gamma duplication
formula yield
$$
 \mathbb E (L_1^0)^r
 =r!(2\pi)^{-r/2}\frac{\Gamma(1/2)^{r+1}}{\Gamma((r+1)/2)}
 =2^{r/2}\Gamma(1+r/2).
$$
These are the moments of the density $z e^{-z^2/2}$ on $z>0$.
They determine the law since the exponential moment series has
infinite radius of convergence. This proves (5).

In particular $L_1^0>0$ almost surely. The fraction of zero visits
that give exact cuts tends to $p$ in probability, by (1), (2) and
the endpoint convention. More generally (1) gives this fraction
uniformly on all intervals having at least $\epsilon\sqrt N$ zero
visits, for any fixed $\epsilon>0$. The same statement holds for
the mark $Z_i<v$ at every integer level, with $p$ replaced by
$F(v)$ simultaneously for all $v$. The moment calculation above
concerns the limiting variable only. For moments of the discrete
counts on this scale see [Occupation moments](occupation-moments.md)
(1)–(2), which proves uniform integrability for each fixed power.

For a sharper version, [Concentration of visits](visit-concentration.md)
proves the simultaneous error bound
$O(\sqrt{C_J(h)\log N}+\log N)$ with probability tending to one.
The necessary and sufficient growth of the minimum visit count
for the relative statement at zero is faster than $\log N$.
[Cut fluctuations](cut-fluctuations.md) gives the joint process
limit at scale $N^{1/4}$ at that level.
[Fourth-root moments](fourth-root-moments.md) gives moment
results on this finer scale, distinguishing the two signs
of the centered count. [Large corrections](large-corrections.md)
gives a cluster law for the largest values of $Z_i$ at
visits to zero. The proof of (1)–(5) uses none of these
refinements.

## 7. Further restrictions and scope

The assertions (1)–(5) continue to hold in the following two
settings, considered separately.

* Restrict to any one class modulo any odd $Q\le e^{\kappa d}$
  for an absolute $\kappa>0$ as in FCL §7.1. The estimates are
  uniform over the class and modulus. In particular one can also
  restrict to all starts prime to three.
* For $0<b\le1/4$ restrict to $\Omega(x)=l$ at fixed $l\ge2$,
  where $\Omega$ counts prime factors with multiplicity. One can
  also impose squarefreeness and coprimality to six. The same
  conclusion for $l=1$ uses the Riemann hypothesis, as in FCL §8.

For the first assertion FCL §7.1 gives the layer size, the
limiting bridge and (17) in the specified class. For (15) only
two exceptional sets are used in §5.2. The first is a union of
binary classes at depth $p_1$, including the test that there are
enough odd departures. The second is a witness on the first $m$
reverse letters, with any dependence on the initial number of
halvings allowed. For each set its count in the specified class
times $Q$ differs from its unrestricted count by $O(Xd^{-10})$
by the two estimates in FCL §8.1, taking $c_1$ small enough.
After normalization this is $o(1)$. Hence (15) holds in every
such class and §§5.3–6 apply. The union of the two nonzero classes
modulo three has the same limit.

For the second assertion the same two exceptional sets are
subject to the upper sieve FCL (21). If the unrestricted
exceptional count is at most $\epsilon X/\sqrt d$, the count
with the arithmetic condition is at most
$C_l D_l(X)(\epsilon X/\sqrt d+Xd^{-6})$, with $D_l$ as in
FCL §8. Divide by FCL (20) and apply the same argument for (15).
The bridge and (17) with this mark already follow from FCL §8.
No assumption on independence of the arithmetic and local
conditions at finite $d$ is used.

In the first setting the limiting real correction $1-x/X$ is
independent of the joint bridge and local-time limit, by FCL §7.1
and the measurability established in §6. In the second setting
this also holds on any fixed layer with $b\le1/4$, by applying
FCL (20) and the path limit at all smaller fixed thresholds.
The distribution function of that correction on $[0,b]$ is
$h(v)/h(b)$, with $h$ from FCL (1). The law $F$ in (6) describes
interior observations in the visit counts. The terminal
correction has its own law.

### Sources and limitations

The classical random-walk context includes
[A. N. Borodin, *On the Asymptotic Behavior of Local Times of
Recurrent Random Walks with Finite Variance*](https://doi.org/10.1137/1126082).
Sections 3 and 6 give the estimates and identification used
here explicitly. The passage comparison in FCL uses the published
[T. Tao, *Almost all orbits of the Collatz map attain almost
bounded values*, Forum of Mathematics, Pi 10 (2022), e12](https://doi.org/10.1017/fmp.2022.8),
Proposition 1.11 in [arXiv v7](https://arxiv.org/abs/1909.03562v7).
For the spatial projection and the role of Propositions 1.14
and 7.3 see [Exact Collatz clocks](local-clocks.md) and
[Mixed moduli](mixed-moduli.md).

Related manuscripts include [D. Leen, *Brownian motion in Collatz
orbits*](https://doi.org/10.5281/zenodo.23269488) and rStation
papers [89](https://rstation.ai/problems/collatz/papers/89)
on excursions, [324](https://rstation.ai/problems/collatz/papers/324)
on geometric prefixes and [9](https://rstation.ai/problems/collatz/papers/9)
on real offsets. These are cited for context. The conclusions
here concern the joint occupation field and the affine test
on a layer conditioned on an exact first arrival and odd count.
This is a mathematical argument on paper. No claim of priority,
or of convergence of arbitrary positive Collatz orbits, is made.

## 8. The number of cuts and the longest piece together

Use $b=1/4$ and let $V_d$ be the largest gap of consecutive
exact cuts divided by $d$. Both endpoints are exact. By
[the cut-gap theorem](cut-gaps.md), §§1–3, and (2)–(5),
$$
        (M_d/\sqrt{2d},V_d)\ \Longrightarrow\ (p\ell,V),
       \qquad \ell=L_1^0 ,
 \tag{18}
$$
where $V$ is the length of the longest excursion of the **same**
Brownian bridge away from zero. Indeed one may couple the joint
convergence in (2), (4) with almost sure uniform path convergence.
The deterministic and regularity argument of the cut-gap theorem
then gives Hausdorff convergence of the cut sets and convergence
of their largest gaps in this coupling. This step identifies the
dependence in the limit. Separate marginal limit theorems would
not do so.

For $0<z<1$ and $l>0$ set $J_0(z,l)=1$ and, for $k\ge1$, set
$$
 J_k(z,l)=\frac{l^k}{k!(2\pi)^{k/2}}
   \int_{\substack{a_i>z\\A=\sum_{i=1}^k a_i<1}}
       (1-A)^{-3/2}
       \exp\left(-\frac{l^2 A}{2(1-A)}\right)
       \prod_{i=1}^k a_i^{-3/2}\,da_i .
$$
A version of the conditional distribution of $V$ is
$$
      \Pr(V\le z\mid\ell=l)
      =\sum_{k=0}^{\lfloor1/z\rfloor}(-1)^k J_k(z,l).
 \tag{19}
$$
For $1/2\le z<1$ write $u=\sqrt{z/(1-z)}$. Then
$$
 \Pr(V>z\mid\ell=l)=
 \sqrt{\frac2\pi}\frac l u e^{-l^2u^2/2}
            +(1-l^2)\operatorname{erfc}(lu/\sqrt2).
 \tag{20}
$$
This is strictly decreasing in $l>0$. Also let $P_d$ be the
normalized length of the cut gap containing an independent
uniform time in $[0,1]$. In the joint limit of (18) and $P_d$
the latter coordinate $P$ satisfies
$$
            P\mid\{\ell=l\}\quad\stackrel{\rm law}=\quad
                 \frac{G^2}{l^2+G^2},\qquad G\sim N(0,1).
 \tag{21}
$$
Here conditioning at a point describes a **limiting** law.
For example one may restrict the normalized discrete cut count
to a fixed interval of positive limiting probability and integrate
(19) against the restricted Rayleigh law after rescaling by $p$.
No conditioning on a single prescribed discrete count is asserted.

### 8.1. The local-time weight for an excursion calculation

Use the bridge calculation in [the cut-gap theorem](cut-gaps.md),
§4. For clarity let $N_z$ count excursions of length greater than
$z$. Choose $k$ such excursions in chronological order, of lengths
$a_i$, with $k+1$ intervening time lengths $s_0,\ldots,s_k$,
including the two exterior intervals. Their sum is $1-A$.
The measure counting these choices in expectation has density
$$
 \frac{1}{q_1(0)}
       \prod_{i=1}^k\frac{a_i^{-3/2}}{\sqrt{2\pi}}
       \prod_{j=0}^k q_{s_j}(0)
$$
in $da_1\cdots da_k\,ds_0\cdots ds_{k-1}$ with the last
$s_k$ determined. Conditional on these segments the intervening
paths are independent bridges from zero to zero of their respective
lengths. Indeed one first marks an interior time in each selected
excursion, uses Gaussian conditioning and first hitting of zero
on each side of that time, then integrates each mark with weight
$1/a_i$. The first hitting rule in forward and reversed time
leaves the paths beyond the hitting times as bridges to the
specified endpoints, by the Markov property and the transition
density. Repeating on the path after the next return gives the
product for ordered distinct excursions. The integration weights
remove the size bias and do not involve the intervening paths.

The selected excursions carry zero local time at zero. To see
this from (3), use intervals compactly inside an excursion,
then continuity in time to include its endpoints. Occupation
densities on the other intervals add, by (3) and uniqueness.
For a bridge of duration $s$ its local time at zero has law
$\sqrt s\,\mathcal R$ by scaling and §6.1. Hence keeping each
of these local times $l_j>0$ replaces $q_{s_j}(0)$ by
$$
 q_{s_j}(0)\frac{l_j}{s_j}e^{-l_j^2/(2s_j)}\,dl_j
      =f_{s_j}(l_j)\,dl_j,\qquad
 f_s(y)=\frac{y}{\sqrt{2\pi}s^{3/2}}e^{-y^2/(2s)} .
$$
As a function of $s$, $f_s(y)$ is the first-passage density
to $y>0$ for standard Brownian motion, by reflection.
Convolution in $s$ adds the distances $y$ by the strong Markov
property. Thus integrating the $s_j$ at their fixed total gives
$f_{1-A}(l)$ for $l=\sum_j l_j$. Integration of the $l_j$ at
this total contributes the simplex volume $l^k/k!$. Dividing
by the marginal density $f_1(l)/q_1(0)=l e^{-l^2/2}$ gives
$$
                 \mathbb E\left[\binom{N_z}{k}\mid\ell=l\right]
                      =J_k(z,l).
$$
Finite inclusion-exclusion proves (19). The expressions are
continuous for $l>0$ and $0<z<1$, by the exponential decay
near $A=1$ on compact positive $l$ intervals. The conditional
identities may first be taken for rational $z$ on a common
set of full measure and then extended by continuity. The
random-time identity below also ensures the proper endpoint
at zero.

For $z\ge1/2$ only the first term after $J_0$ can contribute.
Substitute $t=\sqrt{a/(1-a)}$ in $J_1$ to get
$$
       \sqrt{2/\pi}\,l\int_u^\infty
                          (1+t^{-2}) e^{-l^2t^2/2}\,dt .
$$
Integrating the $t^{-2}$ term by parts gives (20), where
$\operatorname{erfc}(x)=2\pi^{-1/2}\int_x^\infty e^{-v^2}\,dv$.
The derivative in $l$ is
$$
 \sqrt{2/\pi}(u^{-1}-u)e^{-l^2u^2/2}
                -2l\operatorname{erfc}(lu/\sqrt2)<0 .
$$

An independent uniform time lies almost surely off the bridge
zero set by the Gaussian one-time densities and Fubini. Its
containing gap length is continuous under Hausdorff convergence
of closed sets containing the endpoints whenever the sampled
time is off the limit set. Indeed both bounding endpoints must
then converge. This gives the additional joint convergence of
$P_d$. Weighting the $k=1$ conditional length intensity by $a$
and letting $z\downarrow0$ gives the density on $0<a<1$
$$
       \frac{l}{\sqrt{2\pi}}a^{-1/2}(1-a)^{-3/2}
                   e^{-l^2 a/(2(1-a))}.
$$
The change of variable $v=l\sqrt{a/(1-a)}$ yields the density
of $|G|$, proving (21). In particular the probability of $V\le z$
is bounded above by that of $P\le z$, also under each conditional
law by continuity, so it vanishes as $z\downarrow0$.

Equivalently $P$ has distribution function $\sqrt a$ on $[0,1]$
and $\ell/\sqrt{1-P}$ is independent of $P$ with the law of
the norm of a three-dimensional standard Gaussian. In fact (21)
allows independent $G$ and $\ell$, with $G^2$ and $\ell^2$
independent chi-squares of one and two degrees of freedom.
Changing variables to their sum and the fraction contributed
by the first gives the assertion directly.

The Brownian lengths are classical objects. See
[J. Pitman and M. Yor, *The two-parameter Poisson–Dirichlet
distribution derived from a stable subordinator*](https://doi.org/10.1214/aop/1024404422),
*Annals of Probability* **25** (1997), 855–900.
The use of the same bridge for the cut count, the gap lengths
and the tested affine correction is what gives the joint
statement for integer starts.
