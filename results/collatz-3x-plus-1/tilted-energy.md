# Fewer exceptional starts from binary fourth moments and a variable stopping time

16 December 2026 · [Interval argument](tilted-compression.md) · [Exact certificate](verify_tilted_energy.py) · [Tests](test_tilted_energy.py)

Let $T(2x)=x$, $T(2x+1)=3x+2$, $J_i$ be the number of odd inputs
before time $i$, $\gamma=\log_2 3$ and $S_i=\gamma J_i-i$.
Take $\delta=1/100000$. All logarithms without a base in this note
are binary. An interval can be translated arbitrarily.

**Theorem 1.** In any interval of at most $2^k$ consecutive
nonnegative integers, the number of starts satisfying
$$
          S_i\ge-\delta L\qquad(0\le i\le L)                     \tag{1}
$$
is $O(2^{\eta k})$ with either of the following choices.
Both bounds allow a strictly smaller exponent.

| Horizon $L$ in shortcuts | Exponent $\eta$ |
|---|---|
| $\lceil4k/3\rceil$ | $469/500=0.938$ |
| $\lceil43k/32\rceil$ | $15/16=0.9375$ |

In particular, in an interval of $N$ consecutive positive integers,
only $O(N^{15/16})$ fail to go strictly below half their initial
value by time $\lceil43\lceil\log N\rceil/32\rceil$. At any common
time $h\ge400000k$ the number of distinct labels $(T^h x,J_h(x))$
on the original interval is $O(2^{15k/16})$. The same power applies
to distinct first-arrival triples, with one extra symbol for all
nonarrivals. This counts labels, not the sizes of their fibers.

The proof uses [Tilted compression](tilted-compression.md), denoted
TC below, §§2–3, including the use of Schlickewei's Subspace Theorem.
The arithmetic separation has an ineffective threshold. The two
changes are to bound the fourth moment on longer blocks and to
leave the **last** piece entirely on the binary grid. This permits
a time chosen from the word being counted, with three equal heights
on the preceding segment. The last piece can have arbitrarily large
height relative to its length within the elementary slope bound.
No numerical lower limit for the applicability of the power laws or
claim of universal descent follows.

## 1. The last binary piece

Take a test time $K=k+q\le L$ with $q$ of order $k$. We may group
by $K$ even when it depends on the start. Formula (4) of TC assigns
each parity word of length $K$ one residue modulo $2^K$, so at most
one start of our interval. After division by $2^K$ the residue lies
in a specified circular interval of length at most $2^{-q}$.

We use three disjoint pieces $[s,e)$ inside $[0,k)$ and the fourth
piece $[k,K)$. For each of the first three put
$$
 H(s,e)=\max_{s\le t\le e}\{t-s+\gamma(J_e-J_t)\}
        =\gamma J_e-s-\min_{s\le t\le e} S_t .                  \tag{2}
$$
For these three pieces only, we require
$$
       H(s,e)+\delta k/4\le\min(q,K-s,\gamma J_e).               \tag{3}
$$
Fix the endpoints and one maximizing $t$ per piece, and the
counts at these indices and at $k,K$. This costs at most a fixed
polynomial in $k$. For the moment fix the exterior bits as well.
As in TC, enlarge the family of four pieces to the product of its
projections, keeping all fixed counts. For a piece set
$a=J_e-J_s$, write $p'_j$ for the relative positions of its ones
in increasing order, and put
$$
 B=\sum_{j=1}^a3^{a-j}2^{p'_j},\qquad
 R=[-3^{-J_e}B]_{2^{K-s}},\qquad
 G=\left\lfloor 2^q R/2^{K-s}\right\rfloor .
$$
The brackets take the least residue. Each of the first three
pieces satisfies the collision implication
$$
     G_1+G_2=G_3+G_4\bmod 2^q
                 \quad\Longrightarrow\quad
               B_1+B_2=B_3+B_4\bmod 2^{e-s}.                  \tag{4}
$$
Indeed TC §3 gives equality of the integer sums. Its proof uses
only a positive linear margin, supplied by (3), and a time $K=O(k)$.
For the last piece we have $K-s=e-s=q$. Thus $G=R$, and cancelling
the common odd unit proves (4) directly. In particular there is
no condition on $H(k,K)$.

For a nonnegative weight on each piece let $E_i$ be the mass of
ordered quadruples satisfying the grid collision on the left of
(4), counted with the product of their weights. Rounding the four
grid coordinates down leaves at most six possible sums in the
grid group. Fourier inversion and Hölder, as in TC (6), bound
the total weight of the required tuples by
$$
                               6\prod_{i=1}^4 E_i^{1/4}.        \tag{5}
$$
The fixed exterior bits may change the location of the interval.

## 2. An exact block price

For $w>0$ define a probability vector on residues modulo $2^b$
by $a_0(0)=1$ and
$$
 a_b(2r)=\frac{a_{b-1}(r)}{1+w},\qquad
 a_b(2r+1)=\frac{w}{1+w}a_{b-1}([3r]_{2^{b-1}}).
$$
Let $*$ mean circular convolution, and set
$$
 D_b(w)=(1+w)
             \left(\sum_r (a_b*a_b)(r)^2\right)^{1/(4b)} .       \tag{6}
$$
The power $D_b(w)^{4b}$ is a polynomial in $w$ with nonnegative
coefficients, as is clear by clearing the normalization. In
particular $D_b$ increases. Cauchy–Schwarz gives
$D_b(w)\ge (1+w)2^{-1/4}$.

Give each one in the first part $[s,t)$ of a piece weight $z$,
and each one in $[t,e)$ weight $v$, with zeros of weight 1. Then
$$
            E_i^{1/4}\ll_{b,z,v} D_b(z)^{t-s}D_b(v)^{e-t}.       \tag{7}
$$
In the last piece use $z$ throughout. To see (7), enlarge the
collision set as in TC §4 by keeping the exponent parameter $a$
of $B$ fixed, allowing all binary words after (4) is imposed.
Any negative powers of 3 here are interpreted in the residue ring.
Divide each of the two parts into consecutive blocks of $b$ positions
with a possible shorter end. Condition on all previous bits in the
four copies. On a complete block, after removing the starting
power of 2, the contribution of one copy modulo $2^b$ is a known
odd unit times
$$
                  \sum_{i=0}^{b-1} \xi_i 2^i
                                3^{-\sum_{l<i}\xi_l}.
$$
With weights $w^{\sum\xi_i}$ the normalized distribution of this
sum is $a_b$. The recursion follows by separating $\xi_0$.
The four units and the required residue of the signed sum may
all depend on the past. For a uniform average over characters the
fourth power of the absolute Fourier transform of $a_b$ has
mean $\sum_r(a_b*a_b)(r)^2$ by Parseval. Multiplication by any
odd unit permutes the characters. Hölder bounds the conditional
admissible mass by $D_b(w)^{4b}$ independently of the units and
carry. This argument uses the congruence at the next $b$ bits
given that the lower bits already agree. Iterate it, ignoring the
conditions on the shorter ends and paying a bounded factor for them.
This proves (7).

## 3. Placement and prices

Use $b=18$, $z>1$, $\tau>0$ and the notation
$$
 v=z3^\tau,\quad r=\log_3 z,\quad B_0=\log D_b(z),\quad
 M_0=\max\{B_0+\tau,\log D_b(v)\},\quad F_0=\log(1+z).
$$
Here the prices are logarithms. Give exterior ones weight $z$.
Then the product of the weights of a fixed word is
$z^{J_K}3^{\tau\sum(J_e-J_t)}$, the sum over the first three
pieces only. Let $u$ be the number of exterior positions in
$[0,k)$. Summing over the exterior choices costs at most
$(1+z)^u$. From (2), (5), (7), the logarithm of the number of starts
in a group is at most
$$
       kM_0+u(F_0-M_0)+qB_0-r(K-\delta L)
                      -\tau\sum H(s,e)+O(1).                   \tag{8}
$$
Here we used (1) at $K$. The projected product need only bound
the mass of the original words, on which that inequality holds.

In both placements start at $s_1=\lceil2\delta k\rceil$. For large
$k$ and all the first three pieces,
$s+\min S_t\ge 2\delta k-\delta L>\delta k/4$. Since $e\le k$,
$K-s\ge q$. Thus (3) follows as soon as $H(s,e)\le q-\delta k/4$.

### 3.1. Short horizon

Take $K=L=\lceil4k/3\rceil$, $q=K-k$. Starting at $s_1$, take
each of three consecutive pieces as long as possible subject to
$H(s,e)\le q-\delta k$. They fit strictly before $k$ since
$s_1+3(q-\delta k)\le k-\delta k+3$. Each height lies above
$q-\delta k-\gamma$ since one further bit raises height by at most
$\gamma$. The unused positions before $k$ are exterior.

Take $z=14823/10000$, $\tau=1/4$. Use $M=\max(M_0,F_0)$
in place of $M_0$ in (8). We may omit the exterior adjustment
and use $B_0\le M-\tau$. Since $q=k/3+O(1)$, the resulting
coefficient of $k$ is bounded above by
$$
         \frac43(M-\tau)-(\tfrac43-2\delta)r+3\delta\tau
                                        <0.937990 .             \tag{9}
$$
We have used $L\le 2k$ in the error term. The strict reserve
to $0.938$ absorbs the polynomial number of groups.

### 3.2. Equal heights

Take $L=\lceil43k/32\rceil$. On $[s_1,k]$ interpolate $J$ linearly
and define (2) with a real maximum. Partition the interval into
three pieces of **equal** real height $H_0$. This can always be done.
For fixed right endpoint the height increases continuously and
strictly as the left endpoint moves left. For fixed left endpoint
it is continuous and nondecreasing in the right endpoint. These
facts follow from (2) and the nondecreasing interpolation of $J$.

More explicitly, extend $J$ constantly to the left of $s_1$. For
a proposed height $h_0\ge0$, starting at $k$ move backwards three
times to the unique left endpoint with that height. Each move
depends continuously on the height and the current endpoint,
by strict monotonicity and continuity. Each length lies in
$[h_0/\gamma,h_0]$ since $J$ has slopes in $[0,1]$. The final
left endpoint starts at $k$ and eventually passes $s_1$, so some
choice gives exactly $s_1$. In particular
$$
          (k-s_1)/3\le H_0\le\gamma(k-s_1)/3 .
$$
Round the two intermediate endpoints to integers. All three
heights change by $O(1)$ by the Lipschitz bounds, and for integer
endpoints the maximum in (2) is attained at an integer. Set
$$
             q_*=\left\lceil\max_i H(s_i,e_i)+\delta k/4\right\rceil,
                    \qquad q_{\max}=L-k .
$$
First suppose $q_*\le q_{\max}$ and use $q=q_*$, $K=k+q$.
The three heights equal $q-\delta k/4+O(1)$ and (3) holds. The
first three pieces now cover everything from $s_1$ to $k$,
so $u=s_1$. The choices used to count the words are all integers,
including $q$. If several work, make any one choice per start.

Take $z=4672/3125$, $\tau=15/64$. Now $F_0-M_0\le1/4-\tau$
by (6), and the coefficient of $q$ in (8) after subtracting the
three height terms is
$$
                         B_0-r-3\tau<-0.000042 .                \tag{10}
$$
Discarding that contribution and allowing a loss of $\delta k$
per height instead of $\delta k/4+O(1)$, the coefficient of $k$
is at most
$$
        M_0-(1-2\delta)r+\delta(3\tau+2(1/4-\tau))
                                         <0.937473 .            \tag{11}
$$
The gap to $15/16$ absorbs all grouping costs. No continuation
after $K$ needs to be counted.

### 3.3. Clipping at the prescribed horizon

If $q_*>q_{\max}$ take $q=q_{\max}$ and $K=L$. Each rounded
height is at least $q-\delta k/4-O(1)$, since the three differ
by only $O(1)$. In each piece move its left endpoint to the
right until its height is at most $q-\delta k/4$, keeping its
right endpoint fixed. The height drops by at most $\gamma$
per move, by (2) and the bound on the increments of $S$. Thus
each retained height is $q-\delta k/4+O(1)$ and (3) holds.
The discarded bits are exterior. Their number can be linear in
$k$, which is why we switch weights in this case.

Use the parameters of §3.1, including $M=\max(M_0,F_0)$.
Then (8) has no positive exterior cost with $M$ in place of
$M_0$. Put $\rho=11/32$, so $q=\rho k+O(1)$. Keeping the
coefficient of $q$ and using $L=(1+\rho)k+O(1)$ gives
$$
          M-r+\rho(B_0-r-3\tau)
             +\delta\big((1+\rho)r+3\tau/4\big)
                                    <0.937497 .                   \tag{12}
$$
The two cases of §§3.2–3.3 prove the longer-horizon prefix
estimate. They only use parities through the prescribed deadline.


## 4. Reproducible bounds on the constants

The [checker](verify_tilted_energy.py) uses integer arithmetic and
bounds on logarithms. For $\tau=a/d$, choose the least positive
integer $c$ with $c^d\ge 3^a10^{12d}$ by bisection. Thus
$v_+=zc/10^{12}\ge v$ and $D_b(v_+)\ge D_b(v)$ by §2.
For each rational $w=z,v_+$ one has
$$
 a_b(r)=w^{j_b(r)}/(1+w)^b,\qquad
 j_b(2s)=j_{b-1}(s),\quad
 j_b(2s+1)=1+j_{b-1}([3s]_{2^{b-1}}),\quad j_0(0)=0 .
$$
Use $A(r)=\lceil10^{14}a_b(r)\rceil$ and $E=\sum_r(A*A)(r)^2$.
All coefficients are nonnegative, giving
$$
         \log D_b(w)\le\log(1+w)+\frac1{4b}\log(E/10^{56}).
$$
To evaluate $E$, pack the vector into a single integer in base
$10^s>(\sum_r A(r))^2$. Its square gives the ordinary convolution
with no carries between slots. Add slots whose indices agree
modulo $2^b$ before taking the sum of squares. The checker uses
`Decimal` for this integer multiplication with enough digits for
the full product, trapping both inexact arithmetic and rounding.

For $x=2^j y$, $1\le y\le2$, use $\log x=j+\ln y/\ln2$.
With $u=(y-1)/(y+1)$ the rational bounds are
$$
       0\le\ln y-2\sum_{i=0}^{20}\frac{u^{2i+1}}{2i+1}
                      \le\frac{2u^{43}}{43(1-u^2)} .
$$
The same bounds at $u=1/3$ handle the denominator. The entries
below are rounded outwards **after** the calculations. The final
column uses the unrounded rational bounds.

| Horizon | Upper $\log D_b(z)$ | Upper $\log D_b(v_+)$ | Lower $r$ | Upper coefficient of $k$ |
|---|---:|---:|---:|---:|
| §3.1 | 1.0617463266 | 1.3117455215 | 0.3582655497 | 0.9379890345 |
| §3.2 | 1.0691381248 | 1.3035131165 | 0.3660554014 | 0.9374723882 |

For the second row the upper bound on (10) is $-0.0000422766$.
For the clipped case (12) the first row gives $0.9374964832$
as an upper bound, using the full rational precision as before.
Run both rows and the small independent checks from this directory
with

```sh
python3 -B verify_tilted_energy.py
python3 -B -m unittest -v test_tilted_energy
```

## 5. From prefixes to clocks

Write $c=4/3$ or $43/32$, with the corresponding exponent from
Theorem 1. Fix any $\eta'$ strictly between the certified bound
in §4 and that exponent. The prefix estimate holds with $\eta'$
since the polynomial number of groups is absorbed by the gap.

**Failure to halve.** For $x\ge2^k$ which has not fallen strictly
below $x/2$ by $L=\lceil ck\rceil$, at every $i\le L$,
$$
  1/2\le T^i x/x=2^{S_i}
     \prod_{j<i,\ T^j x\ {\rm odd}}(1+1/(3T^j x))
     \le 2^{S_i}\exp(2L/(3x)).
$$
Thus $S_i\ge-2\ge-\delta L$ for large $k$. Use (1) for the
part of our interval above $2^k$ and repeat on the lower shells
$[2^l,2^{l+1})$ with their own shorter deadlines. The bounds
sum geometrically. Taking $k=\lceil\log N\rceil$ proves
the claim with $O(N^{\eta'})$ exceptions.

**Common time.** Induct on $k$ uniformly over all translates
and all $h\ge400000k$. Count the starts satisfying (1) directly.
Group all others by the first $i$ violating (1) and by $J_i$.
The image of one group fits into an interval of at most
$$
            2^{k-\delta L}+(3/2)^L+2
$$
integers, since the linear multiplier is below $2^{-\delta L}$
and the additive correction is at most $(3/2)^i-1$. For large
$k$ this is at most $2^{k'}$ with
$k'=\lfloor(1-\delta/2)k\rfloor$, since
$(43/32)\log(3/2)<1-\delta/2$. Also $h-i\ge400000k'$.
The labels there give our labels by adding the common $J_i$.
The cost of all such groups under the induction hypothesis
is $O(CL^2 2^{\eta' k'})$, at most $C2^{\eta' k}/2$ for
large $k$. Take $C$ large enough for the direct term and
the finite initial range. With $h=400000k$, there are only
$O((h+1)^2)$ possible first-arrival pairs up to $h$.
For all later arrivals and nonarrivals the label determines
the answer. Ordinary time is shortcut time plus the odd count.

**Periodic points.** This bounds the number of points in the
interval from any forward invariant set on which $T$ is injective,
including the union of all periodic points. It bounds the number
of distinct states from any one orbit as well. In the eventually
periodic case remove at most $h$ transient states immediately
preceding the cycle to obtain injectivity of $T^h$ on the rest.

Consequently the argument of [Period census, §6](sparse-period-census.md#6-a-consequence-for-unrestricted-cycles)
applies with $\kappa=\eta'$ in its (8). Indeed the sum of
$\min(1,1/(Gx))$ over periodic points is $O(G^{-\eta'})$
by summing on shells on either side of $1/G$. In any translated
clock window of width $H\ge1$ the number of distinct readings
$aT_0+bn$ from least cycles, or of their reduced readings, is
$$
 O(H^{E}),\qquad E=\max\left(\frac{\eta'}{1+\eta'},
                           \frac{\eta'(A-1)}{1+A\eta'}\right).
$$
Here $T_0,n$ count shortcut steps and odd inputs, $a,b$ are
nonnegative integers with positive sum, and $A$ is the
irrationality exponent bound used there. For the journal input
$A=5.116201$ of [Bondareva, Luchin and Salikhov](https://doi.org/10.22405/2226-8383-2018-19-1-15-25)
one may use $E=15(A-1)/(16+15A)$. Using
[Chudnovsky's preprint](https://arxiv.org/abs/2610.28079v1)
for $A>3$ sufficiently close to three permits $E=30/61$,
since $\eta'<15/16$. These are counts of possible values.
They do not rule out an individual period.

**Finite information.** In [Harmonic information, §7](harmonic-information.md)
the computed number $L_j$ of labels is now $O(2^{\eta' j})$
with $\eta'<15/16$. For $j=\lceil\log X\rceil$ this gives
at most $(15/16)\log X+O(1)$ bits for the integer counting
escaping components meeting $[1,2^j]$, given $X$. The same
bound applies to the precision in (14) there for the single
real $\Omega$, since $2\log(j+2)$ is absorbed by the strict
reserve. Either advice determines the full table on $[1,X]^2$
of visits, meetings with arbitrary lags and escape. The integer
version works uniformly on translated intervals of length $X$
using the count and labels on the specified interval itself.

For [Record information, §7](record-information.md) take
$a(v)=\lceil43\lfloor\log v\rfloor/32\rceil$. Each failure of its
halving test is counted above on its own shell, giving (19)
there with $\zeta=\eta'$ chosen rational. Thus (20)–(22) there
give, for the densities $p,b,b-p$ of arrival, boundedness and
eventual membership in nontrivial cycles,
$$
        K(s_n(p),s_n(b),s_n(b-p))\le 15n/16+O(1)
$$
in prefix-free complexity. Here $s_n$ records the integer bit
and the first $n$ fractional bits. Again the strict reserve
absorbs the logarithmic term. These bounds on information
do not compute the advice or bound the time for decoding it.


## 6. A smaller set carrying the remaining clocks

We keep the conventions of [Tilted carrier](tilted-carrier.md)
and [Sparse clock table](sparse-clock-table.md), writing $M=2^{20}$
in this section. A record maximizes $R_i=-S_i-\delta i$ through
its time. Use the first strictly positive record time $L(y)$
from a new start $y$, with infinity allowed. With $c=4/3$ or $43/32$
put
$$
 k_c(y)=\max\{\mathbf 1_{2\mid y},\lceil c\log(y/M)\rceil\},
 \qquad \mathcal V_c=\{y\ge1:L(y)>k_c(y)\}.
$$
Write $r_c(x)$ for the state at the first visit to $\mathcal V_c$
and $a_c,b_c$ for the shortcut time and odd count there. Thus
$\mathcal V_{4/3}$ is the earlier set and
$\mathcal V^+=\mathcal V_{43/32}\subseteq\mathcal V_{4/3}$.
For either choice the following bounds hold with the corresponding
$\eta'$ of §5.

1. The visit exists, is a record, and
   $a_c<100010\operatorname{bitlength}(x)+32$. Every strictly
   earlier state in either map exceeds $r_c(x)$. In particular
   $D(x)=a_c+b_c+D(r_c(x))$ for ordinary first arrival,
   including infinite time.
2. On any interval of $N$ positive integers,
   $\#\mathcal V_c$ restricted to it is $O(N^{\eta'})$.
   For the uniform laws on $[1,X]$ and $[X,2X)$ one has
   $\Pr(r_c(x)=v)\ll1/v$. The laws converge in total variation
   to a common law $\beta^c$ supported on the members $v$ of
   $\mathcal V_c$ prime to three, with $\beta^c_v\asymp 1/v$
   on that support. The finite and limiting tails above $Y$
   are $O(Y^{-(1-\eta')})$.
3. The deterministic algorithms of the sparse clock table work
   with either set. In particular for $\mathcal V^+$ the time
   for preprocessing through $N$ is
   $O(N^{15/16}\operatorname{polylog}(2N))$, storage is
   $O(N^{15/16})$ words and query time is constant in its word RAM.
   This gives an exact reduction, exact clocks through a chosen
   polylogarithmic deadline, or a graph outcome of arrival, cycle
   or exit. A graph exit leaves the subsequent orbit unresolved.

**Proof.** For part 1, in §2 of Tilted carrier the intermediate
state $y'=T^i y$ strictly before a successful record jump from
an odd $y$ satisfies $y'>y2^{-\delta i}$. Since $c\delta<1$,
$k_c(y')\ge k_c(y)-i$, so that jump cannot miss an earlier
failure. Its endpoint estimate (6) is unchanged. Above $M$ it
strictly decreases the starting integer. At or below $M$ only
even starts pass. Once a record is at time at least
$\delta^{-1}\log x$, its value is below $M$, and the jump
crossing that time costs at most $2+(43/32)\log x$. This and the
last at most 20 halvings give the stated bound. For an endpoint
above $M$ use (6) on every earlier suffix ending there. Otherwise
all earlier odd states exceed $M$ and each even state exceeds
the odd state it leads to. Intermediate ordinary states after
odd inputs exceed those inputs.

In the shell $M2^j\le y<M2^{j+1}$, $j\ge1$, every failure
satisfies (1) through $\lceil cj\rceil$ since
$S_i>-\delta i$ for $1\le i\le\lceil cj\rceil$. Apply §5's
prefix estimate to the $M$ blocks of width $2^j$ and sum
geometrically for an initial interval. For an arbitrary interval
of length $N$ put $j=\lfloor\log N\rfloor$. Below $M2^j$ use the
initial estimate. Above it use the same prefix test with this
fixed $j$ in at most two intervals of length $2^j$. Small $j$
are harmless.

Every $r_c(x)$ is a record value, so §3 of Tilted carrier bounds
its finite mass by $O(1/v)$ independently of the deadline.
Summing on shells proves the tail estimate. Since
$r_{43/32}(x)=r_{43/32}(r_{4/3}(x))$, the new limiting law is the
pushforward of the old one, and pushforward contracts total
variation. The lower bound follows from $r_{43/32}(v)=v$ on
$\mathcal V^+$ and the old lower bound. No mass goes to a
multiple of three since the units are forward invariant.

For part 3 use $c=43/32$ in §§2–5 of the sparse clock table.
For odd $y$ and a first positive record at $l$ its (3) becomes
$$
                   y^{43}\le M^{43} 2^{32(l-1)} .
$$
The uniform membership cutoff is $\lceil43n/32\rceil$ for
$n=\operatorname{bitlength}(N)$. In shell $j_0$ take
$t=\lceil43j_0/32\rceil$. Both halves have length at most
$43j_0/64+1$. The auxiliary arrays use at most
$O(N^{43/64}\operatorname{polylog}(2N))$ words, and the unfiltered
matches still satisfy the entire prefix condition for this $t$.
Thus the direct addresses and the separate tables of short
forward blocks through $\lceil43n/64\rceil+2$ fit the budget.
For a failure at position $i$ inside a length-$p$ block starting
at $Y$, if a later record in the block is at distance $l$ from it
and is the next one, (7) there becomes
$$
          Y\le 2^i T^iY\le M2^{i+32(l-1)/43}<M2^p .
$$
This is the same exclusion threshold. Hence the retrieval,
first-return graph and deadline algorithms apply. For $c=4/3$
one need only change the counting exponent to $469/500$.

Without a prepared table, the same exclusion and integer test
give the $O(n\log^2(2n))$ bit reduction of §7 there on a single
$n$-bit input. With a graph cutoff at the *value* $n$, the bound
on first reductions exceeding the cutoff is now
$O(X(1+\log X)^{-1/16})$ among starts through $X$, by part 2.
As in §8, universal arrival through $N$ is equivalent to having a
positive iterate strictly below $v$ for every
$v\in\mathcal V^+\cap[2,N]$, by strong induction. No deadline for
these witnesses is implied.

### 6.1. Longer deadlines without a larger address table

All three conclusions extend to every fixed rational $43/32\le c\le2$
with the exponent for $43/32$. The same argument with the exponent
for $4/3$ covers $4/3\le c<43/32$. For part 1 use $2+2\log x$ as
the bound for the jump straddling the time threshold. For part 2
write $c_*$ for the relevant left endpoint. Then
$$
      \mathcal V_c\subseteq\mathcal V_{c_*},\quad
      r_c(x)=r_c(r_{c_*}(x)),\quad
      a_c(x)=a_{c_*}(x)+a_c(r_{c_*}(x)).
$$
Indeed any earlier visit would already have been a $c_*$-visit.
This gives the interval bound by inclusion and the limiting law by
pushforward, with both individual bounds as above. The distributional
argument also works for fixed real $c$ in the stated range.

For part 3 **retain the split and the direct addresses for $c_*$**.
Filter those matches by the integer test for $c=u/v$, using
$y^u\le M^u 2^{v(l-1)}$ at the first crossing and testing up to
$\lceil cn\rceil$ for an input of at most $n$ bits. This costs
polynomial work in $n$ per match. For an online membership test,
use blocks of length $\max(1,\lfloor n/3\rfloor)$ and the short
final block as in §4 of the table. At most a constant number are
needed. The exclusion in a block of length $p$ follows from
$i+v(l-1)/u\le i+l-1<p$. Thus neither half of a parity word
needed for a direct address is lengthened when increasing $c$.
The online membership test and the address computation have
different horizons. The single-input implementation and an example
at $c=2$ are in [All visits, §8](carrier-windows.md#8-varying-the-deadline).

The [Lean reductions](../../ConjectureLab/CollatzCarrierTest.lean)
apply to every positive rational rate in $[1,2]$, scaling both
integers so $v\ge3$. They include the exact integer test, the
existence and time bound for the first visit, transfer of the clocks,
the block exclusion and the equivalence for universal arrival through
$N$. [Changing the deadline](../../ConjectureLab/CollatzCarrierRates.lean)
proves the nesting and the first-hit identity. The fourth moments,
distributional results and algorithmic cost bounds remain paper
arguments. The executable certificate checks the numerical inequalities
in §§3–4.
