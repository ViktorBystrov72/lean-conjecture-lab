# A first-arrival histogram for a Collatz octave given by its exponent

[Integer record formula](local-restart.md) ·
[The integrated record law](rational-restart.md) ·
[Integer clocks](integer-clocks.md) ·
[Minimum local time](minimum-local-time.md)

## 1. The output and its cost

Use the shortcut map $T(2v)=v$, $T(2v+1)=3v+2$. On a uniform
integer $x$ of $[2^n,2^{n+1})$, let $M$ be the global minimum,
$t$ its first shortcut date, $d$ the odd count at this date, and
$t+d$ its first ordinary date. The triple $(t,d,M)$ exists on
every positive orbit. Keep this triple when $M=1$ and merge all
other outcomes into one symbol to get the first-arrival law at 1.

Here $n$ itself is given in binary. Put $m=\operatorname{bitlength}(n)$,
and let $\mathcal P_n$ be the distribution of $(t,d,M)$. Use
$\|\cdot\|_1$ for the sum of absolute masses, including any
symbols on which a distribution has been projected.

**Theorem.** There is a deterministic finite algorithm giving a
sparse nonnegative rational table $Q_n$ with
$$
 \begin{aligned}
 \|\mathcal P_n-Q_n\|_1&=o(1),\\
 \sup_j\ \sum_{\text{clock}=j}
             |\mathcal P_n(t,d,M)-Q_n(t,d,M)|&=o(n^{-1/2})
              \qquad(\text{clock}=t,\ d,\text{ or }t+d).
 \end{aligned}                                                   \tag{1}
$$
The sum in the second line is over **all** the remaining data,
uniformly at each finite date. The costs in bit operations are

| Task | Cost |
|---|---:|
| Produce the part of $Q_n$ at one specified finite date of any of the three clocks | $O(m\,\operatorname{polylog}(2m))$ |
| Produce the entire sparse table | $O(\sqrt n\,m\,\operatorname{polylog}(2m))$ |
| Estimate with absolute error $o(1)$ a joint range probability for $t,d,t+d,M$ | $O(m\,\operatorname{polylog}(2m))$ |
| Estimate the marginal law of $M$, including the arrival and nonarrival probabilities, in total variation $o(1)$ | $O(m\,\operatorname{polylog}(2m))$ |

The last two tasks are direct estimates of the specified
probabilities. They need no scan of the table or exact summation
of its dyadic entries. Use integer intervals with endpoints of
$O(m)$ bits or infinity for range queries.

For the first task use a binary query $j$ of $O(m)$ bits. A query
outside the support can return an empty list. An additional cost
linear in the query length is allowed for reading longer queries.
Missing entries are zero. The same bounds hold after restricting
the table to $M=1$, in particular to obtain the approximate
probability of a given ordinary first-arrival time to 1. The
nonarrival symbol can use the full table and the first line
of (1), or the separate algorithm of §7. One may normalize the full table to total mass one,
preserving both errors. The single-date query uses **unnormalized**
dyadic masses, without first computing the full table.

The nonzero entries use only $O(m)$ bits each. The output is
asymptotic. The algorithm has no accuracy parameter with a proved
threshold for $n$, and does not certify a positive error tolerance
at a specific finite $n$. In particular, the little-oh error on one
date is relative only where the mass is bounded below on the
scale $1/\sqrt n$.

**Inputs and comparisons.** We use the estimates in
[Local restart](local-restart.md), abbreviated LR, including its
§7 for the finite rule on small states. The analytic input through
[Tilted records](tilted-records.md) is
[Tao's Proposition 7.3](https://doi.org/10.1017/fmp.2022.8).
See also [All dates](all-dates.md) and
[Minimum local time](minimum-local-time.md) for local profiles
in terms of terminal measures. Here the machine needs no supplied
limiting measure, basin probability, or table of unbounded stopping
times. The algorithm is an approximation of a distribution over a
specified octave. It does not predict the exact time for a specified
member of that octave. For the latter problem with an allowed
failure symbol see [Parallel clocks](carry-graph.md), Theorem A.
The present argument is on paper.

For bit complexity we use the published quasi-linear multiplication
bound of [Harvey and van der Hoeven](https://doi.org/10.4007/annals.2021.193.2.4).
Throughout, $O(m\,\operatorname{polylog}(2m))$ allows any fixed
power of $1+\log m$. Division to a prescribed precision has this
cost as well. For example, after scaling a divisor $v$ into $[1,2)$,
the iteration $x\mapsto x(2-vx)$ squares the relative reciprocal
error before rounding. Starting at $1/2$, $O(\log m)$ iterations
with $O(m)$ fractional bits suffice for $O(m)$-bit precision,
using a constant factor of extra bits. Indeed after the first
iteration the absolute relative error is below $1/3$ for sufficient
precision and its next absolute value is at most its square plus
twice the rounding unit. To obtain an integer quotient when needed,
approximate to within $1/4$ and compare the adjacent candidates
exactly.

## 2. The scales and a robust way to choose the record

For large $m$ let $l=\operatorname{bitlength}(m)$,
$$
 R=\lfloor\log_2 l\rfloor,\quad H=2^R,\quad D=n-R,\quad
 h=2\lfloor\sqrt R/2\rfloor,\quad S=2^{\lfloor m/2\rfloor}.
                                                                    \tag{2}
$$
Thus $H\asymp\log m$, $S\asymp\sqrt n$, $R\to\infty$.
For definiteness output a fixed unit mass at $(0,0,1)$ when
$m<4$, $h<2$ or $D<2h+2$. The algorithms below may skip
invalid indices or empty integer ranges, and use the same default
when a requested normalization has zero denominator. All such
normalization exceptions are confined to bounded initial ranges
by the estimates below. The asymptotic error claims need no
known cutoff for the implied constants.
In LR take $A=N=2^n$, $\gamma=\log_2 3$, $\sigma=1/16$.
Use the genuine tilted records defined by $U_i-\sigma i$,
$U_i=i-\gamma J_i$ with $J_i$ the odd count before time $i$.

To avoid difficult decisions at a real threshold, use a dyadic
number $\gamma_0$ with
$$
                      0\le\gamma-\gamma_0\le2^{-3m}.            \tag{3}
$$
Choose the last **genuine** record $a$ with
$\bar u=a-\gamma_0 b\le D$, where $b=J_a$, and set $u=a-\gamma b$,
$z=T^a x$. The value $\bar u$ increases strictly along records
because both $u$ and $b$ are nondecreasing there and $u$ increases
strictly. Such a record always exists and $a\le16D$. At any
eligible pair,
$$
                  0\le\bar u-u\le16n\,2^{-3m}<1.               \tag{4}
$$
This gives $u\le D$, so all the earlier states exceed $z\ge H$
for large $m$ by LR §2.

We recall the finite model. For a positive integer $z$, let $L$
be its first positive tilted record time. Check just through $h$,
requiring
$$
   L\le h,\qquad \bar u\le D<\bar u+L-\gamma_0 J_L(z).           \tag{5}
$$
The second comparison tests exactly that the next record exceeds
the modified cutoff. Use also $0\le b\le a\le16D$, $\sigma a\le u$,
$z\ge H$. For $k=\min(h,b)$ use all positive gaps with
$$
 S_i=\sum_{j=1}^i g_j\ge \frac{\gamma i}{1-\sigma}
        \quad(1\le i\le k),\qquad S_k\le20h,\qquad
 B_k=\sum_{i=1}^k3^{i-1}2^{-S_i}.
$$
The empty word is included at $k=0$. For each such word require
$$
    z\equiv B_k\bmod3^k,\qquad
                 2^{n-u}\le z-B_k<2^{n+1-u}.                  \tag{6}
$$
The first condition uses inverses of two. Add the weight
$$
  2^{u-n}3^k2^{-S_k}\,p_w(v),
       \qquad w=a-S_k,\quad v=b-k,\qquad
       p_w(v)=2^{-w}\binom wv                                  \tag{7}
$$
for valid binomial indices only. This is LR (3) with the new
record cutoff. From $z$ compute the minimum and first clocks
through $5\operatorname{bitlength}(z)$ steps. Shift those clocks
by $a,b$ to get the output index $(t,d,M)$.

The conclusions LR (4), (5) and §7 still apply. Here are the precise
changes. Formulas LR (7)–(18) concern the intensities at genuine
records and do not use the choice of the last record. In LR §5 use
$r=\lfloor u\rfloor$ as before, $n_r=\max(0,\lfloor D-r-2\rfloor)$.
A next record passing the modified threshold must come after $n_r$
since (4) holds at the current record and each step adds at most one
to the modified multiplier exponent. The exact selection includes
the case of no subsequent record. Thus the same late-cut estimates
hold, and (5) here restricts $D-h-1<u\le D$. The extra strip
does not affect the summations. In LR §7.2 the proof for a
density-zero exceptional set uses just these same estimates.
Density zero itself was already proved for the unmodified setup
and is a statement about the integer map. Consequently the model
through (7) has the errors of (1), as $D\sim n$ and $H\to\infty$.
Rounding (3) **changes the chosen record**, without changing
the terminal observations from the integer source. We never
have to decide which side of an arbitrarily close encounter with
the unmodified cutoff the integer lies on.

## 3. Reducing the table to its central part

One may use $H\le z\le 2^{R+h+4}+C_\sigma$ by (4)–(6) and
LR (8), with any integer upper bound on that fixed $C_\sigma$.
For instance $\gamma>1$ gives
$\gamma/(1-\sigma)-\gamma>1/15$, so
$C_\sigma<1/(3(2^{1/15}-1))<16$ using $\ln2>1/2$.
There are $\operatorname{polylog}(2m)$ states and at most
$2^{20h}=\operatorname{polylog}(2m)$ possible gap words per state.
The test (5) and the short simulation from $z$ therefore cost
only $\operatorname{polylog}(2m)$ operations on integers of
$\operatorname{polylog}(2m)$ bits, apart from tests involving
$a,b,D$ or $\gamma_0$. The exact record comparisons on the
short orbit use $2^{15i}$ versus $3^{16J_i}$ to detect the first
nonnegative tilted value after zero. The inverse gap test uses
$2^{15 S_i}\ge3^{16i}$.

Retain only pairs satisfying
$$
                           |2b-a|\le Sl.                       \tag{8}
$$
Indeed $w\asymp n$ since $a\ge u>D-h-1$ and $a\le16D$. The
elementary binomial point estimate
$$
            p_w(v)\ll w^{-1/2}\exp(-c(2v-w)^2/w)
$$
follows by Stirling in the middle half and a binomial tail
bound elsewhere. Here $2v-w=2b-a+O(h)$, and the prefactor
$2^{u-n}3^k2^{-S_k}$ is at most one by the inverse record condition.
For each fixed imbalance $s=2b-a$, the identity
$u=(2-\gamma)b-s$ allows $O(1+h)$ values of $b$ in the retained
strip. Thus summing the tails in $s$ bounds the removed mass by
$\operatorname{polylog}(2m)\exp(-c'l^2)=o(1)$.
At one output date, for each $z$ there are only $O(1+h)$
possible pairs, by LR (19) with the corresponding finite offset
computed from $z$. Hence the removed mass on every such date is
$o(n^{-1/2})$. The same holds if one first restricts to $M=1$.

In the retained range one has $a\sim n/(1-\gamma/2)$,
$b\sim a/2$, and $k=h$ for large $n$. In particular
$\sigma a\le u$ holds automatically. These facts follow from
$u=(1-\gamma/2)a-(\gamma/2)(2b-a)$, (8) and $D-h-1<u\le D$.
For generation from (5), the same argument works first with
$\gamma_0,\bar u$, so that the true test $\sigma a\le u$ can
be omitted in the algorithm for large $n$. If desired a bounded
initial range is treated separately.


## 4. Rounding at the real endpoints

In (6) use rational approximations to the two bounds on $z-B_h$
with absolute errors at most $m^{-5}$. This operation is justified
even when the exact bound is exceptionally close to the tested
number. We detail the error since a loss of a factor $2^h$ here
would be too large.

Fix $a,b,z$ and a total $S_h=j'$. A difference in the test
requires $B_h$ in one of two intervals of length at most
$2m^{-5}$, allowed to vary with $a,b,z$. At this total the
integers $2^{j'}B_h$ are distinct and belong to a single
class modulo $3^h$, by the first condition of (6).
Consequently the sum of $3^h 2^{-j'}$ over the applicable
words is at most
$$
           4m^{-5}+2\cdot3^h 2^{-j'}
                      \ll 2^{-\kappa h},\qquad
             \kappa=\gamma/(1-\sigma)-\gamma>0.                \tag{9}
$$
This is the fixed-integer separation used in LR §3.1.
Write $V_r=2^{n-r}$ on $r\le u<r+1$. By (7), summing over
$j'\le20h$ and using the binomial bound, the error at these
$a,b,z$ is at most
$$
          \frac{C h\,2^{-\kappa h}}{V_r\sqrt n}
                              e^{-c(2b-a)^2/n}.               \tag{10}
$$
All eligible $z$ for this strip, including either rounded endpoint,
are contained in an interval of $O(V_r)$ integers. At one output
date each $z$ uses at most one pair per strip, as the clock offset
from the small simulation is fixed by $z$. Thus the summed error
on one date is $O(h(1+h)2^{-\kappa h}/\sqrt n)=o(n^{-1/2})$.
For total mass sum over $z$ first for each pair. At fixed imbalance
there are $O(1+h)$ pairs, and the Gaussian sum over imbalances
is $O(\sqrt n)$. This proves total error $o(1)$ for the rounded
tests. Neither argument loses a factor proportional to the
number of all states divided by the size of the current strip.

## 5. Approximating the binomial mass in few bits

The following estimate is uniform in integer $v$, $w\ge1$,
with the binomial mass defined to be zero for invalid indices:
$$
 p_w(v)=\sqrt{\frac{2}{\pi w}}
              \exp\left(-\frac{(2v-w)^2}{2w}\right)
                                  +O(w^{-3/2}).                \tag{11}
$$
Indeed Fourier inversion for a sum of $w$ independent signs gives
$$
 p_w(v)=\frac1\pi\int_{-\pi/2}^{\pi/2}
                (\cos t)^w e^{-{\rm i}(2v-w)t}\,dt ,
$$
since the integrand is $\pi$-periodic. For $|t|\le1/2$ one
has $-Ct^4\le\ln\cos t+t^2/2\le0$ by Taylor expansion and
$\tan t\ge t$ for $t\ge0$. The replacement by $e^{-wt^2/2}$
there costs $O(\int wt^4 e^{-wt^2/2}\,dt)=O(w^{-3/2})$.
The tails in both integrals are exponentially small. Evaluating
the Gaussian transform proves (11).

For each retained word compute (7) using (11), scaling first by
$S$. The scaled factor of the front of the normal density is
$\sqrt{2S^2/(\pi w)}=O(1)$, and the nonnegative argument of the
decaying exponential is $O(l^2)$ by (8). The remaining prefactor
in (7) is at most one. Approximate the scaled result with absolute
error $O(m^{-4})$ and store a nonnegative multiple of $2^{-4l}$
at this scale. Dividing back by $S$, the per-word error including
(11) is
$$
                    O(n^{-3/2}+m^{-4}n^{-1/2}).               \tag{12}
$$
On one date there are $\operatorname{polylog}(2m)$ summands,
and in total $O(\sqrt n\,\operatorname{polylog}(2m))$ by (8)
and the count of pairs at fixed imbalance. Thus (12) preserves
both estimates in (1).

Here is one implementation of the arithmetic estimates above.

* Approximate $\ln 2$ and $\ln3$ by rational intervals of width
  at most $2^{-10m}$ using
  $2\sum_{i\ge0}v^{2i+1}/(2i+1)$ at $v=1/3,1/2$, respectively.
  The geometric bound on the tail permits $O(m)$ terms.
  Binary splitting gives $O(m\,\operatorname{polylog}(2m))$
  bit cost. To see this explicitly for $v=1/q$, on $[i,j)$
  store the sum with powers $q^{-2(s-i)}$ for $i\le s<j$ and
  denominators $2s+1$, together with $q^{2(j-i)}$. Combine
  halves by multiplying the right sum by $q^{-2(k-i)}$ at
  split $k$ and adding. One may use the common denominator
  $q^{2(j-i)}\prod_{i\le s<j}(2s+1)$ without cancellations.
  At each of $O(\log m)$ levels the total operand length is
  $O(m\log(2m))$, so the multiplication bound in §1 applies.
  The remaining factor $2/q$ is fixed.
* Use downward rounding of a lower ratio bound, for example to
  $4m$ fractional bits, to obtain (3). For evaluating the two
  real endpoints form $(n-a)\ln2+b\ln3$ first, using the long
  approximations. It has size $O(R+h+1)$ and error $O(n2^{-10m})$.
  The two endpoints in (6) are the exponential of this number
  and twice that exponential. Since both are
  $\operatorname{polylog}(2m)$, one may round the argument to
  $100l$ fractional bits before exponentiation with ample margin
  for the required absolute accuracy. Use the negative argument
  for $2^{u-n}$ in the weights.
* The remaining dimensionless ratios in (11), including
  $(2v-w)^2/(2w)$, can be rounded to $100l$ fractional bits
  after division. Square roots of the bounded positive prefactors
  use rational bisection. For $\pi$ one can use
  $4(\arctan(1/2)+\arctan(1/3))$ and the alternating series.
  Exponentials with arguments of absolute value $O(l^2)$ can
  use the Taylor polynomial through $l^4$ for large $l$.
  The error bound $e^{|x|}|x|^{l^4+1}/(l^4+1)!$ is smaller
  than $m^{-20}$ there. Evaluation with exact rational arguments
  of $\operatorname{polylog}(2m)$ bits uses
  $\operatorname{polylog}(2m)$ bit operations. For error in the
  argument the negative exponential on the nonnegative half-line
  is 1-Lipschitz. The other exponentials used here have size
  $\operatorname{polylog}(2m)$, so the working precision suffices.
  For finitely many initial sizes use a fixed default rule or
  increase the precision by a fixed amount.

No full-length factorial, power $3^b$, or $n$-bit binomial
coefficient occurs in this calculation. The small powers
$3^h$ and the modular inverses in (6) can be computed directly.

## 6. Addressing and listing the output

For one date $j$ and each $z$, subtract its small simulated clock
from $j$, obtaining an integer $J$. At the record we need
$a=J$, $b=J$ or $a+b=J$ according to the chosen clock.
By (5) the linear constraint
$$
                         D-h< a-\gamma_0 b\le D                \tag{13}
$$
is necessary. Along each of the three lines the admissible
integer pairs form a list of size $O(1+h)$, obtained by division
and rounding in (13). Filter by (5), (8), the elementary range
conditions and the two tests (6) with the indicated precision.
The simulated label of $z$ determines the other output coordinates
after the shifts. Equal entries may be merged by addition.
There are $\operatorname{polylog}(2m)$ small states and words,
so the one-date cost is as claimed. All dyadic outputs use the
common denominator $S2^{4l}$.

To list the entire table, use $a$ as the first clock before the
small simulation. Equations (8), (13) and
$$
              \bar u=(1-\gamma_0/2)a-(\gamma_0/2)(2b-a)
$$
give $|a-D/(1-\gamma_0/2)|\le CSl$ for an absolute constant
$C$ (for example 32 for large $m$). The small simulation changes
$a$ to $t$ by $O(R+h+1)$. Scan the resulting $O(\sqrt n\,l)$
possible values of $t$, using the first-clock query at each.
All merging is local to a date. The table therefore has the
claimed size and bit complexity. If normalization is desired,
sum the integers over the common denominator and use their sum
as the new denominator. The mass of the unnormalized table is
$1+o(1)$. The first bound in LR (5) and the estimate (1) already
proved for the unnormalized table show that this change costs
$o(n^{-1/2})$ on every date. This proves the theorem.

In particular one can obtain a rational approximation to the
fraction of an octave ever reaching 1 by summing the normalized
entries with $M=1$. Its error tends to zero without any decision
procedure for an individual nonarrival. No effective modulus
of that convergence is obtained.

## 7. A query on intervals, including the unrestricted success probability

There is a separate calculation that avoids listing
$\asymp\sqrt n$ central dates if an absolute $o(1)$ error suffices.
Use (2) and the exact rational weights (13) in
[The integrated record law](rational-restart.md), abbreviated RR.
Write $q_h(z)$ for those weights divided by their sum. To obtain
them one uses all words of depth $h$ in RR (11), retaining the
test of a next record through $16h$. This is a distinct
approximation for the genuine record with $u\le D$. It does not
use the modified cutoff $\bar u$ in §2. There are still only
$\operatorname{polylog}(2m)$ terms with operands of
$\operatorname{polylog}(2m)$ bits, even if rational sums use
products of denominators. The normalized weights themselves
therefore cost only $\operatorname{polylog}(2m)$ bit operations
once given $m$.

For each $z$ use the minimum $M_z$, its first shortcut time $t_z$
and odd count $d_z$ through $5\operatorname{bitlength}(z)$ as
before. The rational table
$$
                     \sum_z q_h(z)\,\delta_{M_z}                \tag{14}
$$
has error $o(1)$ in the sum of absolute masses as an approximation
to the distribution of $M$. This also approximates the limiting
natural distribution of $M$ in RR §6. In particular (14)
at 1 approximates the full probability of reaching 1. Sum its
other entries for the probability of nonarrival. The latter
estimate does not rely on a decision procedure for nonarrival.

More generally, take arbitrary integer intervals $I_1,I_2,I_3,I_4$
for $t,d,t+d,M$. Use the common normal variable $Y$ and the
real clocks $a_*,b_*$ from RR §1 with $D=n-R$. Return a rational
approximation to
$$
  \sum_{z:\ M_z\in I_4}q_h(z)\,
    \Pr\left\{\begin{array}{l}
             a_*+t_z\in I_1,\quad b_*+d_z\in I_2,\\
             a_*+b_*+t_z+d_z\in I_3
           \end{array}\right\}.                                \tag{15}
$$
Use intervals in the real line that select the indicated integer
sets, for example closed intervals between their integer extremes.
The absolute error is $o(1)$ uniformly in the four intervals.
This includes the distribution function for either first-arrival
clock on taking $I_4=\{1\}$. For the smaller error on a **single**
date use §§2–6.

To prove the assertions, first use the true cut of RR and the
finite labels $t_z,d_z,M_z$. Changing the true labels costs
$o(1)$ by LR §7.2 applied at $H\to\infty$. The law of the true
cut with the labels changed to the finite ones is compared to
the independent normal experiment by RR (3), using the shifted
intervals individually for each $z$. In that formula the
qualitative version suffices. RR Theorem 2 then replaces the
marginal of $K_H$ by $q_h$ at total cost $O_B(h^{-B})$ for
every $B>0$. The result holds for arbitrary subsets of the
values of $M_z$, so it gives the asserted total variation
comparison for (14). The conclusion about the natural law
follows by RR (14). The qualitative error from late minima
has no effective modulus here.

For the bit cost in (15), each test is on one increasing affine
function of $Y$. Its interval endpoints are simple. Write
$\lambda=2-\gamma$, $G=2D/\lambda$. At a finite endpoint $K$
after subtracting the appropriate offset, the bound on $Y$ is
one of
$$
       \frac{\lambda K-2D}{\gamma\sqrt G},\qquad
       \frac{\lambda K-D}{\sqrt G},\qquad
       \frac{\lambda K-3D}{(1+\gamma)\sqrt G}
$$
for $a_*,b_*,a_*+b_*$ respectively. Indeed
$\lambda a_*=2D+\gamma\sqrt G\,Y$.
No clock before the shift can be negative in the discrete law
and (2), (5) and the small simulation put all computed clocks
below $64n$ for large $n$. To cap very long endpoints one may
first intersect the discrete ranges with $[0,64n]$. The actual
probability discarded is $o(1)$ by (1).

Use the long logarithm approximations of §5 to round each
numerator to $100l$ fractional bits with ample guard precision,
since the capped endpoints are $O(n)$. Divide the numerator
and denominator by $S$, so the scaled denominator is bounded
above and away from zero. The scaled numerator, when large,
can be compared against a constant times $l$ before rounding
the scaled denominator. For example, the scaled denominator
is less than $32$ for large $n$, so outside $[-64l,64l]$ in
the scaled numerator use the sign and clip the resulting
endpoint to $[-l,l]$. Otherwise form the dimensionless ratios
and square roots as in §5 to absolute error $o(1/l)$ at the
endpoints. Intersect the intervals by taking maxima and
minima. The error remains $o(1)$ even at a change between
empty and nonempty intervals, by the bounded normal density.

For integration over $[-l,l]$ use the Taylor polynomial of
$e^{-y^2/2}$ in $-y^2/2$ through $l^4$ terms, integrating
each term exactly and using $\pi$ as in §5. The uniform
remainder from §5 times $2l$ is $o(1)$, and the discarded
normal tails are $o(1)$. One can clip the answers to $[0,1]$.
This computation uses $\operatorname{polylog}(2m)$ bit
operations per short integral after the endpoint arithmetic.
Summation with the probability weights introduces no loss
proportional to the number of states in this error. Including
the input and the endpoint steps proves the claimed
$O(m\,\operatorname{polylog}(2m))$ bound.

## 8. Sampling a triple without listing the table

There is also a randomized version of the full-table result.
Using an independent fair-bit source, a bounded-time procedure
of cost $O(m\,\operatorname{polylog}(2m))$ has output law
within $o(1)$ in total variation of $\mathcal P_n$.
It uses the discrete weights of §§2–6.

For example, use the integers $s=2b-a$ in (8). For each $s$,
(13) gives $O(1+h)$ consecutive candidates for $b$, since
$\bar u=(2-\gamma_0)b-s$. Pad this list to $4(h+1)$ entries,
using $3/2\le\gamma_0\le8/5$, and put $a=2b-s$.
Use the full range of small states in §3 rounded up, and
all subsets of $\{1,\ldots,20h\}$ as candidate gap positions.
The length of a subset must be exactly $k$, and the positive
successive differences give the gaps. Use zero for every invalid
choice. Round each list size up to a power of two, filling
with zeros, to get a box of size $M'$ with
$$
                    M'=O(S\,\operatorname{polylog}(2m)).
$$
Each entry has weight $v'$ equal to one dyadic summand before
merging, $0\le v'\le 16/S$ for all large $m$ by §§3 and 5.
One may clip at this upper bound and default when $\gamma_0$
lies outside the indicated interval. Both rules leave the
large-size distribution unchanged.

Pick a uniform box index by fair bits and accept with dyadic
probability $Sv'/16$, outputting its triple on acceptance.
One round costs $O(m\,\operatorname{polylog}(2m))$ bits of work.
The acceptance probability is $S\|Q_n\|_1/(16M')$ and the
conditional law on acceptance is the normalized table, with
multiplicities included. After $\lceil 64M'l/S\rceil$ independent
rounds use a fixed default if all failed. For sufficiently large
$n$ the probability of this event is at most $e^{-2l}$ by (1).
The number of rounds is $\operatorname{polylog}(2m)$, proving
the stated time and total variation guarantees. The sampler
approximates a random output and does not compute the output
corresponding to given input bits $x$.
