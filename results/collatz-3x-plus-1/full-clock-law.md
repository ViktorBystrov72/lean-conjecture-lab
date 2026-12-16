# A Brownian bridge at an exact first-arrival clock

## 1. Statement

Let $T(x)=x/2$ for even $x$, $T(x)=(3x+1)/2$ for odd $x$, and
let $u_j(x)$ count odd inputs in the first $j$ steps. Write
$\tau(x)=\min\{j\ge0:T^j x=1\}$, with value infinity if there is
no such step. Set $R=4/3$, $X=R^d$ and
$$
 \mathcal D_d(b)=\{x\in\mathbb N:(1-b)X<x<X,\quad
                          \tau(x)=2d,\quad u_{2d}(x)=d\},
 \qquad 0<b\le1.
$$
The main case is $\mathcal D_d=\mathcal D_d(1/4)$. This is the
**full set** of positive starts with $\lceil\log_R x\rceil=d$ and
the specified pair of first-arrival clocks. The endpoint $X$ is
nonintegral for $d\ge1$. The ordinary first-arrival time is $3d$.

There is a continuous nondecreasing $h$ on $[0,1]$, with
$h(0)=0$ and $h(b)>0$ for $b>0$, such that
$$
 |\mathcal D_d(b)|=(h(b)+o(1))\frac{X}{\sqrt{\pi d}}.
 \tag{1}
$$
For a uniformly chosen member of $\mathcal D_d(b)$ at fixed $b>0$,
the continuous linear interpolation of
$$
 A_d(j/(2d))=\frac{2u_j(x)-j}{\sqrt{2d}},\quad 0\le j\le 2d,
 \tag{2}
$$
converges in law on $C[0,1]$ to a standard Brownian bridge. The
limit is independent of $b$. Equivalently under the uniform measure
on $\mathcal D_d(1)$ the limiting path and the limiting real
correction $1-x/X$ are independent, the latter having distribution
function $h(b)/h(1)$.

Here is quantitative control of the modulus of continuity. For
$P\ge1$ and $1\le l\le P$ put $w_P(l)=\sqrt{l\log(eP/l)}$.
For an interval $J$ of consecutive shortcut inputs put
$D(J)=2\#\{\text{odd inputs in }J\}-|J|$. There are absolute
constants $c,C,K_0>0$ such that for each $K\ge K_0$, $0<\rho\le1$
and fixed $b>0$,
$$
 \limsup_{d\to\infty}
 \Pr_{\mathcal D_d(b)}\!\left(
   \exists J\subset[0,2d),\ 1\le |J|\le 2\rho d,\
        |D(J)|>C K w_{2d}(|J|)
 \right)
 \ll_b e^{-cK^2}\rho^{cK^2}.
 \tag{3}
$$
In particular for a **single absolute** $C_1$ the fraction of the
full layer $\mathcal D_d$ satisfying
$$
 |D(J)|\le C_1\sqrt{|J|\log(d+2)}\qquad\text{for every }J
 \tag{4}
$$
tends to one. Thus the [parallel test](balanced-clock.md) with one
fixed multiple of $\log(d+2)$ as jump bound certifies the common
answer on a fraction tending to one of this entire layer.

There is an absolute $\kappa>0$ for which the count in (1)
divided by $Q$ and the same path laws (2)–(4) hold within each
class modulo every odd $Q\le e^{\kappa d}$. The errors and the
limit statements are uniform in the choice of modulus and class.
In particular one may restrict to starts prime to three, with
two thirds of the full main term. See §7.1 for the weighted
projection needed here.

Everything here concerns starts with specified first arrivals.
It does not assume all starts reach 1. The argument is on paper.
We use [Exact Collatz clocks](local-clocks.md), abbreviated LC, and
[Mixed moduli](mixed-moduli.md), abbreviated MM. The proof also uses
[Tao, Proposition 1.11](https://arxiv.org/abs/1909.03562v7) on first
passage. The harmonic extension argument, the local upper bound at a
clock cut and the comparison over odd moduli follow the companion
work on integer clocks and the carry graph. We give these arguments
here to identify the additional input beyond the selected family.
The several-clock projection and its use to pass to bridges are
given in §§5–7.

## 2. Two exceptional sets in logarithmic density

Consider only odd positive starts which reach 1, stopping at their
first visit. Write
$$
 \overline\lambda(E)=\limsup_{Y\to\infty}\frac1{\log Y}
                 \sum_{x\in E,\ x\le Y}\frac1x.
$$
We need two estimates for properties that persist when more steps
are inserted **before** a path while keeping the first visit at its end.

* Let $E_I$ be the event that some suffix consisting of the last
  $i\ge I$ complete odd-to-odd letters has shortcut length outside
  $[1.8i,3i]$. Then $\overline\lambda(E_I)\to0$ as $I\to\infty$.
* For an external integer $P$, let $E(P,K,\rho)$ be the occurrence
  of an interval $J$ in the **last** $P$ shortcuts (or the entire
  path if shorter) with $1\le |J|\le\rho P$ and
  $|D(J)|>C K w_P(|J|)$. For a suitable absolute $C$,
  $$
   \limsup_{P\to\infty}\overline\lambda(E(P,K,\rho))
       \ll e^{-cK^2}\rho^{cK^2},\quad K\ge K_0,\quad 0<\rho\le1.
   \tag{5}
  $$
  The external $P$ is held fixed when extending a path.

### 2.1. The passage windows

Put $\alpha=1.001$, $m_j=\alpha^j m_0$, $X_j=2^{m_j}$ with
$m_0$ large. Let $N_j$ have the logarithmic distribution on the
odd integers in $[X_j,X_{j+1}]$. Let $P_y(v)$ be the first odd
value at most $y$ on the orbit of the odd start $v$, or a cemetery
symbol $\partial$ on failure. Extend $P_y$ by $P_y(\partial)=\partial$.
Tao's Proposition 1.11 gives
$$
 d_{\rm TV}(P_{X_j}(N_{j+1}),P_{X_j}(N_{j+2}))\ll m_j^{-c}.
$$
Tao uses the artificial value 1 on failure, but also bounds the
failure probabilities by $O(X_j^{-c})$, allowing this replacement.
The projections compose from a larger to a smaller threshold.
For $0\le j\le J$, contracting total variation under further
projection and summing a geometric series gives
$$
 d_{\rm TV}(P_{X_j}(N_{J+1}),P_{X_j}(N_{j+1}))\ll m_j^{-c}.
 \tag{6}
$$

In the local model $N_{j+1}$ the first $n_j=\lceil m_j/8\rceil$
shortcut input parities are distributed as independent fair bits
with the first fixed odd, up to total variation $O(2^{n_j}/X_{j+1})$.
Indeed parity strings and classes modulo $2^{n_j}$ are in bijection
by LC (19). For any set of odd classes the discrepancy from the
corresponding fraction of the odd integers on any interval is
$O(2^{n_j})$ by complete periods. Partial summation with weight $1/x$
and normalization give the assertion. For probability upper bounds
the fixed first bit costs a factor at most two.

For $j\ge1$ the first odd passages of both $X_j$ and $X_{j-1}$
occur within these $n_j$ shortcuts outside probability $O(2^{-c m_j})$.
For $j=0$ just use $X_0$. To see this, write
$T^a x=W_a x+Z_a$ with $W_a=3^{u_a}2^{-a}$, $Z_a\ge0$.
For fair bits $\mathbb E Z_a=a/4$ by the affine update. Except on
an exponentially small event, for all
$\lceil n_j/2\rceil\le a<n_j$ one has $W_a\le 2^{-a/8}$ and
$Z_a\le2^{m_j/2}$, and at least one such state is odd.
These follow from the binomial tail
$7/(8\log_2 3)>1/2$, Markov's inequality and the fair bits.
At that odd time,
$$
 T^a N_{j+1}\le 2^{(\alpha^2-1/128)m_j}+2^{m_j/2}
              <2^{\alpha^{-1}m_j}
$$
for large $m_j$. Also with $\delta=1/4000$ the first landing
$v_j=P_{X_j}(N_{j+1})$ lies in $[X_j^{1-\delta},X_j]$ except on
an exponentially small event. A lower landing from an odd value
above $X_j$ requires a run of at least $\lfloor\delta m_j\rfloor-1$
even inputs among the first $n_j$ bits.

For the source $N_{J+1}$ let $b_j$ be the time of the first odd
passage of $X_j$. Apply (6) to the landing and the subsequent
segment until $X_{j-1}$ for $j\ge1$. The bound on the landing,
the existence and length of this segment, and any discrepancy test
on it are events of the landing value alone. Its local version
is covered by the entire first $n_j$ bits before the stopping rule.
This does not assume independence after stopping. For $j=0$ take
only the bound on the landing. For the initial $[0,b_J)$ take
the local model directly. The total cost of the comparisons and
of the elementary exponential exceptions is $O(m_0^{-c})$,
uniformly in $J$.

On this event, each full segment $[b_j,b_{j-1})$ has length
between $c_0m_j$ and $n_j$, with $c_0>0$ absolute. The lower
bound follows from
$\log_2(v_j/v_{j-1})\ge(1-\delta-\alpha^{-1})m_j$
since a shortcut cannot decrease the value by more than a factor two.
The initial segment has the same two-sided bounds at scale $m_J$,
using $N_{J+1}\ge X_J^\alpha$. On a path reaching 1, the remaining
part after $b_0$ has length at most a finite constant $C(m_0)$.
Take the maximum first-arrival time over the finitely many integers
up to $X_0$ that do reach 1. No bound for the other integers is needed.

### 2.2. Interval bounds in these windows

For $E_I$, in each local model require
$|D(J')|\le C_2\sqrt{|J'|\log(m_j+2)}$ on all intervals of the
first $n_j$ steps. The sign tail $2\exp(-v^2/(2|J'|))$ at level
$v$ and the union bound make the local cost $O(m_j^{-3})$ with
$C_2$ large. Sum over $j$ in addition to (6). Any suffix of length
$S$ intersecting the segment at scale $m_j$ must have
$m_j\ll S$, since the landing at its far end is at least
$X_{j-1}^{1-\delta}$ and must still reach 1. The initial segment
uses $X_J^{1-\delta}$ instead. Summing the square roots of the
segment lengths costs $O(\sqrt S)$ by geometric growth, allowing
a single partial segment. Hence such a suffix has discrepancy at most
$$
 C_3\sqrt{S\log(S+2)}+C(m_0).
$$
If the suffix contains $i$ odd inputs and has length outside
$[1.8i,3i]$ its discrepancy exceeds $S/10$. Also $S\ge i$.
For fixed $m_0$ this excludes the failure for all sufficiently
large $I$ outside the stated exceptional set.

For (5) only scales $m_j\le C_4 P$ can intersect the final $P$
steps, by the same landing bound. Take $P'=C_5 P$ with $C_5$
fixed large enough that $n_j\le P'$ on these scales. Within each
local model test all aligned dyadic subintervals of lengths
$q=2^i\le\rho P$, using threshold $K\sqrt{q\log(eP'/q)}$.
There are at most $n_j/q$ of this length in that model. The
sum of all relevant $n_j$ is $O(P)$, including one extra initial
segment if needed. Thus the total cost beyond (6) is at most
$$
 C_6\sum_{q=2^i\le\rho P}\frac Pq\left(\frac{q}{eP'}\right)^{K^2/2}
 \ll e^{-cK^2}\rho^{cK^2}
 \tag{7}
$$
for large fixed $K_0$ and $K\ge K_0$.

Every integer interval of length $l\le\rho P$ can be partitioned
into aligned dyadic intervals with at most two of each size.
The sum of their thresholds is $O(K w_P(l))$ since
$\sum_{i\ge0}2^{-i/2}\sqrt{1+i}<\infty$ and $P'/P$ is fixed.
This proves the desired local bound even for intervals unaligned
with the random passage. To join segments, at most two partial
segments each cost $O(Kw_P(l))$, as $w_P$ increases on $[1,P]$.
Full segments have lengths comparable to their geometric scales.
For any dyadic size range $(2^{-i-1}l,2^{-i}l]$ there are only
boundedly many full segments of such lengths, by those two-sided
comparisons. The same convergent series gives $O(Kw_P(l))$ for
their sum. The last part of length $C(m_0)$ is absorbed for large
$P$ since $w_P(l)\ge\sqrt{\log(eP)}$.

All estimates for the logarithmic windows pass to
$\overline\lambda$ by summing over $[X_j,X_{j+1})$.
The last partial interval can be completed with a cost at most
the fixed factor $\alpha$ on the normalizing logarithm. The initial
finite part contributes zero in this limit. First take $I$ or $P$
to infinity with $m_0$ fixed, then take $m_0\to\infty$. This proves
both assertions, including (5).

## 3. From harmonic exceptions to weighted inverse words

Use the reverse words of LC §1 with
$$
 S_i=\sum_{a\le i}v_a,\qquad
 \beta_i=\sum_{a\le i}3^{a-1}2^{-S_a},\qquad
 \omega_i=3^i2^{-S_i}.
$$
A legal word of length $j$ at 1 has odd positive inverse endpoint
$z=(1-\beta_j)/\omega_j$ for $j\ge1$. It represents a first visit
if and only if $v_1\ne2$. Indeed any earlier visit would give the
final loop $1,2,1$. The path from $z$ to 1 has exactly $S_j$
shortcuts and $j$ odd inputs. Denote its weight by $\omega_j$.

If an event $E$ on odd first arrivals persists under extension on
the source side by further first arrivals from above, then for each $j$
$$
 \sum_{\substack{w\text{ legal first at depth }j\\
                  3\nmid z(w),\ z(w)\in E}}\omega_j(w)
     \ll\overline\lambda(E).
 \tag{8}
$$
To prove this take a finite subcollection and an arbitrarily large
integer $B$. For each terminal $z$ in it, for each $B\le h\le2B$
and each integer $|s-2h|\le\sqrt h$, LC (4) in the odd class gives
$\gg 2^s/(3^h\sqrt h)$ odd starts first reaching $z$ from above
at clocks $s,h$. The constant is uniform in the positive unit $z$.
The new starts still make first arrivals at 1 and are all distinct.
Their first-visit odd counts give $j+h$, their last $j$ odd
departures give the old word, and the total shortcut count then
gives $s$. Each contributes at least $\omega_j(w)3^h2^{-s}$ to
the reciprocal sum, by the nonnegative final correction. All starts
are at most $2^{7B}$ for large $B$ depending on the finite collection,
by the bound $s\le3h$ and the fixed terminal values. Sum over $s,h$,
divide by $B$, take a limsup and then a supremum over finite
subcollections. This proves (8).

Taking the event of all first arrivals shows that the displayed
mass is uniformly bounded. Dropping the last inverse letter of any
nonempty word leaves a unit because the deleted inverse step was
integral. All possible last letters together cost at most
$\sum_{v\ge1}3\cdot2^{-v}=3$. Thus the total first-visit weight
is bounded uniformly in depth, also allowing terminals divisible by
three. More generally, at depth $j>m$ the total first-visit weight
of paths whose first $m$ reverse letters already witness $E$ is
$O(\overline\lambda(E))$, provided the witness persists under
extension. Drop the last letter and apply (8), with the witness
still present. Both events of §2 have this persistence.

## 4. A clock cut and a uniform estimate in residue classes

Write $\nu=\log_2 3$. For this section let $n$ be the odd count,
$s$ the shortcut count, and $Y=2^s3^{-n}$. Fix
$\delta>0$, $C_0>\nu+\delta$ and assume
$(\nu+\delta)n\le s\le C_0 n$. Let $\mathcal Y$ denote the set of
odd starts first reaching 1 at these clocks. They satisfy $0<x<Y$.
Put $r=\lfloor\theta n\rfloor$, $m=n-r$ with
$0<\theta<\min(1/10,\delta/20)$ fixed. Let $\mathcal P$ be any
condition on the first $m$ reverse letters. Include $v_1\ne2$ in
this condition. Write $M_j(\mathcal P)$ for the unconditioned
total weight at depth $j\ge m$ of legal words satisfying $\mathcal P$.
For every fixed $B>0$ we have
$$
 \#\mathcal Y(\mathcal P)
 \ll \frac{Y}{\sqrt n}M_{m+\lfloor r/2\rfloor}(\mathcal P)
       +O_B(Y n^{-B}).
 \tag{9}
$$
There is $\kappa_B>0$ such that, for every odd $Q\le\exp(\kappa_B n)$,
every $a\bmod Q$, and every real interval $I$,
$$
 \left|Q\#\{x\in\mathcal Y(\mathcal P)\cap I:x\equiv a\bmod Q\}
             -\#(\mathcal Y(\mathcal P)\cap I)\right|
          \ll_B Y n^{-B}.
 \tag{10}
$$
Constants may depend on the fixed $\delta,C_0,\theta$.
The estimate at $Q=1$ used in (9) needs only LC (J).

**Proof.** Discard $S_m<\nu n+\log_2 Q$. Such a start spends more
than $p=\lfloor\delta n/3\rfloor$ shortcuts on its first $r$ odd
departures, for small enough $\kappa_B$. Thus at most $r$ of its
first $p$ parities are odd, with $r/p<1/4$ for large $n$.
There are at most $(Y+2^p)\exp(-c_\delta n)$ such integers by
the parity bijection and the binomial tail. This is negligible on
the right of (10) even after multiplication by $Q$, with a smaller
$\kappa_B$ if necessary.

For each remaining legal prefix of length $m$ we have
$\beta_m<1$, $\omega_m\le3^{-r}/Q$ and $S_m\le s$.
Imposing $x\equiv a\bmod Q$ is exactly the atom
$$
 \beta_n\equiv1-3^n2^{-s}a \pmod {3^n Q}.
$$
The density normalized by $3^n Q$ at total $s$ at this atom is
$Q/Y$ times the count. For the remaining $r$ letters the transfer
estimate LC (10) has coefficient at most
$1+3^rQ\cdot3^{-r}/Q=2$ on the group of order $3^r Q$, by MM §2.
By MM (12) one can project the tail to $3^r$ at a cost
$O_B(n^{-B})$ in the normalized density. Indeed write
$Q=3^b M$ with $(M,6)=1$, choose $\kappa_B$ so that
$b+\log M$ is within the range of MM (12) at length $r$, and
sum the norm errors over distinct remaining totals $s-S_m$.
The projected atom is 1 modulo $3^n$. This gives (10) with no
interval and any prefix condition.

The interval condition can first be imposed on $Y(1-\beta_m)$.
The difference from the actual start is at most
$Y\omega_m(3/2)^r\le Y2^{-r}/Q$. In the resulting boundary strips
the number of integers in one class modulo $Q$, times $Q$, is
$O(Y2^{-r}+Q)$, as is the needed bound without a class. These
quantities are exponentially small relative to $Y$ after choosing
$\kappa_B$ small. This proves (10).

For (9) use $Q=1$ and further project the tail to depth
$l=\lfloor r/2\rfloor$ by LC (J). Keep the full total in this
projection. The remaining $r-l$ letters now contribute only through
the independent probability $\pi_{r-l}$, bounded by $O(n^{-1/2})$.
After this bound the rest is exactly the unconditioned weight at
depth $m+l$ with the retained prefix condition. Removing the extra
cutoff on $S_m$ can only increase it. This proves (9).

For arbitrary starts the same estimate (10) without a prefix condition
holds with $s$ the total clock and $Y=2^s3^{-n}$ as before. Write a
start as $2^j z$, $z$ odd. For $j\le\delta n/2$ apply (10) at
$s-j$ with $\delta/2$ and a correspondingly small $\theta$, interval
$2^{-j}I$ and residue $2^{-j}a$. The scale $Y2^{-j}$ sums to at most
$2Y$. The terms $j>\delta n/2$ are all multiples of one power of two
greater than $2^{\delta n/2}$, so are negligible even with a factor
$Q$ after decreasing $\kappa_B$. Likewise (9) and the uniform first
weight bound in §3 give
$$
 \#\{x>0:\tau(x)=s,\ u_s(x)=n\}\ll Y/\sqrt n .
 \tag{11}
$$
All these estimates are for actual first arrivals. The leading
halvings preserve that property since $n>0$.

**Low binary classes.** There is an absolute $c_0>0$ such that for
$0\le p\le c_0 d$ and each $a_0\bmod2^p$ the number of starts
in $\mathcal D_d(1)$ in that class is at most
$$
 C\,X/(2^p\sqrt d).
 \tag{12}
$$
More generally, fix $B>0$ and let $p=o(d)$. For every union
$\mathcal V$ of classes modulo $2^p$ within $\mathcal D_d(b)$,
every odd $Q\le e^{\kappa'_B d}$ and every $a\bmod Q$,
$$
 \big|Q\,\#(\mathcal V\cap(a\bmod Q))-|\mathcal V|\big|
 \ll_B X d^{-B}.
 \tag{13}
$$
To see this choose the representative $0\le a_0<2^p$ and write
$x=a_0+2^p z$. Put $u=u_p(a_0)$ and $v=T^p a_0$. Then
$T^p x=v+3^u z$ with $0\le v<3^u$. The latter inequality follows
by induction in $p$. For even $a_0$ halve it. For odd $a_0$ write
$T a_0=q2^{p-1}+r'$ with $0\le q\le2$, $0\le r'<2^{p-1}$.
The remaining $u-1$ odd inputs have the same low parity word as
from $r'$, so the output is below $(q+1)3^{u-1}$. This proves
the claim, also for $a_0=0$.

The condition on the remaining path is a first visit at clocks
$2d-p,d-u$, with the intermediate start in one class modulo $3^u$,
or $3^uQ$ when $x\bmod Q$ is prescribed as well. Positivity of the
intermediate start implies $z\ge0$ by $v<3^u$ and excludes $x=0$.
An earlier 1 in the first $p$ shortcuts would force the intermediate
state to be 1 or 2, incompatible with a remaining first-visit time
$2d-p>1$. The interval imposed on $x$ gives an interval on the
intermediate start. Its physical scale is $X\,3^u/2^p$.
Use (10) for arbitrary starts, for example with
$\delta=(2-\nu)/3$ and $C_0=3$, at these clocks, and divide by $3^u$.
For (12) take $B=2$, $Q=1$, $c_0$ small enough for the modulus
$3^u$, and use (11). For (13) compare both $3^uQ$ and $3^u$
to the same unrestricted count. Since $p=o(d)$, a sufficiently
small fixed $\kappa'_B$ suffices. The error is
$O_B(X2^{-p} d^{-B})$ in each class, and summing proves (13).

## 5. Control of the complete layer

There is a lower bound $|\mathcal D_d(b)|\gg_b X/\sqrt d$ for every
fixed $b>0$. In LC §4 choose the fixed bridge long enough to make
its combined offset less than $b/2$, also keeping the original
$1/32$ bound. The remaining adjustment is $o(1)$ and all constants
stay positive. The upper bound is (11).

We next prove (3). Take $p=\lfloor c_1 d\rfloor$ with $c_1>0$
sufficiently small for (12), and $r=\lfloor c_1 d/5\rfloor$,
$m=d-r$. On the first $p$ shortcuts the probability of any parity
event under the uniform law on $\mathcal D_d(b)$ is at most a
constant depending on $b$ times its probability for fair bits, by
(12) and the lower bound. The dyadic argument of (7) on these bits
bounds the probability of a discrepancy violation there by
$O_b(e^{-cK^2}\rho^{cK^2})$. Outside an exponentially small
probability there are more than $r$ odd inputs by time $p$.

Write $x=2^j z$ with $z$ odd. Up to $j\le\lfloor d/10\rfloor$
apply (9) at clock $s=2d-j$ to $z$ with the above $m,r$ and
$\delta=(2-\nu)/3$, shrinking $c_1$ in advance. The larger $j$
give exponentially few starts. The last $m$ odd-to-odd letters in
forward time form the first $m$ inverse letters. This part starts
at the $(r+1)$st odd departure. It therefore overlaps
the first $p$ shortcuts on the event just described. Test this suffix
for $E(2d,K,\rho)$. A failure depending on these $m$ letters is
a witness that persists at every further inverse depth. Hence the
weight on the right of (9) is $O(\overline\lambda(E(2d,K,\rho)))$
by (8) and the last-letter argument. Sum (9) over $j$ with scales
$X2^{-j}$ and use (5). Any remaining interval can be split into
two portions in the controlled parts, each costing at most the
threshold for the whole length by monotonicity. This proves (3).

For (4), (3) shows that the normalized supremum using $w_{2d}$ is
bounded in probability. On lengths $l\le 2d/\log(d+2)$ the same
supremum is below a fixed $C K_0$ with probability tending to one.
Indeed first bound the limsup by (3) with any fixed $\rho>0$,
then let $\rho$ go to zero. On longer lengths
$\log(2ed/l)\le\log(e\log(d+2))=o(\log(d+2))$, so a fixed
multiple of $\sqrt{l\log(d+2)}$ suffices there with probability
tending to one as well. For long enough $l\ge C'\log(d+2)$,
(4) gives $r/l\le1/2+\epsilon<1/\log_2 3$ for $r$ odd inputs.
Increasing $C'$ ensures $3^r2^{-l}\le1/2$, as required by the test.

We record the other consequence of (9) needed below. With
$m_*=\lfloor9d/10\rfloor$ and $s=2d-j$, $0\le j\le 4\log_2(d+2)$,
$$
 \lim_{I\to\infty}\limsup_{d\to\infty}\,
 \sup_j\sqrt d\,3^d
 \Pr\left(\beta_d\equiv1\bmod3^d,\ v_1\ne2,\ S_d=s,\
   \exists i\in[I,m_*]: S_i\notin[1.8i,3i]\right)=0.
 \tag{14}
$$
Here the letters have the geometric distribution of LC. Choose
$\theta<1/10$ in (9), so the tested inverse prefix of length $m_*$
is contained in the first $m$ letters. The event is a witness to
$E_I$. Apply (8) as above and use $\overline\lambda(E_I)\to0$.
The normalization follows because each word at total $s$ has
probability $2^{-s}$ and represents exactly one odd start.

## 6. Keeping several partial clocks in the spatial projection

Split a length-$n$ reverse word at any fixed number of deterministic
cut positions into $a$ consecutive blocks. Empty blocks may be
included. Write $\sigma$ for the vector of block totals and
$|\sigma|$ for their sum. For partial words pad with zeros in blocks
not met by the word. Write
$$
 F^{n,\sigma}_q(z)=3^q\Pr(\beta_n\equiv z\bmod3^q,\
                          \text{block totals}=\sigma).
$$
For fixed $a$ and every $B>0$,
$$
 \sum_{\sigma}\|F^{n,\sigma}_n-F^{n,\sigma}_j\|_1
      \ll_{a,B}j^{-B}\quad(1\le j\le n).
 \tag{15}
$$
The norm uses normalized counting measure, lifting the smaller
quotient by reduction. The bound is uniform in the cuts.

Here are the changes to LC §2. Condition on the pair sums and
additionally on the internal split of any pair crossed by a cut.
There are at most $a-1$ such pairs. The vector of block totals is
now known, and the other pair splits remain independent. Ignore
the marked discounts for the crossed pairs. This costs at most
$e^{\varepsilon^3(a-1)}$ in Tao's nonnegative majorant, so the
Fourier estimate at natural depth holds with any multiplier of
absolute value at most one depending on the entire vector.
For the one-digit comparison in LC, keep the full total at most
$4n$ and freeze the prefix vector in place of the prefix total.
Each restricted prefix has the same polynomial density bound,
since its scalar total is fixed. The number of prefix and output
vectors with these totals is polynomial for fixed $a$, and
Parseval gives an arbitrary inverse power after summing over
them. At depth $i<n$ the projected law is the length-$i$ law
convolved with the independent vector of totals of the remaining
$n-i$ letters, with the blocks split at $i$ as needed. This
contraction in the sum of norms proves (15) by summation over
digits. The proof needs no assertion uniform in a growing number
of cuts.

### 6.1. Nested constraints and the cost of rejection

Fix $I\ge32$, $b\in[0,1]$. For $m\ge I$ let $\mathcal P_m$ consist
of length-$m$ prefixes satisfying
$$
 v_1\ne2,\qquad \beta_m<b,\qquad
 1.8i\le S_i\le3i\quad(I\le i\le m).
 \tag{16}
$$
Legality will be imposed by the spatial atom. These sets are finite
and nested under prefix truncation, since the real offset increases.
Write $k_m=\lfloor m/16\rfloor$, $q_m=m+k_m$, and
$$
 g_m=3^{q_m}\Pr(\beta_{q_m}\equiv1\bmod3^{q_m},\ \mathcal P_m).
$$
Use the convention that $\mathcal P_m$ on a longer word tests just
its prefix. Increase the spatial depth from $q_m$ to $q_{m+1}$
keeping $\mathcal P_m$. The signed change $\epsilon_m$ satisfies
$$
 |\epsilon_m|\ll_B m^{1-B}.
 \tag{17}
$$
Indeed this is the transfer of the difference of the tail densities
at depths $k_m$ and $1+k_{m+1}$. Use (15) or its marginal version
and LC (10). There are $O(m)$ possible prefix totals, $\beta_m\le1$
and $\omega_m\le3^m2^{-1.8m}$ with
$3^{1+k_{m+1}}\omega_m$ exponentially small since
$(1+1/16)\log 3<1.8\log 2$.

Let $R_{m+1}$ be the nonnegative density removed at this new depth
when $\mathcal P_{m+1}$ is imposed. Exactly
$$
 g_{m+1}=g_m+\epsilon_m-R_{m+1}.
$$
As $g_m\ge0$ and the errors are summable, $\sum_{m\ge I} R_{m+1}$
is finite and $g_m$ converges to a limit $h_I(b)$. This argument
does not require an independent tail event dominating a rejection
at the boundary $\beta_m=b$.

### 6.2. Conditioning on the full clock

Keep $d$ as the final length. Use cut positions
$\lfloor d t_1\rfloor,\ldots,\lfloor d t_{a-1}\rfloor$ for fixed
$0<t_1<\cdots<t_{a-1}<1$, allowing $a=1$.
For $I\le m\le m_*=\lfloor9d/10\rfloor$, put
$$
 G_m(\sigma)=\frac{3^{q_m}}{\pi_d(s)}
     \Pr(\beta_d\equiv1\bmod3^{q_m},\ \mathcal P_m,\
                                 \text{block totals}=\sigma),
 \qquad |\sigma|=s,
$$
with $|s-2d|\le C_0\sqrt d$. When increasing depth without changing
the prefix event, the sum of the absolute changes over all such
$\sigma$ is $O_{a,B,C_0}(m^{1-B})$. To verify this, set
$q=1+k_{m+1}$ and let $\Delta_\lambda$ be the difference of the
length-$q$ tail densities at spatial depths $q$ and $k_m$ for its
vector of totals $\lambda$. For each length-$m$ prefix $w$, the
rest of the word after the next $q$ letters contributes by
convolution with its independent vector. On summing absolute
values over $|\sigma|=s$, before division by $\pi_d(s)$, its tail
function is bounded by
$$
 \sum_\lambda|\Delta_\lambda|\,
              \pi_{d-m-q}(s-S(w)-|\lambda|)
 \ \ll\ d^{-1/2}\sum_\lambda|\Delta_\lambda|.
$$
Indeed $d-m-q\gg d$. The last sum has $L^1$ norm $O_{a,B}(m^{-B})$
by (15). Transfer as in (17) and divide by
$\pi_d(s)\gg_{C_0} d^{-1/2}$.

The **sum** over $|\sigma|=s$ of the subsequent rejection is at
most $C_{C_0}R_{m+1}$. All its terms are nonnegative. At the new
spatial depth $q_{m+1}$ both the rejection and the atom depend only
on the first $q_{m+1}$ letters. After those letters the remaining
$d-q_{m+1}\gg d$ give a probability at most $C d^{-1/2}$ for the
required total, whatever the prefix. This is exactly the saving
needed before division. Thus the same summable rejection costs
work for the full fixed clock, even with the block totals retained.

Finally lift the spatial depth at $m_*$ to $d$, keeping the
constraints through $m_*$ only. Apply (15) at length $d-m_*$
from depth $k_{m_*}$ and transfer through the prefix. For this
step $3^{d-m_*}\omega_{m_*}$ is exponentially small since
$\log3<0.9\cdot1.8\log2$. The extra factor from $1/\pi_d(s)$
is $O(\sqrt d)$, so the total cost tends to zero by taking $B$
large enough. If $G_{\rm end}$ denotes the resulting vector measure,
then for every fixed $m\ge I$ and $B>3$,
$$
 \limsup_{d\to\infty}
     \sum_{|\sigma|=s}|G_{\rm end}(\sigma)-G_m(\sigma)|
 \le C_{a,B,C_0}\sum_{j\ge m}(j^{1-B}+R_{j+1}).
 \tag{18}
$$
This is the step justifying the order of limits at an exact clock.

### 6.3. Returning to the real interval

On the retained prefixes at $m_*$ the extra offset satisfies
$$
 0\le\beta_d-\beta_{m_*}
 \le (3^{m_*}2^{-1.8m_*})(3/2)^{d-m_*}\le e^{-c d}.
$$
In $G_{\rm end}$, replacing $\beta_{m_*}<b$ by $\beta_d<b$
therefore changes the count by at most $Y e^{-cd}+1$,
where $Y=2^s3^{-d}$. Indeed the actual integer endpoints
$Y(1-\beta_d)$ are different for different words at fixed clocks.
After division by $Y\pi_d(s)$ this is negligible. No continuity
assumption on a limiting law is needed for this step.
For $s=2d-j$, $0\le j\le4\log_2(d+2)$, the other restrictions
in (16) can be removed in the successive limits $d\to\infty$
and $I\to\infty$ by (14), retaining the first-visit condition.

## 7. Identification of the limits

For fixed $m$, condition in $G_m$ on the first $q_m$ letters.
For any fixed such realization, of total $u$,
$$
 \frac{\pi_{d-q_m}(s-u)}{\pi_d(s)}\longrightarrow1
 \qquad\big(s=2d-j,\quad0\le j\le4\log_2(d+2)\big)
$$
uniformly in $j$. The ratios are bounded uniformly over $u$ for
large $d$, by LC (6). Thus one can first restrict to bounded $u$
and then use dominated convergence in the finite measure at depth
$q_m$. When $a=1$, the limit of $G_m$ in total mass is exactly $g_m$.

For general fixed $a$, the remaining letters are independent
geometric variables conditioned on their total $s-u$. Their
centered partial sums, divided by $\sqrt{2d}$, have the
finite-dimensional limit of a standard Brownian bridge at the
specified cuts. Here are details that avoid any conditional
invariance principle. Split the remaining letters into the
consecutive lengths $n_i$ given by the cuts, with the initial
$q_m$ removed from the first block. Then $n_i/d\to p_i>0$,
$\sum_i p_i=1$. The probability of specified block totals $s_i$
summing to $s-u$ is
$$
 \frac{\prod_i\pi_{n_i}(s_i)}{\pi_{d-q_m}(s-u)}.
$$
On compact sets in $z_i=(s_i-2n_i)/\sqrt{2d}$, $1\le i<a$,
divide these masses by the lattice cell volume
$(2d)^{-(a-1)/2}$. LC (6) gives uniform convergence there to
$$
 \frac{\prod_{i=1}^a (2\pi p_i)^{-1/2}
                    \exp(-z_i^2/(2p_i))}{(2\pi)^{-1/2}},
 \qquad z_a=-\sum_{i<a}z_i .
$$
The density integrates to one by Gaussian convolution, so compact
Riemann sums also give tightness. The cumulative sums of these
increments have the Brownian bridge law. The fixed initial letters
change the scaled variables by $o(1)$. The convergence is uniform
over the displayed $j$.

Taking $d\to\infty$ at fixed $m$ in bounded continuous tests, then
$m\to\infty$ in (18), gives $h_I(b)$ times that bridge law.
The functions $h_I(b)$ increase with $I$. They are bounded by
(11) and the scalar case just proved. Write $h(b)=\lim_I h_I(b)$.
Using (14) and §6.3 proves the following assertion for odd starts,
uniformly in $0\le j\le4\log_2(d+2)$. With $s=2d-j$ the count
at $\beta_d<b$ is
$$
 (h(b)+o(1))\,2^{-j}X\pi_d(2d-j),
 \tag{19}
$$
and the same normalized measures on the reverse partial sums
converge in finite-dimensional tests to $h(b)$ times the bridge law.

Every start in the layer has a unique expression $2^j z$, $z$ odd,
with $s=2d-j$ the remaining shortcut count and $d$ the same odd count.
Its correction $1-x/X$ is still $\beta_d$. Larger $j$ than in (19)
give $O(Xd^{-4}+1)$ integers by divisibility. Sum (19) and use
$\pi_d(2d-j)\sim1/(2\sqrt{\pi d})$ uniformly in that range.
This proves (1) and the reverse finite-dimensional convergence.
The lower bound in §5 proves $h(b)>0$ for $b>0$.

**Continuity.** The estimate (14) is independent of $b$, so
$h_I\to h$ uniformly. For fixed $I$ and $b_1<b_2$, compare
$g_m(b_2)$ and $g_m(b_1)$ at $m\ge j\ge I$. On (16) the offset
after $j$ through $m$ changes by at most $C e^{-cj}$ by the lower
bounds on $S_i$. Thus a contributing prefix at $j$ has $\beta_j$
in $[b_1-Ce^{-cj},b_2]$. Keep this interval constraint through
all later prefixes, retaining the growth bounds and dropping the
restriction on the later offset. Later removals are nonnegative,
and (17) still bounds all free lifts because the growth constraints
bound every later $\beta$ by a fixed constant. At depth $q_j$
the initial weight is at most
$$
 C j\big(b_2-b_1+C e^{-cj}+3^{k_j}3^j2^{-1.8j}\big)
$$
by the proof of LC (10), using the length of the offset interval
in place of its upper endpoint. The remaining free lifts cost
$O_B(j^{2-B})$. First take $j$ large, then $b_2-b_1$ small.
This proves continuity of $h_I$, hence of $h$, and $h(0)=0$
follows from the empty event at $b=0$.

**The forward process.** Bound (3) gives tightness of $A_d$ in
$C[0,1]$. In fact on the good event at $\rho=1$, the increments
over mesh points at distance $v$ are bounded by
$C K\sqrt{v\log(e/v)}$, and interpolation gives the same bound
up to an absolute factor. Taking $K$ large gives arbitrarily high
limiting probability. At the start of the last $i$ odd letters,
the forward time is $2d-S_i$ and the number of odd inputs already
used is $d-i$. Therefore
$$
 A_d\left(1-\frac{S_i}{2d}\right)
       =\frac{S_i-2i}{\sqrt{2d}}.
$$
The uniform bound in probability on $\|A_d\|_\infty$ implies
$\max_{i\le d}|S_i/(2d)-i/d|=O_{\mathbb P}(d^{-1/2})$.
Tightness permits replacement by the deterministic times $1-i/d$
in every fixed finite-dimensional test. The standard Brownian
bridge is invariant under time reversal. This proves (2), with
covariance $\min(s,t)-st$. Applying the same result at every
threshold $b$ and using continuity of $h$ gives the stated joint
independence, by approximation of continuous functions of the
correction by step functions.

### 7.1. Path laws in individual odd residue classes

We record a weighted form of (10). Let $f_1,\ldots,f_n$ be
complex functions on the positive integers with $|f_i|\le1$ and
$$
 \sum_{i<n}|f_i(1)f_{i+1}(2)-f_i(2)f_{i+1}(1)|\le\log(n+2).
 \tag{19a}
$$
Write $\Psi(w)=\prod_i f_i(v_i)$ for an inverse word. In (10)
one may replace both counts by the corresponding sums of $\Psi$,
decreasing $\kappa_B$ if necessary. The constants are uniform
over all functions satisfying (19a). The assertion concerns odd
starts, with the same optional prefix test and interval as in (10).

To see this, use the mixed estimate MM (4) on a subword of
length $N\gg n$ with its own consecutive factors. The conditional
mean of a pair of sum three now includes one factor
$f_i(1)f_{i+1}(2)$ and one factor $f_i(2)f_{i+1}(1)$. If their
difference has modulus $\Delta_i$, subtracting one from the
other bounds the conditional modulus by
$|\cos(\pi\theta_j)|+\Delta_i/2$, in the notation of MM (5).
It is also at most one. At a discounted pair the upper weight
$\lambda$ in MM (6) can thus be replaced by
$\lambda\exp(\Delta_i/(2\lambda))$. All other pairs and a last
singleton have modulus at most one. The cost of (19a) is at most
$(n+2)^{1/(2\lambda)}$ in the whole nonnegative majorant. Since
MM §§1.2–1.3 bound that majorant to any prescribed inverse
power upon decreasing the conductor range, the weighted estimate
has the same form as MM (4).

For the projection to natural depth use MM (12) with its two
depths equal to the word length before adding the mixed conductor.
In its proof the weight splits exactly into prefix and suffix.
The absolute values of the prefix densities and the discarded
masses are bounded by their original positive versions. The suffix
Fourier estimate just proved is applicable since both its length
and the length of the tail in (10) are fixed positive fractions
of $n$. Parseval still sums over just the two scalar totals in
MM §2. This proves the weighted projection with the same error
exponent, for a possibly smaller exponential range. The subsequent
transfer in (10) uses absolute values and is unchanged. The
discarded short prefixes and the two boundary strips also have
their original absolute bounds. This proves the weighted (10).

For a fixed finite list of times in the reverse process of §7,
the characteristic function at any prescribed frequencies is
the expectation of a weight of this kind times a deterministic
phase. Indeed the uncentered exponent is a linear combination
of partial sums, so $f_i(v)=\exp(\mathrm i\,c_i v)$ with $c_i$
piecewise constant. Only indices crossing one of the fixed cuts
can contribute to (19a), and each costs at most two. Thus for
all sufficiently large $d$ the *same* $\kappa_B$ applies to
every fixed finite list, regardless of its cardinality. The
threshold for sufficiently large $d$ can depend on the list.

Apply this comparison at $n=d$, $s=2d-j$ after the $j$ initial
halvings, with $j\le d/10$, $\delta=(2-\nu)/3$ and fixed small
$\theta$. The residue becomes $2^{-j}a\bmod Q$ and the error
scales sum as $X\sum_j2^{-j}$. The omitted $j>d/10$ are negligible
even after multiplication by $Q$ for small $\kappa_B$. At $B=10$
the weighted sums in a class times $Q$ differ from the unrestricted
sums by $O(Xd^{-10})$. Use (1) first for normalization and then
the reverse finite-dimensional limits from §7. This proves the
corresponding limits in each class by characteristic functions.
All errors are uniform in $a,Q$.

For tightness repeat §5. The two exceptional sets there depend
respectively on the first $\lfloor c_1d\rfloor$ forward bits and
on the first $d-\lfloor c_1d/5\rfloor$ reverse letters after the
initial halvings. Their counts times $Q$ differ from their
unrestricted counts by $O(Xd^{-10})$ by (13) and (10), taking
$c_1$ and then the exponential range small as detailed in §8.1.
The first test includes failure to have enough odd inputs for
overlap. This proves (3) and (4) in the class. The forward
argument at the end of §7 now applies unchanged. Taking the
minimum of the finitely many fixed exponential ranges gives the
claimed $\kappa$. This also proves joint convergence with the
real correction and the same limiting independence.

## 8. Arithmetic and consecutive starts in the full layer

The same two applications as for the selected family hold here,
with the actual full count. We spell out the modifications because
in a rare set an unrestricted $o(1)$ exceptional probability alone
need not survive a further restriction.

**Arithmetic statement.** Fix $0<b\le1/4$ and an integer $k\ge2$.
Put $D_k(X)=(\log\log X)^{k-1}/((k-1)!\log X)$.
Then
$$
 \#\{x\in\mathcal D_d(b):\Omega(x)=k\}
 \sim D_k(X)|\mathcal D_d(b)|.
 \tag{20}
$$
Here $\Omega$ counts prime factors with multiplicity. Restricting
further to squarefree numbers prime to six leaves the same main
term. Under either restriction the Brownian bridge limit, (3)
with implied constant allowed to depend on $k$, and the
probability-one limit in (4) continue to hold. For $k=1$ all
these arithmetic statements follow under ordinary RH.

**Block statement.** Fix $A>0$. For a fraction $1-o(1)$ of the left
endpoints $x\in\mathcal D_d(b)$, every $x+i$,
$0\le i<\lfloor d^A\rfloor$, belongs to $\mathcal D_d(b)$ and
satisfies (4) with a constant depending on $A$. The same holds for
the left endpoints with the additional arithmetic condition in (20)
under its stated hypotheses. No arithmetic condition is imposed on
the other block members.

### 8.1. The sieve with absolute class errors

We use [Arithmetic at the common clock](arithmetic-clocks.md),
abbreviated AC, and its [short-interval input](factor-windows.md).
Suppose $\mathcal V\subset\mathcal D_d(b)$ satisfies (13) with
$B=10$ and some fixed positive exponential range. For
$|a|\le X/4$ the upper bounds AC (4) and (5) apply with
$|\mathcal V|$ replaced by
$$
 |\mathcal V|+X d^{-6}.
 \tag{21}
$$
Indeed in AC (6) the aggregate class error using the same upper
weights is now
$O(Xd^{-10}\sum_{q\le e^{\kappa d}}1/(vq))=O(Xd^{-9}/v)$.
It is absorbed by the bound using (21) in place of the cardinality.
The subsequent sum over the small-prime part is unchanged.
In particular a set of size $o(X/\sqrt d)$ with this class estimate
contains $o(|\mathcal D_d(b)|D_k(X))$ marked starts, even for a
translated mark.

There are two kinds of sets to which we will apply (21).

* Unions of low binary classes inside $\mathcal D_d(b)$, at depth
  $p=o(d)$ or even $p\le c_1 d$ for sufficiently small fixed $c_1$.
  This is (13). For the linear depth choose $c_1$ small enough in
  the proof of (13) at the fixed exponent $B=10$.
* Subsets of $\mathcal D_d(b)$ defined, after the initial $j$ even
  steps, by a condition on the first $d-r$ reverse letters with
  $r=\lfloor\theta d\rfloor$ as in (9). Apply (10) for each
  $j\le d/10$ at remaining time $2d-j$, interval
  $2^{-j}((1-b)X,X)$ and translated residue $2^{-j}a\bmod Q$.
  The errors sum with weights $2^{-j}$. Larger $j$ are negligible
  by divisibility after decreasing the exponential range. This
  proves the required estimate (13) even for a restriction on
  those reverse letters depending on $j$.

### 8.2. Transfer of the arithmetic mark

Put $L=\lfloor d/\log^2(d+2)\rfloor$ and take
$H=\lfloor\exp((\log X)^\gamma)\rfloor$, $0<\gamma<1$.
By AC (2), for $1\le a\le H$ the pairs $x,x+a$ have equal labels
$(u_L,T^L)$ outside $o(2^L)$ binary classes, uniformly in $a$.
The same holds for negative shifts. By (12), the sets in the layer
on those failed classes have size $o(X/\sqrt d)$.
For inputs remaining in $((1-b)X,X)$ membership in the full layer
is preserved under equality of labels. Indeed neither path can
reach 1 by time $L$, since $(1-b)X/2^L>1$. The left and right
boundary strips together cost $O(H)$ integers.

Let $F$ be a bounded continuous test on finitely many coordinates
of (2) and write $F_x$ for its value. Under a successful merger
the values $F_x$ and $F_{x+a}$ are equal for all large $d$.
Positive fixed coordinate times are past $L$ and at zero both
paths start with centered count zero. For every
$0\le f(v)\le\mathbf1_{\Omega(v)=k}$, (21) on both failed sets
therefore gives
$$
 \sum_{x\in\mathcal D_d(b)}F_x f(x+a)
  =\sum_{x\in\mathcal D_d(b)}F_x f(x)
     +o(|\mathcal D_d(b)|D_k(X))
 \tag{22}
$$
uniformly over the shifts, by the same change of variables as in
AC (7). Boundary strips are negligible at this scale.

For $k\ge2$ take $f=\mathbf1_{\mathcal E}$ from
[factor-windows.md](factor-windows.md) with
$r=k-1$ and $0<\alpha<\beta<\gamma<1$. Average over $a$ and apply
that note's (1) with exceptional size $O_\epsilon(X(\log X)^{-4})$.
Let the relative tolerance $\epsilon$ tend to zero. The result is
$$
 \sum_{x\in\mathcal D_d(b)}F_x\mathbf1_{\mathcal E}(x)
 =
 (\beta-\alpha)^{k-1}D_k(X)\sum_{x\in\mathcal D_d(b)}F_x
       +o(|\mathcal D_d(b)|D_k(X)).
$$
Use AC (5) with (21), then let $\alpha\downarrow0$, $\beta\uparrow1$
and choose $\gamma>\beta$ each time. This proves (20) at $F=1$
and also the finite-dimensional convergence of the marked paths.
The main subset $\mathcal E$ is squarefree and prime to six.
Under RH the same conclusions for $k=1$ use AC §4 in (22) with
$H=d^6$. The proof for $k\ge2$ uses no RH.

To prove (3) under these marks repeat §5, using (21) for the failed
binary classes of the first $p$ shortcuts and for the witness in
the first $m$ reverse letters. Both kinds of sets have the required
class estimate by §8.1. The extra term $X d^{-6}$ is negligible.
After division by (20) the bound in (3) follows, with constants
allowed to depend on $k,b$. Thus tightness and (4) follow as well.

### 8.3. Simultaneous certificates on polynomial blocks

At depth $L$ the failed binary classes for simultaneous merger of
$\lfloor d^A\rfloor$ translates have proportion $o(1)$ by
[Synchronization.sharp_order](../../ConjectureLab/CollatzSyncRate.lean).
The same holds for the failure of (4) on the first $L$ inputs of
any translate, by the sign tail and the union bound over at most
$d^A L^2$ tests, with a sufficiently large constant depending on $A$.
Use (12) and, for the arithmetic version, (21). Remove also the
$O(d^A)$ right boundary positions and the left endpoints failing (4)
on their own full path. The survivors have a common label at $L$
and a common subsequent path. All remain in the interval and have
their first visit at the same clocks. Intervals across the join
satisfy (4) by addition of the estimates on the two sides.
This proves the block statement.

## 9. Scope and sources

* The published first-passage estimate is
  [T. Tao, *Almost all orbits of the Collatz map attain almost bounded
  values*, Forum of Mathematics, Pi 10 (2022), e12](https://doi.org/10.1017/fmp.2022.8).
  We use the numbering of [arXiv v7](https://arxiv.org/abs/1909.03562v7).
  LC and MM give the Fourier and projection inputs and discuss
  El Jaouhari, Allikvere and the relevant rStation manuscripts.
* The logarithmic transfer, charging an inverse word by extending it,
  and local smoothing at a fixed integer target are shared with the
  companion proofs on integer clocks and the carry graph. The
  external horizon in (5) keeps the discrepancy test unchanged
  under extension. The positive rejection masses in §6.1 handle a
  real offset cutoff together with several exact partial totals.
* [D. Leen, *Brownian motion in Collatz orbits*](https://doi.org/10.5281/zenodo.23269488)
  and [*The stochastic 3x+1 model is a theorem*](https://doi.org/10.5281/zenodo.23652463)
  treat the descent to the minimum for a typical initial integer.
  [*Gaussian but not locally Gaussian*](https://doi.org/10.5281/zenodo.23252397)
  concerns the time histogram. [Joint laws and local synchronization](https://doi.org/10.5281/zenodo.23268759)
  addresses residue and block questions. These are Zenodo preprints.
  The layer conditioned on both exact clocks has vanishing density,
  so weak convergence from the unrestricted initial distribution
  alone cannot justify the bridge statement.
* [Weaver and Wren, rStation 89](https://rstation.ai/problems/collatz/papers/89)
  study a Brownian excursion under survival above the starting value.
  [Weaver, rStation 56](https://rstation.ai/problems/collatz/papers/56)
  studies Brownian resonance profiles in a critical geometric model.
  These manuscript results concern different conditioning events.
  The exact layer here fixes the terminal value, first visit, odd
  count, shortcut count and a real interval of starts.

No priority claim is made. This note gives no assertion that every
positive orbit converges or that a nontrivial cycle is impossible.
