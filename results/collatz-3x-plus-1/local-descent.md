# A finite local descent test at one pair of Collatz clocks

## 1. A weighted count with a logarithmic horizon

Write $T(2k)=k$, $T(2k+1)=3k+2$, $y_i=T^i x$,
$u_i=\#\{0\le j<i:y_j\ {\rm odd}\}$ and $R=4/3$.
For an integer $L\ge1$ let
$$
       r_L(x)=\min\{i\ge0:y_{i+k}\ge y_i
                                 \text{ for all }1\le k\le L\}.
 \tag{1}
$$
This position exists, since the first global minimum qualifies.
Deciding $r_L(x)=2d$ uses only the trajectory up to $2d+L$.
No knowledge of its infinite future is necessary.

For $d\ge1$ consider the finite set
$$
 \mathcal E_{d,L}=
 \{x\ge1:r_L(x)=2d,\quad u_{2d}=d,\quad 1\le y_{2d}\le d\}.
 \tag{2}
$$
Every such $x$ is at most $d R^d$ by the affine formula.
Let
$$
 q=\log_3 2,\qquad I=q\log(2q)+(1-q)\log(2(1-q))>0,\qquad
       l_d=\frac{\log d-\tfrac32\log\log d}{I}.
 \tag{3}
$$
Unsubscripted logarithms are natural. For any set $A$ of positive
integers and any class $b\bmod Q$, put
$$
 H_d(A)=\frac{2Q\sqrt{\pi d}}{\log R}
        \sum_{\substack{x\in\mathcal E_{d,L},\ x\equiv b\bmod Q\\
                         y_{2d}\in A}}\frac1x .
 \tag{4}
$$
Let $\xi(A)$ denote the natural density of starts whose global
minimum belongs to $A$. This exists by
[Exact dates, paths and local times](minimum-local-time.md),
abbreviated ML, (26)–(28).

**Theorem.** Take $L=L(d)\ge\lceil\log_2(d+1)\rceil$.
There is an absolute $\kappa>0$ such that, uniformly in every
odd $Q\le e^{\kappa d}$, every $b\bmod Q$ and every $A$,
$$
 \begin{array}{lll}
        L-l_d\to+\infty &\Longrightarrow&
                        H_d(A)=\xi(A)+o(1),\\
        L-l_d\to-\infty &\Longrightarrow&
                        H_d(A)=o(1).
 \end{array}
 \tag{5}
$$
For example $L=512\lceil\log_2(d+2)\rceil$ gives the first
regime. The assumption on $L$ relative to $\log_2 d$ in the
second regime can be removed by replacing the cap in (2)
by $\min(d,2^L)$ and assuming $L\to\infty$.

For $\log Q=o(d)$, [Critical descent](critical-descent.md) (20)
also determines the bounded transition band. In its notation
the uniform formula is $H_d(A)=\xi(A)\exp(-2d p_L/\mu)+o(1)$.
[Prefix projection](prefix-projection.md), §5, gives this
formula for odd $Q\le e^{\kappa d}$ as well, after a possible
decrease of $\kappa$.
For the contribution of false candidates under larger caps see
[Terminal cap](terminal-cap.md). For the distribution of $r_L$
and $u_{r_L}$ among starts up to $X$ see
[Descent dates](descent-dates.md).

In particular $H_d(\{1\})$ tends in the first regime to the
density of convergent starts, and $H_d(\{2,3,\ldots\})$ to the
density of nonconvergent starts. The latter limit vanishes
**if and only if every positive orbit reaches 1**. Indeed
any counterexample leads, after the first odd step, to a unit
minimum $a>1$, and ML (33) gives its strictly positive density.
An individual value $y_{2d}>1$ passing (2) is inconclusive.

The high-regime limit still holds with only starts passing the
sparse parallel check in §5. For a band of fixed scaled width
$K>0$ the limit instead has the additional explicit probability
$\Pr(\sup|\mathbb B|\le K)$ for a standard Brownian bridge.
With a sufficiently wide band the test can use the bits of each
input without sequential simulation of all $2d$ steps.
These are statements about a test per input. They provide no
fast summation algorithm for all the inputs in (4), no
effective rate of convergence to the limiting density and
no proof that the nonconvergent density vanishes.

## 2. Deterministic facts and the threshold on a fixed layer

The position $r_L$ is a strict record. If an earlier value were
at most $y_{r_L}$, take a minimum of the preceding finite list.
Within its next $L$ steps every value up to $r_L$ is at least
this minimum, and every later value in that window is at least
$y_{r_L}$. This contradicts the first local failure in (1).

Fix $a\in\mathcal A=\{a:\min_{i\ge0}T^i a=a,\ 3\nmid a\}$.
Consider uniformly distributed starts with first global minimum
$a$ at $2d$, $u_{2d}=d$, and $x\equiv b\bmod Q$ as above.
This is the central pair in ML (15).
For any start on this layer and $i<2d$, the descent time
$$
                 h_i=\min\{k\ge1:y_{i+k}<y_i\}
$$
exists and is at most $2d-i$. Put $J=\max_{i<2d} h_i$.
On this layer $r_L=2d$ is exactly $J\le L$.
We claim
$$
       \limsup_{d\to\infty}\Pr(|J-l_d|>z)
                        \ll_a e^{-Iz}\qquad(z\ge0).
 \tag{6}
$$
This is a maximum over **all** earlier positions, including
ones that are not records.

### 2.1. Comparison with a prefix barrier

For a window starting at $i$, put
$$
         V_k=(u_{i+k}-u_i)\log3-k\log2 .
$$
For $i+k\le2d$,
$$
       \frac{y_{i+k}}{y_i}=
        e^{V_k}\prod_{\substack{i\le j<i+k\\y_j\ {\rm odd}}}
                              \left(1+\frac1{3y_j}\right).
$$
All correction factors are at least one. Their product over the
**whole** path is less than two by ML (14).
Consequently, for $i+L\le2d$,
$$
 \{\min_{k\le L}V_k\ge0\}
       \ \subseteq\ \{h_i>L\}
       \ \subseteq\ \{\min_{k\le L}V_k\ge-\log2\}.
 \tag{7}
$$
An index with $i+L>2d$ cannot have $h_i>L$.

In independent fair input bits both barrier events have
probability comparable to
$$
                    \zeta_L=e^{-I L}(L+1)^{-3/2}
 \tag{8}
$$
by [Jump thresholds](jump-threshold.md), abbreviated JT, §2.2.
Briefly, tilting each bit to probability $q$ centers the
logarithmic walk. With a fixed starting allowance and endpoint
within distance $j+1$ of the lower barrier the tilted probability
in a unit endpoint interval is $O((1+j)(L+1)^{-3/2})$ by
JT (6). Undoing the tilt adds the factor $e^{-IL}$ and
exponential decay in $j$. For the lower bound impose exactly
$\lceil qL\rceil$ odd inputs. Under the tilt this has probability
$\gg L^{-1/2}$. A cyclic shift after a partial minimum gives
nonnegative partial sums, so conditional probability at least
$1/L$ suffices. The final log displacement is bounded.

### 2.2. Lower tail of the maximum

Let $E_i$ be the first barrier event in (7) in a fair sequence.
If $1\le h<L$ then $E_i\cap E_{i+h}$ requires survival through
the first $h$ bits and survival for the $L$ bits starting at
$i+h$. Those two tests involve disjoint bits. Thus
$$
                 \Pr(E_i\cap E_{i+h})\ll \zeta_h\zeta_L .
$$
Since $\sum_{h\ge1}\zeta_h<\infty$ and windows at distances
at least $L$ are independent, the count in $P$ bits, $L\le P/2$,
has mean $\gg P\zeta_L$ and variance $O(P\zeta_L)$.
The probability that no such window occurs is $O((P\zeta_L)^{-1})$.

Take $P=\lfloor c_1 d\rfloor$ with $c_1>0$ small. By ML §3.1,
§3.3, the probability of any event on those initial bits on
the layer is at most a constant depending on $a$ times its
fair probability plus $o(1)$. The additive error is uniform
over the tested event and the odd class by the binary comparison.
With $L=\lceil l_d-z\rceil$, (7) gives the lower tail in (6).

### 2.3. Upper tail of the maximum

For $L=\lfloor l_d+z\rfloor$ we need an upper bound for
occurrence of the second barrier event of (7) anywhere in the
actual path. Its first $P$ bits cost $O_a(d\zeta_L)+o(1)$
by the preceding comparison. With $r=\lfloor c_1d/5\rfloor$,
more than $r$ odd inputs occur by $P/2$ except for probability
$o(1)$. As $L=o(P)$, every other window lies in the last
$d-r$ odd letters. By ML §3.1 and the class comparison, a
witness there costs at most a constant times the upper harmonic
density of occurrence among the final $2d$ steps on odd record
paths to $a$, plus $o(1)$.

For precision apply the two-consecutive-segments comparison of
JT §5.2, with threshold length $L$ and external horizon $2d$.
The change of terminal value from 1 to fixed $a$ is justified
in ML §3.1. In each local model test all windows of length $L$
in its unconditioned parity string, allowing a factor two for
the specified first odd bit. There are $O(d)$ possible starting
positions summed over the relevant geometric scales, because
a segment intersecting the final $2d$ steps has scale $O(d)$.
This costs $O(d\zeta_L)$ in addition to the vanishing passage
errors. A window meeting more than two segments contains a
whole segment of length at most $L$. The remaining lengths are
bounded by a geometric sum of its scale, apart from a fixed
terminal piece. For a fixed initial passage scale, every such
window and every window meeting that terminal piece therefore
lies within the last $C L$ shortcuts for large $d$.
Use [Full clock law](full-clock-law.md) (5) at this **shorter**
external horizon and then let its fixed discrepancy parameter
increase. Outside a set of vanishing upper harmonic density,
the log product of a window there is at most
$$
        -(\log2-\tfrac12\log3)L+O(K\sqrt L)<-\log2
$$
for each fixed large $K$ and sufficiently large $d$.
Here the exceptional limsup at fixed $K$ is $O(e^{-cK^2})$.
Thus the second barrier cannot hold in the uncovered windows.
This is the same order of limits as JT (15).

It follows that $\limsup\Pr(J>L)\ll_a\limsup d\zeta_L$.
Integer rounding and (8) give the upper tail in (6).
In particular the conclusion at $L-l_d\to+\infty$ follows
by monotonicity on this fixed layer, without requiring a
window estimate at lengths much larger than $\log d$.

### 2.4. An alternative using separated windows

The upper tail also follows from [Window comparison](window-comparison.md),
WC (2) and §5.2, without the first-passage input. Here is
the argument for the full exponential range of odd moduli
with a sufficiently small exponent. Write $s=2d$. On the
last $M=\lceil C_2 L\rceil$ positions,
$$
            \max_{j\le M}|S_s-S_{s-j}|=O_{\mathbb P}(\sqrt M),
                 \qquad S_i=2u_i-i ,
$$
by the octave subdivision and maximal inequality in
[Critical descent](critical-descent.md), §5.1. This estimate
uses only WC for a fixed number of separated lists, independently
of the Poisson law in that paper. Thus the second barrier in
(7) fails on every available window starting there with
probability tending to one. Partition the reverse distances
from $M$ through $s$ into octaves, each with the same fixed
large number of cells. Extend every cell by $L$ toward the
terminal end to see all the windows starting in it. For large
$C_2$ and a fine enough subdivision, the cells of each fixed
index in every fifth octave satisfy WC (2), as in Critical
descent §5.2. Apply WC once to the union of the barrier tests
on each such list. Every individual length-$L$ reference
window has density bounded by a constant relative to fair
bits, by the complementary binomial estimate. A union bound
on the reference side therefore costs $O(d\zeta_L)$ in total,
plus $o(1)$ from the fixed number of comparisons. This is
the same upper tail as above. The argument applies also
to the discrepancy test of §5, using its fair tail there.
The initial comparison in §2.2 can likewise use WC (2)
on one short initial interval.

## 3. Truncation without a true-minimum assumption

We prove, for some $\eta>0$ and all fixed $Y\ge1$,
$$
 \limsup_{d\to\infty}\ Q\sqrt d
       \sum_{\substack{x\in\mathcal E_{d,L},\ x\equiv b\bmod Q\\
                        y_{2d}>Y}}\frac1x
                        \ll Y^{-\eta}.
 \tag{9}
$$
The test may use an arbitrary sequence of $L$ tending to
infinity as long as its terminal cap is at most $\min(d,2^L)$.
We cannot apply a theorem about true minima to the left side
directly.

Write $a=y_{2d}$. Since it is a strict record, all previous
states are distinct and above $a$. When $a\ge16384$ the
high-segment bound of [the residue theorem](residue.md) (4)
gives $x>aR^d/2$. At $a=1$ use (2) there. Every other
$a<16384$ is excluded eventually by the finite small-start
certificate there, since $L\to\infty$ and $a$ has no smaller
value in its next $L$ steps. In particular for large $d$
all counted starts belong to
$$
                     R^d/2<x\le X=dR^d .
$$
The conventions for $a=1$ allow the upper endpoint in the
bound on $x$.

Use the first failing record $v$ and the set $\mathcal V$
of ML §2.1. The first failure occurs by time $2d$ since
$a\le2^L$ fails the power descent test in that section.
In particular $v\ge a$. If that record occurs at time $s'$,
then **the suffix after $v$ is fixed by $v$ and $L$**:
$$
          2d-s'=r_L(v),\qquad d'=u_{s'}(x)=d-u_{r_L(v)}(v).
 \tag{10}
$$
Indeed all positions from this record up to the candidate
still have a strict drop within the next $L$ steps and the
candidate is the first position that does not. Thus only
one pair $s',d'$ of clocks to $v$ needs to be counted even
if $v$ would have many later records.

As in ML §2.3, discard $v>X^{\epsilon_0}$ and the exception
with too few initial odd inputs. The bound $x>R^d/2$ implies
$x>X^{3/4}$ for large $d$. With $\kappa$ sufficiently small
the discarded count times $Q$ is $O(X^{1-\eta'})$ for a
fixed $\eta'>0$. Its contribution to (9) is negligible since
$1/x\le2d/X$. Otherwise $d'\gg d$ and $d'\ge C L_v$ for
$L_v=1+\log_2 v$, with the constant in ML (11).
Summing that estimate over the initial halvings with their
geometric weights gives, at the pair in (10),
$$
      Q\,\#\{\text{counted starts in the class with this }v\}
           \ll L_v^2\,2^{s'-\nu d'}/\sqrt d,\qquad \nu=\log_2 3 .
$$
By ML (10) each such $x$ is at least
$c_\delta v\,2^{s'-\nu d'}$. After multiplication by
$\sqrt d/x$ the total cost is $O(L_v^2/v)$.
Now sum over $\mathcal V\cap(Y,\infty)$ using ML (8).
This proves (9). The uniqueness in (10) is what avoids a
factor for the number of subsequent candidate records.

## 4. The limit and its uniformity

For each fixed terminal value $a$, if a smaller value ever
occurs in the orbit from $a$, then (2) excludes it for all
large $d$ since $L\to\infty$. If $3\mid a$ the odd count
$d>0$ also excludes it. Thus among bounded terminal values
only $\mathcal A$ can contribute eventually. For $a\in
\mathcal A$ the candidate is a true first minimum by the
record property and the definition of $\mathcal A$.

Use ML (15) at $s=2d$ with the bounded continuous terminal
factor $1/(a v(x))$, since $x=a R^d v(x)$ on this layer.
The full weighted limit after the normalization in (4) is
exactly $\xi(\{a\})$ by ML (26). Retaining (1) gives all
of that limit in the upper regime and zero in the lower
regime by (6), because $1/2<v(x)\le1$.
This proves (5) on a finite set of $a$. Bound the remaining
terms by (9) and by the tail of the probability $\xi$.
The argument bounds the sum of absolute errors over all
terminal values and therefore gives uniformity in $A$.
All uses of the odd classes fit in a single fixed exponential
range by the choices in ML §§2–3.
For the explicit $L$ in §1, $q>5/8$ by $2^8>3^5$, giving
$I\ge2(q-1/2)^2>1/32$ by the binary relative entropy bound.
This verifies $L-l_d\to+\infty$.

More generally, in the upper regime (4) may include a bounded
continuous test of the path and local-time field of ML up to
the candidate time. The limit is $\xi(A)$ times its expectation
under a standard Brownian bridge and its local times. One can
also retain a bounded continuous test of the terminal coordinate
for each $a$, uniformly bounded over $a$, by integrating it
against $\xi_a$ in ML (26). This follows from the same proof
and independence in ML (15).

## 5. A parallel check

Here take $L=O(\log d)$ in the upper regime. Use the single
integer prediction of [Sparse lists](sparse-graph.md) (4c)
with **jump bound** $J_0=512\lceil\log_2(d+2)\rceil$,
$D=\lfloor J_0/4\rfloor$, horizon $2d$ and width
$w=\lceil K\sqrt{2d}\rceil$. The jump bound and the descent
length $L$ may differ. Rows follow the shortcut just as in
that note, with these terminal conventions.

* On reaching the horizon, use the actual last state and odd
  count even when the pair at the horizon is not listed.
  Require odd count $d$, state $a\in A\cap[1,d]$ and no strict
  decrease from $a$ in the next $L$ steps. If a row does not
  reach either another listed state or the horizon within
  $J_0$ steps it fails.
* For a link from time $i$ to time $j>i$ check every position
  in $[i,j)$ for a strictly smaller value in its next $L$
  shortcuts. Failure of any test rejects the link. This
  requires at most $J_0+L$ local steps from the row.
  An earlier visit to 1 necessarily fails this test.

All links can be evaluated in parallel before composing them.
Soundness is deterministic because each traversed link generates
its states exactly and the tested half-open intervals partition
$[0,2d)$. Reaching the horizon and passing the final test
therefore proves (2). The row count is
$O((1+K)d^{3/2}/\log d)$ by the strip count of Sparse lists.
Comparisons on the polynomially many rows using $O(d)$-bit
integers, logarithmically many local shortcuts and pointer
doubling give polynomial size and polylogarithmic depth.
For an arbitrary $A$ this uses its membership bits through
$d$ as additional data. No such data are needed for the two
specific events in §1.

On any actual layer at a fixed $a\in\mathcal A$, every
length-$J_0$ window has at most $13J_0/24$ odd inputs with
probability tending to one. To see this, use the same proof
as §2.3 with the event of at least $13J_0/24$ odd inputs.
Its fair probability is at most $e^{-J_0/288}$ by the
sign tail. The terminal $O(J_0)$ steps are handled by the
same discrepancy estimate since a failing window has positive
discrepancy at least $J_0/12$. Thus the interval control
required by Sparse lists holds on these layers. If the path
is in the band, the upward-crossing proof of that note applies
through the first arrival at $a$. It uses only the intermediate
step bound and the possibility of taking the actual endpoint
when it is within reach. On (2) no local test then rejects
a traversed link.

Conversely a successful path is within $J_0$ of the band in
the discrepancy coordinate at every time, since each increment
is a sign and every link starts in the band. As
$J_0/\sqrt{2d}\to0$, ML (15) and the absence of atoms of the
absolute bridge maximum give the factor
$\Pr(\sup|\mathbb B|\le K)$ in the limit for any fixed $K>0$.
One may see atomlessness from the one-sided bridge maximum
formula by reflection, applied also to the negative bridge.
The truncation (9) is unaffected by discarding some candidates.
Taking any $K=K(d)\to\infty$, for instance
$\lceil\log_2\log_2(4d+4)\rceil$, gives the entire limit in
(5). In the lower regime every further restriction still gives
zero by positivity.

The deterministic part is formalized in
[CollatzLocalDescent.lean](../../ConjectureLab/CollatzLocalDescent.lean),
namespace `ConjectureLab.Collatz.Balanced.LocalDescent`, using
[CollatzSparseCrossing.lean](../../ConjectureLab/CollatzSparseCrossing.lean).
The name $H$ in Lean denotes the descent horizon $L$ here,
and $J$ denotes the jump bound $J_0$. The relations `First` and
`Chain` describe (1) with supplied clocks and endpoint, and
the sparse links with their local tests. Theorems `exists_first`,
`First.unique`, `First.suffix`, `First.above` and `First.arrival`
give existence, uniqueness, restriction to a suffix, the
strict record and first arrival from above in both maps.
`Chain.sound` requires no regularity. Under $40\le D$,
$4D\le J$ and the band and window hypotheses `Control J w x t`,
`chain_iff` proves the converse as well. If also $J\le H$
and the endpoint is positive, `chain_iff_record` reduces this
test to first arrival from above and no final drop. Indeed
`true_drop` proves a strict descent on each controlled window
whose inputs exceed one, using the bound $T(y)\le5y/3$
for odd $y\ge3$. The circuit implementation, its size and
depth, and the probability arguments are paper proofs.
The equivalent description in terms of consecutive strict
records is proved by `first_iff` and `chain_iff_gaps` in
[CollatzRecordGaps.lean](../../ConjectureLab/CollatzRecordGaps.lean).

## 6. Context

The definition of a first strict drop is classical in the
Collatz stopping-time literature. The barrier calculation
uses JT (6), (7) and the displacement bound in the project's
[residue theorem](residue.md). The uniform single-date estimate
at the first failing record is ML (11), based on the delayed
density of [Record cuts](record-cuts.md) and the joint projection
of [Mixed moduli](mixed-moduli.md). The first-passage input
used in the harmonic transfer is from
[T. Tao, *Almost all orbits of the Collatz map attain almost
bounded values*](https://doi.org/10.1017/fmp.2022.8),
*Forum of Mathematics, Pi* **10** (2022), e12.
For the natural density of the minimum and Brownian descent,
see also [D. Leen's preprint](https://doi.org/10.5281/zenodo.23269488).
No assertion of bibliographic priority is intended.
