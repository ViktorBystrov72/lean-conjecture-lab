# Decoding two clock candidates by a few extra digits

Use $T(2u)=u$, $T(2u+1)=3u+2$. The input is the length $n$ in binary
and random access to the bits of an $n$-bit positive integer $x$.
A successful start first visits 1 after $t$ shortcuts with $d$ odd
inputs, in ordinary time $t+d$. Assume that its word before the visit
has at most $k$ maximal runs of ones. No starting parity is prescribed.

**Theorem.** Fix $k\ge2$ and put $N=1+\lceil\log_2(n+1)\rceil$.
The following observations determine $t,d$ on every promised input.

* Read a prefix of $O_k(N^{2k-3})$ bits.
* Read at most $O_k(1+\log^* N)$ further individual bits, at positions
  determined by $n$ and that prefix. For **two runs** this second step
  needs at most **two bits**.

All queried positions and the bit cost of computing them and decoding
the answer are polynomial in $N$ for fixed $k$. The constants are
effective. The decoder never needs a trial orbit of the unknown input.
For one run see the sharper [two-window rule](one-run-queries.md).

The starting point is [Prefix clocks](prefix-clocks.md), denoted PC.
Its estimates for *a contiguous prefix* are different guarantees.
Here a band that fails to vote for a proposed answer tells us something
about the shape of any input with that answer. We use this information
for the last choice between two possible answers. This is a paper
argument, with the same unconditional logarithm estimates as PC.
It does not recognize the promise from partial input.

## 1. Normalized centers with known clocks

Use $X=2^{-n}x\in[1/2,1)$. A run starts at an odd $z>1$ and has
word $1^a0^b$ up to the next odd $y$ or the first 1. Thus
$$
 z=2^{a+b}3^{-a}y-\rho(a),\qquad
          \rho(a)=1-(2/3)^a\in(0,1).                     \tag{1}
$$
The initial zeros are separate. We call $z$ small at level $r$ if
$z<2^r$. After a small run start all subsequent run starts have at
most $2^k r$ bits and the whole remaining length is at most $C_k r$
by PC (2). Throughout the proof constants denoted $C_k$ may be increased.

At a cut just before a run starting at $y$, or at $y=1$, let the
remaining clocks be $t_y,d_y$. Put $s=t-t_y$, $a=d-d_y$. Use the
normalized center
$$
 Q=2^{s-n}3^{-a} y
      =\left(2^{t-n}3^{-d}\right)\frac{y3^{d_y}}{2^{t_y}}.
                                                               \tag{2}
$$
For $a>0$, $y$ is prime to 3. If every run start before this cut
is at least $2^p$, then
$$
                 0\le Q-X\le C_k2^{-p}.                      \tag{3}
$$
This is the product estimate in PC §2. It needs no such lower bound
on $y$ itself. The factor in parentheses in (2) is in $[1/2,2)$
by the first-visit identity $t=\lceil\log_2(x3^d)\rceil$.

**Known-clock observation.** For fixed $(t,d)$ and all possible $y<2^r$
in (2), including 1, different centers are separated by at least
$2^{-1-C_k r}$. Indeed the remaining factors in (2) are dyadics with
denominator dividing $2^{\lceil C_k r\rceil}$, enlarging $C_k$ to an
integer. Thus a prefix of length $p\ge C'_k r$ identifies the unique
center meeting (3) if such a cut exists. Use the short-tail list of
PC §1 and test against the observed dyadic cell enlarged by
$(C_k+1)2^{-p}$ on both sides. One may enlarge the tolerance by another
$2^{-p}$ for rounding. Uniqueness still holds with $C'_k$ large enough.
Require $0\le a\le s$, $a\le d\le 2^kn$, $s\le t\le n+2d$
and $3\nmid y$ for positive $a$ throughout, including in tests of
hypothetical alternatives. A branch with no candidate may be discarded.

For centers with different clocks we use a coarser separation.
If $Q,Q'$ as in (2) have $y,y'<2^r$, $a,a'>0$, and the clocks differ,
then $Q\ne Q'$. Equality would recover $s,a,y$ by the orders at 2 and
3 and then recover the same remaining clocks. On $[1/4,2]$,
$$
                   |Q-Q'|\ge 2^{-C_k rN}.                   \tag{4}
$$
This is PC §3 applied to the ratio with $a,a'\le 2^k n$.
It holds for polynomially bounded $r$ in $N$ throughout this proof.
It holds also against any dyadic of denominator at most $2^r$, after
an increase of the constant, since $Q$ with $a>0$ is not dyadic.
In particular for $b\ge r$, a normalized center lies at distance
at least $2^{-C_k bN}$ from the grid $2^{-b}\mathbb Z$.
For grid points outside the stated range the needed conclusion follows
directly when $Q$ is near $[1/2,1]$.

## 2. Two labels and a count of compulsory small starts

Take $m=2k-3$ disjoint deterministic bands of PC §§2–5 starting at
$r=1$. Use sufficient endpoints from
[the explicit estimates](leading-prefix-clocks.md), (A), or successive
doubling. Denote the largest endpoint by $r_0$. We may increase it
after the tests to at least $N$, so $r_0=O_k(N^m)$. The following
scales are convenient:
$$
 r_1=C'_k r_0,\qquad P=C'_k r_1,\qquad R=P N^5 .
                                                               \tag{5}
$$
Choose $C'_k$ large as in §1, including any fixed slack for the
subsequent estimates. Read the first $P$ bits. We work at sufficiently
large $n$ with $R<n$. Smaller lengths belong to an effectively bounded
set and may be read in full.

Call a run start high if $z\ge2^R$. If there are fewer than two
high starts then
$$
                         d\le G=C_k R N.                       \tag{6}
$$
Indeed if the first start is below $2^R$ use PC (2) on the odd part.
Otherwise the next odd start $y$ is below $2^R$, allowing $y=1$.
Apply PC (7) to $3^{a_1}\mid 2^{b_1}y+1$ and bound the remaining
odd count by $2^k R$. This proves (6) with a computable integer $G$.

For the small label, $d\le G$, use the fine pass of PC §6 with $G$
as count bound. The bound on total shortcut time stays $n+2G$.
This determines at most one possible label $B$ from
$O_k((1+\log N)^{2k+1})=o_k(N)$ leading bits. If needed the fine pass
may use $2k+1$ bands and require $k+1$ votes. Discard a label outside
its count or time range. For the large label, $d>G$, at least two
starts are high. No more than $k-2$ of the original $m$ bands can
be occupied. At least $k-1$ vote for this label $A$, which therefore
is unique. Both procedures may propose superfluous labels. They never
exclude the true one under their respective hypotheses.

Suppose both remain. For $D=A,B$ let $u_D$ be the number of original
bands **not** voting for $D$, counting abstentions. Every such band
must contain a run start if $D$ is correct, by PC §2. The counts are
known without locating those starts. We can discard $A$ if $u_A>k-2$
and $B$ if $u_B>k$. Also $u_A+u_B\ge2k-3$ since each band has at most
one vote. This leaves exactly the following possibilities:
$$
 \begin{array}{c|cc}
       &u_A&u_B\\ \hline
 \text{I}&k-2&\ge k-1\\
 \text{II}&k-3&k .
 \end{array}                                                 \tag{7}
$$
Case II requires $k\ge3$. Every compulsory start in (7) is below
$2^{r_0}$. If only one label remains at any stage, take it. The proof
below gives tests for the two-label situation that work even when
one of the proposed labels has no completion.

## 3. Case I. Two extra digits

Under $A$, every start outside the compulsory $k-2$ is high. All
high starts precede all the small ones by the height estimate in §1
and (5). Use the first small $y$ or 1. Its center $Q_A$ is identified
from $P$ bits by (2)–(3), and
$$
                    0\le Q_A-X\le C_k2^{-R}.                   \tag{8}
$$

Under $B$ write $m_1$ for the bit length of the odd part of $x$.
If $m_1\le P$ then $X=W2^{-P}$, where $W$ is the observed prefix.
Otherwise the first run is the only start allowed outside the
compulsory small ones. Cut after it at $y$, which is below $2^{r_0}$.
The center $Q_B$ is again uniquely determined, and (1) gives
$$
         X=Q_B-2^{-m_1}\rho(a_1)
             =2^{-m_1}\lfloor 2^{m_1} Q_B\rfloor .             \tag{9}
$$
For the second equality use the integrality of $2^{m_1}X$.
In particular the first $P$ bits of $Q_B$ are precisely $W$.
Keep a long alternative only when it passes that test and $a_1>0$.
If one remains, **all** the possible $B$ strings, including the short
one, are truncations of $Q_B$ followed by zeros. If none remains,
use the dyadic $Q_B=W2^{-P}$ as the only possibility.

By (4) the two templates differ in their first $b=C_k PN$ bits,
taking $C_k$ large enough. The expansion of $Q_A$ has a 1 after $b$
by position $b'=C_k bN$, by (4) against its own $b$-bit truncation.
The first $b'$ digits of $Q_A$ are the actual digits under $A$,
since their distance to the grid is at least $2^{-C_k b' N}$,
which exceeds the error in (8). All precision comparisons hold for
sufficiently large $n$ by (5). On a branch purporting to describe $A$
discard a computed $b'$-bit prefix outside $[1/2,1)$ or inconsistent
with $W$. Binary expansions of dyadics are taken with terminal zeros.

Let $j$ be the first differing position. If $Q_A$ has 1 there, a
single query separates it from every truncation of $Q_B$. Otherwise
query $j$ and a position $j'>b$ with digit 1 in $Q_A$. A truncation
with a zero at $j$ must have stopped before $j$ and cannot have 1 at
$j'$. This proves the two-query assertion, in particular for $k=2$.

## 4. Case II. One additional run of unknown height

Every possible $B$ now has $X=X_0=W2^{-P}$. Indeed all its starts
are below $2^{r_0}$, so even the odd part fits in the observed prefix.
We will select a few positions beyond $P$ such that every possible
$A$ has a 1 at one of them.

Let $R_*= \lfloor R/2^{k+1}\rfloor$. Under $A$ take the first start
$y<2^{r_0}$ or the endpoint $y=1$. In addition to at least two high
starts and at least $k-3$ compulsory small ones there is room for at
most **one** other start. If there is such a start before $y$ with
value $z<2^{R_*}$ then no high start can follow it, so it immediately
precedes $y$. In all other cases every start before $y$ is at least
$2^{R_*}$. We consider both of the following descriptions, keeping
the tests from both when necessary.

* If every start before $y$ is at least $2^{R_*}$, or if the extra
  $z$ satisfies $z<2^{r_1}$, cut at $y$ in the first instance and at
  $z$ in the second. The center, from a suffix of at most $r_1$ bits,
  is unique by the $P$-bit test of §1. Its error is at most
  $C_k 2^{-R_*}$. Compare it to $X_0$ as in §3 and keep one position
  beyond $P$ with a 1. Such a position occurs by $O_k(PN)$ by (4).
  For a proposed center that cannot give the observed prefix, discard
  this description.
* Otherwise $2^{r_1}\le z<2^{R_*}$ immediately precedes $y$. Determine
  the center $Q$ at $y$ by the $r_1$-bit test with suffix bound
  $r_0$. Denote its prefix counts by $s,a$ and put $\Delta=Q-X_0$.
  Discard this description if $\Delta\le0$. Otherwise it is at least $2^{-C_k PN}$ by (4). If the extra
  run has parameters $e,f$ in (1), its center at $z$ is
  $$
      Q'=Q-Z,\qquad
      Z=2^{s-e-f-n}3^{-a}(3^e-2^e),\qquad
      0\le Q'-X\le C_k 2^{-R}.                              \tag{10}
  $$
  Here all starts before $z$ are high. The two unknown exponents
  satisfy $1\le e,f\le 2R$ by (1) and the height bound at a run.
  In a true instance $0<Z<\Delta$, since the odd part of $x$ is high
  and $X>X_0$.

There is a short enumeration of the corrections close enough to matter.
For $Z\le\Delta/2$ the error in (10) is smaller than $\Delta/6$
for large $n$, so
$$
                     \Delta/3\le X-X_0\le\Delta.              \tag{11}
$$
Use a constant number of positions beyond $P$ covering every possible
first 1 in (11). For example if $2^{-v-1}\le\Delta\le2^{-v+1}$ use
positions $v-1$ through $v+3$, omitting positions at most $P$.
Since $X_0$ has zero tail this detects all these inputs.

Enumerate the pairs with $\Delta/3\le Z\le2\Delta$, retaining only
legal runs, including $3^e\mid 2^f y+1$, $a>e$ and $3\nmid z$.
Their number is $O(1+\log^* R)$, where $\log^*$ counts the number
of binary logarithms needed to get down to 1. Indeed, writing
$\gamma=\log_2 3$, all these pairs satisfy
$$
        f=(\gamma-1)e+C_0+O(1)
$$
with the same real $C_0$, by (10) and $1/3\le\rho(e)<1$.
Thus at most constantly many $f$ occur for each $e$, and vice versa.
Take one representative for each distinct $f$ and order these by $e$.
For any two representatives with $e\le e'$ their divisibilities imply
$3^e\mid 2^{|f-f'|}-1$. Lifting the exponent gives
$$
                2\cdot3^{e-1}\le |f-f'|\ll 1+e'-e .
$$
Above a fixed threshold the next exponent is therefore at least
$2^e$. Below it the bounded multiplicities suffice. This proves
the asserted count since $e\le2R$.

For each retained pair compute $z$ by (1). The identity
$z+\rho(e)=Q\rho(e)/Z$ bounds its bit length by $O_k(PN)$.
By (4) the corresponding $Q'$ is at least $2^{-C_k PN^2}$ away
from $X_0$. A true branch requires $Q'>X_0$. From (10) the difference
$X-X_0$ is between one half and one times $Q'-X_0$. Read a constant
number of positions covering this possible first 1 as before. The
union of the tests detects every possible $A$ and rejects the single
dyadic $B$ value. Thus case II uses $O_k(1+\log^* N)$ further queries.

## 5. Computing the tests

The enumeration of tails up to $r_1$ and the $O(R^2)$ trials in
(10) have polynomial bit cost in $N$ for fixed $k$. Large values
of $s,a$ in the exponents are **never** expanded into powers with
$\Theta(n)$ digits. PC §4 gives certified approximations to binary
logarithms. Compute $\log_2 Q=s-n-a\log_2 3+\log_2 y$ to any of
the required polynomial precisions by allowing $O_k(N)$ guard bits
for multiplication by $a$. Binary bisection against dyadics, using
the grid separation (4) for non-dyadic centers, computes their
required digits. Dyadic templates are available directly. A proposed
center far outside $[1/2,1]$ can be rejected using rough precision.
The power-of-two shift in $Z$ can also be handled in the logarithm,
since $3^e-2^e$ itself has only $O(R)$ bits.

All tests with tolerance may use slack. For example compute $\Delta$
to relative error below $1/100$, which costs $O_k(PN)$ fractional
bits by (4). In the enumeration keep every pair with $Z/\Delta$
between $1/2$ and 1 using a slightly enlarged test, still within
$[1/3,2]$. Use constant-factor enclosures when selecting the possible
indices of a first 1. All inequalities about sufficiently large $n$
involve only fixed powers of $N$, logarithms and effective constants.
This completes the deterministic algorithm.

The two-run result gives an upper bound for individual bit queries.
The construction at the end of [One run](one-run-queries.md) gives
an $\Omega(\log\log n)$ lower bound for two runs even at odd starts.
The gap between these two query orders remains open.


## 6. The implemented two-run decoder

The [random-access program](verify_run_queries.py) implements $k=2$
and also the [one-run rule](one-run-queries.md). It takes just $n$
and a function supplying individual bits, which may come from an
implicit representation. The query log omits repeated readings
from its cache. Here are the details that allow it to work with
modest precisions in examples.

### Computing a finite odd-count bound

Let $B=4n$. The coarse band starts at $r=1$, uses count bound
$B$, and ends at the first resolved precision $r_0$. Start a
trial with $R=r_0+4$. Take the smaller of $B$ and
$$
 G_R=\max\left(3R,\,
   \max_{\substack{y<2^R,\ 3\nmid y\\y\ \mathrm{odd},\
                       \text{at most one run}}}
       \left[d_y+\max_{1\le b\le 2B}\nu_3(2^b y+1)\right]\right). \tag{12}
$$
The list includes $y=1$. If the first run starts below $2^R$, use
PC (2) on the odd part. If only the first is high, (1) gives the
inner bound with $y$ the next odd point. Thus any larger count
forces **both** runs to be high. In particular their clocks must
be the single vote of the coarse band.

For fixed $y$, the exponents giving valuation at least $i\ge1$
form a single class modulo $2\cdot3^{i-1}$, since 2 has that order
modulo $3^i$. Start with the least positive solution modulo 2.
To lift, try the solution and its translates by once and twice the
current period, retaining the unique lift. Stop when the least
positive solution exceeds $2B$. When the period first reaches
$2B$, at most one possible exponent remains. Evaluate its valuation
by modular powering, doubling the precision until the residue is
nonzero. The program keeps the first $\ell(2B)+1$ ternary digits
through the lifting steps. These suffice since
$2\cdot3^{\ell(2B)-1}\ge 2B$. The exponent is stored in binary.
The [two-logarithm estimate at 3](leading-prefix-clocks.md)
bounds (12) by $O(RN)$, and hence the work by a polynomial in
$R,N$. Its numerical constant is unnecessary for computing (12).

Use the cap from (12) in a five-band, three-vote pass with shortcut
bound $n+2G_R$, retaining only votes with admissible total counts.
The initial halvings can be much longer than $2G_R$. An upper
bound of $2G_R$ on shortcut time would lose valid candidates.
If only one of the two labels is possible, return it.

### Choosing probes without the separation constants

If both labels remain, take $P$ at least $3r_0+2$ and at least
the longest prefix already read. For $R\le P$ increase $R$ to
$\max(2R,P+4)$ and restart. Under the small label $B'$ any odd part
longer than $P$ must have its second run start below $2^{r_0}$,
since the coarse band voted for a different label. Enumerate the
tail $y$ with at most one run, now with $r_0$ bits. Its shortcut
time is at most $3r_0$. Two distinct centers (2) of this label
meeting the observed prefix differ by at least $2^{-3r_0-1}$
since their common factor is at least $1/2$ whenever either matches.
Indeed $y3^{d_y}/2^{t_y}\le1$. Thus there is at most one such
center. Use it or the short dyadic template of §3.

For the large label $A$ the center is $Q_A=2^{t_A-n}/3^{d_A}$.
The product of the two factors $1+\rho(a_i)/z_i$ is at most
$(1+2^{-R})^2$. Hence $0\le2^R(Q_A-X)\le3$. Compute lower and
upper integer bounds on $\lfloor2^R Q_A\rfloor$, subtract 3 from
the lower bound, intersect with the observed prefix cell at scale
$2^R$, and take the common prefix of the two endpoints. If the
intersection is empty discard $A$. Otherwise these common digits
are forced by $A$. Compare to the small template as in §3, using
**any** available later 1 when the first differing bit of $A$ is
zero. If the digits are insufficient, double $R$ and repeat before
asking either individual question.

The bounds on $3^{d_A}$ come from binary powering with outward
rounding at $w=R+2\ell(d_A)+12$ significant bits. Store the two
mantissas with a common binary exponent. After squaring and
multiplying by 1 or 3, truncate using the bit length of the lower
mantissa and round the upper mantissa up. Each truncation changes
either bound by a relative factor between $1-2^{1-w}$ and
$1+2^{1-w}$. Expanding the squarings counts fewer than $2d_A$
such factors, so the relative error is $O(d_A2^{-w})$. The
resulting integer bounds are within a constant number of units
at scale $2^R$ in the relevant range. The small template uses
exact integer division since its odd count and the signed shift
after normalization have size polynomial in $R,N$.

To see that a trial succeeds by $R=O(N^6)$, consider all trials
up to twice this order. Their fine passes use $O((1+\log N)^5)$
bits each, always from the same end. Thus $P=O(N)$, also when
taking the maximum over previous passes. The separation argument
in §3 needs $O(PN^3)$ precision, with a fixed additive slack for
the integer bounds. A trial with $R$ of order $N^6$ more than
suffices for large $n$. The same comparison applies to proposed
centers without a completion, as they obey the coprimality and
clock tests of §1. All work is polynomial in $N$ and the number
of distinct observed prefix digits is $O(N)$. Whenever a requested
prefix or threshold reaches $n$, use the whole input and the two
run identities. By the preceding bounds this only occurs on an
effectively bounded set of lengths.

### An input of more than thirteen quadrillion bits

Use the two-run example proved in [PC §8](prefix-clocks.md).
No oddness flag is given. The positions in the query log are 1
through 64 in order.

~~~console
$ python3.13 -B verify_run_queries.py 13510798882111489 0xe38e38e38e38e38e --runs 2
under the run promise: shortcuts=13510798882111492, odd=2, ordinary=13510798882111494
~~~

The [tests](test_run_queries.py) include full checks on small
inputs, inverses generated by (1), lifted exponents, outward
rounding, and distinguishing a template from every truncation
of a second template. The code implements the two-run argument.
The theorem for larger $k$ is a paper result.
