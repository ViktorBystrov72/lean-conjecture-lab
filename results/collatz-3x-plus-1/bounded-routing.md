# Bounded inverse steps and clustered first arrivals

Write $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$.
A path with $t$ shortcuts and $d$ odd inputs takes $t+d$ ordinary
Collatz steps. A first arrival from above at $z$ means that every
earlier ordinary state is strictly greater than $z$.

## Intervals at prescribed clocks

Fix an integer $q\ge1$. For every sufficiently large integer $n$,
choose **any** odd count $d$ and shortcut time $t$ with

$$
n^{q+1}\le d^q,\qquad
t\ge E(d)=\left\lfloor419d/210\right\rfloor-\left\lfloor d/250000\right\rfloor.
$$

For every positive $z$ prime to three and every $0\le r<2^n$, there
are at least $2^{\lfloor d/165\rfloor}$ disjoint intervals of $2^n$
consecutive integers each. The left endpoint of each interval is $r$
modulo $2^n$. Every member $y$ of every interval first arrives at
$z$ from above with exactly the chosen clocks. All these members lie in
one window

$$
0\le 2^t z-3^d y < 2^{P(d)},\qquad
P(d)=\left\lfloor419d/210\right\rfloor-\left\lfloor d/500000\right\rfloor.
\tag{1}
$$

[Lean statement and proof](../../ConjectureLab/CollatzRouteWindows.lean)
in `Route.windows`. The threshold for $n$ depends only on $q$.
The absolute window width $2^{P(d)}/3^d$ is independent of $t,z$.
For instance, at $t=2d$ the center used for the upper endpoint is
$(4/3)^d z$, and the relative width is at most $2^{-d/210}/z$.
At the earliest allowed time the lower bound on $y$ can be vacuous
for small $z$.

This constructs selected starts. It leaves open whether an arbitrary
positive start reaches 1. The last section describes a finite test
that would have to succeed for arbitrarily large $n$ to settle this.

## Common inverse paths

The key ingredient is a separate result with a fixed upper bound on
every inverse exponent. There are absolute integers $C,J$ such that
for every $b\ge128$ one can choose $d>0$ and $t$ with

$$
2d+2b+1\le t\le C b (\lfloor\log_2 b\rfloor+4)^J.
\tag{2}
$$

These choices work for every $z$ prime to three and every residue
$x\bmod 3^b$, including multiples of three. Starting at $v=z$, take
$d$ strictly increasing inverse steps

$$
v\longmapsto (2^e v-1)/3,\qquad 2\le e\le108,\qquad \sum e=t.
$$

One such path ends at an odd $y\equiv x\bmod 3^b$ with
$y\ge2\cdot3^b z$. All vertices from which an inverse step is taken
are units modulo three. For odd $z$ the exponents are the exact
forward valuations. For even $z$ the edge next to $z$ stops at $z$
even though further halvings are possible. The forward path first
arrives from above. Smaller precisions can use the same clocks as
$b=128$ by reduction.

See [`budgets` and `Budget.arrival`](../../ConjectureLab/CollatzRouteScale.lean)
and the [ordinary first arrival](../../ConjectureLab/CollatzRouteArrival.lean).
The bound 108 applies to this part of the construction. Other parts
of the proof of (1) use different exponents and extra halvings.

For comparison, [Weaver and Wren, Theorem 8](https://rstation.ai/problems/collatz/papers/48)
give linear total cost and a growing cap
$\tfrac32\log_2(b+1)+O(1)$ for odd unit roots and unit classes.
[Weaver, Theorem 1](https://rstation.ai/problems/collatz/papers/126)
uses the smaller cap five with a different length bound and restrictions
on the initial unit. [Counting consecutive blocks](https://rstation.ai/problems/collatz/papers/307)
studies fixed mergers and fixed odd counts as time grows. Here the
width, count and time can grow together. The proof below uses finite
sums and the earlier [mixing](mixing.md), [synchronization](biased-fusion.md)
and [inverse cost](routing.md) results in this repository.

## From odd positions to residues

For odd positions $0=p_1<p_2<\cdots<p_d<t$, put $p_{d+1}=t$. The
offset $U=\sum_{i=1}^d 3^{d-i}2^{p_i}$ gives the forward identity
$3^d y+U=2^t z$. It suffices to realize every unit class of $U$
modulo $3^{b+d}$ with gaps $p_{i+1}-p_i$ between 2 and 108 and last
gap at least 3. Choose $U\equiv2^t z-3^d x$ and strip the last odd
step. Its inverse is integral by reduction modulo three. Repeat with
one fewer trit of precision. The last gap condition rules out the
equality edge at 1, and all subsequent inverse steps increase strictly.
This is [`Spaced.realize`](../../ConjectureLab/CollatzRoutePredecessors.lean).

To make these offsets, choose a word of $L$ widths $s_i\in\{162,164\}$.
List the widths in increasing order of position, the reverse of the
order in which Lean processes the word. Set $a_i=\sum_{j\le i}s_j-160$.
After the fixed position zero, packet $i$ uses three positions

$$
a_i+h+2u_i,\quad a_i+h+54+2v_i,\quad a_i+h+108+2w_i,
$$

where the indices vary independently from 0 to 26 and $h$ is one
common bit. The [gap calculation](../../ConjectureLab/CollatzRouteOrdered.lean)
gives $d=3L+1$ and $t=\sum s_i+4$. At $h=0$, the packet contribution
$V$ to $U$ is $1\bmod 3$. Once $V$ covers all such classes modulo
$3\cdot27^{b+L}$, the identity $U=3^{3L}+2^h V$ gives every required
unit class. The extra precision comes from using packets of three
[even when fewer trits suffice](../../ConjectureLab/CollatzRouteCoverage.lean).

## Why the packet sums cover

At level $m$ take a frequency modulo $27^m$ with centered integer
representative $\xi$. Its one-coordinate amplitude is

$$
\phi_m(\xi)=\left|\frac1{27}\sum_{i=0}^{26}
\exp\!\left(2\pi\mathrm i\,\frac{\xi(4^i-1)}{3\cdot27^m}\right)\right|.
$$

Removing a width $s$ sends $\xi$ to the centered representative
$\xi'$ one level down. The integer carry $e$ satisfies
$2^s\xi'=\xi+27^{m-1}e$. Over all 27 lifts of each parent, the
amplitudes squared sum to one because $(4^i-1)/3$ permutes the
residues modulo 27. See [orthogonality](../../ConjectureLab/CollatzRouteOrthogonal.lean)
and [conservation](../../ConjectureLab/CollatzRouteLifts.lean).

Write $F$ for the product of the amplitudes along a path, $S=F^2$,
and $k$ for the number of nonzero carries. Each nonzero carry puts
one of the two normalized representatives at absolute distance at
least $2^{-166}$ from zero. On this compact set the amplitude is
bounded by $r^2$ for some fixed $1/2\le r<1$, using the terms
$i=0,1$. Combining adjacent pairs and allowing for the last endpoint
gives [the cube bound](../../ConjectureLab/CollatzRouteCubes.lean)
$F^3\le2Sr^k$.

The next step finds one word for which the sum of $F^3$ over
frequencies not divisible by $27^b$ is less than $1/13$ at level
$b+L$. Two estimates on a slice from level $2m$ down to $m$, with
$m\ge b\ge128$, drive the argument. Put $\ell(H)=\lfloor\log_2 H\rfloor+4$
for $H>0$ and $\ell(0)=4$. At the start of each part of the slice
let $H=\nu_2(|\xi|)$. While the remaining valuation is at least 164,
skip a width and subtract it from that valuation. These $j$ skipped
carries are zero. Next read $\ell(H)$ carries. At least one is
nonzero. Continue with fresh parts until at least $\lfloor m/2\rfloor$
widths have been consumed. [The parts fit](../../ConjectureLab/CollatzRouteChunk.lean)
since $H\le10m$. Write $D$ for the sum of their read lengths, excluding
the skips. Then $1\le D\le\ell(10m)k$.

* Fix the word. A part records $j<2^{\ell(H)}$ and a string of
  $\ell(H)$ carries from an alphabet of at most $2^{166}$ symbols.
  Allowing all splits of $D$ gives at most $2^{168D}$ records.
  Each record fixes the whole carry list up to the stopping time.
  The carry equations determine the initial representative modulo
  a power of two whose exponent is at least $162\lfloor m/2\rfloor$,
  enough to determine it uniquely. Thus
  $\sum_\xi p^D\le1$ with $p=2^{-169}$.
  See [encoding](../../ConjectureLab/CollatzRouteEncode.lean)
  and [the sum over frequencies](../../ConjectureLab/CollatzRouteWeight.lean).
* Fix the frequency and average over independent fair widths. With
  $G=16/15$ and $a=1/(6\cdot2^{166})$ we have
  $\mathbb E[G^D a^k]\le1$.
  To see why, fix the unspent valuation $i<164$ and the next
  $\ell=\ell(H)$ widths. The following $\ell$ carries determine
  the skipped length $j$ uniquely. Two choices would force the
  difference $27^j-27^{j'}$ to be divisible by a power of two of
  exponent at least $162\ell-i$. Its valuation is too small by
  [the order of three](../../ConjectureLab/CollatzRouteSeparation.lean).
  For any fixed $j$ the chance that its width sum is $H-i$ is at
  most [a binomial atom bound](../../ConjectureLab/CollatzRouteAtom.lean)
  $256(3/4)^\ell$. Summing over $i$ and the weighted carry strings
  gives at most $164\cdot256(3/4)^\ell(1+2^{166}a)^\ell$.
  Multiplication by $G^\ell$ leaves at most one for $\ell\ge256$.
  For shorter readings use the guaranteed nonzero carry.
  [Iteration at the stopping times](../../ConjectureLab/CollatzRouteReverse.lean)
  gives the estimate for the slice.

To combine the bounds take $a^\mu=r$, $Gp^c=1$ and $p^\kappa=r$,
so $0<\mu\le1$ and $c,\kappa>0$. Start with the constant profile
$f=1$ at level $b$. One doubling replaces $f$ by the average of
$Sr^k f(\xi_{\rm parent})$ over width words on the slice. Suppose
$f\le g^\theta$ where $g\ge0$ and $\sum g\le1$ on the active
frequencies, initially with $\theta=0$. Set
$\rho=(1-\theta)/(1+\mu c)$. The integrand is bounded by

$$
(G^D a^k)^{\rho\mu}\,(p^D)^{\rho\mu c}\,(Sg)^\theta.
$$

The first factor before exponentiation has average at most one.
For the other two the corresponding averages each have sum at most
one over the final frequencies, by coding and conservation.
[Weighted AM–GM](../../ConjectureLab/CollatzRouteInterpolate.lean)
therefore gives [a new majorant](../../ConjectureLab/CollatzRouteIterate.lean)
with exponent $\rho\mu c+\theta=1-\rho$. Each doubling divides
$1-\theta$ by $1+\mu c$. As soon as
$(1-\theta)\ell(10m)\le\kappa$, use $r^k\le(p^D)^{1-\theta}$
on the next slice. The new profile has sum at most one. Each
additional doubling reduces the sum by a factor at most $r$.
The [number of doublings](../../ConjectureLab/CollatzRouteDepth.lean)
needed for any fixed tolerance is $O(1+\log\log b)$.
[Choosing one word](../../ConjectureLab/CollatzRouteSelection.lean)
at or below the average proves the required cube estimate and gives
the polylogarithmic factor in (2).

Finally the three coordinates of the packets give three such Fourier
products with frequency multipliers $9,3\cdot2^{54},2^{108}$ and
a common power of two. Nonzero frequencies divisible by $27^b$
[vanish](../../ConjectureLab/CollatzRouteVanishing.lean).
For the others bound the product by the sum of the three cubes.
The multipliers have [multiplicities](../../ConjectureLab/CollatzRouteMultiplicity.lean)
at most $9,3,1$, so the total absolute contribution is less than
$(9+3+1)/13=1$. The constant term gives positive weight at every
required residue by [Fourier inversion](../../ConjectureLab/CollatzRouteInversion.lean).

## Attaching consecutive starts

The [common digit theorem](biased-fusion.md) supplies, in each
prescribed class, a seed $x<2^{2s}$ for which all $2^n$ consecutive
starts have the same state $v$ and odd count $s$ after $2s$ shortcuts.
We can take $n\le s$ and $s^{2q}\le n^{2q+1}$ for sufficiently large $n$.
Adding $2^{2s}m$ to the starts adds $3^s m$ to their common landing.
Choose the inverse endpoint in (2) congruent to $v$ modulo $3^s$.
Since $v<3^s$, this determines a nonnegative $m$ large enough to
keep the entire prefix above the target.
[`merge_to`](../../ConjectureLab/CollatzRouteLift.lean) proves this step.

The [available tails](../../ConjectureLab/CollatzRouteTail.lean)
let us adjust both clocks. For each fixed integer $A\ge1$, all
sufficiently large $n$ admit an overhead $H$ with
$(AH)^q\le n^{q+1}$. For any odd count $D\ge H$ and time
$T\ge H+\lfloor419D/210\rfloor$, one such interval reaches each
specified unit target from above in each prescribed initial class.
The [overhead estimate](../../ConjectureLab/CollatzRouteThreshold.lean)
absorbs the polylogarithmic factor because the seed used $2q$.

## Counting intervals and locating them

Use the [inverse rule](../../ConjectureLab/CollatzInverseRule.lean)
with rare choice probability $1/2048$. For a word of length $B$ let
$K$ count rare choices and let $L$ denote the total clock cost.
The [mean cost](../../ConjectureLab/CollatzInversePrice.lean) and
[variance](../../ConjectureLab/CollatzRouteVariance.lean) satisfy

$$
79872\,\mathbb E L\le159361 B+C_0,\qquad
\mathbb E(2048K-B)^2=2047B.
$$

For all sufficiently large $B$ the words with
$B\le2050K$ and $L<\lfloor199523 B/100000\rfloor$ have
[total mass](../../ConjectureLab/CollatzRouteTypical.lean) at least
$1/159363$. Each has [mass](../../ConjectureLab/CollatzRouteAtoms.lean)
at most $2^{-\lfloor B/165\rfloor-2}/159363$ once
$B\ge200000000000$. Fix one sufficiently large $B$ as in
[`block_exists`](../../ConjectureLab/CollatzRouteBlocks.lean).
Pad the outputs by powers of two to equalize the time at
$k=\lfloor199523 B/100000\rfloor-1$. Their odd parts distinguish
the words. This gives at least $2^{\lfloor B/165\rfloor+2}$ unit
preimages per unit root with $3^B<2^k$.

Start the inverse tree at $2^{2k+1}z$. This reserve keeps all paths
above $z$ until the last halving. Each block gives starts at least
as high as its root. Branches at equal clocks have disjoint sets
of preimages by determinism. With $m=\lfloor(d-H)/B\rfloor$ blocks,
the [allocation inequalities](../../ConjectureLab/CollatzRouteAllocation.lean)
are

$$
\lfloor d/165\rfloor\le m(\lfloor B/165\rfloor+2),\qquad
H+\lfloor419(d-Bm)/210\rfloor+km+2k+1\le E(d).
$$

They hold when $H+B(H+2k+1+B)\le d$, which follows for all sufficiently
large $n$ by choosing the fixed multiplier $A=2(1+B)$ above. Attach
the synchronized intervals using the remaining clocks. Any overlap
would give two different states at the same prefix time.
See [`pack`](../../ConjectureLab/CollatzRouteIntervals.lean).

For every path from $y$ to $v$ staying above $v$ before arrival,
the linear part of every suffix has slope at most one. Each odd
input adds $1/2$ before the remaining suffix, and the suffix slope
after that input is at most $2/3$ since the slope including it
is at most one. Hence
$0\le2^t v-3^d y\le d\,2^t/3$.
Apply this [error estimate](../../ConjectureLab/CollatzRouteError.lean)
at time $E(d)$ to $v=2^{t-E(d)}z$. Append the remaining halvings.
Since $E(d)+\ell(d)\le P(d)$ for large $d$, this proves (1).

## A finite test and the open step

Put $d=n^2$, $t=2d$. For each $2\le z\le n$ prime to three, choose
one residue $r\bmod 2^n$. Count left endpoints $x>0$ in that class
for which the entire interval of $2^n$ starts lies in (1) and every
member stays at or above $z$ through ordinary time $B$, including
time zero. The test passes if for each $z$ some choice of $r$
has count strictly below $2^{\lfloor d/165\rfloor}$. The test
does not check that the paths hit $z$ or use any particular clocks.

[`Route.criterion`](../../ConjectureLab/CollatzRouteTest.lean) proves

$$
\text{Collatz conjecture}\quad\Longleftrightarrow\quad
\forall N\ \exists n\ge N\ \exists B\quad \mathrm{test}(n,B).
$$

If all starts reach 1, take a common deadline for the finite search
range. Conversely, any counterexample eventually reaches a unit
that also misses 1. Take the [least such unit](../../ConjectureLab/CollatzRouteFloor.lean)
$z$. All its future ordinary states are units and stay at or above
$z$. For every sufficiently large $n$ the intervals in (1) then
[force failure](../../ConjectureLab/CollatzRouteScan.lean) at this
$z$ for every residue and every deadline.

A single pass gives no general conclusion. The existence of passes
at arbitrarily large $n$ remains open.

## Reproduction

From this directory run

```sh
python3 -B verify_route.py --offsets 3 4 45
python3 -B verify_route.py --table 1 3 4 45
python3 -B verify_route.py --lift 98 5 8 1 5 30
python3 -B verify_route.py --lift 1680 8 16 1 5 40
python3 -B verify_route.py --lift 1680 8 16 7 5 42
python3 -B verify_route.py --test 4 17
python3 -B verify_route.py --test 4 18
python3 -B -m unittest test_route
```

At $b=3,d=4,t=45$ the finite offset set contains all 1458 units
modulo $3^7$. With $t=44$ it misses two. For $z=1$, one inverse
path to class zero has exponents $(4,15,8,18)$ and ends at
407224014165. The small examples below use the seed followed by five
inverse edges, given in order from the target outwards.

| Seed, width, shortcuts | Target | Inverse exponents | First start | Total shortcuts | Odd | Ordinary |
|---|---:|---|---:|---:|---:|---:|
| 98, 5, 8 | 1 | 4, 5, 11, 8, 2 | 39031394 | 38 | 8 | 46 |
| 1680, 8, 16 | 1 | 8, 20, 5, 3, 4 | 405178287760 | 56 | 11 | 67 |
| 1680, 8, 16 | 7 | 10, 6, 4, 12, 10 | 11387804976784 | 58 | 11 | 69 |

At $n=4$ the test fails for $B=17$ and passes for $B=18$.
[Python](verify_route.py) checks the finite examples, and
[the tests](test_route.py) compare the projected ternary states with
direct enumeration. The examples illustrate the construction and
make no claim about the onset of the asymptotic estimates. The
general theorems are in Lean with dependencies listed in
[Audit.lean](Audit.lean).
