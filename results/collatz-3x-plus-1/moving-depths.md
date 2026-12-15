# Moving inverse depths and a common deadline

Use the shortcut map $T(2a)=a$, $T(2a+1)=3a+2$.
Write $y_i=T^i n$ and let $u_i$ count odd inputs among $y_0,\ldots,y_{i-1}$.
Call $z$ a unit when $3\nmid z$. At a positive unit target put

$$
 V_d(z)=\max_{T^t x=z,\ u_t(x)=d}\left(z-\frac{3^dx}{2^t}\right),
 \qquad P_d(z)=V_d(z)/z.
$$

Only positive integer paths are used. Set $P_d(z)=0$ for nonunits.
At $d>0$ there is one [optimal path with odd source](dyadic-minima.md#which-inverse-time-gives-the-minimum).
At a fixed unit target the [limit](increments.md) $V(z)=\lim_d V_d(z)$ exists.
Here we let **both target and depth vary**.

* For every $n>0$ and $K\ge0$, one time $b$ works for all $i\ge b$
  and all $d\ge u_i-K$. The optimal odd source for $y_i$ at depth $d$
  remains optimal on every forward extension, with the odd count
  increased by the number of further odd inputs.
* On an escape, $P_{d_i}(y_i)\to0$ exactly when $u_i-d_i\to+\infty$.
  If $d_i-u_i\to+\infty$ the limit is a positive number $S(n)\le3/7$
  independent of the choice of depths. In particular every first
  exit over a growing bound has this same limit at depth $y_i$ or
  at depth $\lceil13y_i^{19/20}\rceil$.
* For $m\le B$ there is a [finite test](#one-depth-for-the-entire-window)
  using the same depth $D+1$ for every target in the outer window,
  where $D=\min(B,\lceil15B^{19/20}\rceil)$. Success gives a first
  visit to 1 in at most $D$ shortcuts for every $1\le x\le m$.

These are Lean theorems. **The Collatz conjecture remains open.**
It would suffice to find a successful bound $B$ for each $m$.
The sublinear estimate concerns depth. The inverse search can take
exponential time in that depth.

The [integer profile](profiles.md) treats the intermediate offsets
and gives one uniform estimate over all depths on an escape.

## Why one threshold works

A path of slope $g=3^d/2^t$ from $x$ to $z$ has correction $z-gx$.
Concatenation multiplies the earlier correction by the later slope
and adds the later correction. Every prefix of an optimal path is
optimal. In particular, if the optimum at the next vertex must
use the current edge, its prefix agrees with the current optimum
by uniqueness.

Suppose the orbit is injective and starts at a unit $n$.
Fix $k$. Eventually every parent $w\ne y_i$ of $z=y_{i+1}$ has
no ancestor below $32^k$. Indeed, each small start either never
meets the orbit or follows it after a first meeting. Injectivity
rules out another arrival by an alternative edge at a later vertex.
Take a maximum over the finite set of starts.

The [inverse mass bound](inverse-mass.md) bounds every correction
at such a parent by $c_k w$, where $c_k=2600(243/256)^k$.
The parent is transient since the orbit escapes. The last edge
contributes at most $1/2$, so any path through $w$ has correction
at most $1/2+c_k z$ at $z$. On the other hand, for **every** depth
$D>u_{i+1}$, the [early path inequality](increments.md#a-finite-certificate-for-the-first-m-starts)
gives $V_D(z)\ge z/(16n)$. Take $c_k<1/(32n)$ and wait until
$z>16n$. The only possible last edge of an optimum is then the
edge from $y_i$.

For a prescribed deficit $K$, start that argument at the vertex
after the first $K+1$ odd inputs. It is a unit even when $n$ is
not. Every $d\ge u_i-K$ now leaves a positive depth before that
vertex. The forced-edge argument applies successively for each
later extension.

[Alternative parents](../../ConjectureLab/CollatzIncrementDetours.lean) ·
[Last edge](../../ConjectureLab/CollatzIncrementForced.lean) ·
[Escape](../../ConjectureLab/CollatzIncrementEscape.lean) ·
[Extension](../../ConjectureLab/CollatzIncrementFollowing.lean)

On any cycle, sufficiently deep corrections exceed $3z/7$ at
every vertex $z$, since $V(z)=z$ and there are finitely many
vertices. A path scoring above this threshold must already have
visited a periodic vertex before its endpoint, by the simple
path bound. Its final edge comes from the unique parent on the
cycle. The strict inequality persists when extending the path.
On a nontrivial cycle of maximum $N$, depth $N$ suffices at each
vertex. For an eventually periodic start wait until entry and
then until the odd count covers the threshold and $K$.

Write $F(x)=3x+2^{\nu_2(x)}$. An odd source $x$ is permanent if
it has no [dyadic drop](dyadic-minima.md) at any depth, meaning
there are no $d,k$ and $0<y<2^kx$ with $F^d(y)=2^k F^d(x)$.
Indefinite optimal extension implies permanence. One may extend
to odd endpoints of arbitrarily large odd count, whereas a drop
would persist at every larger depth. Thus the common threshold
also ensures permanence of all the indicated sources.

In particular, a start $n>0$ misses 1 exactly when there is
a **single** vertex $z>2$ on its orbit with permanent optimal
sources at every sufficiently large depth. For the converse,
even one permanent optimal source into $z>2$ precludes a visit.
Otherwise that odd source would reach 1, forcing it to equal 1.
The orbit of 1 never visits $z$.

[High scores](../../ConjectureLab/CollatzIncrementHigh.lean) ·
[Missed visits](../../ConjectureLab/CollatzIncrementSurvivors.lean) ·
[Common time](../../ConjectureLab/CollatzIncrementCommon.lean)

## Deficit and surplus

Suppose the orbit escapes. Fix $x$ with $T^t x=y_i$ and
$u_i-u_t(x)=k\ge0$. This $k$ is unique for $x$. Two meetings
$(t,i)$ and $(s,j)$ give $i+s=j+t$ by injectivity, so comparing
the odd counts gives the same difference. Moving forward from $x$
only increases the difference by the new odd count. Consequently,
for any $M$, all sources with sufficiently large deficit $k$
stay above $M$ for their whole future. There are only finitely
many possible offsets at starts below $M$.

Now fix $m$. The [uniform growth estimate](../../ConjectureLab/CollatzPartnerRatio.lean)
gives $mF^d(x)\le(m+1)3^dx$ for every $d$ on an injective orbit
staying above a suitable $M$. Apply this to an optimal source
with $F^d(x)=2^t y_i$ to obtain

$$
  d+K(m,n)\le u_i \quad\Longrightarrow\quad P_d(y_i)\le1/(m+1).
$$

In the other direction, for fixed $K$ start at a vertex $y_j$
with $u_j=K+1$. If $i\ge j$ and $d+K\ge u_i$, the early path
inequality from $y_j$ gives $P_d(y_i)\ge1/(16y_j)$. Thus along
an escape the relative correction tends to zero exactly for a
deficit tending to infinity. It has a positive lower bound on a
tail exactly for a deficit bounded above. Both equivalences allow
arbitrary sequences of nonnegative depths, including depth zero.

[Offsets](../../ConjectureLab/CollatzIncrementOffset.lean) ·
[Uniform bounds](../../ConjectureLab/CollatzIncrementDepth.lean) ·
[Equivalences](../../ConjectureLab/CollatzIncrementMoving.lean)

For **any** positive start $n$, put

$$
 S(n)=\lim_{i\to\infty}\frac{V(y_i)}{y_i}.
$$

Initial multiples of three can be given value zero here. The
fractions are nondecreasing and bounded by one. They are positive
on the unit tail. The limit is unchanged by an orbit shift.
It equals one exactly on orbits with a repetition. On escape
it is at most $3/7$ by the cycle gap.

Take a sufficiently late unit $z$ on the orbit. For all depths
$d$ above a fixed threshold at $z$, all $j\ge0$, $w=T^jz$,
$u=u_j(z)$ and $g=3^u/2^j$, optimal continuation gives

$$
 w-V_{d+u}(w)=g(z-V_d(z)).
$$

This identity also holds with both subscripts removed by taking
$d\to\infty$. Since $gz\le w$, subtracting gives

$$
 \left|P_{d+u}(w)-V(w)/w\right|\le |V_d(z)-V(z)|.
$$

Thus if $i_j\to\infty$ and $d_j-u_{i_j}\to+\infty$,
then $P_{d_j}(y_{i_j})\to S(n)$. No monotonicity of the indices
or depths is required.

[Exact transport](../../ConjectureLab/CollatzIncrementTransport.lean) ·
[Orbit limit](../../ConjectureLab/CollatzIncrementAscent.lean) ·
[Uniform approximation](../../ConjectureLab/CollatzIncrementSurplus.lean)

## Records

On an escape the entire orbit is a set on which $T$ acts
injectively. At a strict record $z=y_i$, the previous $i$
distinct vertices lie in $[0,z)$. The [interval estimate](intervals.md)
therefore gives $i^{20}\le12^{20}z^{19}$. For any function
$f$ with $f(z)^{20}\ge13^{20}z^{19}$ for all large $z$, this forces
$12 f(z)\ge13 i$ at all sufficiently large records. Since $u_i\le i$,
the surplus tends to infinity. The first exits above $B$ as $B\to\infty$
are such records with times tending to infinity. Taking $f(z)=z$ and
$f(z)=\lceil13z^{19/20}\rceil$ gives the two limits in the introduction.

[Record times](../../ConjectureLab/CollatzIncrementRecords.lean) ·
[Depth on records](../../ConjectureLab/CollatzIncrementSublinear.lean)

## One depth for the entire window

First consider $t$ consecutive distinct states lying in any
interval of $B\ge1$ consecutive integers. The orbit may repeat
after this segment. We claim

$$
 t^{20}\le15^{20}B^{19}.
$$

Let $k=\lfloor\log_2 B\rfloor$ and $H=3\cdot2^{\lfloor k/2\rfloor}$.
Then $(k+1)(k+4)\le6H$, so the [label estimate](intervals.md) applies
at time $H$. Discard the last $H$ states or the whole segment if
shorter. The remaining labels $(T^H x,u_H(x))$ are distinct since
the endpoints are still inside the simple segment. Hence
$(t-H)_+^{20}\le12^{20}B^{19}$. Adding back at most $H$ states,
using $H^{20}\le3^{20}B^{19}$, proves the claim.

Take any $D$ satisfying $B\le D$ or $15^{20}B^{19}\le D^{20}$.
A first exit above $B$, a first visit to 1 on an orbit confined
to $[1,B]$, and the least period of a cycle in $[1,B]$ each take
at most $D$ shortcuts by distinctness of the preceding states.

For $m\le B$ check both conditions

$$
\begin{aligned}
 T^p z &\ne z &&(2<z\le B,\ z\bmod18\in\{2,8\},\ 1\le p\le D),\\
 P_{D+1}(z)&\le 1/(32m+1) &&(B<z,\ 2z\le3B+1,\ z\bmod3=2).
\end{aligned}
$$

An exit by $x\le m$ would occur by time $D$ at a target of the
second row. A unit $y\le2x$ reaches the same target in at most
$D$ shortcuts. The extra odd input in the budget ensures that
the early path inequality applies, giving
$P_{D+1}(z)\ge1/(16y)\ge1/(32x)$, a contradiction.
The orbit is therefore confined. The first row excludes a
nontrivial cycle at its [maximum](increments.md#why-a-cycle-appears-on-the-diagonal).
The same $D$ now bounds the first visit to one.

Conversely, if Collatz holds, for each $m$ **every sufficiently
large** $B$ and **every admissible** $D$ work. The first row is then
automatic. For the second row, the normalized [inverse mass](inverse-mass.md)
tends to zero and dominates $P_d(z)$ simultaneously for all $d$.
Thus it suffices to use the least admissible $D$ in the test.
For $B\le15^{20}$ it equals $B$, and for $B=r^{20}$ with $r\ge15$
it equals $15r^{19}$. For each fixed $m$, eventually $mD\le B$
with this choice.

[Interval length](../../ConjectureLab/CollatzIncrementSegmentSize.lean) ·
[Time budget](../../ConjectureLab/CollatzIncrementBudget.lean) ·
[Exit bound](../../ConjectureLab/CollatzIncrementBarrier.lean) ·
[First visits](../../ConjectureLab/CollatzIncrementPassage.lean) ·
[Least budget](../../ConjectureLab/CollatzIncrementLeastBudget.lean) ·
[Boolean criterion](../../ConjectureLab/CollatzIncrementBarrierCheck.lean)

## Reproduction

The [checker](verify_increments.py) finds the least budget by
integer binary search. The size query alone builds no inverse tree.

```sh
python3 -B verify_increments.py --size 10000000000000000000000000000000000000000
python3 -B verify_increments.py --barrier 2 2
python3 -B verify_increments.py --barrier 3 3
python3 -B -m unittest -v test_increments
```

At $B=10^{40}$ the size is $15\cdot10^{38}$. For $m=B=2$ the
certificate passes with both tests empty. For $m=B=3$ it fails
at depth 4. Failure leaves the visit question open for that test.
The [tests](test_increments.py) compare small positive depths with
exact tables of corrections, test returns against forward iterates
and check rounding near perfect twentieth powers. Lean checks both
[barrier examples](../../ConjectureLab/CollatzIncrementBarrierCheck.lean)
and the rejection of an insufficient budget at $(m,B,D)=(1,8,7)$.
The [audit](Audit.lean) lists the axioms of `barrier_examples`.
