# Uniform hitting horizons from a harmonic sum and from first exits

[Harmonic sum](harmonic.md) · [Flux](flux.md) ·
[Information in densities](record-information.md) · [First visits](residue.md)

For the improved precision bound $(15/16)\log_2 X+O(1)$ in §7,
see [Binary fourth moments, §5](tilted-energy.md#5-from-prefixes-to-clocks).

Use the shortcut $T(2v)=v$, $T(2v+1)=3v+2$ on positive integers.
Let $J_t(x)$ count odd inputs before time $t$, excluding the endpoint.
The ordinary rule charges an extra step per odd input and inserts the
intermediate state $3v+1$ after each odd state $v$. The first visit
includes time zero and is infinite on nonarrival. A component consists
of starts whose orbits meet, with possibly different times. An orbit
either repeats or escapes to infinity.

We give three ways of obtaining **finite search bounds**. Each needs
one piece of information about the infinite graph.

* One approximation to the [harmonic sum](harmonic.md) $B$ within
  $1/(64X)$ gives an odd count $D$ in advance of the individual
  queries. This suffices for every first visit from $x$ to $y$ with
  $xy\le X$, for the escape decision on $[1,X]$, for every bounded
  orbit there through a repetition, and for synchronization of every
  pair of starts in that interval.
* One integer $C(X)$, the number of escaping components meeting
  $[1,X]$, suffices for **all** first visits on the square
  $x,y\le X$, for all the preceding decisions, and for the first
  meetings even at arbitrary lags. It gives a common box from which
  every exiting orbit among these starts escapes and never returns
  to $[1,X]$. The return prohibition concerns the smaller interval.
* The same full square can be recovered from one approximation to a
  first-power variant $\Phi_1$ of the [exit flux](flux.md), or from
  the original $\Phi=\Phi_2$. A separate weighted count needs at most
  $0.9399\log_2 X+O(1)$ bits of precision by
  [tilted compression](tilted-compression.md).

All finite searches can use identities in integers for sets of odd
positions. No rate of convergence of the harmonic sum or of the
exit bounds is assumed. We give no unconditional algorithm producing
the required approximations with the stated error. In particular the
existence of an escaping component and of any additional cycle both
remain open.

## 1. A uniform modulus from the harmonic sum

Write
$$
 F(x)=3x+2^{\nu_2(x)},\quad W_d(x)=3^d/F^d(x),\quad
 G(x)=\lim_{d\to\infty}W_d(x).
$$
The following facts are proved in [Harmonic sum](harmonic.md),
[Balance](balance.md) and [Partners](partners.md). The sequence
$W_d(x)$ decreases from $1/x$ and $0\le G(x)\le1/(x+1)$.
The limit is positive exactly on escapes. If $y=T^t x$ and
$d=J_t(x)$, then
$$
 F^d(x)=2^t y,\qquad
 G(x)=3^d2^{-t}G(y)=W_d(x)yG(y).                              \tag{1}
$$
Every odd count occurs. Synchronization $x\sim z$ means equality
$F^d(x)=F^d(z)$ at some common depth. Equivalently the two orbits
agree at some common time and have accumulated equal odd counts.

A leader at depth $d$ is the least positive start with its $F^d$
image, with no even start having that image. Write $\mathcal H$ for
the leaders at every depth, and
$$
 a(u)={\bf1}_{u\in\mathcal H}G(u),\qquad
 B=\sum_{u\ge1}a(u),\qquad R_k=1300(243/256)^k.
$$
At $d=5k$ and $1\le u<32^k$ put $v_d(u)=W_d(u)$ for a leader at that
depth and zero otherwise. Then
$$
 \sum_{u\ge32^k}a(u)\le R_k,\qquad
 U_k=R_k+\sum_{1\le u<32^k}v_{5k}(u)\downarrow B.               \tag{2}
$$
These rational upper bounds are computable. The two tests at a fixed
image $Y$ need only starts at most $Y/3^d$. On the finite block in
(2), leadership is equivalent to activity in the harmonic sum.

**Theorem 1.** For every $k\ge0$,
$$
 0\le W_{5k}(x)-G(x)\le\max(32^{-k},U_k-B)
                         \qquad\text{for every }x\ge1.          \tag{3}
$$
The same holds at every greater depth.

**Proof.** Every entry on the finite block satisfies $v_d(u)\ge a(u)$.
Subtract (2) termwise, with the remaining nonnegative tail allowance,
to get
$$
                v_d(u)-a(u)\le U_k-B.                           \tag{4}
$$
For an arbitrary positive $x$, factor
$$
                F^d(x)=2^\ell F^d(u)
$$
with $\ell$ as large as possible, then $u$ as small as possible.
There is a choice since $(0,x)$ works and $2^\ell\le F^d(x)$.
Commutation with doubling makes $u$ a leader at $d$. Indeed an even
alternative would increase $\ell$. For all $n\ge d$,
$W_n(u)=2^\ell W_n(x)$, so $G(u)=2^\ell G(x)$. If $u\ge32^k$ then
$W_d(x)\le W_d(u)\le32^{-k}$. Otherwise (4) gives
$$
 W_d(x)-G(x)=2^{-\ell}(W_d(u)-G(u))
                  \le v_d(u)-a(u)\le U_k-B .
$$
Monotonicity finishes the proof. $\square$

The estimate bounds the error at starts which have already lost
leadership, even if they have never contributed to the harmonic rows.

[Finite factorization](../../ConjectureLab/CollatzHarmonicFactor.lean) ·
[Uniform error and finite cutoff](../../ConjectureLab/CollatzHarmonicUniform.lean)

## 2. A gap at a first visit

Call a prefix of length $t$ simple if its $t$ inputs are distinct.
Its endpoint may coincide with an input. We use
$$
        W_{J_t(x)}(x)\ge \frac1{4x}
                   \quad\text{on every simple prefix}.           \tag{5}
$$
Here is a proof from [Residue, (2) and (4)](residue.md). Before
and at the first visit to 1 the weight is greater than $1/(2x)$,
by monotonicity and the strict residue bound at that visit. A
simple prefix extending further has at most two additional steps
$1\to2\to1$, multiplying the weight by $3/4$ at the first and
leaving it unchanged at the second. If the orbit never visits 1,
every input is at least 16384 by the small certificate there.
The high-segment estimate gives
$\log(1/(xW_{J_t(x)}(x)))\le461/1000<\log 2$.
In particular $G(x)\ge1/(4x)$ on every escape.

More generally, for a simple prefix ending at $y$, equations
(1) and (5) give
$$
 W_{J_t(x)}(x)-G(x)
      =W_{J_t(x)}(x)(1-yG(y))
      \ \ge\ \frac1{4x(y+1)}.                                  \tag{6}
$$
Every first visit has a simple prefix since any earlier repetition
could be removed. On a bounded orbit the left side of (6) is at
least $1/(4x)$ regardless of $y$.

**Theorem 2.** Given an integer $X\ge1$ and one rational $q$ satisfying
$|q-B|\le\epsilon=1/(64X)$, take the first $k$ for which
$$
             32^{-k}<\epsilon,\qquad U_k<q+2\epsilon, \qquad D=5k.
                                                                    \tag{7}
$$
Here $D$ denotes the selected depth. The search terminates by (2).
The following statements hold simultaneously.

1. For $xy\le X$, every first shortcut visit to $y$ uses $d<D$
   odd inputs and at most $2d+\log_2(x/y)$ steps.
2. For $x\le X$, the orbit escapes if and only if
   $W_D(x)\ge1/(4x)$. On each bounded orbit from this interval,
   a repetition precedes the odd endpoint of depth $D$.
3. For any $x,z\le X$, synchronization at any depth is equivalent
   to $F^D(x)=F^D(z)$. On an escaping orbit from the interval the
   maximizing $\ell$ and minimizing $u$ in §1 at depth $D$ are
   already final. In particular $u\in\mathcal H$.

**Proof.** By (3) and (7), $W_D(x)-G(x)<3\epsilon$ for every $x$.
A simple prefix at depth $d\ge D$ ending at $y$ with $xy\le X$
would give at least $1/(8X)$ by (6). This proves the odd-count
bound. Since $F(v)\le4v$, (1) gives the stated time bound.

For an escaping start the lower bound follows from (5) at all
times. On a bounded orbit $G(x)=0$, so $W_D(x)<3\epsilon$.
It cannot have a simple prefix ending at any time with this odd
count. In particular two inputs agree strictly before the unique
odd endpoint at this depth.

Suppose $x\le X$ escapes. For the factorization in §1 we have
$W_D(u)\ge W_D(x)\ge1/(4X)$, forcing $u<32^k$. Now (4) implies
$a(u)>0$. This proves perpetual leadership, which rules out both
a later higher power of two and a later smaller representative
at the same power. If two escaping starts synchronize later,
their factorizations at that depth coincide, hence already
coincide at $D$.

A bounded and an escaping orbit cannot meet. For two bounded
orbits which synchronize, let $t$ be the later of their first
entry times into a cycle. At this time the paths already agree.
Indeed they agree at any sufficiently late time and $T$ is
injective on the periodic vertices. From $t$ on, the difference
of the two odd counts is constant and must therefore be zero.
At the later entry time the entering path has odd count at most
$D$ by the repetition statement. Equation (1) gives equality
of restored images there and hence at $D$. $\square$

The same information even gives **every** synchronized partner
of an escaping $x\le X/4$ since $G(z)=G(x)$ forces $z<4x$.
The conclusion on bounded pairs assumes both start bounds.

[Simple prefixes](../../ConjectureLab/CollatzHarmonicSimple.lean) ·
[First visits and repetitions](../../ConjectureLab/CollatzHarmonicHorizon.lean) ·
[Simultaneous test](../../ConjectureLab/CollatzHarmonicSync.lean)

## 3. Computing the clocks without stepping along the specified orbit

The following equality is the exact form of the affine expansion
in [Position sums](positions.md). For given $x,y,t,d$ a shortcut path
with these data exists if and only if
$$
       3^d x+\sum_{j=1}^d 3^{d-j}2^{i_j}=2^t y,\qquad
                0\le i_1<\cdots<i_d<t                            \tag{8}
$$
for some set of positions, with the empty sum allowed.
Iteration gives necessity. Conversely the parity of the
equality at $t>0$ forces the prescribed first bit. Substitute
the corresponding first shortcut, remove any used position
zero and divide by two, reducing all remaining positions by
one. Induct down to $t=0$.

Use $0\le d<D$, $0\le t\le 2D+\lfloor\log_2 X\rfloor$
for the first visits in Theorem 2. Minimize $t$ for the
shortcut clock and $t+d$ for the ordinary clock at shortcut
endpoints. The two minima describe the same first endpoint
since the latter clock increases strictly along the path.
For the ordinary first visit to $y$ also take the candidate
given by the first endpoint visit to $v=(y-1)/3$, plus one
ordinary step, whenever $v$ is an odd positive integer.
Here $xv<xy$ and the same bounds apply. Empty minima are infinite.

The test for $F^D(x)$ uses (8) with $d=D$ and $y$ odd, in
the same time range, since $2^t y=F^D(x)\le 4^D X$.
That unique word recovers the bounded paths through repetition
as well. One can also enumerate the words for (2) at each
tested $k$ and compare restored images by finite arithmetic.
This option removes step-by-step simulation of the specified
orbit. It makes no claim of a cost advantage.

For the target 1 there is a more specific test, formalized together
with Theorems 1 and 2 in the modules above. For $0\le d<D$ put
$s_d=\lceil\log_2(x3^d)\rceil$ by [Residue, (2)](residue.md).
Keep $d$ precisely when
$$
       3^d x+\sum_{j=1}^d3^{d-j}2^{i_j}=2^{s_d},
          \qquad 0\le i_1<\cdots<i_d<\max(0,s_d-2).
$$
Exactly one count survives on arrival, and none otherwise. Its
ordinary date is $s_d+d$. The last two slots are excluded by the
[first-visit equation](../../ConjectureLab/CollatzDelayPositions.lean).
Indeed the first arrival ends in $4\to2\to1$ unless it has fewer
than two shortcuts. Any later arrival ends in $1\to2\to1$.
The final Lean statement is
`ConjectureLab.Collatz.OddMass.harmonic_horizon`.
It uses real inequalities for the promised input and the cut,
and natural number formulas for the output decisions.

## 4. Recovering the harmonic sum in the other direction

All assertions about Turing degrees of reals use arbitrarily
accurate rational approximations with a prescribed error bound.
Consider the two predicates
$$
 \begin{aligned}
 \mathsf R_\infty(x,y)&:\quad x\text{ escapes and }T^t x=y
                                      \text{ for some }t\ge0,\\
 \mathsf S_\infty(x,z)&:\quad x\text{ escapes and }x\sim z.
 \end{aligned}                                                   \tag{9}
$$

**Theorem 3.** The Turing degree of $B$ equals the joint degree of
(9). It also equals the joint degree of boundedness, unrestricted
shortcut reachability, and unrestricted synchronization. The last
three predicates are computably enumerable.

**Proof.** The forward reductions follow from Theorem 2. Either
description of the predicates supplies (9) and the escape status,
using $x=y$ in the first predicate if needed.

We record a useful subroutine. For an escaping $x$, take $L=32^m$.
Ask which $1\le y<L$ are visited and find the time of each positive
answer by finite search. After all these dates the entire remaining
orbit lies above or at $L$ by injectivity. At any such time $t$,
$$
    0\le W_{J_t(x)}(x)-G(x)\le R_m/x.                            \tag{10}
$$
Indeed the log of the ratio between the current and limiting
weights is a sum of $\log(1+1/(3v))$ over later odd inputs $v$,
including the input at $t$ if odd. Each term is at most $1/(v+1)$.
The [reciprocal tail bound](meetings.md#a-criterion-for-escape)
gives at most $R_m$ in total. Now use $1-e^{-s}\le s$ for $s\ge0$
and $W_{J_t(x)}(x)\le1/x$. This gives $G(x)$ to arbitrary precision.
On a bounded orbit assign zero.

On escape, $G(z)=G(x)$ for a synchronized partner, so all partners
satisfy $z<4x$ by (5). Query the finite list to decide whether $x$
is the least partner and all partners are odd. This is membership in
$\mathcal H$. Thus all atoms $a(x)$ can be computed, and (2) bounds
their tail effectively. $\square$

In particular a computable $B$ would settle the three decision
problems algorithmically. It would not by itself imply that every
start succeeds. If no orbit escapes, $B=0$, and (7) with $q=0$
is a uniform terminating procedure even in the presence of other
cycles. This is a conditional use of the procedure.

## 5. One integer for all pairs, with arbitrary lags

For an integer $X\ge1$ let $C(X)$ count the escaping components
meeting $[1,X]$. For $N\ge X$ follow each start in $[1,X]$ to its
first exit from $[1,N]$, or to the first repeated state, whichever
comes first. Both tests together take at most $N$ shortcuts per
start. An exit is identified by its actual endpoint $y>N$.
Let $C_N(X)$ count **distinct** exits.

**Theorem 4.** The integers $C_N(X)$ decrease weakly to $C(X)$ and
eventually equal it. At any $N$ with equality the following facts
hold.

1. A start $x\le X$ escapes exactly when it exits. Exiting starts
   are in the same component exactly when their first exits agree.
2. No exiting trajectory returns to $[1,X]$ after this exit.
3. All first visits among starts and targets in $[1,X]$ are decided
   inside this test. All pairs of trajectories meeting at any lags
   have a meeting in the lists recorded through exit or repetition.
   Their entire set of meeting times in both coordinates is determined
   by these lists.

**Proof.** Starts with one exit endpoint continue identically
thereafter, up to the shift of time. At a larger cutoff they either
all give the same exit or all stay in the box. Each escaping component
supplies at least one endpoint, and each endpoint belongs to just one
component. Thus $C_N(X)\ge C(X)$. Bounded orbits from our finite
list lie in some common box. In each escaping component represented
on the list, any finite family of paths has a common later vertex
by determinism. A box large enough to include the paths to these
vertices gives equality.

At equality there can be no exit of a bounded orbit, and only one
exit per escaping component. If a path again visits $z\le X$ after
exit, the first exit from $z$ is that same point, a repetition on an
escape. This proves the first two conclusions. For two exiting paths
with the same exit, the lists include a common point and no path
can repeat. After their first common point the only meetings are
those obtained by advancing both clocks by the same amount.
For bounded orbits the lists give the whole transient part and
periodic continuation. This proves the third conclusion. $\square$

The ordinary trajectories insert one state after each odd input.
For visits in the square the intermediate-state rule of §3 still
applies. In particular the intermediate state on the exiting shortcut
itself is larger than $N$. Ordinary paths in the same component meet
no later than expansion of the common shortcut exit, or are determined
by the periodic lists. All words required by the box test can be
obtained by (8) with $t=N$ and $0\le d\le N$. Evaluate the affine
partial sums at the desired indices to test the first exit and
repetition conditions.

### Exact information content

Write $\mathsf E_\infty(x,z)$ for the assertion that $x$ and $z$
are escaping starts in the same component, allowing $x=z$. The
function $C$ and this one predicate have the same Turing degree.
Indeed its answers partition the escaping members of any finite
interval, and conversely Theorem 4 says to search for $C_N(X)=C(X)$.
The same degree is obtained from the set of least members of escaping
components, whose indicator is $C(x)-C(x-1)$ with $C(0)=0$. Its
complement is computably enumerable by witnessing either repetition
or a meeting with a smaller positive start. In particular the degree
of $B$ is at most this degree by Theorem 3. We make no assertion of
strict inequality or of equality between these last two degrees.

If there are only finitely many escaping components, the set of their
least members is finite. All these predicates and reals are then
computable. This is a classical existence statement about a program
which can include the finite list. Even in this case the list is
not supplied by the argument.

The Lean proof takes an arbitrary finite list of positive integers
without repetitions, represented by a finite set. The representatives
of the distinct exits are the least listed starts giving each exit.
These representative sets decrease to the set of least listed members
of escaping components. Equality of cardinalities gives equality of
the sets. The verified conclusions include the bounded tests for
escape, reachability, meetings and ordinary arrivals at 1 when 1 is
listed. The formal proof also gives the $19/20$ power bound of §7.
The scalar and Turing-degree reductions in §§4, 6 and 7 are paper
proofs.

[First labels](../../ConjectureLab/CollatzExitLabel.lean) ·
[Least representatives](../../ConjectureLab/CollatzExitRoots.lean) ·
[Decision theorems](../../ConjectureLab/CollatzExitDecision.lean)

## 6. Two scalar exit sums

Write
$$
       g(O)=\max_{x\in O}G(x),\qquad
       \Phi_p=\sum_{O\text{ escaping}}g(O)^p,\qquad p=1,2 .
$$
A maximum exists since $0<G(x)\le1/(x+1)$ on $O$. Take its least
maximizer $r$. Any synchronized partner also maximizes, and no
even partner $2v$ is possible since $G(v)=2G(2v)$. Hence
$r\in\mathcal H$. Thus $\Phi_1\le B$, and $\Phi_2$ is exactly
the $\Phi$ of [Flux](flux.md). Its maximizing starts are also
the ray roots of [Peaks](peaks.md).

**Theorem 5.** Each $\Phi_p$ is right computably enumerable and
has the degree of $C$. One rational approximation with error at
most $1/(64X^p)$ recovers the entire box test of Theorem 4 on
$[1,X]$.

**Proof.** Set $A=32^j>X$. Use all $1\le x<A$ in the first-exit
test at $N\ge A$. At an exit $y=T^t x>N$ let $V_N(x)=3^{J_t(x)}2^{-t}/y$.
The rational upper sum is
$$
       U_{j,N}^{(p)}=R_j+
            \sum_{\text{distinct exits }y}\,
              \max_{x\text{ exiting at }y} V_N(x)^p.            \tag{11}
$$
Each escaping component whose least maximizer is below $A$ is
covered at its exit by (1). The other components cost at most
$R_j$ in total by (2). More precisely, in (11) subtract the true
peak mass from its designated exit term for the first group and
from $R_j$ for the second group. All differences are nonnegative.

At fixed $j$, let $N\to\infty$. Eventually the bounded orbits from
the finite list no longer exit and each represented escaping
component has one exit. The exit times tend to infinity on every
escaping start, so $V_N(x)\to G(x)$. The limiting sum is at most
$\Phi_p+R_j$. This proves the infimum formula over $j,N$ subject to
the displayed size conditions. Running minima give computable
upper approximations converging to $\Phi_p$.

Given $|q-\Phi_p|\le\epsilon=1/(64X^p)$, choose $j$ with
$A>X$ and $R_j<\epsilon/2$. Search for $N\ge A$ with
$U_{j,N}^{(p)}<q+2\epsilon$. It exists and gives slack less than
$3\epsilon$. Each exit from $x\le X$ has
$V_N(x)^p\ge(4X)^{-p}>3\epsilon$ by simplicity and (5). No such
term can be left unassigned in the subtraction above. Thus no
bounded orbit from $[1,X]$ can exit, and different exits from
$[1,X]$ cannot belong to one component. Theorem 4 applies.

For the converse, $C$ gives the predicates (9) and hence effective
values of $G$ by (10). Partition the escaping starts below $A$
by $\mathsf E_\infty$ and take the maximum of their $G^p$ in each
part. Their sum approximates $\Phi_p$ from below with error at most
$R_j$, accounting for all components whose least maximizer was
omitted. A finite maximum of computable reals is computable without
deciding ties. $\square$

### Using the existing flux bound directly

For $p=2$ the rational $K_N$ of [Flux, (3)](flux.md) also suffices.
In this case test all starts up to $N$. An exit $y$ comes from
one odd vertex inside the box and the even parent $2y$ lies outside.
With $s(y)=1/[y(y+1)]$ that formula reads
$$
 K_N=\sum_{z>N,\ z\text{ not an exit}}s(z)
       +\sum_{y\text{ an exit}}\max_{x\text{ exiting at }y}
                                V_N(x)^2\,\frac{y}{y+1}.        \tag{12}
$$
Each term in the second sum covers $G(x)^2$ for its starts since
$yG(y)\le y/(y+1)$. An outside peak cannot be an exit point, as
its odd parent would have $3/2$ times its weight. Assign the
peak of each escaping component to the first sum for an outside
peak or to its exit for an inside peak. Again there is slack at
least $1/(32X^2)$ if any exit from $[1,X]$ is left unassigned,
by (5) and $y/(y+1)\ge1/2$. Use
$|q-\Phi|\le1/(128X^2)$ and $K_N<q+2/(128X^2)$ with $N\ge X$.
Convergence of $K_N$ was proved in [Flux](flux.md). This variant
needs just a single varying cutoff.

## 7. Precision, translated intervals and a single weighted count

For $j\ge1$ let $L_j$ be the number of distinct pairs
$(T^h x,J_h(x))$ on $1\le x\le 2^j$, with $h=400000j$, and let
$L_0=1$. Equal labels certify membership in one component, so
$C(2^j)\le L_j$. Put
$$
   \Omega=\sum_{j\ge0}
            \frac{C(2^j)}{(j+1)(j+2)L_j}.                      \tag{13}
$$
This real lies in $[0,1]$. The tail from $j=J$ is at most $1/(J+1)$.
In particular $\Omega$ is computable from $C$. For a decreasing
upper approximation start with that tail bound and replace each of
the first $J$ counts by $\min(C_N(2^j),L_j)$ with a common
$N\ge2^J$. Increasing both cutoffs to infinity gives $\Omega$ by the
tail estimate and Theorem 4.

Take $j=\lceil\log_2 X\rceil$. A single approximation to $\Omega$
with absolute error at most
$$
        \epsilon_j=\frac1{4(j+1)(j+2)L_j}                        \tag{14}
$$
suffices. Search until an upper approximation including this
index is less than the supplied value plus $2\epsilon_j$. Every
term overestimates the true one, including the grouped tail.
An overestimate of even one in the clipped count at index $j$
would cost $4\epsilon_j$, exceeding the total slack. Use the now
exact integer $C(2^j)$ in Theorem 4, searching again with the
**unclipped** count. This proves equality of Turing degrees.

For a finite table with $X$ given, $C(2^j)$ itself needs only
$\lceil\log_2(L_j+1)\rceil$ bits in a fixed-length description.
By [Intervals](intervals.md) this is at most
$(19/20)\log_2 X+O(1)$ with an elementary effective constant.
By [Tilted compression, part 2](tilted-compression.md) it is at
most $0.9399\log_2 X+O(1)$. In (14) there is an additional
$O(\log(j+2))$ cost. In fact the proof of tilted compression admits
any exponent strictly between $0.939876$ and $0.9399$ here by its
(10) and the strict contraction in its §6. Thus the precision cost
in (14) is also at most $0.9399\log_2 X+O(1)$ bits. Its improved
asymptotic constant is ineffective, whereas the formula (14)
uses the actual finite count and no such constant.

Theorem 4 works verbatim for any specified nonempty finite list of
positive starts and targets in place of $[1,X]$, taking $N$ at least
their maximum and counting escaping components represented on that
list. In the ordinary map any visit to another listed start after
a common shortcut exit would likewise force a repetition. In
particular for any translated interval of length $X$ the integer
advice bound is uniform in the translate, given the interval.
Use the actual label count there with $h=400000j$.
This extends the type of advice bound for the first time to 1
in [Record information, §§6–7](record-information.md) to the
whole relation of visits and meetings. A target outside the list
can just be included, increasing the number of needed labels by
at most one per added target.

The elementary parts through (14) do not use a density theorem or
a statement about the distribution of real correction measures.
The improvement below $19/20$ uses the separate interval estimate,
whose arithmetic separation argument uses the subspace theorem.
All advice and precision bounds allow unrestricted computation for
decoding. They make no lower bound claim about this particular
Collatz graph.
