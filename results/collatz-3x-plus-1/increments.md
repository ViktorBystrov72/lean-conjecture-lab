# Inverse corrections and a single depth per target

For $T(2a)=a$ and $T(2a+1)=3a+2$, a path $(t,d,x,z)$ means
$T^t x=z$ with exactly $d$ odd inputs before the endpoint. All sources
and targets below are positive integers. For $3\nmid z$ put

$$
V_d(z)=\max_{(t,d,x,z)}\left(z-\frac{3^d x}{2^t}\right),\qquad
A(z)=\frac{V_z(z)}{z}.
$$

Set $A(z)=0$ on multiples of three. The index of $V$ counts odd inputs.
In particular the diagonal $A$ uses exactly $z$ odd inputs at target $z$.
At depth zero $V_0=0$. At positive depths the maximizing path with odd
source is unique, takes at most $4d$ shortcuts and has a clock
$\tau_d(z)$ depending only on $z\bmod 3^d$. The same periodicity holds
for $V_d$. See [dyadic minima](dyadic-minima.md#which-inverse-time-gives-the-minimum)
and [`opt_at` and `correction_eq`](../../ConjectureLab/CollatzIncrementCorrection.lean).
These lemmas allow both even and odd targets prime to three.
[The increment bounds](../../ConjectureLab/CollatzIncrementTernary.lean)
also cover both parities.

We prove the following statements in Lean.

* A positive shortcut cycle other than $1\leftrightarrow2$ exists
  exactly when $A(z)>3/7$ for some $z>2$ congruent to 2 or 8 modulo 18.
  Any such $z$ lies on a cycle. Every new cycle would pass the test at
  its largest vertex.
* Every escaping start $x$ forces, for **each** $B\ge x$, a target
  $B<z\le(3B+1)/2$ with $z\equiv2\bmod3$ and $A(z)\ge1/(32x)$.
  Collatz is equivalent to $A(z)\to0$ together with the absence of a
  positive cycle test above 2 in the two classes.
* At every fixed unit target $z$ (meaning $3\nmid z$), $V_d(z)$
  converges with finite total variation. The limit is $z$ on periodic
  points and strictly below $3z/7$ elsewhere. The means over full
  periods increase to a finite limit.
* For the [surviving odd fraction](dyadic-minima.md#counting-survivors)
  $P_d$, we have $3P_d/4<P_{d+1}<P_d$ for $d\ge1$.
  A different statistic, the largest relative increase at surviving
  starts, takes the value $1/27$ exactly at depths 6 through 39.
  Collatz is equivalent to infinitely many strict decreases of this
  statistic.

**The conjecture remains open.** Fixed-target convergence and
full-period averages do not control the diagonal. The finite test
below still needs a suitable bound $B$ for every requested range.
The [moving-depth argument](moving-depths.md) gives one common
sublinear depth for an entire window and a deadline for the first visit.

## A finite certificate for the first m starts

Take $B\ge m$. Check

$$
\begin{aligned}
 A(z)&\le 3/7 &&(2<z\le B,\quad z\bmod18\in\{2,8\}),\\
 A(z)&\le 1/(32m+1) &&(B<z,\quad 2z\le3B+1,\quad z\bmod3=2).
\end{aligned} \tag{1}
$$

If both rows hold then every start $1\le x\le m$ stays at most $B$
under $T$ and visits one. Conversely if Collatz holds then for each
$m$ all sufficiently large $B$ work. This uses the
[inverse slope series](inverse-mass.md) $H(z)=\sum_d 3^d/2^{C_d(z)}$,
where $C_d$ is the shortest possible clock. Each odd input contributes
one third of its remaining path slope to the affine correction. Hence

$$
3V_d(z)\le H(z)-1,\qquad A(z)\le H(z)/(z+1)\quad(3\nmid z).
$$

Under Collatz the rightmost quantity tends to zero. The first row of
(1) follows from the cycle test proved below.

To see the second row's force, take the first exit at time $t$ from
$[1,B]$ and let $z=T^t x$. The preceding states are distinct since a
repeat would prevent exit. Thus $t\le B<z$. An odd input gives the
exit, so $2z\le3B+1$ and $z\bmod3=2$. There is a source $y\le2x$
prime to three reaching $z$ in at most $t$ steps. We may use $x$ if it
is a unit. Otherwise take the first unit reached, which needs initial
halvings and at most one odd step.

For any path from such a $y$ to $z$ with $d<z$ odd inputs and slope
$g=3^d/2^s$, prepend an optimal path to $y$ with $z-d$ odd inputs.
At every positive depth the correction at $y$ is at least $1/16$.
Indeed the inverse construction gives a path of time 4 with one odd
input from a unit and we can prepend any missing odd depth. Thus

$$
V_z(z)\ge z-gy+g/16\ge z/(16y)
$$

since $gy\le z$. In particular $A(z)\ge1/(16y)\ge1/(32x)$,
as proved in [`cross_high`](../../ConjectureLab/CollatzIncrementExits.lean).
For $1\le x\le m$ this contradicts the second row of (1).
The bounded orbit must repeat and the first row rules out every
cycle except the known one.

[Transport](../../ConjectureLab/CollatzIncrementEnvelope.lean) ·
[Inverse mass comparison](../../ConjectureLab/CollatzIncrementShare.lean) ·
[Early paths](../../ConjectureLab/CollatzIncrementDiagonal.lean) ·
[First exits](../../ConjectureLab/CollatzIncrementExits.lean) ·
[Finite certificate](../../ConjectureLab/CollatzIncrementWindow.lean)

## Why a cycle appears on the diagonal

If $z$ is nonperiodic then no path ending at $z$ has an earlier
periodic point. The [simple path bound](../../ConjectureLab/CollatzSpectrumFirst.lean)
gives $(2^t z)^2<3(3^d x)^2$ for such a path. Consequently

$$
 z^2 < 3(z-V_d(z))^2,\qquad V_d(z)<3z/7.
$$

The second inequality also follows from the weak form of the first,
since $3(4/7)^2<1$.

Let $N$ be the largest vertex of a new shortcut cycle.
It is even, its predecessor is odd and prime to three, and so
$N\bmod18\in\{2,8\}$. The existing
[finite bound](../../ConjectureLab/CollatzRoundBound.lean) gives
$N\ge3145728$. For any two successive odd inputs $x,y$ on this
cycle, $3x+1,3y+1\le2N$. Write $3x+1=2^k y$. For $k=1$ we have
$2x\le N$, and for $k\ge2$ we have $2y\le N$. It follows that

$$
 \left(1+\frac1{3x}\right)\left(1+\frac1{3y}\right)
 \ \ge\ 1+\frac7{6N}=:q.
$$

Go backwards in the cycle from any vertex $z$ through
$32\lfloor N/64\rfloor$ such pairs. If the path starts at $w$ and
has slope $g$, the product of these factors is $z/(gw)$.
For $N\ge3072$, Bernoulli's inequality gives
$q^{\lfloor N/64\rfloor}\ge1+1/56$ and $(1+1/56)^{32}>7/4$.
Thus $z-gw>3z/7$. Since $w$ is prime to three, we may prepend a path
to reach any depth $D\ge N$ without reducing the correction.
In particular $V_N(N)>3N/7$.

[Pairs](../../ConjectureLab/CollatzIncrementReverse.lean) ·
[Multiplication along a segment](../../ConjectureLab/CollatzIncrementSegments.lean) ·
[Threshold](../../ConjectureLab/CollatzIncrementThreshold.lean) ·
[Two residues](../../ConjectureLab/CollatzIncrementCrests.lean)

## Comparing consecutive optimal paths

Fix $d\ge1$ and an odd unit target $z$. Write $(t,x)$ and $(s,y)$ for
the optimal clocks and odd sources at depths $d+1$ and $d$ respectively.
Let $F(x)=3x+2^{\nu_2(x)}$ and $m_d(x)$ be the
[least dyadic partner](dyadic-minima.md) of $x$ at depth $d$.
Put

$$
 r=m_d(Fx)-3x=2^{t-s}y-3x,\qquad
 V_{d+1}(z)-V_d(z)=\frac{3^d}{2^t}r .
$$

Indeed $F^{d+1}x=2^t z$ and $F^d y=2^s z$, so scaling the
shorter optimum gives $m_d(Fx)$. We have $r\le1$ from $m_d(Fx)\le Fx$.
For the other direction write $y=3j+i$ and define

| $i$ | $b(y)$ | $\beta(y)=16y-3b(y)$ |
|---:|---:|---:|
| 0 | $16j+1$ | $-3$ |
| 1 | $4(4j+1)$ | $4$ |
| 2 | $8(2j+1)$ | $8$ |

In all three cases $F^2 b(y)=16 F y$. Hence
$2^s\,16x\le 2^t b(y)$ by optimality at the longer depth. This gives

$$
 \frac{3^d}{2^s}\frac{\beta(y)}{16}
 \ \le\ V_{d+1}(z)-V_d(z)\ \le\ \frac{3^d}{2^t}.                 \tag{2}
$$

The clocks alone distinguish the four cases.

| Clock comparison | Increment |
|---|---|
| $t<s$ | $0<r<1$ |
| $t=s$ | $r=0$, $y=3x$ |
| $t=s+1$ or $s+2$ | $r=1$ |
| $t\ge s+4$ | $r<0$, $3\mid y$ |

For negative $r$, $3\mid y$. If $t\le s+3$, then
$2^{s+3-t}(-r)$ is a positive integer divisible by three, whereas
(2) makes it at most $3/2$. Equality $r=0$ requires identical
clocks by oddness. A positive increment with $t>s$ must be the
integer 1. Here $8\nmid 3x+1$ since otherwise $x\equiv5\bmod8$ and
$4(2\lfloor x/8\rfloor+1)$ is a smaller depth-one partner of $x$.
If $t<s$, oddness of $y$ rules out $r=1$. This also excludes $t=s+3$
from all cases.

[The inverse](../../ConjectureLab/CollatzIncrementLift.lean) ·
[Two optima](../../ConjectureLab/CollatzIncrementPair.lean) ·
[Sign](../../ConjectureLab/CollatzIncrementSign.lean) ·
[Clocks](../../ConjectureLab/CollatzIncrementTiming.lean) ·
[Bounds](../../ConjectureLab/CollatzIncrementDifference.lean)

## How long can the correction stay constant?

At any fixed $3\nmid z$ there are **at most two consecutive zero
differences**. The bound is sharp. At $z=211$, the optimal sources
for depths $10,11,12$ are $14913,4971,1657$, all with clock 22.
The corrections coincide at these depths for every
$z=211+3^{12}i$ with $i\ge0$ by periodicity.

For a proof, shift an even target by a sufficiently large power of
three, preserving all the corrections in question. At an odd target
the odd optimal sources retain their minima at their respective
depths. Equality of consecutive corrections forces $2^t y=2^s(3x)$,
so $s=t$ and $y=3x$. The first difference is positive. The second
cannot vanish, since $F^2x>9x+3>F(3x)$. The third cannot vanish
either. A retained odd source $y$ has $8\nmid Fy$, whence
$F^2 y\le9y+7$, while $F^3x>27x+9$.

An odd source retained for at least two steps avoids both
$5\bmod8$ and $3\bmod16$. For the second exclusion,
$F^2(16i+2)=F^2(16i+3)$. If two consecutive differences vanish,
the three sources $x,3x,9x$ in descending depth must all avoid
those classes. This leaves only $x\equiv9\bmod16$. A third zero
would require $27x\equiv3\bmod16$ to retain its minimum, which
is impossible.

[Residues](../../ConjectureLab/CollatzIncrementSixteen.lean) ·
[Equal clocks](../../ConjectureLab/CollatzIncrementEqual.lean) ·
[Three zeros excluded](../../ConjectureLab/CollatzIncrementZero.lean) ·
[Sharp family](../../ConjectureLab/CollatzIncrementConsecutive.lean)

## Three lifts at every ternary digit

Write $W_d(z)=3^d/2^{\tau_d(z)}$ and $\Delta_d=V_{d+1}-V_d$.
The bounds (2) hold for even targets too. Adding $3^{d+1}$ to an
even target makes it odd and shifts the shorter optimal source by
$3\cdot 2^s$, preserving its residue modulo three.
At the three lifts $z+3^d i$, $i=0,1,2$, the shorter sources are
$y+2^s i$. The lower coefficients in (2) are therefore a permutation
of $-3/16,4/16,8/16$. Summing over the lifts gives

$$
 \frac9{16}W_d(z)\le\sum_i\Delta_d(z+3^d i)
 \le\frac13\sum_i W_{d+1}(z+3^d i).
$$

The two positive lower bounds alone imply
$\sum_i W_{d+1}(z+3^d i)>9W_d(z)/4$ since the third weight is positive.
Only one lift can decrease, by at most $3W_d(z)/16$.

Let $U_d$ be the units in $[0,3^d)$,
$M_d=3^{-d}\sum_{U_d}V_d$, $P_d=3^{-d}\sum_{U_d}W_d$ and
$L_d=3^{-d-1}\sum_{U_{d+1}}|\Delta_d|$. Then

$$
\begin{aligned}
 3P_d/4 &< P_{d+1} < P_d,\\
 3P_d/16 &\le M_{d+1}-M_d \le P_{d+1}/3,\\
 L_d &\le P_{d+1}/3+P_d/16\le(99/100)^{2d}.
\end{aligned} \tag{3}
$$

The upper bounds use the
[exact loss and exponential estimate](dyadic-minima.md#counting-survivors).
In particular the mean converges.

[Ternary transport](../../ConjectureLab/CollatzIncrementTernary.lean) ·
[Three bounds](../../ConjectureLab/CollatzIncrementTriples.lean) ·
[Averaging](../../ConjectureLab/CollatzIncrementAverages.lean) ·
[Mean and variation](../../ConjectureLab/CollatzIncrementMean.lean)

## A limit at every integral unit

At a fixed $z$, $W_d(z)\le 3^d/2^{C_d(z)}$. These upper bounds are
summable, even on a cycle, by the [inverse mass theorem](inverse-mass.md).
Equation (2) bounds the positive and negative parts of $\Delta_d(z)$
by $W_{d+1}(z)/3$ and $3W_d(z)/16$ respectively. Thus
$\sum_d|\Delta_d(z)|<\infty$. Write $V(z)=\lim_d V_d(z)$.

In fact $V(z)$ is the supremum of the corrections of all finite paths
from **unit sources**, over all odd counts. No such path attains
the supremum. For a path $y\to z$ from a unit with slope $g$, prepending
an optimal path into $y$ and passing to the limit gives

$$
 V(z)\ge z-gy+gV(y)>z-gy
$$

since $V(y)\ge1/16$. Conversely, remove the first shortcut of an optimal
path of positive depth $d$. Its odd source moves to a unit, and the
correction decreases by just $W_d(z)/3$, tending to zero.

With $v=(2z-1)/3$, the limiting equation is

$$
 V(z)=\max\left\{\frac{V(2z)}2,\frac{1+3V(v)}2\right\}
$$

where the second entry is included only for an integral unit $v$.
This follows by taking the last step of a path from a unit.
The fraction $V(z)/z$ is nondecreasing along paths from unit sources.
On a cycle, use a full lap of slope $g<1$ to get
$0\le z-V(z)\le g(z-V(z))$. Hence $V(z)=z$.
Off cycles, the weak square inequality above gives $V(z)<3z/7$.

[Pointwise convergence](../../ConjectureLab/CollatzIncrementVariation.lean) ·
[Supremum](../../ConjectureLab/CollatzIncrementSupremum.lean) ·
[Last step](../../ConjectureLab/CollatzIncrementParents.lean) ·
[Cycle gap](../../ConjectureLab/CollatzIncrementCycles.lean)

## A decreasing maximum with exact plateaus

For $D\ge1$ assign an odd $x>1$ with no dyadic drop at depth $D$ the rate

$$
 R_D(x)=\max\{0,(m_{D-1}(Fx)-3x)/x\}.
$$

Give all other starts rate zero. Write $K_D=\max_x R_D(x)$.
In Lean `rate d` and `maximum d` use $d=D-1$.
Each rate is nonincreasing and eventually constant, by the
[attainment theorem](dyadic-minima.md#attainment-over-all-depths).
Also $R_D(x)\le1/x$ for $x>0$. When $2^{D+1}\mid x+1$ the initial
odd run gives equality for $x>1$. Thus the maximum is positive and
can be taken over $x\le2^{D+1}-1$.

To see why a missed visit forces a positive limiting rate, put
$m(n)=\min_d m_d(n)$ and start from any $n>0$ missing one.
For all sufficiently large $j$ we have

$$
 m(F^j n)>3^j n .
$$

Indeed, apply the [spectrum cutoff](spectrum.md) after a late cut.
All synchronized partners of $F^j n$ eventually exceed any earlier
restored height rescaled by $3^j$. The bound holds uniformly under
binary scaling. For a partner of $2^k F^j n$, take its first $k$
shortcuts and use the unscaled bound at the correspondingly later
odd count. The earlier height $Fn/3>n$ gives the displayed strict
inequality. Since $m(n)\le n$, some $w=F^i n$ has $m(Fw)>3m(w)$.
This property is invariant under doubling and synchronization.
Taking a minimizing partner of $w$ and removing initial halvings
gives an odd $x>1$ missing one with $m(x)=x$ and $m(Fx)>3x$.
It has a positive limiting rate.

Conversely such a positive limit requires survival at every depth,
which for an odd $x>1$ precludes a visit to one. For any fixed $c>0$
only finitely many starts can ever contribute at least $c$.
So if a positive limiting rate occurs, $K_D$ eventually becomes
constant with a fixed maximizing source. Otherwise $K_D\to0$.
Equivalently, Collatz holds exactly when $K_D$ decreases strictly
infinitely often.

[Finite minima](../../ConjectureLab/CollatzIncrementValue.lean) ·
[Late cuts](../../ConjectureLab/CollatzIncrementCut.lean) ·
[Height comparison](../../ConjectureLab/CollatzIncrementRise.lean) ·
[Stable minima](../../ConjectureLab/CollatzIncrementLimit.lean) ·
[Positive witness](../../ConjectureLab/CollatzIncrementWitness.lean) ·
[Rates](../../ConjectureLab/CollatzIncrementRate.lean) ·
[Stabilization](../../ConjectureLab/CollatzIncrementStable.lean) ·
[Odd runs](../../ConjectureLab/CollatzIncrementRun.lean) ·
[Maximum](../../ConjectureLab/CollatzIncrementMaximum.lean) ·
[Plateau](../../ConjectureLab/CollatzIncrementPlateau.lean) ·
[Criterion](../../ConjectureLab/CollatzIncrementCriterion.lean)

### The source 27

Lean proves **$K_D=1/27$ if and only if $6\le D\le39$**.
In `plateau27` the range is $5\le d\le38$ because $K_D$ is
`maximum (D-1)`. The depths in `Drop D` and the table use $D$ directly.
At depth 5 the rate at 9 is $1/9$. Every smaller odd source
$1<x<27$ has dropped by depth 6. At depth 39 the source 27 survives,
and the odd part of $F(27)=2\cdot41$ survives at depth 38.
This gives the full rate $1/27$ at the last depth. Monotonicity
then covers the interval. The first drops for 27 and 41 have the
following witnesses, with $F^D x=2^t\cdot5$, $F^D y=2^{t+37}\cdot5$
and $y<2^{37}x$.

| $x$ | $D$ | $t$ | $y$ |
|---:|---:|---:|---:|
| 27 | 40 | 66 | 3569835538891 |
| 41 | 39 | 65 | 5354753308337 |

Consequently $K_D\le1/29$ for $D\ge40$. The previously verified
first visits below 3145728 also give $K_D\le1/3145729$ for $D\ge9169$
(the hypothesis of `range_bound` is $9168\le d$).

[Reciprocal equality](../../ConjectureLab/CollatzIncrementFull.lean) ·
[Boolean test](../../ConjectureLab/CollatzIncrementCheck.lean) ·
[First drops](../../ConjectureLab/CollatzIncrementExample.lean) ·
[Plateau and bounds](../../ConjectureLab/CollatzIncrementInterval.lean)

## Exact comparisons and reproduction

To test $x/2^t\ge a/b$ for every path to $z$ with $d$ odd inputs
and time at most $k$, reverse the last shortcut. Try $2z$ and, if
$z\equiv2\bmod3$, the odd parent $(2z-1)/3$. In both branches double
$a$ and decrease $k$. Decrease $d$ only in the odd branch.
The whole subtree passes as soon as

$$
 3^d(2^d a+b)\le b\,2^d(z+1).
$$

This follows from the affine upper bound $(3/2)^d-1$ for the
correction. For $d=0$ compare $a\le bz$ directly. Positive odd
count at time zero or at a target divisible by three is impossible.
At a unit target the optimum has time at most $4d$, so that cutoff
suffices. For $A(z)\le a/b$ with $0\le a\le b$ and $b>0$ use the
normalized source threshold $(b-a)z/(b3^z)$ at depth $z$.

[Pruning](../../ConjectureLab/CollatzIncrementPrune.lean) ·
[Correctness of search](../../ConjectureLab/CollatzIncrementSearch.lean) ·
[Integer comparisons](../../ConjectureLab/CollatzIncrementBoolean.lean) ·
[Small examples](../../ConjectureLab/CollatzIncrementSamples.lean) ·
[Audit](Audit.lean)

Run in this directory. Inverse search has exponential worst-case
time. The `--changes` calculation also stores full rows.

```sh
python3 -B verify_increments.py --drops 3 5 7 9 11 13 15 17 19 21 23 25 27 41
python3 -B verify_increments.py --changes 12
python3 -B verify_increments.py --test 8 3 7
python3 -B verify_increments.py --window 2 2
python3 -B verify_increments.py --window 3 3
python3 -B -m unittest -v test_increments
```

The test at 8 passes. At $m=B=2$ both rows of (1) are empty.
At $m=B=3$ the second row fails since $A(5)=373/2560>1/97$.
A failed window leaves the visit question undecided.

The [Python program](verify_increments.py) reports the variation
from the preceding row. The counts classify $r$ at depths $D$ and
$D-1$. The [tests](test_increments.py) also compare the inverse cut
with direct paths and the diagonal test with exact rational arithmetic.

| $D$ | $M_D$ | $L_{D-1}$ | $r<0$ | $r=0$ | $0<r<1$ | $r=1$ |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 25/64 | 15/64 | 2 | 0 | 0 | 4 |
| 4 | 613/1024 | 315/2048 | 14 | 4 | 0 | 36 |
| 7 | 1697471/2097152 | 199245/2097152 | 318 | 168 | 8 | 964 |
| 12 | 17679356017/17179869184 | 918610311/17179869184 | 74746 | 42852 | 6304 | 230392 |
