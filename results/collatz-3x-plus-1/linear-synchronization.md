# Synchronizing consecutive Collatz starts in linear time

A block of $2^n$ consecutive integers can merge in $O(n)$ shortcuts
even with the low $n$ bits of its left endpoint prescribed. The order
in $n$ is optimal. We choose the remaining bits. This freedom is the
reason the result does not prove convergence of every Collatz orbit.

## Statements

Let $T(2v)=v$, $T(2v+1)=3v+2$. Write $u_t(x)$ for the number of odd
inputs among the first $t$ shortcuts. The label of $x$ at $t$ is
$(u_t(x),T^t x)$. Equal labels mean equal states at the same shortcut
time and the same ordinary time. All subsequent labels then agree.

For $n\ge 2^{768}$, put $t=10^{22}n$. For **every** $b\le n$,
$r<2^b$ and $D+1\le2^n$ there exists $y<2^t$ such that
$y\bmod 2^b=r$ and

$$
 x\equiv y\pmod{2^t}
 \quad\Longrightarrow\quad
 \forall\,0\le i\le D,\quad
 (u_t(x+i),T^t(x+i))=(u_t(x),T^t x).                         \tag{1}
$$

All parameters and starts here are nonnegative integers. The same
assertion holds for **every** $n\ge1$ with $t=K n$,
$K=10^{22}2^{768}$, by applying the large case at $2^{768}n$.
Both constants are deliberately loose.

* Given $d,w\ge t$, we can extend the class to one modulo $2^{d+w}$
  where synchronization at time $d+w$ uses exactly $d$ odd and $w$
  even inputs. The ordinary time is $2d+w$.
* Let $p(D)$ be the minimum common odd count over all successful
  blocks of length $D+1$ at any time. Then
  $n\le p(2^n-1)\le K n$. Indeed one start is $-1\bmod 2^n$ and
  begins with $n$ odd inputs. The [necessary conditions](biased-fusion.md)
  give $t\ge n$ and $2^{t-d}>3^{n-1}$ for a synchronized block of
  this width. Both the least common odd count and the least shortcut
  time are therefore of order $\log(\text{width})$.
* The [uniform sampling law](synchronization.md) still has a quadratic
  scale in $n$ for success probability bounded away from zero. The
  linear construction below makes a sequence of deliberate choices.

[Uniform and prescribed counts](../../ConjectureLab/CollatzLinearSyncUniform.lean) · [All sizes and minimum](../../ConjectureLab/CollatzLinearSyncMinimum.lean) · [Lower bounds](../../ConjectureLab/CollatzTiltLower.lean)

## Blocks in every long interval

Fix $n\ge1$, $t=Kn$, $M\ge1$, $D+M\le2^n$, and a residue $r\bmod M$.
Choose any precision $H\ge0$. In **every** integer interval

$$
 [A,\ A+27\cdot 3^H 6^t),\qquad A\ge0,                     \tag{2}
$$

there is a whole block $x,\ldots,x+D$ with $x>0$, $x\equiv r\bmod M$
and the following properties.

1. The block synchronizes at $t$. All its members have identical
   [binary readings](binary-readings.md) and the same first-visit
   tests for 1 at every time, including the possibility of no visit.
2. The leading ternary digits of $T^j(x+i)$ agree across the block for
   every $j\ge0$. Through time $t$ the common truncation is explicit.
   For some integer $a\ge3^H 2^t$ and all $j\le t$,

   $$
   \left\lfloor\frac{T^j(x+i)}{3^{u_j(x+i)+t+2}}\right\rfloor
     =\left\lfloor\frac{a}{2^j}\right\rfloor\ge3^H.
   $$

   Later the states themselves agree.
3. Put $F(v)=3v+2^{\nu_2(v)}$ for $v>0$. At every $j\ge0$ the
   integer $\lfloor F^j(x+i)/2^t\rfloor$ is independent of $i$
   and at least $2^H$.

In particular we can retain $H$ leading digits in each base. At fixed
$M$ and $H=n$ the required interval length grows polynomially in the
block width when we take $n=\lceil\log_2(D+M)\rceil\ge1$.

To see this, first choose a synchronized seed of length $D+M$.
Put $U=3^{t+2}$. For any $a\ge 3^H 2^t$, shift the seed to the first
representative of its class at or above $aU$. Move right by fewer
than $M$ more places to select the required residue and keep $D+1$
starts. All of them lie in $[aU,aU+2\cdot 2^t)$, hence share the
prefix $a$ after removing $t+2$ trits. The identity

$$
 \lfloor T^j v/3^{u_j(v)}\rfloor=\lfloor v/2^j\rfloor
$$

gives the common ternary truncation. The [binary quotient identity](../../ConjectureLab/CollatzDualCommon.lean)
applies once two labels agree. Here $x\ge9\cdot 2^t$, so the
[full reading and clock result](../../ConjectureLab/CollatzSyncReadings.lean)
applies too. Finally take $a=3^H2^t+\lfloor A/U\rfloor+1$.
Then $aU\ge A$ and $aU+2\cdot2^t\le A+27\cdot3^H6^t$.

[Digit identities](../../ConjectureLab/CollatzLinearSyncDigits.lean) · [Placement](../../ConjectureLab/CollatzLinearSyncPlacement.lean) · [Interval bound](../../ConjectureLab/CollatzLinearSyncIntervals.lean)

## Simultaneous first arrivals

There are absolute integers $C,J_0$ such that for all $n\ge1$ the
[clustered first-arrival theorem](bounded-routing.md) holds whenever

$$
 d\ge C n (\lfloor\log_2 n\rfloor+4)^{J_0},\qquad
 t\ge\lfloor419d/210\rfloor-\lfloor d/250000\rfloor.
$$

For any positive $z$ prime to three and any residue $r\bmod 2^n$,
at least $2^{\lfloor d/165\rfloor}$ disjoint intervals of length
$2^n$ have left endpoints in that class. Every member $y$ first
reaches $z$ from above at ordinary time $t+d$ with $d$ odd inputs
and satisfies
$0\le2^t z-3^d y<2^{\lfloor419d/210\rfloor-\lfloor d/500000\rfloor}$.

Indeed (1) with equal prescribed counts $Kn,Kn$ supplies the
synchronized prefix. The precision needed in the inverse construction
is now linear in $n$. The remaining logarithmic factors come from
the bound on total time in the [bounded inverse steps](../../ConjectureLab/CollatzRouteScale.lean).
This still selects special starts for every target.

[Prefix and overhead](../../ConjectureLab/CollatzLinearSyncAppend.lean) · [First arrivals](../../ConjectureLab/CollatzLinearSyncWindows.lean)

## Proof of (1)

### Reduce the number of distinct labels

Take $t_0=201n$. Sample $x$ uniformly below $2^{t_0}$ subject to
$x\bmod2^b=r$. Write $S$ for the set of distinct labels of $x+i$,
$0\le i\le D$, at $t_0$. For each $b\le s<200n$, make a list of
labels by starting at

$$
 \lfloor3^k x/2^s\rfloor+i,\qquad 0\le k\le s,\quad 0\le i\le128,
$$

with initial count $k$ and applying $t_0-s$ shortcuts. Include the
base $i=0$ of the next cell $k=s+1$. The [local comparisons](../../ConjectureLab/CollatzSyncCell.lean)
at a cell, when successful, identify all its labels with its base
and the next base. A failed cell adds at most 130 distinct labels.
Thus the list has at most $1+130R_s$ different labels, where $R_s$
is the sum of the comparison costs in that row.

Let $B$ be the event that some start has more than $122n$ odd inputs
in the first $200n$ steps. Outside $B$, the [visit bound](../../ConjectureLab/CollatzSyncVisits.lean)
puts each label in more than $2n$ lists before dropping the first $b$
times. Counting appearances and using $|S|\le2^n$ on $B$ gives

$$
 n|S|\le200n+130\sum_{s=b}^{200n-1}R_s+n2^n\mathbf1_B.
$$

The [conditional mean bound](../../ConjectureLab/CollatzLinearSyncMean.lean)
now gives $L\,\mathbb E|S|\le 2^{200}n$ for integers $L\le n$ with
$L^2\le n$. Here the last $n$ steps beyond the visits allow the
comparison estimate at scale $L$. Take

$$
 J=100(\lfloor\log_2 n\rfloor+4),\qquad
 L=2^{200}10^{42}J^2 .
$$

For $n\ge2^{768}$ the inequality $L^2\le n$ follows from
$2^{400}10^{92}(k+4)^4\le2^k$ for $k\ge768$, by induction.
Choose a realization with

$$
                 10^{42}J^2 |S|\le n.                        \tag{3}
$$

[Cells](../../ConjectureLab/CollatzLinearSyncGrid.lean) · [List size](../../ConjectureLab/CollatzLinearSyncStrip.lean) · [Appearances](../../ConjectureLab/CollatzLinearSyncVisits.lean) · [Count](../../ConjectureLab/CollatzLinearSyncLabels.lean) · [Choice](../../ConjectureLab/CollatzLinearSyncPrefix.lean) · [Cutoff](../../ConjectureLab/CollatzLinearSyncCutoff.lean)

### Control all smaller counts with the same bit

A row $P=(a,v)$ in $S$ responds to $s$ new bits encoding $z$ by

$$
 P\longmapsto
 (a+u_s(3^a z+v),T^s(3^a z+v)).
$$

This is the [affine identity](../../ConjectureLab/CollatzSyncNode.lean)
for changing a start by a multiple of the current binary period.
Use the same $z$ for every row and [discard duplicates](../../ConjectureLab/CollatzLinearSyncSet.lean) after each
operation. Let $R=(b',y)$ be a row with maximal count. First suppose
the maximum is unique. Give the bit making the input to $R$ even
probability $p=(1+10^{-6})/2$, and the other bit probability
$q=1-p$. The image of $R$ still has maximal count, possibly tied.

For another row $P$, put $g=b'-a>0$. Write
$\delta_j=\nu_2(3^j-1)$ for $j>0$ and set $\delta_0=2$.
Let $c$ be the largest $h\le\delta_g$ such that
$3^g v\equiv y\bmod 2^h$. Set $c=0$ when $g=0$.

* If $v,y$ have different parity, the gap moves to $g-1$ or $g+1$
  with probabilities $p,q$. At the next gap $j$, the new $c$ is at
  most $\delta_j$.
* If they have the same parity, the gap stays put. The [congruence
  calculation](../../ConjectureLab/CollatzTiltWaiting.lean) gives
  $\mathbb E c'\le c-1/4$.

Set $G=10^{22}n$. The [delay bounds](../../ConjectureLab/CollatzCountDelay.lean)
give $\delta_j\le J$ for $j\le G+1$ and
$\sum_{j=1}^m(\delta_j+1)\le7m/2$. Choose slopes backwards by

$$
 A_G=0,\qquad p A_j-q A_{j+1}=2+4(\delta_j+\delta_{j+2})
 \quad(0\le j<G).
$$

Take $F_0(g)=\sum_{j<g}A_j$ and $V(P,R)=F_0(g)+4c$. The recurrence
gives $0\le A_j\le10^7 J$. Summing it gives the stronger cumulative
bound $F_0(g)\le10^{13}(g+J)$ since the delays have a linear sum
and only one upper boundary slope remains. Consequently

$$
 0\le V\le10^{14}(g+J),\qquad \mathbb E V'+1\le V .
$$

Indeed in the moving case the expected drop of $F_0$ is
$2+4(\delta_{g-1}+\delta_{g+1})$, enough even after replacing $c$
by its new value. In the waiting case the drop comes from $4c$.
A bound $O(gJ)$ on the initial score would have cost an extra
logarithm here.

[Slopes](../../ConjectureLab/CollatzLinearSyncSlope.lean) · [Sum](../../ConjectureLab/CollatzLinearSyncDistance.lean) · [Gap and score](../../ConjectureLab/CollatzLinearSyncScore.lean) · [Drift](../../ConjectureLab/CollatzLinearSyncDrift.lean) · [Constants](../../ConjectureLab/CollatzLinearSyncConstants.lean)

### Resolve ties and bound the cost of each choice

Use a common real center $\xi$, initially zero, updated to
$(\xi+z)/2^s$. The residual $e_P=v-3^a\xi$ stays nonnegative.
A one-bit step with input parity $l$ changes it to $(3^l e_P+l)/2$.
For $U=\sum_{P\in S}\sqrt{e_P}$, the same biased law gives
$\mathbb E U'\le0.99U+|S|$. If all residuals are at most $2^h$,
some choice of $100h$ bits leaves $U'\le102|S|$ by geometric decay.
Apply this once with $h=403n$ to the initial family. Counts now
stay below $50000n$ at the start of the next stage.

Suppose two rows have the maximum count and $U\le n^2$. Their
endpoints differ by at most $n^4<2^{4J}$ because the center cancels.
The [equal-count merger](../../ConjectureLab/CollatzAffineFusion.lean)
uses $12J$ bits to identify them. All residuals are then at most
$2^{17J}$ since $e+1$ grows by a factor at most two per bit.
Choose a further $1700J$ bits to reduce $U$ as above. This operation
uses $1712J$ bits and loses at least one row.

At operation number $k$, starting from zero, use the quantity

$$
 w=k+10^{12}J^2|S|-10^{21}n,\qquad
 W= U+\sum_{P\in S\setminus\{R\}}(V(P,R)+w)_+^2 .
$$

Here $x_+=\max(x,0)$. For either kind of maximum we can choose
one operation with $W'\le W+10^{16}J^2|S|$.

* **Unique maximum.** The shift $w$ increases by at most one.
  Put $Y=V'-V+1$. Then $\mathbb E Y\le0$ and
  $Y^2\le10^{15}J^2$ by the [slope and delay bounds](../../ConjectureLab/CollatzLinearSyncShift.lean). Use
  $(x+Y)_+^2\le x_+^2+2x_+Y+Y^2$ and sum over the rows.
  Including $U'$ and choosing the better of the two bits gives
  the claim. Repeated images can be removed from a nonnegative sum.
* **Tie.** Merge $R$ with another maximum as above and select a new
  maximum. After any $s$ bits every gap to the maximum has increased
  by at most $s$. Hence the increase in each score is bounded by
  $(s+1)10^7J$. For $s=1712J$ the drop of at least
  $10^{12}J^2-1$ in $w$ covers this amount. All images already come
  from $S\setminus\{R\}$, so no new square needs to be counted.
  The new $U$ is at most $102|S|$.

[Residuals](../../ConjectureLab/CollatzLinearSyncRoots.lean) · [Decay](../../ConjectureLab/CollatzLinearSyncSmooth.lean) · [Equal counts](../../ConjectureLab/CollatzLinearSyncEqual.lean) · [Tie](../../ConjectureLab/CollatzLinearSyncTie.lean) · [Squares](../../ConjectureLab/CollatzLinearSyncSquare.lean) · [Shift](../../ConjectureLab/CollatzLinearSyncBarrier.lean) · [Sum](../../ConjectureLab/CollatzLinearSyncEnergy.lean) · [Unique maximum](../../ConjectureLab/CollatzLinearSyncStrict.lean) · [Change of maximum](../../ConjectureLab/CollatzLinearSyncCharge.lean)

### Finish within the linear horizon

Let $m$ be the size in (3), before the first reduction of residuals.
Initially all shifted squares vanish by the bound on $V$. Through
$k_*=(10^{21}+1)n$ operations,

$$
 U\le W\le102m+k_*10^{16}J^2m<n^2
$$

by (3). This justifies every use of the tie operation. At the end
$w\ge n$, so a second row would contribute at least $n^2$ on its own.
Only one row remains. The total digit count, including prefix selection
and the initial reduction, is at most
$201n+40300n+k_*+1712Jm\le G$. Each long operation has removed a
row. Pad to time $G$ and use invariance under shifts by $2^G$ to
obtain (1).

[One operation](../../ConjectureLab/CollatzLinearSyncStep.lean) · [Iteration](../../ConjectureLab/CollatzLinearSyncIteration.lean) · [Initial and total bounds](../../ConjectureLab/CollatzLinearSyncInitial.lean) · [Merge](../../ConjectureLab/CollatzLinearSyncReduction.lean)

## Reproduction

Run from this directory. The first command examines full binary
periods up to the specified limit and is practical only at small sizes.

```sh
python3 -B verify_linear.py --first 3 18
python3 -B verify_linear.py --place 1680 16 6 1000000 5 3 2
python3 -B verify_linear.py --decrease 8 0 2 2 2
python3 -B verify_linear.py --decrease 8 0 2 2 3
python3 -B -m unittest test_linear
```

For width eight these are the first successful times in each class
and the least witnesses at those times. The entries are finite
calculations. The proof of (1) uses none of them.

| Residue modulo 8 | Shortcuts | Left endpoint |
| ---: | ---: | ---: |
| 0 | 15 | 1680 |
| 1 | 15 | 1681 |
| 2 | 16 | 10642 |
| 3 | 16 | 10643 |
| 4 | 17 | 7092 |
| 5 | 18 | 15277 |
| 6 | 18 | 1494 |
| 7 | 18 | 156591 |

Using the first seed at time 16, the placement example gives six
starts beginning at $6169767755056784\equiv 2\bmod3$. Their common
ternary prefix is the integer $15925249$ after removing 18 trits.
They share label $(6,68630381674750)$. The two exact one-bit score
drops are $999999/500000$ and $4000001/500000$ for a wait and a move.

[Python checks](verify_linear.py) · [Tests](test_linear.py) · [Lean audit](Audit.lean)
