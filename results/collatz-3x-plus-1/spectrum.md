# Synchronized partners at two adjacent cutoffs

Let $T(2r)=r$ and $T(2r+1)=3r+2$ be the shortcut map. Put
$F(x)=3x+2^{\nu_2(x)}$ for positive $x$. If $a_t(x)$ counts the odd
inputs of $T$ in the first $t$ steps, then $F^{a_t(x)}x=2^tT^t x$.
See [the restored map](../../ConjectureLab/CollatzLowBit.lean).

For $n>0$ and nonnegative integers $B,k$, consider the finite count

$$
C_n(B,k)=\#\{1\le y<B2^k:F^k y=2^k F^k n\}.
$$

Here $F$ commutes with doubling. Thus the count compares $y$ with
$2^k n$ at a common depth. No stopping time has to be known.

## Main results

Write $L_n(k)=1+C_n(n,k)$. The added one includes the start $2^k n$
itself, which the strict cutoff excludes.

* **Adjacent integers.** The Collatz conjecture is equivalent to the
  following assertion. For every $n\ge5$, there are arbitrarily large
  $k$ with
  $$
  C_n(n+1,k)\le (k+1)L_n(k).                                      \tag{1}
  $$
  If $n$ reaches one, (1) holds for all sufficiently large $k$.
  At the least positive exception, it would fail for all sufficiently
  large $k$. See [the reduction](../../ConjectureLab/CollatzSpectrumJump.lean).
* **One fixed start.** Replace $n+1$ by $B_n=n+\lfloor n/5\rfloor$.
  For every $n>0$, the truth value of this comparison eventually
  agrees with whether $n$ reaches one. On any orbit missing one,
  for each integer $A\ge0$, eventually
  $$
  C_n(B_n,k)>A(k+1)^{1720599}L_n(k).
  $$
* **Repetition versus escape.** The count $C_n(2n,k)$ has a polynomial
  upper bound in $k$ exactly when the orbit repeats. On escape this
  count is at least $2^{\lfloor k/5\rfloor}$ at every $k$.
  See [the pointwise theorems](../../ConjectureLab/CollatzSpectrumPointwise.lean).

The conjecture remains open. In particular we have no proof that (1)
recurs for every $n$. Finite comparisons can give the wrong answer for
arbitrarily long intervals of depths, even for starts known to reach one.

## Decomposing the count

Write $x\sim y$ when $F^i x=F^i y$ for some $i\ge0$. Equivalently the
two shortcut orbits agree at some common time with equal odd counts.
See [synchronized partners](partners.md) and
[the equivalence relation](../../ConjectureLab/CollatzPrimitive.lean).
Write $P_n(B,k)$ for the count obtained by replacing the fixed depth in
$C_n$ with $y\sim 2^k n$.

Define the finite rows

$$
R_j=\{1\le w<B3^j:w\sim F^j n,\quad j>0\Rightarrow 3\nmid w\}.
$$

For the [path census](census.md), $A(k,j,w)$ is the number of positive
$y$ with $T^k y=w$ and $a_k(y)=j$. At this cut,
$\lfloor y/2^k\rfloor=\lfloor w/3^j\rfloor$. Applying $F^j$ and cancelling
$2^k$ preserves the relation $\sim$. Every positive odd count forces a
target prime to three. The disjoint decomposition gives

$$
P_n(B,k)=\sum_{j=0}^k\ \sum_{w\in R_j} A(k,j,w).                   \tag{2}
$$

See [the cut](../../ConjectureLab/CollatzSpectrumRows.lean) and
[the sum](../../ConjectureLab/CollatzSpectrumDecompose.lean).

A fixed $w\in R_j$ contributes its entire fibre even to $C_n(B,k)$
once $k\ge j+i$, where $i$ witnesses $w\sim F^j n$. If all rows
above $D$ are empty, a single depth suffices at **all** binary scales
by taking the maximum of these finitely many budgets. In particular
$C_n(B,k)=P_n(B,k)$ eventually. See
[uniform stabilization](../../ConjectureLab/CollatzSpectrumStable.lean).

## Which cutoffs have finite support?

Put $Q_j=F^j n/3^j$. These heights increase strictly.
The following conditions are equivalent.

1. $B<Q_m$ for some $m$.
2. Only finitely many rows are occupied.
3. $C_n(B,k)=O((k+1)^D)$ for some nonnegative integer $D$.

If the first condition fails, $Q_j<B$ for **every** $j$, including
when the heights tend to $B$. Hence $F^j n\in R_j$ for every $j$.
All synchronized starts already satisfy the cutoff. Given $5d\le k$,
choose $t$ with $a_t(n)=d$. For $d>0$ the unit target $T^t n$ admits
$2^d$ inverse paths with $d$ odd steps in time $k+t\ge6d$ by
[the inverse tree](../../ConjectureLab/CollatzInverseLabels.lean). They agree at restored depth
$d\le k$. The original start handles $d=0$. This proves the
[exponential lower bound](../../ConjectureLab/CollatzSpectrumAbundance.lean).

Conversely suppose $B<Q_m$.

* **Escape.** On a nonrepeating orbit the positive
  [survival weight](../../ConjectureLab/CollatzPrimitiveWeights.lean)
  makes a fixed positive $z$ possible at most once as a pair of exponents
  $F^i n\sim2^t z$. Indeed the ratio of the weights is $2^t/3^i$.
  If $w\sim F^j n$ and $T^t w=z$, take $i=j+a_t(w)$. Thus all future
  states of every such $w$ eventually avoid any fixed finite set,
  uniformly as $j$ increases. These orbits are themselves nonrepeating.
  The [uniform growth estimate](../../ConjectureLab/CollatzPartnerRatio.lean)
  gives $LF^i w\le(L+1)3^i w$ simultaneously for every $i$, with
  $L=B3^m+1$, for all sufficiently large $j$. At a meeting,
  $F^i w=F^{i+j}n\ge3^{i+j-m}F^m n$. Since
  $LF^m n>(L+1)B3^m$, this rules out $w<B3^j$.
  See [avoidance](../../ConjectureLab/CollatzSpectrumAvoid.lean)
  and [the cutoff](../../ConjectureLab/CollatzSpectrumEscape.lean).
* **Repetition.** Eventually $F^j n=2^t v$ with $v$ on a cycle.
  Whenever $2^t v\sim w$, one has $(2^t v)^2<3w^2$.
  For a first synchronized meeting by time $t$ both paths only halve,
  so $w=2^t v$. For a later meeting $w$ cannot enter a cycle before
  that meeting. Otherwise injectivity on the periodic points would
  move the synchronized meeting earlier. The
  [rounding bound](rounding.md) on the resulting simple prefix gives
  the square inequality. Since $Q_j$ is unbounded on repetition, no row
  survives once the cycle has been entered and $Q_j\ge2B$.
  See [the first meeting](../../ConjectureLab/CollatzSpectrumFirst.lean),
  [the ratio](../../ConjectureLab/CollatzSpectrumRatio.lean) and
  [the stopping rule](../../ConjectureLab/CollatzSpectrumPeriodic.lean).

This proves the [support threshold](../../ConjectureLab/CollatzSpectrumThreshold.lean).
On escape the same rounding bound applied to every prefix gives
$Q_j<\sqrt3\,n$, which explains the test at $2n$. The cutoff $B=n$
always lies below $Q_1$, regardless of the future orbit.

## Exact degrees and leading terms

For any $D\ge0$,

$$
C_n(B,k)=O((k+1)^D)
\quad\Longleftrightarrow\quad R_j=\varnothing\ \text{for every }j>D.
$$

Indeed each $w\in R_j$ contributes at most
$(3D+1)^D(k+1)^D$ to (2) if $j\le D$. In the other direction the
binomial lower bound for that fibre gives, for all sufficiently large $k$,

$$
(k+1)^j \le 2^j j!\, (2\cdot3^{\max(j-1,0)})\,C_n(B,k).
$$

Thus a single point with $j>D$ eventually beats every proposed bound
of degree $D$. These arguments give the third equivalence above.
See [upper](../../ConjectureLab/CollatzSpectrumUpper.lean) and
[lower](../../ConjectureLab/CollatzSpectrumLower.lean) estimates.

Take $D$ least, using degree zero also for an empty sum.
If $D>0$, put $h=2\cdot3^{D-1}$. On each progression $k=r+hq$,
(2) is a polynomial in $q$ in the binomial basis with nonnegative
integer coefficients, by [Newton interpolation](../../ConjectureLab/CollatzSpectrumNewton.lean).
For $D=0$ it is constant. The formula for $P_n$ holds at all depths,
and for $C_n$ at all sufficiently large depths. With
$\Delta f(k)=f(k+1)-f(k)$ we have, eventually for $D>0$,

$$
\Delta^{D-1}\big(C_n(B,k+h)-C_n(B,k)\big)=|R_D|.
$$

In fact the full-period increment of each fibre is a sum of
$\binom{k}{b}$ with $b<j$ and coefficient $A(h,j-b,w)/3^b$.
At $j=D$ the last coefficient is $A(h,1,w)/3^{D-1}=1$.
See [differences](../../ConjectureLab/CollatzSpectrumDifference.lean) and
[recovery](../../ConjectureLab/CollatzSpectrumLeading.lean).

## Computing the rows from a visit to one

Suppose $F^a n=2^s$, as happens at a visit to one after $s$ shortcut
steps with $a$ odd inputs. The degree is at most $D$ **exactly** when

$$
4^a B3^{D+1}\le 2^{s+2(D+1)}.                                   \tag{3}
$$

Indeed $F x\le4x$ with equality on powers of two. Hence
$2^i\sim w$ forces $2^i\le w$. If $w\in R_j$, applying $F^a$ gives
$2^{s+2j}\le4^a w$. Whenever $s+2j\ge2a$ the lower endpoint
$2^{s+2j-2a}$ itself belongs to the row if it is below $B3^j$.
The inequality in (3) persists at larger indices. Conversely, if it fails
at $i=D+1$ and $s+2i<2a$, choose $j=2a-s>i$. The endpoint $2^j$
is then below $B3^j$. This handles a negative $s-2a$ without rounding.
See [power endpoints](../../ConjectureLab/CollatzSpectrumPower.lean) and
[the degree test](../../ConjectureLab/CollatzSpectrumDegree.lean).

At the last possible row (3) simplifies the membership test to

$$
w<B3^D,\qquad Fw=2^{s+2(D+1)-2a},\qquad D>0\Rightarrow3\nmid w .
$$

Here $w$ is positive and $B=0$ is handled as an empty row. Two consecutive
nonpower steps each have multiplier at most $10/3$, losing more than
the factor $4/3$ available in this row. Hence $Fw$ is a power of two.
See [the one-step test](../../ConjectureLab/CollatzSpectrumTop.lean).

For all rows a sufficient common depth $\ell$ satisfies

$$
\ell\ge a,\qquad 10^{\ell+1}4^a B\le12^{\ell+1}2^s.
$$

A synchronized $w$ below the cutoff must be a power of two after
$\ell$ iterations. Otherwise the first $\ell+1$ multipliers are at
most $10/3$ and violate the lower endpoint bound at $j+\ell+1$.
Thus membership can be tested by $F^\ell w=F^{\ell+j}n$ together
with the row cutoff and unit condition. The same budget works for
the original starts at every scale. Under (3) one may always take
$\ell=\max(a,2(D+1))$. See [the loss](../../ConjectureLab/CollatzSpectrumNonpower.lean),
[budget](../../ConjectureLab/CollatzSpectrumBudget.lean) and
[depth bound](../../ConjectureLab/CollatzSpectrumCutoff.lean).

## Why the two cutoffs separate the cases

Let $D$ be the degree at $B=n$. Always
$L_n(k)=\Theta((k+1)^D)$ by [the local estimates](../../ConjectureLab/CollatzSpectrumLocal.lean).
If $n$ reaches one and $5B\le6n$, (3) gives degree at most $D+1$
at $B$. The new row at $D+1$ contains at most one point.
Its power-of-two lower endpoint $u$ is at least $n3^{D+1}$.
Any other partner would satisfy $w\ge6u/5$ from the first nonpower
step, contradicting the strict cutoff. See [isolation](../../ConjectureLab/CollatzSpectrumSingleton.lean).

The lower rows at $B$ together cost $O((k+1)^D)$, eventually at most
$(k+1)L_n(k)/4$. The single possible top fibre contributes at most
$3(k+1)L_n(k)/4$ eventually. This follows by comparing its binomial
estimate with an occupied local fibre at $D$, using
$\binom{k}{D+1}\le(k+1)\binom{k}{D}$ and the
[uniform census limit](sparse-counts.md). For $D=0$ the direct
bound $2A(k,1,w)\le k+1$ suffices. This proves (1) on every orbit
reaching one when $n\ge5$, and the analogous comparison at $B_n$ for
all $n>0$. See [the comparison](../../ConjectureLab/CollatzSpectrumCompare.lean)
and [the sum](../../ConjectureLab/CollatzSpectrumRegular.lean).

Suppose instead that $n$ misses one and every positive exception
is at least $M$. Take a point $w\le n3^D$ synchronized with $F^D n$.
If $D=0$ we may use $w=n$. Every odd part encountered from $w$ is
also an exception. Hence $M^d F^d w\le(3M+1)^d w$.
For $d>0$ the point $F^d w$ occupies row $D+d$ at $B$ whenever

$$
(3M+1)^d n<(3M)^d B.
$$

At the least exception take $M=n$, $B=n+1$, $d=2$.
This forces a jump by at least two and proves the converse in (1).
See [the common floor](../../ConjectureLab/CollatzSpectrumFloor.lean) and
[extension](../../ConjectureLab/CollatzSpectrumExtension.lean).

At an arbitrary exception use the
[verified floor](../../ConjectureLab/CollatzRoundRange.lean) $M=3145728$.
The rounding in $B_n$ still allows $d=1720600$ because

$$
\left(\frac{9437185}{9437184}\right)^{1720600}
<\frac65\frac{4718591}{4718592}\le\frac{B_n}{n}.
$$

The [logarithmic comparison](../../ConjectureLab/CollatzSpectrumMargin.lean)
uses rational bounds for $\log 2,\log 3,\log 5$. The exponent
$1720599$ in the pointwise statement leaves one degree to absorb any
fixed constant.

## No common depth threshold

For every $H\ge36$ take

$$
n=2^{H+1}\frac{2^{3\cdot3^H}+1}{3^{H+1}}-1.
$$

This is an integer by [the power construction](../../ConjectureLab/CollatzDualSeed.lean)
and its orbit reaches one. Yet both comparisons fail for every
$36\le k\le H$. Indeed $2^{k+1}\mid n+1$ gives $k$ initial odd
steps and an odd state $T^k n$. All positive solutions of
$F^k y=2^kF^k n$ must therefore reach $T^k n$ in $2k$ shortcuts
with exactly $k$ odd inputs. The [odd-run bounds](../../ConjectureLab/CollatzMeetings.lean)
place all of them in $[2^k n,2^k(n+1))$. The inverse construction
at depth $\lfloor k/6\rfloor$ supplies at least $2^{\lfloor k/6\rfloor}$
distinct solutions, more than $k+1$. See
[the block](../../ConjectureLab/CollatzSpectrumRun.lean) and
[the delay theorem](../../ConjectureLab/CollatzSpectrumDelay.lean).

## Reproduction

Run from this directory with Python. The default report uses the
first visit found within the odd-step budget. An unresolved search
has no bearing on convergence. The finite comparison requires no visit.
The full expansion can be expensive in both degree and budget.

```sh
python3 -B verify_spectrum.py 1 2 3 5 7 8 11 27 31 993 1455 1456 1723519
python3 -B verify_spectrum.py --pool 1000000000000 3
python3 -B verify_spectrum.py --compare 15 31
python3 -B -m unittest test_spectrum
```

Here $B=n+1$, $D$ is the least nonnegative exponent, and $\ell$
is the least budget satisfying the displayed sufficient condition.

| $n$ | $s$ | $a$ | $D$ | $\#R_D$ | $\ell$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 2 | 1 | 3 |
| 2 | 1 | 0 | 1 | 1 | 2 |
| 3 | 5 | 2 | 2 | 1 | 3 |
| 5 | 4 | 1 | 1 | 1 | 2 |
| 7 | 11 | 5 | 4 | 2 | 7 |
| 8 | 3 | 0 | 0 | 1 | 0 |
| 11 | 10 | 4 | 3 | 2 | 6 |
| 27 | 70 | 41 | 40 | 1 | 63 |
| 31 | 67 | 39 | 38 | 1 | 60 |
| 993 | 61 | 32 | 31 | 1 | 49 |
| 1455 | 90 | 50 | 49 | 1 | 77 |
| 1456 | 63 | 33 | 32 | 1 | 51 |
| 1723519 | 349 | 207 | 206 | 1 | 325 |

At $n=3$, $B=4$ the rows are $\{2,3\},\{8,10\},\{32\}$.
At $k=10^{12}$ both counts equal $83333333334166666666668$.
At $n=31$, $k=15$ the two finite counts for (1) are $0$ and $229$,
so (1) fails even though 31 reaches one.

The [verifier](verify_spectrum.py) inverts $F$ by solving
$3w=z-2^r$ with $0\le r<\nu_2(z)$. An integral solution has valuation
exactly $r$. The [tests](test_spectrum.py) compare the inverse sets
with direct shortcut trajectories, check the rows against bounded
equality tests, and recover their leading coefficients by differences.
The numerical examples are checks in Python. The general results have
Lean proofs listed in the [axiom audit](Audit.lean).
