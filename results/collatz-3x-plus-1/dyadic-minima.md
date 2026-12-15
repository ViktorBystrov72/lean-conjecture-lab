# Least dyadic partners and an exact test on odd starts

Write $T(2r)=r$, $T(2r+1)=3r+2$ and
$F(x)=3x+2^{\nu_2(x)}$ for $x>0$. An odd step of $T$ includes one
division by two. If $a_t(x)$ counts the odd inputs in the first $t$
steps of $T$, then $F^{a_t(x)}x=2^t T^t x$.
See [the restored map](../../ConjectureLab/CollatzLowBit.lean).

For $n>0$ and odd count $d\ge0$ consider the set

$$
S_d(n)=\{y/2^k:k\ge0,\ y\ge1,\ F^d y=2^k F^d n\}.
$$

All exponents and inputs here are integers. The sets increase with $d$
because $F$ commutes with doubling. Write $S(n)=\bigcup_d S_d(n)$.
A **drop** at depth $d$ means that $S_d(n)$ has a member below $n$.

## Main results

* Every $S_d(n)$ has a least element $m_d(n)$, attained with $k=3d$.
  The least exponent $K_d$ that works for all $n$ satisfies
  $d/210\le K_d\le3d$ for all sufficiently large $d$. We give the
  exact value as a maximum over the units modulo $3^d$.
* Every $S(n)$ also has a least element. In particular $m_d(n)$
  eventually stops changing, even if the orbit misses one.
  If $n$ first visits one after $t$ shortcuts with $a$ odd inputs,
  the final value is $2^{t-2a}$ and is first attained at $d=a$.
* **Collatz is equivalent to the existence of a drop at some finite
  depth for each odd $n>1$.** Among any $2^{33j}$ consecutive
  nonnegative integers, at most $2^{32j}$ odd inputs still have no
  drop at depth $20j$, for every integer $j\ge1$.
* At every depth $d>0$, the surviving odd starts are the disjoint
  union of exactly $2\cdot3^{d-1}$ specified progressions, one per
  ternary unit. In each progression the allowed numbers of shortcuts
  to the next odd state form an initial interval of even length,
  possibly empty. The mean number of children is three.

**The conjecture remains open.** The interval bound does not exclude
an odd $n>1$ surviving forever. A single drop also need not give a
smaller *integer* with the same restored image at that depth.
In fact the convergence problem on all positive inputs embeds into
the first losses from **each** progression at **every** depth $d>0$.

For example $F^3(25)=704$. There is no smaller positive integer
with this image. But $F^3(49)=1408$ and $49/2<25$. Lean checks this
[distinction](../../ConjectureLab/CollatzDyadicMinExamples.lean).
The calculation below gives $m_3(25)=49/2$.

## Why finitely many binary digits suffice

Let $L_d(n)$ be the least positive integer with restored image $F^d n$.
First consider an odd $x$ with no smaller partner of the form $2y$
with $3\nmid y$ at depth $d$. This restriction persists at all
shallower depths. Then

$$
\nu_2(F^d x)\le4d,\qquad 13(F^d x-3^d x)\le16^d.                   \tag{1}
$$

At zero the claims follow from oddness. For the induction from $i$ to
$i+1$, the increment over three times the previous image is at most
$16^i$. Multiplying the previous error bound by three and adding
$13\cdot16^i$ gives the next bound. If
$F^{i+1}x=2\cdot16^{i+1}z$, then $3\nmid z$.
The [inverse tree](../../ConjectureLab/CollatzInverseLabels.lean)
gives a unit $v$ with $Fv=16z$ and then a unit $y$ with $F^iy=16^i v$.
Hence $2y$ is a partner whose last increment alone is at least
$2\cdot16^i>16^{i+1}/13$. It must be smaller than $x$, a contradiction.
See [the lift](../../ConjectureLab/CollatzDyadicMinLift.lean) and
[the induction](../../ConjectureLab/CollatzDyadicMinGuard.lean).

Whenever $2^{4d}\mid F^d n$, (1) forces $L_d(2n)$ to be even. Dividing
it by two and comparing both ways gives $L_d(2n)=2L_d(n)$.
Each application of $F$ increases the valuation by at least one,
so $2^{4d}\mid F^d(2^{3d}n)$. Thus

$$
m_d(n)=2^{-3d}L_d(2^{3d}n).
$$

Indeed doubling preserves every witness, and all larger denominators
give the same normalized least input.
See [doubling](../../ConjectureLab/CollatzDyadicMinLeft.lean) and
[precision](../../ConjectureLab/CollatzDyadicMinPrecision.lean).
For each fixed $d$, `low_pos` and `low_image` supply a member of $S_d(n)$
and `low_le` compares it with every denominator. The next section concerns
one minimum over the union of all depths.

## Attainment over all depths

The [spectrum theorem](spectrum.md#which-cutoffs-have-finite-support)
applies at cutoff $B=n$ since $F n>3n$. It bounds the meeting depth of
**all** partners $y<2^k n$ simultaneously over $k$. If $D$ is such a
bound, all members of $S(n)$ below $n$ already lie in $S_D(n)$.
Since $n$ itself is always present, $m_D(n)=\min S(n)$.
See [attainment](../../ConjectureLab/CollatzDyadicMinAttain.lean).

Call $x$ minimal if $x=\min S(x)$. Minimality is unchanged by
doubling. If $y/2^k=\min S(n)$, then $y$ is minimal, since any
improvement for $y$ would compose to give one for $n$. The odd part
of $y$ reaches one exactly when $n$ does, by the common restored
image and the initial halvings. If $n$ misses one, this produces a
minimal odd input larger than one that also misses one.

Conversely, if $F^a x=2^t$, then $2^{t-2a}\in S_a(x)$, since
$F^a(2^t)=2^{t+2a}$. The inequality $Fz\le4z$ gives
$2^{t-2a}\le x$. A minimal odd $x$ must therefore be one.
This proves the [reduction](../../ConjectureLab/CollatzDyadicMinDrop.lean).

Every power of two is minimal by the same growth bound. Thus
$F^a n=2^t$ implies $m_a(n)=\min S(n)=2^{t-2a}$.
If $n$ reaches one and a depth $j$ attains the global minimum,
the numerator at that depth is minimal and reaches one.
Its odd part is one, so $F^j n$ must be a power of two. The
[first such depth](../../ConjectureLab/CollatzDelayClock.lean)
is the first visit's odd count. See
[minimal odd inputs](../../ConjectureLab/CollatzDyadicMinCriterion.lean),
[the converse](../../ConjectureLab/CollatzDyadicMinVisit.lean) and
[the clock formula](../../ConjectureLab/CollatzDyadicMinExamples.lean).

## Which inverse time gives the minimum?

For $d>0$ put $U_d=\{0<v<3^d:3\nmid v\}$. A path $(t,d,x,z)$
has $T^t x=z$ and $a_t(x)=d$. For a fixed odd target $z$ prime to
three, minimize $x/2^t$ over all paths with $d$ odd steps.
Take the source odd by removing initial halvings. Call the minimizing
pair $(\tau,b)$, giving value $b/2^\tau$. Two odd numerators can
represent the same dyadic number only with identical exponents
and numerators.

For existence, start with a preimage of $2^{4d}z$ under $F^d$.
The least such preimage has no drop at depth $d$ by (1) and the
doubling argument. Strip off its initial halvings. More generally
if $F^d n=2^t z$ with $z$ odd then $T^t n=z$ and $a_t(n)=d$.
Comparisons between paths of different times are exactly comparisons
of their sources after padding with initial halvings to a common time.
Thus for odd $n$ this path is optimal exactly when $n$ has no drop.
In particular $d\le\tau\le4d$ by (1).
See [optimality](../../ConjectureLab/CollatzDyadicMinOptimal.lean)
and [existence](../../ConjectureLab/CollatzDyadicMinExist.lean).

Changing a target $z$ to $z+3^d i$ translates the input of every
time-$s$ path by $2^s i$. Every path to the new target arises in this
way, by [transport of the low digits](../../ConjectureLab/CollatzDefectCut.lean).
All normalized values therefore shift by $i$, preserving the optimal
clock. For $v\in U_d$ let $z_v$ be $v$ if $v$ is odd and $v+3^d$
otherwise. Write $\tau_v,b_v$ for the optimum at $z_v$.
All odd targets in the same class have the form $z_v+2\cdot3^d i$
for $i\ge0$. The surviving odd inputs with this target residue are
exactly

$$
 b_v+2^{\tau_v+1}i,\quad i\ge0,\qquad 0<b_v<2^{\tau_v+1}.          \tag{2}
$$

The upper bound follows from
$\lfloor b_v/2^{\tau_v}\rfloor=\lfloor z_v/3^d\rfloor$.
The path and the valuation of its restored endpoint recover $v$,
so the classes are disjoint. The least period of the predicate
"odd and surviving" is $2^{1+\max_v\tau_v}$. To see sharpness, take
a class with maximum clock $p$. Adding an odd multiple of $2^p$
to its first member keeps the first $p$ shortcut decisions and
makes the target even. Its restored valuation now exceeds $p$, so
survival fails. Any period not divisible by $2^{p+1}$ has a multiple
giving exactly such a shift.
See [transport](../../ConjectureLab/CollatzDyadicMinTransfer.lean),
[the code](../../ConjectureLab/CollatzDyadicMinCode.lean),
[the partition](../../ConjectureLab/CollatzDyadicMinClasses.lean),
[the flip](../../ConjectureLab/CollatzDyadicMinMax.lean) and
[the period](../../ConjectureLab/CollatzDyadicMinPeriod.lean).

For arbitrary $n>0$ with $F^d n=2^t z$, $z=z_v+2\cdot3^d i$, one gets

$$
 m_d(n)=2^{t-\tau_v}(b_v+2^{\tau_v+1}i).
$$

Hence the least denominator exponent is $\max(0,\tau_v-t)$.
Let $C_d(v)$ be the least time of **any** path to $v$ with $d$ odd
inputs. Transport preserves this time, so each class has a witness
realizing it at $z_v$. The exact uniform exponent is

$$
 K_d=\max_{v\in U_d}(\tau_v-C_d(v)).
$$

The lower bound uses class one. Its optimal clock is $2d$, with source
one, while the [inverse time estimate](savings.md#exact-cost-and-least-period)
gives $210 C_d(1)\le419d$ eventually. The upper bound uses
$\tau_v\le4d$ and $C_d(v)\ge d$.
See [one input](../../ConjectureLab/CollatzDyadicMinExact.lean),
[uniform precision](../../ConjectureLab/CollatzDyadicMinUniformCost.lean)
and [linear growth](../../ConjectureLab/CollatzDyadicMinLinear.lean).

## Extending a class

Suppose the current odd state is $z\equiv v\bmod 3^d$. Write
$3z+1=2^g y$, $y$ odd. This gives the next odd state after $g\ge1$
shortcuts. Among inputs in (2), survival at $d+1$ depends only on
$v$ and $g$. Indeed the next target residue $w$ satisfies

$$
 2^g w\equiv3v+1\pmod{3^{d+1}}.
$$

Changes of the high digits give corresponding shifts of both the
prefix and the extended path. Uniqueness of the optimal prefix
then transfers the comparison in both directions.
See [the uniform test](../../ConjectureLab/CollatzDyadicMinUniform.lean).

Let $G_d(v)$ denote the gaps that occur in surviving extensions.
When testing a path before the last halving we may use an even
target. Changing it by $3^{d+1}$ switches parity without changing
optimality or the preceding residue. Truncating a successful gap at
any positive length preserves optimality, since a better prefix could
be extended to a better path. For an odd successful gap $g$, choose
the endpoint even, say $2y$. Now $2^{g+1}y=3z+1$ gives
$y\equiv1\bmod 3$. Every path into $y$ with positive odd count has
to end by halving $2y$. Thus this extra step preserves optimality.
Consequently

$$
 G_d(v)=\{1,\ldots,h_v\},\qquad h_v\text{ even},\quad 0\le h_v\le3d+4.
$$

The bound follows from $\tau_w\le4(d+1)$ and $\tau_v\ge d$.
The initial interval describes the **winning extensions from a
fixed parent**. In contrast, the inverse gaps considered for a fixed
child obey a parity condition and can have holes.
See [prefixes](../../ConjectureLab/CollatzDyadicMinContinuation.lean),
[parity](../../ConjectureLab/CollatzDyadicMinGap.lean)
and [consecutive pairs](../../ConjectureLab/CollatzDyadicMinPairs.lean).

Every $w\in U_{d+1}$ has exactly one parent and one winning gap.
To recover them, split the optimal path at the previous odd state.
For targets in the same residue, move both optima to the higher
target by transport. Uniqueness recovers the whole path and hence
the preceding state at its exact valuation. Conversely $(v,g)$
determines $w$ by the congruence above, and $\tau_w=\tau_v+g$.
In particular $\sum_v h_v=3|U_d|$ for $d>0$.
See [parent recovery](../../ConjectureLab/CollatzDyadicMinParent.lean),
[the edges](../../ConjectureLab/CollatzDyadicMinTree.lean) and
[the distribution](../../ConjectureLab/CollatzDyadicMinBranches.lean).

## Counting survivors

Over a full period, the proportion conditional on odd input is
$P_d=\sum_{v\in U_d}2^{-\tau_v}$. The child clocks give the exact loss

$$
 P_d-P_{d+1}=\sum_{v\in U_d}2^{-\tau_v-h_v}>0.
$$

Since $C_d(v)\le\tau_v$, the [inverse slope mean](../../ConjectureLab/CollatzSlopeMean.lean)
bounds $P_d$ by $2(99/100)^{2d}$. In particular these probabilities
are summable. See [period counts](../../ConjectureLab/CollatzDyadicMinCount.lean),
[the loss](../../ConjectureLab/CollatzDyadicMinAttrition.lean) and
[the mean bound](../../ConjectureLab/CollatzDyadicMinMean.lean).

For any $N$ consecutive nonnegative integers the count is at most
$\sum_v(\lfloor N/2^{\tau_v+1}\rfloor+1)$.
At $N=2^{k+1}$ the floor is at most
$(5/2)^k(2/5)^{\tau_v}$. The [inverse time generating function](../../ConjectureLab/CollatzSlopePrices.lean)
at $q=2/5$ bounds $\sum_v q^{C_d(v)}$ by $(2/3)^d$.
Thus the count is at most

$$
 (5/2)^k(2/3)^d+2\cdot3^{d-1}.
$$

For $k=33j-1$, $d=20j$, $j\ge1$, the two terms cost at most
$2/5$ and $3/5$ of $2^{32j}$, respectively. Use
$(5/2)^{33}(2/3)^{20}\le2^{32}$ and
$3^{20}\le(9/10)2^{32}$. This proves the uniform interval bound,
also for the odd inputs that never drop.
See [windows](../../ConjectureLab/CollatzDyadicMinWindow.lean),
[the generating function bound](../../ConjectureLab/CollatzDyadicMinPrices.lean)
and [the power saving](../../ConjectureLab/CollatzDyadicMinSaving.lean).

## Why a drop does not decide convergence

Fix $d>0$ and any $v\in U_d$. In (2), the state $z=z_v+2\cdot3^d i$
varies with $i$. Choose $i$ such that $2^{4(d+1)+1}\mid3z+1$ by solving
a linear congruence with odd coefficient $3^{d+1}$ after dividing by
two. The resulting start must drop at $d+1$ by (1), while it survives
up to $d$. This persists in a whole class modulo $2^{4(d+1)+1}$.

The [copy theorem](../../ConjectureLab/CollatzQueryCopies.lean)
puts a linearly bounded injection $f$ of the positive integers into
this last class, with fixed shifts on both first-visit clocks.
For every $x>0$, $x$ reaches one if and only if $f(x)$ does.
Therefore Collatz is also equivalent to convergence of **all** the
starts in any single chosen progression (2) that first drop at
$d+1$. In particular a successful orbit can first drop arbitrarily
late. This does not conflict with the reduction using minimal
representatives, which takes a minimum over all depths.
See [the immediate loss](../../ConjectureLab/CollatzDyadicMinExit.lean)
and [the embedding](../../ConjectureLab/CollatzDyadicMinCopies.lean).

## Computing a row

For a path of time $t$ to $z$ with $d$ odd steps, maximize the
correction $z-3^d x/2^t$ to minimize $x/2^t$. It is invariant under
high digit changes. Its maximum $V_d(v)$ at $v=z\bmod3^d$ has
$V_0=0$. For $d\ge1$,

$$
 V_d(v)=\max_g\frac{1+3V_{d-1}(u\bmod3^{d-1})}{2^g},
 \qquad u=(2^g v-1)/3.
$$

Test $1\le g\le4d$, requiring $u$ integral and, if $d>1$, prime
to three. This uses the odd representative of the target implicitly.
Changing $v$ to $z_v$ leaves the preceding residue unchanged.
An optimum has an optimal prefix and total time at most $4d$.
So for this maximum one can skip $g+\tau_u>4d$, where $\tau_u$
uses the previous row. Compare the remaining values exactly with
denominator $2^{4d}$. If the previous score is $A/2^s$, the new
one is $(2^s+3A)/2^{s+g}$. To compute $C_d(v)$ separately, minimize
$g+C_{d-1}(u)$ without applying the cutoff on the optimizing clock.
The [finite choice](../../ConjectureLab/CollatzDyadicMinBellman.lean)
and [score identity](../../ConjectureLab/CollatzDyadicMinScore.lean)
justify the maximization. The Python implementation keeps two rows
and uses $O(d3^d)$ candidate comparisons up to depth $d$.

## Reproduction

Run from this directory. The table and the example window are
integer computations. The general theorems are in the [Lean audit](Audit.lean).

```sh
python3 -B verify_dyadic.py 12
python3 -B verify_dyadic.py 3 --residue 25
python3 -B verify_dyadic.py 3 --minimum 1 3 5 7 25 27 49 945
python3 -B verify_dyadic.py 6 --window 1000000000000 1000000000000000
python3 -B -m unittest test_dyadic
```

Here $E$ counts the residues with $\tau_v>C_d(v)$.

| $d$ | $\#U_d$ | $\max C_d$ | $\max\tau$ | $K_d$ | $E$ | $P_d$ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 2 | 0 | 0 | 3/4 |
| 2 | 6 | 6 | 6 | 0 | 0 | 39/64 |
| 3 | 18 | 9 | 10 | 1 | 4 | 507/1024 |
| 4 | 54 | 11 | 12 | 1 | 16 | 213/512 |
| 5 | 162 | 14 | 16 | 3 | 52 | 23457/65536 |
| 6 | 486 | 16 | 18 | 4 | 176 | 81759/262144 |
| 7 | 1458 | 18 | 21 | 4 | 568 | 575961/2097152 |
| 8 | 4374 | 20 | 24 | 5 | 1786 | 4091109/16777216 |
| 9 | 13122 | 22 | 26 | 7 | 5666 | 14613879/67108864 |
| 10 | 39366 | 25 | 29 | 7 | 17916 | 104871405/536870912 |
| 11 | 118098 | 27 | 31 | 8 | 56474 | 47186907/268435456 |
| 12 | 354294 | 29 | 34 | 9 | 177512 | 2724870399/17179869184 |

At depth three, residue 25 gives $945+2048i$, with no surviving
children. At depth six, exactly $155942916870120$ odd starts survive
in $[10^{12},10^{12}+10^{15})$.
The [tests](test_dyadic.py) compare the [row calculation](verify_dyadic.py)
with direct inversion of $F$ at several binary scales, test the least
period and recover the losses from the child lists.
