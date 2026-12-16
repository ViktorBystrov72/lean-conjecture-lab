# Optimal inverse histories and the first loss with short gaps

Write $T(2a)=a$ and $T(2a+1)=3a+2$. A unit here is a positive
integer prime to three. A path $x\to z$ in $t$ steps with $d$ odd
inputs has slope $3^d/2^t$ and score $z-3^dx/2^t$.

We prove two statements about maximizing this score.

* At fixed odd count, every odd-to-odd path with at most 19 gaps,
  all of size one or two, is optimal. **The first possible failure
  is at 20 gaps.** One such path loses to a path three steps faster
  by just one unit after the two inputs are put on the same scale.
* For every unit target the [limiting correction](increments.md)
  $V(z)$ is attained along one infinite backward path. On a
  hypothetical escape the [profile limit](profiles.md) is one
  third of the largest sum of odd balance weights on a two-sided
  path in that component.

Gaps of size one or two alone do not guarantee optimality at every depth.
**The Collatz conjecture remains open.**
Neither result supplies a nontrivial cycle or an escaping start.

## Short gaps

Take odd positive integers $x_0,\ldots,x_d$ satisfying

$$
 3x_{i-1}+1=2^{g_i}x_i,\qquad g_i\in\{1,2\}.
$$

Put $t=\sum_i g_i$. By optimality we mean that every $T^s u=x_d$
with exactly $d$ odd inputs satisfies $2^s x_0\le 2^t u$.
The competitor can use any gaps. The theorem holds for $0\le d\le19$.

For $d=20$, start at $x_0=8979021817$ and take the gaps in forward order

$$
 (2,1,2,1,2,1,2,1,2,1,1,2,2,2,2,2,2,2,2,1).
$$

The target is $3644720795$ after 33 shortcuts. Starting at
$1122377727$ reaches the same target in 30 shortcuts, also with
20 odd inputs. Since $8\cdot1122377727=8979021817-1$, the original
start has a [dyadic drop](dyadic-minima.md). In particular a
two-sided chain of optimal sources linked by gaps one and two,
as in the [equality case](profiles.md#total-variation-and-the-equality-case),
cannot contain this block. The gap list fixes the low $t+1$ bits of
the start. Adding $2^{t+1}a$ preserves it and translates the rival
by $2^{s+1}a$, by [affine transfer](../../ConjectureLab/CollatzDyadicMinTransfer.lean).

The [classification at depth 20](short-classes.md) gives all four
progressions of losing starts and proves that every odd rival with a
strictly better score must equal $(x_0-1)/8$. The value $8979021817$
is in the second progression. The smallest example is $389087225$.

### Why the certificate covers arbitrary inputs

The comparison works backwards from a common odd endpoint. At each
stage let $y,v$ be the current reference and competing endpoints.
Keep the invariant $pv=qy+D$, initially $p=q=1$ and $D=0$.
With $d$ gaps left, the comparison for paths $x\to y$, $u\to v$
of times $t,s$ is

$$
 2^s qx\le p\,2^t u.
$$

It suffices to compare with the optimum at $v$. Its last gap $e$
is positive and the preceding part is itself optimal by
[optimal splitting](../../ConjectureLab/CollatzDyadicMinParent.lean).
Remove that gap and the last reference gap $g$. Set
$p'=2^g p$, $q'=2^e q$ and $b=2^e(2^gD+q)$. The preceding odd
endpoints $y',v'$ must satisfy

$$
 p'v'+p'=q'y'+m,\qquad 3m=b+2p'.
$$

Discard nonintegral $m$. For a remaining length at most $k$, the
[intercept bound](../../ConjectureLab/CollatzIncrementPrune.lean)
proves the comparison whenever $p'3^k\le 2^k m$. This follows from
the reference inequality $3^d x\le2^t y'$ and the competing path's
score bound $(3/2)^d-1$ for $d\le k$. The cutoff still works as
$e$ increases because $b$ doubles. Until then the check requires
$m\ge p'$ and recurses with $D'=m-p'$.
If $p'=q'$ and $D'=0$ the endpoints agree and the result follows
by induction on the smaller length.

The scan returns failure if it runs out of fuel before justifying
the cutoff. Thus the fuel parameter leaves no untested gaps in a
successful certificate. Lean evaluates the certificate with its
kernel and proves that success implies the required comparison.
The same proof includes the two paths at length 20.

[Certificate](../../ConjectureLab/CollatzHistoryShort.lean) ·
[Cutoff](../../ConjectureLab/CollatzHistoryCut.lean) ·
[Soundness](../../ConjectureLab/CollatzHistoryVerify.lean) ·
[Sharp threshold](../../ConjectureLab/CollatzHistoryThreshold.lean)

## One history attains the limiting correction

A history of $z$ is an infinite sequence of units $w_0=z,w_1,\ldots$
with $T(w_{i+1})=w_i$. Let $d_i$ count the odd inputs on the path
from $w_i$ to $z$, and put $a_i=3^{d_i}/2^i$ and $c_i=z-a_iw_i$.
Then

$$
 [c_i,\ c_i+a_iV(w_i)]
$$

are nested intervals whose widths tend to zero uniformly over
histories of this fixed target. Their common point is
$\lim_i c_i$. It is one third of the sum of $a_i$ over $i\ge1$
with $w_i$ odd. The largest possible limit is $V(z)$, attained
exactly when at every step the chosen unit parent realizes the
[maximum in the inverse equation](../../ConjectureLab/CollatzIncrementParents.lean).
Such a history visits odd inputs infinitely often, since every
finite path from a unit has score strictly below $V(z)$.

Here is the uniform estimate. Write $A_j(z)$ for the largest slope
at odd depth $j$, $H(z)=\sum_{j\ge0}A_j(z)$ and
$R_k(z)=\sum_{j>k}A_j(z)$. For any unit path from $x$ to $z$
of time $t$, odd count $d$ and slope $a$,

$$
 3aV(x)\le a(H(x)-1)\le R_k(z)+k\,3^k/2^t.
$$

Indeed each positive depth $j$ at $x$ contributes at most
$A_{j+d}(z)$ after concatenation. When $j+d\le k$, simply use
$3^k/2^t$. The [inverse series](inverse-mass.md) converges even for
periodic targets. Taking $k$ large and then $t$ large proves the
uniform claim. The inverse equation gives the nesting and allows a
choice preserving the upper endpoint at every step.

[Mass tail](../../ConjectureLab/CollatzHistoryTail.lean) ·
[Uniform estimate](../../ConjectureLab/CollatzHistoryUniform.lean) ·
[Intervals](../../ConjectureLab/CollatzHistoryIntervals.lean) ·
[Limit](../../ConjectureLab/CollatzHistoryLimit.lean) ·
[Attainment](../../ConjectureLab/CollatzHistoryMaximum.lean) ·
[Series](../../ConjectureLab/CollatzHistorySeries.lean)

## A maximum on an escaping component

Suppose $n$ escapes. Write $s$ for the [balance weight](balance.md),
$L(x)=1-xs(x)$ and $S(n)$ for the right limit of the profile.
Choose any unit $z$ whose forward orbit meets that of $n$, and
any history of $z$. Count $z$ only on the forward side. Then

$$
 3S(n)=\max_{z,w}\left(
 \sum_{i\ge0,\ T^i z\ \mathrm{odd}}s(T^i z)+
 \sum_{i\ge1,\ w_i\ \mathrm{odd}}s(w_i)\right).
$$

On each edge the decrease of $L$ is $s(x)/3$ at odd inputs
and zero otherwise. Since $L(T^i z)\to0$, the sum is three
times $\lim_i L(w_i)$. By balance $L(w_i)=L(z)+c_i s(z)$.
The largest possible limiting mark at $z$ is therefore
$B(z)=1-(z-V(z))s(z)$. This bound is nondecreasing along unit
paths and equals $S(n)$ at a sufficiently late forward vertex by
[exact transport](../../ConjectureLab/CollatzProfileEnds.lean).
In particular $L(z)<B(z)\le S(n)$ for each such unit $z$.
Taking a maximizing history there when $B(z)=S(n)$ attains the
two-sided maximum.

[Limiting marks](../../ConjectureLab/CollatzHistoryBalance.lean) ·
[Both series](../../ConjectureLab/CollatzHistoryWeights.lean) ·
[Maximum](../../ConjectureLab/CollatzHistorySummit.lean) ·
[Lean audit](Audit.lean) · [Reproduction](choices.md#reproduction)
