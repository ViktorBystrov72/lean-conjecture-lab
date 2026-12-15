# The inverse correction at every signed offset

Write $T(2a)=a$, $T(2a+1)=3a+2$, $y_i=T^i n$ and
$u_i=u_i(n)=\#\{0\le j<i:y_j\text{ odd}\}$. At a positive target
$z$ prime to three, use the [normalized correction](moving-depths.md)

$$
 P_d(z)=\frac{V_d(z)}z
 =\max_{T^t x=z,\ u_t(x)=d}\left(1-\frac{3^dx}{2^tz}\right).
$$

Set $P_d(z)=0$ for $3\mid z$. All paths start at positive integers.
An odd **minimum** is a positive odd $x$ with no [dyadic drop](dyadic-minima.md)
at any depth. Use the [balance weight](balance.md)

$$
 s(x)=\lim_{t\to\infty}\frac{3^{u_t(x)}}{2^tT^t x},
 \qquad L(x)=1-xs(x).
$$

The [height limit](../../ConjectureLab/CollatzHarmonicLimits.lean)
identifies this formula with the balance weight defined using the
adjusted height. It is positive exactly on escaping orbits. We prove
three results in Lean.

1. On every escape there is an integer-indexed function $p_n$
   such that
   $$
    \sup_{d\ge0}\left|P_d(y_i)-p_n(d-u_i)\right|\longrightarrow0.
    \tag{1}
   $$
   The supremum includes depths chosen after seeing the target.
   The limits at the two ends are $0$ and $S(n)>0$. For $3\nmid n$
   we also bound the total variation.
2. Consider **all** limits of $P_{d_j}(z_j)$ with nonperiodic
   $z_j\to\infty$, without restrictions on $d_j\ge0$. The set is
   countable. It consists of zero, the values $S(n)$ on escapes
   and the values $L(x)$ on escaping odd minima. Every limit $l$
   satisfies $0\le l<3/7$ and $1\le3(1-l)^2$.
3. The **positive accumulation points** of this set are exactly
   the $S(n)$ on escapes. Only finitely many lie above any given
   positive threshold, including equality at the threshold.

These results do not establish that any positive limit exists.
Absence of positive limits is equivalent to absence of escape.
It would still allow additional cycles. **Collatz remains open.**

## One odd minimum per signed offset

For any $n>0$ and $c\in\mathbb Z$ there is a unique odd minimum
$x_c$ meeting the orbit with $c$ extra odd inputs, in the sense

$$
 T^t x_c=y_i,\qquad u_t(x_c)=u_i+c
 \qquad\text{for some }t,i\ge0.
$$

For existence, wait until $u_i+c>0$ and apply the
[common threshold](moving-depths.md#why-one-threshold-works) with
$K=|c|$. The optimal source at that depth is an odd minimum.
Conversely **every forward path** from an odd minimum is optimal.
If another path from $w$ to the same target had the same odd count
$d$ and $w/2^r<x/2^t$, then
$F^d(2^t w)=2^rF^d(x)$ with $2^t w<2^r x$, a drop. Here
$F(x)=3x+2^{\nu_2(x)}$. The proof works also at even endpoints.

A meeting persists at every later vertex with the same difference
of odd counts. Two such minima at one offset therefore become
optimal at a common vertex and depth, so they are equal. On escape
different offsets give different minima by injectivity of the
forward paths. Every odd minimum whose orbit meets that of $n$
is represented.

[Balance limit](../../ConjectureLab/CollatzHarmonicLimits.lean) ·
[Forward optimality](../../ConjectureLab/CollatzProfileOrigin.lean) ·
[Meetings](../../ConjectureLab/CollatzProfileAlignment.lean) ·
[Existence and uniqueness](../../ConjectureLab/CollatzProfileSource.lean)

## Uniform approximation

Put $p_n(c)=L(x_c)$. At each offset it is the maximum of $L(x)$
over all starts meeting $n$ with that offset. Indeed, compare paths
at a common endpoint using $s(x)=3^ds(z)/2^t$ and optimality.
For a fixed $c$, the optimum at depth $d=(u_i+c)_+$ has source
$x_c$ eventually, and $P_d(y_i)\to p_n(c)$ by the balance limit.
On a repeating orbit every $p_n(c)=1$. On an escape every
$p_n(c)$ is strictly between zero and one.

The two [moving-depth estimates](moving-depths.md#deficit-and-surplus)
give, on escape,

$$
 \lim_{c\to-\infty}p_n(c)=0,\qquad
 \lim_{c\to+\infty}p_n(c)=S(n)=
 \lim_{i\to\infty}\frac{V(y_i)}{y_i},
 \quad V(y)=\lim_{d\to\infty}V_d(y).
$$

For example the upper bound $1/(m+1)$ for a sufficiently large
deficit survives the limit at every fixed offset below the cutoff.
For the other end, the uniform error estimate for sufficiently large
surplus gives the desired approximation at all offsets above its
cutoff.

To prove (1), first note $0\le P_d(y_i)\le p_n(d-u_i)$ at all
times and depths. This follows from the maximum property, since
$z s(z)\le1$ implies that the relative correction of a path from
$x$ into $z$ is at most $L(x)$. Fix $K$. For $d\ge u_i-K$ and all
sufficiently large $i$, the common threshold gives the optimal
source $x_{d-u_i}$ simultaneously. The balance identity now gives

$$
 p_n(d-u_i)-P_d(y_i)
 =(1-P_d(y_i))(1-y_i s(y_i))
 \le L(y_i)\le p_n(-u_i).
$$

The last term tends to zero. For $d<u_i-K$ the error is bounded by
$p_n(d-u_i)$, uniformly small when $K$ is large. This proves (1).

[Translation](../../ConjectureLab/CollatzProfileShift.lean) ·
[Maximum property](../../ConjectureLab/CollatzProfileExtremum.lean) ·
[Fixed offsets](../../ConjectureLab/CollatzProfileFixed.lean) ·
[Both ends](../../ConjectureLab/CollatzProfileEnds.lean) ·
[Error bound](../../ConjectureLab/CollatzProfileApproximation.lean) ·
[Uniform theorem](../../ConjectureLab/CollatzProfileUniform.lean)

## All limits off cycles

Let $P_{d_j}(z_j)\to l>0$, where $z_j\to\infty$ avoids periodic
points. There is no need to exclude their nonperiodic ancestors.
Choose $k$ with $2600(243/256)^k<l$. Eventually $z_j$ is prime to
three and its normalized [inverse mass](inverse-mass.md) is at
least $P_{d_j}(z_j)$. The [finite list of origins](../../ConjectureLab/CollatzInverseOrigins.lean)
puts each such $z_j$ on an escaping orbit from a unit
$n<2\cdot32^k$. Pass to one $n$ occurring infinitely often.
Then $z_j=y_{i_j}$ on this subsequence with $i_j\to\infty$.
By (1) the values $p_n(d_j-u_{i_j})$ tend to $l$.
If $l\ne S(n)$, both ends of the profile stay away from $l$,
leaving a finite set of offsets. The sampled profile values
must eventually equal $l$.

Conversely every $p_n(c)$ on escape occurs at a fixed offset,
and $S(n)$ occurs by taking the surplus to infinity. For each
escaping odd minimum $x$, $x_0=x$ when starting at $n=x$,
so $L(x)$ occurs. Zero occurs along multiples of three.
The bound $1\le3(1-l)^2$ follows by passing to the limit in
the [simple path estimate](increments.md#why-a-cycle-appears-on-the-diagonal).
Together with $l\le1$ this implies $l<3/7$.

For positive accumulation points take the same finite list
of origins in a neighbourhood of $l$. At least one profile
must contribute values arbitrarily close to $l$ but distinct
from it. Its right limit has to equal $l$ since its left
limit is zero. In the other direction the profile cannot be
eventually constant at its right end. Indeed take a sufficiently
late vertex $z$ from which all sufficiently deep optima extend.
Then

$$
 p_z(d)=1-(z-V_d(z))s(z)
$$

for every sufficiently large $d$, and $s(z)>0$. The [exclusion
of three zero differences](increments.md#how-long-can-the-correction-stay-constant)
precludes a constant tail. This proves that $S(n)=S(z)$ is an
accumulation point. Zero is also an accumulation point if an
escape exists, by the left limit and positivity.

[Isolation](../../ConjectureLab/CollatzProfileIsolated.lean) ·
[Realizations](../../ConjectureLab/CollatzProfileSamples.lean) ·
[Classification](../../ConjectureLab/CollatzProfileClassification.lean) ·
[Accumulation](../../ConjectureLab/CollatzProfileAccumulation.lean) ·
[Range](../../ConjectureLab/CollatzProfileRange.lean)

## Total variation and the equality case

Take $3\nmid n$ on an escape. Write $q_c=s(x_c)$ and
$\delta_c=p_n(c+1)-p_n(c)$. Let $M(n)$ be the limit of the
normalized [inverse mass](inverse-mass.md) on the orbit. Explicitly,
with $H(y)$ the sum of the largest slopes over the odd depths,
the [two mass limits](../../ConjectureLab/CollatzInverseLimit.lean) give
$M(n)=\sup_i H(y_i)s(y_i)=\lim_i H(y_i)/(y_i+1)$. Then

$$
 \sum_{c\in\mathbb Z}\delta_c=S(n),\qquad
 3S(n)\le\sum_{c\in\mathbb Z} q_c\le M(n),\qquad
 \sum_{c\in\mathbb Z}|\delta_c|\le\frac{25}{48}M(n).
$$

For any finite set of offsets, take a time $i$ when all
the $x_c$ are optimal. They use distinct depths $d=u_i+c$.
By balance, $q_c$ is the path slope times $s(y_i)$, at most
the largest slope at depth $d$ times $s(y_i)$. Summing over
these depths costs at most $M(n)$ by monotonicity of the
balance-weighted inverse mass. The [adjacent bounds](increments.md#comparing-consecutive-optimal-paths)
give

$$
 -3q_c/16\le\delta_c\le q_{c+1}/3.
$$

This proves absolute convergence. The signed sum telescopes to the
difference of the two limits.

Equality **$3S(n)=\sum_c q_c$** holds exactly when for every
$c\in\mathbb Z$

$$
 3x_{c+1}+1=2x_c \quad\text{or}\quad 3x_{c+1}+1=4x_c .
$$

Indeed equality in the sum requires and suffices for equality at
every upper bound. Take a common late odd target for $x=x_{c+1}$
and $y=x_c$ with shortcut times $t$ and $r$ respectively.
Balance gives $3\delta_c=q_{c+1}(2^{t-r}y-3x)$. The four possible
types of adjacent clocks show that equality requires $t-r$ equal to
one or two and $2^{t-r}y=3x+1$. Conversely either displayed relation
gives equality directly by balance. The argument does not require
a decision as to which alternative can occur on an escape.

[Weights](../../ConjectureLab/CollatzProfileMass.lean) ·
[Changes](../../ConjectureLab/CollatzProfileChanges.lean) ·
[Absolute convergence](../../ConjectureLab/CollatzProfileVariation.lean) ·
[Adjacent times](../../ConjectureLab/CollatzProfilePair.lean) ·
[Equality](../../ConjectureLab/CollatzProfileEquality.lean) ·
[Audit](Audit.lean)
